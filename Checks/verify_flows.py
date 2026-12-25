"""Evaluate partition bounds by integer min-cut and the fixed-sign LP by HiGHS."""
from itertools import chain

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

from criterion import partitions
from plane_graphs import boundary, darts
from verify_certificates import check, family


def dual_data(faces):
    inc = darts(faces)
    return [(i,inc[v,u]) for (u,v),i in inc.items() if u < v]


def projected_bound(edges, a, mask):
    """Compute f(X) by the minimum cut of the face-edge incidence network."""
    w = len(a)
    hit = mask << w
    fresh = [(i,j) for i,j in edges if not hit & ((1 << i) | (1 << j))]
    source = w+len(fresh)
    sink = source+1
    infinity = sum(a)+len(edges)+1
    arcs = [(source,j,v) for j,v in enumerate(a)]
    for k,(i,j) in enumerate(fresh,w):
        arcs.append((k,sink,1))
        for v in (i,j):
            if v < w:
                arcs.append((v,k,infinity))
    rows,cols,caps = zip(*arcs)
    network = coo_matrix((np.array(caps,dtype=np.int64),(rows,cols)),
                         shape=(sink+1,sink+1)).tocsr()
    cost = int(maximum_flow(network,source,sink).flow_value)
    return len(edges)-len(fresh)+cost-sum(a)-2


def fixed_sign_lp(faces,a):
    """Use separate root-to-terminal and terminal-to-root flows with common capacities."""
    n=len(faces)
    w=len(a)
    if n-w < 2:
        raise ValueError('LP is only used when at least two nontriangular faces remain')
    edges=dual_data(faces)
    arcs=list(chain.from_iterable(((i,j),(j,i)) for i,j in edges))
    width=len(arcs)
    pairs=[pair for j in range(w+1,n) for pair in ((w,j),(j,w))]
    cols=width*(1+len(pairs))
    eq=[]
    rhs=[]
    ub=[]
    for k in range(len(edges)):
        eq.extend([(len(rhs),2*k,1),(len(rhs),2*k+1,1)])
        rhs.append(1)
    base=len(rhs)
    rhs.extend(a)
    for k,(u,v) in enumerate(arcs):
        if u<w:
            eq.append((base+u,k,1))
    for index,(source,sink) in enumerate(pairs):
        base=len(rhs)
        rhs.extend(2 if u==source else -2 if u==sink else 0 for u in range(n))
        for k,(u,v) in enumerate(arcs):
            col=(index+1)*width+k
            eq.extend([(base+u,col,1),(base+v,col,-1)])
            row=index*width+k
            ub.extend([(row,col,1),(row,k,-1)])
    def matrix(entries,height):
        rows,j,data=zip(*entries)
        return coo_matrix((data,(rows,j)),shape=(height,cols)).tocsr()
    bounds=len(pairs)*width
    result=linprog(np.zeros(cols),A_eq=matrix(eq,len(rhs)),b_eq=rhs,
                   A_ub=matrix(ub,bounds),b_ub=np.zeros(bounds),bounds=(0,1),method='highs')
    if result.status not in (0,2):
        raise ValueError(result.message)
    return result.status==0


def check_family_flows(t):
    faces,colors=family(t)
    a=[sum(colors[u]<colors[v] for u,v in boundary(f)) for f in faces if len(f)==3]
    edges=dual_data(faces)
    degrees=[len(f) for f in faces[len(a):]]
    full=(1<<t)-1
    for prescribed,expected_K in ((a,2*t-1),([3-v for v in a],3*t-1)):
        K=len(edges)-sum(prescribed)
        check(expected_K==K,'family total')
        check(not fixed_sign_lp(faces,prescribed),'LP accepted the sharpness family')
        bounds={X:projected_bound(edges,prescribed,X) for X in range(1,full)}
        if prescribed == a:
            for X in range(1,full):
                size = X.bit_count()
                check(bounds[full^X] >= K-2*size+int(size>=2), 'terminal subset bound')
        for i,d in enumerate(degrees):
            check(bounds[1<<i]==d-2 and bounds[full^(1<<i)]==K-2,'singleton formula')
        for partition in partitions(full):
            s=len(partition)
            if s<2:
                continue
            slacks=(sum(bounds[x] for x in partition)-K,
                    sum(bounds[full^x] for x in partition)-(s-1)*K)
            if s<t:
                check(min(slacks)>=0,'smaller partition failed')
            else:
                failure_index=1 if prescribed==a else 0
                check(slacks[failure_index]==-1 and slacks[1-failure_index]>=0,'wrong unit deficit')


if __name__=='__main__':
    prism=[(0,1,2),(3,5,4),(1,0,3,4),(2,1,4,5),(0,2,5,3)]
    for p in (1,2):
        for q in (1,2):
            check(fixed_sign_lp(prism,[p,q])==(p!=q),'triangular-prism LP')
    for t in range(3,11):
        check_family_flows(t)
        print(f't={t}: both sign choices, all partitions, and both LP decisions verified.',flush=True)
