"""Test a reflection, reversed separator choices, and an alternate sphere embedding."""
from collections import defaultdict
from itertools import combinations

from criterion import accepted
from plane_graphs import adjacency
from verify_certificates import check, sphere
from verify_witnesses import records


def rotations(faces):
    links=defaultdict(dict)
    for face in faces:
        for j,u in enumerate(face):
            links[u][face[j-1]]=face[(j+1)%len(face)]
    out={}
    for u,around in links.items():
        v=min(around)
        ring=[]
        while v not in ring:
            ring.append(v)
            v=around[v]
        out[u]=ring
    return out


def faces_of(rotation):
    successor={(u,v):(v,neighbours[(i+1)%len(neighbours)])
               for v,neighbours in rotation.items() for i,u in enumerate(neighbours)}
    faces=[]
    while successor:
        start=next(iter(successor))
        edge=start
        face=[]
        while True:
            face.append(edge[0])
            edge=successor.pop(edge)
            if edge==start:
                break
        faces.append(tuple(face))
    return faces


def face_set(faces):
    return {frozenset(tuple(sorted((u,f[(i+1)%len(f)]))) for i,u in enumerate(f)) for f in faces}


def different_embedding(faces):
    rotation=rotations(faces)
    initial=face_set(faces)
    for u,v in combinations(sorted(rotation),2):
        remaining=set(rotation)-{u,v}
        components=[]
        while remaining:
            stack=[remaining.pop()]
            component=set(stack)
            for x in stack:
                additions=remaining.intersection(rotation[x])
                remaining-=additions
                stack.extend(sorted(additions))
                component.update(additions)
            components.append(component)
        if len(components)<2:
            continue
        for component in components:
            new=dict(rotation)
            for x in component:
                new[x]=rotation[x][::-1]
            for x in (u,v):
                ring=rotation[x]
                starts=[j for j,y in enumerate(ring) if y in component and ring[j-1] not in component]
                if len(starts)!=1:
                    break
                j=starts[0]
                seq=ring[j:]+ring[:j]
                k=sum(w in component for w in seq)
                new[x]=seq[:k][::-1]+seq[k:]
            else:
                candidate=faces_of(new)
                if face_set(candidate)!=initial:
                    sphere(candidate)
                    return candidate
    return None


def run(n):
    changed=0
    for faces,_ in records(n):
        baseline=accepted(faces,n)
        mirror=[f[::-1] for f in faces]
        check(accepted(mirror,n,reverse_splits=True)==baseline,'mirror or split order')
        alternative=different_embedding(faces)
        if alternative:
            check(adjacency(n,faces)==adjacency(n,alternative),'graph changed in flip')
            check(accepted(alternative,n,reverse_splits=True)==baseline,'alternate embedding')
            changed+=1
    print(f'{n} vertices: all mirrored graphs agree; {changed} also have different checked face sets.',flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--orders',nargs='+',type=int,choices=range(3,10),default=list(range(3,10)))
    for n in parser.parse_args().orders:
        run(n)
