# Computational checks for planar word-representability

Run the following commands in this directory with Python 3.10 or later. The census, orders, rejection certificates and embedding checks use only the standard library. The optional flow checks also use NumPy and SciPy. A failed check returns a nonzero exit status.

## Mathematical certificates

```sh
python3 verify_certificates.py
python3 verify_witnesses.py
python3 verify_rejections.py
```

The first command verifies the four-vertex order table, reconstructs the seven-vertex Mycielski graph of a triangle from its face lists, and tries all 16 prescriptions on its four triangles. Its two diamond-compatible triangle degree totals are 5 and 7. The three quadrilateral faces require a total outdegree of six. Neither triangular total gives twelve when added to six. For the graphs in Theorem 8 with parameters 3 through 10 it verifies the facial boundaries, vertex and edge counts, triangular demands and connectivity of the triangle adjacency graph.

The second command checks the embedding, vertex permutation, directed paths with adjacent endpoints and induced triangle signs for each of the 132,013 supplied witnesses. The third command covers the remaining assignments. It builds the full truth table of the diamond and four-clique conditions for each graph, independently of the sign-propagation routine. For all 6,808 locally compatible assignments with a failed partition test it checks explicit cuts. The positive and negative verifiers together cover all 74,102,579 assignments on 39,740 graphs, including the 4,468 graphs having no valid assignment.

## Certificate formats

Each line of `certificates/orders-N.jsonl` describes one graph on N vertices. The single digits in a face string give a cyclic boundary with that face on the left. Each witness string is a circular vertex order starting with 0. A positive triangle bit means its sorted vertex labels occur in that cyclic order. Bit positions follow the lexicographic order of the sorted triples.

In `certificates/rejections.json` the key `N/k` selects the zero-based line k of the file for order N. Each rejected prescription has a record of the form

```text
[sign_bits, piece_vertices, partition_blocks, complement_flag, triangular_shores]
```

Within the specified terminal piece, triangular faces come first and both face groups are sorted by their stored boundary tuples. Each block is a bitmask on the nontriangular faces. If the flag is 1, use the complements of the listed blocks. The corresponding triangular masks specify the sets L in the formula for f. Each chosen L gives an upper bound on f(X). A sum below the required threshold certifies rejection without proving that any of the chosen sets minimizes the expression. Locally inconsistent assignments are covered compactly by the truth tables. The per-order counts are in `certificates/census.json`.

## Recompute the census and vary the embedding

```sh
python3 verify_census.py --orders 3 4 5 6 7 8 9
python3 verify_embeddings.py --orders 3 4 5 6 7 8 9
```

For a shorter run, pass a subset of the orders to each command. The census generates triangulations of the sphere by Wagner flips. It deletes an edge when its two incident faces share only the endpoints of the edge. Such a deletion preserves 2-connectivity. Every simple 2-connected planar graph with at least three vertices extends to a triangulation on the same vertex set. Keeping the target as a spanning subgraph preserves 2-connectivity throughout deletion. The generator uses exact equitable refinement and exhaustive individualization for isomorphism keys. Its per-order counts match Gagarin, Labelle, Leroux and Walsh, equation (116), and OEIS A021103. [Independent enumeration](https://doi.org/10.1016/j.aam.2009.01.002) · [OEIS A021103](https://oeis.org/A021103)

| Program | Computation |
| --- | --- |
| `plane_graphs.py` | Generates the graphs and their oriented sphere embeddings. |
| `criterion.py` | Propagates the diamond equations, checks four-clique compatibility, splits along separating triangles and evaluates every partition and copartition. The proof shows that triangle-only cuts already satisfy their demands. |
| `order_oracle.py` | Starts with all circular orders and removes those that put a nonclique simple cycle in boundary order. |
| `verify_census.py` | Compares the sign sets from these two procedures with those in the supplied witnesses. Through seven vertices it also orients edges according to every linear order and checks semi-transitivity by directed-path reachability. |
| `verify_embeddings.py` | Reflects every embedding, reverses the order in which separating triangles are selected, and compares the full sign sets. Where a flip at a separating pair changes the facial cycles, it validates and tests that embedding too. |

The directed-path test uses a missing edge xy whose ends are comparable by reachability. A shortcut exists exactly when an ancestor of x is adjacent to a descendant of y, taking x before y and counting a vertex as its own ancestor and descendant.

## Check the partition formulas and the fixed-prescription linear program

```sh
python3 -m pip install numpy scipy
python3 verify_flows.py
```

This program checks all four prescriptions on the triangular prism. For each graph of Theorem 8 with parameter from 3 to 10 it computes f(X) for every proper nonempty X by integer minimum cut and tests every partition for both sign choices. The program checks the terminal subset bound of Section 7 and both singleton formulas in equation (5). Only the partition into singletons fails, by one unit. The program also builds the root-to-terminal linear programs in the paper and checks their feasibility statuses using SciPy's floating-point HiGHS solver. The integer cut calculations provide exact checks of the family inequalities.

For the minimum cut, put capacity a(w) from the source to each triangular face w. For each dual edge untouched by X, create an edge node of capacity one to the sink. Connect each of its triangular endpoints to this node with capacity greater than the total finite capacity needed for a minimum cut. Putting L on the source side costs a(W)−a(L) for omitted triangles and one unit for every additional edge touched by L. Adding g(X)−a(W)−2 to the optimum gives f(X).
