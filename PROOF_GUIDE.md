# Proof guide

The main theorems use Mathlib's `SimpleGraph V` for a finite vertex type `V` with decidable equality. A set of vertices `U` specifies the induced subgraph currently under consideration. At the top level `U` is `Finset.univ`. The mathematical results quantify over all finite sizes. Only the executable recognition function requires a decision procedure for adjacency.

## Reading the statements in Lean

Import the project and inspect the declarations directly in the editor.

```lean
import PlanarWords

#check PW.Paper.block_criterion
#check PW.Paper.realization
#check PW.Paper.fixed_signs
#check PW.Paper.recognition_time
#check PW.Paper.real_weights
#check PW.Paper.sharpness
#print PW.Paper.passes
#print PW.Paper.Witness
#print axioms PW.Paper.block_criterion
```

The word predicate is [`SimpleGraph.WordRepresents`](PaperLib/Combinatorics/WordRepresentable/Basic.lean). It requires every vertex to occur. For distinct vertices, adjacency is equivalent to alternation after retaining only those two letters. The use of `∃ w : List V, G.WordRepresents w` in the main results makes the target explicit.

### Dictionary

| Manuscript | Lean |
| --- | --- |
| Spherical embedding | `PW.CyclicMap`, `PW.CyclicMap.Spherical`, `PW.SpherePlanar` |
| Oriented edge traversal | A pair of vertices in `PW.darts G U` |
| Left face, face set, oriented cut boundary | `P.left x y`, `P.faces`, `P.rim G U S` |
| Dual multigraph | `p.net` for `p : PW.Plane P G U`. Each primal edge has its own dual edge index, preserving parallel edges. |
| Triangle and prescribed sign | `PW.Tri G U x y z`, `s x y z : ℤ` with `PW.Paper.Cyclic G U s` |
| Conditions (D) and (K) | `PW.Diamond G U s` and `PW.Paper.K G U s` |
| Triangular and remaining faces | `W = P.W G U` and `T = N.T W` for the network `N` |
| Demands and remaining total | `PW.demands P G U (PW.Paper.decode s)`, `N.K W a` |
| Incident and internal edge counts | `N.g S` and `N.m - N.g (N.F \ S)` |
| Equation (1) | `N.bound W a X` in [Faces](PlanarWords/Faces.lean) |
| Equation (2) | `PW.Inequalities` and `N.partTest W a` in [Proposition](PlanarWords/Proposition.lean) |
| Equation (3) | `N.DegreeConditions W a x` and `N.RealConditions W a x` |
| Equation (4) | `PW.Terminal.lemma_five` |
| Equation (5) | `PW.Wheel.equation_five` for both prescriptions of Section 7 |

### Triangle signs and vertex ranks

The internal edge weight is zero for a forward traversal, one for a backward traversal. A triangle in a linear order has either one or two descents. If the count is $d$, [PaperSigns](PlanarWords/PaperSigns.lean) encodes the paper's sign as $3-2d$. Thus a positive left traversal has one descent. Its outdegree demand is $3-d=2$. Reversing the traversal gives demand one. [Reading](PlanarWords/Reading.lean) proves that a cyclic change of starting vertex does not affect the demand. The sign function is defined on all triples. Its constraints apply only to triangles.

The first column of the table in Lemma 2 lists vertices in circular order, starting at vertex 0. The four arguments of `PW.Paper.row` are the ranks of vertices 0, 1, 2 and 3 in that order. For example, the circular order 0231 gives ranks 0, 3, 1, 2, so the corresponding Lean expression is `PW.Paper.row 0 3 1 2`. The order 0312 similarly gives ranks 0, 2, 3, 1.

## Theorem 1

### From a sphere map to terminal pieces

1. [Map](PlanarWords/Map.lean) assigns to each vertex a permutation acting transitively on its neighbours. The face orbits are those of the dart permutation sending $(x,y)$ to $(\operatorname{next}_x(y),x)$. With $m$ edges, $n$ vertices, $k$ components, $k_+$ components containing edges and $f$ dart orbits, the input equality is $m+k+k_+=n+f$. This includes isolated vertices and the empty graph.
2. [MapSphere](PlanarWords/MapSphere.lean) labels the face orbits, joins outer faces across components and supplies a sphere embedding. [MapReverse](PlanarWords/MapReverse.lean) proves the converse `PW.sphere_iff`. [Euler](PlanarWords/Euler.lean) and [Rotation](PlanarWords/Rotation.lean) derive balance and integral winding potentials. Consequently the `Plane` laws used later in the proof follow from the rotation hypothesis.
3. [Blocks](PlanarWords/Blocks.lean) splits at empty or one-vertex separators until each remaining piece has at most two vertices or is two-connected. [SplitBlock](PlanarWords/SplitBlock.lean) projects walks back to a side of a clique separator, including after a vertex deletion.
4. For a nonfacial triangle, [Caps](PlanarWords/Caps.lean) constructs both sides. A deleted edge has both incident faces in the discarded shore. Contracting along deleted edges creates the new triangular face. [Dissection](PlanarWords/Dissection.lean) proves two-connectivity and recurses on strictly smaller vertex sets. It bounds the number of triangle splits in a block by $\max(n-4,0)$. The entire decomposition has at most $\max(2n-3,0)$ joins.
5. At a terminal block all triangles are facial. [Existence](PlanarWords/Existence.lean) proves that if there is a four-clique then the connected block is that clique. Singletons, bridges, triangles and tetrahedra incur no partition tests. All other leaves have the properties of [`PW.Terminal`](PlanarWords/Triangle.lean).

### Orders, dual cuts and integrality

| Paper result | Formal statement and main argument |
| --- | --- |
| Word and orientation equivalence | [Words](PlanarWords/Words.lean) proves `PW.word_iff_good` via PaperLib's checked Halldórsson–Kitaev–Pyatkin theorem. A closed walk through two distinct vertices of cost at most one has cost one and adjacent marked vertices. This is the `Good` condition used internally. |
| Lemma 2 | [Diamond](PlanarWords/Diamond.lean) proves `PW.lemma_two_diamond`. [PaperSigns](PlanarWords/PaperSigns.lean) proves `PW.Paper.lemma_two_tetrahedron`. The six rows of `PW.Paper.table` are checked in Diamond. |
| Lemma 3 | [Circular](PlanarWords/Circular.lean) and [Chord](PlanarWords/Chord.lean) relate the walk condition to bad cycles. `PW.lemma_three` produces either a bad four-cycle or a bad chordless cycle of length at least five. |
| Lemma 4 | [Demands](PlanarWords/Demands.lean) proves `PW.Terminal.lemma_four` for both directions of every nontrivial cut. [Shores](PlanarWords/Shores.lean) supplies the cycle-to-shore argument. |
| Lemma 5 | `PW.Terminal.lemma_five` proves both inequalities for a triangular shore. [Pure](PlanarWords/Pure.lean) proves the triangular cut estimates and the total when every face is triangular. The prescription assumptions follow from the local conditions by `PW.Terminal.prescribed`. |
| Proposition 6 | [Proposition](PlanarWords/Proposition.lean) proves `PW.Terminal.proposition_six` and `PW.Terminal.real_to_integral`. They connect both partition inequalities to integral feasibility and derive an integral vector from real feasibility. |

The minimum defining $f$ ranges over the full power set of $W$. Endpoint values are added for the internal induction. [Partitions](PlanarWords/Partitions.lean) and [Proposition](PlanarWords/Proposition.lean) remove the endpoints from the final test. A partition is a list of nonempty pairwise disjoint sets covering $T$. Both sums are required for every such list with at least two members. For $|T|<2$ this condition is vacuous.

[Integral](PlanarWords/Integral.lean) proves the crossing-submodular result of Appendix A. To eliminate a coordinate $p$, it chooses an integer $t$ and uses the projected function $X\mapsto\min(f(X), f(X\cup\{p\})-t)$. The proof establishes that both families of lower bounds persist, solves the smaller problem and restores the missing coordinate. [Real](PlanarWords/Real.lean) derives the integer inequalities from real feasibility. [Hakimi](PlanarWords/Hakimi.lean) proves the prescribed-outdegree realization needed to orient the edges. These steps introduce no external mathematical assumptions.

### Gluing and independence

[Terminal](PlanarWords/Terminal.lean) proves the equivalence on a terminal piece. [Glue](PlanarWords/Glue.lean) aligns the two orientations on the common clique. [Join](PlanarWords/Join.lean) uses (D) across the separator to control closed walks through both sides. [Characterization](PlanarWords/Characterization.lean) proves that passing is equivalent to extending the signs for every valid decomposition. Replacing the decomposition preserves this intrinsic extension property.

The general interface [Paper](PlanarWords/Paper.lean) permits clique splits. The narrower [`PW.Paper.block_criterion`](PlanarWords/Blocks.lean) explicitly requires the block and triangle procedure above. The theorem includes existence, so the universal statement over valid decompositions cannot hold merely because there are none.

## Recognition and the complexity bound

Section 4 and Appendix B give two tests. The executable algorithm takes only a graph with decidable adjacency. The proof of correctness assumes planarity.

### Rooted flows from Section 4

[Capacity](PlanarWords/Capacity.lean) encodes the two directional capacities of each dual edge by $p$ and $1-p$. A root and another terminal must support a flow of value two in each direction. Capacities are shared across demands. Each demand has independent flow variables. [RootFlows](PlanarWords/RootFlows.lean) proves `PW.Net.rootLP_iff`, derives a binary capacity witness and checks the count $2(|T|-1)$ of flow systems. The proof uses two-unit outdegree transfers and the orientation theorem to produce these witnesses. It does not invoke a numerical LP solver.

### Executable test in Appendix B

1. [Propagation](PlanarWords/Propagation.lean) and [BitSearch](PlanarWords/BitSearch.lean) treat the six presentations of a triangle as one connected group. A diamond links the corresponding presentations of its triangles. The additional bit on a signed traversal tracks reversal. The set of candidate codes has exactly $2^c$ elements. Every compatible sign assignment occurs after decoding, and the local test discards inconsistent candidates.
2. [Distances](PlanarWords/Distances.lean) assigns each ordered pair a shortest directed traversal cost truncated at two. In a valid orientation the two directions of an edge sum to one. On distinct nonadjacent pairs the sum is at least two. The system also contains directed triangle inequalities and the prescribed sums on triangles.
3. [DistanceRows](PlanarWords/DistanceRows.lean) writes the scaled constraints as integer equations with slack variables. There are $N=(n+1)n^2$ columns and $(2n+1)n^2$ rows. [Box](PlanarWords/Box.lean) scans for a violated row and makes a clipped correction. In the presence of an exact point, each correction decreases the squared distance to it. A finite iteration bound follows.
4. An accepted point may have small row residuals. [Adjusted](PlanarWords/Adjusted.lean), [MetricCut](PlanarWords/MetricCut.lean) and [MetricGap](PlanarWords/MetricGap.lean) bound the error on every piece. The chosen integer scaling makes the accumulated error too small to hide even a one-unit failure of a partition inequality. This proves `PW.Approx.exact_of_approx`. [DistanceYes](PlanarWords/DistanceYes.lean) supplies the converse exact point. The proof uses integer arithmetic throughout this decision step.
5. [GraphOnly](PlanarWords/GraphOnly.lean) proves the search correct. [Tabulated](PlanarWords/Tabulated.lean) stores the values at each iteration and proves equality with the reference recursion. The command `#eval PW.Distance.decideGraph H` is available for a graph on `Fin n` with decidable adjacency. The Boolean definition does not require the embedding as input.

[Steps](PlanarWords/Steps.lean) charges arithmetic work through each iteration. [Work](PlanarWords/Work.lean) counts preprocessing, reachability, sign tables, local tests, matrix entries and all code trials. [Polynomial](PlanarWords/Polynomial.lean) proves, with $C_0$ equal to the fixed natural number `PW.Distance.Work.polynomial 1`,

$$
\operatorname{cost}(H) \le 2^{c(H)} C_0(n+1)^{23}.
$$

The exponent is an upper bound. `PW.Paper.fixed_signs` proves a bound of $C_0(n+1)^{23}$ for a fixed cyclic prescription and identifies acceptance with the exact tests on any valid decomposition. `PW.Paper.recognition_time` combines the full bound with the word equivalence. The cost model charges unit arithmetic and indexed lookups. The interpreter uses lists in several places, so its elapsed time is a different quantity.

## Consequences, Corollary 7 and Theorem 8

[Consequences](PlanarWords/Consequences.lean) proves the local test for near-triangulations and word-representability for triangle-free planar graphs. [OneBit](PlanarWords/OneBit.lean) proves that a two-connected $K_4$-free near-triangulation has at most one component of sign choices. [Between](PlanarWords/Between.lean) and [NoTriangles](PlanarWords/NoTriangles.lean) recover the triangle-free form $e(\mathcal P)\ge 2s$. [Examples](PlanarWords/Examples.lean) proves exactly the two opposite facial sign patterns for the triangular prism and proves the seven-vertex Mycielski graph of a triangle has no representing word.

For **Corollary 7**, [LeftWeights](PlanarWords/LeftWeights.lean) proves `PW.unique_left` for every oriented simple cycle. It uses ordinary real sums over the unique shore on the left. The bound is $\ell-2$ for a clique and $\ell-4$ otherwise, with absolute value one on triangles. [Corollary](PlanarWords/Corollary.lean) constructs weights from the forward-minus-backward imbalance. In the other direction, [Fractional](PlanarWords/Fractional.lean) and [Rounding](PlanarWords/Rounding.lean) turn the cycle constraints into realizable signs, using Proposition 6 on each terminal piece. The resulting orientation preserves the signs on triangles. Its imbalance on a longer cycle need not equal the original real value.

For **Theorem 8**, [Witness](PlanarWords/Witness.lean) defines the conclusion, including failure of the singleton partition and non-word-representability. [Result](PlanarWords/Result.lean) proves it for every $t\ge3$. The explicit witnesses are the graphs of Section 7.

* Use a hub $H$ and a rim $A_0,B_0,A_1,B_1,\ldots,A_{t-1},B_{t-1}$. Join $H$ to every rim vertex. Put $V_i$ across the edge $B_{i-1}A_i$ and join it to both ends, with indices modulo $t$. Add the path $V_0,V_1,\ldots,V_{t-1}$, leaving out the closing edge.
* [Wheel](PlanarWords/Wheel.lean), [WheelFaces](PlanarWords/WheelFaces.lean) and [WheelSphere](PlanarWords/WheelSphere.lean) give the graph, verify its facial triangles and prove the sphere and connectivity claims. There are $3t+1$ vertices, $7t-1$ edges, $3t$ triangular faces and $t$ other faces. Internally the parameter is $n=t-3$.
* [WheelData](PlanarWords/WheelData.lean) gives demands $2,1,2$ on the three triangular types. The remaining total is $K=2t-1$. The diamond conditions force either that total or $3t-1$.
* For every nonempty proper terminal subset $X$, [WheelBound](PlanarWords/WheelBound.lean) proves $f(T\setminus X)\ge K-2|X|+\mathbf{1}_{|X|\ge 2}$. The proof counts the contributions of internal edges. A nonempty proper set on the cyclic index set with at least two members has at least two exposed ends. The estimate implies both inequalities for every partition with fewer than $t$ parts.
* The singleton copartition sum is $(t-1)K-1$. [WheelExact](PlanarWords/WheelExact.lean) proves both singleton formulas and the reversed deficit. [WheelFailure](PlanarWords/WheelFailure.lean) rules out every admissible total, so failure for the designated prescription also gives a graph with no representing word.

## Certificates and finite checks

[`PW.Paper.certificate`](PlanarWords/Certificates.lean) proves soundness and completeness of the partition rejection witness format for locally compatible prescriptions. A witness specifies a failed leaf, a partition, which inequality fails, and a triangular shore for each tested set. Each shore gives an upper bound on the minimum, so a rejection need not demonstrate optimality. Conversely a failed test supplies such witnesses because each minimum is attained.

The [computational supplement](Checks/README.md) includes the certificates for Section 8, instructions for recomputing the census, and tests of the graphs in Section 7 for $3\leq t\leq10$. The proof for arbitrary graph orders is independent of these checks.
