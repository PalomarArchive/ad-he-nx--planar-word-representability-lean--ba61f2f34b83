# A characterization of word-representable planar graphs by cyclic orders and partition inequalities

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

A word represents a graph if every vertex occurs and two distinct vertices alternate in the word exactly when they are adjacent. For a finite simple planar graph, the existence of such a word can be decided by choosing a cyclic order on each triangle and testing the choices on the graph and its faces.

Two triangles sharing an edge must traverse it in the same direction whenever their third vertices are nonadjacent. On each four-clique all four triangle orders must come from a single cyclic order. Split the graph into blocks and cut each block along separating triangles. For every remaining piece with at least two nontriangular faces, test the partition and copartition inequalities in equation (2) of the preprint.

These conditions characterize the prescriptions realized by semi-transitive orientations. The same prescriptions pass for every choice of embeddings and splits. The number of parts in the tests matters. For each integer `t ≥ 3`, a graph on `3t + 1` vertices admits a prescription that passes every test with fewer than `t` parts but fails the singleton copartition inequality by one.

## Formal results

| Declaration | Statement |
| --- | --- |
| [`PW.sphere_iff`](PlanarWords/MapReverse.lean) | A spherical rotation system exists exactly when the graph has a labelled spherical embedding. |
| [`PW.Paper.block_partitions`](Solution.lean) | Theorem 1. A decomposition exists, the partition test characterizes word-representability, and the realizable triangle orders are independent of the decomposition. |
| [`PW.Paper.face_weights`](Solution.lean) | Corollary 7. A representing word exists exactly when the faces admit real weights of total zero satisfying the cycle bounds and the triangle equalities. |
| [`PW.Paper.partition_obstructions`](Solution.lean) | Theorem 8. For every `t ≥ 3` there is a 2-connected, K₄-free planar graph with `t` nontriangular faces and the one-unit deficit described above. The graph is not word-representable. |

Planarity is expressed by cyclic permutations of the neighbours at each vertex and Euler’s equality. The criterion includes disconnected graphs, isolated vertices and the empty graph. A semi-transitive orientation is acyclic, and a directed path whose endpoints are joined by an arc must contain all forward arcs between its vertices.

The [recognition bounds](PlanarWords/Polynomial.lean) and the [reversed prescription in Theorem 8](PlanarWords/WheelExact.lean) are proved in the library and lie outside the four statements selected for comparison. The [computational supplement](Checks/README.md) independently checks the criterion on 39,740 nonisomorphic simple 2-connected planar graphs with three to nine vertices.

## Reading the proof

[Blocks](PlanarWords/Blocks.lean) gives the decomposition and the main criterion. [Paper](PlanarWords/Paper.lean) defines the tests on each piece. [Proposition](PlanarWords/Proposition.lean) relates the two inequalities to integral feasibility in the dual graph. [LeftWeights](PlanarWords/LeftWeights.lean) treats the cycle formulation, and [Witness](PlanarWords/Witness.lean) gives the obstruction family. The [proof guide](PROOF_GUIDE.md) relates the numbered results and appendices to the Lean sources.

## Verification

The development uses Lean 4.36.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With Elan, Git and Python 3.11 or later installed, run the following commands at the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](Solution.lean) imports the proofs independently. The [axiom audit](scripts/audit.py) checks all four declarations against `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](comparator.json) · [Library verification](VERIFICATION.md) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[Zenodo v2](https://zenodo.org/records/25616837) · [Zenodo v1](https://zenodo.org/records/24387519)
