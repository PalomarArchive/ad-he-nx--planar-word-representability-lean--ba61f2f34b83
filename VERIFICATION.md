# PlanarWords

Lean 4 formalization of [*A characterization of word-representable planar graphs by cyclic orders and partition inequalities*](paper.pdf)

Adam Henriksson · Revised 25 December 2026

**Start with [Blocks.lean](PlanarWords/Blocks.lean) and [Result.lean](PlanarWords/Result.lean).** The theorem `PW.Paper.block_criterion` begins with a finite simple graph admitting a spherical rotation system. For every such graph it gives a decomposition into blocks and terminal pieces. For any valid decomposition it characterizes the realizable triangle signs and proves that a representing word exists exactly when some prescription passes. The word is a list of vertices of the original graph.

## Build and check

Use Git, elan and Python 3.10 or later. Run these commands in the directory containing this file.

```sh
lake exe cache get
python3 verify.py --replay
```

The cache command is optional and saves time compiling Mathlib. The first run needs access to the Lean toolchain and the repositories in [lake-manifest.json](lake-manifest.json). Keep the manifest in place to use the pinned revisions. The Python verification scripts use the standard library. Run `python3 verify.py` for the build, audit, guarded examples and combined kernel replay. The `--replay` option also runs the toolchain checker separately on each proof module.

To run the build, audit, examples and individual module checks manually, use the commands below. The combined replay is included in `verify.py`.

```sh
lake build PlanarWords
lake env lean Audit.lean
lake env lean Demo.lean
lake env python3 replay.py
```

* [PlanarWords.lean](PlanarWords.lean) imports the project. Its local import closure includes every source file under `PlanarWords/` and `PaperLib/`.
* [Audit.lean](Audit.lean) prints the axioms of the main results and supporting theorems. [verify.py](verify.py) checks name coverage, the source import closure and the axiom lists. Its allowed set is `propext`, `Classical.choice` and `Quot.sound`.
* [Demo.lean](Demo.lean) executes guarded examples and checks the prism and seven-vertex results. The general theorems do not depend on these examples.
* [ReplayProject.lean](ReplayProject.lean) loads only external imports into the initial environment, confirms that no local module has been imported, and submits all local mathematical declarations to Lean's kernel in dependency order. It also walks the transitive dependencies of every replayed declaration to check the axiom set.
* [replay.py](replay.py) invokes the toolchain's `leanchecker` in a fresh process for every local proof module. This repeats kernel checking with the Lean toolchain. The script reports the result for each module.

## Verification

The full check covers 105 PlanarWords modules and six PaperLib modules. The import root contains no proofs. The audit checks 100 named declarations. The combined replay verified 4,674 declarations, reaching only `propext`, `Classical.choice` and `Quot.sound`. The compiler generated 20 additional runtime helpers with names ending in `_unsafe_rec` or `_impl`. The kernel accepted the mathematical declarations with those helpers excluded from the replay environment.

## Reading the results

| Question | Lean declaration | Source |
| --- | --- | --- |
| Do the specified block and triangle splits exist? | `PW.Plane.blocks`, `PW.TwoConnected.dissect` | [Blocks](PlanarWords/Blocks.lean), [Dissection](PlanarWords/Dissection.lean) |
| What does passing mean? | `PW.Paper.passes`, `PW.Inequalities` | [Paper](PlanarWords/Paper.lean), [Proposition](PlanarWords/Proposition.lean) |
| Which signs are realized? | `PW.Paper.realization` | [Result](PlanarWords/Result.lean) |
| Does any word exist? | `PW.Paper.block_criterion`, `PW.Paper.word_iff_partitions` | [Blocks](PlanarWords/Blocks.lean), [Result](PlanarWords/Result.lean) |
| Can real weights replace the orientations? | `PW.Paper.corollary_seven`, `PW.Paper.real_weights` | [LeftWeights](PlanarWords/LeftWeights.lean), [Result](PlanarWords/Result.lean) |
| Why are arbitrarily many parts necessary? | `PW.Paper.sharpness`, `PW.Paper.Witness` | [Result](PlanarWords/Result.lean), [Witness](PlanarWords/Witness.lean) |
| Does the reversed prescription behave the same way? | `PW.Wheel.reverse_smaller`, `PW.Wheel.reverse_deficit` | [WheelExact](PlanarWords/WheelExact.lean) |
| Can we decide this from adjacency alone? | `PW.Distance.decideGraph_correct` | [Tabulated](PlanarWords/Tabulated.lean) |
| How many operations are needed? | `PW.Paper.fixed_signs`, `PW.Paper.recognition_time` | [Polynomial](PlanarWords/Polynomial.lean) |

Run `lake env lean Statements.lean` to print the definitions and the formal hypotheses and conclusions.

The [proof guide](PROOF_GUIDE.md) maps the manuscript’s notation, numbered results and appendices to the source files.

## Scope

* Planarity uses the combinatorial definition by vertex rotations and Euler's equality. The development proves the face and dual properties it needs from that definition. A comparison with arbitrary topological drawings in Euclidean space lies outside the formalization.
* The recognition bound in Appendix B counts arithmetic, relation tests and table operations in the specified evaluation model. The executable is a reference implementation with a large polynomial bound. The operation count gives no wall-clock guarantee for the Lean evaluator.
* Theorem 8 constructs a graph on `3t+1` vertices for every `t ≥ 3`. Both singleton formulas are in [WheelExact](PlanarWords/WheelExact.lean). The finite examples and census are documented in the [computational supplement](Checks/README.md).

## Provenance

The six files under `PaperLib/` come from [Google DeepMind's formal-papers repository](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib) at commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`. The [Apache 2.0 license](licenses/Apache-2.0.txt) is included. They provide the existing Lean development of word-representability and the semi-transitive orientation theorem. The files under `PlanarWords/` develop the planar results and the algorithms for this project. The toolchain is pinned to Lean 4.36.0.
