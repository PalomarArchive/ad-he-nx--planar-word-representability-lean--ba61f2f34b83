# Sources and attribution

Adam Henriksson, [A characterization of word-representable planar graphs by cyclic orders and partition inequalities](paper.pdf), revised 25 December 2026.

The manuscript and original contributions are available under [CC BY 4.0](LICENSE). The six files in [PaperLib](PaperLib), the word definitions reproduced in [Challenge.lean](Challenge.lean) and the corresponding orientation definitions adapted there retain the upstream [Apache 2.0 licence](licenses/Apache-2.0.txt).

## Source material

The reference text is the revised PDF. The [source inventory](provenance/sources.tsv) records the archive path, SHA-256 digest and status of each Lean file. The computational supplement is unchanged.

| Input | SHA-256 |
| --- | --- |
| Henriksson-Planar-Word-Representability.pdf | `5ba494107212552ab26d5f644fc2dacfedc99234397fbbca345999112007ff05` |
| Henriksson-Planar-Word-Representability.zip | `7a9b412c821d8d45b2944958cd2cd9c92dbc4ef937fd06f409858e6a7def5f11` |

The [Formal Papers Authors’ development](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib) supplies the six PaperLib modules. These include the proof of the Halldórsson–Kitaev–Pyatkin characterization by semi-transitive orientations. The PlanarWords modules develop the planar criterion, the two partition inequalities, the cycle formulation, the obstruction family and the recognition algorithm. References [15], [21], [23] and [42] in the manuscript give the mathematical background. The [earlier near-triangulation project](https://github.com/ad-he-nx/word-representable-near-triangulations-lean) treats a different criterion and supplies no code to this comparison.

## Changes for the comparison

The repository retains Lean 4.36.0 and the dependency commits in the [original manifest](provenance/original-lake-manifest.json). The [original Lake file](provenance/original-lakefile.toml) used release tags. The current Lake file names those commits directly and adds the Challenge and Solution targets.

* [Sphere](PlanarWords/Sphere.lean) gives the proof of `mem_darts` directly from membership in a filtered product. [Blocks](PlanarWords/Blocks.lean) uses two successor steps for the bound on an exempt leaf. This avoids module-specific helper names in the statements.
* [Dissection](PlanarWords/Dissection.lean) lists the join case first when counting splits. This keeps the recursion distinct from the recursion over face tests when both occur in one file.
* [ReplayProject](ReplayProject.lean) uses Lean’s module header and exports the verification entry point. It is separate from the proof imports.
* The standalone statements reproduce the necessary definitions. The Solution uses the [block criterion](PlanarWords/Blocks.lean), expands the ranked orientation as a binary relation, derives the face-weight formulation from a labelled embedding and packages the [explicit examples](PlanarWords/Result.lean) as an existence theorem for every `t ≥ 3`.

## Use of AI tools

GPT-6.2 Astra made the main contribution to the proof. AI tools also assisted with the research, programming, Lean formalization and writing. The preparation and verification of this edition used OpenAI Codex. The results have not been independently peer reviewed.

#### Preprint versions

[Zenodo v2](https://zenodo.org/records/25616837) · [Zenodo v1](https://zenodo.org/records/24387519)
