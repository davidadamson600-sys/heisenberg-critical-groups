# Verification record for version 1.0.0

The formal claim is an isomorphism for the actual primary subgroup of the integer reduced-Laplacian cokernel. Its only mathematical inputs are a prime $p$, a proof that $5\le p$ and a twist $t\in\mathbb F_p$. The tree count uses all spanning subgraphs that are trees in Mathlib's sense.

## What was rerun on 9 December 2026

| Check | Result | Evidence |
| --- | --- | --- |
| Fresh project build | All 208 modules in the root import closure built | [Build transcript](clean-build.txt) |
| Separate main-file elaboration | Exit status 0 | [Verification transcript](verification.txt) |
| Original `#print axioms` commands | 1,718 of 1,718 passed | [Audit source](../Heisenberg/Audit.lean) and [results](verification.txt) |
| Independent manuscript statements | All seven elaborated and passed their axiom checks | [Source](Manuscript.lean) and [results](supplement.txt) |
| Proof dependencies | The group proof uses the tree valuation. The tree valuation is independent of the named classification and exponent theorems | [Driver](../scripts/Dependencies.lean) and [results](supplement.txt) |
| Lean kernel replay | 5,783 declaration checks in 37 batches across 208 modules | [Replay transcript](kernel-replay.txt) |
| Small examples | All 12 twists at 5 and 7, and all eight transfer rows with their reflections | [Results](examples.txt) |
| Upstream source identities | Lean, Mathlib and eight transitive packages checked against the Git trees of the pinned commits | [Source roots](source-trees.json) and [results](source-tree-check.txt) |

These are new local runs. No success in this table rests solely on a supplied transcript. The initial archive's 220 checksums passed. The released core Lean files, finite certificates, original audit and replay drivers, dependency manifest and toolchain pin retain their original bytes. The supplemental files were elaborated separately against the fresh build. Build job numbers and execution order can vary. Host-platform information has been removed from the version banner in the published log.

**Scope.** The project build started without any project object files. It ran on the same host used during development, using a source build of Lean 4.19.0 and existing build products for dependencies. Temporary Lake path overrides selected local source snapshots. The effective search path contained only those dependencies, the fresh project build and the Lean distribution. No path override is part of this release. The rebuild did not bootstrap a new compiler or build all of Mathlib again. No second-machine or hosted CI result is implied.

**Source comparison.** The Lean and Mathlib release tags resolved to the commits below. The local source trees were hashed using Git's blob and tree formats, excluding the top-level Git and Lake administrative directories and Lean's build directory. One local dependency copy had materialized the Batteries documentation symlink `docs/README.md` as a regular file identical to `README.md`. Its other paths matched upstream, including all Lean and configuration files. The original download retained the symlink and matched the complete published tree. The Batteries line in the source report refers to that original download. These checks establish source correspondence, without attesting to the provenance of already compiled dependencies.

**Diagnostics.** The fresh build emitted 36 warnings. Twelve concern tactic style and 23 concern unused section variables. In `LastMultiplicity.lean` one warning reports that exponent 501 exceeds a simplification threshold. The term remains symbolic. Lean completed elaboration and kernel replay. The transcript retains those diagnostics.

## Reproduce from a clean directory

Use a case-sensitive Linux filesystem for the closest match to hosted CI. The proof also ran locally on macOS. Install Git, Python 3.9 or later, [elan](https://lean-lang.org/install/) and the usual system build tools. The checking scripts use only the Python standard library. Network access is required to obtain the toolchain and packages on a new machine.

| Component | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.19.0`, release commit `6caaee842e9495688c1567e78c0e68dbb96942aa` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Transitive dependencies | All eight commits are specified in [lake-manifest.json](../lake-manifest.json) |

Run in the directory containing `lakefile.toml`. Use a fresh checkout or unzip the release into an empty directory. Keep the supplied manifest.

```sh
export LEAN_NUM_THREADS=2
export REPLAY_JOBS=2
python3 -B scripts/preflight.py --hashes
elan toolchain install "$(cat lean-toolchain)"
lake env lean --version
python3 -B scripts/source_trees.py
python3 -B scripts/cache.py
python3 -B scripts/verify.py
python3 -B scripts/supplement.py
lake env python3 -B scripts/replay.py
python3 -B scripts/examples.py
```

- `preflight.py --hashes` checks the entire release inventory except `SHA256SUMS` itself, Git, Lake and Python cache directories. It also rejects known proof placeholders, native decision shortcuts and unapproved options, verifies the import closure and compares the literal audit file with the generated list. It is a static guardrail. The actual proof checks follow.
- `lake env lean --version` resolves the dependencies from the committed manifest. `source_trees.py` independently checks clean source snapshots. It expects Git-compatible executable bits and symlinks. Pass one or more `NAME=DIRECTORY` arguments to inspect a specific source tree, including `lean4` if you have a source checkout. The default covers the nine Lake packages.
- `cache.py` requests the Mathlib cache for the project's direct imports and their prerequisites. Skip this optional step to compile dependencies locally. On a memory-constrained machine set both environment variables to 1.
- `verify.py` runs `lake build`, then `lake env lean Heisenberg/Main.lean` and `lake env lean Heisenberg/Audit.lean` as separate processes. Missing output or a nonzero exit causes failure. The report parser permits only `propext`, `Classical.choice` and `Quot.sound`. Of the original 1,718 reports, 142 list no axioms. The other 1,576 list subsets of these three.
- `supplement.py` separately checks the seven declarations in `verification/Manuscript.lean`. Its diagnostic dependency inspection traverses Lean's compiled declaration graph. It checks for named inputs and rejects the listed reverse dependencies. The diagnostic program supplies no premise to the proof.
- `replay.py` computes the full import closure of the root, excluding the standalone audit file. It reads compiled objects as data, rejects new logical axioms, imports each batch's dependencies and checks that the targets are absent before calling `Lean.Environment.replay`. The driver checks that all replayed names are present. Replay uses Lean's own kernel. It excludes unsafe and partial implementation declarations, as Lean replay does. Batch counts are declaration checks, not a count of distinct named mathematical theorems.
- `examples.py` is an independent numerical check and has no role in the Lean proof.

The [GitHub Actions workflow](../.github/workflows/lean.yml) starts on a fresh Linux runner. A successful run requires the proof checks and kernel replay to pass. Inspect the run for the relevant commit or tag. GitHub can require sign-in for detailed hosted logs. The transcripts linked above are part of the release itself.

## A map of the argument

Paths in this table are relative to [Heisenberg/](../Heisenberg/). The [comparison notes](../paper/notes.md) discuss where the formal route differs from the manuscript.

| Subject | Entry points | What is proved |
| --- | --- | --- |
| Graph and primary group | `Graph`, `Neighbors`, `Connectivity`, `Primary`, `GraphOrder` | Symmetric adjacency, six distinct neighbors, connectivity, integer reduction at the origin, finiteness and the order criterion |
| Spanning trees | `Kirchhoff`, `TreeProduct`, `TreeValuation`, `UniformTree` | Rooted choices correspond to undirected trees. The product and integral valuation give the closed tree formula |
| Arithmetic exceptions | `Arithmetic`, `Residues`, `CyclicEvaluation` | The square criterion, two solutions in the stated classes, the special numerator at 19 and exact finite orders |
| Integral comparison | `GraphPairings`, `IntegralLayers`, `CentralIntegral`, `ComparisonExists` | The inverse pairing is evaluated on the actual lattice after clearing denominators. Comparison data are constructed |
| Central rank and mixed terms | `TraceBoundary`, `GraphMiddle`, `CentralGraph`, `CentralRank`, `SplitMinor` | The mixed terms are controlled. Upper and lower bounds agree at $(s-1)^2$ |
| Classification | `GraphAssembly`, `FiveLayers`, `InvariantFactors`, `Main` | The order and the two images yield the three factors, with a separate treatment at 5 and a uniqueness proof |
| Exponent and twist dependence | `Exponent`, `Twist`, `Main` | Exact exponent, exclusion of higher factors, reflection and the isomorphism criterion |

The main entry points are `Heisenberg.classification`, `Heisenberg.classificationEquiv` and `Heisenberg.uniform_classification`. See also `Heisenberg.multiplicities_unique`, `Heisenberg.primary_exponent`, `Heisenberg.exceptional_count`, `Heisenberg.exceptional_19`, `Heisenberg.isomorphic_iff_exceptional` and `Heisenberg.spanning_tree_closed_formula`. The choice of a representative equivalence is noncomputable.

## Repacking

Run `python3 -B scripts/package.py` in an unmodified release directory to create a ZIP in its parent. The output must not already exist. The archive uses fixed paths, timestamps, permissions and empty extra fields. Different compression libraries may produce different container hashes. Compare the extracted files against `SHA256SUMS` for a platform-independent content check. The ZIP's own checksum belongs beside the archive and is not included recursively.
