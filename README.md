# The p-primary critical group of a twisted Heisenberg Cayley graph

**AI-generated mathematical research · Experiment of 8–9 December 2026 · Version 1.0.0**

Artificial intelligence under human direction carried out most of the mathematical investigation, proof development, manuscript preparation and Lean 4 formalization. The repository owner organized the experiment and publishes the results. The organizer claims no personal authorship of the mathematical proof.

This work has **not undergone academic peer review**. The purpose of this release is to support independent verification, criticism, correction and further research. A preliminary literature search found no earlier uniform classification for this family. That assessment remains open to revision and does not establish historical priority.

[Read the manuscript](paper/manuscript.pdf) · [Inspect the main theorem](Heisenberg/Main.lean) · [Check the proof](verification/README.md) · [Read the literature review](literature/review.pdf)

## Abstract

For every prime $p\ge 5$ and every $t\in\mathbb F_p$, this project determines the full $p$-primary critical group of a six-regular Heisenberg Cayley graph. Its exponent is exactly $p^3$. Two exceptional twists occur when 6 is a square modulo $p$, with a further change at $p=19$. A separate computation determines the $p$-adic valuation of the number of spanning trees.

The tree count gives the order of the group. To determine how that order splits into cyclic factors, the proof studies the inverse Laplacian on an integral lattice. In particular, a calculation with central differences accounts for the change in the number of cyclic factors of order $p^2$.

## Graph and group

The vertices are triples in $\mathbb F_p^3$. From $(x,y,z)$ add **undirected** edges to

$$
(x+1,y,z),\quad (x,y+1,z+x),\quad (x+1,y+1,z+x+t).
$$

Let $R$ be the matrix obtained by deleting the row and column of the origin from the integer Laplacian $6I-A$. Take $K_p$ to be the subgroup of $\mathbb Z^{p^3-1}/R\mathbb Z^{p^3-1}$ killed by some power of $p$.

## Classification

Set $g=2$ when $p\equiv2\pmod 3$ and $g=10$ when $p\equiv1\pmod 3$. A twist is **exceptional** when $2(2t-1)^2=3$ in $\mathbb F_p$. The following table defines the depth $s$ and all three multiplicities.

| Case | $s$ | $m_1$ | $m_2$ | $m_3$ |
| --- | ---: | ---: | ---: | ---: |
| Ordinary twist | 2 | $p^2-p-1$ | $2p-1-g$ | $g$ |
| Exceptional twist, $p\ne19$ | 4 | $p^2+p-17$ | $2p+7-g$ | $g$ |
| Exceptional twist, $p=19$ | 6 | 369 | 51 | 10 |

There is an additive group isomorphism

$$
K_p \cong (\mathbb Z/p\mathbb Z)^{m_1}
 \oplus (\mathbb Z/p^2\mathbb Z)^{m_2}
 \oplus (\mathbb Z/p^3\mathbb Z)^{m_3}.
$$

There are no higher factors. Since $m_3>0$, the exponent is exactly $p^3$. The exceptional twists exist precisely for $p\equiv 1,5,19,23\pmod{24}$ and form a pair $t,1-t$. At a fixed prime, the groups for two twists are isomorphic exactly when both twists have the same exceptional status.

For the number $\tau$ of undirected spanning trees, the independent valuation calculation gives

$$
v_p(\tau)=p^2+(s+1)p+g-3=m_1+2m_2+3m_3.
$$

For example, at $p=19$ the ordinary triple is $(341,27,10)$ and the valuation is 425. The two twists $4,16$ give $(369,51,10)$ and valuation 501.

## Verification

A fresh local build compiled 208 project modules. A separate invocation of Lean elaborated `Heisenberg/Main.lean`. All 1,718 original axiom reports and seven additional manuscript checks used only subsets of `propext`, `Classical.choice` and `Quot.sound`. Lean kernel replay completed 5,783 declaration checks.

The run used the same host, a source build of Lean 4.19.0 and previously built dependencies. The release includes [the transcripts and limitations](verification/README.md). The [GitHub Actions workflow](.github/workflows/lean.yml) runs a separate Linux build. Its result must be checked for the exact commit under **Actions → Lean verification**. The local reports alone say nothing about the outcome of a hosted run.

From a clean checkout with Git, Python 3.9 or later and [elan](https://lean-lang.org/install/) installed, run the following commands.

```sh
python3 -B scripts/preflight.py --hashes
elan toolchain install "$(cat lean-toolchain)"
python3 -B scripts/cache.py
python3 -B scripts/verify.py
python3 -B scripts/supplement.py
lake env python3 -B scripts/replay.py
python3 -B scripts/examples.py
```

The cache is optional. The remaining checks can build dependencies from source. The [verification guide](verification/README.md) describes lower-memory settings, dependency pins and the proof structure.

## Using the theorem

```lean
import Heisenberg

open Heisenberg

example {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    Nonempty (Primary p t ≃+
      ((Fin (m₁ t) → ZMod p) × (Fin (m₂ t) → ZMod (p^2)) ×
        (Fin (m₃ p) → ZMod (p^3)))) :=
  classification hp t
```

`classificationEquiv hp t` selects an additive equivalence by classical choice. It is noncomputable. The [manuscript comparison](verification/Manuscript.lean) checks the coordinate moves, the reduced matrix and the compact multiplicity formulas.

## Prior work, citation and reuse

Wang and Feng wrote down the same connection set in a symmetry argument in 2017. The [literature review](literature/review.pdf) gives the parameter conversion, compares the arithmetic with earlier results and explains the limits of the search.

Please cite *Heisenberg Critical Groups Project, The p-primary critical group of a twisted Heisenberg Cayley graph*, version 1.0.0, with the release URL and commit when available. The project name is a citation label. [CITATION.cff](CITATION.cff) describes the software.

The [licensing notice](LICENSE) applies 0BSD to original code and CC0 1.0 to original written material to the extent of the publisher’s available rights. Third-party material keeps its existing terms. Reports of errors are welcome. Please include a precise claim or Lean declaration and, for build failures, the version and a minimal reproduction without credentials or personal paths.
