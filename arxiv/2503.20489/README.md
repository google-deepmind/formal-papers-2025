# On some properties of probability kernels (`arXiv:2503.20489`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hristo Sariev, *On some properties of probability kernels* (`arXiv:2503.20489v1`, submitted 2025-03-26).

## Formalization Notes

Reference source: Hristo Sariev, *On some properties of probability kernels*, `arXiv:2503.20489v1` (`proper_rcd.tex`).

### 1. Characterization of Stationarity and Reversibility in Example 7

- **Source location**: Section 2 (Relations), Example 7 (`proper_rcd.tex`, lines 275–279).
- **Statement in source**: On $\mathbb{X} = \{1, 2, 3\}$ with transition matrix
  $$R = \begin{bmatrix} 1 & 0 & 0 \\ 0 & \frac{1}{2} & \frac{1}{2} \\ 0 & \frac{1}{2} & \frac{1}{2} \end{bmatrix},$$
  the source states:
  > "On the other hand, it is easily seen that $R$ will not satisfy `(R)` unless $\nu$ is uniform on $\mathbb{X}$; in fact, $R$ will not satisfy `(S)` unless $\nu$ is uniform on $\mathbb{X}$."
- **Note**: Requiring $\nu$ to be uniform on $\mathbb{X}$ is strictly stronger than necessary. Direct calculation shows that for any probability measure $\nu$ on $\mathbb{X}$,
  $$(\nu R)(\{1\}) = \nu(\{1\}), \qquad (\nu R)(\{2\}) = (\nu R)(\{3\}) = \frac{\nu(\{2\}) + \nu(\{3\})}{2},$$
  so $R$ satisfies `(S)` with respect to $\nu$ if and only if $\nu(\{2\}) = \nu(\{3\})$, and $R$ satisfies `(R)` with respect to $\nu$ under the exact same condition $\nu(\{2\}) = \nu(\{3\})$. In particular, any convex combination $p\,\delta_1 + (1 - p)\,\frac{\delta_2 + \delta_3}{2}$ ($p \in [0, 1]$) satisfies both `(S)` and `(R)` without being uniform when $p \neq \frac{1}{3}$.
- **Formalized counterexample & adjusted formulation** (in [`Papers/arxiv_2503_20489/Relations.lean`](Papers/arxiv_2503_20489/Relations.lean), using 0-indexed `Fin 3`):
  - `Papers.arxiv_2503_20489.blockThreeKernel_invariant_and_isReversible_dirac_zero` proves that the non-uniform Dirac measure $\delta_0$ (corresponding to $\delta_1$ on $\{1, 2, 3\}$) satisfies both `(S)` (`Kernel.Invariant`) and `(R)` (`Kernel.IsReversible`) for `ProbabilityTheory.Kernel.blockThreeKernel`.
  - `Papers.arxiv_2503_20489.blockThreeKernel_invariant_iff` and `Papers.arxiv_2503_20489.blockThreeKernel_isReversible_iff` prove the exact necessary and sufficient condition $\nu(\{1\}) = \nu(\{2\})$ on `Fin 3` (corresponding to $\nu(\{2\}) = \nu(\{3\})$ on $\{1, 2, 3\}$).
  - `Papers.arxiv_2503_20489.blockThreeKernel_not_invariant_and_not_isReversible_dirac_one` exhibits $\delta_1$ on `Fin 3` (corresponding to $\delta_2$ on $\{1, 2, 3\}$) as a witness failing both `(S)` and `(R)`, confirming the intended separating conclusion of Example 7 that `(T)` with respect to $\sigma(R)$ alone does not imply `(S)` or `(R)`.

## Source & Attribution

- **Title**: *On some properties of probability kernels*
- **Author(s)**: Hristo Sariev
- **Copyright**: Copyright © 2025 Hristo Sariev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20489 (`arXiv:2503.20489v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, lemmas, remarks, and separating examples from Sections 1–4 of `arXiv:2503.20489v1`, verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific definitions and results live inside `namespace Papers.arxiv_2503_20489` on top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.Kernel`, `ProbabilityTheory.Kernel.Invariant`, `ProbabilityTheory.Kernel.IsReversible`, `ProbabilityTheory.Kernel.IsProper`, `ProbabilityTheory.condExpKernel`, `ProbabilityTheory.Kernel.sigmaAlgebra`, `MeasurableSpace.IsCountablyGeneratedUnder`, and `MeasurableSpace.IsCountablyPartitionGeneratedUnder`).

## Module Map

- [`Papers/arxiv_2503_20489.lean`](Papers/arxiv_2503_20489/): top-level umbrella importing all modules below.
- [`Papers/arxiv_2503_20489/Defs.lean`](Papers/arxiv_2503_20489/Defs.lean): Section 1 standing conditions `(S)`, `(SC)`, `(R)`, `(SR)`, `(P)`, `(T)`, `trimSelfKernel`, `IsRegCondDistrib`, `canonicalRCD`, basic implications (`(SR) ⇒ (SC)`, `(T) ⇒ (P)`, `(P) ⇒ (T)` under measurable atoms), and existence, reversibility, stationarity, self-reversibility, and $\nu$-a.e. uniqueness of regular conditional distributions.
- [`Papers/arxiv_2503_20489/Introduction.lean`](Papers/arxiv_2503_20489/Introduction.lean): Section 1, Proposition 1, proving the equivalence of `(i)` $\mathcal{G}$ being countably generated under $\nu$, `(ii)` $\nu(\cdot \mid \mathcal{G})$ satisfying `(P)`, and `(iii)` $\nu(\cdot \mid \mathcal{G})$ satisfying `(T)`.
- [`Papers/arxiv_2503_20489/Relations.lean`](Papers/arxiv_2503_20489/Relations.lean): Section 2, proving Lemma 2 and its unnumbered remark under `(SC)`, Lemma 3, Theorem 4, Example 5 (general countable theorem and 4-state counterexample), Example 6 (Berti–Rigo improper r.c.d. on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$), and Example 7 (3-state block-diagonal kernel and its sharp stationarity/reversibility characterization).
- [`Papers/arxiv_2503_20489/Characterization.lean`](Papers/arxiv_2503_20489/Characterization.lean): Section 3, proving Lemma 8, Theorem 9 (characterization and $\nu$-essential uniqueness of r.c.d.s given $\nu$-countably generated sub-$\sigma$-algebras), the unnumbered Remark following Theorem 9 (invariant measure $\pi = \nu R$), the countable partition conditional distribution formula (Eq. (5), `R x = cond ν [x]_G` and series expansion) and a.e. absolute continuity $R_x \ll \nu$, and Theorem 10.
- [`Papers/arxiv_2503_20489/ProperRCDs.lean`](Papers/arxiv_2503_20489/ProperRCDs.lean): Section 4, constructing a concrete standard Borel witness for the unnumbered Remark (Borel–Kolmogorov paradox) and proving Proposition 11 (parts (i)–(iii)).
- `## Formalization Notes`: notes on discrepancies found in the source preprint during formalization.

## Supporting Library Modules

- `PaperLib.MeasureTheory.MeasurableSpace.Blackwell`: Blackwell's atom theorem on standard Borel spaces, trace $\sigma$-algebra equivalences, and `MeasurableSpace.IsCountablyGeneratedUnder` / `MeasurableSpace.IsCountablyPartitionGeneratedUnder` API.
- `PaperLib.Probability.Kernel.SigmaAlgebra`: kernel-generated $\sigma$-algebra `ProbabilityTheory.Kernel.sigmaAlgebra`, atom characterizations, measurability of $x \mapsto R_x([x]_{\sigma(R)})$, and the 3-state block kernel `ProbabilityTheory.Kernel.blockThreeKernel`.
