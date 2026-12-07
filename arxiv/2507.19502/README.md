# Formalization of *A Series Involving a Product of Four Consecutive Harmonic Numbers* (`arXiv:2507.19502`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wilson J. Chen and Vincent Nguyen, *A Series Involving a Product of Four Consecutive Harmonic Numbers* (`arXiv:2507.19502`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All definitions, partial-fraction decompositions, auxiliary subseries evaluations ($\mathcal{S}_1, \dots, \mathcal{S}_{13}$), main closed-form evaluation, and conditional equivalences in `main.tex` (`arXiv:2507.19502`) were verified without mathematical discrepancy.

## Source & Attribution

- **Title**: *A Series Involving a Product of Four Consecutive Harmonic Numbers*
- **Author(s)**: Wilson J. Chen, Vincent Nguyen
- **Copyright**: Copyright © 2025 Wilson J. Chen, Vincent Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19502 (`arXiv:2507.19502v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The Furdui–Sîntămărian conjecture (`Papers.arxiv_2507_19502.FurduiSintamarianConjectureAt`, `Papers.arxiv_2507_19502.FurduiSintamarianConjecture`) and the Chowla–Milnor conjecture (`HurwitzZeta.ChowlaMilnorConjectureAt`, `HurwitzZeta.ChowlaMilnorConjecture` from `PaperLib.NumberTheory.LSeries.ChowlaMilnor`) are formalized as explicit `Prop` predicates and appear strictly as hypotheses in conditional theorems relating them.

## Module Structure

All declarations for the paper reside inside `namespace Papers.arxiv_2507_19502` and are re-exported by `Papers/arxiv_2507_19502.lean`:

- [`Papers/arxiv_2507_19502/Expansion.lean`](Papers/arxiv_2507_19502/Expansion.lean) (Section 1 Equation `\eqref{Consecutive3}`, Section 2 Lemma `ExpandConsecutiveProd` & Theorem `MainProposition` decomposition):
  - Defines `fourConsecHarmonicTerm` ($\mathscr{H}_k = \frac{H_k H_{k+1} H_{k+2} H_{k+3}}{k(k+1)(k+2)(k+3)}$) and proves its 40-term partial-fraction expansion into $H_{k+m}^\ell / (k+m)^n$ terms (`fourConsecHarmonicTerm_eq`, `fourConsecHarmonicTerm_succ_eq`).
  - Defines the thirteen constituent subseries sequences `subseriesTerm1` through `subseriesTerm13`, proves their telescoping difference identities (`subseriesTerm4_eq` through `subseriesTerm7_eq`, `subseriesTerm13_eq`), and decomposes `fourConsecHarmonicTerm` into a rational linear combination of the thirteen sequences (`fourConsecHarmonicTerm_eq_subseries`, `fourConsecHarmonicTerm_succ_eq_subseries`).
  - Defines `threeConsecHarmonicTerm` and proves its telescoping and Euler-sum decomposition (`threeConsecHarmonicTerm_eq`, `threeConsecHarmonicTerm_succ_eq`).
- [`Papers/arxiv_2507_19502/Subseries.lean`](Papers/arxiv_2507_19502/Subseries.lean) (Section 1 Equation `\eqref{Consecutive3}`, Section 2 Lemmas `ReIndexZetaLemma`, `TelescopingLemma`, `ReIndexEulerSummLemma`, `PowerEulerSumLemma`):
  - Proves summability and exact closed-form evaluations for all thirteen auxiliary subseries $\mathcal{S}_1, \dots, \mathcal{S}_{13}$ (`tsum_subseriesTerm1` through `tsum_subseriesTerm13`).
  - Evaluates the three-factor consecutive harmonic series $\sum_{k=1}^\infty \frac{H_k H_{k+1} H_{k+2}}{k(k+1)(k+2)} = -\frac{1}{2}\mathrm{Re}\,\zeta(2) + \frac{5}{4}\mathrm{Re}\,\zeta(3) + \frac{5}{8}\mathrm{Re}\,\zeta(4)$ (`tsum_threeConsecHarmonicTerm_succ`, `tsum_threeConsecHarmonicTerm`).
- [`Papers/arxiv_2507_19502/MainTheorem.lean`](Papers/arxiv_2507_19502/MainTheorem.lean) (Section 1 Conjecture `FurduiSintConjecture`, Section 2 Theorem `MainProposition`, Equation `\eqref{Zeta2Zeta3Series}`, Conjecture `ChowlaMilnorConjecture`, Proposition `GunProposition`):
  - Proves summability and evaluates the main series $\sum_{k=1}^\infty \frac{H_k H_{k+1} H_{k+2} H_{k+3}}{k(k+1)(k+2)(k+3)} = -\frac{4}{9}\mathrm{Re}\,\zeta(2) - \frac{1}{6}\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) - \frac{7}{24}\mathrm{Re}\,\zeta(3) + \frac{191}{144}\mathrm{Re}\,\zeta(4) + \frac{1}{2}\mathrm{Re}\,\zeta(5)$ (`tsum_fourConsecHarmonicTerm_succ`, `tsum_fourConsecHarmonicTerm`).
  - Establishes the two factored presentations grouping $\mathrm{Re}\,\zeta(2)$ and $\mathrm{Re}\,\zeta(3)$ and proves the irrationality of both resulting coefficients (`irrational_fourConsec_zeta2_coeff`, `irrational_fourConsec_zeta3_coeff`) via Apéry's theorem and the irrationality of $\zeta(2)$.
  - Formalizes `FurduiSintamarianConjectureAt` and `FurduiSintamarianConjecture`, verifies the $q = 1$ and $q = 2$ cases (`furduiSintamarianConjectureAt_one`, `furduiSintamarianConjectureAt_two`), proves that `FurduiSintamarianConjectureAt 3` is equivalent to $\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) \in \mathrm{span}_{\mathbb{Q}}\{\mathrm{Re}\,\zeta(2), \mathrm{Re}\,\zeta(3), \mathrm{Re}\,\zeta(4), \mathrm{Re}\,\zeta(5)\}$ (`furduiSintamarianConjectureAt_three_iff_mem_span`), and connects this criterion to rational $\pi^{2n+1}$ multiples, the Chowla–Milnor conjecture, and the Gun–Murty–Rath equivalence at modulus $4$ (`gun_murty_rath_proposition`).

## Supporting Library Modules

- `PaperLib.NumberTheory.Harmonic.AuYeung`: Euler's general linear Euler-sum formula for $S_{1,n}$ ($n \ge 2$), Au-Yeung's quadratic series $\sum_{k=1}^\infty (H_k/k)^2 = \frac{17}{4}\mathrm{Re}\,\zeta(4)$, and the two-factor consecutive harmonic product series $\sum_{k=1}^\infty \frac{H_k H_{k+1}}{k(k+1)} = \mathrm{Re}\,\zeta(2) + 2\mathrm{Re}\,\zeta(3)$.
- `PaperLib.NumberTheory.Transcendental.Apery` (building on `BeukersIntegral`): transcendence and irrationality of $\mathrm{Re}\,\zeta(2) = \pi^2/6$ and Beukers' triple-integral proof of Apéry's theorem ($\mathrm{Re}\,\zeta(3)$ is irrational).
- `PaperLib.NumberTheory.LSeries.ChowlaMilnor`: canonical Chowla–Milnor predicates `HurwitzZeta.ChowlaMilnorConjectureAt` and `HurwitzZeta.ChowlaMilnorConjecture`, the subspace `HurwitzZeta.chowlaMilnorSpace`, and the Gun–Murty–Rath equivalence at modulus $4$.
