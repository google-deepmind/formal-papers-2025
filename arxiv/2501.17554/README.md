# Information Theory for Expectation Measures (`arXiv:2501.17554v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Harremoës, *Information Theory for Expectation Measures*
(`arXiv:2501.17554v1`, source `infoExp.tex`).

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, and scoring-rule results in
Sections 2–4 of `infoExp.tex` (lines 104–638) are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms. In particular, Proposition 3, Theorem 5 (via Sion's minimax theorem), the
general `s`-finite Poisson existence property of Last and Penrose (`Last2017`, Theorem 3.6), Theorem
11 (incorporating the `σ`-finite Poisson divergence identity of Leskelä 2024, Theorem 5), and
Theorem 15 (incorporating the E-variable optimality criterion of Li–Barron 1999, Lemma 4.1 and
Lardy et al. 2024) are proved directly from `Mathlib`, `TauCeti`, and `PaperLib` foundations.

Literal statement discrepancies in the source preprint (the single-text coding identity for
sub-probability coding measures `‖Q‖ < 1`, unused alphabet symbols in real-valued Theorem 5,
non-uniqueness at zero maximum entropy in Theorems 8–9, nonzero mass in Theorem 7, explicit
`s`-finiteness in Lemma 12, and minor typographical slips) are documented with verified
counterexamples and sharp repaired formulations in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Information Theory for Expectation Measures*
- **Author(s)**: Peter Harremoës
- **Copyright**: Copyright © 2025 Peter Harremoës (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17554 (`arXiv:2501.17554v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2501_17554` and are re-exported by
[`Papers/arxiv-2501.17554.lean`](Papers/arxiv_2501_17554/):

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| [`PointKL.lean`](Papers/arxiv_2501_17554/PointKL.lean) | §2, Definition 1 (`infoExp.tex:104–113`) | `pointKL`, `pointKL_sum_le`, `pointKL_tsum_le`, `discreteInfoDiv`, `discreteInfoDiv_eq_zero_iff` |
| [`InfoDivergence.lean`](Papers/arxiv_2501_17554/InfoDivergence.lean) | §2, Definition 2 & Gibbs (`infoExp.tex:118–128`) | `finSigmaDiv`, `infoDiv`, `infoDiv_eq_iSup_partition`, `infoDiv_eq_zero_iff`, `infoDiv_map_le`, `infoDiv_eq_add_restrict_compl`, `infoDiv_eq_discreteInfoDiv` |
| [`InfoDivDecomp.lean`](Papers/arxiv_2501_17554/InfoDivDecomp.lean) | §2, Proposition 3 `prop:Decomp` (`infoExp.tex:129–182`) | `infoDiv_eq_klDiv`, `prop_decomp`, `infoDiv_eq_lintegral_klFun_of_sigmaFinite`, `infoDiv_eq_lintegral_klFun_of_ac`, `infoDiv_toReal_eq_integral_klFun` |
| [`EmpiricalCoding.lean`](Papers/arxiv_2501_17554/EmpiricalCoding.lean) | §3 intro & §3.1, Definition 4 (`infoExp.tex:203–235`) | `IsEmpiricalMeasure`, `SatisfiesKraft`, `SatisfiesKraftExt`, `IsCodingMeasure`, `codingMeasureOfKraft`, `measureEntropy`, `measureEntropyReal`, `concavity_measureEntropyReal`, `sum_neg_log_mul_measureReal_eq`, `measureEntropyReal_le_sum_neg_log`, `measureEntropy_le_totalCodeLengthExt`, `measureEntropy_eq_totalCodeLengthExt_iff`, counterexamples |
| [`MinimaxCoding.lean`](Papers/arxiv_2501_17554/MinimaxCoding.lean) | §3.2–3.3, Theorems 5, 7–10, Definition 6 (`infoExp.tex:237–465`) | `IsPointProcess`, `expectationMeasure`, `empiricalConvexHull`, `thm5_minimax_ext`, `thm5_minimax_real`, `thm7_saddle_characterization_ext`, `thm7_saddle_characterization_real`, `thm8_unique_max_entropy`, `thm8_unique_saddle_ext`, `thm8_unique_code_ext`, `thm8_unique_code_real`, `thm8_unique_saddle_real`, `IsCostStableOn`, `thm9_minimax_eq_minMean_iff`, `thm9_minimax_eq_minMean_iff_eq`, `thm9_minimax_eq_minMean_real_iff`, `thm10_entropy_eq_sub_infoDiv`, `thm10_maxEntropy_iff_minInfoDiv`, `expertPayoff`, `scoringRule_minimax_guarantee`, `scoringRule_bayesian_properness` |
| [`PoissonDivergence.lean`](Papers/arxiv_2501_17554/PoissonDivergence.lean) | §4.1, Theorem 11 `eq:PoissonInter` (`infoExp.tex:471–532`) | `infoDiv_eq_pointKL_univ_add_normalized`, `infoDiv_normalized_eq_mul_infoDiv`, `sfinitePoissonLaw`, `laplaceFunctional_sfinitePoissonLaw`, `isPoissonRandomMeasure_sfinitePoissonLaw`, `isPoissonRandomMeasure_map_eq_sfinitePoissonLaw`, `klDiv_finitePoissonLawOf_eq_klDiv`, `thm11_klDiv_sfinitePoissonLaw`, `thm11_infoDiv_sfinitePoissonLaw`, `thm11_infoDiv_isPoissonRandomMeasure`, `thm11_klDiv_isPoissonRandomMeasure` |
| [`InfoProjection.lean`](Papers/arxiv_2501_17554/InfoProjection.lean) | §4.2, Lemma 12, Proposition 13, Theorem 14 (`infoExp.tex:534–587`) | `setInfoDiv`, `IsInfoProjection`, `pointProcessLaws`, `convex_pointProcessLaws`, `infoDiv_le_infoDiv_pointProcess_poisson`, `lem12_infoDiv_pointProcess_poisson`, `lem12_infoDiv_isPoissonRandomMeasure`, `prop13_setInfoDiv_pointProcessLaws`, `thm14_infoProjection_poisson`, `exists_nontrivial_infoProjection_poisson` |
| [`ReverseInfoProjection.lean`](Papers/arxiv_2501_17554/ReverseInfoProjection.lean) | §4.3, Theorem 15 (`infoExp.tex:589–638`) | `IsRevInfoProjection`, `poissonLaws`, `mem_convexHull_nnreal_iff`, `klDiv_le_of_withDensity_lintegral_le_one`, `poissonDensity`, `step2_eVariable_poisson_le_one`, `thm15_revInfoProjection_poisson`, `thm15_revInfoProjection_finitePoissonLawOf`, `exists_nontrivial_revInfoProjection_poisson` |

## Upstream Carriers & Reused Infrastructure

- **Empirical & coding primitives**: `MeasureTheory.Measure.IsIntegerValued` (`TauCeti`), `ENNReal.expNeg` (`TauCeti`), `InformationTheory.klFun` and `InformationTheory.klDiv` (`Mathlib`), and `shannonEntropyReal` (`PaperLib`).
- **Minimax optimization**: `Sion.exists_isSaddlePointOn` (`Mathlib.Topology.Sion`) and `convexHull` (`Mathlib.Analysis.Convex.Hull`).
- **Poisson point processes**: `IsPoissonRandomMeasure`, `Measure.poissonLaw`, `Measure.finitePoissonLawOf`, `Measure.join`, and Laplace functional uniqueness (`TauCeti.Probability.PointProcess.Poisson.*`, `TauCeti.Probability.RandomMeasure.Determination`).

## Notes on Figures & Prose Remarks

- Figures 1 and 2 (`pasted2.png` and `pasted3.png`, `infoExp.tex:360–375`) are geometric illustrations of entropy level curves tangent and non-tangent to the empirical convex hull face accompanying Theorems 8–9; they introduce no additional definitions or theorem claims.
- The remark in Section 4.1 (`infoExp.tex:501–502`) conjecturing Poisson point processes for `s`-finite valuations on distributive lattices is future-work prose rather than a theorem claim in this paper.
- Minor source discrepancies repaired in the formalization (alongside formal finite-alphabet counterexamples) are listed in [Formalization Notes](#formalization-notes).

## Formalization Notes

Statement discrepancies and typographical notes observed when formalizing Peter Harremoës,
*Information Theory for Expectation Measures* (`arXiv:2501.17554v1`, source
`infoExp.tex`).

### Counterexample-Verified Statement Discrepancies

### 1. Single-text coding identity for sub-probability coding measures (`infoExp.tex:232–235`)

- **Compiled source claim**: For any coding measure $Q$ ($\|Q\| \le 1$) and finite measure $\mu$ on a
  finite alphabet $\mathbb{A}$,
  $$\sum_{a \in \mathbb{A}} \ln\!\left(\frac{1}{Q(a)}\right) \mu(a) = H(\mu) + D(\mu \Vert \|\mu\| \cdot Q) \ge H(\mu)$$
  with equality if and only if $Q = \mu / \|\mu\|$.
- **Discrepancy**: Because $D(\mu \Vert \nu) = \sum_a (\mu(a) \ln(\mu(a)/\nu(a)) - (\mu(a) - \nu(a)))$
  includes the linear mass-difference term $\sum_a (\nu(a) - \mu(a))$, whenever $\mu \ne 0$,
  $\mu \ll Q$, and $\|Q\| < 1$, the right-hand side is strictly smaller than the left-hand side by
  $\|\mu\| (1 - \|Q\|) > 0$.
- **Counterexample (`EmpiricalCoding.lean`)**: `Papers.arxiv_2501_17554.counterexample_line233_coding_identity`
  exhibits $\mu = \delta_0$ and $Q = \frac{1}{2}\delta_0$ on `Fin 2`.
- **Repaired formulation (`EmpiricalCoding.lean`)**:
  `sum_neg_log_mul_measureReal_eq` establishes the exact identity with the missing mass-deficit term:
  $$\sum_{a \in \mathbb{A}} \ln\!\left(\frac{1}{Q(a)}\right) \mu(a) = H(\mu) + D(\mu \Vert \|\mu\| \cdot Q) + \|\mu\|(1 - \|Q\|).$$
  Both the lower bound (`measureEntropyReal_le_sum_neg_log`) and the equality characterization
  (`measureEntropyReal_eq_sum_neg_log_iff`, for $\mu \ne 0$) hold unchanged for all coding measures
  $\|Q\| \le 1$.

### 2. Real-valued length functions in Theorem 5 (`infoExp.tex:255–270`)

- **Compiled source claim**: Let $C$ be the convex hull of finitely many empirical measures on a
  finite alphabet $\mathbb{A}$, and let $\mathcal{L}$ be the set of **real-valued** functions
  $\ell : \mathbb{A} \to \mathbb{R}$ satisfying Kraft's inequality. Theorem 5 asserts the existence
  of a saddle point $(\mu^*, \ell^*, c) \in C \times \mathcal{L} \times \mathbb{R}$.
- **Discrepancy**: If there exists a letter $a \in \mathbb{A}$ with $\mu_\omega(\{a\}) = 0$ for all
  $\omega \in \Omega$, then any real-valued $\ell^* : \mathbb{A} \to \mathbb{R}$ must assign finite
  code length $\ell^*(a) \in \mathbb{R}$ and therefore strictly positive Kraft mass
  $e^{-\ell^*(a)} > 0$ on $a$, preventing Kraft-tight codes on the remaining letters and violating
  the saddle-point lower bound on $\mu^*$. Allowing extended code lengths $\mathbb{A} \to [0, \infty]$
  (as already introduced in Section 3.1, `infoExp.tex:216–217`) or assuming full support removes the
  obstruction.
- **Counterexample (`EmpiricalCoding.lean`)**: `Papers.arxiv_2501_17554.counterexample_thm5_real_literal`
  exhibits $\Omega = \mathrm{Fin}\ 1$, $\mathbb{A} = \mathrm{Fin}\ 2$, and $\mu_0 = \delta_0$, where
  no real-valued saddle point exists.
- **Repaired formulations (`MinimaxCoding.lean`)**:
  - `thm5_minimax_ext`: sharp minimax equilibrium over extended length functions $\ell : \mathbb{A} \to \mathbb{R}_{\ge 0}^\infty$ satisfying `SatisfiesKraftExt`.
  - `thm5_minimax_real`: sharp real-valued minimax equilibrium via `Sion.exists_isSaddlePointOn` under the full-support hypothesis `∀ a : α, ∃ ω : Ω, 0 < (μ ω) {a}`.

### 3. Non-uniqueness at zero maximum entropy in Theorem 8 (`infoExp.tex:336–340`)

- **Compiled source claim**: For the convex hull $C$ of finitely many empirical measures, Theorem 8
  asserts unconditionally that both $\ell^*$ and the maximum-entropy measure $\mu^* \in C$ are
  uniquely determined.
- **Discrepancy**: When $\max_{\nu \in C} H(\nu) = 0$ (for example, on a single-letter alphabet
  $|\mathbb{A}| = 1$ with distinct total frequencies, or when all empirical measures are zero), every
  $\nu \in C$ has $H(\nu) = 0$, so $\mu^*$ need not be unique; and when every $\mu_\omega = 0$,
  every Kraft-admissible $\ell$ attains equilibrium value $c = 0$, so $\ell^*$ is not unique either.
- **Counterexamples (`EmpiricalCoding.lean`)**:
  - `Papers.arxiv_2501_17554.counterexample_thm8_zero_entropy_nonunique_measure` ($\mu_0 = \delta_0$ and $\mu_1 = 2\delta_0$ on `Fin 1`).
  - `Papers.arxiv_2501_17554.counterexample_thm8_zero_entropy_nonunique_length` ($\mu_0 = 0$ on `Fin 2`).
- **Repaired formulations (`MinimaxCoding.lean`)**:
  - `thm8_unique_max_entropy`, `thm8_unique_saddle_ext`, `thm8_unique_code_ext`, and
    `thm8_unique_saddle_real` assume strictly positive maximum entropy
    `0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν`.
  - `thm8_unique_code_real` isolates the source paper's direct midpoint argument for real-valued
    saddle codes under `μstar ≠ 0`.

### 4. Minimax vs. minimum-mean equivalence in Theorem 9 (`infoExp.tex:380–390`)

- **Compiled source claim**: Minimax total code length equals minimum mean code length with respect
  to $P$ if and only if $\sum_\omega p_\omega \mu_\omega = \mu^*$, where $\mu^*$ is "the" maximum
  entropy measure in $C$.
- **Discrepancy**: Because $\mu^*$ is not unique when $\max_{\nu \in C} H(\nu) = 0$ (Item 3), equality
  to a single fixed $\mu^*$ only matches the iff statement when $\max_{\nu \in C} H(\nu) > 0$; in
  general, the exact equivalence holds iff the expectation measure maximizes entropy on $C$. (Unlike
  attaining a real-valued saddle code in Theorem 5, the infimum `minimaxCodeLength` and both
  real-valued Theorem 9 characterizations require no full-support hypothesis.)
- **Repaired formulations (`MinimaxCoding.lean`)**:
  - General iff characterization: `thm9_minimax_eq_minMean_iff` (extended) and
    `thm9_minimax_eq_minMean_real_iff` (real-valued).
  - Uniqueness specialization under `0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν`:
    `thm9_minimax_eq_minMean_iff_eq` and `thm9_minimax_eq_minMean_real_iff_eq`.

### Regularity & Domain Clarifications

- **Theorem 7 (`infoExp.tex:294–307`)**: Writing $\ell^*(a) = \ln(\|\mu^*\|/\mu^*(a))$ and
  concluding $\mu^*(a) > 0$ requires $\mu^* \ne 0$ (when $\mu^* = 0$, every Kraft length gives cost
  $0$). Both `thm7_saddle_characterization_ext` and `thm7_saddle_characterization_real` include
  `μstar ≠ 0` explicitly (under which `∀ a, 0 < μstar {a}` follows automatically for real-valued
  saddle points).
- **Lemma 12 (`infoExp.tex:544–550`)**: Formulating $Po(\mu)$ for the expectation measure $\mu$ of
  a point process $(P, \kappa)$ requires $\mu$ to be $s$-finite (matching Last & Penrose, Theorem 3.6,
  recalled in Section 4.1). Accordingly, `lem12_infoDiv_pointProcess_poisson` carries `[SFinite μ]`.
  In `prop13_setInfoDiv_pointProcessLaws` and `thm14_infoProjection_poisson`, `[SFinite μ]` is not
  needed as a hypothesis because whenever $D(P \Vert Po(\nu)) < \infty$, the unconditional lower bound
  `infoDiv_le_infoDiv_pointProcess_poisson` and Proposition 3 (`prop_decomp`) automatically yield
  `SFinite μ`.

### Minor Typographical Slips in `infoExp.tex`

- `infoExp.tex:275`: In the proof of Theorem 5, $(\ell, \mu) \mapsto \sum_a \ell^*(a)\mu(a)$
  writes $\ell^*(a)$ where $\ell(a)$ is intended.
- `infoExp.tex:305, 453, 458`: Index subscripts $p_i$ and $\mu_i$ appear in place of $p_\omega$ and
  $\mu_\omega$.
- `infoExp.tex:357, 456, 460`: $\tilde{\mu}^*$ appears in place of $\mu^*$ (or $\mu^* / \|\mu^*\|$).
- `infoExp.tex:478`: In the Section 4.1 chain rule, $D(\nu \Vert \mu^* \cdot \|\nu\| / \|\mu^*\|)$
  writes $\mu^*$ in place of $\mu$ (formalized with $\mu$ in
  `infoDiv_eq_pointKL_univ_add_normalized`).
- `infoExp.tex:568–570`: The proof of Proposition 13 repeats "over all point processes" instead of
  "over all measures in $C$".
- `infoExp.tex:607–616`: The proof sketch of Theorem 15 mixes the notation $P, \hat{P}$ with
  $\mu, \hat{\nu}$ from the theorem statement.
