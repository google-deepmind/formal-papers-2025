# Exponential anticoncentration of the permanent (`arXiv:2509.22577`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zach Hunter, Matthew Kwan, and Lisa Sauermann, *Exponential anticoncentration of the permanent* (`arXiv:2509.22577`, 2025).

## Formalization Notes

### 1. Proposition 2.3 (`prop:easy`, `main.tex:336-340`, `arXiv:2509.22577`) — Boundary Case $n = 0$

- **Compiled statement**: Proposition 2.3 states that for any $p < 1$ and $n \in \mathbb{N}$ (where Notation, `main.tex:301`, defines $\mathbb{N} = \{0, 1, 2, \dots\}$),
  $$f_p(n) \le 1 - \prod_{s=1}^n (1 - p^s) \le \tau_p < 1.$$
  In addition, the proof of Theorem 1.2 (`main.tex:347`) invokes Proposition 2.3 to assert $f_p(n) < 1$ for all $n \in \mathbb{N}$ and choose $c_p > 0$ with $f_p(n) < \exp(-c_p n)$ for $n = 0, 1, \dots, N$.
- **Issue**: At $n = 0$, the random block $A_{\mathrm{rand}}$ has $0$ rows, so $A = A_{\mathrm{fix}}$ is a deterministic $T \times T$ matrix with nonzero permanent. Hence $\operatorname{per}(A)$ is deterministic and $Q[\operatorname{per}(A)] = 1$, giving $f_p(0) = 1$, whereas $1 - \prod_{s=1}^0 (1 - p^s) = 1 - 1 = 0 < 1$ and $\tau_p < 1$. Likewise, $f_p(0) = 1 = \exp(-c_p \cdot 0)$ holds with non-strict inequality $\le$, not strict $<$. (Note also that $0 < p < 1$ is the standing assumption of Section 2.)
- **Formal counterexample**: `Papers.arxiv_2509_22577.prop_easy_counterexample_zero` in `Papers/arxiv_2509_22577/EasyBounds.lean` proves under standard Lean axioms that for every $0 < p < 1$,
  $$f_p(0) = 1, \qquad 1 - \prod_{s=1}^0 (1 - p^s) < f_p(0), \qquad \tau_p < f_p(0).$$
- **Repair & downstream impact**: Restricting Proposition 2.3 to $n \ge 1$ (`Papers.arxiv_2509_22577.prop_easy`, `prop_easy_le_tau`, `prop_easy_lt_one`) restores the exact bound $f_p(n) \le 1 - \prod_{s=1}^n (1 - p^s) \le \tau_p < 1$. In the induction for Theorem 1.2 (`Papers.arxiv_2509_22577.permMaxConc_exp_decay`), the base case $n = 0$ holds directly since $f_p(0) = 1 = \exp(-c_p \cdot 0)$, while $c_p > 0$ is chosen using $f_p(n) < 1$ for $1 \le n \le N$. All downstream theorems (Theorems 1.1, 1.2, 2.2 and Corollary 1.3) hold for all $n \in \mathbb{N}$ without restriction.

## Source & Attribution

- **Title**: *Exponential anticoncentration of the permanent*
- **Author(s)**: Zach Hunter, Matthew Kwan, Lisa Sauermann
- **Copyright**: Copyright © 2025 Zach Hunter, Matthew Kwan, Lisa Sauermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22577 (`arXiv:2509.22577v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2509.22577` are formally proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Kesten's point-concentration inequality (`thm:kesten`, Kesten 1969, Theorem 2) is also proved unconditionally under standard Lean axioms in `PaperLib.Probability.AntiConcentration.KestenPointConcentration` (via the quantile–antichain and Kolmogorov–Rogozin machinery).
- One minor boundary discrepancy at $n = 0$ in Proposition 2.3 (`prop:easy`) is documented in [Formalization Notes](#formalization-notes), together with an explicit counterexample (`Papers.arxiv_2509_22577.prop_easy_counterexample_zero`) and the adjusted formulation (`1 ≤ n`, `Papers.arxiv_2509_22577.prop_easy`), leaving all downstream results (including Theorems 1.1, 1.2, 2.2 and Corollary 1.3 for all $n \in \mathbb{N}$) intact.

## Module Map

### Paper Modules (`Papers.arxiv_2509_22577`)

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2509_22577.lean` | Root export module re-exporting all five paper modules |
| `Papers/arxiv_2509_22577/MatrixEnsemble.lean` | Hybrid fixed/random matrices (`concatMat`), column-complement minors (`minorMat`, `minorMat_colSubset`), permanent minor expansion (`fact:minor-expansion`), extremal point concentration `permMaxConc` (`def:A`), and `tau` (`eq:def:tau-p`) |
| `Papers/arxiv_2509_22577/RelativeAnticoncentration.lean` | Section 3: monotonicity (`fact:anticoncentration-monotonicity`), duplication inequalities (`lem:duplication-0`), `cor:relative-halasz-0`, `lem:relative-halasz`, and `cor:relative-assumption` |
| `Papers/arxiv_2509_22577/EasyBounds.lean` | Section 4 (part 1): events `eventGoodZ` ($\mathcal{E}_z(s,\alpha)$), `lem:easy-bound`, repaired `prop:easy` and its `n = 0` counterexample, `lem:markov`, and `lem:set-family-new` |
| `Papers/arxiv_2509_22577/HardBound.lean` | Section 4 (part 2): star-matrix construction $A^*$, `claim:step-2`, and `lem:hard-bound` |
| `Papers/arxiv_2509_22577/MainTheorem.lean` | Sections 1, 2, and 4 (conclusion): `thm:inductive`, exponential decay of `permMaxConc`, `thm:main`, `thm:baby-main`, `cor:exponential-range`, and non-vacuity witness |

### Shared Reusable Prerequisite

- `PaperLib/Probability/AntiConcentration/KestenPointConcentration.lean`: point concentration `levyConc X P 0` API and Kesten's point-concentration theorem (`ProbabilityTheory.iIndepFun.levyConc_zero_sum_le`, `ProbabilityTheory.exists_kesten_point_anticoncentration`), proved under standard Lean axioms.

## Paper-to-Lean Correspondence

| Source Label (`main.tex`) | Lean Declaration | Notes |
| --- | --- | --- |
| Theorem 1.1 (`thm:baby-main`) | `Papers.arxiv_2509_22577.baby_main_theorem`, `baby_main_theorem_uniformSignMatLaw` | Uniform $\pm 1$ random matrices |
| Theorem 1.2 (`thm:main`) | `Papers.arxiv_2509_22577.main_theorem`, `main_theorem_at_const` | General independent entries with $Q[\xi] \le p$ |
| Corollary 1.3 (`cor:exponential-range`) | `Papers.arxiv_2509_22577.exponential_range`, `exponential_range_finite` | Exponential lower bound on $|\Phi_S(n)|$ for $|S| \ge 2$ |
| Definition 2.1 (`def:A`) | `Papers.arxiv_2509_22577.permMaxConc` | Supremum $f_p(n)$ over hybrid fixed/random ensembles |
| Equation (2.1) (`eq:def:tau-p`) | `Papers.arxiv_2509_22577.tau`, `tau_lt_one` | $\tau_p = 1 - \prod_{s=1}^\infty (1 - p^s) < 1$ |
| Theorem 2.2 (`thm:inductive`) | `Papers.arxiv_2509_22577.inductive_bound`, `inductive_bound_pos` | Recursive bound for all $t \in \mathbb{N}$ |
| Proposition 2.3 (`prop:easy`) | `Papers.arxiv_2509_22577.prop_easy`, `prop_easy_counterexample_zero` | Repaired for $1 \le n$; $n = 0$ counterexample logged in `## Formalization Notes` |
| Theorem 3.1 (`lem:relative-halasz`) | `Papers.arxiv_2509_22577.relative_halasz`, `relative_halasz_avg` | Relative anticoncentration for thinned sums |
| Theorem 3.2 (`thm:kesten`) | `ProbabilityTheory.iIndepFun.levyConc_zero_sum_le`, `exists_kesten_point_anticoncentration` | Proved unconditionally in `PaperLib` |
| Corollary 3.3 (`cor:relative-halasz-0`) | `Papers.arxiv_2509_22577.relative_halasz_0` | Collision-probability version of Kesten's bound |
| Fact 3.4 (`fact:anticoncentration-monotonicity`) | `Papers.arxiv_2509_22577.anticoncentration_monotonicity` | $Q[X + Y] \le Q[X]$ for independent $X, Y$ |
| Lemma 3.5 (`lem:duplication-0`) | `Papers.arxiv_2509_22577.duplication_add`, `duplication_self_sub` | Cauchy–Schwarz duplication bounds (general measurable RVs) |
| Corollary 3.6 (`cor:relative-assumption`) | `Papers.arxiv_2509_22577.relative_assumption`, `relative_assumption_avg` | Marginal anticoncentration hypothesis check |
| Fact 4.2 (`fact:minor-expansion`) | `Papers.arxiv_2509_22577.minor_expansion`, `minorMat_colSubset_expansion` | Row minor expansion of $\operatorname{per}(A[-J])$ |
| Lemma 4.3 (`lem:easy-bound`) | `Papers.arxiv_2509_22577.easy_bound_row`, `easy_bound_inter` | Conditional one-row anticoncentration bound |
| Lemma 4.4 (`lem:markov`) | `Papers.arxiv_2509_22577.markov_bound` | Markov bound on $\Pr[\overline{\mathcal{E}(s,\alpha)}]$ |
| Lemma 4.5 (`lem:hard-bound`) | `Papers.arxiv_2509_22577.hard_bound` | Joint anticoncentration bound via $A^*$ |
| Lemma 4.6 (`lem:set-family-new`) | `Papers.arxiv_2509_22577.dense_set_family_pairs` | Bipartite degree-pruning lemma |
| Claim 4.7 (`claim:step-2`) | `Papers.arxiv_2509_22577.claim_step_two` | Pointwise linear anticoncentration step |
