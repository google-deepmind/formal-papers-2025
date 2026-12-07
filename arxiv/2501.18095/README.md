# Robust Mean Estimation With Auxiliary Samples (`arXiv:2501.18095v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Robust Mean Estimation With Auxiliary Samples* by Barron Han, Danil
Akhtiamov, Reza Ghane, and Babak Hassibi (`arXiv:2501.18095v2`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing
Barron Han, Danil Akhtiamov, Reza Ghane, and Babak Hassibi, *Robust Mean Estimation With Auxiliary
Samples*, `arXiv:2501.18095v2` (`template_isit25.tex`). All Lean
declarations referenced below are in `namespace Papers.arxiv_2501_18095`.

---

### 1. Extraneous $\epsilon^2$ Factor in the Denominator of Theorem 1 Display Equation (7)

- **Source location (`arXiv:2501.18095v2`)**: Section III, Theorem 1,
  display equation (7) (`template_isit25.tex`, lines 245–247),
  compared with Section IV, display equation (28) (`\label{eq: second_obj}`, lines 425–428).
- **Note**: In Section IV (`\label{eq: second_obj}`, line 427), the proof of Theorem 1
  derives the minimum value of the reduced Frobenius objective as
  $$\frac{\left(\frac{\epsilon^2 N}{\delta^2} + \sqrt{d}\right)\sqrt{d}}{\frac{\epsilon^2 n N}{\delta^2} + \sqrt{d}(n + N)}.$$
  Multiplying numerator and denominator by $\frac{\delta^2}{\epsilon^2}$ yields
  $$\frac{\sqrt{d}\left(\frac{\delta^2}{\epsilon^2}\sqrt{d} + N\right)}{\frac{\delta^2}{\epsilon^2}\sqrt{d}(n + N) + n N},$$
  matching the homogeneous $\frac{\delta^2}{\epsilon^2}$ scaling of Theorem 2 (`\label{cor: trace}`,
  line 258) and Theorem 3 (`\label{cor: op}`, line 271), and agreeing with both at $d = 1$ where
  $\|\Sigma_X\|_F = \mathrm{Tr}(\Sigma_X) = \|\Sigma_X\|_{\mathrm{op}}$. In display equation (7) of
  Theorem 1 (line 246), however, the second denominator term is written as $\epsilon^2 n N$ instead
  of $n N$:
  $$R_{F,\text{reported}}^* = \frac{\sqrt{d}\left(\frac{\delta^2}{\epsilon^2}\sqrt{d} + N\right)}{\frac{\delta^2}{\epsilon^2}\sqrt{d}(n + N) + \epsilon^2 n N}.$$
  For positive parameters $d, n, N \ge 1$ and $\epsilon, \delta > 0$, the two expressions agree if
  and only if $\epsilon^2 = 1$ (`paperReportedRiskFrobenius_eq_optRiskFrobenius_iff`).
- **Counterexample under all standing assumptions**:
  `paperReportedRiskFrobenius_counterexample` (`Papers/arxiv_2501_18095/Comparisons.lean`)
  evaluates the model at $d = 1$, $n = 1$, $N = 1000 \gg 1$, $\epsilon = 2 > 0$, and $\delta = 1 > 0$,
  proving on genuine Borel probability measures on `EuclideanSpace ℝ (Fin 1)` that
  `paperReportedRiskFrobenius 1 1 1000 2 1 = 4001 / 17001`, whereas the homoscedastic minimax risk
  equals `ENNReal.ofReal (4001 / 5001)` (`optRiskFrobenius 1 1 1000 2 1 = 4001 / 5001`), and
  neither `homoscedasticMinimaxRiskFrobenius 1 1 1000 2 1` nor
  `minimaxRiskFrobenius 1 1 1000 2 1` equals
  `ENNReal.ofReal (paperReportedRiskFrobenius 1 1 1000 2 1)`.
- **Amended statements**:
  `optRiskFrobenius` (`Papers/arxiv_2501_18095/ClosedFormBounds.lean`) records the corrected
  denominator $+ n N$, and `homoscedasticMinimaxRiskFrobenius_eq`
  (`Papers/arxiv_2501_18095/MainResults.lean`) proves exact equality with the homoscedastic
  minimax risk for all $d, n, N \ge 1$ and $\epsilon, \delta > 0$.

---

### 2. Finite-$N$ Unrestricted Covariance Optimization vs. the Homoscedastic ($N \to \infty$) Limit in Theorems 1–3

- **Source location (`arXiv:2501.18095v2`)**: Section III, equations (3a)–(3c)
  (`\label{eq: gen_mean_estim}`,
  lines 198–204) and Theorems 1–3 (`\label{thm: main}`,
  lines 237–274), together with Section IV, lines 341–361 (`\label{obj_tSigz}` to
  `\label{eq: before_holder}`).
- **Note**: Equations (3a)–(3c) maximize the normalized mean-square error over all pairs of
  distributions $(\mathbb{P}, \mathbb{Q})$ satisfying $\mathcal{W}_2(\mathbb{P}, \mathbb{Q}) \le
  \epsilon$ and the target covariance lower bound, without restricting $\Sigma_Z = \Sigma_X$. In
  Section IV (lines 341–347), differentiating the Bures-parameterized objective `\label{obj_tSigz}`
  with respect to $\tilde{\Sigma}_Z = (\Sigma_X^{1/2}\Sigma_Z\Sigma_X^{1/2})^{1/2}$ yields the
  stationary matrix
  $$\tilde{\Sigma}_Z = \sigma_{\max}(A - I)^2 \left(\Sigma_X^{-1/2}\left(\sigma_{\max}(A - I)^2 I - \frac{1}{N}(I - A)^\top(I - A)\right)\Sigma_X^{-1/2}\right)^{-1}.$$
  At any isotropic estimator $A = s I$ ($s \ne 1$), this expression evaluates to
  $\tilde{\Sigma}_Z = \frac{N}{N - 1}\Sigma_X$, i.e. $\Sigma_Z = \left(\frac{N}{N - 1}\right)^2
  \Sigma_X$ whenever $N \ge 2$ and $\frac{\sqrt{\mathrm{Tr}(\Sigma_X)}}{N - 1} \le \epsilon$ (and
  attains the Bures boundary $\sqrt{\Sigma_Z} = \left(1 + \frac{\epsilon}{\sqrt{\mathrm{Tr}(\Sigma_X)}}\right)\sqrt{\Sigma_X}$
  when $N = 1$ or $(N - 1)\epsilon < \sqrt{\mathrm{Tr}(\Sigma_X)}$). Invoking the large-sample
  motivation $N \gg 1$ from Section II (line 164), line 349 replaces $\tilde{\Sigma}_Z$ by its
  $N \to \infty$ limit $\Sigma_X$ to write `\label{eq: before_holder}` (line 356). Substituting
  $\tilde{\Sigma}_Z = \frac{N}{N - 1}\Sigma_X$ into `\label{obj_tSigz}` instead gives auxiliary
  variance coefficient
  $$\frac{1}{N}\left(\frac{N}{N - 1}\right)^2 - \frac{1}{(N - 1)^2} = \frac{1}{N - 1} > \frac{1}{N},$$
  so for every finite $N \ge 1$ the exact minimax value of the unrestricted problems (3a)–(3c) is
  strictly larger than the homoscedastic ($\Sigma_Z = \Sigma_X$) value reported in Theorems 1–3.
- **Counterexample under all standing assumptions**:
  `unrestricted_minimax_strict_gap_section5` (`Papers/arxiv_2501_18095/Comparisons.lean`)
  instantiates the model at the Section V benchmark parameters $d = 200$, $n = 20$,
  $N = 1000 \gg 1$, $\epsilon = 1 > 0$, and $\delta = 1 > 0$ on
  `Measure (EuclideanSpace ℝ (Fin 200))`, proving for all three covariance normalizations that:
  1. `ENNReal.ofReal (optRiskFrobenius 200 20 1000 1 1) < minimaxRiskFrobenius 200 20 1000 1 1`,
  2. `optRiskTrace 20 1000 1 1 = 1001 / 21020 < 1000 / 20999 = exactOptRiskTrace 20 1000 1 1` and
     `ENNReal.ofReal (optRiskTrace 20 1000 1 1) < minimaxRiskTrace 200 20 1000 1 1`,
  3. `ENNReal.ofReal (optRiskOp 200 20 1000 1 1) < minimaxRiskOp 200 20 1000 1 1`, and
  4. the homoscedastic weights `optWeight*` achieve strictly larger worst-case risk on the
     unrestricted $\mathcal{W}_2$ ball than the exact finite-$N$ optimal weights `exactOptWeight*`.
  More generally, `homoscedasticMinimaxRiskFrobenius_lt_minimaxRiskFrobenius`,
  `homoscedasticMinimaxRiskTrace_lt_minimaxRiskTrace`, and
  `homoscedasticMinimaxRiskOp_lt_minimaxRiskOp` (`Papers/arxiv_2501_18095/MainResults.lean`)
  establish the strict inequality for every finite $d, n, N \ge 1$ and $\epsilon, \delta > 0$.
- **Amended statements**: Both interpretations are formalized in full in
  `Papers/arxiv_2501_18095/MainResults.lean`:
  1. **Exact homoscedastic ($\Sigma_Z = \Sigma_X$) minimax theorems**
     (`homoscedasticMinimaxRiskFrobenius_eq`, `homoscedasticMinimaxRiskTrace_eq`,
     `homoscedasticMinimaxRiskOp_eq`, and uniqueness
     `homoscedasticWorstCaseRisk*_eq_minimax_iff`), matching `\label{eq: before_holder}`,
     Theorem 1 (with denominator $+ n N$), Theorem 2, and Theorem 3 identically for all
     $d, n, N \ge 1$ and $\epsilon, \delta > 0$.
  2. **Exact finite-$N$ unrestricted minimax theorems** (`minimaxRiskFrobenius_eq`,
     `minimaxRiskTrace_eq`, `minimaxRiskOp_eq`, and uniqueness `worstCaseRisk*_eq_minimax_iff`),
     which in the large-$N$ interior regime $2 \le N$ and $\sqrt{c}\,\delta \le (N - 1)\epsilon$
     ($c \in \{\sqrt{d}, 1, d\}$) replace $N$ by $N - 1$ (`minimaxRiskFrobenius_eq_optRiskFrobenius_sub_one`,
     `minimaxRiskTrace_eq_optRiskTrace_sub_one`, `minimaxRiskOp_eq_optRiskOp_sub_one`).
  3. **Quantitative $O(1 / N^2)$ large-$N$ error bounds and $N \to \infty$ equivalence**
     (`exactOptRisk*_sub_optRisk*_le`, `exactOptWeight*_sub_optWeight*_le`,
     `tendsto_mul_exactOptRisk*_sub_zero`, `tendsto_mul_minimaxRisk*_toReal_sub_zero`), proving
     that the gap between the unrestricted finite-$N$ minimax risk and the homoscedastic formula is
     at most $\frac{c}{N(N - 1)}$ in the interior regime and vanishes faster than $1 / N$ as
     $N \to \infty$.

## Source & Attribution

- **Title**: *Robust Mean Estimation With Auxiliary Samples*
- **Author(s)**: Barron Han, Danil Akhtiamov, Reza Ghane, Babak Hassibi
- **Copyright**: Copyright © 2025 Barron Han, Danil Akhtiamov, Reza Ghane, Babak Hassibi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18095 (`arXiv:2501.18095v2`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems of `arXiv:2501.18095v2` are formalized in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external
megatheorems:

- **Genuine measure-theoretic and matrix carriers**: target and auxiliary laws are Borel
  probability measures `P Q : Measure (EuclideanSpace ℝ (Fin d))` with finite second moments
  (`MemLp id 2 P`, `MemLp id 2 Q`), quadratic Wasserstein distance `TauCeti.wassersteinEDist 2 P Q`
  (alongside the general $p$-Wasserstein coupling formulation on $\ell^p$ Euclidean space), joint
  product sample law `(Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin N ↦ Q)`,
  Bochner mean `∫ x, x ∂P`, covariance matrix `TauCeti.covMatrix P`, and Frobenius, trace, and
  Euclidean operator norms on `Matrix (Fin d) (Fin d) ℝ`.
- **Gaussian reduction (Lemma 1)**: exact bias–variance expansion of the empirical linear estimator
  risk and invariance of the worst-case risk when replacing arbitrary finite-second-moment
  distributions $(P, Q)$ by moment-matched multivariate Gaussians
  $(\mathcal{N}(\mu_X, \Sigma_X), \mathcal{N}(\mu_Z, \Sigma_Z))$ via Gelbrich's bound and the
  degenerate Bures–Wasserstein identity.
- **Minimax theorems, uniqueness, and large-$N$ asymptotics (Theorems 1–3, Section IV, and
  Appendices A–B)**:
  - Unboundedness of worst-case risk (`= ⊤` in `ℝ≥0∞`) whenever $A + B \ne I$.
  - Exact closed-form minimax risk, measure-level `IsGreatest` saddle-point attainment, and strict
    uniqueness of the optimal scalar-identity estimator $(A^*, B^*) = (s^* I, (1 - s^*) I)$ across
    all matrix pairs $(A, B) \in (\mathbb{R}^{d \times d})^2$ for Frobenius, trace, and operator
    covariance normalizations — proved in **both** the homoscedastic ($\Sigma_Z = \Sigma_X$)
    regime and the exact finite-$N$ unrestricted Bures regime (where for $N \ge 2$ and
    $\sqrt{c}\,\delta \le (N - 1)\epsilon$, the unrestricted minimax risk and optimal weight
    coincide with the homoscedastic formulas evaluated at $N - 1$ auxiliary samples).
  - Quantitative $O(1 / (N(N - 1)))$ error bounds and `Filter.Tendsto` convergence as $N \to \infty$
    linking the unrestricted finite-$N$ minimax risk to its homoscedastic limit.
- **Regime analysis and Gaussian location experiments (Section III & Section V)**: univariate
  ($d = 1$) norm coincidence, $\epsilon \to \infty$ and $\epsilon \to 0^+$ weight limits, the
  relative efficiency identity and strict inequality $n R_{\mathrm{Tr}}^* < 1$, exact mean-square
  error formulas and strict dominance of the optimal estimator over target-only and pooled sample
  averaging in the isotropic Gaussian location model, and concrete instantiation at the Section V
  benchmark parameters $d = 200, n = 20, N = 1000, \epsilon = 1, \delta = 1$.

Two minor statement discrepancies in `arXiv:2501.18095v2` (an extraneous $\epsilon^2$ factor in the
denominator of display equation (7) of Theorem 1, and the distinction between finite-$N$
unrestricted covariance maximization and its $N \to \infty$ homoscedastic limit) are documented
with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Principal contents |
|:--- |:--- |:--- |
| Section II & Section III Lemma 1 | `Papers/arxiv_2501_18095/Formulation.lean` | $W_p$ and $W_2$ coupling formulations (`wassersteinDistLp_rpow_eq_iInf_isCoupling`, `wassersteinTwo_sq_eq_iInf_isCoupling`), `jointSampleLaw`, `linearEstimator`, `estimatorMSE_linearEstimator_eq_momentMSE`, `IsFeasible*`, `worstCaseRisk*`, `minimaxRisk*`, and Gelbrich Gaussian/moment reductions |
| Section III & Section IV | `Papers/arxiv_2501_18095/ClosedFormBounds.lean` | Closed-form weights and risks (`optWeight*`, `optRisk*`, `exactAuxPenalty`, `exactOptWeight*`, `exactOptRisk*`), unbounded bias (`exists_norm_bias_sq_gt_of_add_ne_one`), Euclidean-ball norm attainment, Bures–trace Cauchy–Schwarz, and 1D shift maximum `isGreatest_auxShiftQuad_Icc` |
| Section IV & Appendices A–B | `Papers/arxiv_2501_18095/MatrixDuality.lean` | `quadVarMatrix`, positive-semidefinite Frobenius/trace/operator-norm duality and attainment, and diagonal shrinkage lower bounds (`quadVar_sum_diagShrink_ge`) |
| Section IV & Appendices A–B | `Papers/arxiv_2501_18095/MatrixOptimization.lean` | Moment-level `IsGreatest` saddle-point optimality and strict arbitrary-pair uniqueness in both homoscedastic and unrestricted finite-$N$ regimes |
| Section III Theorems 1–3 & Section IV | `Papers/arxiv_2501_18095/MainResults.lean` | Measure-theoretic unboundedness for $A + B \ne I$, `homoscedasticMinimaxRisk*_eq`, `minimaxRisk*_eq`, unique optimal estimator characterizations `*_eq_minimax_iff`, measure-level `IsGreatest` theorems, and $O(1 / N^2)$ large-$N$ convergence |
| Section III discussion, Section V, & `## Formalization Notes` | `Papers/arxiv_2501_18095/Comparisons.lean` | $d = 1$ norm unification, $\epsilon \to \infty$ and $\epsilon \to 0^+$ limits, relative risk ratio `mul_optRiskTrace_eq_ratio` and `mul_optRiskTrace_lt_one`, Gaussian location dominance (`section5_gaussianLocation_benchmark`), and discrepancy counterexamples |
| Paper umbrella | `Papers/arxiv_2501_18095.lean` | Public re-export of the complete `Papers.arxiv_2501_18095` formalization |
