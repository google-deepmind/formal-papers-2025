# Causal Effect Identification in Heterogeneous Environments from Higher-Order Moments (`arXiv:2506.11756v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Causal Effect Identification in Heterogeneous Environments from Higher-Order Moments*
- **Author(s)**: Yaroslav Kivva, Sina Akbari, Saber Salehkaleybar, Negar Kiyavash
- **Copyright**: Copyright © 2025 Yaroslav Kivva, Sina Akbari, Saber Salehkaleybar, Negar Kiyavash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11756 (`arXiv:2506.11756v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, assumptions, structural causal models, figures (Figures 1–3), algorithms (Algorithms 1–4), theorems (Theorems 3.1–3.6), proposition (Proposition 1), and proofs in `uai2025.tex` (`arXiv:2506.11756v1`). All declarations live in `namespace Papers.arxiv_2506_11756` and are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a direct proof of the auxiliary `GetRatio` (`crossRatio`) theorem.

Nine typographical and boundary-case discrepancies in `uai2025.tex` (e.g., even-order root exponent `n* - 1` vs. `n* - 2`, Case 3 `sign(b̃)` vs. `sign(ã)` and the `b̃ = 0` Gaussian-`εu` exit, swapped Case 4 quadratic coefficients, and unguarded denominator ratios in Algorithm 4 and Section 3.5) are formally repaired and witnessed by concrete counterexamples in `WitnessesAndErrata.lean`; see [Formalization Notes](#formalization-notes). Section 5 (*Experimental Results*) and Appendix C describe empirical finite-sample simulation plots and histograms rather than mathematical claims and are out of scope for theorem proving.

## Canonical Upstream Carriers

- `Mathlib.Probability.Moments.Basic`, `Mathlib.Probability.Independence.Basic`, `Mathlib.Probability.IdentDistrib`, `Mathlib.Probability.Moments.MGFAnalytic` (`moment`, `mgf`, `cgf`, `integrableExpSet`, `IndepFun`, `iIndepFun`, `IdentDistrib`).
- `PaperLib.Probability.Moments.Cumulant` (`cumulant`, cumulant additivity under independence, moment–cumulant recursion, vanishing higher cumulants for Gaussian laws, nonzero 4th cumulant for Rademacher laws).
- `PaperLib.Combinatorics.Digraph.Acyclic` (`Digraph`, `Digraph.IsAcyclic`, `Digraph.inNeighborSet`).
- `TauCeti.Probability.Moments.Determinacy` (`TauCeti.Measure.ext_of_forall_integral_pow_eq`, `TauCeti.Measure.ext_of_mgf`).
- `TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus` (`MvPolynomial.volume_setOfPred_eval_eq_zero`).
- `TauCeti.Probability.Distributions.Rademacher.Basic` (`rademacherMeasure`, `integral_pow_rademacherMeasure`).

## Module Map

| Module | Summary |
| :--- | :--- |
| [Papers/arxiv_2506_11756.lean](Papers/arxiv_2506_11756/) | Root export module importing all seven formalization modules. |
| [Defs.lean](Papers/arxiv_2506_11756/Defs.lean) | Linear DAG SCMs (`LinearDAGSCM`), Assumptions 1–4, Figure 1 `ConfLinearSCM`, `do`-interventions, Definition 1 (`IdentifiableInClass`), non-invariance set `nonInvariantFactors`, Figure 2 `CovariateLinearSCM` and residualization. |
| [MomentIdentifiability.lean](Papers/arxiv_2506_11756/MomentIdentifiability.lean) | Assumption 4 (`HasAnalyticMomentSeries`) → `0 ∈ interior (integrableExpSet)` → moment determinacy, cumulant–Gaussian defect equivalence, MGF-derivative cross-moment lemmas, and `crossRatio` (`GetRatio`) soundness. |
| [EpsilonShifts.lean](Papers/arxiv_2506_11756/EpsilonShifts.lean) | Algorithms 1 & 2 (`algCase1`, `algCase2`) and Theorems 3.2 (`thm_case1_identifiable`) and 3.3 (`thm_case2_identifiable`). |
| [GammaShift.lean](Papers/arxiv_2506_11756/GammaShift.lean) | Steps 1–5, repaired Algorithm 3 (`algCase3`), and Theorem 3.4 (`thm_case3_identifiable`). |
| [AlphaShift.lean](Papers/arxiv_2506_11756/AlphaShift.lean) | Repaired Algorithm 4 (`algCase4`), `case4BadPoly` Lebesgue-null exceptional locus (`case4_bad_locus_measure_zero`), and Theorem 3.5 (`thm_case4_ae_identifiable`). |
| [DetectionAndNonId.lean](Papers/arxiv_2506_11756/DetectionAndNonId.lean) | Source detection (`detCovDiff`, `detectFactorClass`, `detectAndEstimate`), Theorem 3.1 (`thm_unknown_factor_disparity`), non-identifiability (`thm_non_identifiable_epsU_epsT`, `prop_non_identifiable_epsY`, `thm_non_identifiable_epsU_or_epsT`), and Figure 2 covariate reduction corollaries. |
| [WitnessesAndErrata.lean](Papers/arxiv_2506_11756/WitnessesAndErrata.lean) | `mkPiConfSCM` product-measure constructor, joint non-vacuity witnesses across all regimes, and nine compiling errata counterexamples. |

## Source-to-Lean Inventory

| Paper Reference (`uai2025.tex`) | Formal Declaration (`Papers.arxiv_2506_11756.*`) | Module |
| :--- | :--- | :--- |
| Assumption 1 (Linear SCM) & `do(X = x)` | `LinearDAGSCM`, `LinearDAGSCM.doIntervene`, `ConfLinearSCM` | `Defs.lean` |
| Assumption 2 (Invariant treatment effect) | `M₁.β = M₂.β` in `nonInvariantFactors` / theorems | `Defs.lean` |
| Assumptions 3–4 (Finite moments, moment determinacy) | `HasFiniteMoments`, `HasAnalyticMomentSeries`, `identDistrib_of_forall_moment_eq` | `Defs.lean`, `MomentIdentifiability.lean` |
| Definition 1 (Identifiability) & $\mathcal{F}(\mathcal{M}^{(1)}, \mathcal{M}^{(2)})$ | `IdentifiableInClass`, `ModelFactor`, `nonInvariantFactors` | `Defs.lean` |
| Figure 1 & Equation (1) | `confDigraph`, `ConfLinearSCM`, `ConfLinearSCM.toLinearDAGSCM`, `ConfLinearSCM.causalEffect_eq_beta` | `Defs.lean` |
| Figure 2 (Observed covariates) & linear residualization | `CovariateLinearSCM`, `residualizeProj`, `residualizedLaw_eq_obsDist`, `residual_weights_unique`, `covariate_algCase1_eq_beta`–`covariate_algCase4_eq_beta` | `Defs.lean`, `DetectionAndNonId.lean` |
| Section 3.1: Theorem 3.2, Algorithm 1, Remark 1 | `algCase1`, `algCase1_eq_beta`, `thm_case1_identifiable` | `EpsilonShifts.lean` |
| Section 3.2: `GetRatio`, Theorem 3.3, Algorithm 2 | `crossRatio`, `crossRatio_eq_div`, `algCase2`, `algCase2_eq_beta`, `thm_case2_identifiable` | `MomentIdentifiability.lean`, `EpsilonShifts.lean` |
| Section 3.3 & Appendix B: Theorem 3.4, Steps 1–5, Algorithm 3 | `gammaStep1Ratio`, `gammaATilde`, `gammaBTilde`, `gammaPhi1`/`gammaPhi2`, `gammaPsi1`/`gammaPsi2`, `algCase3`, `algCase3_eq_beta`, `thm_case3_identifiable` | `GammaShift.lean` |
| Section 3.4: Theorem 3.5, Algorithm 4 | `case4QuadA`/`B`/`C`, `case4Phi1`/`2`, `algCase4`, `case4BadPoly`, `case4_bad_locus_measure_zero`, `algCase4_eq_beta`, `thm_case4_ae_identifiable` | `AlphaShift.lean` |
| Section 3.5 & Theorem 3.1 | `detCovDiff`, `detectFactorClass`, `detectAndEstimate`, `thm_unknown_factor_disparity_gamma`, `thm_unknown_factor_disparity_alpha`, `thm_unknown_factor_disparity` | `DetectionAndNonId.lean` |
| Section 3.6: Equation (8), Figure 3, Theorem 3.6, Proposition 1 | `swapLatentTreatment`, `thm_non_identifiable_epsU_epsT`, `prop_non_identifiable_epsY`, `thm_non_identifiable_epsU_or_epsT` | `DetectionAndNonId.lean` |
| Non-vacuity & errata witnesses | `witness_epsT_joint`–`witness_degenerate_edges_identifiable`, `erratum_*` | `WitnessesAndErrata.lean` |

## Formalization Notes

This section records verified typographical and boundary-case discrepancies found in `uai2025.tex` (`arXiv:2506.11756v1`) while formalizing the paper in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In each case, the formalized definitions and algorithms implement the corrected mathematical expressions, all downstream theorems hold without weakening, and concrete counterexamples for the un-repaired source expressions are proved in `Papers/arxiv_2506_11756/WitnessesAndErrata.lean`.

1. **Case 3 even-$n^*$ root exponent `l = n* - 1` vs. `l = n* - 2`** (`uai2025.tex:569, 583, 1424, 1433`, Step 5 & Algorithm 3):
   When $n^*$ is even and $j = 1$, the homogeneous ratio $(\psi_1^{(1)} \mp \psi_1^{(2)}) / (\phi_{n^*}^{(1)} \mp \phi_{n^*}^{(2)})$ equals $a^{n^*-2}$ in Case 1 and $b^{n^*-2}$ in Case 2, because $\psi_1^{(i)}$ contains degree $n^*-1$ coefficients and $\phi_{n^*}^{(i)}$ contains degree $1$ coefficients. The source sets $l = n^* - 1$ instead of $l = n^* - 2$. `GammaShift.lean` repairs this exponent to $l = n^* - 2$ in `algCase3`. Counterexample (`n* = 4`, recovering `|a| = 2`, `|b| = 4`): `Papers.arxiv_2506_11756.erratum_case3_even_exponent`.

2. **Case 3 Algorithm 3 Case 1 sign uses $\mathrm{sign}(\tilde{b})$ instead of $\mathrm{sign}(\tilde{a})$** (`uai2025.tex:1426`, Algorithm 3):
   In Case 1 ($\phi_{n^*}^{(1)} - \phi_{n^*}^{(2)} \neq 0$), Step 5 text (`uai2025.tex:574`) states correctly that $a = \gamma^{(2)} - \gamma^{(1)}$ has the sign of $\tilde{a}$, whereas Algorithm 3 line 1426 prints `a ← sign(\tilde{b}) |...|^(1/l)`. `GammaShift.lean` uses `sign(gammaATilde)` in Case 1 of `algCase3`. Counterexample (`0 < gammaBTilde`, `gammaATilde < 0`): `Papers.arxiv_2506_11756.erratum_case3_alg3_sign_bTilde`.

3. **Case 3 unguarded $n^*$ search when $\gamma^{(1)} + \gamma^{(2)} = 0$ and $\varepsilon_u$ is Gaussian** (`uai2025.tex:549-551, 566-589, 1417-1419`, Step 3/5 & Algorithm 3):
   When $b = \gamma^{(1)}/\alpha + \gamma^{(2)}/\alpha = 0$ (equivalently $\tilde{b} = 0$) and $\varepsilon_u$ is Gaussian while $\varepsilon_t$ is non-Gaussian (`HasNonGaussianMoment`), all higher cumulants of $\varepsilon_u$ vanish and all terms carrying $\varepsilon_t$ multiply $b = 0$, so $\phi_n^{(1)} = \phi_n^{(2)} = 0$ for every $n \ge 3$ and the unconditional `while` search for $n^*$ fails to terminate. Because $\tilde{b} = 0$ implies $\gamma^{(1)} + \gamma^{(2)} = 0$, Step 1's $r = 2\beta + (\gamma^{(1)} + \gamma^{(2)})/\alpha$ already equals $2\beta$, so returning $r / 2$ directly resolves this branch (`algCase3_eq_of_gammaBTilde_eq_zero`). Counterexample: `Papers.arxiv_2506_11756.erratum_case3_b_zero_gaussian_loop`.

4. **Case 4 quadratic coefficients of $\hat{\beta}^2$ and $1$ swapped** (`uai2025.tex:1192`, Appendix A.1 Case 4 quadratic equation):
   Expanding $\mathbb{E}[(Y^{(1)} - \hat{\beta} T^{(1)})^2] - \mathbb{E}[(Y^{(2)} - \hat{\beta} T^{(2)})^2] = 0$ yields $A\hat{\beta}^2 - 2B\hat{\beta} + C = 0$ with $A = \mathbb{E}[(T^{(1)})^2 - (T^{(2)})^2]$, $B = \mathbb{E}[T^{(1)}Y^{(1)} - T^{(2)}Y^{(2)}]$, and $C = \mathbb{E}[(Y^{(1)})^2 - (Y^{(2)})^2]$. The displayed quadratic equation in Appendix A.1 (`uai2025.tex:1192`) swaps $A$ and $C$, writing $C\hat{\beta}^2 - 2B\hat{\beta} + A = 0$. `AlphaShift.lean` uses the true coefficients `case4QuadA`, `case4QuadB`, `case4QuadC`. Counterexample: `Papers.arxiv_2506_11756.erratum_case4_quadratic_swapped`.

5. **Case 4 Algorithm 4 tests only $\Phi^{(1)}$ in its `while` condition** (`uai2025.tex:633-635`, Algorithm 4):
   Algorithm 4 line 7 checks only domain 1 (`Φ^{(1)} = 0`) instead of `Φ^{(1)} = 0 ∧ Φ^{(2)} = 0` (contrasting Appendix A.1 line 1261, which searches for $n$ where $\Phi^{(i)}(\beta^*) \neq 0$ for some $i \in \{1, 2\}$). If $\alpha^{(1)} = 0$ and $\alpha^{(2)} \neq 0$, then at $\hat{\beta} = \beta$ we have $\Phi^{(1)}(\beta, n) = 0$ for every $n \ge 3$, so the one-domain loop never terminates, whereas testing `case4Phi1 ≠ 0 ∨ case4Phi2 ≠ 0` (`case4MinOrder`) terminates at $n = 4$ and recovers $\beta$. Counterexample: `Papers.arxiv_2506_11756.erratum_case4_alpha1_zero_phi1_vanishes`.

6. **Case 4 even-$n$ leading coefficient vanishes in $a^{(1)}$ when $a^{(2)} = -a^{(1)}$** (`uai2025.tex:1310`, Appendix A.1 proof of Theorem 3.5):
   For the false root $\beta^*$ when $\alpha^{(1)} + \alpha^{(2)} \neq 0$, $a^{(2)} = -a^{(1)}$. The proof asserts that the degree-$n$ coefficient in $a^{(1)}$ of $\mathbb{E}[X^{(1)}T^{(1)}]\Phi^{(2)}(\beta^*) - \mathbb{E}[X^{(2)}T^{(2)}]\Phi^{(1)}(\beta^*)$ is nonzero; however, when $n \ge 4$ is even, $n - 1$ is odd and $(-a^{(1)})^{n-1} = -(a^{(1)})^{n-1}$, so the $\alpha^{(1)}\alpha^{(2)}$ degree-$n$ terms cancel identically to zero. The polynomial nonetheless remains nonzero via sub-leading terms (established in `AlphaShift.lean` via `case4BadPoly_ne_zero` on `(X, 2X, 1)` using $0 < \mathbb{E}[\varepsilon_t^2]$). Counterexample: `Papers.arxiv_2506_11756.erratum_case4_even_leading_coeff_vanishes`.

7. **Section 3.5 Step 1: $Y^{(1)} \overset{d}{=} Y^{(2)}$ can occur under $\mathcal{F} = \{\gamma\}$** (`uai2025.tex:649, 1322`, Section 3.5 & Appendix A.1 proof of Theorem 3.1):
   Step 1 claims that under $\mathcal{F} = \{\gamma\}$, $T^{(1)} \overset{d}{=} T^{(2)}$ and $Y^{(1)} \overset{d}{\neq} Y^{(2)}$. However, when $\varepsilon_u$ is symmetric and $\alpha\beta + \gamma^{(2)} = -(\alpha\beta + \gamma^{(1)})$ with $\gamma^{(1)} \neq \gamma^{(2)}$, the marginal laws $T^{(1)} \overset{d}{=} T^{(2)}$ and $Y^{(1)} \overset{d}{=} Y^{(2)}$ both agree even though the joint laws differ (`M₁.obsDist ≠ M₂.obsDist`). Because checking $T^{(1)} \overset{d}{=} T^{(2)}$ alone already separates $\mathcal{F} = \{\gamma\}$ from $\mathcal{F} \in \{\{\varepsilon_t\}, \{\varepsilon_u\}\}$ (and from $\mathcal{F} = \{\alpha\}$ up to the $\alpha^{(1)} + \alpha^{(2)} = 0$ case handled below), `detectFactorClass` tests only the marginal $T$-distribution equality `μ₁.map Prod.fst = μ₂.map Prod.fst`. Counterexample: `Papers.arxiv_2506_11756.erratum_sec35_step1_same_Y`.

8. **Section 3.5 Step 1: $T^{(1)} \overset{d}{=} T^{(2)}$ and $Y^{(1)} \overset{d}{\neq} Y^{(2)}$ can occur under $\mathcal{F} = \{\alpha\}$** (`uai2025.tex:649, 1322`, Section 3.5 & Appendix A.1 proof of Theorem 3.1):
   Step 1 asserts the converse equivalence ($T^{(1)} \overset{d}{=} T^{(2)}$ and $Y^{(1)} \overset{d}{\neq} Y^{(2)}$ implies $\mathcal{F} = \{\gamma\}$). When $\alpha^{(2)} = -\alpha^{(1)} \neq 0$, $\beta \gamma \neq 0$, and $\varepsilon_u$ is symmetric, $\mathcal{F} = \{\alpha\}$ satisfies $T^{(1)} \overset{d}{=} T^{(2)}$ and $Y^{(1)} \overset{d}{\neq} Y^{(2)}$, so marginal tests do not distinguish $\mathcal{F} = \{\alpha\}$ with $\alpha^{(2)} = -\alpha^{(1)}$ from $\mathcal{F} = \{\gamma\}$. Fortunately, when $\alpha^{(2)} = -\alpha^{(1)}$ and $\mathcal{F} = \{\alpha\}$, the second-moment quotient $r$ in Case 3 equals $2\beta$ directly and `algCase3` still recovers the exact true $\beta$ (`algCase3_eq_beta_of_alpha_neg`), preserving `thm_unknown_factor_disparity`. Counterexample: `Papers.arxiv_2506_11756.erratum_sec35_step1_alpha_neg`.

9. **Section 3.5 Step 2 & Algorithm 4 line 10: unguarded division by zero in second-moment ratios** (`uai2025.tex:637, 654-657, 1304, 1351`, Sections 3.4–3.5 & Appendix A.1):
   Both Section 3.5 (`B / A = C / B`) and Algorithm 4 line 10 (`Φ⁽¹⁾ / Φ⁽²⁾`) evaluate ratios whose denominators can vanish (e.g., $\mathbb{E}[T^{(1)}Y^{(1)} - T^{(2)}Y^{(2)}] = 0$ when $\mathcal{F} = \{\alpha\}$ with $(\alpha^{(2)})^2 \neq (\alpha^{(1)})^2$, or $\alpha^{(2)} = 0$ in Algorithm 4). Under totalized division, `B / 0 = 0 = 0 / A`, making the ratio equality hold spuriously on $\mathcal{F} = \{\alpha\}$. Clearing denominators via `detCovDiff = A * C - B^2` (`DetectionAndNonId.lean`) and `case4Score` (`AlphaShift.lean`, matching Appendix line 1308) eliminates all zero-denominator artifacts. Counterexample: `Papers.arxiv_2506_11756.erratum_sec35_step2_zero_denom`.
