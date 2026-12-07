# Properties of Generalized Jacobi Elliptic Functions with Three Parameters

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hajime Sato, Nagi Suzuki, and Shingo Takeuchi, *Properties of generalized Jacobi elliptic functions with three parameters* (`arXiv:2510.11443`, `math.CA`, 2025).

## Source & Attribution

- **Title**: *Properties of generalized Jacobi elliptic functions with three parameters*
- **Author(s)**: Hajime Sato, Nagi Suzuki, Shingo Takeuchi
- **Copyright**: Copyright © 2025 Hajime Sato, Nagi Suzuki, Shingo Takeuchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11443 (`arXiv:2510.11443v2`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes all definitions, propositions, lemmas, theorems, corollaries, and worked classical specializations proved across Sections 1–6 of `arxiv_2024jacobi3para.tex` (`arXiv:2510.11443`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All declarations live inside `namespace Papers.arxiv_2510_11443`.

Repaired source discrepancies and domain conventions:
- In Theorem 3.1(iii) (`\label{prop:snode}`, Eqs. `(3.5)`–`(3.6)`), the equations divide by $k^q$ and $k^{p^*}$ (requiring $k \in (0, 1)$, whereas $\dn_{p,q,r}(x, 0) = 1$ identically), and $\phi_{q^*}(\cn_{p,q,r})$ fails to be differentiable at zeros of $\cn_{p,q,r}$ when $p > q^*$ (disproved in `theorem3_1_iii_counterexample`). The sharp repairs require $\cn_{p,q,r}(x, k) \ne 0$ (`hasDerivAt_signedPower_deriv_signedPower_dnPQR_of_cnPQR_ne_zero`) or $p \le q^*$ (`hasDerivAt_signedPower_deriv_signedPower_dnPQR`), and $q = p^*$ automatically gives global validity in `hasDerivAt_signedPower_deriv_signedPower_dnPQR_scalarField`. See [Formalization Notes](#formalization-notes).
- In Remark 5.9 (`arxiv_2024jacobi3para.tex:1434`), $W(z_1, z_2; k) = -\alpha q L(k)$ rather than $-\alpha L(k)$; the unscaled formula is refuted in `remark5_9_literal_disproof`. See [Formalization Notes](#formalization-notes).
- In Theorem 4.10 (`wallisII_snPQR`) and Example 4.13 (`jacobiSn_pow_two_mul_add_one_integral`), the boundary parameter value $R = q - 1$ gives $u = 1$, where $K_{p,1,r}(k)$ and $E_{p,1,r}(k)$ are defined via the non-trigonometric integral formulas of Section 4 (`KPQR`, `EPQR`).
- In Section 6, the cited Carlen–Frank–Ivanisvili–Lieb inequality (Eq. `(6.1)`, `[Carlen2021]`) is proved from first principles on its $p > 1$ regimes ($p \ge 2$ and $p \in (1, 2]$), which are all regimes used by Theorem 6.1, Theorem 6.2, and Corollary 6.3 (`[Carlen2021]` also notes Eq. `(6.1)` for $p \in (0, 1]$ and $p < 0$, which are not used in the paper's theorems).

## Module Structure

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2510_11443.Preliminaries` | Section 2 (`sec:preparation`) | `conjExp`, `signedPower`, `arcsinPQ`, `piPQ`, `sinPQ`, `cosPQ`, `piPQ_eq_beta`, `piPQ_self_eq_piP`, `sinPQ_self_eq_sinP`, `cosPQ_self_eq_cosP` |
| `Papers.arxiv_2510_11443.AppellF1` | Section 2 & Section 4 (`thm:intformula`) | `appellF1Coeff`, `appellF1`, `appellF1_zero_right`, `integral_rpow_mul_one_sub_rpow_mul_one_sub_rpow_eq_appellF1` |
| `Papers.arxiv_2510_11443.EllipticFunctions` | Section 2 & Section 3 extensions | `HPQR`, `KPQR`, `EPQR`, `KPQ`, `EPQ`, `KP`, `EP`, `snPQR`, `cnPQR`, `dnPQR`, `amPQR`, `snPQR_two_eq_jacobiSn`, `cnPQR_two_eq_jacobiCn`, `dnPQR_two_eq_jacobiDn` |
| `Papers.arxiv_2510_11443.DifferentialEquations` | Section 3 (`sec:differential`, Theorem 3.1) | `hasDerivAt_signedPower_deriv_snPQR`, `hasDerivAt_signedPower_deriv_snPQR_allenCahn`, `sn_two_allenCahn`, `hasDerivAt_signedPower_deriv_signedPower_cnPQR`, `hasDerivAt_signedPower_deriv_signedPower_dnPQR`, `hasDerivAt_signedPower_deriv_signedPower_dnPQR_scalarField`, `theorem3_1_iii_counterexample`, `theorem3_1_iii_repaired_nonvacuous`, `hasDerivAt_signedPower_deriv_sinPQ`, `tendsto_snPQR_allenCahn_one`, `hasDerivAt_signedPower_two_mul_deriv_sinPQ` |
| `Papers.arxiv_2510_11443.IntegralFormulae` | Section 4 (`sec:integral`, Theorems 4.1, 4.3, 4.4, 4.8, 4.10) | `integral_snPQR_cnPQR_dnPQR_eq_appellF1`, `integral_snPQR_cnPQR_dnPQR_KPQR_eq_hypergeometric`, `KPQR_eq_hypergeometric`, `EPQR_eq_hypergeometric`, `wallisI_snPQR`, `wallisI_cnPQR`, `wallisI_dnPQR`, `snPowerIntegral_recurrence`, `wallisII_snPQR`, `jacobiSn_pow_two_mul_integral`, `jacobiSn_pow_two_mul_add_one_integral` |
| `Papers.arxiv_2510_11443.LegendreRelation` | Section 5 (`sec:legendre`, Lemmas 5.1–5.4, Theorem 5.5) | `compModulus`, `KPQRComp`, `EPQRComp`, `hasDerivAt_KPQR`, `hasDerivAt_EPQR`, `legendreY₁_ode`, `legendreY₂_ode`, `wronskian_legendreY₁_legendreY₂_eq_const_div`, `wronskian_legendreY₁_legendreY₂_eq_legendreExpr`, `legendre_relation_three_param`, `legendre_y1_y2_linearDependent_iff`, `legendre_relation_two_param`, `legendre_relation_one_param`, `legendre_relation_classical`, `wronskian_legendreZ₁_legendreZ₂`, `normalizedWronskian_const`, `remark5_9_literal_disproof` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLieb` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilPhi`, `cfilHtilde`, `cfil_interior_reduce`, `log_cfil_unit_eq_cfilPhi`, `cfilHtilde_pos_of_Ioc_half` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebLow` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilHtilde_nonneg_branch1` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebHigh` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilHtilde_nonneg_branch2` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebMidCore` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfil_mid_delta_reduce`, `cfil_mid_delta_ring`, `cfil_mid_d0_quad`, `exp_24_bounds`, `rpow_two_sub_bounds` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebMidCert` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `midBTerm`, `midD1Lin`, `midBoxMargin`, `cfil_mid_d1_lin`, `cfil_mid_rem_lb`, `cfil_mid_box_cert`, `cfil_mid_box_cert_q` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebMid` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilHtilde_nonneg_of_Icc_mid` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoEst` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `rpow_one_add_le`, `one_sub_mul_le_rpow_neg`, `one_add_mul_sub_sq_le_rpow`, `two_sub_r_sub_two_rpow_ge`, `tCut`, `cfilHtilde_pos_at_T` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoSmall` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilHtilde_nonpos_small` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoLow` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilHtilde_nonpos_1C_large`, `cfilHtilde_nonpos_1C_lo` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoAff` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `Iv`, `AffIv`, `ebIv`, `affIn`, `nonpos_of_affUbCheck`, `two_rpow_one_sub_24_bounds`, `covers24Step2_mem` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoDeriv` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `deriv_sub_mul_cfilHtilde_pos` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoMid` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilHtilde_nonpos_Ioc_tCut` |
| `Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwo` | Section 6 (`sec:edmunds`, Eq. (6.1)) | `cfilPhi_nonneg_of_lt_one`, `carlen_frank_ivanisvili_lieb_ge_two` |
| `Papers.arxiv_2510_11443.BinomialInequalities` | Section 6 (`sec:edmunds`, Theorems 6.1–6.2, Corollary 6.3) | `carlen_frank_ivanisvili_lieb_le_two`, `edmunds_lang_ge_two`, `edmunds_lang_le_two`, `gjef_binomial_ineq_i_ge_two`, `gjef_binomial_ineq_i_le_two`, `gjef_binomial_ineq_ii_ge_two`, `gjef_binomial_ineq_ii_le_two`, `gtf_binomial_ineq_i_ge_two`, `gtf_binomial_ineq_i_le_two`, `gtf_binomial_ineq_ii_ge_two`, `gtf_binomial_ineq_ii_le_two` |
| `Papers.arxiv_2510_11443` | Umbrella module | Re-exports all 20 modules above |

## Shared Carriers Reused

- `Real.Gamma` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`) and `ProbabilityTheory.beta` (`Mathlib.Probability.Distributions.Beta`, `TauCeti.Analysis.SpecialFunctions.Beta`)
- `ascPochhammer` (`Mathlib.RingTheory.Polynomial.Pochhammer`)
- `ordinaryHypergeometric` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`) and hypergeometric summation / Euler integral identities (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.{Gauss,BetaEuler}`)
- `Real.piP`, `Real.sinP`, `Real.cosP` (`PaperLib.Analysis.SpecialFunctions.GeneralizedSine`)
- `TauCeti.Real.{legendreK,legendreEc,jacobiSn,jacobiCn,jacobiDn}` (`TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic`)

## Formalization Notes

Two localized discrepancies were identified in `arxiv_2024jacobi3para.tex` (`arXiv:2510.11443`), repaired in the corresponding theorems, and verified with standard-Lean-axioms disproof theorems inside `namespace Papers.arxiv_2510_11443`:

1. **Theorem 3.1 (iii) (`\label{prop:snode}`, Eqs. `(3.5)`–`(3.6)`, `arxiv_2024jacobi3para.tex:429-441,470-481`, `arXiv:2510.11443`)**
   - **Regularity condition on Eq. `(3.5)` and proof line `471`**: Theorem 3.1 (iii) states Eq. `(3.5)` on all of $\mathbb{R}$ for arbitrary $p, q, r > 1$ and $k \in [0, 1)$, and line `471` of the proof asserts $\phi_{q^*}(\cn_{p,q,r} x) \in C^1(\mathbb{R})$. When $p > q^*$, $|\phi_{q^*}(\cn_{p,q,r}(t, k))| \asymp |t - x_0|^{(q^*-1)/(p-1)}$ near any zero $x_0 = (2m+1)K_{p,q,r}(k)$ of $\cn_{p,q,r}(\cdot, k)$ with $(q^*-1)/(p-1) \in (0, 1)$, so neither $\phi_{q^*}(\cn_{p,q,r}(\cdot, k))$ nor $\phi_{q^*}((\phi_{r^*}(\dn_{p,q,r}(\cdot, k)))')$ is differentiable at $x_0 = K_{p,q,r}(k)$. Both claims are refuted under standard Lean axioms in `Papers.arxiv_2510_11443.not_differentiableAt_signedPower_conjExp_cnPQR_at_KPQR`, `Papers.arxiv_2510_11443.not_differentiableAt_signedPower_deriv_signedPower_dnPQR_at_KPQR`, and the concrete counterexample $(p, q, r, k) = (3, 3, 2, 1/2)$ (`Papers.arxiv_2510_11443.theorem3_1_iii_counterexample`).
   - **Modulus domain and proof typo**: Eqs. `(3.5)` and `(3.6)` divide by $k^q$ and $k^{p^*}$, requiring $k \in (0, 1)$ (whereas at $k = 0$, $\dn_{p,q,r}(x, 0) = 1$ identically). Additionally, proof line `477` contains a sign typo writing `(1 - 1/k^q - 1/k^q y^r)` instead of `(1 - 1/k^q + (1/k^q) y^r)`.
   - **Sharp repair**: Eq. `(3.5)` holds pointwise wherever $\cn_{p,q,r}(x, k) \ne 0$ for all $p, q, r > 1$ and $k \in (0, 1)$ (`Papers.arxiv_2510_11443.hasDerivAt_signedPower_deriv_signedPower_dnPQR_of_cnPQR_ne_zero`), and globally on $\mathbb{R}$ under $p \le q^*$ (`Papers.arxiv_2510_11443.hasDerivAt_signedPower_deriv_signedPower_dnPQR`, with joint hypothesis non-vacuity proved in `Papers.arxiv_2510_11443.theorem3_1_iii_repaired_nonvacuous`). The scalar-field specialization Eq. `(3.6)` has $q = p^*$ so $p = q^*$ automatically holds globally for $k \in (0, 1)$ (`Papers.arxiv_2510_11443.hasDerivAt_signedPower_deriv_signedPower_dnPQR_scalarField`).

2. **Remark 5.9 (`arxiv_2024jacobi3para.tex:1434`, `arXiv:2510.11443`)**
   - **Discrepancy**: Line `1434` states $W(z_1, z_2; k) = -\alpha L(k)$, omitting the factor $q$ coming from Lemma 5.4 and the scaling $u(k)^2$.
   - **Disproof & repair**: The true identity $W(z_1, z_2; k) = -\alpha q L(k)$ and its constancy on $(0, 1)$ are proved in `Papers.arxiv_2510_11443.wronskian_legendreZ₁_legendreZ₂` and `Papers.arxiv_2510_11443.normalizedWronskian_const`. The literal unscaled equality $W(z_1, z_2; k) = -\alpha L(k)$ is refuted under standard Lean axioms whenever $\alpha \ne 0$ (`Papers.arxiv_2510_11443.wronskian_legendreZ₁_legendreZ₂_ne_tex`), with concrete counterexample $(p, q, r, k) = (2, 2, 2, 1/2)$ in `Papers.arxiv_2510_11443.remark5_9_literal_disproof`.
