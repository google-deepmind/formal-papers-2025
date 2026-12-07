# Blow-Up and Blow-Up-Time Estimates for a Singular Pseudo-Parabolic Equation with a Space-Time Variable Exponent (`arXiv:2506.04498v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the functional framework, Hardy and Sobolev inequalities, local well-posedness and continuation, energy identities, finite-time blow-up criteria, and upper and lower blow-up-time bounds in `arXiv:2506.04498v3`.

## Source & Attribution

- **Title**: *Blow-up and blow-up-time estimates for a singular pseudo-parabolic equation with a space-time variable exponent*
- **Author(s)**: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc Do, Nguyen Ngoc Trong
- **Copyright**: Copyright © 2026 Nguyen Thanh Tung, Le Xuan Truong, Tan Duc Do, Nguyen Ngoc Trong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04498 (`arXiv:2506.04498v3`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems compiled in Sections 1–4 of `arXiv:2506.04498v3` (`manuscript_v1.3.tex`) under standard Lean axioms:

- **Functional framework and admissibility (Section 1)**: dimensional constants (`hardyConst`, `sobolevStar`), admissibility conditions for the space-time variable exponent $p(x, t)$ (`IsAdmissibleExponent`, Eq. (1.1)) and coefficient $k(t)$ (`IsAdmissibleCoeff`, Eq. (1.2)), energy, Nehari, modified energy, and natural Hilbert energy functionals (`energyFunctional`, `nehariFunctional`, `modifiedEnergy`, `normEnergyFunctional`), weak solutions (Definition 1.1, `SatisfiesWeakEqAt`, `IsWeakSolutionOn`, `IsWeakSolution`), maximal weak solutions, global solutions, and finite-time blow-up (Definition 1.2, `IsWeakSolutionIco`, `IsMaximalWeakSolution`, `IsGlobalSolution`, `BlowsUpAt`).
- **Fundamental inequalities and local well-posedness (Section 2.1)**: Hardy inequality on $W^{1,2}_0(\Omega)$ for $n \ge 3$ (Lemma 2.1, `norm_hardyL_sq_le`, `integral_value_sq_div_norm_sq_le`), subcritical Sobolev embedding (Lemma 2.2, `sobolev_embedding_w1p0`), variable-exponent splitting (`rpow_le_rpow_max_add_rpow_min`), Lax–Milgram inversion of $\mathcal{A} = |x|^{-2} - \Delta$ and local well-posedness via Banach-space ODEs (Proposition 2.3, `exists_maximalWeakSolution`, `maximalWeakSolution_unique`, `maximalWeakSolution_blowsUp_of_lt_top`, `weakSolutionIco_exists_c1_on_Ico`).
- **Energy estimates and concavity (Section 2.2)**: logarithmic and remainder estimates (`mul_log_ge_neg_inv_exp`, `pTerm`, `neg_coeff_mul_pTerm_le`), energy dissipation and Nehari identities (Lemma 2.4, `energy_identity`, `normEnergyFunctional_hasDerivAt`, `energy_identity_of_isWeakSolutionOn`, `nehari_identity_of_isWeakSolutionOn`, `energy_identity_of_isWeakSolutionIco`), monotonicity of $K(t) = -E(u(t), t)$ (`negModifiedEnergy_mono`), and Levine's concavity lemma (Lemma 2.5, `levine_concavity_bound`, `levine_concavity_bound_ae`, `levine_concavity_bound_ae_le`).
- **Blow-up time upper bounds (Section 3)**: finite-time blow-up and explicit upper blow-up-time estimates for negative initial modified energy $E(u_0, 0) < 0$ (Theorem 1.3, `blowup_upper_bound_neg_energy`, `maximal_blowup_upper_bound_neg_energy`, `exists_maximalWeakSolution_blowup_neg_energy`) and nonnegative subcritical initial modified energy $0 \le C_1 E(u_0, 0) < L(0)$ (Theorem 1.4, `posEnergyC1`, `blowup_upper_bound_pos_energy`, `maximal_blowup_upper_bound_pos_energy`, `exists_maximalWeakSolution_blowup_pos_energy`).
- **Blow-up time lower bound (Section 4)**: uniform constant $C^* = C^*(\Omega, n, p^\pm, k_\infty) > 0$ and integral/algebraic lower bounds on $T^*$ across the full Sobolev-subcritical range $2 < p^- \le p^+ < 2^*$ with $\gamma^\pm = p^\pm / 2$ (Theorem 1.5, `lowerBoundGamma`, `blowup_lower_bound_of_mem_Ico`, `blowup_lower_bound`, `maximal_blowup_lower_bound_of_mem_Ico`, `maximal_blowup_lower_bound`).
- **Intended-domain non-vacuity witnesses**: explicit joint witnesses on the 3-dimensional unit ball $B(0, 1) \subset \mathbb{R}^3$ inhabiting all standing hypotheses, finite-time blowing-up maximal weak solutions in both energy regimes, and the uniform lower bound (`joint_intended_domain_nonvacuous`, `blowup_lower_bound_witness_pos`).

## Module Organization

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2506_04498.lean`](Papers/arxiv_2506_04498/) | Root export | Re-exports the package submodules |
| [`Papers/arxiv_2506_04498/Hardy.lean`](Papers/arxiv_2506_04498/Hardy.lean) | Section 2.1 (Lemma 2.1) | `memLp_value_div_norm`, `hardyL`, `hardyL_apply_ae`, `norm_hardyL_le` |
| [`Papers/arxiv_2506_04498/BanachODE.lean`](Papers/arxiv_2506_04498/BanachODE.lean) | Section 2.1 (Prop. 2.3) | `IsBanachODESolOn`, `banachODE_unique_on`, `banachODE_local_exists`, `banachODE_exists_maximal`, `banachODE_c1_ext` |
| [`Papers/arxiv_2506_04498/Defs.lean`](Papers/arxiv_2506_04498/Defs.lean) | Section 1 | `hardyConst`, `sobolevStar`, `IsAdmissibleExponent`, `IsAdmissibleCoeff`, `energyFunctional`, `nehariFunctional`, `modifiedEnergy`, `normEnergyFunctional`, `SatisfiesWeakEqAt`, `IsWeakSolutionOn`, `IsWeakSolutionIco`, `IsMaximalWeakSolution`, `IsWeakSolution`, `IsGlobalSolution`, `BlowsUpAt` |
| [`Papers/arxiv_2506_04498/Embeddings.lean`](Papers/arxiv_2506_04498/Embeddings.lean) | Section 2.1 | `rpow_le_rpow_max_add_rpow_min`, `norm_hardyL_sq_le`, `integral_value_sq_div_norm_sq_le`, `sobolev_embedding_w1p0` (Lemma 2.2), `norm_value_sq_le_normEnergy` |
| [`Papers/arxiv_2506_04498/LocalWellPosednessNonlin.lean`](Papers/arxiv_2506_04498/LocalWellPosednessNonlin.lean) | Section 2.1 (Prop. 2.3) | `nonlinFn`, `nonlinFn_rpow_integrableOn`, `nonlinFn_sub_rpow_integral_le`, `tendsto_integral_nonlinFn_sub_rpow` |
| [`Papers/arxiv_2506_04498/LocalWellPosednessHelpers.lean`](Papers/arxiv_2506_04498/LocalWellPosednessHelpers.lean) | Section 2.1 (Prop. 2.3) | `norm_sq_le_mul_normEnergy`, `odeRHS`, `satisfiesWeakEqAt_iff_eq_odeRHS`, `odeRHS_bdd`, `odeRHS_lipschitzOn`, `odeRHS_continuousOn` |
| [`Papers/arxiv_2506_04498/LocalWellPosedness.lean`](Papers/arxiv_2506_04498/LocalWellPosedness.lean) | Section 2.1 (Prop. 2.3) | `weakSolutionOn_exists_c1_representative`, `weakSolutionOn_unique`, `weakSolutionIco_c1_on_lt`, `weakSolutionIco_exists_c1_on_Ico`, `exists_maximalWeakSolution`, `maximalWeakSolution_unique`, `maximalWeakSolution_blowsUp_of_lt_top` |
| [`Papers/arxiv_2506_04498/EnergyIdentityHelpers.lean`](Papers/arxiv_2506_04498/EnergyIdentityHelpers.lean) | Section 2.2 | `mul_log_ge_neg_inv_exp`, `pTerm`, `integrable_pTerm`, `neg_coeff_mul_pTerm_le`, `normEnergyFunctional_hasDerivAt` (Lemma 2.4(2)), `tendsto_time_energy_quotient` |
| [`Papers/arxiv_2506_04498/EnergyIdentity.lean`](Papers/arxiv_2506_04498/EnergyIdentity.lean) | Section 2.2 | `energyFunctional_hasDerivWithinAt`, `energyFunctional_hasDerivAt`, `continuousOn_energy_dissipation`, `energy_identity` (Lemma 2.4(1)) |
| [`Papers/arxiv_2506_04498/EnergyMonotonicity.lean`](Papers/arxiv_2506_04498/EnergyMonotonicity.lean) | Section 2.2 | `negModifiedEnergy_hasDerivAt_ge`, `negModifiedEnergy_mono`, `levine_concavity_bound`, `levine_concavity_bound_ae`, `levine_concavity_bound_ae_le` (Lemma 2.5) |
| [`Papers/arxiv_2506_04498/UpperBoundsNeg.lean`](Papers/arxiv_2506_04498/UpperBoundsNeg.lean) | Section 3 | `normEnergyFunctional_pos_of_ne_zero`, `normEnergyFunctional_deriv_ge_mul_negModifiedEnergy`, `blowup_upper_bound_neg_energy`, `blowup_upper_bound_neg_energy_eq_norm_sq` (Theorem 1.3) |
| [`Papers/arxiv_2506_04498/UpperBounds.lean`](Papers/arxiv_2506_04498/UpperBounds.lean) | Section 3 | `posEnergyC1`, `blowup_upper_bound_pos_energy` (Theorem 1.4) |
| [`Papers/arxiv_2506_04498/LowerBounds.lean`](Papers/arxiv_2506_04498/LowerBounds.lean) | Section 4 | `lowerBoundGamma`, `normEnergyFunctional_deriv_le_rpow_add`, `integral_Ioi_inv_rpow_add_pos`, `blowup_lower_bound_of_mem_Ico`, `blowup_lower_bound` (Theorem 1.5) |
| [`Papers/arxiv_2506_04498/MainTheorems.lean`](Papers/arxiv_2506_04498/MainTheorems.lean) | Sections 1–4 | `integrable_hardyL_norm_sq_of_isWeakSolutionOn`, `energy_identity_of_isWeakSolutionOn`, `nehari_identity_of_isWeakSolutionOn`, `maximal_blowup_upper_bound_neg_energy`, `maximal_blowup_upper_bound_pos_energy`, `maximal_blowup_lower_bound`, `blowsUpAt_of_not_isGlobalSolution` |
| [`Papers/arxiv_2506_04498/Witnesses.lean`](Papers/arxiv_2506_04498/Witnesses.lean) | Verification | `unitBall3`, `witnessExponent`, `witnessCoeff_scaled`, `joint_intended_domain_nonvacuous`, `blowup_lower_bound_witness_pos` |
