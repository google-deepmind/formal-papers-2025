# Formalization of `arXiv:2512.18358v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Razvan C. Fetecau and Hansol Park, *"Ground states and phase transitions for an aggregation model with fast diffusion on sphere"* (`arXiv:2512.18358v1`).

## Scope & Verification

Every compiled definition, lemma, proposition, theorem, remark, and appendix derivation in `Sphere-fast_diffusion_Final.tex` is formalized and proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems. All declarations live inside `namespace Papers.arxiv_2512_18358` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin (d + 1))`, `Metric.sphere 0 1`, `(volume : Measure _).toSphere`, and `TauCeti.Probability.uniformSphereMeasure`).

Section 3.3 (*Numerical illustrations*) presents numerical plots for `(d, m) = (2, 1/2)`, `(3, 1/4)`, and `(5, 3/10)` rather than new mathematical claims; those exact parameter triples are instantiated as genuine-domain non-vacuity witnesses in `Papers.arxiv_2512_18358.nonvacuity_global_minimizers_cases`.

Two typographical discrepancies in the source preprint (Remark 3.1 and the printed exponent range of Theorem 4.1 part b), together with a reversed interval in the caption of Figure 6) are documented with formal disproofs and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2512_18358.lean`](Papers/arxiv_2512_18358/) — umbrella module re-exporting all 11 components.
- [`Energy.lean`](Papers/arxiv_2512_18358/Energy.lean) — free energy `sphereFastDiffusionEnergy`, center of mass `sphereBarycenter`, equivalent quadratic and barycenter forms, orthogonal invariance, uniform lower bound, probability densities, mixed measures, and `admissibleSymSet`.
- [`Symmetry.lean`](Papers/arxiv_2512_18358/Symmetry.lean) — Möbius-map perturbation calculus (Appendix A), single-Dirac concentration of singular parts (Lemma 2.1), exclusion of pure Dirac minimizers (Lemma 2.2), radial symmetry and alignment of global minimizers (Lemma 2.3), and infimum equality on `admissibleSymSet`.
- [`CriticalPoints.lean`](Papers/arxiv_2512_18358/CriticalPoints.lean) — hyperspherical zonal integration, half-angle Beta/Gamma integrals, Euler–Lagrange equations for AC (`acEqDensity`) and mixed (`singRegDensity`) equilibria, sharp integrability criterion `m < 1 - 2 / d` (Remark 2.1), and explicit barycenter `sBar` (Appendix E).
- [`UniformStability.lean`](Papers/arxiv_2512_18358/UniformStability.lean) — uniform density `uniformDensity`, Lagrange multiplier `lambdaUni`, critical strength `kappa1`, infimum of `calFFunctional` (Lemma 2.4), AC first/second variations, nonlinear instability for `κ > κ₁`, and singular-perturbation right-derivative positivity (Proposition 2.1).
- [`HFunction.lean`](Papers/arxiv_2512_18358/HFunction.lean) — `thetaIntegral0`, `thetaIntegral1`, `sFun`, `HFun`, `kappa2`, integration by parts, derivatives of `sFun` and `HFun`, strict antitonicity of `sFun`, `η → ∞` limit `κ₁⁻¹` (Lemma 3.2 and Appendix C), `η ↘ 1` limits, explicit Gamma formula for `κ₂`, and `κ₂ → ∞` as `m ↗ 1 - 2 / d` (Remark 3.4 and Appendix D).
- [`HMonotonicity.lean`](Papers/arxiv_2512_18358/HMonotonicity.lean) — hyperbolic substitution `η = coth β`, Chebyshev integral analysis (Appendix B), monotonicity and constancy regimes of `HFun` (Lemma 3.1), repaired strict increase for `d ∈ {1, 2}`, and concrete disproof of Remark 3.1.
- [`ACBranch.lean`](Papers/arxiv_2512_18358/ACBranch.lean) — ordering between `κ₁` and `κ₂`, unique branch `(etaKappa, sKappa, lambdaKappa, eqDensityKappa)`, monotonicity, differentiability, Euler–Lagrange verification, and boundary limits at `κ₁`, `κ₂`, and `∞` (Proposition 3.1 part a).
- [`PhaseTransitions.lean`](Papers/arxiv_2512_18358/PhaseTransitions.lean) — `fKappa`, `gSing`, `kappaOfAlpha`, `alphaBar`, `kappa3`, unique and paired singular-weight branches `alphaKappa` and `alphaTildeKappa` (Lemma 3.3), mixed equilibria `mixedEqKappa` and `mixedEqTildeKappa`, Euler–Lagrange verification, and weak convergence `μ_{α_κ} → δ_{x₀}` as `κ → ∞` (Proposition 3.1 part b).
- [`EnergyComparison.lean`](Papers/arxiv_2512_18358/EnergyComparison.lean) — closed-form energy differences between `ρ_uni`, `ρ_κ`, `μ_{α_κ}`, and `μ_{α̃_κ}`, strict monotonicity with respect to `κ`, branch ordering in Case iii, and existence/uniqueness of `kappaC ∈ (κ₃, κ₁)` (Section 4 Steps 1–4).
- [`ProfileDuality.lean`](Papers/arxiv_2512_18358/ProfileDuality.lean) — inverse barycenter map `etaOfS`, convex duality `profileEnergy d m κ ‖c_ν‖ ≤ E[ν]` for every probability measure `ν` on `S^d`, continuity, and exact derivatives of `profileEnergy` on `(0, sMax)` and `(s̄, 1)`.
- [`GlobalMinimizers.lean`](Papers/arxiv_2512_18358/GlobalMinimizers.lean) — 1-D minimization of `profileEnergy` across Cases i–iii, global minimization on `P(S^d)` for Theorem 4.1 parts a) and repaired part b), concrete disproofs of the literal printed Case iii range and `(κ₁, κ₃)` interval, and non-vacuity witnesses on `S^2`, `S^3`, and `S^5`.

## Result Correspondence

| Source item | Main Lean declaration(s) in `Papers.arxiv_2512_18358` |
| :--- | :--- |
| Section 2 (`eqn:energy-cmform`, `eqn:energy-s`, `eqn:Psym`) | `sphereFastDiffusionEnergy_eq_inner_form`, `sphereFastDiffusionEnergy_eq_barycenter_form`, `admissibleSymSet`, `sInf_admissibleSymSet_eq_sInf_isProbabilityMeasure` |
| Lemma 2.1 & Appendix A (`Lemma:Dirac-delta-concentration`) | `not_isGlobalEnergyMinimizer_of_singularPart_not_dirac`, `hasDerivAt_inner_sphereMobiusMap`, `lt_norm_barycenter_two_dirac_rot` |
| Lemma 2.2 (`lem:single-delta`) | `not_isGlobalEnergyMinimizer_dirac`, `sphereFastDiffusionEnergy_dirac_unif_mix` |
| Lemma 2.3 (`lem:symmetry-steady-states`) | `exists_radiallySymmetric_of_isGlobalEnergyMinimizer`, `exists_radiallySymmetric_aligned_of_isGlobalEnergyMinimizer` |
| Section 2.2, Remark 2.1 & Appendix E (`rmk:rho-integr`, `eqn:equil-rho-reg`) | `acEqDensity_eulerLagrange`, `integrable_one_sub_inner_rpow_iff`, `isSphereProbDensity_singRegDensity`, `densityBarycenter_singRegDensity`, `singRegDensity_eulerLagrange_rho`, `singRegDensity_eulerLagrange_alpha` |
| Lemma 2.4 (`lem:minF`) | `sInf_calFFunctional_eq`, `calFFunctional_ge` |
| Proposition 2.1 (`prop:stab-unif`, `eqn:kappa1`) | `acSecondVar_nonneg_iff_le_kappa1`, `exists_acPerturb_energy_lt_of_kappa1_lt`, `derivWithin_singularPerturb_energy_pos`, `hasDerivWithinAt_singularPerturb_uniform_energy` |
| Lemma 3.1 & Appendix B (`lem:H-monotone`) | `HFun_strictMonoOn_Ioi`, `HFun_strictMonoOn_Ici`, `HFun_strictAntiOn_Ioi`, `HFun_strictAntiOn_Ici`, `HFun_const_on_Ioi` |
| Remark 3.1 (`rmk:d12`, see [Formalization Notes](#formalization-notes)) | `not_strictAntiOn_HFun_d2_half` (disproof), `HFun_strictMonoOn_Ioi_of_le_two` (repair) |
| Lemma 3.2 & Appendix C (`lem:Hlim`) | `tendsto_HFun_inv_atTop`, `tendsto_HFun_atTop` |
| Remark 3.4 & Appendix D (`kappa2-exp`) | `kappa2_eq_gammaFormula`, `tendsto_kappa2_atTop` |
| Lemma 3.3 (`lem:alpha`) | `existsUnique_fKappa_eq_gSing_case_ii`, `existsUnique_lower_and_upper_fKappa_eq_gSing_case_iii`, `fKappa_eq_gSing_at_kappa3_iff`, `existsUnique_fKappa_eq_gSing_ge_kappa2_case_iii`, `tendsto_alphaTildeKappa_nhdsLT_kappa2_case_iii` |
| Proposition 3.1 (`prop:bif`) | `existsUnique_HFun_eq_inv_case_i`, `existsUnique_HFun_eq_inv_case_ii`, `existsUnique_HFun_eq_inv_case_iii`, `isSphereProbDensity_eqDensityKappa`, `eqDensityKappa_eulerLagrange`, `mixedEqKappa_eulerLagrange_rho`, `mixedEqKappa_eulerLagrange_alpha`, `mixedEqTildeKappa_eulerLagrange_rho`, `mixedEqTildeKappa_eulerLagrange_alpha`, `tendsto_integral_mixedEqKappa_atTop` |
| Theorem 4.1 (`thm:global-min`, see [Formalization Notes](#formalization-notes)) | `global_energy_minimizers_part_a_case_i`, `global_energy_minimizers_part_a_case_ii`, `global_energy_minimizers_part_b`, `not_thm_global_min_part_b_literal_d3_quarter`, `Ioo_kappa1_kappa3_eq_empty_case_iii`, `nonvacuity_global_minimizers_cases` |

## Source & Attribution

- **Title**: *Ground states and phase transitions for an aggregation model with fast diffusion on sphere*
- **Author(s)**: Razvan C. Fetecau, Hansol Park
- **Copyright**: Copyright © 2025 Razvan C. Fetecau, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18358 (`arXiv:2512.18358v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records discrepancies between the compiled text of `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`) and the formalized mathematical statements. Each entry provides a compiling disproof of the literal printed claim under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp repaired statement proved in the formalization.

---

### 1. Monotonicity direction of `H(η)` for `d = 1` and `d = 2` (Remark 3.1)

- **Source location**: Remark 3.1, `Sphere-fast_diffusion_Final.tex:677-680` (`arXiv:2512.18358v1`).
- **Printed statement**: "Note that `d = 1` and `d = 2` in Lemma 3.1 are special, in the sense that for these cases, `H(η)` is strictly decreasing for all `0 < m < 1`."
- **Discrepancy**: In Appendix B, the sign of `H'(η)` is opposite to the sign of `A = 1 / (m - 1) + (d - 1) / 2`. For `d ∈ {1, 2}` and every `0 < m < 1`, we have `1 / (m - 1) < -1` while `(d - 1) / 2 ≤ 1 / 2`, hence `A < 0` and `H'(η) > 0`. Thus `H(η)` is **strictly increasing** (not strictly decreasing) on `(1, ∞)` for all `0 < m < 1` when `d ∈ {1, 2}` — matching Figure 1(a) and the surrounding text at lines 700 and 746.
- **Formal disproof**: `Papers.arxiv_2512_18358.not_strictAntiOn_HFun_d2_half` in [`HMonotonicity.lean`](Papers/arxiv_2512_18358/HMonotonicity.lean) proves `¬ StrictAntiOn (HFun 2 (1 / 2)) (Ioi 1)`.
- **Repaired statement**: `Papers.arxiv_2512_18358.HFun_strictMonoOn_Ioi_of_le_two` in [`HMonotonicity.lean`](Papers/arxiv_2512_18358/HMonotonicity.lean) proves `StrictMonoOn (HFun d m) (Ioi 1)` for `1 ≤ d ≤ 2` and `0 < m < 1`.

---

### 2. Printed Case iii exponent range in Theorem 4.1 part b)

- **Source location**: Theorem 4.1 part b), `Sphere-fast_diffusion_Final.tex:1060` (`arXiv:2512.18358v1`).
- **Printed statement**: "In case iii) `1 - 2 / (d - 1) < m < 1 - 2 / d`, there exists `κ₃ < κ_c < κ₁` such that the global energy minimizer on `P(S^d)` is the uniform distribution `ρ_uni` when `κ < κ_c`, and the measure-valued equilibrium `μ_{α_κ}` when `κ > κ_c`."
- **Discrepancy**: The printed inequality `1 - 2 / (d - 1) < m < 1 - 2 / d` repeats the Case ii exponent range from part a) rather than the Case iii range `0 < m < 1 - 2 / (d - 1)` (applicable for `d ≥ 4`) defined in Section 3.1 and Proposition 3.1. On the printed range `1 - 2 / (d - 1) < m < 1 - 2 / d`, we have `κ₁ < κ₂`, no measure-valued equilibrium solving `f_κ(α) = g(α)` exists for `κ ≤ κ₂` (hence no threshold `κ_c < κ₁` gives `μ_{α_κ}` for all `κ > κ_c`), and the uniform distribution fails to minimize `E` for `κ ∈ (κ₁, κ₂)`.
- **Formal disproof**: `Papers.arxiv_2512_18358.not_thm_global_min_part_b_literal_d3_quarter` in [`GlobalMinimizers.lean`](Papers/arxiv_2512_18358/GlobalMinimizers.lean) proves at `(d, m) = (3, 1 / 4)` that `1 - 2 / (d - 1) < m < 1 - 2 / d` holds, `κ₁ < κ₂`, no `κ_c < κ₁` yields a solution to `f_κ(α) = g(α)` for all `κ > κ_c`, and `uniformSphereMeasure E(3)` is not a global minimizer for any `κ ∈ (κ₁, κ₂)`.
- **Repaired statement**: `Papers.arxiv_2512_18358.global_energy_minimizers_part_b` in [`GlobalMinimizers.lean`](Papers/arxiv_2512_18358/GlobalMinimizers.lean) proves Theorem 4.1 part b) on the intended Case iii range `d ≥ 4`, `0 < m < 1 - 2 / (d - 1)`.

---

### 3. Reversed critical interval `(κ₁, κ₃)` in Figure 6 caption

- **Source location**: Figure 6 caption, `Sphere-fast_diffusion_Final.tex:1035` (`arXiv:2512.18358v1`).
- **Printed statement**: "A fourth critical value `κ_c ∈ (κ₁, κ₃)` exists in this case."
- **Discrepancy**: In Case iii (`d ≥ 4`, `0 < m < 1 - 2 / (d - 1)`), `κ₃ < κ₂ < κ₁`, so the open interval `(κ₁, κ₃)` is empty; the intended interval is `(κ₃, κ₁)`, as stated in Theorem 4.1 part b) (line 1060).
- **Formal disproof**: `Papers.arxiv_2512_18358.Ioo_kappa1_kappa3_eq_empty_case_iii` in [`GlobalMinimizers.lean`](Papers/arxiv_2512_18358/GlobalMinimizers.lean) proves `kappa3 d m < kappa1 d m ∧ Ioo (kappa1 d m) (kappa3 d m) = ∅`.
- **Repaired statement**: `Papers.arxiv_2512_18358.kappa3_lt_kappaC` and `Papers.arxiv_2512_18358.kappaC_lt_kappa1` in [`EnergyComparison.lean`](Papers/arxiv_2512_18358/EnergyComparison.lean) (and `global_energy_minimizers_part_b` in [`GlobalMinimizers.lean`](Papers/arxiv_2512_18358/GlobalMinimizers.lean)) prove `κ_c ∈ (κ₃, κ₁)`.

---

### Non-Vacuity Verification

`Papers.arxiv_2512_18358.nonvacuity_global_minimizers_cases` in [`GlobalMinimizers.lean`](Papers/arxiv_2512_18358/GlobalMinimizers.lean) exhibits concrete genuine-domain witnesses on `S^2` (`m = 1/2`, Case i), `S^3` (`m = 1/4`, Case ii), and `S^5` (`m = 3/10`, Case iii) simultaneously inhabiting all standing hypotheses and global minimizer conclusions.
