module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Yang, Fabrice Deluzet, "Multiscale
   numerical methods for isothermal fluid models of confined plasmas", arXiv:2502.19436 (v1),
   https://arxiv.org/abs/2502.19436v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_19436.APScheme
public import Papers.arxiv_2502_19436.ImplicitScheme

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Numerical Benchmark Profiles, Drift Scalings, Sheath Balances, and HIT-PSI Non-Vacuity

Formalizes the analytical profiles, perpendicular drift and mobility scalings, neutral-collision
rates, sheath ionization mass balance, pre-sheath and wall potential drops, and joint instantiation
on the `40 × 20` HIT-PSI staggered mesh from Section 4 and Appendix A of Chang Yang and Fabrice
Deluzet, *Multiscale numerical methods for isothermal fluid models of confined plasmas*
(`arXiv:2502.19436v1`), under standard Lean axioms.

## Main declarations
- **HIT-PSI profiles & drifts**: `hitPsiProfileFn`, `hitPsiProfileFn_mem_Ioo`,
  `hitPsiInitialDensity`, `hitPsiInitialDensity_bounds`, `hitPsiInitialDensity_pos`,
  `hitPsiDensityPerturb`, `hitPsiPerturbedDensity`, `hitPsiPerturbedDensity_bounds`,
  `hitPsiPerturbedDensity_pos`, `electronPerpDrift_radial_grad`, `perpMobilityMatrix_radial_grad`.
- **HIT-PSI `40 × 20` mesh**: `hitPsiMeshFaceDensity`, `hitPsiMeshFaceDensity_pos`,
  `hitPsiPerturbedMeshFaceDensity`, `hitPsi_mesh_schemes_nonvacuity`,
  `hitPsi_apMomentumSol_zero_lam_indep_residual`, `hitPsi_perturbed_mesh_ap_wellPosed`.
- **Neutral collisions & sheath**: `neutralCollisionProfile`, `neutralCollisionProfile_mem_Ioo`,
  `strictAnti_neutralCollisionProfile`, `neutralSetting1_recomb_lt`, `neutralSetting2_recomb_lt`,
  `neutralCollision_drag_inv_mem_Ioo`, `sheathIonizationFreq`,
  `integral_sheathIonization_source_eq`, `steady_sheath_continuity_balance`,
  `sheathElectronFluxLeft`, `sheathElectronFluxRight`, `sheathElectronFlux_signs`,
  `presheathPotentialDrop`, `wallPotentialDrop`, `presheathPotentialDrop_lt_wallPotentialDrop`,
  `wallPotentialDrop_sheath_massRatio`.

## Source correspondence
`paper-arxiv.tex` (`arXiv:2502.19436v1`): Section 4 (lines 817–1033: Sections 4.1–4.2 HIT-PSI
confinement tests, lines 819–922; Section 4.3 neutral-collision tests, lines 923–972;
Section 4.4 isothermal sheath tests, lines 989–1033) and Appendix A (lines 1056–1119: Table 2).

## Formalization Notes
In Section 4.3 (`paper-arxiv.tex:929–931`), the prose describes `ν(y) = (1/2)(1 + tanh(5 - 10 y))`
as vanishing near `y = 0` and close to `1` near `y = 1`, whereas the displayed formula is strictly
decreasing from `≈ 1` at `y = 0` to `≈ 0` at `y = 1` (`neutralCollisionProfile`,
`strictAnti_neutralCollisionProfile`).
-/

public section
namespace Papers.arxiv_2502_19436
open Matrix Filter MeasureTheory
open scoped BigOperators Topology

/-! ### 1. Strong-Magnetic-Field Confinement and HIT-PSI Radial Profiles -/

/-- Hyperbolic-tangent radial beam profile `f_n(x) = tanh(100 * (0.02 - x))` for HIT-PSI. -/
noncomputable def hitPsiProfileFn (x : ℝ) : ℝ := Real.tanh (100 * (0.02 - x))
theorem hitPsiProfileFn_def (x : ℝ) : hitPsiProfileFn x = Real.tanh (100 * (0.02 - x)) := by rfl
@[simp] theorem hitPsiProfileFn_transition : hitPsiProfileFn 0.02 = 0 := by simp [hitPsiProfileFn]
/-- For every radial coordinate `x : ℝ`, `hitPsiProfileFn x` lies strictly in `(-1, 1)`. -/
theorem hitPsiProfileFn_mem_Ioo (x : ℝ) : -1 < hitPsiProfileFn x ∧ hitPsiProfileFn x < 1 :=
  abs_lt.mp (Real.abs_tanh_lt_one (100 * (0.02 - x)))
/-- `hitPsiProfileFn` is strictly decreasing along the radial coordinate `x`. -/
theorem strictAnti_hitPsiProfileFn : StrictAnti hitPsiProfileFn :=
  fun _ _ h ↦ Real.tanh_strictMono (by linarith)
/-- `hitPsiProfileFn x` is strictly positive precisely inside the beam core `x < 0.02`. -/
theorem hitPsiProfileFn_pos_iff {x : ℝ} : 0 < hitPsiProfileFn x ↔ x < 0.02 := by
  rw [← hitPsiProfileFn_transition]; exact strictAnti_hitPsiProfileFn.lt_iff_gt
/-- Initial species density `n_α(x) = (1 / 2) * (1 + f_n(x) + 10⁻⁴ * (1 - f_n(x)))` in HIT-PSI. -/
noncomputable def hitPsiInitialDensity (x : ℝ) : ℝ :=
  (1 / 2) * (1 + hitPsiProfileFn x + (1e-4 : ℝ) * (1 - hitPsiProfileFn x))
theorem hitPsiInitialDensity_def (x : ℝ) : hitPsiInitialDensity x =
    (1 / 2) * (1 + hitPsiProfileFn x + (1e-4 : ℝ) * (1 - hitPsiProfileFn x)) := by rfl
/-- At the radial transition `x = 0.02`, `hitPsiInitialDensity` equals `(1 + 10⁻⁴) / 2`. -/
theorem hitPsiInitialDensity_transition : hitPsiInitialDensity 0.02 = (1 + (1e-4 : ℝ)) / 2 := by
  simp [hitPsiInitialDensity]; ring
/-- Uniform core-to-vacuum bounds `10⁻⁴ < hitPsiInitialDensity x < 1` for all `x : ℝ`. -/
theorem hitPsiInitialDensity_bounds (x : ℝ) :
    (1e-4 : ℝ) < hitPsiInitialDensity x ∧ hitPsiInitialDensity x < 1 := by
  obtain ⟨hlo, hhi⟩ := hitPsiProfileFn_mem_Ioo x
  rw [hitPsiInitialDensity_def]; exact ⟨by linarith, by linarith⟩
/-- Strict positivity of `hitPsiInitialDensity` everywhere on `ℝ`. -/
theorem hitPsiInitialDensity_pos (x : ℝ) : 0 < hitPsiInitialDensity x :=
  lt_trans (by norm_num) (hitPsiInitialDensity_bounds x).1
/-- `hitPsiInitialDensity` is strictly decreasing with respect to the radial coordinate `x`. -/
theorem strictAnti_hitPsiInitialDensity : StrictAnti hitPsiInitialDensity := fun x₁ x₂ h ↦ by
  have hf := strictAnti_hitPsiProfileFn h; rw [hitPsiInitialDensity_def, hitPsiInitialDensity_def]
  linarith
/-- Two-dimensional sinusoidal density perturbation `δn_α(x, y) = n_α(x) * (10⁻² * sin(2π y))`. -/
noncomputable def hitPsiDensityPerturb (x y : ℝ) : ℝ :=
  hitPsiInitialDensity x * ((1e-2 : ℝ) * Real.sin (2 * Real.pi * y))
theorem hitPsiDensityPerturb_def (x y : ℝ) : hitPsiDensityPerturb x y =
    hitPsiInitialDensity x * ((1e-2 : ℝ) * Real.sin (2 * Real.pi * y)) := by rfl
/-- Perturbed initial density `n_α(x) + δn_α(x, y)` for the HIT-PSI stability test. -/
noncomputable def hitPsiPerturbedDensity (x y : ℝ) : ℝ :=
  hitPsiInitialDensity x + hitPsiDensityPerturb x y
theorem hitPsiPerturbedDensity_def (x y : ℝ) :
    hitPsiPerturbedDensity x y = hitPsiInitialDensity x + hitPsiDensityPerturb x y := by rfl
/-- Relative bounds `0.99 * hitPsiInitialDensity x ≤ hitPsiPerturbedDensity x y ≤ 1.01 * n_α(x)`. -/
theorem hitPsiPerturbedDensity_bounds (x y : ℝ) :
    0.99 * hitPsiInitialDensity x ≤ hitPsiPerturbedDensity x y ∧
      hitPsiPerturbedDensity x y ≤ 1.01 * hitPsiInitialDensity x := by
  have hn := (hitPsiInitialDensity_pos x).le
  have hlo := Real.neg_one_le_sin (2 * Real.pi * y); have hhi := Real.sin_le_one (2 * Real.pi * y)
  rw [hitPsiPerturbedDensity_def, hitPsiDensityPerturb_def]; exact ⟨by nlinarith, by nlinarith⟩
/-- Strict positivity of the perturbed HIT-PSI initial density for all `(x, y) ∈ ℝ × ℝ`. -/
theorem hitPsiPerturbedDensity_pos (x y : ℝ) : 0 < hitPsiPerturbedDensity x y := by
  linarith [hitPsiInitialDensity_pos x, (hitPsiPerturbedDensity_bounds x y).1]
/-- Unit-periodicity of `hitPsiPerturbedDensity` along the magnetic-field coordinate `y`. -/
theorem hitPsiPerturbedDensity_periodic_y (x y : ℝ) :
    hitPsiPerturbedDensity x (y + 1) = hitPsiPerturbedDensity x y := by
  simp only [hitPsiPerturbedDensity_def, hitPsiDensityPerturb_def,
    show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-! ### 2. Radial Confinement and Poloidal Drift under `x`-Aligned Gradients -/

/-- Under purely radial `![dPx, 0, 0]` and `![Ex, 0, 0]` relative to `alignedB` (`εMe, ne ≠ 0`),
`electronPerpDrift` has zero `x`- and `y`-components and `z`-drift
`(εΩe / εMe) * (dPx / ne + η * Ex)`. -/
theorem electronPerpDrift_radial_grad {εΩe εMe ne η : ℝ} (hεM : εMe ≠ 0) (hne : ne ≠ 0)
    (dPx Ex : ℝ) :
    electronPerpDrift εΩe εMe ne η ![dPx, 0, 0] ![Ex, 0, 0] alignedB 0 = 0 ∧
      electronPerpDrift εΩe εMe ne η ![dPx, 0, 0] ![Ex, 0, 0] alignedB 1 = 0 ∧
      electronPerpDrift εΩe εMe ne η ![dPx, 0, 0] ![Ex, 0, 0] alignedB 2 =
        (εΩe / εMe) * (dPx / ne + η * Ex) := by
  by_cases hεΩ : εΩe = 0
  · subst hεΩ
    have hlim := tendsto_electronPerpDrift_zero εMe ne η ![dPx, 0, 0] ![Ex, 0, 0] alignedB
    simp [tendsto_nhds_unique (tendsto_pure_nhds _ 0) (hlim.mono_left (pure_le_nhds 0))]
  · let u : Fin 3 → ℝ := ![0, 0, (εΩe / εMe) * (dPx / ne + η * Ex)]
    have hB : alignedB ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (1 : Fin 3))
    have huB : dotProduct u alignedB = 0 := by rw [vec3_dotProduct]; simp [u]
    have hbal : ![dPx, 0, 0] + (η * ne) • ![Ex, 0, 0] +
        ((εMe / εΩe) * ne) • (u ⨯₃ alignedB) = 0 := by
      ext i; fin_cases i
      · simp only [u, Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          Matrix.cons_val_zero, cross_apply, alignedB_one, alignedB_two, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, zero_sub, smul_eq_mul]; field_simp; ring
      · simp [u, cross_apply]
      · simp [u, cross_apply]
    have heq := (electronPerpDrift_eq_of_drift_balance hεM hεΩ hne hB huB hbal).symm
    exact ⟨by simp [heq, u], by simp [heq, u], by simp [heq, u]⟩
/-- At the HIT-PSI electron scaling parameters `εΩe = 10⁻⁸` and `εMe = 10⁻⁶`, a radial gradient
produces zero radial drift and poloidal `z`-drift scaled by `10⁻²`. -/
theorem electronPerpDrift_radial_grad_hitPsi {ne : ℝ} (hne : ne ≠ 0) (η dPx Ex : ℝ) :
    electronPerpDrift (1e-8) (1e-6) ne η ![dPx, 0, 0] ![Ex, 0, 0] alignedB 0 = 0 ∧
      electronPerpDrift (1e-8) (1e-6) ne η ![dPx, 0, 0] ![Ex, 0, 0] alignedB 1 = 0 ∧
      electronPerpDrift (1e-8) (1e-6) ne η ![dPx, 0, 0] ![Ex, 0, 0] alignedB 2 =
        (1e-2 : ℝ) * (dPx / ne + η * Ex) := by
  obtain ⟨h0, h1, h2⟩ := electronPerpDrift_radial_grad
    (εΩe := 1e-8) (εMe := 1e-6) (η := η) (by norm_num) hne dPx Ex
  exact ⟨h0, h1, by rw [h2]; ring⟩
/-- Semi-discrete perpendicular mobility action on a purely radial 2D `(x, z)` vector `![gx, 0]` for
`εΩe ≠ 0`: suppressed radial `x`-response and skew-symmetric Hall `z`-response. -/
theorem perpMobilityMatrix_radial_grad {dt εΩe : ℝ} (hε : εΩe ≠ 0) (gx : ℝ) :
    (perpMobilityMatrix dt εΩe *ᵥ ![gx, 0]) 0 = (εΩe ^ 2 / (εΩe ^ 2 + dt ^ 2)) * gx ∧
      (perpMobilityMatrix dt εΩe *ᵥ ![gx, 0]) 1 = -((dt * εΩe) / (εΩe ^ 2 + dt ^ 2)) * gx := by
  have hden : εΩe ^ 2 + dt ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε) (sq_nonneg dt)).ne'
  let q : Fin 3 → ℝ :=
    ![(εΩe ^ 2 / (εΩe ^ 2 + dt ^ 2)) * gx, 0, -((dt * εΩe) / (εΩe ^ 2 + dt ^ 2)) * gx]
  let rhs3 : Fin 3 → ℝ := ![gx, 0, 0]
  have hstep : q + (dt / εΩe) • (q ⨯₃ alignedB) = rhs3 := by
    ext i; fin_cases i
    · simp only [q, rhs3, Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, cross_apply, alignedB_one, alignedB_two, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, mul_one, zero_sub, smul_eq_mul]; field_simp
    · simp [q, rhs3, cross_apply]
    · simp only [q, rhs3, Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val, cross_apply, alignedB_zero, alignedB_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, smul_eq_mul]; field_simp; ring
  have hq := (electron_momentum_step_iff hε q rhs3).mp hstep
  have hperp := (perpComp_electronMobilityMatrix_mulVec dt εΩe rhs3).symm
  rw [← hq, show perpComp rhs3 = ![gx, 0] by ext i; fin_cases i <;> simp [rhs3]] at hperp
  exact ⟨by simpa [q] using congrFun hperp 0, by simpa [q] using congrFun hperp 1⟩
/-- At `Δt = 10⁻³` and `εΩe = 10⁻⁸`, the radial mobility diagonal entry lies in `(0, 10⁻¹⁰)`. -/
theorem perpMobilityMatrix_radial_hitPsi_bounds :
    0 < (perpMobilityMatrix (1e-3) (1e-8) *ᵥ ![1, 0]) 0 ∧
      (perpMobilityMatrix (1e-3) (1e-8) *ᵥ ![1, 0]) 0 < (1e-10 : ℝ) := by
  rw [(perpMobilityMatrix_radial_grad (dt := 1e-3) (by norm_num : (1e-8 : ℝ) ≠ 0) 1).1]; norm_num

/-! ### 3. Joint Intended-Domain Non-Vacuity on the `40 × 20` HIT-PSI Mesh -/

/-- Sampled unperturbed HIT-PSI density on cell-centered radial nodes of `Fin 40 × Fin 20`. -/
noncomputable def hitPsiMeshFaceDensity (p : Fin 40 × Fin 20) : ℝ :=
  hitPsiInitialDensity (((p.1.1 : ℝ) + 1 / 2) * (0.2 / 40))
theorem hitPsiMeshFaceDensity_def (p : Fin 40 × Fin 20) :
    hitPsiMeshFaceDensity p = hitPsiInitialDensity (((p.1.1 : ℝ) + 1 / 2) * (0.2 / 40)) := by rfl
/-- Strict positivity of `hitPsiMeshFaceDensity` on every cell/edge of `Fin 40 × Fin 20`. -/
theorem hitPsiMeshFaceDensity_pos (p : Fin 40 × Fin 20) : 0 < hitPsiMeshFaceDensity p :=
  hitPsiInitialDensity_pos _
/-- Sampled perturbed HIT-PSI density on staggered edges of `Fin 40 × Fin 20`. -/
noncomputable def hitPsiPerturbedMeshFaceDensity (p : Fin 40 × Fin 20) : ℝ :=
  hitPsiPerturbedDensity (((p.1.1 : ℝ) + 1 / 2) * (0.2 / 40)) (((p.2.1 : ℝ) + 1) * (1 / 20))
theorem hitPsiPerturbedMeshFaceDensity_def (p : Fin 40 × Fin 20) :
    hitPsiPerturbedMeshFaceDensity p = hitPsiPerturbedDensity
      (((p.1.1 : ℝ) + 1 / 2) * (0.2 / 40)) (((p.2.1 : ℝ) + 1) * (1 / 20)) := by rfl
/-- Strict positivity of `hitPsiPerturbedMeshFaceDensity` across `Fin 40 × Fin 20`. -/
theorem hitPsiPerturbedMeshFaceDensity_pos (p : Fin 40 × Fin 20) :
    0 < hitPsiPerturbedMeshFaceDensity p := hitPsiPerturbedDensity_pos _ _
/-- Joint intended-domain verification on the `40 × 20` HIT-PSI staggered mesh (`Δy = 1/20`,
`Δt = 10⁻³`, `T_e = 2`, `ε_{M,e} = 10⁻⁶`, `λ = 10⁻⁶`, solver residual `r = 10⁻¹⁰`):
1. `L0`, `Lne`, and `LTe` are `Matrix.PosDef` and `IsStrictlyPositive` on `EuclideanSpace`;
2. `basicImplicitBlockOp` is `IsUnit` at `(λ, ξ) ∈ {(10⁻⁶, 1), (0, 1)}`, singular at
   `ξ = xiParam 0 10⁻³ = 0`, and amplifies a uniform `10⁻¹⁰` density residual to an exact `10⁻⁴`
   parallel momentum update rate;
3. `apBlockMatrix` and `twoStepAPMatrix` are `IsUnit` across all four regimes
   `(λ, ε_{M,e}) ∈ {10⁻⁶, 0} × {10⁻⁶, 0}`, and `apMomentumSol` is uniformly bounded on
   `[0, 10⁻⁶]` and converges as `ε_{M,e} → 0⁺`. -/
theorem hitPsi_mesh_schemes_nonvacuity :
    let L0 := negParallelLaplacianMatrix 40 20 (1 / 20)
    let Lne := negWeightedParallelLaplacianMatrix 40 20 (1 / 20) hitPsiMeshFaceDensity
    let LTe := negTempParallelLaplacianMatrix 40 20 (1 / 20) 2
    let L0_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) L0
    let Lne_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) Lne
    let LTe_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) LTe
    let xiHitPsi : ℝ := (1e-6 : ℝ) / (1e-3 : ℝ) ^ 2; let G := staggeredGradMatrix 40 20 (1 / 20)
    (L0.PosDef ∧ Lne.PosDef ∧ LTe.PosDef ∧
        IsStrictlyPositive L0_clm ∧ IsStrictlyPositive Lne_clm ∧ IsStrictlyPositive LTe_clm) ∧
      (IsUnit (basicImplicitBlockOp (1e-6) xiHitPsi L0_clm Lne_clm LTe_clm) ∧
        IsUnit (basicImplicitBlockOp 0 xiHitPsi L0_clm Lne_clm LTe_clm) ∧
        ¬ IsUnit (basicImplicitBlockOp (1e-6) (xiParam 0 (1e-3)) L0_clm Lne_clm LTe_clm) ∧
        ¬ IsUnit (basicImplicitBlockOp 0 (xiParam 0 (1e-3)) L0_clm Lne_clm LTe_clm)) ∧
      (∀ momTilde φNext : Fin 40 × Fin 20 → ℝ, ∃ neNext : Fin 40 × Fin 20 → ℝ,
        staggeredDivY (1 / 20) (boltzmannFullEdgeFlux (1 / 20) 2 hitPsiMeshFaceDensity
            neNext φNext) = (fun _ ↦ (1e-10 : ℝ)) ∧
          ‖(1 / (1e-3 : ℝ)) • (implicitParallelMomentumNext (1e-3) (1e-6) momTilde
              (boltzmannEdgeResidual (1 / 20) 2 hitPsiMeshFaceDensity neNext φNext) -
                momTilde)‖ = (1e-4 : ℝ)) ∧
      (IsUnit (apBlockMatrix (1e-6) (1e-3) (1e-6) L0 Lne LTe) ∧
        IsUnit (apBlockMatrix 0 (1e-3) (1e-6) L0 Lne LTe) ∧
        IsUnit (apBlockMatrix (1e-6) (1e-3) 0 L0 Lne LTe) ∧
        IsUnit (apBlockMatrix 0 (1e-3) 0 L0 Lne LTe)) ∧
      (IsUnit (twoStepAPMatrix (1e-6) (1e-3) (1e-6) L0 Lne LTe) ∧
        IsUnit (twoStepAPMatrix 0 (1e-3) (1e-6) L0 Lne LTe) ∧
        IsUnit (twoStepAPMatrix (1e-6) (1e-3) 0 L0 Lne LTe) ∧
        IsUnit (twoStepAPMatrix 0 (1e-3) 0 L0 Lne LTe)) ∧
      (∀ (lam : ℝ) (momTilde : Fin 40 × Fin 20 → ℝ)
          (b : ((Fin 40 × Fin 20 ⊕ Fin 40 × Fin 20) ⊕ Fin 40 × Fin 20) → ℝ),
        (∃ M : ℝ, ∀ εMe ∈ Set.Icc (0 : ℝ) (1e-6),
            ‖apMomentumSol lam (1e-3) εMe L0 Lne LTe G momTilde b‖ ≤ M) ∧
          Tendsto (fun εMe ↦ apMomentumSol lam (1e-3) εMe L0 Lne LTe G momTilde b)
            (𝓝[≥] 0) (nhds (apMomentumSol lam (1e-3) 0 L0 Lne LTe G momTilde b))) := by
  intro L0 Lne LTe L0_clm Lne_clm LTe_clm xiHitPsi G
  have hdy : (1 / 20 : ℝ) ≠ 0 := by norm_num
  have hTe : (0 : ℝ) < 2 := by norm_num
  have hxi : 0 < xiHitPsi := by dsimp [xiHitPsi]; norm_num
  have hL0 := posDef_negParallelLaplacianMatrix (Nx := 40) (Ny := 20) hdy
  have hLne := posDef_negWeightedParallelLaplacianMatrix hdy hitPsiMeshFaceDensity_pos
  have hLTe := posDef_negTempParallelLaplacianMatrix (Nx := 40) (Ny := 20) hdy hTe
  have hLTe_eq : LTe = (2 : ℝ) • L0 := negTempParallelLaplacianMatrix_eq_smul 40 20 (1 / 20) 2
  have hbas :=
    staggered_basicImplicitScheme_wellPosed_and_singular hdy hTe hitPsiMeshFaceDensity_pos
  have hap := fun lam ε (hε : 0 ≤ ε) ↦
    isUnit_apBlockMatrix_staggered lam (1e-3) hdy hTe.le hε hitPsiMeshFaceDensity_pos
  have h2s := fun lam ε (hε : 0 ≤ ε) ↦
    hLTe_eq ▸ isUnit_twoStepAPMatrix lam (1e-3) hL0 hLne hTe.le hε
  refine ⟨⟨hL0, hLne, hLTe, isStrictlyPositive_toEuclideanCLM_of_posDef hL0,
      isStrictlyPositive_toEuclideanCLM_of_posDef hLne,
      isStrictlyPositive_toEuclideanCLM_of_posDef hLTe⟩,
    ⟨hbas.2.1 hxi (1e-6), hbas.1 hxi.ne', by rw [xiParam_zero_left]; exact hbas.2.2 (1e-6),
      by rw [xiParam_zero_left]; exact hbas.2.2 0⟩, fun momTilde φNext ↦ ?_,
    ⟨hap (1e-6) (1e-6) (by norm_num), hap 0 (1e-6) (by norm_num),
      hap (1e-6) 0 le_rfl, hap 0 0 le_rfl⟩,
    ⟨h2s (1e-6) (1e-6) (by norm_num), h2s 0 (1e-6) (by norm_num),
      h2s (1e-6) 0 le_rfl, h2s 0 0 le_rfl⟩,
    fun lam momTilde b ↦ ⟨hLTe_eq ▸ exists_uniform_bound_apMomentumSol lam (1e-3) (1e-6) G hL0
        hLne hTe.le momTilde b,
      hLTe_eq ▸ tendsto_apMomentumSol_drift_limit lam (1e-3) G hL0 hLne hTe.le momTilde b⟩⟩
  obtain ⟨neNext, hdiv⟩ := exists_neNext_boltzmannEdgeResidual_const_div hdy hTe.ne'
    hitPsiMeshFaceDensity φNext (1e-10)
  exact ⟨neNext, hdiv, (norm_implicitParallelMomentum_rate_eq_of_const_residual
    (by norm_num) (by norm_num) (by norm_num) (1e-10) momTilde hdiv).trans (by norm_num)⟩
/-- At `λ = 0` on the `40 × 20` HIT-PSI mesh, `apMomentumSol` is invariant under both `ε_{M,e}` and
any Boltzmann solver residual `Rne` (including `10⁻¹⁰`). -/
theorem hitPsi_apMomentumSol_zero_lam_indep_residual (εMe : ℝ)
    (momTilde niNext neTilde Rφ Rκ Rne : Fin 40 × Fin 20 → ℝ) :
    let L0 := negParallelLaplacianMatrix 40 20 (1 / 20)
    let Lne := negWeightedParallelLaplacianMatrix 40 20 (1 / 20) hitPsiMeshFaceDensity
    let LTe := negTempParallelLaplacianMatrix 40 20 (1 / 20) 2
    let G := staggeredGradMatrix 40 20 (1 / 20)
    apMomentumSol 0 (1e-3) εMe L0 Lne LTe G momTilde (apRhsVec (1e-3) niNext neTilde Rφ Rκ Rne) =
      apMomentumSol 0 (1e-3) 0 L0 Lne LTe G momTilde (apRhsVec (1e-3) niNext neTilde Rφ Rκ 0) := by
  intro L0 Lne LTe G; have hdy : (1 / 20 : ℝ) ≠ 0 := by norm_num
  have hL0 := posDef_negParallelLaplacianMatrix (Nx := 40) (Ny := 20) hdy
  have hLne := posDef_negWeightedParallelLaplacianMatrix hdy hitPsiMeshFaceDensity_pos
  rw [apMomentumSol_zero_lam_eq (1e-3) εMe LTe G hL0 hLne,
    apMomentumSol_zero_lam_eq (1e-3) 0 LTe G hL0 hLne]
/-- Unconditional AP and two-step AP invertibility on the perturbed `40 × 20` HIT-PSI mesh for all
`λ, Δt : ℝ` and `0 ≤ ε_{M,e}`. -/
theorem hitPsi_perturbed_mesh_ap_wellPosed (lam dt : ℝ) {εMe : ℝ} (hε : 0 ≤ εMe) :
    let L0 := negParallelLaplacianMatrix 40 20 (1 / 20)
    let Lne := negWeightedParallelLaplacianMatrix 40 20 (1 / 20) hitPsiPerturbedMeshFaceDensity
    let LTe := negTempParallelLaplacianMatrix 40 20 (1 / 20) 2
    IsUnit (apBlockMatrix lam dt εMe L0 Lne LTe) ∧
      IsUnit (twoStepAPMatrix lam dt εMe L0 Lne LTe) := by
  intro L0 Lne LTe; have hdy : (1 / 20 : ℝ) ≠ 0 := by norm_num
  refine ⟨isUnit_apBlockMatrix_staggered lam dt hdy (by norm_num) hε
      hitPsiPerturbedMeshFaceDensity_pos, ?_⟩
  rw [show LTe = (2 : ℝ) • L0 from negTempParallelLaplacianMatrix_eq_smul 40 20 (1 / 20) 2]
  exact isUnit_twoStepAPMatrix lam dt (posDef_negParallelLaplacianMatrix hdy)
    (posDef_negWeightedParallelLaplacianMatrix hdy hitPsiPerturbedMeshFaceDensity_pos)
    (by norm_num) hε

/-! ### 4. Neutral-Particle Collision Profiles and Parallel Drag Damping -/

/-- Aligned neutral-particle collision profile `ν(y) = (1 / 2) * (1 + tanh(5 - 10 * y))`. -/
noncomputable def neutralCollisionProfile (y : ℝ) : ℝ := (1 / 2) * (1 + Real.tanh (5 - 10 * y))
theorem neutralCollisionProfile_def (y : ℝ) :
    neutralCollisionProfile y = (1 / 2) * (1 + Real.tanh (5 - 10 * y)) := by rfl
/-- Midpoint value `ν(1 / 2) = 1 / 2` of `neutralCollisionProfile`. -/
theorem neutralCollisionProfile_half : neutralCollisionProfile (1 / 2) = 1 / 2 := by
  rw [neutralCollisionProfile_def, show (5 : ℝ) - 10 * (1 / 2) = 0 by norm_num, Real.tanh_zero]
  norm_num
/-- Reflection symmetry `ν(1 - y) = 1 - ν(y)` of `neutralCollisionProfile` across `y = 1 / 2`. -/
theorem neutralCollisionProfile_one_sub (y : ℝ) :
    neutralCollisionProfile (1 - y) = 1 - neutralCollisionProfile y := by
  rw [neutralCollisionProfile_def, neutralCollisionProfile_def,
    show (5 : ℝ) - 10 * (1 - y) = -(5 - 10 * y) by ring, Real.tanh_neg]; ring
/-- For every `y : ℝ`, `neutralCollisionProfile y` lies strictly in `(0, 1)`. -/
theorem neutralCollisionProfile_mem_Ioo (y : ℝ) :
    0 < neutralCollisionProfile y ∧ neutralCollisionProfile y < 1 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (Real.abs_tanh_lt_one (5 - 10 * y))
  rw [neutralCollisionProfile_def]; exact ⟨by linarith, by linarith⟩
/-- `neutralCollisionProfile` is strictly decreasing along the aligned coordinate `y`. -/
theorem strictAnti_neutralCollisionProfile : StrictAnti neutralCollisionProfile := fun y₁ y₂ h ↦ by
  have ht := Real.tanh_strictMono (show 5 - 10 * y₂ < 5 - 10 * y₁ by linarith)
  rw [neutralCollisionProfile_def, neutralCollisionProfile_def]; linarith
/-- Ordering `0 < 0.1 * ν(y) < 0.6 * ν(y)` between electron and ion recombination rates. -/
theorem neutralSetting1_recomb_lt (y : ℝ) :
    0 < (0.1 : ℝ) * neutralCollisionProfile y ∧
      (0.1 : ℝ) * neutralCollisionProfile y < (0.6 : ℝ) * neutralCollisionProfile y := by
  have hν := (neutralCollisionProfile_mem_Ioo y).1; exact ⟨by linarith, by linarith⟩
/-- Ordering `0 < 0.1 * ν(y) < 0.7 * ν(y)` between electron and ion recombination rates. -/
theorem neutralSetting2_recomb_lt (y : ℝ) :
    0 < (0.1 : ℝ) * neutralCollisionProfile y ∧
      (0.1 : ℝ) * neutralCollisionProfile y < (0.7 : ℝ) * neutralCollisionProfile y := by
  have hν := (neutralCollisionProfile_mem_Ioo y).1; exact ⟨by linarith, by linarith⟩
/-- For `0 < dt`, the parallel collisional drag factor `(1 + dt * ν(y))⁻¹` lies in `(0, 1)`. -/
theorem neutralCollision_drag_inv_mem_Ioo {dt : ℝ} (hdt : 0 < dt) (y : ℝ) :
    0 < 1 / collisionalDragFactor dt (neutralCollisionProfile y) ∧
      1 / collisionalDragFactor dt (neutralCollisionProfile y) < 1 :=
  collisionalDragFactor_inv_bounds hdt (neutralCollisionProfile_mem_Ioo y).1
/-- Along `y`, `(1 + dt * ν(y))⁻¹` is strictly increasing for `0 < dt`. -/
theorem strictMono_neutralCollision_drag_inv {dt : ℝ} (hdt : 0 < dt) :
    StrictMono (fun y ↦ 1 / collisionalDragFactor dt (neutralCollisionProfile y)) := by
  intro y₁ y₂ hy; have hν := strictAnti_neutralCollisionProfile hy
  refine one_div_lt_one_div_of_lt
    (collisionalDragFactor_pos_of_nonneg hdt.le (neutralCollisionProfile_mem_Ioo y₂).1.le) ?_
  rw [collisionalDragFactor_def, collisionalDragFactor_def]; nlinarith
/-- Invertibility of `collisionalMobilityMatrix` across `y : ℝ` for `0 ≤ dt` and `εΩ ≠ 0`. -/
theorem isUnit_collisionalMobilityMatrix_neutralProfile (α : Species) {dt εΩ : ℝ}
    (hdt : 0 ≤ dt) (hε : εΩ ≠ 0) (y : ℝ) :
    IsUnit (collisionalMobilityMatrix α dt εΩ (neutralCollisionProfile y)) :=
  isUnit_collisionalMobilityMatrix α hε
    (collisionalDragFactor_pos_of_nonneg hdt (neutralCollisionProfile_mem_Ioo y).1.le).ne'

/-! ### 5. Collisionless Isothermal Sheath Ionization Balance and Potential Drops -/

/-- Spatially uniform sheath ionization frequency `ν^{iz} = (|qiy0| + |qiy1|) / ∫_0^1 n_e(y) dy`. -/
noncomputable def sheathIonizationFreq (qiy0 qiy1 : ℝ) (ne : ℝ → ℝ) : ℝ :=
  (|qiy0| + |qiy1|) / (∫ y in (0 : ℝ)..1, ne y)
theorem sheathIonizationFreq_def (qiy0 qiy1 : ℝ) (ne : ℝ → ℝ) :
    sheathIonizationFreq qiy0 qiy1 ne = (|qiy0| + |qiy1|) / (∫ y in (0 : ℝ)..1, ne y) := by rfl
/-- Nonnegativity of `sheathIonizationFreq` when `0 < ∫_0^1 ne`. -/
theorem sheathIonizationFreq_nonneg (qiy0 qiy1 : ℝ) {ne : ℝ → ℝ}
    (hint_pos : 0 < ∫ y in (0 : ℝ)..1, ne y) : 0 ≤ sheathIonizationFreq qiy0 qiy1 ne :=
  div_nonneg (by positivity) hint_pos.le
/-- Global ionization mass balance: for `ne` interval-integrable on `[0, 1]` with `0 < ∫_0^1 ne`,
`y ↦ ne y * ν^{iz}` is interval-integrable and integrates to `|qiy0| + |qiy1|` (`= qiy1 - qiy0` for
outward boundary ion fluxes `qiy0 ≤ 0 ≤ qiy1`). -/
theorem integral_sheathIonization_source_eq (qiy0 qiy1 : ℝ) {ne : ℝ → ℝ}
    (hne_int : IntervalIntegrable ne volume 0 1) (hint_pos : 0 < ∫ y in (0 : ℝ)..1, ne y) :
    IntervalIntegrable (fun y ↦ ne y * sheathIonizationFreq qiy0 qiy1 ne) volume 0 1 ∧
      (∫ y in (0 : ℝ)..1, ne y * sheathIonizationFreq qiy0 qiy1 ne) = |qiy0| + |qiy1| ∧
      (qiy0 ≤ 0 → 0 ≤ qiy1 →
        (∫ y in (0 : ℝ)..1, ne y * sheathIonizationFreq qiy0 qiy1 ne) = qiy1 - qiy0) := by
  have hbal : (∫ y in (0 : ℝ)..1, ne y * sheathIonizationFreq qiy0 qiy1 ne) = |qiy0| + |qiy1| := by
    rw [intervalIntegral.integral_mul_const, sheathIonizationFreq_def,
      mul_div_cancel₀ _ hint_pos.ne']
  exact ⟨hne_int.mul_const _, hbal,
    fun h0 h1 ↦ by rw [hbal, abs_of_nonpos h0, abs_of_nonneg h1]; ring⟩
/-- Steady-state 1D continuity `∂_y q_{i,y}(y) = n_e(y) * ν^{iz}` on `[0, 1]` forces
`q_{i,y}(1) - q_{i,y}(0) = |q_{i,y}(0)| + |q_{i,y}(1)|` and outward ion fluxes at both walls. -/
theorem steady_sheath_continuity_balance {qiy ne : ℝ → ℝ}
    (hne_int : IntervalIntegrable ne volume 0 1) (hint_pos : 0 < ∫ y in (0 : ℝ)..1, ne y)
    (hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt qiy (ne y * sheathIonizationFreq (qiy 0) (qiy 1) ne) y) :
    qiy 1 - qiy 0 = |qiy 0| + |qiy 1| ∧ qiy 0 ≤ 0 ∧ 0 ≤ qiy 1 := by
  obtain ⟨hsrc_int, hbal, _⟩ := integral_sheathIonization_source_eq (qiy 0) (qiy 1) hne_int hint_pos
  have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsrc_int).symm.trans hbal
  have h0 := neg_le_abs (qiy 0); have h1 := le_abs_self (qiy 1)
  refine ⟨heq, ?_, by rw [show qiy 1 = |qiy 1| by linarith]; exact abs_nonneg _⟩
  by_contra hpos; push Not at hpos; linarith [abs_of_pos hpos]
/-- Prescribed kinetic electron boundary flux `-ne0 / √(2π ε)` at `y = 0`. -/
noncomputable def sheathElectronFluxLeft (ε ne0 : ℝ) : ℝ := -ne0 / Real.sqrt (2 * Real.pi * ε)
theorem sheathElectronFluxLeft_def (ε ne0 : ℝ) :
    sheathElectronFluxLeft ε ne0 = -ne0 / Real.sqrt (2 * Real.pi * ε) := by rfl
/-- Prescribed kinetic electron boundary flux `ne1 / √(2π ε)` at `y = 1`. -/
noncomputable def sheathElectronFluxRight (ε ne1 : ℝ) : ℝ := ne1 / Real.sqrt (2 * Real.pi * ε)
theorem sheathElectronFluxRight_def (ε ne1 : ℝ) :
    sheathElectronFluxRight ε ne1 = ne1 / Real.sqrt (2 * Real.pi * ε) := by rfl
@[simp] theorem sheathElectronFluxLeft_eq_neg_right (ε ne : ℝ) :
    sheathElectronFluxLeft ε ne = -sheathElectronFluxRight ε ne := by
  rw [sheathElectronFluxLeft_def, sheathElectronFluxRight_def, neg_div]
/-- Outward signs `sheathElectronFluxLeft ε ne < 0 < sheathElectronFluxRight ε ne` (`0 < ε, ne`). -/
theorem sheathElectronFlux_signs {ε ne : ℝ} (hε : 0 < ε) (hne : 0 < ne) :
    sheathElectronFluxLeft ε ne < 0 ∧ 0 < sheathElectronFluxRight ε ne := by
  have hr : 0 < sheathElectronFluxRight ε ne := sheathElectronFluxRight_def ε ne ▸
    div_pos hne (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) hε))
  exact ⟨by rw [sheathElectronFluxLeft_eq_neg_right]; linarith, hr⟩
/-- Classical Bohm pre-sheath potential drop `φ_p = (k_B * T̄_e) / (2 * e)`. -/
noncomputable def presheathPotentialDrop (kB TeBar eCharge : ℝ) : ℝ := (kB * TeBar) / (2 * eCharge)
theorem presheathPotentialDrop_def (kB TeBar eCharge : ℝ) :
    presheathPotentialDrop kB TeBar eCharge = (kB * TeBar) / (2 * eCharge) := by rfl
/-- Floating wall potential drop `φ_w = ((k_B * T̄_e) / (2 * e)) * log(1 / (2π ε))`. -/
noncomputable def wallPotentialDrop (kB TeBar eCharge ε : ℝ) : ℝ :=
  ((kB * TeBar) / (2 * eCharge)) * Real.log (1 / (2 * Real.pi * ε))
theorem wallPotentialDrop_def (kB TeBar eCharge ε : ℝ) : wallPotentialDrop kB TeBar eCharge ε =
    ((kB * TeBar) / (2 * eCharge)) * Real.log (1 / (2 * Real.pi * ε)) := by rfl
/-- Factorization `φ_w = φ_p * log(1 / (2π ε))` relating wall and pre-sheath potential drops. -/
theorem wallPotentialDrop_eq_mul_log (kB TeBar eCharge ε : ℝ) :
    wallPotentialDrop kB TeBar eCharge ε =
      presheathPotentialDrop kB TeBar eCharge * Real.log (1 / (2 * Real.pi * ε)) := by rfl
/-- Whenever `0 < kB, TeBar, eCharge, ε` and `2π ε e < 1`, `0 < φ_p < φ_w`. -/
theorem presheathPotentialDrop_lt_wallPotentialDrop {kB TeBar eCharge ε : ℝ}
    (hkB : 0 < kB) (hTe : 0 < TeBar) (he : 0 < eCharge) (hε : 0 < ε)
    (hsmall : 2 * Real.pi * ε * Real.exp 1 < 1) :
    0 < presheathPotentialDrop kB TeBar eCharge ∧
      presheathPotentialDrop kB TeBar eCharge < wallPotentialDrop kB TeBar eCharge ε := by
  have hp : 0 < presheathPotentialDrop kB TeBar eCharge :=
    presheathPotentialDrop_def kB TeBar eCharge ▸ by positivity
  have h2piε : 0 < 2 * Real.pi * ε := mul_pos (mul_pos zero_lt_two Real.pi_pos) hε
  have hlog : 1 < Real.log (1 / (2 * Real.pi * ε)) :=
    (Real.lt_log_iff_exp_lt (one_div_pos.mpr h2piε)).mpr ((lt_div_iff₀' h2piε).mpr hsmall)
  exact ⟨hp, by rw [wallPotentialDrop_eq_mul_log]; nlinarith⟩
/-- At mass ratio `ε = 10⁻⁵`, both `0 < φ_p < φ_w` and `8 * φ_p < φ_w` hold for positive scales. -/
theorem wallPotentialDrop_sheath_massRatio {kB TeBar eCharge : ℝ}
    (hkB : 0 < kB) (hTe : 0 < TeBar) (he : 0 < eCharge) :
    0 < presheathPotentialDrop kB TeBar eCharge ∧
      presheathPotentialDrop kB TeBar eCharge < wallPotentialDrop kB TeBar eCharge (1e-5) ∧
      8 * presheathPotentialDrop kB TeBar eCharge < wallPotentialDrop kB TeBar eCharge (1e-5) := by
  have hpi : Real.pi < 4 := Real.pi_lt_four; have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  obtain ⟨hp, hlt⟩ := presheathPotentialDrop_lt_wallPotentialDrop (ε := 1e-5) hkB hTe he
    (by norm_num) (by nlinarith [Real.pi_pos, Real.exp_pos 1])
  have hexp8 : Real.exp 8 < (3 : ℝ) ^ 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
  have h2pi : 0 < 2 * Real.pi * (1e-5 : ℝ) := by positivity
  have hlog8 : 8 < Real.log (1 / (2 * Real.pi * (1e-5 : ℝ))) :=
    (Real.lt_log_iff_exp_lt (one_div_pos.mpr h2pi)).mpr
      ((lt_div_iff₀' h2pi).mpr (by nlinarith [Real.pi_pos, Real.exp_pos 8]))
  exact ⟨hp, hlt, by rw [wallPotentialDrop_eq_mul_log]; nlinarith⟩

attribute [nolint defsWithUnderscore]
  hitPsiProfileFn hitPsiInitialDensity hitPsiDensityPerturb hitPsiPerturbedDensity
  hitPsiMeshFaceDensity hitPsiPerturbedMeshFaceDensity neutralCollisionProfile
  sheathIonizationFreq sheathElectronFluxLeft sheathElectronFluxRight
  presheathPotentialDrop wallPotentialDrop
end Papers.arxiv_2502_19436
