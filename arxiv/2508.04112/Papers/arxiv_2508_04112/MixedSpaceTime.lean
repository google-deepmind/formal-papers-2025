module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_04112.MixedSpaceTimeDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixed Space-Time Dispersive Equations: Relative-Energy Convergence and Smooth Witness

Proves the relative-energy `O(τ)` convergence theorems, compact-range `C^2` flux extension, and
non-constant smooth `2π`-periodic witness for Giesselmann and Ranocha (`arXiv:2508.04112v2`):
* `convergence_mixed_of_taylor_bound`, `convergence_mixed`, `convergence_mixed_full`: rate-`O(τ)`
  convergence of periodic weak entropy solutions `q τ` to `u` (Theorem 2.1).
* `convergence_mixed_of_compact_range`: compact-range `C^2(ℝ)` flux convergence without global
  boundedness of `f''` (Remark 2.2; re-exports `MixedSpaceTimeDefs`).
* `exists_nonconst_mixed_convergence_witness`: smooth `2π`-periodic witness `u(t, x) = sin(x - t)`
  on `f(a) = 2a` with exact matrix-exponential Fourier entropy solutions `q τ` for all `τ > 0`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112
open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

/-! ### Section 1: Relative-energy `O(τ)` convergence and compact-range extension -/

private lemma exists_ae_abs_le_of_memLp_top {L T : ℝ} [Fact (0 < L)] {w : ℝ → AddCircle L → ℝ}
    (hw : MemLp (Function.uncurry w) ⊤ ((volume.restrict (Ioo 0 T)).prod volume)) :
    ∃ B ≥ 0, ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
      |w z.1 z.2| ≤ B := by
  let μ : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have hne : eLpNormEssSup (Function.uncurry w) μ ≠ ⊤ := by
    have h := hw.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hw.aestronglyMeasurable] at h
  refine ⟨(eLpNormEssSup (Function.uncurry w) μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry w) (μ := μ)] with z hz
  rw [← ENNReal.toReal_ofReal (abs_nonneg (w z.1 z.2)), ← Real.eNorm_eq_ofReal_abs]
  exact ENNReal.toReal_mono hne hz

/-- Core relative-energy `O(τ)` convergence theorem under a uniform quadratic Taylor remainder bound
`|f(q₀) - f(u) - f'(u)(q₀ - u)| ≤ M (q₀ - u)^2` a.e. for all `τ > 0`. -/
theorem convergence_mixed_of_taylor_bound {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T 2 4 u)
    (hux_bdd : MemLp (Function.uncurry (weakPartial L T 2 4 0 1 u)) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hu₀ : MemPeriodicSpaceWkp L 2 4 u₀) (hsol : IsMixedLimitSolution L T f u₀ u)
    {q : ℝ → Fin 3 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsMixedEntropySolution L T f τ
      ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace L T 2 4 1 1 u] (q τ))
    (htaylor : ∀ τ > 0, ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume),
      |f (q τ 0 z.1 z.2) - f (u z.1 z.2) - deriv f (u z.1 z.2) * (q τ 0 z.1 z.2 - u z.1 z.2)| ≤
        M * (q τ 0 z.1 z.2 - u z.1 z.2) ^ 2) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        linfL2Norm T (fun t x ↦ weakPartial L T 2 4 0 1 u t x - q τ 1 t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦ -weakPartial L T 2 4 1 1 u t x - q τ 2 t x)) id := by
  let μ : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have := isFiniteMeasure_prod_slab L T
  obtain ⟨B, hB, hux_ae⟩ := exists_ae_abs_le_of_memLp_top hux_bdd
  let K : ℝ := 2 * M * B + 1; have hK : 0 ≤ K := by positivity
  let qInit : Fin 3 → AddCircle L → ℝ := ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace L T 2 4 1 1 u]
  have huttx_linf : MemLinfL2 T (weakPartial L T 2 4 2 1 u) :=
    memLinfL2_of_hasPeriodicWeakTimeDeriv hT (hu.memLp_two_weakPartial le_rfl (by omega))
      (hu.memLp_two_weakPartial le_rfl (by omega))
      (hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega))
  let R₀ : ℝ → AddCircle L → ℝ :=
    fun t x ↦ -weakPartial L T 2 4 3 1 u t x + weakPartial L T 2 4 0 2 u t x
  have hR₀_l2 : MemLp (Function.uncurry R₀) 2 μ :=
    (hu.memLp_two_weakPartial le_rfl (by omega)).neg.add
      (hu.memLp_two_weakPartial le_rfl (by omega))
  have h22_l2 : MemLp (Function.uncurry (weakPartial L T 2 4 2 2 u)) 2 μ :=
    hu.memLp_two_weakPartial le_rfl (by omega)
  let C_init : ℝ := (1 / 2 : ℝ) * ∫ x : AddCircle L, (weakPartialTrace L T 2 4 2 1 u x) ^ 2
  let C_res : ℝ := ∫ z, ((R₀ z.1 z.2) ^ 2 + (weakPartial L T 2 4 2 2 u z.1 z.2) ^ 2) ∂μ
  let C_E : ℝ := (C_init + C_res) * Real.exp (K * T)
  have hC_E_nn : 0 ≤ C_E := mul_nonneg (add_nonneg
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))) (Real.exp_pos _).le
  refine isBigO_id_nhdsWithin_Ioi_of_le
    ⟨3 * Real.sqrt (2 * C_E) + linfL2Norm T (weakPartial L T 2 4 2 1 u),
      add_nonneg (by positivity) (linfL2Norm_nonneg _ _), 1, one_pos, fun τ ⟨hτ, hτ1⟩ ↦
      ⟨add_nonneg (add_nonneg (linfL2Norm_nonneg _ _) (linfL2Norm_nonneg _ _))
        (mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)), ?_⟩⟩
  let qBar := mixedApproxState L T u τ
  let qBart : Fin 3 → ℝ → AddCircle L → ℝ := ![weakPartial L T 2 4 1 0 u,
    fun t x ↦ weakPartial L T 2 4 1 1 u t x - τ * weakPartial L T 2 4 3 1 u t x,
    fun t x ↦ -weakPartial L T 2 4 2 1 u t x]
  let qBarx : Fin 3 → ℝ → AddCircle L → ℝ := ![weakPartial L T 2 4 0 1 u,
    fun t x ↦ weakPartial L T 2 4 0 2 u t x - τ * weakPartial L T 2 4 2 2 u t x,
    fun t x ↦ -weakPartial L T 2 4 1 2 u t x]
  let qBarInit : Fin 3 → AddCircle L → ℝ := ![u₀,
    fun x ↦ spaceWeakDeriv 1 u₀ x - τ * weakPartialTrace L T 2 4 2 1 u x,
    -weakPartialTrace L T 2 4 1 1 u]
  have htr_u := (isMixedLimitSolution_iff.1 hsol).1
  have hq0_bdd := isBoundedSmoothApproxTestField_mixedApproxState_zero hT hu hux_bdd htr_u τ
  have hq1_sm := isSmoothApproxTestField_mixedApproxState_one hT hu hu₀ htr_u τ
  have hq2_sm := isSmoothApproxTestField_mixedApproxState_two hT hu τ
  have hqτ := isMixedEntropySolution_iff.1 (hq τ hτ)
  have hw_nn : ∀ j : Fin 3, 0 ≤ mixedWeights τ j := fun j ↦ by fin_cases j <;> simp [hτ.le]
  have hqBar_reg : ∀ j : Fin 3,
      (MemLp (fun z : ℝ × AddCircle L ↦ mixedFlux f τ j (fun i ↦ q τ i z.1 z.2)) 2 μ ∧
        MemLp (fun z : ℝ × AddCircle L ↦ mixedSource τ j (fun i ↦ q τ i z.1 z.2)) 2 μ ∧
        IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j)) ∨
      IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j) := fun j ↦ by
    fin_cases j
    · exact Or.inr hq0_bdd
    · exact Or.inl ⟨(((hqτ.memLinfL2 1).memLp_two_prod).const_mul τ).ae_eq
        (.of_forall fun _ ↦ by simp),
        ((hqτ.memLinfL2 2).memLp_two_prod).neg.ae_eq (.of_forall fun _ ↦ by simp), hq1_sm⟩
    · exact Or.inl ⟨(((hqτ.memLinfL2 0).memLp_two_prod).const_mul τ⁻¹).ae_eq
        (.of_forall fun _ ↦ by simp), (((hqτ.memLinfL2 1).memLp_two_prod).const_mul τ⁻¹).ae_eq
          (.of_forall fun _ ↦ by simp), hq2_sm⟩
  have hR_l2 : MemLp (Function.uncurry (mixedResidual L T u τ)) 2 μ :=
    (hR₀_l2.sub (h22_l2.const_mul τ)).ae_eq (.of_forall fun z ↦ by
      dsimp [Function.uncurry, R₀]; rw [mixedResidual_def])
  let g : ℝ → ℝ := fun t ↦ (τ ^ 2 / 2) * ∫ x : AddCircle L, (mixedResidual L T u τ t x) ^ 2
  have hg_int : IntegrableOn g (Ioo 0 T) volume :=
    (hR_l2.integrable_sq.const_mul (τ ^ 2 / 2)).integral_prod_left.congr
      (.of_forall fun _ ↦ by dsimp [g, Function.uncurry]; rw [integral_const_mul])
  have hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t := fun _ _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * (∫ _ : AddCircle L, (0 : ℝ))) -
      (∑ j : Fin 3, mixedWeights τ j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        ((θ t * qBart j t x) * q τ j t x +
          (θ t * qBarx j t x) * mixedFlux f τ j (fun i ↦ q τ i t x) +
          (θ t * qBar j t x) * mixedSource τ j (fun i ↦ q τ i t x)))) +
      (∑ j : Fin 3, mixedWeights τ j * (∫ t in Ioo 0 T, θ t * (∫ x, qBar j t x * qBart j t x))) ≤
      ∫ t in Ioo 0 T,
        θ t * (K * weightedRelEntropySpatial (mixedWeights τ) (q τ) qBar t + g t) := by
    intro θ hθ
    obtain ⟨T₁, _, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
    let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
    have hsub : μI ≤ μ := Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_right hT₁T.le) le_rfl) le_rfl
    have hθ_cont : Continuous θ := hθ.contDiff.continuous
    have hfq₀_int : Integrable (fun z : ℝ × AddCircle L ↦ f (q τ 0 z.1 z.2)) μ :=
      ((hqτ.integrable_flux 0).sub ((hqτ.memLinfL2 2).integrable_prod)).congr
        (.of_forall fun _ ↦ by simp)
    have hI {h : ℝ × AddCircle L → ℝ} (hh : Integrable h μI) (h0 : ∀ t ≥ T₁, ∀ x, h (t, x) = 0) :
        (∫ t in Ioo 0 T, ∫ x : AddCircle L, h (t, x)) = ∫ z, h z ∂μI :=
      (setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by simp [h0 t ht]).trans
        (integral_prod _ hh).symm
    have hl2 {a b : ℝ × AddCircle L → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
        Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * a z) * b z) μI :=
      (memLp_prod_cutoff_mul hT₁T.le hθ_cont ha).integrable_mul (hb.mono_measure hsub)
    have hq_l2 (i : Fin 3) : MemLp (Function.uncurry (q τ i)) 2 μ :=
      (hqτ.memLinfL2 i).memLp_two_prod
    have hqB (j : Fin 3) : IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j) :=
      (hqBar_reg j).elim (fun h ↦ h.2.2) (fun h ↦ h.toIsSmoothApproxTestField)
    have hq0_top : MemLp (Function.uncurry u) ⊤ μ :=
      hq0_bdd.memLp_top_val.ae_eq (.of_forall fun _ ↦ by simp [Function.uncurry])
    have hdfvx_top : MemLp (Function.uncurry fun t x ↦ deriv f (u t x) * qBarx 0 t x) ⊤ μ := by
      obtain ⟨Ru, _, hu_ae⟩ := exists_ae_abs_le_of_memLp_top hq0_top
      obtain ⟨Mf', hMf'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-Ru) Ru)
        (hf.continuous_deriv le_rfl).continuousOn
      have hdf_top : MemLp (Function.uncurry fun t x ↦ deriv f (u t x)) ⊤ μ :=
        memLp_top_of_bound ((hf.continuous_deriv le_rfl).comp_aestronglyMeasurable
          hq0_top.aestronglyMeasurable) Mf' (hu_ae.mono fun z hz ↦ hMf' (u z.1 z.2) (abs_le.1 hz))
      have : ENNReal.HolderTriple (⊤ : ℝ≥0∞) ⊤ ⊤ := ⟨by simp⟩
      exact (hdf_top.mul hq0_bdd.memLp_top_spaceDeriv).ae_eq (.of_forall fun _ ↦ rfl)
    let b0 : ℝ × AddCircle L → ℝ := fun z ↦ (θ z.1 * qBart 0 z.1 z.2) * q τ 0 z.1 z.2 +
      (θ z.1 * qBarx 0 z.1 z.2) * (f (q τ 0 z.1 z.2) + q τ 2 z.1 z.2) + (θ z.1 * qBar 0 z.1 z.2) * 0
    let b1 : ℝ × AddCircle L → ℝ := fun z ↦ (θ z.1 * qBart 1 z.1 z.2) * q τ 1 z.1 z.2 +
      (θ z.1 * qBarx 1 z.1 z.2) * (τ * q τ 1 z.1 z.2) + (θ z.1 * qBar 1 z.1 z.2) * (-q τ 2 z.1 z.2)
    let b2 : ℝ × AddCircle L → ℝ := fun z ↦ (θ z.1 * qBart 2 z.1 z.2) * q τ 2 z.1 z.2 +
      (θ z.1 * qBarx 2 z.1 z.2) * (τ⁻¹ * q τ 0 z.1 z.2) +
      (θ z.1 * qBar 2 z.1 z.2) * (τ⁻¹ * q τ 1 z.1 z.2)
    let qj (j : Fin 3) : ℝ × AddCircle L → ℝ := fun z ↦ θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2)
    let sf1 : ℝ × AddCircle L → ℝ := fun z ↦
      (θ z.1 * (deriv f (u z.1 z.2) * weakPartial L T 2 4 0 1 u z.1 z.2)) * q τ 0 z.1 z.2 -
        (θ z.1 * weakPartial L T 2 4 0 1 u z.1 z.2) * f (q τ 0 z.1 z.2)
    let sf2 : ℝ × AddCircle L → ℝ := fun z ↦
      θ z.1 * (u z.1 z.2 * (deriv f (u z.1 z.2) * weakPartial L T 2 4 0 1 u z.1 z.2))
    let ibp02 : ℝ × AddCircle L → ℝ := fun z ↦
      θ z.1 * (qBar 0 z.1 z.2 * qBarx 2 z.1 z.2 + qBarx 0 z.1 z.2 * qBar 2 z.1 z.2)
    let ibp11 : ℝ × AddCircle L → ℝ := fun z ↦ θ z.1 * (qBar 1 z.1 z.2 * qBarx 1 z.1 z.2)
    let res : ℝ × AddCircle L → ℝ := fun z ↦
      θ z.1 * (-τ * (q τ 1 z.1 z.2 - qBar 1 z.1 z.2) * mixedResidual L T u τ z.1 z.2)
    have hi_b0 : Integrable b0 μI := ((hl2 (hqB 0).memLp_timeDeriv (hq_l2 0)).add
      ((integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hq0_bdd.memLp_top_spaceDeriv
        (hqτ.integrable_flux 0)).congr (.of_forall fun _ ↦ by simp [qBarx]))).add (by simp)
    have hi_b1 : Integrable b1 μI := ((hl2 (hqB 1).memLp_timeDeriv (hq_l2 1)).add
      (hl2 (hqB 1).memLp_spaceDeriv ((hq_l2 1).const_mul τ))).add
      (hl2 (hqB 1).memLp_val (hq_l2 2).neg)
    have hi_b2 : Integrable b2 μI := ((hl2 (hqB 2).memLp_timeDeriv (hq_l2 2)).add
      (hl2 (hqB 2).memLp_spaceDeriv ((hq_l2 0).const_mul τ⁻¹))).add
      (hl2 (hqB 2).memLp_val ((hq_l2 1).const_mul τ⁻¹))
    have hi_q (j : Fin 3) : Integrable (qj j) μI := (hl2 (hqB j).memLp_val
      (hqB j).memLp_timeDeriv).congr (.of_forall fun _ ↦ by dsimp [qj, Function.uncurry]; ring)
    have hi_sf1 : Integrable sf1 μI :=
      (integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hdfvx_top ((hq_l2 0).integrable
        one_le_two)).sub (integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hq0_bdd.memLp_top_spaceDeriv
          hfq₀_int)
    have hi_sf2 : Integrable sf2 μI := (integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hdfvx_top
      ((hqB 0).memLp_val.integrable one_le_two)).congr (.of_forall fun _ ↦ by
        dsimp [sf2, Function.uncurry, qBarx, qBar]; rw [mixedApproxState_zero]; ring)
    have hi_ibp02 : Integrable ibp02 μI := ((hl2 (hqB 0).memLp_val (hqB 2).memLp_spaceDeriv).add
      (hl2 (hqB 0).memLp_spaceDeriv (hqB 2).memLp_val)).congr
        (.of_forall fun _ ↦ by dsimp [ibp02, Function.uncurry]; ring)
    have hi_ibp11 : Integrable ibp11 μI := (hl2 (hqB 1).memLp_val
      (hqB 1).memLp_spaceDeriv).congr (.of_forall fun _ ↦ by dsimp [ibp11, Function.uncurry]; ring)
    have hi_res : Integrable res μI := (hl2 ((hq_l2 1).sub (hqB 1).memLp_val)
      (hR_l2.const_mul (-τ))).congr (.of_forall fun _ ↦ by dsimp [res, Function.uncurry]; ring)
    have hibp02 := (hqB 0).time_cutoff_space_ibp hT (hqB 2) hθ
    have hibp11 := (hqB 1).time_cutoff_space_self_ibp hT hθ
    have hsf_le := time_cutoff_relative_scalar_flux_le hT hM hB hf (hq_l2 0) hfq₀_int hq0_bdd
      hux_ae ((htaylor τ hτ).mono fun z hz ↦ by simpa using hz) hθ
    simp_rw [mixedApproxState_zero] at hsf_le
    rw [show (∫ t in Ioo 0 T, θ t * (∫ _ : AddCircle L, (0 : ℝ))) = 0 by simp, zero_sub]
    simp_rw [Fin.sum_univ_three, mixedWeights_zero, mixedWeights_one, mixedWeights_two, one_mul,
      mixedFlux_zero, mixedFlux_one, mixedFlux_two, mixedSource_zero, mixedSource_one,
      mixedSource_two]
    simp_rw [← integral_const_mul] at hibp02 hibp11 ⊢
    rw [hI hi_ibp02 (fun t ht _ ↦ by simp [ibp02, hθ_zero t ht])] at hibp02
    rw [hI hi_ibp11 (fun t ht _ ↦ by simp [ibp11, hθ_zero t ht])] at hibp11
    rw [hI hi_b0 (fun t ht _ ↦ by simp [b0, hθ_zero t ht]),
        hI hi_b1 (fun t ht _ ↦ by simp [b1, hθ_zero t ht]),
        hI (hi_b2.const_mul τ) (fun t ht _ ↦ by simp [b2, hθ_zero t ht]),
        hI (hi_q 0) (fun t ht _ ↦ by simp [qj, hθ_zero t ht]),
        hI (hi_q 1) (fun t ht _ ↦ by simp [qj, hθ_zero t ht]),
        hI ((hi_q 2).const_mul τ) (fun t ht _ ↦ by simp [qj, hθ_zero t ht])]
    obtain ⟨hpde0, hpde1, hpde2⟩ := mixedApproxState_pde_relations hsol τ
    have hlhs_eq : -(∫ z, b0 z ∂μI + ∫ z, b1 z ∂μI + ∫ z, τ * b2 z ∂μI) +
        ((∫ z, qj 0 z ∂μI) + (∫ z, qj 1 z ∂μI) + ∫ z, τ * qj 2 z ∂μI) =
        ((∫ z, sf1 z ∂μI) - ∫ z, sf2 z ∂μI) - (∫ z, ibp02 z ∂μI) -
          τ * (∫ z, ibp11 z ∂μI) + ∫ z, res z ∂μI := by
      have hb01 := integral_add hi_b0 hi_b1; have hq01 := integral_add (hi_q 0) (hi_q 1)
      have hb_sum := integral_add (hi_b0.add hi_b1) (hi_b2.const_mul τ)
      have hq_sum := integral_add ((hi_q 0).add (hi_q 1)) ((hi_q 2).const_mul τ)
      have hlhs_comb := integral_add (hi_b0.add hi_b1 |>.add (hi_b2.const_mul τ)).neg
        ((hi_q 0).add (hi_q 1) |>.add ((hi_q 2).const_mul τ))
      have hsf_sub := integral_sub hi_sf1 hi_sf2
      have hr1 := integral_sub (hi_sf1.sub hi_sf2) hi_ibp02
      have hr2 := integral_sub ((hi_sf1.sub hi_sf2).sub hi_ibp02) (hi_ibp11.const_mul τ)
      have hr3 :=
        integral_add (((hi_sf1.sub hi_sf2).sub hi_ibp02).sub (hi_ibp11.const_mul τ)) hi_res
      rw [← integral_const_mul τ]
      have hae_pt : (∫ z, (-(b0 z + b1 z + τ * b2 z) + (qj 0 z + qj 1 z + τ * qj 2 z)) ∂μI) =
          ∫ z, (((sf1 z - sf2 z) - ibp02 z) - τ * ibp11 z + res z) ∂μI := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mono hsub hpde0] with z hz0
        have hz1 := hpde1 z.1 z.2; have hz2 := hpde2 z.1 z.2
        dsimp [b0, b1, b2, qj, sf1, sf2, ibp02, ibp11, res, qBar, qBart, qBarx] at hz0 ⊢
        rw [mixedApproxState_zero] at hz0 ⊢
        have h0_sub : weakPartial L T 2 4 1 0 u z.1 z.2 =
            -deriv f (u z.1 z.2) * weakPartial L T 2 4 0 1 u z.1 z.2 +
              weakPartial L T 2 4 1 2 u z.1 z.2 := by linarith
        have h1_sub : weakPartial L T 2 4 1 1 u z.1 z.2 - τ * weakPartial L T 2 4 3 1 u z.1 z.2 =
            -τ * (weakPartial L T 2 4 0 2 u z.1 z.2 - τ * weakPartial L T 2 4 2 2 u z.1 z.2) -
              mixedApproxState L T u τ 2 z.1 z.2 + τ * mixedResidual L T u τ z.1 z.2 := by linarith
        have h2_sub : weakPartial L T 2 4 2 1 u z.1 z.2 =
            τ⁻¹ * (weakPartial L T 2 4 0 1 u z.1 z.2 - mixedApproxState L T u τ 1 z.1 z.2) := by
          field_simp [hτ.ne']; linarith
        rw [h0_sub, h1_sub, h2_sub]; field_simp [hτ.ne']; ring
      simp only [Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply] at hb_sum hb01 hq_sum hq01 hlhs_comb hsf_sub hr1 hr2 hr3
      have hneg := integral_neg (μ := μI) (fun z ↦ b0 z + b1 z + τ * b2 z); linarith
    rw [hlhs_eq, hibp02, hibp11, sub_zero, mul_zero, sub_zero]
    simp_rw [← integral_const_mul] at hsf_le
    rw [hI hi_sf1 (fun t ht _ ↦ by simp [sf1, hθ_zero t ht]),
        hI hi_sf2 (fun t ht _ ↦ by simp [sf2, hθ_zero t ht])] at hsf_le
    let mb : ℝ × AddCircle L → ℝ := fun z ↦ θ z.1 * (M * B * (q τ 0 z.1 z.2 - u z.1 z.2) ^ 2)
    have hi_mb : Integrable mb μI := integrable_prod_cutoff_mul hT₁T.le hθ_cont
      ((((hq_l2 0).sub ((hqB 0).memLp_val.ae_eq (.of_forall fun _ ↦ by
        simp [qBar, Function.uncurry]))) |>.integrable_sq).const_mul (M * B))
    rw [hI hi_mb (fun t ht _ ↦ by simp [mb, hθ_zero t ht])] at hsf_le
    let yng : ℝ × AddCircle L → ℝ := fun z ↦
      θ z.1 * ((1 / 2 : ℝ) * (q τ 1 z.1 z.2 - qBar 1 z.1 z.2) ^ 2 +
        (τ ^ 2 / 2) * (mixedResidual L T u τ z.1 z.2) ^ 2)
    have hi_young : Integrable yng μI := integrable_prod_cutoff_mul hT₁T.le hθ_cont
      ((((hq_l2 1).sub (hqB 1).memLp_val).integrable_sq.const_mul (1 / 2 : ℝ)).add
        (hR_l2.integrable_sq.const_mul (τ ^ 2 / 2)))
    have hres_le : (∫ z, res z ∂μI) ≤ ∫ z, yng z ∂μI :=
      integral_mono hi_res hi_young fun z ↦ mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg ((q τ 1 z.1 z.2 - qBar 1 z.1 z.2) +
          τ * mixedResidual L T u τ z.1 z.2)]) (hθ.nonneg z.1)
    let rel : ℝ × AddCircle L → ℝ := fun z ↦
      θ z.1 * (K * weightedRelEntropyDensity (mixedWeights τ) (fun i ↦ q τ i z.1 z.2)
        (fun i ↦ qBar i z.1 z.2))
    let gf : ℝ × AddCircle L → ℝ := fun z ↦
      θ z.1 * ((τ ^ 2 / 2) * (mixedResidual L T u τ z.1 z.2) ^ 2)
    let rhs : ℝ × AddCircle L → ℝ := fun z ↦
      θ z.1 * (K * weightedRelEntropyDensity (mixedWeights τ) (fun i ↦ q τ i z.1 z.2)
        (fun i ↦ qBar i z.1 z.2) + (τ ^ 2 / 2) * (mixedResidual L T u τ z.1 z.2) ^ 2)
    have hi_rel : Integrable rel μI := integrable_prod_cutoff_mul hT₁T.le hθ_cont
      (((integrable_finsetSum Finset.univ fun i _ ↦
        ((hq_l2 i).sub (hqB i).memLp_val).integrable_sq.const_mul
          (mixedWeights τ i / 2)).const_mul K).congr
        (.of_forall fun _ ↦ by simp [weightedRelEntropyDensity_apply, Function.uncurry]))
    have hi_g : Integrable gf μI :=
      integrable_prod_cutoff_mul hT₁T.le hθ_cont (hR_l2.integrable_sq.const_mul (τ ^ 2 / 2))
    have hi_rhs : Integrable rhs μI := (hi_rel.add hi_g).congr (.of_forall fun _ ↦ by
      dsimp [rel, gf, rhs]; ring)
    have hrhs_eq : (∫ t in Ioo 0 T,
          θ t * (K * weightedRelEntropySpatial (mixedWeights τ) (q τ) qBar t + g t)) =
        ∫ z, rhs z ∂μI := by
      rw [setIntegral_Ioo_eq_of_zero_ge hT₁T.le fun t ht ↦ by simp [hθ_zero t ht]]
      dsimp only [rhs]; simp_rw [mul_add, weightedRelEntropySpatial_def, g, ← integral_const_mul]
      have hi1 := hi_rel.integral_prod_left; have hi2 := hi_g.integral_prod_left
      dsimp only [rel, gf] at hi1 hi2
      have hsum := integral_add hi_rel hi_g; dsimp only [Pi.add_apply, rel, gf] at hsum
      rw [integral_add hi1 hi2, ← integral_prod _ hi_rel, ← integral_prod _ hi_g]
      exact hsum.symm
    rw [hrhs_eq]
    have hcomb_le : (∫ z, (mb z + yng z) ∂μI) ≤ ∫ z, rhs z ∂μI := by
      refine integral_mono (hi_mb.add hi_young) hi_rhs fun z ↦ ?_
      dsimp only [Pi.add_apply, mb, yng, rhs, K, qBar]
      rw [weightedRelEntropyDensity_apply, Fin.sum_univ_three, mixedWeights_zero,
        mixedWeights_one, mixedWeights_two, mixedApproxState_zero, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hθ.nonneg z.1)
      have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * (q τ 0 z.1 z.2 - u z.1 z.2) ^ 2 +
          M * B * (q τ 1 z.1 z.2 - qBar 1 z.1 z.2) ^ 2 +
          (2 * M * B + 1) * (τ / 2) * (q τ 2 z.1 z.2 - qBar 2 z.1 z.2) ^ 2 := by positivity
      dsimp only [qBar] at hdiff_nn; linarith
    have hadd_mb := integral_add hi_mb hi_young; linarith
  let Eτ : ℝ := (weightedRelEntropyInit (mixedWeights τ) qInit qBarInit + ∫ s in Ioo 0 T, g s) *
    Real.exp (K * T)
  have hinit_eq : weightedRelEntropyInit (mixedWeights τ) qInit qBarInit = C_init * τ ^ 2 := by
    rw [weightedRelEntropyInit_def, show (fun x : AddCircle L ↦
        weightedRelEntropyDensity (mixedWeights τ) (fun j ↦ qInit j x) (fun j ↦ qBarInit j x)) =
        fun x ↦ (τ ^ 2 / 2) * (weakPartialTrace L T 2 4 2 1 u x) ^ 2 by
      ext x; simp [weightedRelEntropyDensity_apply, Fin.sum_univ_three, qInit, qBarInit]; ring,
      integral_const_mul]
    dsimp [C_init]; ring
  have hg_le : ∫ s in Ioo 0 T, g s ≤ C_res * τ ^ 2 := by
    rw [show ∫ s in Ioo 0 T, g s =
        (τ ^ 2 / 2) * ∫ z : ℝ × AddCircle L, (mixedResidual L T u τ z.1 z.2) ^ 2 ∂μ by
      simp_rw [g, integral_const_mul]
      exact congrArg ((τ ^ 2 / 2) * ·) (integral_prod _ hR_l2.integrable_sq).symm]
    have hsq_le : ∫ z : ℝ × AddCircle L, (mixedResidual L T u τ z.1 z.2) ^ 2 ∂μ ≤ 2 * C_res := by
      have hi_dom : Integrable (fun z : ℝ × AddCircle L ↦
          2 * ((R₀ z.1 z.2) ^ 2 + (weakPartial L T 2 4 2 2 u z.1 z.2) ^ 2)) μ :=
        (hR₀_l2.integrable_sq.add h22_l2.integrable_sq).const_mul 2
      rw [show 2 * C_res = ∫ z, 2 * ((R₀ z.1 z.2) ^ 2 +
          (weakPartial L T 2 4 2 2 u z.1 z.2) ^ 2) ∂μ from (integral_const_mul 2 _).symm]
      refine integral_mono hR_l2.integrable_sq hi_dom fun z ↦ ?_
      rw [mixedResidual_def]
      change (R₀ z.1 z.2 - τ * weakPartial L T 2 4 2 2 u z.1 z.2) ^ 2 ≤
        2 * ((R₀ z.1 z.2) ^ 2 + (weakPartial L T 2 4 2 2 u z.1 z.2) ^ 2)
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (R₀ z.1 z.2 + τ * weakPartial L T 2 4 2 2 u z.1 z.2),
        mul_le_mul_of_nonneg_right hτ2 (sq_nonneg (weakPartial L T 2 4 2 2 u z.1 z.2))]
    nlinarith [sq_nonneg τ]
  have hE_le : Eτ ≤ C_E * τ ^ 2 := by
    dsimp only [Eτ, C_E]; rw [hinit_eq]; nlinarith [hg_le, (Real.exp_pos (K * T)).le]
  have hqBar_linf := memLinfL2_mixedApproxState hT hu τ
  have hqb (j : Fin 3) (hj : 0 < mixedWeights τ j) := (linfL2Norm_sub_le_of_weightedRelEntropy_mixed
    hT hK (mixedWeights τ) hw_nn hqτ hqBar_reg hqBar_linf hg_int hg_nn hflux_diss hj).2
  have hb0 := hqb 0 (by simp); have hb1 := hqb 1 (by simp); have hb2 := hqb 2 (by simpa using hτ)
  have hsqrt_E : Real.sqrt (2 * Eτ) ≤ Real.sqrt (2 * C_E) * τ := by
    calc Real.sqrt (2 * Eτ) ≤ Real.sqrt (2 * C_E * τ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 * C_E) * τ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
  rw [mixedWeights_zero, div_one] at hb0; simp only [qBar, mixedApproxState_zero] at hb0
  rw [mixedWeights_one, div_one] at hb1
  have herr0 : linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) ≤ Real.sqrt (2 * C_E) * τ := by
    rw [linfL2Norm_sub_comm]; exact hb0.trans hsqrt_E
  have hdiff1_eq : (fun t x ↦ weakPartial L T 2 4 0 1 u t x - qBar 1 t x) =
      fun t x ↦ τ * weakPartial L T 2 4 2 1 u t x := by ext t x; simp [qBar]
  have herr1 : linfL2Norm T (fun t x ↦ weakPartial L T 2 4 0 1 u t x - q τ 1 t x) ≤
      (linfL2Norm T (weakPartial L T 2 4 2 1 u) + Real.sqrt (2 * C_E)) * τ := by
    have htri := linfL2Norm_sub_triangle (u := weakPartial L T 2 4 0 1 u) (v := qBar 1)
      (w := q τ 1) (hdiff1_eq ▸ memLinfL2_const_mul τ huttx_linf)
      (memLinfL2_sub (hqBar_linf 1) (hqτ.memLinfL2 1))
    rw [hdiff1_eq, linfL2Norm_const_mul, abs_of_pos hτ,
      linfL2Norm_sub_comm T (qBar 1) (q τ 1)] at htri; linarith [hb1.trans hsqrt_E]
  have herr2 : Real.sqrt τ * linfL2Norm T (fun t x ↦ -weakPartial L T 2 4 1 1 u t x - q τ 2 t x) ≤
      Real.sqrt (2 * C_E) * τ := by
    rw [linfL2Norm_sub_comm]
    have hmul := mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg τ)
    have hE_nn : 0 ≤ 2 * Eτ := mul_nonneg zero_le_two (mul_nonneg
      (add_nonneg (weightedRelEntropyInit_nonneg hw_nn _ _) (setIntegral_nonneg measurableSet_Ioo
        hg_nn)) (Real.exp_pos _).le)
    have hrw : Real.sqrt τ * Real.sqrt (2 * Eτ / τ) = Real.sqrt (2 * Eτ) := by
      rw [Real.sqrt_div hE_nn, mul_div_cancel₀ _ (Real.sqrt_pos.2 hτ).ne']
    rw [mixedWeights_two] at hmul; simp only [qBar, mixedApproxState_two] at hmul
    exact (hmul.trans_eq hrw).trans hsqrt_E
  linarith [herr0, herr1, herr2]

private lemma isBigO_drop_nonneg_tail {a b : ℝ → ℝ} (ha : ∀ τ > 0, 0 ≤ a τ)
    (hb : ∀ τ > 0, 0 ≤ b τ)
    (h : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun τ ↦ a τ + b τ) id) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) a id := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans h
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [Real.norm_of_nonneg (ha τ hτ), Real.norm_of_nonneg (add_nonneg (ha τ hτ) (hb τ hτ)), one_mul]
  linarith [hb τ hτ]

/-- Rate-`O(τ)` convergence of periodic weak entropy solutions of the mixed hyperbolic relaxation
system to a periodic `H^4` solution of the mixed dispersive equation (`MemW2InftyLoc f`,
`HasBoundedSecondWeakDeriv f`). -/
theorem convergence_mixed {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf_loc : MemW2InftyLoc f) (hf_bdd : HasBoundedSecondWeakDeriv f)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T 2 4 u)
    (hux_bdd : MemLp (Function.uncurry (weakPartial L T 2 4 0 1 u)) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hu₀ : MemPeriodicSpaceWkp L 2 4 u₀) (hsol : IsMixedLimitSolution L T f u₀ u)
    {q : ℝ → Fin 3 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsMixedEntropySolution L T f τ
      ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace L T 2 4 1 1 u] (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        linfL2Norm T (fun t x ↦ weakPartial L T 2 4 0 1 u t x - q τ 1 t x)) id := by
  obtain ⟨M, hM, htaylor, -⟩ := hf_loc.exists_taylor_sq_and_lipschitz_deriv hf_bdd
  exact isBigO_drop_nonneg_tail
    (fun _ _ ↦ add_nonneg (linfL2Norm_nonneg _ _) (linfL2Norm_nonneg _ _))
    (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _))
    (convergence_mixed_of_taylor_bound hT hf_loc.contDiff_one hM hu hux_bdd hu₀ hsol hq
      fun _ _ ↦ .of_forall fun z ↦ htaylor (u z.1 z.2) _)

/-- Full three-component `O(τ)` convergence theorem, deducing `∂_x u ∈ L^∞` automatically from
`u ∈ H^4((0, T) × AddCircle L)` and additionally bounding `√τ ‖-∂_{tx} u - q₂‖_{L^∞(L^2)}`. -/
theorem convergence_mixed_full {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf_loc : MemW2InftyLoc f) (hf_bdd : HasBoundedSecondWeakDeriv f)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T 2 4 u)
    (hu₀ : MemPeriodicSpaceWkp L 2 4 u₀) (hsol : IsMixedLimitSolution L T f u₀ u)
    {q : ℝ → Fin 3 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsMixedEntropySolution L T f τ
      ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace L T 2 4 1 1 u] (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        linfL2Norm T (fun t x ↦ weakPartial L T 2 4 0 1 u t x - q τ 1 t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦ -weakPartial L T 2 4 1 1 u t x - q τ 2 t x)) id := by
  obtain ⟨M, hM, htaylor, -⟩ := hf_loc.exists_taylor_sq_and_lipschitz_deriv hf_bdd
  exact convergence_mixed_of_taylor_bound hT hf_loc.contDiff_one hM hu
    (hu.memLp_top_weakPartial_of_four hT (by omega)) hu₀ hsol hq
    fun _ _ ↦ .of_forall fun z ↦ htaylor (u z.1 z.2) _

/-- Compact-range `C^2(ℝ)` flux convergence without global boundedness of `f''`: if `f ∈ C^2(ℝ)`
and `u` and `q τ 0` (`τ > 0`) take values in `[-R, R]` almost everywhere, then `u - q τ 0` and
`∂_x u - q τ 1` converge at rate `O(τ)` in `L^∞(0, T; L^2(AddCircle L))`. -/
theorem convergence_mixed_of_compact_range {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T 2 4 u)
    (hux_bdd : MemLp (Function.uncurry (weakPartial L T 2 4 0 1 u)) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hu₀ : MemPeriodicSpaceWkp L 2 4 u₀) (hsol : IsMixedLimitSolution L T f u₀ u)
    {q : ℝ → Fin 3 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsMixedEntropySolution L T f τ
      ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace L T 2 4 1 1 u] (q τ))
    (hrange : ∃ R > 0, (∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume), |u z.1 z.2| ≤ R) ∧
      ∀ τ > 0, ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume), |q τ 0 z.1 z.2| ≤ R) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        linfL2Norm T (fun t x ↦ weakPartial L T 2 4 0 1 u t x - q τ 1 t x)) id := by
  obtain ⟨R, hR, hu_R, hq_R⟩ := hrange
  obtain ⟨M, hM, htaylor_Icc⟩ := exists_taylor_sq_on_Icc_of_contDiff hf hR
  refine isBigO_drop_nonneg_tail
    (fun _ _ ↦ add_nonneg (linfL2Norm_nonneg _ _) (linfL2Norm_nonneg _ _))
    (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _))
    (convergence_mixed_of_taylor_bound hT (hf.of_le one_le_two) hM hu hux_bdd hu₀ hsol hq
      fun τ hτ ↦ ?_)
  filter_upwards [hu_R, hq_R τ hτ] with z huz hqz
  exact htaylor_Icc (u z.1 z.2) (abs_le.1 huz) (q τ 0 z.1 z.2) (abs_le.1 hqz)

/-! ### Section 2: Non-constant smooth `2π`-periodic convergence witness -/

private abbrev FourierVec : Type := EuclideanSpace ℝ (Fin 6)
private def cos2Pi : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift
private def sin2Pi : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift
@[simp] private lemma cos2Pi_coe (x : ℝ) : cos2Pi (x : AddCircle (2 * Real.pi)) = Real.cos x :=
  Real.cos_periodic.lift_coe x
@[simp] private lemma sin2Pi_coe (x : ℝ) : sin2Pi (x : AddCircle (2 * Real.pi)) = Real.sin x :=
  Real.sin_periodic.lift_coe x

private def mixedFourierMat (τ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦ match i.val, j.val with
    | 0, 1 => -2 | 0, 5 => -1 | 1, 0 => 2 | 1, 4 => 1
    | 2, 3 => -τ | 2, 4 => -1 | 3, 2 => τ | 3, 5 => -1
    | 4, 1 => -τ⁻¹ | 4, 2 => τ⁻¹ | 5, 0 => τ⁻¹ | 5, 3 => τ⁻¹ | _, _ => 0

private def mixedFourierOp (τ : ℝ) : FourierVec →L[ℝ] FourierVec :=
  (Matrix.toEuclideanLin (mixedFourierMat τ)).toContinuousLinearMap
private def mixedFourierInit : FourierVec := WithLp.toLp 2 ![0, 1, 1, 0, 0, -1]
private def mixedFourierSol (τ t : ℝ) : FourierVec :=
  NormedSpace.exp (t • mixedFourierOp τ) mixedFourierInit
private lemma hasDerivAt_mixedFourierSol (τ t : ℝ) :
    HasDerivAt (mixedFourierSol τ) (mixedFourierOp τ (mixedFourierSol τ t)) t := by
  change HasDerivAt (fun y ↦ (NormedSpace.exp (y • mixedFourierOp τ)) mixedFourierInit)
    ((mixedFourierOp τ) ((NormedSpace.exp (t • mixedFourierOp τ)) mixedFourierInit)) t
  exact ((hasDerivAt_exp_smul_const' (mixedFourierOp τ) t).clm_apply
    (hasDerivAt_const t mixedFourierInit)).congr_deriv (by simp)
private lemma hasDerivAt_mixedFourierSol_coord (τ t : ℝ) (k : Fin 6) :
    HasDerivAt (fun s ↦ (mixedFourierSol τ s).ofLp k)
      ((mixedFourierOp τ (mixedFourierSol τ t)).ofLp k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mixedFourierSol τ t)
private lemma contDiff_mixedFourierSol_coord (τ : ℝ) (k : Fin 6) :
    ContDiff ℝ 1 (fun s ↦ (mixedFourierSol τ s).ofLp k) := by
  have hdiff : Differentiable ℝ (mixedFourierSol τ) := fun t ↦
    (hasDerivAt_mixedFourierSol τ t).differentiableAt
  refine contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_mixedFourierSol_coord τ t k).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_mixedFourierSol_coord τ t k).deriv]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
    ((mixedFourierOp τ).continuous.comp hdiff.continuous)

private def mixedWitnessQ (τ : ℝ) : Fin 3 → ℝ → AddCircle (2 * Real.pi) → ℝ :=
  ![fun t x ↦ (mixedFourierSol τ t).ofLp 0 * cos2Pi x + (mixedFourierSol τ t).ofLp 1 * sin2Pi x,
    fun t x ↦ (mixedFourierSol τ t).ofLp 2 * cos2Pi x + (mixedFourierSol τ t).ofLp 3 * sin2Pi x,
    fun t x ↦ (mixedFourierSol τ t).ofLp 4 * cos2Pi x + (mixedFourierSol τ t).ofLp 5 * sin2Pi x]
@[simp] private lemma mixedWitnessQ_zero (τ t : ℝ) (x : AddCircle (2 * Real.pi)) :
    mixedWitnessQ τ 0 t x = (mixedFourierSol τ t).ofLp 0 * cos2Pi x +
      (mixedFourierSol τ t).ofLp 1 * sin2Pi x := rfl
@[simp] private lemma mixedWitnessQ_one (τ t : ℝ) (x : AddCircle (2 * Real.pi)) :
    mixedWitnessQ τ 1 t x = (mixedFourierSol τ t).ofLp 2 * cos2Pi x +
      (mixedFourierSol τ t).ofLp 3 * sin2Pi x := rfl
@[simp] private lemma mixedWitnessQ_two (τ t : ℝ) (x : AddCircle (2 * Real.pi)) :
    mixedWitnessQ τ 2 t x = (mixedFourierSol τ t).ofLp 4 * cos2Pi x +
      (mixedFourierSol τ t).ofLp 5 * sin2Pi x := rfl

/-- Non-degenerate smooth `2π`-periodic witness for `convergence_mixed`: on `L = 2π`, `T = 1`, and
`f(a) = 2a`, the traveling wave `u(t, x) = sin(x - t)` is non-constant in both space and time,
satisfies `MemPeriodicWkp`, `MemPeriodicSpaceWkp`, and `IsMixedLimitSolution`, and for every
`τ > 0` an explicit smooth `2π`-periodic matrix-exponential Fourier solution `q τ` satisfies
`IsMixedEntropySolution` with exact initial data
`![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace (2π) 1 2 4 1 1 u]`. -/
theorem exists_nonconst_mixed_convergence_witness :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ (u : ℝ → AddCircle (2 * Real.pi) → ℝ) (u₀ : AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 3 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      (∀ t : ℝ, ∀ x : ℝ, u t (x : AddCircle (2 * Real.pi)) = Real.sin (x - t)) ∧
      (∃ x₁ x₂ : AddCircle (2 * Real.pi), u 0 x₁ ≠ u 0 x₂) ∧
      (∃ t₁ t₂ : ℝ, t₁ ∈ Ioo 0 1 ∧ t₂ ∈ Ioo 0 1 ∧ u t₁ 0 ≠ u t₂ 0) ∧
      MemW2InftyLoc (fun a : ℝ ↦ 2 * a) ∧ HasBoundedSecondWeakDeriv (fun a : ℝ ↦ 2 * a) ∧
      MemPeriodicWkp (2 * Real.pi) 1 2 4 u ∧
      MemLp (Function.uncurry (weakPartial (2 * Real.pi) 1 2 4 0 1 u)) ⊤
        ((volume.restrict (Ioo 0 1)).prod volume) ∧
      MemPeriodicSpaceWkp (2 * Real.pi) 2 4 u₀ ∧
      IsMixedLimitSolution (2 * Real.pi) 1 (fun a : ℝ ↦ 2 * a) u₀ u ∧
      (∀ τ > 0, IsMixedEntropySolution (2 * Real.pi) 1 (fun a : ℝ ↦ 2 * a) τ
        ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace (2 * Real.pi) 1 2 4 1 1 u] (q τ)) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun τ ↦ linfL2Norm 1 (fun t x ↦ u t x - q τ 0 t x) +
          linfL2Norm 1 (fun t x ↦ weakPartial (2 * Real.pi) 1 2 4 0 1 u t x - q τ 1 t x)) id := by
  have hL : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f : ℝ → ℝ := fun a ↦ 2 * a
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    -Real.sin t * cos2Pi x + Real.cos t * sin2Pi x
  let u₀ : AddCircle (2 * Real.pi) → ℝ := sin2Pi
  have hu_eval (t x : ℝ) : u t (x : AddCircle (2 * Real.pi)) = Real.sin (x - t) := by
    simp only [u, cos2Pi_coe, sin2Pi_coe, Real.sin_sub]; ring
  have hu_cov : spacetimeCover u = fun z ↦ Real.sin ((WithLp.ofLp z).2 - (WithLp.ofLp z).1) :=
    funext fun z ↦ (spacetimeCover_apply u z).trans (hu_eval (WithLp.ofLp z).1 (WithLp.ofLp z).2)
  have hu_c4 : ContDiff ℝ 4 (spacetimeCover u) := hu_cov ▸ Real.contDiff_sin.comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.snd).sub
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.fst))
  have hu_wkp : MemPeriodicWkp (2 * Real.pi) 1 2 4 u := memPeriodicWkp_of_contDiff hu_c4 le_rfl
  have hu0_eq : u 0 = u₀ := by ext x; simp [u, u₀]
  have hu₀_wkp : MemPeriodicSpaceWkp (2 * Real.pi) 2 4 u₀ :=
    hu0_eq ▸ memPeriodicSpaceWkp_zero_of_contDiff hu_c4 le_rfl
  have hux_bdd := hu_wkp.memLp_top_weakPartial_of_four (α := 0) (β := 1) one_pos (by omega)
  have hf_c2 : ContDiff ℝ 2 f := contDiff_const.mul contDiff_id
  have hf_loc : MemW2InftyLoc f := memW2InftyLoc_of_contDiff hf_c2
  have hf_deriv : deriv f = fun _ ↦ 2 := funext fun a ↦ by simp [f]
  have hf_bdd : HasBoundedSecondWeakDeriv f := by
    refine hasBoundedSecondWeakDeriv_iff.2 ⟨fun _ ↦ 0, ?_, MemLp.zero⟩; rw [hf_deriv]
    exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (continuous_const.locallyIntegrable.locallyIntegrableOn _)
      (continuous_const.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ by simpa using (hasDerivAt_const x (2 : ℝ)).hasFDerivAt.hasLineDerivAt 1
  have hu_dt (t x : ℝ) : iteratedPeriodicPartial 1 0 u t ↑x = -Real.cos (x - t) := by
    rw [iteratedPeriodicPartial_succ_zero, iteratedPeriodicPartial_zero_zero,
      periodicTimeDeriv_apply, funext fun s ↦ hu_eval s x]
    exact (((hasDerivAt_id' t).const_sub x).sin.congr_deriv (by ring_nf)).deriv
  have hu_dx (t x : ℝ) : iteratedPeriodicPartial 0 1 u t ↑x = Real.cos (x - t) := by
    rw [iteratedPeriodicPartial_succ_right, iteratedPeriodicPartial_zero_zero]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_eval t y]
    exact (((hasDerivAt_id' x).sub_const t).sin.congr_deriv (by ring_nf)).deriv
  have hu_dtx (t x : ℝ) : iteratedPeriodicPartial 1 1 u t ↑x = Real.sin (x - t) := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dt t y]
    exact ((((hasDerivAt_id' x).sub_const t).cos).neg.congr_deriv (by ring_nf)).deriv
  have hu_dtxx (t x : ℝ) : iteratedPeriodicPartial 1 2 u t ↑x = Real.cos (x - t) := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dtx t y]
    exact (((hasDerivAt_id' x).sub_const t).sin.congr_deriv (by ring_nf)).deriv
  have hsol : IsMixedLimitSolution (2 * Real.pi) 1 f u₀ u :=
    isMixedLimitSolution_of_classical hu_c4 (congrFun hu0_eq) fun t _ x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y => rw [hu_dt, hu_dx, hu_dtxx, congrFun hf_deriv]; ring
  have hinit_eq : ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace (2 * Real.pi) 1 2 4 1 1 u] =
      ![sin2Pi, cos2Pi, -sin2Pi] := by
    have hsc_u₀ : spaceCover u₀ = Real.sin :=
      funext fun y ↦ (spaceCover_apply u₀ y).trans (sin2Pi_coe y)
    have hsw : spaceWeakDeriv 1 u₀ = cos2Pi := by
      rw [spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff u₀ (hsc_u₀ ▸ Real.contDiff_sin)]
      ext x; induction x using QuotientAddGroup.induction_on with
      | H y => rw [periodicSpaceDeriv_coe, hsc_u₀, Real.deriv_sin, ← cos2Pi_coe]
    have htr11 : weakPartialTrace (2 * Real.pi) 1 2 4 1 1 u = sin2Pi := by
      rw [weakPartialTrace_eq_of_contDiff (m := 4) hu_c4 (by norm_num) (by omega)]
      ext x; induction x using QuotientAddGroup.induction_on with
      | H y => rw [hu_dtx 0 y, sub_zero, ← sin2Pi_coe]
    rw [hsw, htr11]
  have hq_ent : ∀ τ > 0, IsMixedEntropySolution (2 * Real.pi) 1 f τ
      ![u₀, spaceWeakDeriv 1 u₀, -weakPartialTrace (2 * Real.pi) 1 2 4 1 1 u]
      (mixedWitnessQ τ) := by
    intro τ hτ; rw [hinit_eq]
    have hq_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ mixedWitnessQ τ j z.1 z.2) := by
      have hc (k₁ k₂ : Fin 6) : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
          (mixedFourierSol τ z.1).ofLp k₁ * cos2Pi z.2 +
            (mixedFourierSol τ z.1).ofLp k₂ * sin2Pi z.2) := by
        rw [show (fun z : ℝ × ℝ ↦ (mixedFourierSol τ z.1).ofLp k₁ * cos2Pi z.2 +
            (mixedFourierSol τ z.1).ofLp k₂ * sin2Pi z.2) = fun z ↦
            (mixedFourierSol τ z.1).ofLp k₁ * Real.cos z.2 +
              (mixedFourierSol τ z.1).ofLp k₂ * Real.sin z.2 from funext fun ⟨_, _⟩ ↦ by simp]
        exact (((contDiff_mixedFourierSol_coord τ k₁).comp contDiff_fst).mul
          (Real.contDiff_cos.comp contDiff_snd)).add
          (((contDiff_mixedFourierSol_coord τ k₂).comp contDiff_fst).mul
            (Real.contDiff_sin.comp contDiff_snd))
      intro j; fin_cases j <;> exact hc _ _
    have hsol0 : mixedFourierSol τ 0 = mixedFourierInit := by
      simp [mixedFourierSol, zero_smul, NormedSpace.exp_zero]
    refine isMixedEntropySolution_of_classical one_pos hτ (hf_c2.of_le one_le_two) hq_c1
      (fun j x ↦ by fin_cases j <;> simp [mixedWitnessQ, hsol0, mixedFourierInit]) fun j t _ x ↦ ?_
    have hop (k : Fin 6) : (mixedFourierOp τ (mixedFourierSol τ t)).ofLp k =
        ∑ l : Fin 6, mixedFourierMat τ k l * (mixedFourierSol τ t).ofLp l := by
      simp [mixedFourierOp, Matrix.mulVec, dotProduct]
    have hdt_pair (k₁ k₂ : Fin 6) : deriv (fun s ↦
        (mixedFourierSol τ s).ofLp k₁ * Real.cos x +
          (mixedFourierSol τ s).ofLp k₂ * Real.sin x) t =
        (∑ l : Fin 6, mixedFourierMat τ k₁ l * (mixedFourierSol τ t).ofLp l) * Real.cos x +
          (∑ l : Fin 6, mixedFourierMat τ k₂ l * (mixedFourierSol τ t).ofLp l) * Real.sin x := by
      rw [← hop k₁, ← hop k₂]
      exact (((hasDerivAt_mixedFourierSol_coord τ t k₁).mul_const (Real.cos x)).add
        ((hasDerivAt_mixedFourierSol_coord τ t k₂).mul_const (Real.sin x))).deriv
    have hdx_pair (c₁ c₂ : ℝ) : HasDerivAt (fun y : ℝ ↦ c₁ * Real.cos y + c₂ * Real.sin y)
        (-c₁ * Real.sin x + c₂ * Real.cos x) x :=
      (((Real.hasDerivAt_cos x).const_mul c₁).add
        ((Real.hasDerivAt_sin x).const_mul c₂)).congr_deriv (by ring)
    set y := (mixedFourierSol τ t).ofLp
    have hbal (j₀ : Fin 3) (k₁ k₂ : Fin 6) (c₁ c₂ s₁ s₂ : ℝ)
        (hq_eq : ∀ s : ℝ, mixedWitnessQ τ j₀ s (x : AddCircle (2 * Real.pi)) =
          (mixedFourierSol τ s).ofLp k₁ * Real.cos x + (mixedFourierSol τ s).ofLp k₂ * Real.sin x)
        (hf_eq : ∀ r : ℝ, mixedFlux f τ j₀
          (fun i ↦ mixedWitnessQ τ i t (r : AddCircle (2 * Real.pi))) =
          c₁ * Real.cos r + c₂ * Real.sin r)
        (hs_eq : mixedSource τ j₀ (fun i ↦ mixedWitnessQ τ i t (x : AddCircle (2 * Real.pi))) =
          s₁ * Real.cos x + s₂ * Real.sin x)
        (hc : ((∑ l : Fin 6, mixedFourierMat τ k₁ l * y l) + c₂) * Real.cos x +
          ((∑ l : Fin 6, mixedFourierMat τ k₂ l * y l) - c₁) * Real.sin x =
          s₁ * Real.cos x + s₂ * Real.sin x) :
        deriv (fun s ↦ mixedWitnessQ τ j₀ s (x : AddCircle (2 * Real.pi))) t +
          deriv (fun r : ℝ ↦ mixedFlux f τ j₀
            (fun i ↦ mixedWitnessQ τ i t (r : AddCircle (2 * Real.pi)))) x =
          mixedSource τ j₀ (fun i ↦ mixedWitnessQ τ i t (x : AddCircle (2 * Real.pi))) := by
      rw [funext hq_eq, hdt_pair k₁ k₂, funext hf_eq, (hdx_pair c₁ c₂).deriv, hs_eq, ← hc]; ring
    fin_cases j
    · refine hbal 0 0 1 (2 * y 0 + y 4) (2 * y 1 + y 5) 0 0 (fun _ ↦ by simp) (fun r ↦ by
        simp only [mixedFlux_zero, mixedWitnessQ_zero, mixedWitnessQ_two, cos2Pi_coe, sin2Pi_coe, f]
        dsimp [y]; ring) (by simp) ?_
      suffices ((-2 * y 1 + -1 * y 5) + (2 * y 1 + y 5)) * Real.cos x +
          ((2 * y 0 + 1 * y 4) - (2 * y 0 + y 4)) * Real.sin x =
          0 * Real.cos x + 0 * Real.sin x by simpa [Fin.sum_univ_six, mixedFourierMat, y] using this
      ring
    · exact hbal 1 2 3 (τ * y 2) (τ * y 3) (-y 4) (-y 5) (fun _ ↦ by simp) (fun r ↦ by
        simp only [mixedFlux_one, mixedWitnessQ_one, cos2Pi_coe, sin2Pi_coe]; dsimp [y]; ring)
        (by simp only [mixedSource_one, mixedWitnessQ_two, cos2Pi_coe, sin2Pi_coe]; dsimp [y]; ring)
        (by simp [Fin.sum_univ_six, mixedFourierMat, y])
    · exact hbal 2 4 5 (τ⁻¹ * y 0) (τ⁻¹ * y 1) (τ⁻¹ * y 2) (τ⁻¹ * y 3) (fun _ ↦ by simp)
        (fun r ↦ by
          simp only [mixedFlux_two, mixedWitnessQ_zero, cos2Pi_coe, sin2Pi_coe]; dsimp [y]; ring)
        (by simp only [mixedSource_two, mixedWitnessQ_one, cos2Pi_coe, sin2Pi_coe]; dsimp [y]; ring)
        (by simp [Fin.sum_univ_six, mixedFourierMat, y])
  have hnonconst_x : ∃ x₁ x₂ : AddCircle (2 * Real.pi), u 0 x₁ ≠ u 0 x₂ := by
    refine ⟨(0 : ℝ), (Real.pi / 2 : ℝ), ?_⟩; rw [hu_eval, hu_eval]; simp
  have hnonconst_t : ∃ t₁ t₂ : ℝ, t₁ ∈ Ioo 0 1 ∧ t₂ ∈ Ioo 0 1 ∧ u t₁ 0 ≠ u t₂ 0 := by
    refine ⟨1 / 4, 1 / 2, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    change u (1 / 4) ((0 : ℝ) : AddCircle (2 * Real.pi)) ≠
      u (1 / 2) ((0 : ℝ) : AddCircle (2 * Real.pi))
    rw [hu_eval, hu_eval, zero_sub, zero_sub, Real.sin_neg, Real.sin_neg, ne_eq, neg_inj]
    exact (Real.strictMonoOn_sin ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ (by norm_num)).ne
  exact ⟨u, u₀, mixedWitnessQ, hu_eval, hnonconst_x, hnonconst_t, hf_loc, hf_bdd, hu_wkp, hux_bdd,
    hu₀_wkp, hsol, hq_ent,
    convergence_mixed one_pos hf_loc hf_bdd hu_wkp hux_bdd hu₀_wkp hsol hq_ent⟩

end Papers.arxiv_2508_04112
end
