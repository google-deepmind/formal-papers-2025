module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaj T. Mücke, Benjamin Sanderse,
   "Physics-aware generative models for turbulent fluid flows through energy-consistent
   stochastic interpolants", arXiv:2504.05852 (v1), https://arxiv.org/abs/2504.05852. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05852.StochasticInterpolant

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Independence.Integration

/-!
# Energy Evolution of Stochastic Interpolants, Schedule Losses, and Appendix B

Formalizes Section 3.2 and Appendix B of Nikolaj T. Mücke and Benjamin Sanderse, *Physics-aware
generative models for turbulent fluid flows through energy-consistent stochastic interpolants*
(`arXiv:2504.05852v1`), under standard Lean axioms (Theorem 3.1, `sections/methodology.tex`,
lines 19–34; `sections/appendix_proof.tex`, lines 1–58; see `README.md`
`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05852

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set TauCeti
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {d : ℕ} {Ω : Type*}

/-! ### 1. Kinetic Energy Functional and Appendix B Vector Calculus -/

/-- Kinetic energy `Q(x) = (1 / 2) * ‖x‖₂²` on `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def interpolantEnergy (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
/-- Definitional unfolding of `interpolantEnergy`. -/
theorem interpolantEnergy_def : interpolantEnergy (d := d) = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rfl
@[simp, grind =] theorem interpolantEnergy_apply (x : EuclideanSpace ℝ (Fin d)) :
    interpolantEnergy x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl
theorem interpolantEnergy_zero : interpolantEnergy (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp
theorem interpolantEnergy_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ interpolantEnergy x := by
  rw [interpolantEnergy_apply]; positivity
theorem interpolantEnergy_eq_sum (x : EuclideanSpace ℝ (Fin d)) :
    interpolantEnergy x = ∑ i : Fin d, (1 / 2 : ℝ) * (x.ofLp i) ^ 2 := by
  rw [interpolantEnergy_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
/-- `∇_x ‖x‖₂² = 2 x` on `EuclideanSpace ℝ (Fin d)` (`appendix_proof.tex`, line 24). -/
theorem hasFDerivAt_norm_sq_euclidean (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
  (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp)
/-- `∇_I Q(I) = I` for `Q(x) = (1 / 2) ‖x‖₂²`. -/
theorem hasFDerivAt_interpolantEnergy (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt interpolantEnergy (innerSL ℝ x) x := by
  rw [interpolantEnergy_def]
  exact ((hasFDerivAt_norm_sq_euclidean x).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)
private lemma contDiff_norm_sq_euclidean :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) = fun y ↦ ∑ i : Fin d,
      (EuclideanSpace.proj i y) ^ 2 from funext fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff (n := 2)).pow 2
/-- `Δ ‖x‖₂² = 2 d` on `EuclideanSpace ℝ (Fin d)` (`appendix_proof.tex`, line 24). -/
theorem laplacian_norm_sq_euclidean (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = 2 * (d : ℝ) := by
  let : DecidableEq (Fin d) := Classical.decEq (Fin d)
  rw [EuclideanSpace.laplacian_eq_sum_deriv_deriv_coordUpdateSlice
    contDiff_norm_sq_euclidean.contDiffAt]
  have hcoord : ∀ i : Fin d, deriv (deriv (EuclideanSpace.coordUpdateSlice
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x i)) (x i) = 2 := fun i ↦ by
    have hs : EuclideanSpace.coordUpdateSlice (fun y ↦ ‖y‖ ^ 2) x i =
        fun r : ℝ ↦ r ^ 2 + ∑ j ∈ Finset.univ.erase i, (x.ofLp j) ^ 2 := by
      ext r; simp only [EuclideanSpace.coordUpdateSlice_def, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg (r ^ 2 + ·) (Finset.sum_congr rfl fun j hj ↦
        congrArg (· ^ 2) (Function.update_of_ne (Finset.ne_of_mem_erase hj) r x.ofLp))
    rw [hs, show deriv (fun r : ℝ ↦ r ^ 2 + ∑ j ∈ Finset.univ.erase i, (x.ofLp j) ^ 2) =
        fun r ↦ 2 * r from funext fun r ↦ (((hasDerivAt_pow 2 r).add_const _).congr_deriv
      (by ring)).deriv]; exact (((hasDerivAt_id (x i)).const_mul 2).congr_deriv (by ring)).deriv
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
/-- `Δ interpolantEnergy x = d` on `EuclideanSpace ℝ (Fin d)`. -/
theorem laplacian_interpolantEnergy (x : EuclideanSpace ℝ (Fin d)) :
    Δ (interpolantEnergy (d := d)) x = (d : ℝ) := by
  have hsmul : interpolantEnergy (d := d) = (1 / 2 : ℝ) • fun y ↦ ‖y‖ ^ 2 := interpolantEnergy_def
  rw [hsmul, laplacian_smul (1 / 2 : ℝ) contDiff_norm_sq_euclidean.contDiffAt,
    laplacian_norm_sq_euclidean, smul_eq_mul]; ring

/-! ### 2. Dot-Product Expansion, Separable Itô Formula, and Theorem 3.1 -/

/-- Expected energy-rate kernel `H_τ(x₀, x₁; α_τ, β_τ, γ_τ)` (`methodology.tex`, line 32). -/
@[nolint defsWithUnderscore]
def energyRateKernel (d : ℕ) (α α' β β' γ γ' : ℝ → ℝ) (τ : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α' τ * α τ * ‖x₀‖ ^ 2 + β' τ * β τ * ‖x₁‖ ^ 2 + (β' τ * α τ + α' τ * β τ) * ⟪x₀, x₁⟫ +
    γ' τ * γ τ * τ * (d : ℝ) + ((d : ℝ) / 2) * (γ τ) ^ 2
theorem energyRateKernel_def (d : ℕ) (α α' β β' γ γ' : ℝ → ℝ) :
    energyRateKernel d α α' β β' γ γ' = fun τ x₀ x₁ ↦ α' τ * α τ * ‖x₀‖ ^ 2 +
      β' τ * β τ * ‖x₁‖ ^ 2 + (β' τ * α τ + α' τ * β τ) * ⟪x₀, x₁⟫ +
      γ' τ * γ τ * τ * (d : ℝ) + ((d : ℝ) / 2) * (γ τ) ^ 2 := by rfl
@[simp, grind =] theorem energyRateKernel_apply (d : ℕ) (α α' β β' γ γ' : ℝ → ℝ) (τ : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    energyRateKernel d α α' β β' γ γ' τ x₀ x₁ = α' τ * α τ * ‖x₀‖ ^ 2 + β' τ * β τ * ‖x₁‖ ^ 2 +
      (β' τ * α τ + α' τ * β τ) * ⟪x₀, x₁⟫ + γ' τ * γ τ * τ * (d : ℝ) +
      ((d : ℝ) / 2) * (γ τ) ^ 2 := by rfl
/-- Exact pointwise expansion of `I_τ · R_τ` (`appendix_proof.tex`, lines 35–36 repaired). -/
theorem inner_stochasticInterpolant_interpolantDrift (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) :
    ⟪stochasticInterpolant α β γ x₀ x₁ W τ ω, interpolantDrift α' β' γ' x₀ x₁ W τ ω⟫ =
      α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
        γ' τ * γ τ * ‖euclideanWiener W τ ω‖ ^ 2 + (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫ +
        (α τ * γ' τ + α' τ * γ τ) * ⟪x₀ ω, euclideanWiener W τ ω⟫ +
        (β τ * γ' τ + β' τ * γ τ) * ⟪x₁ ω, euclideanWiener W τ ω⟫ := by
  rw [stochasticInterpolant_def, interpolantDrift_def]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (x₁ ω) (x₀ ω),
    real_inner_comm (euclideanWiener W τ ω) (x₀ ω),
    real_inner_comm (euclideanWiener W τ ω) (x₁ ω)]; ring

section Measurable
variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
variable {W : Fin d → ℝ≥0 → Ω → ℝ} {α α' β β' γ γ' : ℝ → ℝ} {x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)}

/-- Separable `C²` quantity-of-interest Itô formula (`appendix_proof.tex`, lines 15–21). -/
theorem separableQoI_stochasticInterpolant_indist
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hcW : ∀ i : Fin d, ∀ ω, Continuous (fun t ↦ W i t ω)) (hα : ∀ s, HasDerivAt α (α' s) s)
    (hα' : Continuous α') (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β')
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ') (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) {q : Fin d → ℝ → ℝ} (hq : ∀ i : Fin d, ContDiff ℝ 2 (q i)) :
    ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, (∑ i : Fin d, q i ((stochasticInterpolant α β γ x₀ x₁ W τ ω).ofLp i)) =
      (∑ i : Fin d, q i ((stochasticInterpolant α β γ x₀ x₁ W 0 ω).ofLp i)) +
        (∫ s in Set.Ioc 0 τ, (∑ i : Fin d,
          (deriv (q i) ((stochasticInterpolant α β γ x₀ x₁ W s ω).ofLp i) *
              (interpolantDrift α' β' γ' x₀ x₁ W s ω).ofLp i + (1 / 2 : ℝ) * deriv (deriv (q i))
              ((stochasticInterpolant α β γ x₀ x₁ W s ω).ofLp i) * (γ s) ^ 2)) ∂nnvolume) +
        ∑ i : Fin d, (hW i).localItoIntegral (fun s ω' ↦
          deriv (q i) ((stochasticInterpolant α β γ x₀ x₁ W s ω').ofLp i) * γ s) τ ω := by
  have hcomp := fun i : Fin d ↦ (isItoProcess_stochasticInterpolant_coord (hW i) (hcW i)
    hα hα' hβ hβ' hγ hγ' hx₀ hx₁).comp_contDiff (hq i)
  filter_upwards [ae_all_iff.mpr fun i ↦ (hcomp i).eq_indist,
    ae_all_iff.mpr fun i ↦ (hcomp i).ae_integrableOn_drift] with ω heq hint τ
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ heq i τ
  rwa [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint i τ] at hsum

/-- Theorem 3.1 Part 1, pathwise `localItoIntegral` form. -/
theorem interpolantEnergy_stochasticInterpolant_indist
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hcW : ∀ i : Fin d, ∀ ω, Continuous (fun t ↦ W i t ω)) (hα : ∀ s, HasDerivAt α (α' s) s)
    (hα' : Continuous α') (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β')
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ') (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) :
    ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, interpolantEnergy (stochasticInterpolant α β γ x₀ x₁ W τ ω) =
      interpolantEnergy (stochasticInterpolant α β γ x₀ x₁ W 0 ω) +
        (∫ s in Set.Ioc 0 τ, (⟪stochasticInterpolant α β γ x₀ x₁ W s ω,
            interpolantDrift α' β' γ' x₀ x₁ W s ω⟫ + ((d : ℝ) / 2) * (γ s) ^ 2) ∂nnvolume) +
        ∑ i : Fin d, (hW i).localItoIntegral
          (fun s ω' ↦ γ s * (stochasticInterpolant α β γ x₀ x₁ W s ω').ofLp i) τ ω := by
  let q0 : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * r ^ 2
  have hd1 : deriv q0 = fun r : ℝ ↦ r :=
    funext fun r ↦ (((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv q0) = fun _ : ℝ ↦ (1 : ℝ) := by
    rw [hd1]; exact funext fun r ↦ (hasDerivAt_id r).deriv
  let I := stochasticInterpolant α β γ x₀ x₁ W; let R := interpolantDrift α' β' γ' x₀ x₁ W
  filter_upwards [separableQoI_stochasticInterpolant_indist hW hcW hα hα' hβ hβ' hγ hγ' hx₀ hx₁
    (q := fun _ ↦ q0) (fun _ ↦ contDiff_const.mul ((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2))]
    with ω hω τ
  have h := hω τ; simp only [q0] at h
  rw [← interpolantEnergy_eq_sum, ← interpolantEnergy_eq_sum] at h; rw [h]; congr 1
  · congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    change (∑ i : Fin d, (deriv q0 ((I s ω).ofLp i) * (R s ω).ofLp i +
      (1 / 2 : ℝ) * deriv (deriv q0) ((I s ω).ofLp i) * (γ s) ^ 2)) = _
    simp_rw [hd2, hd1, mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact congrArg₂ (· + ·)
      (by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) (by ring)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (hW i).localItoIntegral (fun s ω' ↦ deriv q0 ((I s ω').ofLp i) * γ s) τ ω = _
    congr 1; ext s ω'; rw [hd1, mul_comm]

private lemma brownianIntegrable_det_mul_aux {g : ℝ → ℝ} (hg : Continuous g)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun t ω ↦ g t * H t ω) := by
  have hp : IsStronglyPredictable ℱ (fun t ω ↦ g t * H t ω) :=
    ((hg.measurable.comp (NNReal.continuous_coe.measurable.comp
      ℱ.measurable_fst_predictable)).stronglyMeasurable).mul hH.isStronglyPredictable
  refine ⟨hp, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (0 : ℝ) T))
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hHT : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp T
  refine (hHT.const_mul (max C 0)).mono (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  have ht : ∀ᵐ (t : ℝ≥0) ∂timeMeasure T, (t : ℝ) ∈ Icc (0 : ℝ) T := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with p hp'
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right ((hC (p.1 : ℝ) hp').trans (le_max_left C 0)) (abs_nonneg _)
private lemma brownianIntegrable_stochasticInterpolant_coord {i : Fin d}
    (hWi : IsFilteredPreBrownianReal ℱ (W i) P) (hcWi : ∀ ω, Continuous (fun t ↦ W i t ω))
    (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀₂ : MemLp x₀ 2 P) (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) :
    BrownianIntegrable ℱ P (fun s ω ↦ (stochasticInterpolant α β γ x₀ x₁ W s ω).ofLp i) := by
  have := (hWi.hasLaw_eval 0).isProbabilityMeasure
  have hWp := hWi.adapted.stronglyAdapted.isStronglyPredictable_of_continuous hcWi
  convert ((brownianIntegrable_det_mul_aux hα ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨(stronglyMeasurable_euclidean_iff.mp hx₀) i, (memLp_two_euclidean_iff.mp hx₀₂) i⟩)).add
    (brownianIntegrable_det_mul_aux hβ ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨(stronglyMeasurable_euclidean_iff.mp hx₁) i, (memLp_two_euclidean_iff.mp hx₁₂) i⟩))).add
    (brownianIntegrable_det_mul_aux hγ (hWi.brownianIntegrable_self hWp)) using 1
  ext s ω; simp [stochasticInterpolant_apply]
theorem brownianIntegrable_mul_stochasticInterpolant_coord {i : Fin d}
    (hWi : IsFilteredPreBrownianReal ℱ (W i) P) (hcWi : ∀ ω, Continuous (fun t ↦ W i t ω))
    (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀₂ : MemLp x₀ 2 P) (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) :
    BrownianIntegrable ℱ P (fun s ω ↦ γ s * (stochasticInterpolant α β γ x₀ x₁ W s ω).ofLp i) :=
  brownianIntegrable_det_mul_aux hγ
    (brownianIntegrable_stochasticInterpolant_coord hWi hcWi hα hβ hγ hx₀ hx₀₂ hx₁ hx₁₂)

/-- Theorem 3.1 Part 1, `L²` `itoIntegral` form. -/
theorem interpolantEnergy_stochasticInterpolant_ae_eq
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hcW : ∀ i : Fin d, ∀ ω, Continuous (fun t ↦ W i t ω)) (hsch : IsInterpolantSchedule α β γ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α') (hβ : ∀ s, HasDerivAt β (β' s) s)
    (hβ' : Continuous β') (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) (τ : ℝ≥0) :
    ∀ᵐ ω ∂P, interpolantEnergy (stochasticInterpolant α β γ x₀ x₁ W τ ω) =
      interpolantEnergy (x₀ ω) +
        (∫ s in Set.Ioc 0 τ, (⟪stochasticInterpolant α β γ x₀ x₁ W s ω,
            interpolantDrift α' β' γ' x₀ x₁ W s ω⟫ + ((d : ℝ) / 2) * (γ s) ^ 2) ∂nnvolume) +
        ∑ i : Fin d, (hW i).itoIntegral
          (fun s ω' ↦ γ s * (stochasticInterpolant α β γ x₀ x₁ W s ω').ofLp i) τ ω := by
  have hbi := fun i : Fin d ↦ brownianIntegrable_mul_stochasticInterpolant_coord (hW i) (hcW i)
    (continuous_iff_continuousAt.mpr fun s ↦ (hα s).continuousAt)
    (continuous_iff_continuousAt.mpr fun s ↦ (hβ s).continuousAt)
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt) hx₀ hx₀₂ hx₁ hx₁₂
  filter_upwards [interpolantEnergy_stochasticInterpolant_indist hW hcW hα hα' hβ hβ' hγ hγ'
      hx₀ hx₁, stochasticInterpolant_zero_ae_eq hsch x₀ x₁ (fun i ↦ (hW i).toIsPreBrownianReal),
    ae_all_iff.mpr fun i : Fin d ↦ ((hW i).localItoIntegral_eq_itoIntegral_indist
      (.of_forall (hcW i)) (hbi i)).ae_eq_eval τ] with ω heq h0 hloc
  rw [heq τ, h0]; exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ hloc i)

private lemma integrable_inner_of_memLp_two {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
  rw [show (fun ω ↦ ⟪u ω, v ω⟫) = fun ω ↦ ∑ i : Fin d, (u ω).ofLp i * (v ω).ofLp i from
    funext fun ω ↦ by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_euclidean_iff.mp hu) i).integrable_mul ((memLp_two_euclidean_iff.mp hv) i)
private lemma integral_quadForm_eq (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) (a b c : ℝ) :
    ∫ ω, (a * ‖x₀ ω‖ ^ 2 + b * ‖x₁ ω‖ ^ 2 + c * ⟪x₀ ω, x₁ ω⟫) ∂P =
      a * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + b * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) + c * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) := by
  have h1 : Integrable (fun ω ↦ a * ‖x₀ ω‖ ^ 2) P := hx₀₂.norm.integrable_sq.const_mul a
  have h2 : Integrable (fun ω ↦ b * ‖x₁ ω‖ ^ 2) P := hx₁₂.norm.integrable_sq.const_mul b
  have h12 : Integrable (fun ω ↦ a * ‖x₀ ω‖ ^ 2 + b * ‖x₁ ω‖ ^ 2) P := h1.add h2
  have h3 : Integrable (fun ω ↦ c * ⟪x₀ ω, x₁ ω⟫) P :=
    (integrable_inner_of_memLp_two hx₀₂ hx₁₂).const_mul c
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul]
private lemma integral_inner_wiener_eq_zero (hW : ∀ i : Fin d, IsPreBrownianReal (W i) P)
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu₂ : MemLp u 2 P) (τ : ℝ≥0)
    (hind : ∀ i : Fin d, IndepFun (fun ω ↦ (u ω).ofLp i) (W i τ) P) :
    ∫ ω, ⟪u ω, euclideanWiener W τ ω⟫ ∂P = 0 := by
  cases d with
  | zero =>
    simp [show ∀ ω, (u ω : EuclideanSpace ℝ (Fin 0)) = 0 from fun _ ↦ Subsingleton.elim _ _]
  | succ n =>
    have := ((hW 0).hasLaw_eval 0).isProbabilityMeasure
    have hWi₂ := memLp_two_euclidean_iff.mp (memLp_euclideanWiener hW τ)
    simp_rw [euclideanWiener_apply] at hWi₂
    rw [show (fun ω ↦ ⟪u ω, euclideanWiener W τ ω⟫) = fun ω ↦ ∑ i : Fin (n + 1),
        (u ω).ofLp i * W i τ ω from funext fun ω ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [euclideanWiener_apply]; exact mul_comm _ _,
      integral_finsetSum Finset.univ (f := fun i ω ↦ (u ω).ofLp i * W i τ ω)
        (fun i _ ↦ ((memLp_two_euclidean_iff.mp hu₂) i).integrable_mul (hWi₂ i))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(hind i).integral_fun_mul_eq_mul_integral
      (((memLp_two_euclidean_iff.mp hu₂) i).integrable one_le_two).aestronglyMeasurable
      ((hW i).integrable_eval τ).aestronglyMeasurable, (hW i).integral_eval τ, mul_zero]
private lemma integral_inner_stochasticInterpolant_interpolantDrift_aux
    (hW : ∀ i : Fin d, IsPreBrownianReal (W i) P) (α α' β β' γ γ' : ℝ → ℝ)
    (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) (τ : ℝ≥0)
    (hind₀ : ∀ i : Fin d, IndepFun (fun ω ↦ (x₀ ω).ofLp i) (W i τ) P)
    (hind₁ : ∀ i : Fin d, IndepFun (fun ω ↦ (x₁ ω).ofLp i) (W i τ) P) :
    ∫ ω, ⟪stochasticInterpolant α β γ x₀ x₁ W τ ω, interpolantDrift α' β' γ' x₀ x₁ W τ ω⟫ ∂P =
      (∫ ω, (α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
          (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫) ∂P) + γ' τ * γ τ * (τ : ℝ) * (d : ℝ) := by
  have hW₂ := memLp_euclideanWiener hW τ
  have hQ : Integrable (fun ω ↦ α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
      (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫) P :=
    ((hx₀₂.norm.integrable_sq.const_mul _).add (hx₁₂.norm.integrable_sq.const_mul _)).add
      ((integrable_inner_of_memLp_two hx₀₂ hx₁₂).const_mul _)
  have hB1 : Integrable (fun ω ↦ γ' τ * γ τ * ‖euclideanWiener W τ ω‖ ^ 2) P :=
    hW₂.norm.integrable_sq.const_mul _
  have hQB1 : Integrable (fun ω ↦ (α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
      (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫) +
      γ' τ * γ τ * ‖euclideanWiener W τ ω‖ ^ 2) P := hQ.add hB1
  have hB2 : Integrable (fun ω ↦ (α τ * γ' τ + α' τ * γ τ) * ⟪x₀ ω, euclideanWiener W τ ω⟫) P :=
    (integrable_inner_of_memLp_two hx₀₂ hW₂).const_mul _
  have hQB12 : Integrable (fun ω ↦ ((α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
      (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫) +
      γ' τ * γ τ * ‖euclideanWiener W τ ω‖ ^ 2) +
      (α τ * γ' τ + α' τ * γ τ) * ⟪x₀ ω, euclideanWiener W τ ω⟫) P := hQB1.add hB2
  have hB3 : Integrable (fun ω ↦ (β τ * γ' τ + β' τ * γ τ) * ⟪x₁ ω, euclideanWiener W τ ω⟫) P :=
    (integrable_inner_of_memLp_two hx₁₂ hW₂).const_mul _
  rw [show (fun ω ↦ ⟪stochasticInterpolant α β γ x₀ x₁ W τ ω,
        interpolantDrift α' β' γ' x₀ x₁ W τ ω⟫) = fun ω ↦
        (((α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
            (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫) +
          γ' τ * γ τ * ‖euclideanWiener W τ ω‖ ^ 2) +
          (α τ * γ' τ + α' τ * γ τ) * ⟪x₀ ω, euclideanWiener W τ ω⟫) +
          (β τ * γ' τ + β' τ * γ τ) * ⟪x₁ ω, euclideanWiener W τ ω⟫ from funext fun ω ↦ by
      rw [inner_stochasticInterpolant_interpolantDrift]; ring,
    integral_add hQB12 hB3, integral_add hQB1 hB2, integral_add hQ hB1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_norm_sq_euclideanWiener hW τ, integral_inner_wiener_eq_zero hW hx₀₂ τ hind₀,
    integral_inner_wiener_eq_zero hW hx₁₂ τ hind₁]; ring
/-- Filtration-free expected dot-product formula `E[I_τ · R_τ]` under `(x₀, x₁) ⟂ W_τ`. -/
theorem integral_inner_stochasticInterpolant_interpolantDrift_of_indepFun
    (hW : ∀ i : Fin d, IsPreBrownianReal (W i) P) (α α' β β' γ γ' : ℝ → ℝ)
    (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) (τ : ℝ≥0)
    (hind : IndepFun (fun ω ↦ (x₀ ω, x₁ ω)) (euclideanWiener W τ) P) :
    ∫ ω, ⟪stochasticInterpolant α β γ x₀ x₁ W τ ω, interpolantDrift α' β' γ' x₀ x₁ W τ ω⟫ ∂P =
      (∫ ω, (α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
          (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫) ∂P) + γ' τ * γ τ * (τ : ℝ) * (d : ℝ) :=
  integral_inner_stochasticInterpolant_interpolantDrift_aux hW α α' β β' γ γ' hx₀₂ hx₁₂ τ
    (fun i ↦ by
      simpa [Function.comp_def] using hind.comp
        ((EuclideanSpace.proj i).measurable.comp measurable_fst) (EuclideanSpace.proj i).measurable)
    (fun i ↦ by
      simpa [Function.comp_def] using hind.comp
        ((EuclideanSpace.proj i).measurable.comp measurable_snd) (EuclideanSpace.proj i).measurable)
/-- Expected dot-product formula `E[I_τ · R_τ]` (`appendix_proof.tex`, line 41) for
`ℱ 0`-measurable `(x₀, x₁)` without an extra independence hypothesis. -/
theorem integral_inner_stochasticInterpolant_interpolantDrift
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P) (α α' β β' γ γ' : ℝ → ℝ)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) (τ : ℝ≥0) :
    ∫ ω, ⟪stochasticInterpolant α β γ x₀ x₁ W τ ω, interpolantDrift α' β' γ' x₀ x₁ W τ ω⟫ ∂P =
      (∫ ω, (α' τ * α τ * ‖x₀ ω‖ ^ 2 + β' τ * β τ * ‖x₁ ω‖ ^ 2 +
          (β' τ * α τ + α' τ * β τ) * ⟪x₀ ω, x₁ ω⟫) ∂P) + γ' τ * γ τ * (τ : ℝ) * (d : ℝ) :=
  integral_inner_stochasticInterpolant_interpolantDrift_aux (fun i ↦ (hW i).toIsPreBrownianReal)
    α α' β β' γ γ' hx₀₂ hx₁₂ τ
    (fun i ↦ ((hW i).indepFun_eval_of_measurable_zero
      ((stronglyMeasurable_euclidean_iff.mp hx₀) i).measurable τ).symm)
    (fun i ↦ ((hW i).indepFun_eval_of_measurable_zero
      ((stronglyMeasurable_euclidean_iff.mp hx₁) i).measurable τ).symm)

/-- Closed-form expected kinetic energy curve `E[(1 / 2) ‖I_t‖₂²]`. -/
@[nolint defsWithUnderscore]
def expectedInterpolantEnergy (P : Measure Ω) (α β γ : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α t) ^ 2 * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + (1 / 2 : ℝ) * (β t) ^ 2 * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) +
    α t * β t * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) + ((d : ℝ) / 2) * t * (γ t) ^ 2
theorem expectedInterpolantEnergy_def (P : Measure Ω) (α β γ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) :
    expectedInterpolantEnergy P α β γ x₀ x₁ = fun t ↦ (1 / 2 : ℝ) * (α t) ^ 2 *
      (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + (1 / 2 : ℝ) * (β t) ^ 2 * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) +
      α t * β t * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) + ((d : ℝ) / 2) * t * (γ t) ^ 2 := by rfl
@[simp, grind =] theorem expectedInterpolantEnergy_apply (P : Measure Ω) (α β γ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    expectedInterpolantEnergy P α β γ x₀ x₁ t = (1 / 2 : ℝ) * (α t) ^ 2 * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) +
      (1 / 2 : ℝ) * (β t) ^ 2 * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) + α t * β t * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) +
      ((d : ℝ) / 2) * t * (γ t) ^ 2 := by rfl
/-- Closed-form expected interpolant energy `E[(1 / 2) ‖I_τ‖₂²]` at `τ : ℝ≥0`. -/
theorem integral_interpolantEnergy_stochasticInterpolant
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P) (α β γ : ℝ → ℝ)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) (τ : ℝ≥0) :
    ∫ ω, interpolantEnergy (stochasticInterpolant α β γ x₀ x₁ W τ ω) ∂P =
      (1 / 2 : ℝ) * (α τ) ^ 2 * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + (1 / 2 : ℝ) * (β τ) ^ 2 *
        (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) + α τ * β τ * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) +
        ((d : ℝ) / 2) * (τ : ℝ) * (γ τ) ^ 2 := by
  rw [show (fun ω ↦ interpolantEnergy (stochasticInterpolant α β γ x₀ x₁ W τ ω)) = fun ω ↦
        (1 / 2 : ℝ) * ⟪stochasticInterpolant α β γ x₀ x₁ W τ ω, interpolantDrift α β γ x₀ x₁ W τ ω⟫
      from funext fun _ ↦ by
        rw [interpolantEnergy_apply, ← real_inner_self_eq_norm_sq, stochasticInterpolant_def,
          interpolantDrift_def],
    integral_const_mul,
    integral_inner_stochasticInterpolant_interpolantDrift hW α α β β γ γ hx₀ hx₀₂ hx₁ hx₁₂ τ,
    integral_quadForm_eq hx₀₂ hx₁₂]; ring
/-- Identification of `expectedInterpolantEnergy` with `E[interpolantEnergy (I_{t.toNNReal})]`
for `0 ≤ t`. -/
theorem expectedInterpolantEnergy_eq_integral
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P) (α β γ : ℝ → ℝ)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) {t : ℝ} (ht : 0 ≤ t) :
    expectedInterpolantEnergy P α β γ x₀ x₁ t =
      ∫ ω, interpolantEnergy (stochasticInterpolant α β γ x₀ x₁ W t.toNNReal ω) ∂P := by
  rw [integral_interpolantEnergy_stochasticInterpolant hW α β γ hx₀ hx₀₂ hx₁ hx₁₂ t.toNNReal,
    Real.coe_toNNReal t ht, expectedInterpolantEnergy_apply]

private lemma integrable_energyRateKernel [IsFiniteMeasure P] (α α' β β' γ γ' : ℝ → ℝ) (t : ℝ)
    (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) :
    Integrable (fun ω ↦ energyRateKernel d α α' β β' γ γ' t (x₀ ω) (x₁ ω)) P := by
  simp only [energyRateKernel_apply]
  exact ((((hx₀₂.norm.integrable_sq.const_mul _).add (hx₁₂.norm.integrable_sq.const_mul _)).add
    ((integrable_inner_of_memLp_two hx₀₂ hx₁₂).const_mul _)).add (integrable_const _)).add
    (integrable_const _)
private lemma integral_energyRateKernel_eq [IsProbabilityMeasure P] (α α' β β' γ γ' : ℝ → ℝ)
    (t : ℝ) (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) :
    ∫ ω, energyRateKernel d α α' β β' γ γ' t (x₀ ω) (x₁ ω) ∂P =
      α' t * α t * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + β' t * β t * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) +
        (β' t * α t + α' t * β t) * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) +
        γ' t * γ t * t * (d : ℝ) + ((d : ℝ) / 2) * (γ t) ^ 2 := by
  have hQ : Integrable (fun ω ↦ α' t * α t * ‖x₀ ω‖ ^ 2 + β' t * β t * ‖x₁ ω‖ ^ 2 +
      (β' t * α t + α' t * β t) * ⟪x₀ ω, x₁ ω⟫) P :=
    ((hx₀₂.norm.integrable_sq.const_mul _).add (hx₁₂.norm.integrable_sq.const_mul _)).add
      ((integrable_inner_of_memLp_two hx₀₂ hx₁₂).const_mul _)
  rw [show (fun ω ↦ energyRateKernel d α α' β β' γ γ' t (x₀ ω) (x₁ ω)) = fun ω ↦
      (α' t * α t * ‖x₀ ω‖ ^ 2 + β' t * β t * ‖x₁ ω‖ ^ 2 +
        (β' t * α t + α' t * β t) * ⟪x₀ ω, x₁ ω⟫) +
        (γ' t * γ t * t * (d : ℝ) + ((d : ℝ) / 2) * (γ t) ^ 2) from funext fun _ ↦ by
        rw [energyRateKernel_apply]; ring,
    integral_add hQ (integrable_const _), integral_quadForm_eq hx₀₂ hx₁₂,
    integral_const, probReal_univ, one_smul, ← add_assoc]

/-- Theorem 3.1 Part 2, `HasDerivAt` form. -/
theorem hasDerivAt_expectedInterpolantEnergy [IsProbabilityMeasure P] {t : ℝ}
    (hα : HasDerivAt α (α' t) t) (hβ : HasDerivAt β (β' t) t) (hγ : HasDerivAt γ (γ' t) t)
    (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) :
    HasDerivAt (expectedInterpolantEnergy P α β γ x₀ x₁)
      (∫ ω, energyRateKernel d α α' β β' γ γ' t (x₀ ω) (x₁ ω) ∂P) t := by
  rw [expectedInterpolantEnergy_def, integral_energyRateKernel_eq α α' β β' γ γ' t hx₀₂ hx₁₂]
  exact ((((((hα.fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const _).add
    (((hβ.fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const _)).add ((hα.mul hβ).mul_const _)).add
    (((hasDerivAt_id t).const_mul ((d : ℝ) / 2)).mul (hγ.fun_pow 2))).congr_deriv
    (by dsimp only [id_eq]; ring)

/-- Theorem 3.1 Part 2, integral form derived via zero expectation of `itoIntegral` and Fubini. -/
theorem integral_interpolantEnergy_eq_add_intervalIntegral
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hcW : ∀ i : Fin d, ∀ ω, Continuous (fun t ↦ W i t ω)) (hsch : IsInterpolantSchedule α β γ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α') (hβ : ∀ s, HasDerivAt β (β' s) s)
    (hβ' : Continuous β') (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) (τ : ℝ≥0) :
    ∫ ω, interpolantEnergy (stochasticInterpolant α β γ x₀ x₁ W τ ω) ∂P =
      (∫ ω, interpolantEnergy (x₀ ω) ∂P) +
        ∫ s in (0 : ℝ)..τ, ∫ ω, energyRateKernel d α α' β β' γ γ' s (x₀ ω) (x₁ ω) ∂P := by
  cases d with
  | zero =>
    simp [show ∀ v : EuclideanSpace ℝ (Fin 0), ‖v‖ = 0 from fun v ↦ by
        rw [Subsingleton.elim v 0, norm_zero],
      show ∀ u v : EuclideanSpace ℝ (Fin 0), ⟪u, v⟫ = 0 from fun u _ ↦ by
        rw [Subsingleton.elim u 0, inner_zero_left]]
  | succ n =>
    have : IsProbabilityMeasure P := ((hW 0).hasLaw_eval 0).isProbabilityMeasure
    have hαc : Continuous α := continuous_iff_continuousAt.mpr fun s ↦ (hα s).continuousAt
    have hβc : Continuous β := continuous_iff_continuousAt.mpr fun s ↦ (hβ s).continuousAt
    have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
    let I := stochasticInterpolant α β γ x₀ x₁ W; let R := interpolantDrift α' β' γ' x₀ x₁ W
    let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ ⟪I s ω, R s ω⟫ + (((n + 1 : ℕ) : ℝ) / 2) * (γ s) ^ 2
    have htm : ∀ {H : ℝ≥0 → Ω → ℝ}, BrownianIntegrable ℱ P H →
        MemLp (Function.uncurry H) 2 ((timeMeasure τ).prod P) := fun hH ↦ by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp τ
    have hbi := fun i : Fin (n + 1) ↦ brownianIntegrable_mul_stochasticInterpolant_coord
      (hW i) (hcW i) hαc hβc hγc hx₀ hx₀₂ hx₁ hx₁₂
    have hD_prod : Integrable (Function.uncurry D) ((timeMeasure τ).prod P) := by
      have hdet : BrownianIntegrable ℱ P
          (fun (s : ℝ≥0) (_ : Ω) ↦ (((n + 1 : ℕ) : ℝ) / 2) * (γ s) ^ 2 * 1) :=
        brownianIntegrable_det_mul_aux (by fun_prop : Continuous fun x : ℝ ↦ _ * (γ x) ^ 2)
          ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩)
      rw [show Function.uncurry D = fun p : ℝ≥0 × Ω ↦ (∑ i : Fin (n + 1), (I p.1 p.2).ofLp i *
            (stochasticInterpolant α' β' γ' x₀ x₁ W p.1 p.2).ofLp i) +
            (((n + 1 : ℕ) : ℝ) / 2) * (γ p.1) ^ 2 * 1 from funext fun ⟨s, ω⟩ ↦ by
          simp only [Function.uncurry, D, I, R, mul_one, PiLp.inner_apply, interpolantDrift_def,
            stochasticInterpolant_def]
          exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        (htm (brownianIntegrable_stochasticInterpolant_coord (hW i) (hcW i) hαc hβc hγc
          hx₀ hx₀₂ hx₁ hx₁₂)).integrable_mul
          (htm (brownianIntegrable_stochasticInterpolant_coord (hW i) (hcW i) hα' hβ' hγ'
            hx₀ hx₀₂ hx₁ hx₁₂))).add ((htm hdet).integrable one_le_two)
    have hi_E0 : Integrable (fun ω ↦ interpolantEnergy (x₀ ω)) P :=
      hx₀₂.norm.integrable_sq.const_mul (1 / 2 : ℝ)
    have hi_D : Integrable (fun ω ↦ ∫ s, D s ω ∂(timeMeasure τ)) P := hD_prod.integral_prod_right
    have hi_E0D :
        Integrable (fun ω ↦ interpolantEnergy (x₀ ω) + ∫ s, D s ω ∂(timeMeasure τ)) P :=
      hi_E0.add hi_D
    have hi_M := fun i : Fin (n + 1) ↦
      ((hW i).memLp_itoIntegral (.of_forall (hcW i)) (hbi i) τ).integrable one_le_two
    have hi_sumM : Integrable (fun ω ↦ ∑ i : Fin (n + 1), (hW i).itoIntegral
        (fun s ω' ↦ γ s * (I s ω').ofLp i) τ ω) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ hi_M i
    rw [integral_congr_ae (interpolantEnergy_stochasticInterpolant_ae_eq hW hcW hsch
      hα hα' hβ hβ' hγ hγ' hx₀ hx₀₂ hx₁ hx₁₂ τ)]
    simp_rw [show nnvolume.restrict (Set.Ioc 0 τ) = timeMeasure τ by
      rw [timeMeasure_def, nnvolume_def]]
    change (∫ ω, (interpolantEnergy (x₀ ω) + ∫ s, D s ω ∂(timeMeasure τ)) + ∑ i : Fin (n + 1),
      (hW i).itoIntegral (fun s ω' ↦ γ s * (I s ω').ofLp i) τ ω ∂P) = _
    rw [integral_add hi_E0D hi_sumM, integral_add hi_E0 hi_D,
      integral_finsetSum Finset.univ (f := fun i ω ↦ (hW i).itoIntegral
        (fun s ω' ↦ γ s * (I s ω').ofLp i) τ ω) (fun i _ ↦ hi_M i),
      Finset.sum_eq_zero fun i _ ↦
        (hW i).integral_itoIntegral_eq_zero (.of_forall (hcW i)) (hbi i) τ, add_zero]
    congr 1
    rw [show (∫ ω, ∫ s, D s ω ∂(timeMeasure τ) ∂P) = ∫ s, ∫ ω, D s ω ∂P ∂(timeMeasure τ) from
      (integral_prod_symm (Function.uncurry D) hD_prod).symm.trans
        (integral_prod (Function.uncurry D) hD_prod)]
    have hslice : ∀ s : ℝ≥0, ∫ ω, D s ω ∂P =
        ∫ ω, energyRateKernel (n + 1) α α' β β' γ γ' s (x₀ ω) (x₁ ω) ∂P := fun s ↦ by
      have hWi := fun i ↦ (hW i).toIsPreBrownianReal
      have hi_in : Integrable (fun ω ↦ ⟪I s ω, R s ω⟫) P := (integrable_inner_of_memLp_two
        (((hx₀₂.const_smul (α s)).add (hx₁₂.const_smul (β s))).add
          ((memLp_euclideanWiener hWi s).const_smul (γ s)))
        (((hx₀₂.const_smul (α' s)).add (hx₁₂.const_smul (β' s))).add
          ((memLp_euclideanWiener hWi s).const_smul (γ' s)))).congr (.of_forall fun _ ↦ by
        simp only [I, R, Pi.add_apply, Pi.smul_apply, stochasticInterpolant_def,
          interpolantDrift_def])
      dsimp [D, I, R]; rw [integral_add hi_in (integrable_const _),
        integral_inner_stochasticInterpolant_interpolantDrift hW α α' β β' γ γ' hx₀ hx₀₂ hx₁ hx₁₂ s,
        integral_quadForm_eq hx₀₂ hx₁₂, integral_const, probReal_univ, one_smul,
        integral_energyRateKernel_eq α α' β β' γ γ' s hx₀₂ hx₁₂]
    simp_rw [hslice]
    rw [integral_timeMeasure_eq_setIntegral τ
      (fun s : ℝ≥0 ↦ ∫ ω, energyRateKernel (n + 1) α α' β β' γ γ' s (x₀ ω) (x₁ ω) ∂P),
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [Real.coe_toNNReal r hr.1.le],
      ← intervalIntegral.integral_of_le τ.coe_nonneg]

/-! ### 3. Energy Loss, Transport Cost, and Schedule Optimization Theory -/

/-- Literal signed energy-rate integral printed in Equation (14) (`sections/methodology.tex`,
lines 40–47). -/
@[nolint defsWithUnderscore]
def signedEnergyLoss (P : Measure Ω) (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ ω,
    (energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) - k τ (x₀ ω) (x₁ ω)) ∂P
theorem signedEnergyLoss_def (P : Measure Ω) (α α' β β' γ γ')
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (k) :
    signedEnergyLoss P α α' β β' γ γ' x₀ x₁ k = ∫ τ in (0 : ℝ)..1, ∫ ω,
      (energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) - k τ (x₀ ω) (x₁ ω)) ∂P := by rfl
/-- Squared expected energy-rate discrepancy loss `∫_0^1 (E[H_τ - k_τ])² dτ` (repaired form of
Equation (14), `sections/methodology.tex`, lines 40–52). -/
@[nolint defsWithUnderscore]
def energyConsistencyLoss (P : Measure Ω) (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1,
    (∫ ω, (energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) - k τ (x₀ ω) (x₁ ω)) ∂P) ^ 2
theorem energyConsistencyLoss_def (P : Measure Ω) (α α' β β' γ γ')
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (k) :
    energyConsistencyLoss P α α' β β' γ γ' x₀ x₁ k = ∫ τ in (0 : ℝ)..1,
      (∫ ω, (energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) - k τ (x₀ ω) (x₁ ω)) ∂P) ^ 2 := by
  rfl
/-- Empirical signed Monte Carlo sum printed in Equation (14) (`sections/methodology.tex`,
line 49). -/
@[nolint defsWithUnderscore]
def empiricalSignedEnergyLoss {Nτ Ns : ℕ} (α α' β β' γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / ((Nτ : ℝ) * (Ns : ℝ))) * ∑ i : Fin Nτ, ∑ j : Fin Ns,
    (energyRateKernel d α α' β β' γ γ' (τs i) (x₀s j) (x₁s j) - k (τs i) (x₀s j) (x₁s j))
theorem empiricalSignedEnergyLoss_def {Nτ Ns : ℕ} (α α' β β' γ γ') (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (k) :
    empiricalSignedEnergyLoss α α' β β' γ γ' τs x₀s x₁s k = (1 / ((Nτ : ℝ) * (Ns : ℝ))) *
      ∑ i : Fin Nτ, ∑ j : Fin Ns, (energyRateKernel d α α' β β' γ γ' (τs i) (x₀s j) (x₁s j) -
        k (τs i) (x₀s j) (x₁s j)) := by rfl
/-- Empirical squared ensemble-rate energy-consistency loss over `Nτ` times and `Ns` pairs. -/
@[nolint defsWithUnderscore]
def empiricalEnergyConsistencyLoss {Nτ Ns : ℕ} (α α' β β' γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / (Nτ : ℝ)) * ∑ i : Fin Nτ, ((1 / (Ns : ℝ)) * ∑ j : Fin Ns,
    (energyRateKernel d α α' β β' γ γ' (τs i) (x₀s j) (x₁s j) - k (τs i) (x₀s j) (x₁s j))) ^ 2
theorem empiricalEnergyConsistencyLoss_def {Nτ Ns : ℕ} (α α' β β' γ γ') (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (k) :
    empiricalEnergyConsistencyLoss α α' β β' γ γ' τs x₀s x₁s k = (1 / (Nτ : ℝ)) * ∑ i : Fin Nτ,
      ((1 / (Ns : ℝ)) * ∑ j : Fin Ns, (energyRateKernel d α α' β β' γ γ' (τs i) (x₀s j) (x₁s j) -
        k (τs i) (x₀s j) (x₁s j))) ^ 2 := by rfl
theorem empiricalEnergyConsistencyLoss_nonneg {Nτ Ns : ℕ} (α α' β β' γ γ') (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (k) :
    0 ≤ empiricalEnergyConsistencyLoss α α' β β' γ γ' τs x₀s x₁s k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
private lemma continuous_integral_energyRateKernel [IsProbabilityMeasure P] (hα : Continuous α)
    (hα' : Continuous α') (hβ : Continuous β) (hβ' : Continuous β') (hγ : Continuous γ)
    (hγ' : Continuous γ') (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) :
    Continuous (fun τ : ℝ ↦ ∫ ω, energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) ∂P) := by
  rw [show (fun τ : ℝ ↦ ∫ ω, energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) ∂P) =
      fun τ ↦ α' τ * α τ * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + β' τ * β τ * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) +
        (β' τ * α τ + α' τ * β τ) * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) +
        γ' τ * γ τ * τ * (d : ℝ) + ((d : ℝ) / 2) * (γ τ) ^ 2 from
      funext fun τ ↦ integral_energyRateKernel_eq α α' β β' γ γ' τ hx₀₂ hx₁₂]; fun_prop

/-- Telescoping of `signedEnergyLoss` (Equation (14)) across all `C¹` boundary schedules. -/
theorem signedEnergyLoss_eq_endpoint_diff [IsProbabilityMeasure P]
    (hsch : IsInterpolantSchedule α β γ) (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β') (hγ : ∀ s, HasDerivAt γ (γ' s) s)
    (hγ' : Continuous γ') (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P)
    {k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_int : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω ↦ k τ (x₀ ω) (x₁ ω)) P)
    (hk_ivl : IntervalIntegrable (fun τ ↦ ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P) volume 0 1) :
    signedEnergyLoss P α α' β β' γ γ' x₀ x₁ k = (∫ ω, interpolantEnergy (x₁ ω) ∂P) -
      (∫ ω, interpolantEnergy (x₀ ω) ∂P) - ∫ τ in (0 : ℝ)..1, ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P := by
  have hH_c := continuous_integral_energyRateKernel
    (continuous_iff_continuousAt.mpr fun s ↦ (hα s).continuousAt) hα'
    (continuous_iff_continuousAt.mpr fun s ↦ (hβ s).continuousAt) hβ'
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt) hγ' hx₀₂ hx₁₂
  rw [signedEnergyLoss_def, intervalIntegral.integral_congr (g := fun τ ↦
      (∫ ω, energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) ∂P) - ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P)
      (fun τ hτ ↦ by
        rw [uIcc_of_le zero_le_one] at hτ
        exact integral_sub (integrable_energyRateKernel α α' β β' γ γ' τ hx₀₂ hx₁₂) (hk_int τ hτ)),
    intervalIntegral.integral_sub (hH_c.intervalIntegrable 0 1) hk_ivl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_expectedInterpolantEnergy (hα t) (hβ t) (hγ t) hx₀₂ hx₁₂)
      (hH_c.intervalIntegrable 0 1)]
  rcases isInterpolantSchedule_iff.mp hsch with ⟨hα0, hβ1, hα1, hβ0, hγ1⟩
  simp [expectedInterpolantEnergy_apply, hα0, hβ1, hα1, hβ0, hγ1, interpolantEnergy_apply,
    integral_const_mul]
/-- Fourier `signedEnergyLoss` depends only on endpoint energy difference, independent of
`(Nα, cα, Nβ, cβ)`. -/
theorem signedEnergyLoss_fourier_indep_coeffs [IsProbabilityMeasure P]
    {Nα₁ Nβ₁ Nα₂ Nβ₂ : ℕ} (cα₁ : Fin Nα₁ → ℝ) (cβ₁ : Fin Nβ₁ → ℝ) (cα₂ : Fin Nα₂ → ℝ)
    (cβ₂ : Fin Nβ₂ → ℝ) (hγ1 : γ 1 = 0) (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P)
    {k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_int : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω ↦ k τ (x₀ ω) (x₁ ω)) P)
    (hk_ivl : IntervalIntegrable (fun τ ↦ ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P) volume 0 1) :
    signedEnergyLoss P (fourierAlpha Nα₁ cα₁) (fourierAlphaDeriv Nα₁ cα₁)
        (fourierBeta Nβ₁ cβ₁) (fourierBetaDeriv Nβ₁ cβ₁) γ γ' x₀ x₁ k =
      signedEnergyLoss P (fourierAlpha Nα₂ cα₂) (fourierAlphaDeriv Nα₂ cα₂)
        (fourierBeta Nβ₂ cβ₂) (fourierBetaDeriv Nβ₂ cβ₂) γ γ' x₀ x₁ k := by
  rw [signedEnergyLoss_eq_endpoint_diff (isInterpolantSchedule_fourier Nα₁ Nβ₁ cα₁ cβ₁ hγ1)
      (hasDerivAt_fourierAlpha Nα₁ cα₁) (continuous_fourierAlphaDeriv Nα₁ cα₁)
      (hasDerivAt_fourierBeta Nβ₁ cβ₁) (continuous_fourierBetaDeriv Nβ₁ cβ₁)
      hγ hγ' hx₀₂ hx₁₂ hk_int hk_ivl,
    signedEnergyLoss_eq_endpoint_diff (isInterpolantSchedule_fourier Nα₂ Nβ₂ cα₂ cβ₂ hγ1)
      (hasDerivAt_fourierAlpha Nα₂ cα₂) (continuous_fourierAlphaDeriv Nα₂ cα₂)
      (hasDerivAt_fourierBeta Nβ₂ cβ₂) (continuous_fourierBetaDeriv Nβ₂ cβ₂)
      hγ hγ' hx₀₂ hx₁₂ hk_int hk_ivl]
theorem energyConsistencyLoss_nonneg (P : Measure Ω) (α α' β β' γ γ')
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (k) :
    0 ≤ energyConsistencyLoss P α α' β β' γ γ' x₀ x₁ k :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
/-- `energyConsistencyLoss = 0` iff expected rate matches `E[k_τ]` pointwise on `[0, 1]`. -/
theorem energyConsistencyLoss_eq_zero_iff [IsProbabilityMeasure P] (hα : Continuous α)
    (hα' : Continuous α') (hβ : Continuous β) (hβ' : Continuous β') (hγ : Continuous γ)
    (hγ' : Continuous γ') (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P)
    {k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_int : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω ↦ k τ (x₀ ω) (x₁ ω)) P)
    (hk_cont : ContinuousOn (fun τ ↦ ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P) (Set.Icc 0 1)) :
    energyConsistencyLoss P α α' β β' γ γ' x₀ x₁ k = 0 ↔ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, (energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) - k τ (x₀ ω) (x₁ ω)) ∂P = 0 := by
  let g : ℝ → ℝ := fun τ ↦
    ∫ ω, (energyRateKernel d α α' β β' γ γ' τ (x₀ ω) (x₁ ω) - k τ (x₀ ω) (x₁ ω)) ∂P
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_integral_energyRateKernel hα hα' hβ hβ' hγ hγ' hx₀₂
      hx₁₂).continuousOn.sub hk_cont).congr fun τ hτ ↦
        integral_sub (integrable_energyRateKernel α α' β β' γ γ' τ hx₀₂ hx₁₂) (hk_int τ hτ)
  refine ⟨fun h0 τ hτ ↦ ?_, fun hall ↦ ?_⟩
  · rw [energyConsistencyLoss_def] at h0
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun s ↦ sq_nonneg (g s))
      ((hg_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)).mp h0
    rw [Set.Ioc_eq_empty (not_lt.mpr zero_le_one), Set.union_empty,
      Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
    exact volume.eqOn_Icc_of_ae_eq zero_ne_one
      (hae.mono fun _ hs ↦ sq_eq_zero_iff.mp hs) hg_cont continuousOn_const hτ
  · rw [energyConsistencyLoss_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun τ hτ ↦ by rw [uIcc_of_le zero_le_one] at hτ; rw [hall τ hτ, zero_pow two_ne_zero]),
      intervalIntegral.integral_zero]
/-- Exact energy conservation of `(cos(πτ/2), sin(πτ/2), 0)` for uncorrelated stationary
endpoints. -/
theorem energyConsistencyLoss_fourier_zero_eq_zero [IsProbabilityMeasure P]
    (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P)
    (hstat : ∫ ω, ‖x₀ ω‖ ^ 2 ∂P = ∫ ω, ‖x₁ ω‖ ^ 2 ∂P) (horth : ∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P = 0) :
    (∀ τ : ℝ, ∫ ω, energyRateKernel d (fourierAlpha 0 Fin.elim0) (fourierAlphaDeriv 0 Fin.elim0)
        (fourierBeta 0 Fin.elim0) (fourierBetaDeriv 0 Fin.elim0) 0 0 τ (x₀ ω) (x₁ ω) ∂P = 0) ∧
      energyConsistencyLoss P (fourierAlpha 0 Fin.elim0) (fourierAlphaDeriv 0 Fin.elim0)
        (fourierBeta 0 Fin.elim0) (fourierBetaDeriv 0 Fin.elim0) 0 0 x₀ x₁ 0 = 0 := by
  have hrate : ∀ τ : ℝ, ∫ ω, energyRateKernel d (fourierAlpha 0 Fin.elim0)
      (fourierAlphaDeriv 0 Fin.elim0) (fourierBeta 0 Fin.elim0) (fourierBetaDeriv 0 Fin.elim0)
      0 0 τ (x₀ ω) (x₁ ω) ∂P = 0 := fun τ ↦ by
    rw [integral_energyRateKernel_eq _ _ _ _ _ _ τ hx₀₂ hx₁₂, fourierAlpha_def,
      fourierAlphaDeriv_def, fourierBeta_def, fourierBetaDeriv_def, hstat, horth]; simp; ring
  exact ⟨hrate, by
    rw [energyConsistencyLoss_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun τ _ ↦ by simp only [Pi.zero_apply, sub_zero]; rw [hrate τ, zero_pow two_ne_zero]),
      intervalIntegral.integral_zero]⟩

/-- Continuous-time Benamou–Brenier transport cost. -/
@[nolint defsWithUnderscore]
def transportCost (P : Measure Ω) (α' β' γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ ω, ‖interpolantDrift α' β' γ' x₀ x₁ W τ.toNNReal ω‖ ^ 2 ∂P
theorem transportCost_def (P : Measure Ω) (α' β' γ') (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W) :
    transportCost P α' β' γ' x₀ x₁ W =
      ∫ τ in (0 : ℝ)..1, ∫ ω, ‖interpolantDrift α' β' γ' x₀ x₁ W τ.toNNReal ω‖ ^ 2 ∂P := by rfl
theorem transportCost_nonneg (P : Measure Ω) (α' β' γ') (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W) :
    0 ≤ transportCost P α' β' γ' x₀ x₁ W :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
/-- Empirical Monte Carlo transport loss (`sections/methodology.tex`, Equation (18), line 87). -/
@[nolint defsWithUnderscore]
def empiricalTransportLoss {Nτ Ns : ℕ} (α' β' γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((Nτ : ℝ) * (Ns : ℝ))) * ∑ i : Fin Nτ, ∑ j : Fin Ns,
    ‖α' (τs i) • x₀s j + β' (τs i) • x₁s j + γ' (τs i) • ws i‖ ^ 2
theorem empiricalTransportLoss_def {Nτ Ns : ℕ} (α' β' γ') (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws) :
    empiricalTransportLoss α' β' γ' τs x₀s x₁s ws = (1 / ((Nτ : ℝ) * (Ns : ℝ))) *
      ∑ i : Fin Nτ, ∑ j : Fin Ns, ‖α' (τs i) • x₀s j + β' (τs i) • x₁s j + γ' (τs i) • ws i‖ ^ 2 :=
  by rfl
theorem empiricalTransportLoss_nonneg {Nτ Ns : ℕ} (α' β' γ') (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws) :
    0 ≤ empiricalTransportLoss α' β' γ' τs x₀s x₁s ws :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Literal combined interpolant loss `signedEnergyLoss + transportCost` from Equations (14)
and (17) (`sections/methodology.tex`, lines 40–50, 78). -/
@[nolint defsWithUnderscore]
def literalInterpolantLoss (P : Measure Ω) (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  signedEnergyLoss P α α' β β' γ γ' x₀ x₁ k + transportCost P α' β' γ' x₀ x₁ W
theorem literalInterpolantLoss_def (P : Measure Ω) (α α' β β' γ γ')
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W k) :
    literalInterpolantLoss P α α' β β' γ γ' x₀ x₁ W k =
      signedEnergyLoss P α α' β β' γ γ' x₀ x₁ k + transportCost P α' β' γ' x₀ x₁ W := by rfl
/-- Empirical literal combined loss `empiricalSignedEnergyLoss + empiricalTransportLoss`. -/
@[nolint defsWithUnderscore]
def empiricalLiteralInterpolantLoss {Nτ Ns : ℕ} (α α' β β' γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  empiricalSignedEnergyLoss α α' β β' γ γ' τs x₀s x₁s k +
    empiricalTransportLoss α' β' γ' τs x₀s x₁s ws
theorem empiricalLiteralInterpolantLoss_def {Nτ Ns : ℕ} (α α' β β' γ γ' : ℝ → ℝ)
    (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalLiteralInterpolantLoss α α' β β' γ γ' τs x₀s x₁s ws k =
      empiricalSignedEnergyLoss α α' β β' γ γ' τs x₀s x₁s k +
        empiricalTransportLoss α' β' γ' τs x₀s x₁s ws := by rfl
/-- Repaired combined interpolant pretraining loss `energyConsistencyLoss + transportCost`
(`sections/methodology.tex`, Equation (17), line 78). -/
@[nolint defsWithUnderscore]
def interpolantLoss (P : Measure Ω) (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  energyConsistencyLoss P α α' β β' γ γ' x₀ x₁ k + transportCost P α' β' γ' x₀ x₁ W
theorem interpolantLoss_def (P : Measure Ω) (α α' β β' γ γ')
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W k) :
    interpolantLoss P α α' β β' γ γ' x₀ x₁ W k =
      energyConsistencyLoss P α α' β β' γ γ' x₀ x₁ k + transportCost P α' β' γ' x₀ x₁ W := by rfl
theorem interpolantLoss_nonneg (P : Measure Ω) (α α' β β' γ γ')
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W k) :
    0 ≤ interpolantLoss P α α' β β' γ γ' x₀ x₁ W k :=
  add_nonneg (energyConsistencyLoss_nonneg _ _ _ _ _ _ _ _ _ _) (transportCost_nonneg _ _ _ _ _ _ _)
/-- Empirical combined interpolant loss `empiricalEnergyConsistencyLoss + empiricalTransportLoss`
(Equation (17) and Algorithm 2, `sections/methodology.tex`, lines 78, 92–104). -/
@[nolint defsWithUnderscore]
def empiricalInterpolantLoss {Nτ Ns : ℕ} (α α' β β' γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  empiricalEnergyConsistencyLoss α α' β β' γ γ' τs x₀s x₁s k +
    empiricalTransportLoss α' β' γ' τs x₀s x₁s ws
theorem empiricalInterpolantLoss_def {Nτ Ns : ℕ} (α α' β β' γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalInterpolantLoss α α' β β' γ γ' τs x₀s x₁s ws k =
      empiricalEnergyConsistencyLoss α α' β β' γ γ' τs x₀s x₁s k +
        empiricalTransportLoss α' β' γ' τs x₀s x₁s ws := by rfl
theorem empiricalInterpolantLoss_nonneg {Nτ Ns : ℕ} (α α' β β' γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ empiricalInterpolantLoss α α' β β' γ γ' τs x₀s x₁s ws k :=
  add_nonneg (empiricalEnergyConsistencyLoss_nonneg _ _ _ _ _ _ _ _ _ _)
    (empiricalTransportLoss_nonneg _ _ _ _ _ _ _)
/-- Empirical interpolant objective viewed as a function of Fourier parameters `(cα, cβ)`. -/
@[nolint defsWithUnderscore]
def empiricalInterpolantObjective {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) : ℝ :=
  empiricalInterpolantLoss (fourierAlpha Nα p.1) (fourierAlphaDeriv Nα p.1)
    (fourierBeta Nβ p.2) (fourierBetaDeriv Nβ p.2) γ γ' τs x₀s x₁s ws k
theorem empiricalInterpolantObjective_def {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ)
    (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) :
    empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k p =
      empiricalInterpolantLoss (fourierAlpha Nα p.1) (fourierAlphaDeriv Nα p.1)
        (fourierBeta Nβ p.2) (fourierBetaDeriv Nβ p.2) γ γ' τs x₀s x₁s ws k := by rfl
/-- Epoch loop of Algorithm 2 (`sections/methodology.tex`, lines 92–104): passes the parameter
pair `(cα, cβ)` and the full loss objective `empiricalInterpolantObjective` (supporting gradient,
Newton, and line-search optimizers as in `sections/implementation.tex`, line 36) to `optimizer`. -/
@[nolint defsWithUnderscore]
def interpolantOptimizationLoop {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (optimizer : (Fin Nα → ℝ) × (Fin Nβ → ℝ) → (((Fin Nα → ℝ) × (Fin Nβ → ℝ)) → ℝ) →
      (Fin Nα → ℝ) × (Fin Nβ → ℝ))
    (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) : ℕ → (Fin Nα → ℝ) × (Fin Nβ → ℝ)
  | 0 => init
  | e + 1 =>
    let prev := interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init e
    optimizer prev (empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k)
theorem interpolantOptimizationLoop_def {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (optimizer : (Fin Nα → ℝ) × (Fin Nβ → ℝ) → (((Fin Nα → ℝ) × (Fin Nβ → ℝ)) → ℝ) →
      (Fin Nα → ℝ) × (Fin Nβ → ℝ))
    (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) :
    interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init 0 = init ∧
      ∀ e : ℕ, interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init (e + 1) =
        let prev := interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init e
        optimizer prev (empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k) :=
  ⟨by rfl, fun _ ↦ by rfl⟩
@[simp, grind =] theorem interpolantOptimizationLoop_zero {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ)
    (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (optimizer : (Fin Nα → ℝ) × (Fin Nβ → ℝ) → (((Fin Nα → ℝ) × (Fin Nβ → ℝ)) → ℝ) →
      (Fin Nα → ℝ) × (Fin Nβ → ℝ))
    (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) :
    interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init 0 = init := by rfl
@[simp, grind =] theorem interpolantOptimizationLoop_succ {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ)
    (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (optimizer : (Fin Nα → ℝ) × (Fin Nβ → ℝ) → (((Fin Nα → ℝ) × (Fin Nβ → ℝ)) → ℝ) →
      (Fin Nα → ℝ) × (Fin Nβ → ℝ))
    (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) (e : ℕ) :
    interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init (e + 1) =
      let prev := interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init e
      optimizer prev (empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k) := by rfl
/-- Every epoch output of `interpolantOptimizationLoop` satisfies `IsInterpolantSchedule` whenever
`γ 1 = 0`. -/
theorem isInterpolantSchedule_interpolantOptimizationLoop {Nτ Ns : ℕ} (Nα Nβ : ℕ)
    {γ γ' : ℝ → ℝ} (hγ : γ 1 = 0) (τs : Fin Nτ → ℝ)
    (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d)) (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (optimizer : (Fin Nα → ℝ) × (Fin Nβ → ℝ) → (((Fin Nα → ℝ) × (Fin Nβ → ℝ)) → ℝ) →
      (Fin Nα → ℝ) × (Fin Nβ → ℝ))
    (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) (epochs : ℕ) :
    let out := interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k optimizer init epochs
    IsInterpolantSchedule (fourierAlpha Nα out.1) (fourierBeta Nβ out.2) γ :=
  isInterpolantSchedule_fourier Nα Nβ _ _ hγ
/-- Closed-form second moment `E[‖R_τ‖₂²]` of the interpolant drift. -/
theorem integral_norm_sq_interpolantDrift (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (α' β' γ' : ℝ → ℝ) (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) (τ : ℝ≥0) :
    ∫ ω, ‖interpolantDrift α' β' γ' x₀ x₁ W τ ω‖ ^ 2 ∂P =
      (α' τ) ^ 2 * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + (β' τ) ^ 2 * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) +
        2 * α' τ * β' τ * (∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P) + (γ' τ) ^ 2 * (τ : ℝ) * (d : ℝ) := by
  rw [show (fun ω ↦ ‖interpolantDrift α' β' γ' x₀ x₁ W τ ω‖ ^ 2) = fun ω ↦
        ⟪stochasticInterpolant α' β' γ' x₀ x₁ W τ ω, interpolantDrift α' β' γ' x₀ x₁ W τ ω⟫ from
      funext fun _ ↦ by rw [← real_inner_self_eq_norm_sq, stochasticInterpolant_def,
        interpolantDrift_def],
    integral_inner_stochasticInterpolant_interpolantDrift hW α' α' β' β' γ' γ' hx₀ hx₀₂ hx₁ hx₁₂ τ,
    integral_quadForm_eq hx₀₂ hx₁₂]; ring
private lemma ivl_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ τ in (0 : ℝ)..1, (f τ + g τ) = (∫ τ in (0 : ℝ)..1, f τ) + ∫ τ in (0 : ℝ)..1, g τ :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
private lemma integral_norm_linComb_sq (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) (a b : ℝ) :
    ∫ ω, ‖a • x₀ ω + b • x₁ ω‖ ^ 2 ∂P = a ^ 2 * (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) +
      b ^ 2 * (∫ ω, ‖x₁ ω‖ ^ 2 ∂P) + 2 * a * b * ∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P := by
  rw [show (fun ω ↦ ‖a • x₀ ω + b • x₁ ω‖ ^ 2) = fun ω ↦ a ^ 2 * ‖x₀ ω‖ ^ 2 + b ^ 2 * ‖x₁ ω‖ ^ 2 +
      (2 * a * b) * ⟪x₀ ω, x₁ ω⟫ from funext fun ω ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring,
    integral_quadForm_eq hx₀₂ hx₁₂]
/-- Decomposition of `transportCost` into linear endpoint cost plus squared excess drift. -/
theorem transportCost_eq_linear_add_excess (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hsch : IsInterpolantSchedule α β γ) (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β') (hγ' : Continuous γ')
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) :
    transportCost P α' β' γ' x₀ x₁ W =
      (∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂P) + (d : ℝ) * (∫ τ in (0 : ℝ)..1, τ * (γ' τ) ^ 2) +
        ∫ τ in (0 : ℝ)..1, ∫ ω, ‖(α' τ + 1) • x₀ ω + (β' τ - 1) • x₁ ω‖ ^ 2 ∂P := by
  rcases isInterpolantSchedule_iff.mp hsch with ⟨hα0, hβ1, hα1, hβ0, _⟩
  let E0 := ∫ ω, ‖x₀ ω‖ ^ 2 ∂P; let E1 := ∫ ω, ‖x₁ ω‖ ^ 2 ∂P; let E01 := ∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P
  have hdiff : ∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂P = E0 + E1 - 2 * E01 := by
    rw [show (fun ω ↦ ‖x₁ ω - x₀ ω‖ ^ 2) = fun ω ↦ ‖(-1 : ℝ) • x₀ ω + (1 : ℝ) • x₁ ω‖ ^ 2 from
      funext fun ω ↦ by rw [neg_one_smul, one_smul, neg_add_eq_sub],
      integral_norm_linComb_sq hx₀₂ hx₁₂]; ring
  let fM : ℝ → ℝ := fun τ ↦ (E0 + E1 - 2 * E01) + (d : ℝ) * (τ * (γ' τ) ^ 2) +
    ((α' τ + 1) ^ 2 * E0 + (β' τ - 1) ^ 2 * E1 + 2 * (α' τ + 1) * (β' τ - 1) * E01)
  let fL : ℝ → ℝ := fun τ ↦ (-2 * E0 + 2 * E01) * (α' τ + 1) + (2 * E1 - 2 * E01) * (β' τ - 1)
  have hfL0 : ∫ τ in (0 : ℝ)..1, fL τ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ (-2 * E0 + 2 * E01) * (α τ + τ) + (2 * E1 - 2 * E01) * (β τ - τ))
      (fun s _ ↦ ((((hα s).add (hasDerivAt_id s)).const_mul _).add
        (((hβ s).sub (hasDerivAt_id s)).const_mul _)).congr_deriv (by ring))
      ((by dsimp [fL]; fun_prop : Continuous fL).intervalIntegrable 0 1), hα0, hα1, hβ0, hβ1]; ring
  rw [transportCost_def, intervalIntegral.integral_congr (g := fun τ ↦ fM τ + fL τ) (fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      rw [integral_norm_sq_interpolantDrift hW α' β' γ' hx₀ hx₀₂ hx₁ hx₁₂ τ.toNNReal,
        Real.coe_toNNReal τ hτ.1]; dsimp [fM, fL, E0, E1, E01]; ring),
    ivl_add (by dsimp [fM]; fun_prop) (by dsimp [fL]; fun_prop), hfL0, add_zero]
  dsimp [fM]
  rw [ivl_add (by fun_prop) (by fun_prop), ivl_add (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, one_smul, hdiff]
  congr 1
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [integral_norm_linComb_sq hx₀₂ hx₁₂]
/-- Benamou–Brenier optimality of linear schedules over all `C¹` `IsInterpolantSchedule`s. -/
theorem transportCost_ge_linear (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hsch : IsInterpolantSchedule α β γ) (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β') (hγ' : Continuous γ')
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) :
    (∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂P) + (d : ℝ) * (∫ τ in (0 : ℝ)..1, τ * (γ' τ) ^ 2) ≤
      transportCost P α' β' γ' x₀ x₁ W := by
  rw [transportCost_eq_linear_add_excess hW hsch hα hα' hβ hβ' hγ' hx₀ hx₀₂ hx₁ hx₁₂]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
/-- Exact transport cost attained by the linear schedule `α τ = 1 - τ`, `β τ = τ`. -/
theorem transportCost_linear_eq (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hγ' : Continuous γ') (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) :
    transportCost P (fun _ ↦ -1) (fun _ ↦ 1) γ' x₀ x₁ W =
      (∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂P) + (d : ℝ) * ∫ τ in (0 : ℝ)..1, τ * (γ' τ) ^ 2 := by
  have hsch : IsInterpolantSchedule (fun τ ↦ 1 - τ) id (fun _ ↦ 0) :=
    isInterpolantSchedule_iff.mpr ⟨by simp, by simp, by simp, by simp, rfl⟩
  have hα : ∀ s : ℝ, HasDerivAt (fun τ ↦ 1 - τ) (-1) s := fun s ↦
    ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
  rw [transportCost_eq_linear_add_excess hW hsch hα continuous_const hasDerivAt_id
    continuous_const hγ' hx₀ hx₀₂ hx₁ hx₁₂]; simp

/-- Literal `L_interpolant` (Equations (14) and (17)) decomposes into a schedule-independent
endpoint difference plus `transportCost`. -/
theorem literalInterpolantLoss_eq_endpoint_diff_add_transportCost [IsProbabilityMeasure P]
    (hsch : IsInterpolantSchedule α β γ) (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β') (hγ : ∀ s, HasDerivAt γ (γ' s) s)
    (hγ' : Continuous γ') (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P)
    {k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_int : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω ↦ k τ (x₀ ω) (x₁ ω)) P)
    (hk_ivl : IntervalIntegrable (fun τ ↦ ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P) volume 0 1)
    (W : Fin d → ℝ≥0 → Ω → ℝ) :
    literalInterpolantLoss P α α' β β' γ γ' x₀ x₁ W k =
      ((∫ ω, interpolantEnergy (x₁ ω) ∂P) - (∫ ω, interpolantEnergy (x₀ ω) ∂P) -
          ∫ τ in (0 : ℝ)..1, ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P) + transportCost P α' β' γ' x₀ x₁ W := by
  rw [literalInterpolantLoss_def, signedEnergyLoss_eq_endpoint_diff hsch hα hα' hβ hβ' hγ hγ'
    hx₀₂ hx₁₂ hk_int hk_ivl]

/-- Because `signedEnergyLoss` telescopes, `literalInterpolantLoss` is globally minimized by the
linear schedule `(1 - τ, τ)`. -/
theorem literalInterpolantLoss_ge_linear [IsProbabilityMeasure P]
    (hW : ∀ i : Fin d, IsFilteredPreBrownianReal ℱ (W i) P)
    (hsch : IsInterpolantSchedule α β γ) (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β') (hγ : ∀ s, HasDerivAt γ (γ' s) s)
    (hγ' : Continuous γ') (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P)
    {k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_int : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω ↦ k τ (x₀ ω) (x₁ ω)) P)
    (hk_ivl : IntervalIntegrable (fun τ ↦ ∫ ω, k τ (x₀ ω) (x₁ ω) ∂P) volume 0 1) :
    literalInterpolantLoss P (fun τ ↦ 1 - τ) (fun _ ↦ -1) id (fun _ ↦ 1) γ γ' x₀ x₁ W k ≤
      literalInterpolantLoss P α α' β β' γ γ' x₀ x₁ W k := by
  have hschLin : IsInterpolantSchedule (fun τ ↦ 1 - τ) id γ :=
    isInterpolantSchedule_iff.mpr
      ⟨by simp, by simp, by simp, by simp, (isInterpolantSchedule_iff.mp hsch).2.2.2.2⟩
  have hαLin : ∀ s : ℝ, HasDerivAt (fun τ ↦ 1 - τ) (-1) s := fun s ↦
    ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
  rw [literalInterpolantLoss_eq_endpoint_diff_add_transportCost hschLin hαLin continuous_const
      hasDerivAt_id continuous_const hγ hγ' hx₀₂ hx₁₂ hk_int hk_ivl,
    literalInterpolantLoss_eq_endpoint_diff_add_transportCost hsch hα hα' hβ hβ' hγ hγ'
      hx₀₂ hx₁₂ hk_int hk_ivl,
    transportCost_linear_eq hW hγ' hx₀ hx₀₂ hx₁ hx₁₂]
  linarith [transportCost_ge_linear hW hsch hα hα' hβ hβ' hγ' hx₀ hx₀₂ hx₁ hx₁₂]

/-- The linear minimizer `(1 - τ, τ)` of `literalInterpolantLoss` fails energy conservation on
uncorrelated stationary `L²` endpoints (`E[E(I_{1/2})] = (1/2) E[E(I_0)]`). -/
theorem linear_schedule_fails_energy_conservation [IsProbabilityMeasure P]
    (hx₀₂ : MemLp x₀ 2 P) (hx₁₂ : MemLp x₁ 2 P) (hpos : 0 < ∫ ω, ‖x₀ ω‖ ^ 2 ∂P)
    (hstat : ∫ ω, ‖x₀ ω‖ ^ 2 ∂P = ∫ ω, ‖x₁ ω‖ ^ 2 ∂P) (horth : ∫ ω, ⟪x₀ ω, x₁ ω⟫ ∂P = 0) :
    expectedInterpolantEnergy P (fun τ ↦ 1 - τ) id 0 x₀ x₁ (1 / 2) =
        (1 / 2 : ℝ) * expectedInterpolantEnergy P (fun τ ↦ 1 - τ) id 0 x₀ x₁ 0 ∧
      expectedInterpolantEnergy P (fun τ ↦ 1 - τ) id 0 x₀ x₁ (1 / 2) <
        expectedInterpolantEnergy P (fun τ ↦ 1 - τ) id 0 x₀ x₁ 0 ∧
      0 < energyConsistencyLoss P (fun τ ↦ 1 - τ) (fun _ ↦ -1) id (fun _ ↦ 1) 0 0 x₀ x₁ 0 := by
  have h0 : expectedInterpolantEnergy P (fun τ ↦ 1 - τ) id 0 x₀ x₁ 0 =
      (1 / 2 : ℝ) * ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := by simp [expectedInterpolantEnergy_apply]
  have hmid : expectedInterpolantEnergy P (fun τ ↦ 1 - τ) id 0 x₀ x₁ (1 / 2) =
      (1 / 4 : ℝ) * ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := by
    simp only [expectedInterpolantEnergy_apply, id_eq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, horth, hstat]
    ring
  refine ⟨by rw [h0, hmid]; ring, by rw [h0, hmid]; linarith, ?_⟩
  refine lt_of_le_of_ne (energyConsistencyLoss_nonneg _ _ _ _ _ _ _ _ _ _) (Ne.symm fun hc ↦ ?_)
  have hat0 := (energyConsistencyLoss_eq_zero_iff
    ((continuous_const.sub continuous_id)) continuous_const continuous_id continuous_const
    continuous_const continuous_const hx₀₂ hx₁₂ (fun _ _ ↦ integrable_zero _ _ _)
    (by simp only [Pi.zero_apply, integral_zero]; exact continuousOn_const)).mp hc 0
      ⟨le_rfl, zero_le_one⟩
  simp only [Pi.zero_apply, sub_zero] at hat0
  rw [integral_energyRateKernel_eq _ _ _ _ _ _ 0 hx₀₂ hx₁₂, horth] at hat0
  norm_num [Pi.zero_apply] at hat0
  change -∫ ω, ‖x₀ ω‖ ^ 2 ∂P + (d : ℝ) / 2 * (0 : ℝ) ^ 2 = 0 at hat0
  norm_num at hat0
  linarith

end Measurable

/-! ### 4. Concrete `d = 2` Filtered Wiener Model, Discrepancy Counterexamples, and Non-Vacuity -/

section ConcreteTwoDimModel
private abbrev Ω₂ : Type := Bool × (Fin 2 → ℕ → C(unitInterval, ℝ))
private def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
private instance instIsProbabilityMeasureFairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := ⟨by
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    one_div, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
private def modelMeasure₂ : Measure Ω₂ := fairBoolMeasure.prod (piGluedWienerMeasure (Fin 2))
private instance instIsProbabilityMeasureModelMeasure₂ : IsProbabilityMeasure modelMeasure₂ := by
  dsimp [modelMeasure₂]; infer_instance
private def wienerNatFiltration₂ :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
private def modelFiltration₂ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₂) where
  seq t := @Prod.instMeasurableSpace Bool _ inferInstance (wienerNatFiltration₂ t)
  mono' _ _ hst := MeasurableSpace.prod_mono le_rfl (wienerNatFiltration₂.mono hst)
  le' t := MeasurableSpace.prod_mono le_rfl (wienerNatFiltration₂.le t)
private def modelWiener₂ (i : Fin 2) (t : ℝ≥0) (p : Ω₂) : ℝ := piGluedWienerProcess (Fin 2) i t p.2
private lemma isFilteredPreBrownianReal_modelWiener₂ (i : Fin 2) :
    IsFilteredPreBrownianReal modelFiltration₂ (modelWiener₂ i) modelMeasure₂ := by
  have hWi :=
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)).coord_isFilteredPreBrownianReal i
  have hmp : MeasurePreserving Prod.snd modelMeasure₂ (piGluedWienerMeasure (Fin 2)) :=
    measurePreserving_snd
  refine { hasLaw I := (hWi.hasLaw I).comp hmp.hasLaw
           adapted t := (hWi.adapted t).comp
             (@measurable_snd Bool _ inferInstance (wienerNatFiltration₂ t))
           indep_sub s t hst := ?_ }
  let g := piGluedWienerProcess (Fin 2) i t - piGluedWienerProcess (Fin 2) i s
  have hm_g : Measurable g := ((hWi.adapted t).mono (wienerNatFiltration₂.le t) le_rfl).sub
    ((hWi.adapted s).mono (wienerNatFiltration₂.le s) le_rfl)
  let m₁ : MeasurableSpace Ω₂ := MeasurableSpace.comap (g ∘ Prod.snd) inferInstance
  refine IndepSets.indep (hm_g.comp measurable_snd).comap_le (modelFiltration₂.le s)
    (@MeasurableSpace.isPiSystem_measurableSet Ω₂ m₁)
    (@isPiSystem_prod Bool _ inferInstance (wienerNatFiltration₂ s))
    (@MeasurableSpace.generateFrom_measurableSet Ω₂ m₁).symm
    (@generateFrom_prod Bool _ inferInstance (wienerNatFiltration₂ s)).symm ?_
  rw [IndepSets_iff]; rintro S₁ S₂ ⟨E, hE, rfl⟩ ⟨B, _, C, hC, rfl⟩; dsimp only
  have hI : (g ∘ Prod.snd : Ω₂ → ℝ) ⁻¹' E ∩ B ×ˢ C = B ×ˢ (g ⁻¹' E ∩ C) := by
    ext ⟨_, _⟩; simp [and_left_comm]
  have hS₁ : (g ∘ Prod.snd : Ω₂ → ℝ) ⁻¹' E = Set.univ ×ˢ (g ⁻¹' E) := by ext ⟨_, _⟩; simp
  have hindW : piGluedWienerMeasure (Fin 2) (g ⁻¹' E ∩ C) =
      piGluedWienerMeasure (Fin 2) (g ⁻¹' E) * piGluedWienerMeasure (Fin 2) C := by
    simpa using (Indep_iff_IndepSets _ _ (piGluedWienerMeasure (Fin 2))).mp
      (hWi.indep_sub hst) (g ⁻¹' E) C ⟨E, hE, rfl⟩ hC
  rw [hI, hS₁]; dsimp [modelMeasure₂]
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hindW, measure_univ, one_mul,
    mul_left_comm]
private lemma isIndepBrownian_modelWiener₂ : IsIndepBrownian modelWiener₂ modelMeasure₂ := by
  have hmp : MeasurePreserving Prod.snd modelMeasure₂ (piGluedWienerMeasure (Fin 2)) :=
    measurePreserving_snd
  refine ⟨⟨inferInstance, fun i ↦ (isFilteredPreBrownianReal_modelWiener₂ i).toIsPreBrownianReal,
    ?_⟩, fun i ↦ .of_forall fun p ↦ continuous_gluedWienerProcess (p.2 i)⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets H
  let f := fun i : Fin 2 ↦ fun ω (t : ℝ≥0) ↦ piGluedWienerProcess (Fin 2) i t ω
  have hf_m : ∀ i : Fin 2, Measurable (f i) := fun i ↦
    Measurable.of_eval fun t ↦ (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)
  simp_rw [show ∀ i : Fin 2, (fun p : Ω₂ ↦ fun t ↦ modelWiener₂ i t p) ⁻¹' sets i =
    Prod.snd ⁻¹' (f i ⁻¹' sets i) from fun _ ↦ rfl, ← Set.preimage_iInter₂]
  rw [hmp.measure_preimage
    (Finset.measurableSet_biInter S fun i hi ↦ hf_m i (H i hi)).nullMeasurableSet]
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (isIndepBrownian_piGluedWienerProcess (Fin 2)).1.iIndepFun S H).trans
    (Finset.prod_congr rfl fun i hi ↦
      (hmp.measure_preimage (hf_m i (H i hi)).nullMeasurableSet).symm)
private lemma reg_fst_endpoint (f : Bool → EuclideanSpace ℝ (Fin 2)) :
    StronglyMeasurable[modelFiltration₂ 0] (fun p : Ω₂ ↦ f p.1) ∧
      MemLp (fun p : Ω₂ ↦ f p.1) 2 modelMeasure₂ := by
  have hsm : StronglyMeasurable[modelFiltration₂ 0] (fun p : Ω₂ ↦ f p.1) :=
    ((measurable_of_countable f).comp
      (@measurable_fst Bool _ inferInstance (wienerNatFiltration₂ 0))).stronglyMeasurable
  exact ⟨hsm, MemLp.of_bound (hsm.mono (modelFiltration₂.le 0)).aestronglyMeasurable
    (max ‖f true‖ ‖f false‖) (.of_forall fun p ↦ by cases p.1 <;> simp)⟩
private def e₀ (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
private def e₁ (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then EuclideanSpace.single 1 1 else EuclideanSpace.single 0 1
private lemma norm_sq_e₀ (p : Ω₂) : ‖e₀ p.1‖ ^ 2 = 1 := by dsimp [e₀]; cases p.1 <;> simp
private lemma norm_sq_e₁ (p : Ω₂) : ‖e₁ p.1‖ ^ 2 = 1 := by dsimp [e₁]; cases p.1 <;> simp

/-- Discrepancy 1 counterexample (`appendix_proof.tex`, lines 35–36). -/
theorem exists_counterexample_appendixB_inner_expansion :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, IsFilteredPreBrownianReal ℱ (W i) P) ∧ IsIndepBrownian W P ∧
      (∀ i : Fin 2, ∀ ω : Ω, Continuous (fun t ↦ W i t ω)) ∧
      StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 P ∧ StronglyMeasurable[ℱ 0] x₁ ∧ MemLp x₁ 2 P ∧
      (∃ ω₁ ω₂ : Ω, x₀ ω₁ ≠ x₀ ω₂) ∧
      IsInterpolantSchedule quadraticAlpha quadraticBeta linearNoiseSchedule ∧
      let τ₀ : ℝ≥0 := 1 / 2
      ¬ ((fun ω ↦ ⟪stochasticInterpolant quadraticAlpha quadraticBeta linearNoiseSchedule
            x₀ x₁ W τ₀ ω, interpolantDrift (fun _ ↦ -1) (fun t ↦ 2 * t) (fun _ ↦ -1 / 10)
            x₀ x₁ W τ₀ ω⟫) =ᵐ[P]
        fun ω ↦ (-1 : ℝ) * quadraticAlpha τ₀ * ‖x₀ ω‖ ^ 2 +
          (2 * (τ₀ : ℝ)) * quadraticBeta τ₀ * ‖x₁ ω‖ ^ 2 +
          (-1 / 10 : ℝ) * linearNoiseSchedule τ₀ * ‖euclideanWiener W τ₀ ω‖ ^ 2 +
          ((2 * (τ₀ : ℝ)) * quadraticAlpha τ₀ + (-1 : ℝ) * quadraticBeta τ₀) * ⟪x₀ ω, x₁ ω⟫ +
          quadraticAlpha τ₀ * (-1 / 10 : ℝ) * ⟪x₀ ω, euclideanWiener W τ₀ ω⟫ +
          quadraticBeta τ₀ * (-1 / 10 : ℝ) * ⟪x₁ ω, euclideanWiener W τ₀ ω⟫) := by
  let f₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ EuclideanSpace.single 0 (if b then 1 else 2)
  obtain ⟨hx₀_sm, hx₀_lp⟩ := reg_fst_endpoint f₀
  refine ⟨Ω₂, inferInstance, modelMeasure₂, inferInstance, modelFiltration₂, modelWiener₂,
    fun p ↦ f₀ p.1, fun _ ↦ 0, isFilteredPreBrownianReal_modelWiener₂, isIndepBrownian_modelWiener₂,
    fun i p ↦ continuous_gluedWienerProcess (p.2 i), hx₀_sm, hx₀_lp, stronglyMeasurable_const,
    MemLp.zero, ⟨(true, 0), (false, 0), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [f₀, EuclideanSpace.single] at h0⟩, isInterpolantSchedule_quadratic, fun hbad ↦ ?_⟩
  have hW0_zero : modelWiener₂ 0 (1 / 2 : ℝ≥0) =ᵐ[modelMeasure₂] 0 := by
    filter_upwards [hbad] with p hp
    rw [inner_stochasticInterpolant_interpolantDrift] at hp
    simp only [inner_zero_left, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hp
    have hlin : (-1 : ℝ) * linearNoiseSchedule (1 / 2 : ℝ≥0) *
        ⟪f₀ p.1, euclideanWiener modelWiener₂ (1 / 2 : ℝ≥0) p⟫ = 0 := by linarith
    rw [show linearNoiseSchedule (1 / 2 : ℝ≥0) = 1 / 20 by
        rw [linearNoiseSchedule_def]; push_cast; norm_num,
      show ⟪f₀ p.1, euclideanWiener modelWiener₂ (1 / 2 : ℝ≥0) p⟫ =
          (if p.1 then (1 : ℝ) else 2) * modelWiener₂ 0 (1 / 2 : ℝ≥0) p by
        dsimp [f₀]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [EuclideanSpace.single, mul_comm]]
      at hlin
    cases hb : p.1 <;> (rw [hb] at hlin; norm_num at hlin; exact hlin)
  have hvar := (((isFilteredPreBrownianReal_modelWiener₂ 0).toIsPreBrownianReal).hasLaw_eval
    (1 / 2 : ℝ≥0)).variance_eq
  rw [variance_congr hW0_zero, variance_zero, variance_id_gaussianReal] at hvar; norm_num at hvar
/-- Discrepancy 2 counterexample (`sections/methodology.tex`, Equation (14), lines 40–50). -/
theorem quadratic_schedule_signedEnergyLoss_zero_and_energyConsistencyLoss_pos :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin 2)),
      MemLp x₀ 2 P ∧ MemLp x₁ 2 P ∧ 0 < ∫ ω, ‖x₀ ω‖ ^ 2 ∂P ∧
      ∫ ω, ‖x₀ ω‖ ^ 2 ∂P = ∫ ω, ‖x₁ ω‖ ^ 2 ∂P ∧
      signedEnergyLoss P quadraticAlpha (fun _ ↦ -1) quadraticBeta (fun t ↦ 2 * t)
        linearNoiseSchedule (fun _ ↦ -1 / 10) x₀ x₁ (fun _ _ _ ↦ 0) = 0 ∧
      0 < energyConsistencyLoss P quadraticAlpha (fun _ ↦ -1) quadraticBeta (fun t ↦ 2 * t)
        linearNoiseSchedule (fun _ ↦ -1 / 10) x₀ x₁ (fun _ _ _ ↦ 0) := by
  obtain ⟨_, hx₀_lp⟩ := reg_fst_endpoint e₀; obtain ⟨_, hx₁_lp⟩ := reg_fst_endpoint e₁
  have hE0 : ∫ p : Ω₂, ‖e₀ p.1‖ ^ 2 ∂modelMeasure₂ = 1 := by simp [norm_sq_e₀]
  have hE1 : ∫ p : Ω₂, ‖e₁ p.1‖ ^ 2 ∂modelMeasure₂ = 1 := by simp [norm_sq_e₁]
  refine ⟨Ω₂, inferInstance, modelMeasure₂, inferInstance, fun p ↦ e₀ p.1, fun p ↦ e₁ p.1,
    hx₀_lp, hx₁_lp, by rw [hE0]; norm_num, by rw [hE0, hE1], ?_, ?_⟩
  · rw [signedEnergyLoss_eq_endpoint_diff isInterpolantSchedule_quadratic hasDerivAt_quadraticAlpha
      continuous_const hasDerivAt_quadraticBeta (continuous_const.mul continuous_id)
      hasDerivAt_linearNoiseSchedule continuous_const hx₀_lp hx₁_lp
      (fun _ _ ↦ integrable_zero _ _ _) intervalIntegrable_const]
    simp [interpolantEnergy_apply, norm_sq_e₀, norm_sq_e₁]
  · refine lt_of_le_of_ne (energyConsistencyLoss_nonneg _ _ _ _ _ _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    have h_at_0 := (energyConsistencyLoss_eq_zero_iff
      (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_quadraticAlpha s).continuousAt)
      continuous_const
      (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_quadraticBeta s).continuousAt)
      (continuous_const.mul continuous_id) continuous_linearNoiseSchedule continuous_const
      hx₀_lp hx₁_lp (fun _ _ ↦ integrable_zero _ _ _)
      (by simp only [integral_zero]; exact continuousOn_const)).mp h0 0 ⟨le_rfl, zero_le_one⟩
    simp only [sub_zero] at h_at_0
    rw [integral_energyRateKernel_eq _ _ _ _ _ _ 0 hx₀_lp hx₁_lp, hE0, hE1] at h_at_0
    simp [quadraticAlpha_apply, quadraticBeta_apply, linearNoiseSchedule_zero] at h_at_0
    norm_num at h_at_0
/-- Discrepancy 3 counterexample (`methodology.tex`, line 69 vs. line 85). -/
theorem exists_counterexample_transportCost_arg_swap :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, IsFilteredPreBrownianReal ℱ (W i) P) ∧ IsIndepBrownian W P ∧
      (∀ i : Fin 2, ∀ ω : Ω, Continuous (fun t ↦ W i t ω)) ∧
      StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 P ∧ StronglyMeasurable[ℱ 0] x₁ ∧ MemLp x₁ 2 P ∧
      IsInterpolantSchedule quadraticAlpha quadraticBeta linearNoiseSchedule ∧
      transportCost P (fun _ ↦ -1) (fun t ↦ 2 * t) (fun _ ↦ -1 / 10) x₁ x₀ W ≠
        transportCost P (fun _ ↦ -1) (fun t ↦ 2 * t) (fun _ ↦ -1 / 10) x₀ x₁ W := by
  obtain ⟨hx₀_sm, hx₀_lp⟩ := reg_fst_endpoint e₀
  obtain ⟨hx₁_sm, hx₁_lp⟩ := reg_fst_endpoint (fun _ ↦ 0)
  refine ⟨Ω₂, inferInstance, modelMeasure₂, inferInstance, modelFiltration₂, modelWiener₂,
    fun p ↦ e₀ p.1, fun _ ↦ 0, isFilteredPreBrownianReal_modelWiener₂, isIndepBrownian_modelWiener₂,
    fun i p ↦ continuous_gluedWienerProcess (p.2 i), hx₀_sm, hx₀_lp, hx₁_sm, hx₁_lp,
    isInterpolantSchedule_quadratic, fun heq ↦ ?_⟩
  rw [transportCost_eq_linear_add_excess isFilteredPreBrownianReal_modelWiener₂
      isInterpolantSchedule_quadratic hasDerivAt_quadraticAlpha continuous_const
      hasDerivAt_quadraticBeta (continuous_const.mul continuous_id) continuous_const
      hx₁_sm hx₁_lp hx₀_sm hx₀_lp,
    transportCost_eq_linear_add_excess isFilteredPreBrownianReal_modelWiener₂
      isInterpolantSchedule_quadratic hasDerivAt_quadraticAlpha continuous_const
      hasDerivAt_quadraticBeta (continuous_const.mul continuous_id) continuous_const
      hx₀_sm hx₀_lp hx₁_sm hx₁_lp] at heq
  simp only [sub_zero, zero_sub, norm_neg, norm_sq_e₀, smul_zero, add_zero, zero_add, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_one, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at heq
  have h0 : ∫ τ in (0 : ℝ)..1, (-1 + 1 : ℝ) ^ 2 = 0 := by norm_num
  have hivl : ∫ τ in (0 : ℝ)..1, (2 * τ - 1) ^ 2 = 1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ (4 / 3 : ℝ) * τ ^ 3 - 2 * τ ^ 2 + τ)
      (fun τ _ ↦ ((((hasDerivAt_pow 3 τ).const_mul (4 / 3 : ℝ)).sub
        ((hasDerivAt_pow 2 τ).const_mul 2)).add (hasDerivAt_id τ)).congr_deriv (by ring))
      ((by fun_prop : Continuous fun τ : ℝ ↦ (2 * τ - 1) ^ 2).intervalIntegrable 0 1)]
    norm_num
  rw [h0, hivl] at heq; linarith
/-- Intended-domain joint non-vacuity witness for Section 3.2 and Theorem 3.1 on `d = 2`. -/
theorem exists_two_dim_energyConsistentInterpolant_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (cα cβ : Fin 1 → ℝ)
      (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧ IsIndepBrownian W P ∧ (∀ i : Fin 2, IsFilteredPreBrownianReal ℱ (W i) P) ∧
      (∀ i : Fin 2, ∀ ω : Ω, Continuous (fun t ↦ W i t ω)) ∧
      StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 P ∧ StronglyMeasurable[ℱ 0] x₁ ∧ MemLp x₁ 2 P ∧
      (∃ ω₁ ω₂ : Ω, x₀ ω₁ ≠ x₀ ω₂) ∧ (∃ ω₁ ω₂ : Ω, x₁ ω₁ ≠ x₁ ω₂) ∧
      IsInterpolantSchedule (fourierAlpha 1 cα) (fourierBeta 1 cβ) linearNoiseSchedule ∧
      ∀ τ : ℝ≥0, ∫ ω, interpolantEnergy (stochasticInterpolant (fourierAlpha 1 cα)
          (fourierBeta 1 cβ) linearNoiseSchedule x₀ x₁ W τ ω) ∂P =
        (∫ ω, interpolantEnergy (x₀ ω) ∂P) + ∫ s in (0 : ℝ)..τ, ∫ ω, energyRateKernel 2
          (fourierAlpha 1 cα) (fourierAlphaDeriv 1 cα) (fourierBeta 1 cβ) (fourierBetaDeriv 1 cβ)
          linearNoiseSchedule (fun _ ↦ -1 / 10) s (x₀ ω) (x₁ ω) ∂P := by
  obtain ⟨hx₀_sm, hx₀_lp⟩ := reg_fst_endpoint e₀; obtain ⟨hx₁_sm, hx₁_lp⟩ := reg_fst_endpoint e₁
  let cα : Fin 1 → ℝ := fun _ ↦ 1 / 4; let cβ : Fin 1 → ℝ := fun _ ↦ -1 / 4
  have hsch := isInterpolantSchedule_fourier 1 1 cα cβ linearNoiseSchedule_one
  refine ⟨Ω₂, inferInstance, modelMeasure₂, inferInstance, modelFiltration₂, modelWiener₂,
    cα, cβ, fun p ↦ e₀ p.1, fun p ↦ e₁ p.1, ⟨(true, 0), (false, 0), by simp⟩,
    isIndepBrownian_modelWiener₂, isFilteredPreBrownianReal_modelWiener₂,
    fun i p ↦ continuous_gluedWienerProcess (p.2 i), hx₀_sm, hx₀_lp, hx₁_sm, hx₁_lp,
    ⟨(true, 0), (false, 0), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [e₀, EuclideanSpace.single] at h0⟩,
    ⟨(true, 0), (false, 0), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
      simp [e₁, EuclideanSpace.single] at h0⟩,
    hsch, fun τ ↦ integral_interpolantEnergy_eq_add_intervalIntegral
      isFilteredPreBrownianReal_modelWiener₂ (fun i p ↦ continuous_gluedWienerProcess (p.2 i))
      hsch (hasDerivAt_fourierAlpha 1 cα) (continuous_fourierAlphaDeriv 1 cα)
      (hasDerivAt_fourierBeta 1 cβ) (continuous_fourierBetaDeriv 1 cβ)
      hasDerivAt_linearNoiseSchedule continuous_const hx₀_sm hx₀_lp hx₁_sm hx₁_lp τ⟩

private lemma isVectorMultiItoProcess_constDrift_model
    {x₀ v : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    (hx₀_sm : StronglyMeasurable[modelFiltration₂ 0] x₀) (hx₀_lp : MemLp x₀ 2 modelMeasure₂)
    (hv_sm : StronglyMeasurable[modelFiltration₂ 0] v) (hv_lp : MemLp v 2 modelMeasure₂) :
    ∃ X : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin 2),
      IsVectorMultiItoProcess modelFiltration₂ modelWiener₂ modelMeasure₂
        isFilteredPreBrownianReal_modelWiener₂ X x₀ (fun _ ω ↦ v ω)
        (fun k τ _ ↦ linearNoiseSchedule τ • EuclideanSpace.single k (1 : ℝ)) := by
  have hcW : ∀ k : Fin 2, ∀ p : Ω₂, Continuous (fun t ↦ modelWiener₂ k t p) :=
    fun k p ↦ continuous_gluedWienerProcess (p.2 k)
  have hσ : BrownianIntegrable modelFiltration₂ modelMeasure₂
      (fun (s : ℝ≥0) (_ : Ω₂) ↦ linearNoiseSchedule s) := by
    have h1 : BrownianIntegrable modelFiltration₂ modelMeasure₂
        (fun (_ : ℝ≥0) (_ : Ω₂) ↦ (1 : ℝ)) :=
      (brownianIntegrable_const_iff (P := modelMeasure₂)).mpr
        ⟨stronglyMeasurable_const, memLp_const 1⟩
    simpa only [mul_one] using brownianIntegrable_det_mul_aux continuous_linearNoiseSchedule h1
  let Xc : Fin 2 → ℝ≥0 → Ω₂ → ℝ := fun i ↦
    (isFilteredPreBrownianReal_modelWiener₂ i).itoProcess
      (fun p ↦ (x₀ p).ofLp i) (fun _ p ↦ (v p).ofLp i) (fun s _ ↦ linearNoiseSchedule s)
  let X : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin 2) := fun t p ↦ WithLp.toLp 2 (fun i ↦ Xc i t p)
  refine ⟨X, fun i ↦ ?_⟩
  have hx₀i_sm := (stronglyMeasurable_euclidean_iff.mp hx₀_sm) i
  have hx₀i_lp := (memLp_two_euclidean_iff.mp hx₀_lp) i
  have hvi_sm := (stronglyMeasurable_euclidean_iff.mp hv_sm) i
  have hvi_lp := (memLp_two_euclidean_iff.mp hv_lp) i
  have hbi : BrownianIntegrable modelFiltration₂ modelMeasure₂
      (fun (_ : ℝ≥0) p ↦ (v p).ofLp i) :=
    (brownianIntegrable_const_iff (P := modelMeasure₂)).mpr ⟨hvi_sm, hvi_lp⟩
  have hb := (isFilteredPreBrownianReal_modelWiener₂ i).isBrownianItoProcess_itoProcess
    (.of_forall (hcW i)) hx₀i_sm hx₀i_lp hbi hσ
  have hX_pred : IsStronglyPredictable modelFiltration₂ (Xc i) := by
    have hconst_x₀ : IsStronglyPredictable modelFiltration₂
        (fun (_ : ℝ≥0) p ↦ (x₀ p).ofLp i) :=
      ((brownianIntegrable_const_iff (P := modelMeasure₂)).mpr
        ⟨hx₀i_sm, hx₀i_lp⟩).isStronglyPredictable
    have htime_v : IsStronglyPredictable modelFiltration₂
        (fun (t : ℝ≥0) p ↦ (t : ℝ) * (v p).ofLp i) :=
      (brownianIntegrable_det_mul_aux continuous_id hbi).isStronglyPredictable
    have hito_pred : IsStronglyPredictable modelFiltration₂
        ((isFilteredPreBrownianReal_modelWiener₂ i).itoIntegral
          (fun s _ ↦ linearNoiseSchedule s)) :=
      (isFilteredPreBrownianReal_modelWiener₂ i).isStronglyPredictable_itoIntegral
        (.of_forall (hcW i)) hσ
    have hXc_eq : Xc i = fun (t : ℝ≥0) p ↦ (x₀ p).ofLp i + (t : ℝ) * (v p).ofLp i +
        (isFilteredPreBrownianReal_modelWiener₂ i).itoIntegral
          (fun s _ ↦ linearNoiseSchedule s) t p := by
      ext t p
      simp only [Xc, IsFilteredPreBrownianReal.itoProcess_apply,
        integral_timeMeasure_eq_setIntegral, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero]
    rw [hXc_eq]
    exact (hconst_x₀.add htime_v).add hito_pred
  have hdiff_bi : ∀ k : Fin 2, BrownianIntegrable modelFiltration₂ modelMeasure₂
      (fun s (_ : Ω₂) ↦ (linearNoiseSchedule s • EuclideanSpace.single k (1 : ℝ)).ofLp i) := by
    intro k
    by_cases hki : k = i
    · subst hki; simpa [EuclideanSpace.single] using hσ
    · have hz : (fun (s : ℝ≥0) (_ : Ω₂) ↦
          (linearNoiseSchedule s • EuclideanSpace.single k (1 : ℝ)).ofLp i) = 0 := by
        ext s _; simp [EuclideanSpace.single, Ne.symm hki]
      rw [hz]
      exact (brownianIntegrable_const_iff (P := modelMeasure₂)).mpr
        ⟨stronglyMeasurable_zero, MemLp.zero⟩
  rw [isMultiItoProcess_iff]
  refine ⟨hx₀i_sm, hx₀i_lp, hX_pred, hb.ae_continuous, fun t ↦ hb.memLp (.of_forall (hcW i)) t,
    hbi, hdiff_bi, fun t ↦ ?_⟩
  have hzero_off : ∀ k : Fin 2, k ≠ i →
      (isFilteredPreBrownianReal_modelWiener₂ k).itoIntegral
        (fun s (_ : Ω₂) ↦ (linearNoiseSchedule s • EuclideanSpace.single k (1 : ℝ)).ofLp i) t
          =ᵐ[modelMeasure₂] 0 := fun k hki ↦ by
    have hz : (fun (s : ℝ≥0) (_ : Ω₂) ↦
        (linearNoiseSchedule s • EuclideanSpace.single k (1 : ℝ)).ofLp i) = 0 := by
      ext s _; simp [EuclideanSpace.single, Ne.symm hki]
    rw [hz]
    exact ((isFilteredPreBrownianReal_modelWiener₂ k).itoIntegral_zero_indist
      (.of_forall (hcW k))).ae_eq_eval t
  filter_upwards [hb.ae_eq_decomp t,
    ae_all_iff.mpr fun k : {k : Fin 2 // k ≠ i} ↦ hzero_off k.1 k.2] with p hdecomp hoff
  have htm : ∫ s, (v p).ofLp i ∂timeMeasure t = ∫ s in Set.Ioc 0 t, (v p).ofLp i ∂nnvolume := by
    rw [timeMeasure_def, nnvolume_def]
  have hsum : (∑ k : Fin 2,
      (isFilteredPreBrownianReal_modelWiener₂ k).itoIntegral
        (fun s _ ↦ (linearNoiseSchedule s • EuclideanSpace.single k (1 : ℝ)).ofLp i) t p) =
      (isFilteredPreBrownianReal_modelWiener₂ i).itoIntegral
        (fun s _ ↦ linearNoiseSchedule s) t p := by
    rw [Finset.sum_eq_single i]
    · congr; ext s _; simp [EuclideanSpace.single]
    · exact fun k _ hki ↦ hoff ⟨k, hki⟩
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change Xc i t p = _
  dsimp only [Xc]
  rw [hdecomp, htm, hsum]

/-- Intended-domain non-vacuity witness for `IsGenerativeInterpolantSDE` on
`d = 2` with non-constant `ℱ 0`-measurable `L²` initial state, non-zero drift `b`, and
`γ = linearNoiseSchedule`. -/
theorem exists_two_dim_generativeInterpolantSDE_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hW : ∀ i : Fin 2, IsFilteredPreBrownianReal ℱ (W i) P)
      (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧ IsIndepBrownian W P ∧
      (∀ i : Fin 2, ∀ ω : Ω, Continuous (fun t ↦ W i t ω)) ∧
      StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 P ∧ (∃ ω₁ ω₂ : Ω, x₀ ω₁ ≠ x₀ ω₂) ∧
      b ≠ 0 ∧ IsGenerativeInterpolantSDE ℱ W P hW b linearNoiseSchedule x₀ X := by
  obtain ⟨hx₀_sm, hx₀_lp⟩ := reg_fst_endpoint e₀
  obtain ⟨X, hX⟩ := isVectorMultiItoProcess_constDrift_model hx₀_sm hx₀_lp hx₀_sm hx₀_lp
  let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ x _ ↦ x
  refine ⟨Ω₂, inferInstance, modelMeasure₂, inferInstance, modelFiltration₂, modelWiener₂,
    isFilteredPreBrownianReal_modelWiener₂, b, fun p ↦ e₀ p.1, X,
    ⟨(true, 0), (false, 0), by simp⟩, isIndepBrownian_modelWiener₂,
    fun i p ↦ continuous_gluedWienerProcess (p.2 i), hx₀_sm, hx₀_lp,
    ⟨(true, 0), (false, 0), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [e₀, EuclideanSpace.single] at h0⟩,
    fun hb0 ↦ by
      have h1 := congrArg (fun f ↦ (f 0 (EuclideanSpace.single 0 1) 0).ofLp 0) hb0
      simp [b, EuclideanSpace.single] at h1,
    isGenerativeInterpolantSDE_iff.mpr hX⟩

/-- Intended-domain non-vacuity witness for `IsHistoryGenerativeSDE` (`implementation.tex`,
lines 14–18) with lag `l = 1`, distinct non-constant `ℱ 0`-measurable `L²` history states,
non-zero history-dependent drift `b`, and `γ = linearNoiseSchedule`. -/
theorem exists_two_dim_historyGenerativeSDE_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hW : ∀ i : Fin 2, IsFilteredPreBrownianReal ℱ (W i) P)
      (b : EuclideanSpace ℝ (Fin 2) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ →
        EuclideanSpace ℝ (Fin 2))
      (uHist : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧ IsIndepBrownian W P ∧
      (∀ i : Fin 2, ∀ ω : Ω, Continuous (fun t ↦ W i t ω)) ∧
      (∀ j : Fin 2, StronglyMeasurable[ℱ 0] (uHist j) ∧ MemLp (uHist j) 2 P) ∧
      (∀ j : Fin 2, ∃ ω₁ ω₂ : Ω, uHist j ω₁ ≠ uHist j ω₂) ∧
      (∃ ω : Ω, uHist 0 ω ≠ uHist 1 ω) ∧
      b ≠ 0 ∧ IsHistoryGenerativeSDE (l := 1) ℱ W P hW b linearNoiseSchedule uHist X := by
  obtain ⟨hx₀_sm, hx₀_lp⟩ := reg_fst_endpoint e₀
  obtain ⟨hx₁_sm, hx₁_lp⟩ := reg_fst_endpoint e₁
  let uHist : Fin 2 → Ω₂ → EuclideanSpace ℝ (Fin 2) := fun j p ↦ if j = 0 then e₀ p.1 else e₁ p.1
  let b : EuclideanSpace ℝ (Fin 2) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ →
      EuclideanSpace ℝ (Fin 2) := fun _ h _ ↦ h 0 + h 1
  obtain ⟨X, hX⟩ := isVectorMultiItoProcess_constDrift_model hx₁_sm hx₁_lp
    (hx₀_sm.add hx₁_sm) (hx₀_lp.add hx₁_lp)
  refine ⟨Ω₂, inferInstance, modelMeasure₂, inferInstance, modelFiltration₂, modelWiener₂,
    isFilteredPreBrownianReal_modelWiener₂, b, uHist, X,
    ⟨(true, 0), (false, 0), by simp⟩, isIndepBrownian_modelWiener₂,
    fun i p ↦ continuous_gluedWienerProcess (p.2 i),
    fun j ↦ by
      fin_cases j
      · exact ⟨hx₀_sm, hx₀_lp⟩
      · exact ⟨hx₁_sm, hx₁_lp⟩,
    fun j ↦ by
      fin_cases j
      · exact ⟨(true, 0), (false, 0), fun h ↦ by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
          simp [uHist, e₀, EuclideanSpace.single] at h0⟩
      · exact ⟨(true, 0), (false, 0), fun h ↦ by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
          simp [uHist, e₁, EuclideanSpace.single] at h0⟩,
    ⟨(true, 0), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [uHist, e₀, e₁, EuclideanSpace.single] at h0⟩,
    fun hb0 ↦ by
      have h1 := congrArg (fun f ↦
        (f 0 (fun _ ↦ EuclideanSpace.single 0 1) 0).ofLp 0) hb0
      simp [b, EuclideanSpace.single] at h1,
    isHistoryGenerativeSDE_iff.mpr (by simpa [b, uHist] using hX)⟩

end ConcreteTwoDimModel
end Papers.arxiv_2504_05852
