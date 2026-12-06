module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method",
   arXiv:2512.01732 (v1), https://arxiv.org/abs/2512.01732v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_01732.TrackingError

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Strongly Convex Convergence of ST-GT

Formalization of the Lyapunov potential (`lyapunovCx`, `lyapunovCy`, `lyapunovV`), the optimality
gap contraction lemma (`lem_opt_gap`), and the strongly convex linear convergence theorems
(`thm_sc_tau`, `thm_sc`, `thm_sc_noiseless`) for Spatio-Temporal Gradient Tracking (`ST-GT`) in
Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *Beyond Scaffold: A Unified
Spatio-Temporal Gradient Tracking Method* (`arXiv:2512.01732v1`). All declarations are proved
under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Lyapunov Potential and Coefficients -/

section Lyapunov

/-- Consensus-error weight `c_x = 80 * γ * τ * L / (card ι * (1 - ρ))` in the strongly convex
Lyapunov function. -/
@[expose] noncomputable def lyapunovCx (ι : Type*) [Fintype ι] (γ : ℝ) (τ : ℕ) (L ρ : ℝ) : ℝ :=
  80 * γ * (τ : ℝ) * L / ((Fintype.card ι : ℝ) * (1 - ρ))

/-- Definitional formula for `lyapunovCx`. -/
theorem lyapunovCx_def (ι : Type*) [Fintype ι] (γ : ℝ) (τ : ℕ) (L ρ : ℝ) :
    lyapunovCx ι γ τ L ρ = 80 * γ * (τ : ℝ) * L / ((Fintype.card ι : ℝ) * (1 - ρ)) := rfl

/-- Evaluation formula for `lyapunovCx`. -/
@[simp, grind =] theorem lyapunovCx_apply (ι : Type*) [Fintype ι] (γ : ℝ) (τ : ℕ) (L ρ : ℝ) :
    lyapunovCx ι γ τ L ρ = 80 * γ * (τ : ℝ) * L / ((Fintype.card ι : ℝ) * (1 - ρ)) := rfl

/-- Gradient-tracking residual weight `c_y = 3556 * γ ^ 3 * τ ^ 3 * L / (card ι * (1 - ρ) ^ 3)`
in the strongly convex Lyapunov function. -/
@[expose] noncomputable def lyapunovCy (ι : Type*) [Fintype ι] (γ : ℝ) (τ : ℕ) (L ρ : ℝ) : ℝ :=
  3556 * γ ^ 3 * (τ : ℝ) ^ 3 * L / ((Fintype.card ι : ℝ) * (1 - ρ) ^ 3)

/-- Definitional formula for `lyapunovCy`. -/
theorem lyapunovCy_def (ι : Type*) [Fintype ι] (γ : ℝ) (τ : ℕ) (L ρ : ℝ) :
    lyapunovCy ι γ τ L ρ =
      3556 * γ ^ 3 * (τ : ℝ) ^ 3 * L / ((Fintype.card ι : ℝ) * (1 - ρ) ^ 3) := rfl

/-- Evaluation formula for `lyapunovCy`. -/
@[simp, grind =] theorem lyapunovCy_apply (ι : Type*) [Fintype ι] (γ : ℝ) (τ : ℕ) (L ρ : ℝ) :
    lyapunovCy ι γ τ L ρ =
      3556 * γ ^ 3 * (τ : ℝ) ^ 3 * L / ((Fintype.card ι : ℝ) * (1 - ρ) ^ 3) := rfl

/-- Quadratic Lyapunov function `V_k = ‖x̄_k - x*‖² + c_x ‖X_k - 1 x̄_k‖² + c_y ‖Υ_k‖²` for
strongly convex `ST-GT` analysis. -/
@[expose] noncomputable def lyapunovV {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → E) (xstar : E) (γ : ℝ) (τ : ℕ) (L ρ : ℝ)
    (X Y G : PiLp 2 fun _ : ι ↦ E) : ℝ :=
  ‖agentMean X - xstar‖ ^ 2 +
    lyapunovCx ι γ τ L ρ * ‖X - consensusVec ι (agentMean X)‖ ^ 2 +
    lyapunovCy ι γ τ L ρ * ‖upsilon gradF X Y G‖ ^ 2

/-- Definitional formula for `lyapunovV`. -/
theorem lyapunovV_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → E) (xstar : E) (γ : ℝ) (τ : ℕ) (L ρ : ℝ)
    (X Y G : PiLp 2 fun _ : ι ↦ E) :
    lyapunovV gradF xstar γ τ L ρ X Y G =
      ‖agentMean X - xstar‖ ^ 2 +
        lyapunovCx ι γ τ L ρ * ‖X - consensusVec ι (agentMean X)‖ ^ 2 +
        lyapunovCy ι γ τ L ρ * ‖upsilon gradF X Y G‖ ^ 2 := rfl

/-- Evaluation formula for `lyapunovV`. -/
@[simp, grind =] theorem lyapunovV_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → E) (xstar : E) (γ : ℝ) (τ : ℕ) (L ρ : ℝ)
    (X Y G : PiLp 2 fun _ : ι ↦ E) :
    lyapunovV gradF xstar γ τ L ρ X Y G =
      ‖agentMean X - xstar‖ ^ 2 +
        lyapunovCx ι γ τ L ρ * ‖X - consensusVec ι (agentMean X)‖ ^ 2 +
        lyapunovCy ι γ τ L ρ * ‖upsilon gradF X Y G‖ ^ 2 := rfl

/-- `lyapunovCx` is nonnegative when `0 ≤ γ`, `0 ≤ L`, and `ρ < 1`. -/
theorem lyapunovCx_nonneg (ι : Type*) [Fintype ι] {γ L ρ : ℝ} (τ : ℕ)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hρ : ρ < 1) :
    0 ≤ lyapunovCx ι γ τ L ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  rw [lyapunovCx_apply]
  positivity

/-- `lyapunovCy` is nonnegative when `0 ≤ γ`, `0 ≤ L`, and `ρ < 1`. -/
theorem lyapunovCy_nonneg (ι : Type*) [Fintype ι] {γ L ρ : ℝ} (τ : ℕ)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hρ : ρ < 1) :
    0 ≤ lyapunovCy ι γ τ L ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  rw [lyapunovCy_apply]
  positivity

/-- `lyapunovV` is nonnegative when `0 ≤ γ`, `0 ≤ L`, and `ρ < 1`. -/
theorem lyapunovV_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → E) (xstar : E) {γ L ρ : ℝ} (τ : ℕ)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hρ : ρ < 1) (X Y G : PiLp 2 fun _ : ι ↦ E) :
    0 ≤ lyapunovV gradF xstar γ τ L ρ X Y G := by
  have hcx := lyapunovCx_nonneg ι τ hγ hL hρ
  have hcy := lyapunovCy_nonneg ι τ hγ hL hρ
  rw [lyapunovV_apply]
  positivity

/-- The squared optimality distance `‖agentMean X - xstar‖ ^ 2` is bounded above by `lyapunovV`. -/
theorem norm_agentMean_sub_sq_le_lyapunovV {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → E) (xstar : E) {γ L ρ : ℝ} (τ : ℕ)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hρ : ρ < 1) (X Y G : PiLp 2 fun _ : ι ↦ E) :
    ‖agentMean X - xstar‖ ^ 2 ≤ lyapunovV gradF xstar γ τ L ρ X Y G := by
  have hcx : 0 ≤ lyapunovCx ι γ τ L ρ * ‖X - consensusVec ι (agentMean X)‖ ^ 2 :=
    mul_nonneg (lyapunovCx_nonneg ι τ hγ hL hρ) (sq_nonneg _)
  have hcy : 0 ≤ lyapunovCy ι γ τ L ρ * ‖upsilon gradF X Y G‖ ^ 2 :=
    mul_nonneg (lyapunovCy_nonneg ι τ hγ hL hρ) (sq_nonneg _)
  rw [lyapunovV_apply]
  linarith

/-- Monotonicity of `lyapunovV` with respect to nonnegative stepsize `0 ≤ γ₁ ≤ γ₂`. -/
theorem lyapunovV_mono_gamma {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → E) (xstar : E) {γ₁ γ₂ L ρ : ℝ} (τ : ℕ)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hL : 0 ≤ L) (hρ : ρ < 1)
    (X Y G : PiLp 2 fun _ : ι ↦ E) :
    lyapunovV gradF xstar γ₁ τ L ρ X Y G ≤ lyapunovV gradF xstar γ₂ τ L ρ X Y G := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hcx : lyapunovCx ι γ₁ τ L ρ ≤ lyapunovCx ι γ₂ τ L ρ := by
    rw [lyapunovCx_apply, lyapunovCx_apply]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (by positivity))
        (Nat.cast_nonneg τ)) hL
  have hcy : lyapunovCy ι γ₁ τ L ρ ≤ lyapunovCy ι γ₂ τ L ρ := by
    rw [lyapunovCy_apply, lyapunovCy_apply]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpow : γ₁ ^ 3 ≤ γ₂ ^ 3 := pow_le_pow_left₀ hγ₁ hγ 3
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity)) hL
  rw [lyapunovV_apply, lyapunovV_apply]
  have hx := mul_le_mul_of_nonneg_right hcx (sq_nonneg ‖X - consensusVec ι (agentMean X)‖)
  have hy := mul_le_mul_of_nonneg_right hcy (sq_nonneg ‖upsilon gradF X Y G‖)
  linarith

/-- Integrability of `lyapunovV` along an `ST-GT` trajectory at every iteration `k`. -/
theorem integrable_lyapunovV {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L L_lya ρ ρ_lya σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (xstar : E) (k : ℕ) :
    Integrable (fun ω ↦ lyapunovV gradF xstar γ τ L_lya ρ_lya (X k ω) (Y k ω) (G k ω)) μ := by
  have hmean_int : Integrable (fun ω ↦ ‖agentMean (X k ω) - xstar‖ ^ 2) μ :=
    ((memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).sub
      (memLp_const xstar)).integrable_norm_pow two_ne_zero
  have hcons_int : Integrable
      (fun ω ↦ lyapunovCx ι γ τ L_lya ρ_lya * ‖X k ω - consensusVec ι (agentMean (X k ω))‖ ^ 2) μ :=
    ((memLp_two_consensusErr hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).integrable_norm_pow
      two_ne_zero).const_mul _
  have hups_int : Integrable
      (fun ω ↦ lyapunovCy ι γ τ L_lya ρ_lya * ‖upsilon gradF (X k ω) (Y k ω) (G k ω)‖ ^ 2) μ :=
    ((memLp_two_upsilon hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).integrable_norm_pow
      two_ne_zero).const_mul _
  exact (hmean_int.add hcons_int).add hups_int

end Lyapunov

/-! ### 2. Optimality Gap Contraction -/

section OptimalityGap

private lemma norm_add_sq_le_young {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) {β : ℝ} (hβ : 0 < β) :
    ‖u + v‖ ^ 2 ≤ (1 + β) * ‖u‖ ^ 2 + (1 + β⁻¹) * ‖v‖ ^ 2 := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hnonneg : 0 ≤ β⁻¹ * ‖β • u - v‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg _)
  have hexp : β⁻¹ * ‖β • u - v‖ ^ 2 = β * ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + β⁻¹ * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ.le, real_inner_smul_left]
    field_simp [hβ0]
  linarith [norm_add_sq_real u v]

private lemma integral_norm_add_sq_of_inner_zero {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (horth : ∫ ω, ⟪U ω, V ω⟫_ℝ ∂μ = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ = ∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU.integrable_norm_pow two_ne_zero
  have hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV.integrable_norm_pow two_ne_zero
  have hUV_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)
  have hU2V_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ) μ :=
    hU_int.add (hUV_int.const_mul 2)
  have hpt : (fun ω ↦ ‖U ω + V ω‖ ^ 2) =
      fun ω ↦ (‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ) + ‖V ω‖ ^ 2 := by
    ext ω; rw [norm_add_sq_real]
  rw [hpt, integral_add hU2V_int hV_int, integral_add hU_int (hUV_int.const_mul 2),
    integral_const_mul, horth, mul_zero, add_zero]

private lemma integral_norm_add_sq_le_young {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) {β : ℝ} (hβ : 0 < β) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ ≤
      (1 + β) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU.integrable_norm_pow two_ne_zero
  have hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV.integrable_norm_pow two_ne_zero
  have hUV_int : Integrable (fun ω ↦ ‖U ω + V ω‖ ^ 2) μ :=
    (hU.add hV).integrable_norm_pow two_ne_zero
  calc ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((1 + β) * ‖U ω‖ ^ 2 + (1 + β⁻¹) * ‖V ω‖ ^ 2) ∂μ :=
        integral_mono hUV_int ((hU_int.const_mul _).add (hV_int.const_mul _))
          fun ω ↦ norm_add_sq_le_young (U ω) (V ω) hβ
    _ = (1 + β) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
        rw [integral_add (hU_int.const_mul _) (hV_int.const_mul _),
          integral_const_mul, integral_const_mul]

private lemma inner_grad_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ_sc L : ℝ} (hμ : 0 ≤ μ_sc) {fi : E → ℝ} {gi : E → E}
    (hconv : StrongConvexOn univ μ_sc fi) (hsmooth : TauCeti.HasLipschitzGrad L fi gi)
    (xb xs z : E) :
    (fi xb - fi xs) + μ_sc / 4 * ‖xb - xs‖ ^ 2 - (L + μ_sc) / 2 * ‖z - xb‖ ^ 2 ≤
      ⟪xb - xs, gi z⟫_ℝ := by
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt z) xs
  have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq z xb
  have htri : ‖xb - xs‖ ^ 2 ≤ 2 * ‖z - xb‖ ^ 2 + 2 * ‖z - xs‖ ^ 2 := by
    have h1 : ‖xb - xs‖ ^ 2 = ‖(xb - z) + (z - xs)‖ ^ 2 := by congr 1; abel_nf
    have h2 : 0 ≤ ‖(xb - z) - (z - xs)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h1
    rw [norm_sub_sq_real] at h2
    rw [norm_sub_rev xb z] at h1 h2
    linarith
  have hsc' : fi z + ⟪xs - z, gi z⟫_ℝ + μ_sc / 2 * ‖z - xs‖ ^ 2 ≤ fi xs := by
    rwa [real_inner_comm, norm_sub_rev] at hsc
  have hsm' : fi xb ≤ fi z + ⟪xb - z, gi z⟫_ℝ + L / 2 * ‖z - xb‖ ^ 2 := by
    rwa [real_inner_comm, norm_sub_rev] at hsm
  have hinner : ⟪xb - xs, gi z⟫_ℝ = ⟪xb - z, gi z⟫_ℝ - ⟪xs - z, gi z⟫_ℝ := by
    rw [← inner_sub_left]; congr 1; abel
  have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ μ_sc / 4)
  linarith

private lemma sum_inner_stackedGrad_lower_bound {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ_sc L : ℝ} (hμ : 0 ≤ μ_sc)
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    (xb xs : E) (Xt : PiLp 2 fun _ : ι ↦ E) :
    (globalObj f xb - globalObj f xs) + μ_sc / 4 * ‖xb - xs‖ ^ 2 -
      (L + μ_sc) / 2 * ((Fintype.card ι : ℝ)⁻¹ * ‖Xt - consensusVec ι xb‖ ^ 2) ≤
      ⟪xb - xs, agentMean (stackedGrad gradF Xt)⟫_ℝ := by
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    inner_grad_lower_bound hμ (hconv i) (hsmooth i) xb xs (Xt i)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  have hrhs : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ⟪xb - xs, gradF i (Xt i)⟫_ℝ =
      ⟪xb - xs, agentMean (stackedGrad gradF Xt)⟫_ℝ := by
    rw [Matrix.agentMean_apply, real_inner_smul_right, inner_sum]
    simp only [stackedGrad_apply]
  have hnorm_sq : ∑ i : ι, ‖Xt i - xb‖ ^ 2 = ‖Xt - consensusVec ι xb‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Optimization.consensusVec_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, hnorm_sq] at hmul
  rw [hrhs] at hmul
  have hobj : (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, f i xb - ∑ i : ι, f i xs) =
      globalObj f xb - globalObj f xs := by
    simp only [globalObj_apply]; ring
  have hcard : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * (μ_sc / 4 * ‖xb - xs‖ ^ 2)) =
      μ_sc / 4 * ‖xb - xs‖ ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  linarith

/-- Optimality-gap contraction lemma for strongly convex and `L`-smooth `ST-GT` under
`γ ≤ 1 / (11 * τ * L)`. -/
theorem lem_opt_gap {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_sc L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hμ : 0 < μ_sc) (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1 / (11 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E} (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω)
      (fun k ↦ G k ω))
    (r : ℕ) :
    let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    ∫ ω, ‖agentMean (X ((r + 1) * τ) ω) - xstar‖ ^ 2 ∂μ ≤
      (1 - γ * μ_sc * (τ : ℝ) / 2) * ∫ ω, ‖agentMean (X (r * τ) ω) - xstar‖ ^ 2 ∂μ +
      9 * γ * (τ : ℝ) * L * (Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      14 * γ ^ 3 * (τ : ℝ) ^ 3 * L * (Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ +
      γ ^ 2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ)) +
      5 * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 -
      γ * (τ : ℝ) * ∫ ω, (globalObj f (agentMean (X (r * τ) ω)) - globalObj f xstar) ∂μ := by
  intro xstar
  by_cases hnt : Nontrivial E
  · rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
    · have hmean_eq : (fun ω ↦ ‖agentMean (X ((r + 1) * τ) ω) - xstar‖ ^ 2) =
          fun ω ↦ ‖agentMean (X (r * τ) ω) - xstar‖ ^ 2 := by
        ext1 ω; have hsX := ((hstgt ω).round_step r).1
        simp only [zero_mul, mul_zero, inv_zero, zero_smul, sub_zero] at hsX
        rw [hsX, agentMean_kronIdMap_of_isBalancedConsensus (hmix.doublyStochastic r ω)]
      rw [hmean_eq]; simp
    · have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hτ_pos : 0 < (τ : ℝ) := by positivity
      have hμL : μ_sc ≤ L :=
        (strongConvexOn_globalObj hconv).le_of_hasLipschitzGrad (hasLipschitzGrad_globalObj hsmooth)
      have hγτL : γ * (τ : ℝ) * L ≤ 1 / 11 := by
        have := (le_div_iff₀ (by positivity : 0 < 11 * (τ : ℝ) * L)).mp hγ; linarith
      have hγ8 : γ ≤ 1 / (8 * (τ : ℝ) * L) := hγ.trans
        ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [mul_pos hτ_pos hL]))
      let xb : Ω → E := fun ω ↦ agentMean (X (r * τ) ω)
      let g : Ω → E := fun ω ↦ globalGrad gradF (xb ω)
      let D₀ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ
      let v : Ω → E := fun ω ↦ agentMean (D₀ ω)
      let n : Ω → E := fun ω ↦ agentMean (noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ)
      let u₀ : Ω → E := fun ω ↦ xb ω - xstar - (γ * (τ : ℝ)) • g ω
      let w : Ω → E := fun ω ↦ u₀ ω - γ • v ω
      have hdecomp : ∀ ω, agentMean (X ((r + 1) * τ) ω) - xstar = w ω - γ • n ω := fun ω ↦ by
        rw [agentMean_X_round hτ hγ_pos.ne' (fun r' ↦ hmix.doublyStochastic r' ω) (hstgt ω) r,
          ← agentMean_sum, sum_G_round_eq gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ,
          agentMean_add, agentMean_add, agentMean_smul, agentMean_stackedGrad_consensusVec]
        dsimp only [w, u₀, xb, g, v, n, D₀]; simp only [smul_add, smul_smul]; abel
      have hX_L2 := memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
      have hxb_sm : StronglyMeasurable[ℱ (r * τ)] xb := continuous_agentMean.comp_stronglyMeasurable
        (stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt (r * τ))
      have hxb_L2 := memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)
      have hg_L2 :=
        memLp_two_globalGrad_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)
      have hu₀_L2 : MemLp u₀ 2 μ := (hxb_L2.sub (memLp_const xstar)).sub (hg_L2.const_smul _)
      have hD₀_L2 := memLp_two_driftSum hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
      have hv_L2 : MemLp v 2 μ := by
        convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' hD₀_L2 using 1; ext ω; simp [v, D₀]
      have hn_L2 : MemLp n 2 μ := by
        convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' (memLp_two_noiseSum hgrad r) using 1
        ext ω; simp [n]
      have horth : ∫ ω, ⟪u₀ ω, n ω⟫_ℝ ∂μ = 0 :=
        integral_inner_agentMean_noiseSum_eq_zero hgrad r ((hxb_sm.sub stronglyMeasurable_const).sub
          (((continuous_globalGrad hsmooth).comp_stronglyMeasurable hxb_sm).const_smul _)) hu₀_L2
      let β : ℝ := γ * (τ : ℝ) * L; have hβ_pos : 0 < β := by positivity
      have hpt_split : ∀ ω, ‖agentMean (X ((r + 1) * τ) ω) - xstar‖ ^ 2 ≤ ‖w ω‖ ^ 2 -
          2 * γ * ⟪u₀ ω, n ω⟫_ℝ + γ ^ 2 * (1 + β) * ‖n ω‖ ^ 2 + γ ^ 2 * β⁻¹ * ‖v ω‖ ^ 2 :=
        fun ω ↦ by
          have hy : β⁻¹ * ‖v ω - β • n ω‖ ^ 2 =
              β⁻¹ * ‖v ω‖ ^ 2 - 2 * ⟪v ω, n ω⟫_ℝ + β * ‖n ω‖ ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ_pos.le, real_inner_smul_right]
            field_simp [hβ_pos.ne']
          have hhy : 0 ≤ β⁻¹ * ‖v ω - β • n ω‖ ^ 2 := by positivity
          have hcross := mul_le_mul_of_nonneg_left
            (by linarith : 2 * ⟪v ω, n ω⟫_ℝ ≤ β⁻¹ * ‖v ω‖ ^ 2 + β * ‖n ω‖ ^ 2) (sq_nonneg γ)
          have hin : ⟪w ω, n ω⟫_ℝ = ⟪u₀ ω, n ω⟫_ℝ - γ * ⟪v ω, n ω⟫_ℝ := by
            dsimp only [w]; rw [inner_sub_left, real_inner_smul_left]
          rw [hdecomp ω, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow,
            real_inner_smul_right, hin]; linarith
      have hw_int := (hu₀_L2.sub (hv_L2.const_smul γ)).integrable_norm_pow two_ne_zero
      have hn_int := hn_L2.integrable_norm_pow two_ne_zero
      have hv_int := hv_L2.integrable_norm_pow two_ne_zero
      have hun_int := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu₀_L2 hn_L2)
      have hint_split : ∫ ω, ‖agentMean (X ((r + 1) * τ) ω) - xstar‖ ^ 2 ∂μ ≤
          ∫ ω, ‖w ω‖ ^ 2 ∂μ + γ ^ 2 * (1 + β) * ∫ ω, ‖n ω‖ ^ 2 ∂μ +
            γ ^ 2 * β⁻¹ * ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
        have h1 : Integrable (fun ω ↦ ‖w ω‖ ^ 2 - 2 * γ * ⟪u₀ ω, n ω⟫_ℝ) μ :=
          hw_int.sub (hun_int.const_mul _)
        have h2 : Integrable (fun ω ↦ ‖w ω‖ ^ 2 - 2 * γ * ⟪u₀ ω, n ω⟫_ℝ +
            γ ^ 2 * (1 + β) * ‖n ω‖ ^ 2) μ := h1.add (hn_int.const_mul _)
        calc ∫ ω, ‖agentMean (X ((r + 1) * τ) ω) - xstar‖ ^ 2 ∂μ
            ≤ ∫ ω, (‖w ω‖ ^ 2 - 2 * γ * ⟪u₀ ω, n ω⟫_ℝ + γ ^ 2 * (1 + β) * ‖n ω‖ ^ 2 +
                γ ^ 2 * β⁻¹ * ‖v ω‖ ^ 2) ∂μ :=
              integral_mono (((memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
                ((r + 1) * τ)).sub (memLp_const xstar)).integrable_norm_pow two_ne_zero)
                (h2.add (hv_int.const_mul _)) hpt_split
          _ = ∫ ω, ‖w ω‖ ^ 2 ∂μ + γ ^ 2 * (1 + β) * ∫ ω, ‖n ω‖ ^ 2 ∂μ +
                γ ^ 2 * β⁻¹ * ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
              have hun2 := hun_int.const_mul (2 * γ)
              rw [integral_add h2 (hv_int.const_mul _), integral_add h1 (hn_int.const_mul _),
                integral_sub _ _, integral_const_mul, integral_const_mul, integral_const_mul,
                horth, mul_zero, sub_zero]
              all_goals assumption
      have hconst_L2 : MemLp (fun ω ↦ consensusVec ι (xb ω)) 2 μ := by
        convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp'
          (hX_L2 (r * τ)) using 1; ext ω; simp [xb]
      have hS_eq : ∀ ω, (τ : ℝ) • g ω + v ω =
          ∑ t ∈ Finset.range τ, agentMean (stackedGrad gradF (X (r * τ + t) ω)) := fun ω ↦ by
        dsimp only [v, D₀, g, xb]
        rw [driftSum_def, agentMean_sum, Finset.sum_congr rfl fun t _ ↦ by rw [agentMean_sub],
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul ℝ,
          agentMean_stackedGrad_consensusVec]; abel
      have hw_pt : ∀ ω, ‖w ω‖ ^ 2 ≤
          (1 - γ * μ_sc * (τ : ℝ) / 2) * ‖xb ω - xstar‖ ^ 2 -
          2 * γ * (τ : ℝ) * (globalObj f (xb ω) - globalObj f xstar) +
          γ * (L + μ_sc) * (Fintype.card ι : ℝ)⁻¹ *
            ∑ t ∈ Finset.range τ, ‖X (r * τ + t) ω - consensusVec ι (xb ω)‖ ^ 2 +
          2 * γ ^ 2 * (τ : ℝ) ^ 2 * ‖g ω‖ ^ 2 + 2 * γ ^ 2 * ‖v ω‖ ^ 2 := fun ω ↦ by
        have hw_eq : w ω = (xb ω - xstar) - γ • ((τ : ℝ) • g ω + v ω) := by
          dsimp only [w, u₀]; rw [smul_add, smul_smul]; abel
        have hsum_in : ∑ t ∈ Finset.range τ, ((globalObj f (xb ω) - globalObj f xstar) +
              μ_sc / 4 * ‖xb ω - xstar‖ ^ 2 - (L + μ_sc) / 2 * ((Fintype.card ι : ℝ)⁻¹ *
                ‖X (r * τ + t) ω - consensusVec ι (xb ω)‖ ^ 2)) ≤
            ⟪xb ω - xstar, (τ : ℝ) • g ω + v ω⟫_ℝ := by
          rw [hS_eq ω, inner_sum]
          exact Finset.sum_le_sum fun t _ ↦
            sum_inner_stackedGrad_lower_bound hμ.le hconv hsmooth (xb ω) xstar (X (r * τ + t) ω)
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum_in
        have hinner_b := mul_le_mul_of_nonneg_left hsum_in (by positivity : 0 ≤ 2 * γ)
        have hsq_b : ‖(τ : ℝ) • g ω + v ω‖ ^ 2 ≤ 2 * (τ : ℝ) ^ 2 * ‖g ω‖ ^ 2 + 2 * ‖v ω‖ ^ 2 := by
          have h1 := sq_nonneg ‖(τ : ℝ) • g ω - v ω‖
          rw [norm_add_sq_real]; rw [norm_sub_sq_real] at h1
          rw [norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow] at h1 ⊢; linarith
        have hsq_g := mul_le_mul_of_nonneg_left hsq_b (sq_nonneg γ)
        rw [hw_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow,
          real_inner_smul_right]; linarith
      have hxb_int := (hxb_L2.sub (memLp_const xstar)).integrable_norm_pow two_ne_zero
      have hobj_int := (integrable_globalObj_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad
        hstgt (r * τ)).sub (integrable_const (globalObj f xstar))
      have hdiv_int : ∀ t ∈ Finset.range τ, Integrable
          (fun ω ↦ ‖X (r * τ + t) ω - consensusVec ι (xb ω)‖ ^ 2) μ :=
        fun t _ ↦ ((hX_L2 (r * τ + t)).sub hconst_L2).integrable_norm_pow two_ne_zero
      have hdiv_sum_int := integrable_finsetSum (Finset.range τ) hdiv_int
      have hg_int := hg_L2.integrable_norm_pow two_ne_zero
      have hw_int_le : ∫ ω, ‖w ω‖ ^ 2 ∂μ ≤
          (1 - γ * μ_sc * (τ : ℝ) / 2) * ∫ ω, ‖xb ω - xstar‖ ^ 2 ∂μ -
          2 * γ * (τ : ℝ) * ∫ ω, (globalObj f (xb ω) - globalObj f xstar) ∂μ +
          γ * (L + μ_sc) * (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ,
            ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (xb ω)‖ ^ 2 ∂μ +
          2 * γ ^ 2 * (τ : ℝ) ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ + 2 * γ ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
        have ha1 := hxb_int.const_mul (1 - γ * μ_sc * (τ : ℝ) / 2)
        have ha2 := hobj_int.const_mul (2 * γ * (τ : ℝ))
        have ha := ha1.sub ha2
        have hb := ha.add (hdiv_sum_int.const_mul (γ * (L + μ_sc) * (Fintype.card ι : ℝ)⁻¹))
        have hc := hb.add (hg_int.const_mul (2 * γ ^ 2 * (τ : ℝ) ^ 2))
        calc ∫ ω, ‖w ω‖ ^ 2 ∂μ
            ≤ ∫ ω, ((1 - γ * μ_sc * (τ : ℝ) / 2) * ‖xb ω - xstar‖ ^ 2 -
                2 * γ * (τ : ℝ) * (globalObj f (xb ω) - globalObj f xstar) +
                γ * (L + μ_sc) * (Fintype.card ι : ℝ)⁻¹ *
                  ∑ t ∈ Finset.range τ, ‖X (r * τ + t) ω - consensusVec ι (xb ω)‖ ^ 2 +
                2 * γ ^ 2 * (τ : ℝ) ^ 2 * ‖g ω‖ ^ 2 + 2 * γ ^ 2 * ‖v ω‖ ^ 2) ∂μ :=
              integral_mono hw_int (hc.add (hv_int.const_mul _)) hw_pt
          _ = (1 - γ * μ_sc * (τ : ℝ) / 2) * ∫ ω, ‖xb ω - xstar‖ ^ 2 ∂μ -
              2 * γ * (τ : ℝ) * ∫ ω, (globalObj f (xb ω) - globalObj f xstar) ∂μ +
              γ * (L + μ_sc) * (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ,
                ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (xb ω)‖ ^ 2 ∂μ +
              2 * γ ^ 2 * (τ : ℝ) ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ + 2 * γ ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
              rw [integral_add _ (hv_int.const_mul _), integral_add _ (hg_int.const_mul _),
                integral_add _ (hdiv_sum_int.const_mul _), integral_sub _ _,
                integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
                integral_const_mul, integral_finsetSum (Finset.range τ) hdiv_int]
              all_goals assumption
      let EX : ℝ := ∫ ω, ‖X (r * τ) ω - consensusVec ι (xb ω)‖ ^ 2 ∂μ
      let EY : ℝ := ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ
      let EG : ℝ := ∫ ω, ‖g ω‖ ^ 2 ∂μ
      let ΔF : ℝ := ∫ ω, (globalObj f (xb ω) - globalObj f xstar) ∂μ
      let EDiv : ℝ := (Fintype.card ι : ℝ)⁻¹ *
        ∑ t ∈ Finset.range τ, ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (xb ω)‖ ^ 2 ∂μ
      have hEDiv_nn : 0 ≤ EDiv := mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      have hn_scaled : γ ^ 2 * (1 + β) * ∫ ω, ‖n ω‖ ^ 2 ∂μ ≤ γ ^ 2 * ((τ : ℝ) * σ ^ 2 /
          (Fintype.card ι : ℝ)) + γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (integral_norm_agentMean_noiseSum_sq_le hτ hsmooth
          hX₀_meas hmix hgrad hstgt r) (by positivity : 0 ≤ γ ^ 2 * (1 + β))
        have h2 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr
          Fintype.card_pos) : (Fintype.card ι : ℝ)⁻¹ ≤ 1)
          (by positivity : 0 ≤ γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2)
        have hid : γ ^ 2 * β * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ)) =
            (γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2) * (Fintype.card ι : ℝ)⁻¹ := by dsimp only [β]; ring
        linarith
      have hv_le : ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤ (τ : ℝ) * L ^ 2 * EDiv := by
        have hv1 : ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ)⁻¹ * ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ := by
          rw [← integral_const_mul]
          exact integral_mono hv_int ((hD₀_L2.integrable_norm_pow two_ne_zero).const_mul _)
            fun ω ↦ (le_inv_mul_iff₀ hn_pos).mpr (norm_agentMean_sq_le (D₀ ω))
        have hv2 := mul_le_mul_of_nonneg_left (integral_norm_driftSum_sq_le hτ hsmooth hX₀_meas
          hX₀_L2 hmix hgrad hstgt r) (inv_nonneg.mpr hn_pos.le)
        exact hv1.trans (hv2.trans_eq (by dsimp only [EDiv, xb]; ring))
      have hdiv_coeff : γ * (L + μ_sc) * EDiv + (2 * γ ^ 2 + γ ^ 2 * β⁻¹) * ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤
          (35 / 11 : ℝ) * γ * L * EDiv := by
        have hv1 := mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ 2 * γ ^ 2 + γ ^ 2 * β⁻¹)
        have hvc : (2 * γ ^ 2 + γ ^ 2 * β⁻¹) * ((τ : ℝ) * L ^ 2) =
            γ * L * (2 * (γ * (τ : ℝ) * L) + 1) := by
          dsimp only [β]; field_simp [hγ_pos.ne', hτ_pos.ne', hL.ne']
        have hm1 : (2 * γ ^ 2 + γ ^ 2 * β⁻¹) * ((τ : ℝ) * L ^ 2 * EDiv) ≤
            (13 / 11 : ℝ) * γ * L * EDiv := by
          rw [← mul_assoc, hvc]; nlinarith only [hγτL, mul_nonneg (mul_pos hγ_pos hL).le hEDiv_nn]
        nlinarith only [hμL, mul_nonneg hγ_pos.le hEDiv_nn, hv1, hm1]
      have hCD_scaled : (35 / 11 : ℝ) * γ * L * EDiv ≤
          9 * γ * (τ : ℝ) * L * (Fintype.card ι : ℝ)⁻¹ * EX +
          14 * γ ^ 3 * (τ : ℝ) ^ 3 * L * (Fintype.card ι : ℝ)⁻¹ * EY +
          (175 / 22 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 3 * L * EG +
          (105 / 44 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (client_divergence_tight hτ hL hγ₀ hγ8 hsmooth hX₀_meas
          hX₀_L2 hmix hgrad hstgt r) (by positivity : 0 ≤ (35 / 11 : ℝ) * γ * L)
        have hnn1 : 0 ≤ γ * (τ : ℝ) * L * (Fintype.card ι : ℝ)⁻¹ * EX := by positivity
        have hnn2 : 0 ≤ γ ^ 3 * (τ : ℝ) ^ 3 * L * (Fintype.card ι : ℝ)⁻¹ * EY := by positivity
        dsimp only [EDiv, EX, EY, EG, xb] at h1 hnn1 hnn2 ⊢; linarith
      have hsig_le : (105 / 44 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 +
          γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 ≤ 5 * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 := by
        linarith only [show (0 : ℝ) ≤ γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 by positivity]
      have hEG_le : EG ≤ 2 * L * ΔF := (integral_mono hg_int (hobj_int.const_mul _) fun ω ↦
        (hasLipschitzGrad_globalObj hsmooth).norm_grad_sq_le_two_mul_sub_of_isMin
          (isMinOn_globalMinimizer hμ hL hconv hsmooth) (xb ω)).trans_eq (integral_const_mul _ _)
      have hobj_le : -2 * γ * (τ : ℝ) * ΔF + (2 * γ ^ 2 * (τ : ℝ) ^ 2 +
          (175 / 22 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 3 * L) * EG ≤ -(γ * (τ : ℝ) * ΔF) := by
        have h1 := mul_le_mul_of_nonneg_left hEG_le (by positivity :
          0 ≤ 2 * γ ^ 2 * (τ : ℝ) ^ 2 + (175 / 22 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 3 * L)
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ γ * (τ : ℝ) * L) hγτL 2
        have hΔ : 0 ≤ ΔF := integral_nonneg fun ω ↦
          sub_nonneg.mpr (isMinOn_globalMinimizer hμ hL hconv hsmooth (mem_univ (xb ω)))
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hγτL, hsq] :
          4 * (γ * (τ : ℝ) * L) + (175 / 11 : ℝ) * (γ * (τ : ℝ) * L) ^ 2 ≤ 1)
          (mul_nonneg (mul_nonneg hγ₀ hτ_pos.le) hΔ)
        have hid : (2 * γ ^ 2 * (τ : ℝ) ^ 2 + (175 / 22 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 3 * L) *
            (2 * L * ΔF) = (4 * (γ * (τ : ℝ) * L) + (175 / 11 : ℝ) * (γ * (τ : ℝ) * L) ^ 2) *
              (γ * (τ : ℝ) * ΔF) := by ring
        linarith
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0_E : ∀ x y : E, ‖x - y‖ ^ 2 = 0 := fun x y ↦ by
      rw [Subsingleton.elim x y, sub_self, norm_zero, zero_pow two_ne_zero]
    have h0_Pi : ∀ Z : PiLp 2 fun _ : ι ↦ E, ‖Z‖ ^ 2 = 0 := fun Z ↦ by
      rw [show Z = 0 from by ext i; exact Subsingleton.elim _ _, norm_zero, zero_pow two_ne_zero]
    have h0_f : ∀ x : E, globalObj f x - globalObj f xstar = 0 :=
      fun x ↦ by rw [Subsingleton.elim x xstar, sub_self]
    simp only [h0_E, h0_Pi, h0_f, integral_zero, mul_zero, add_zero, zero_add, sub_zero]; positivity

end OptimalityGap

/-! ### 3. Strongly Convex Linear Convergence Theorems -/

section StronglyConvexConvergence

private lemma integral_lyapunovV_eq {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) {f : ι → E → ℝ}
    {gradF : ι → E → E} (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω)
      (fun k ↦ G k ω))
    (xstar : E) (k : ℕ) :
    ∫ ω, lyapunovV gradF xstar γ τ L ρ (X k ω) (Y k ω) (G k ω) ∂μ =
      ∫ ω, ‖agentMean (X k ω) - xstar‖ ^ 2 ∂μ +
        lyapunovCx ι γ τ L ρ *
          ∫ ω, ‖X k ω - consensusVec ι (agentMean (X k ω))‖ ^ 2 ∂μ +
        lyapunovCy ι γ τ L ρ *
          ∫ ω, ‖upsilon gradF (X k ω) (Y k ω) (G k ω)‖ ^ 2 ∂μ := by
  have h1 := ((memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).sub
    (memLp_const xstar)).integrable_norm_pow two_ne_zero
  have h2 := (memLp_two_consensusErr hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
    k).integrable_norm_pow two_ne_zero
  have h3 := (memLp_two_upsilon hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).integrable_norm_pow
    two_ne_zero
  have h12 := h1.add (h2.const_mul (lyapunovCx ι γ τ L ρ))
  simp only [lyapunovV_apply]
  rw [integral_add _ (h3.const_mul _), integral_add _ (h2.const_mul _),
    integral_const_mul, integral_const_mul]
  all_goals assumption

/-- Per-round Lyapunov contraction theorem for strongly convex `ST-GT` with contraction factor
`1 - min (γ * μ_sc * τ / 2) ((1 - ρ) / 8)` under `γ ≤ (1 - ρ) ^ 2 / (439 * τ * L)`. -/
theorem thm_sc_tau {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_sc L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hμ : 0 < μ_sc) (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E} (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω)
      (fun k ↦ G k ω))
    (r : ℕ) :
    let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    ∫ ω, lyapunovV gradF xstar γ τ L ρ (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
        (G ((r + 1) * τ) ω) ∂μ ≤
      (1 - min (γ * μ_sc * (τ : ℝ) / 2) ((1 - ρ) / 8)) *
        ∫ ω, lyapunovV gradF xstar γ τ L ρ (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω) ∂μ +
      γ ^ 2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ)) +
      (5 + 240 * ρ / (1 - ρ) + 24892 / (1 - ρ) ^ 3) * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 := by
  intro xstar
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_pos : 0 < (τ : ℝ) := by positivity
  have hρ_nn := hmix.rho_nonneg; have hρ_lt1 := hmix.rho_lt_one
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have h1ρ_sq : (1 - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ_nn, hρ_lt1]
  have hγτL : γ * (τ : ℝ) * L ≤ (1 - ρ) ^ 2 / 439 := by
    have := (le_div_iff₀ (by positivity : 0 < 439 * (τ : ℝ) * L)).mp hγ; linarith
  have hγτL_sq : (γ * (τ : ℝ) * L) ^ 2 ≤ (1 - ρ) ^ 4 / 192721 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ γ * (τ : ℝ) * L) hγτL 2; linarith
  have hγ11 : γ ≤ 1 / (11 * (τ : ℝ) * L) := hγ.trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [mul_pos hτ_pos hL]))
  have hγ8 : γ ≤ 1 / (8 * (τ : ℝ) * L) := hγ.trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [mul_pos hτ_pos hL]))
  have hγ12 : γ ≤ (1 - ρ) / (12 * (τ : ℝ) * L) := by
    refine hγ.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have := mul_le_mul_of_nonneg_right (by nlinarith only [h1ρ_pos, hρ_nn] :
      (1 - ρ) ^ 2 * 12 ≤ (1 - ρ) * 439) (by positivity : 0 ≤ (τ : ℝ) * L); linarith
  have hγ_sqrt : 11 * Real.sqrt ρ * γ * (τ : ℝ) * L ≤ 1 - ρ := by
    have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hρ_lt1.le)
      (by positivity : 0 ≤ 11 * γ * (τ : ℝ) * L)
    have h2 : 11 * ((1 - ρ) ^ 2 / 439) ≤ 1 - ρ := by nlinarith only [h1ρ_pos, hρ_nn]
    linarith only [h1, h2, hγτL]
  let cx := lyapunovCx ι γ τ L ρ; let cy := lyapunovCy ι γ τ L ρ
  have hcx_nn : 0 ≤ cx := lyapunovCx_nonneg ι τ hγ₀ hL.le hρ_lt1
  have hcy_nn : 0 ≤ cy := lyapunovCy_nonneg ι τ hγ₀ hL.le hρ_lt1
  let EO1 : ℝ := ∫ ω, ‖agentMean (X ((r + 1) * τ) ω) - xstar‖ ^ 2 ∂μ
  let EX1 : ℝ := ∫ ω, ‖X ((r + 1) * τ) ω - consensusVec ι (agentMean (X ((r + 1) * τ) ω))‖ ^ 2 ∂μ
  let EY1 : ℝ := ∫ ω, ‖upsilon gradF (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
    (G ((r + 1) * τ) ω)‖ ^ 2 ∂μ
  let EO : ℝ := ∫ ω, ‖agentMean (X (r * τ) ω) - xstar‖ ^ 2 ∂μ
  let EX : ℝ := ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let EY : ℝ := ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ
  let EG : ℝ := ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let ΔF : ℝ := ∫ ω, (globalObj f (agentMean (X (r * τ) ω)) - globalObj f xstar) ∂μ
  let α : ℝ := min (γ * μ_sc * (τ : ℝ) / 2) ((1 - ρ) / 8)
  let s₀ : ℝ := γ ^ 2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ))
  let s₁ : ℝ := 5 * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2
  let s₂ : ℝ := (5 + 240 * ρ / (1 - ρ) + 24892 / (1 - ρ) ^ 3) * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2
  let cEX : ℝ := 9 * γ * (τ : ℝ) * L * (Fintype.card ι : ℝ)⁻¹ +
    cy * (27 * (1 + ρ) * L ^ 2 / (1 - ρ)) - (1 - ρ) / 8 * cx
  let cEY : ℝ := 14 * γ ^ 3 * (τ : ℝ) ^ 3 * L * (Fintype.card ι : ℝ)⁻¹ +
    cx * (5 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2) - (1 - ρ) / 8 * cy
  let cEG : ℝ := cx * (9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ)) +
    cy * (8 * (1 + ρ) / (1 - ρ) * (Fintype.card ι : ℝ))
  let rO : ℝ := (1 - γ * μ_sc * (τ : ℝ) / 2) * EO + 9 * γ * (τ : ℝ) * L *
    (Fintype.card ι : ℝ)⁻¹ * EX + 14 * γ ^ 3 * (τ : ℝ) ^ 3 * L * (Fintype.card ι : ℝ)⁻¹ * EY +
    s₀ + s₁ - γ * (τ : ℝ) * ΔF
  let rX : ℝ := (3 + ρ) / 4 * EX + 5 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * EY +
    3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 +
    9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * EG
  let rY : ℝ := (3 + ρ) / 4 * EY + 27 * (1 + ρ) * L ^ 2 / (1 - ρ) * EX +
    8 * (1 + ρ) / (1 - ρ) * (Fintype.card ι : ℝ) * EG +
    7 * (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ))
  have hopt : EO1 ≤ rO :=
    lem_opt_gap hτ hμ hL hγ₀ hγ11 hconv hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
  have hcons_c : cx * EX1 ≤ cx * rX := mul_le_mul_of_nonneg_left
    (lem_cons_err hτ hL hγ₀ hγ8 hγ_sqrt hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r) hcx_nn
  have htrack_c : cy * EY1 ≤ cy * rY := mul_le_mul_of_nonneg_left
    (lem_tracking_err hτ hL hγ₀ hγ12 hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r) hcy_nn
  have hEX_nn : 0 ≤ EX := integral_nonneg fun _ ↦ sq_nonneg _
  have hEY_nn : 0 ≤ EY := integral_nonneg fun _ ↦ sq_nonneg _
  have hΔF_nn : 0 ≤ ΔF := integral_nonneg fun ω ↦
    sub_nonneg.mpr (isMinOn_globalMinimizer hμ hL hconv hsmooth (mem_univ _))
  have hα_O : (1 - γ * μ_sc * (τ : ℝ) / 2) * EO ≤ (1 - α) * EO := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left _ _) 1) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hα_XY : (3 + ρ) / 4 ≤ (1 - α) - (1 - ρ) / 8 := by
    have := min_le_right (γ * μ_sc * (τ : ℝ) / 2) ((1 - ρ) / 8); dsimp only [α]; linarith
  have hα_X : cx * ((3 + ρ) / 4 * EX) ≤ (1 - α) * (cx * EX) - (1 - ρ) / 8 * (cx * EX) := by
    have := mul_le_mul_of_nonneg_right hα_XY (mul_nonneg hcx_nn hEX_nn); linarith
  have hα_Y : cy * ((3 + ρ) / 4 * EY) ≤ (1 - α) * (cy * EY) - (1 - ρ) / 8 * (cy * EY) := by
    have := mul_le_mul_of_nonneg_right hα_XY (mul_nonneg hcy_nn hEY_nn); linarith
  have hrat4 : (γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 4 ≤ 1 / 192721 := by
    rw [div_le_div_iff₀ (pow_pos h1ρ_pos 4) (by norm_num)]; linarith
  have he₁ : cEX ≤ 0 := by
    have h1 : cEX = (γ * (τ : ℝ) * L * (Fintype.card ι : ℝ)⁻¹) *
        (96012 * (1 + ρ) * ((γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 4) - 1) := by
      dsimp only [cEX, cx, cy, lyapunovCx, lyapunovCy]; field_simp [hn_pos.ne', h1ρ_pos.ne']; ring
    have h2 := (mul_le_mul_of_nonneg_right (by linarith only [hρ_lt1] : 96012 * (1 + ρ) ≤ 192024)
      (by positivity : 0 ≤ (γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 4)).trans
      (mul_le_mul_of_nonneg_left hrat4 (by norm_num : (0 : ℝ) ≤ 192024))
    rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h2])
  have he₂ : cEY ≤ 0 := by
    have h1 : cEY = (γ ^ 3 * (τ : ℝ) ^ 3 * L / ((Fintype.card ι : ℝ) * (1 - ρ) ^ 2)) *
        (14 * (1 - ρ) ^ 2 + 400 * ρ - 889 / 2) := by
      dsimp only [cEY, cx, cy, lyapunovCx, lyapunovCy]; field_simp [hn_pos.ne', h1ρ_pos.ne']; ring
    rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by nlinarith only [h1ρ_sq, hρ_lt1])
  have hEG_le : EG ≤ 2 * L * ΔF := (integral_mono
    ((memLp_two_globalGrad_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
      (r * τ)).integrable_norm_pow two_ne_zero)
    (((integrable_globalObj_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
      (r * τ)).sub (integrable_const _)).const_mul _) fun ω ↦
    (hasLipschitzGrad_globalObj hsmooth).norm_grad_sq_le_two_mul_sub_of_isMin
      (isMinOn_globalMinimizer hμ hL hconv hsmooth) _).trans_eq (integral_const_mul _ _)
  have he₃ : cEG * EG - γ * (τ : ℝ) * ΔF ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_left hEG_le (by positivity : 0 ≤ cEG)
    have hid : cEG * (2 * L * ΔF) - γ * (τ : ℝ) * ΔF = (γ * (τ : ℝ) * ΔF) *
        (1440 * ρ * ((γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 2) +
          56896 * (1 + ρ) * ((γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 4) - 1) := by
      dsimp only [cEG, cx, cy, lyapunovCx, lyapunovCy]; field_simp [hn_pos.ne', h1ρ_pos.ne']; ring
    have hrat2 : (γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 2 ≤ 1 / 192721 := by
      have : (1 - ρ) ^ 4 ≤ (1 - ρ) ^ 2 := by nlinarith only [h1ρ_sq, sq_nonneg (1 - ρ)]
      rw [div_le_div_iff₀ (sq_pos_of_pos h1ρ_pos) (by norm_num)]; linarith
    have h1 := (mul_le_mul_of_nonneg_right (by linarith only [hρ_lt1] : 1440 * ρ ≤ 1440)
      (by positivity : 0 ≤ (γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 2)).trans
      (mul_le_mul_of_nonneg_left hrat2 (by norm_num : (0 : ℝ) ≤ 1440))
    have h2 := (mul_le_mul_of_nonneg_right (by linarith only [hρ_lt1] : 56896 * (1 + ρ) ≤ 113792)
      (by positivity : 0 ≤ (γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 4)).trans
      (mul_le_mul_of_nonneg_left hrat4 (by norm_num : (0 : ℝ) ≤ 113792))
    have hle := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ γ * (τ : ℝ) * ΔF)
      (by linarith only [h1, h2] : 1440 * ρ * ((γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 2) +
        56896 * (1 + ρ) * ((γ * (τ : ℝ) * L) ^ 2 / (1 - ρ) ^ 4) - 1 ≤ 0)
    linarith
  have hnoise_eq : s₀ + s₁ + cx * (3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2) +
      cy * (7 * (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ))) = s₀ + s₂ := by
    dsimp only [s₀, s₁, s₂, cx, cy, lyapunovCx, lyapunovCy]
    field_simp [hn_pos.ne', hτ_pos.ne', h1ρ_pos.ne']; ring
  have hdiff : ((1 - α) * (EO + cx * EX + cy * EY) + s₀ + s₂) - (rO + cx * rX + cy * rY) =
      ((1 - α) * EO - (1 - γ * μ_sc * (τ : ℝ) / 2) * EO) +
      ((1 - α) * (cx * EX) - (1 - ρ) / 8 * (cx * EX) - cx * ((3 + ρ) / 4 * EX)) +
      ((1 - α) * (cy * EY) - (1 - ρ) / 8 * (cy * EY) - cy * ((3 + ρ) / 4 * EY)) -
      cEX * EX - cEY * EY - (cEG * EG - γ * (τ : ℝ) * ΔF) +
      (s₀ + s₂ - (s₀ + s₁ + cx * (3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2) +
        cy * (7 * (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ))))) := by
    dsimp only [rO, rX, rY, cEX, cEY, cEG, s₀, s₁, s₂]; ring
  rw [integral_lyapunovV_eq hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt xstar ((r + 1) * τ),
    integral_lyapunovV_eq hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt xstar (r * τ)]
  change EO1 + cx * EX1 + cy * EY1 ≤ (1 - α) * (EO + cx * EX + cy * EY) + s₀ + s₂
  linarith only [hopt, hcons_c, htrack_c, hdiff, hα_O, hα_X, hα_Y,
    mul_nonpos_of_nonpos_of_nonneg he₁ hEX_nn, mul_nonpos_of_nonpos_of_nonneg he₂ hEY_nn,
    he₃, hnoise_eq]

/-- Theorem 1 (`Eq_thm_sc_conv`, repaired): round-to-round strongly convex linear convergence of
`ST-GT` with contraction factor `1 - min (μ_sc * γ / 2) ((1 - ρ) / 8)` under
`γ ≤ (1 - ρ) ^ 2 / (439 * τ * L)`. -/
theorem thm_sc {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_sc L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hμ : 0 < μ_sc) (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E} (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω)
      (fun k ↦ G k ω))
    (r : ℕ) :
    let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    ∫ ω, lyapunovV gradF xstar γ τ L ρ (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
        (G ((r + 1) * τ) ω) ∂μ ≤
      (1 - min (μ_sc * γ / 2) ((1 - ρ) / 8)) *
        ∫ ω, lyapunovV gradF xstar γ τ L ρ (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω) ∂μ +
      γ ^ 2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ)) +
      (5 + 240 * ρ / (1 - ρ) + 24892 / (1 - ρ) ^ 3) * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 := by
  intro xstar
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hrate : 1 - min (γ * μ_sc * (τ : ℝ) / 2) ((1 - ρ) / 8) ≤
      1 - min (μ_sc * γ / 2) ((1 - ρ) / 8) :=
    sub_le_sub_left (min_le_min_right _ (by nlinarith only [hτ1, mul_nonneg hμ.le hγ₀])) 1
  have hV_nn : 0 ≤ ∫ ω, lyapunovV gradF xstar γ τ L ρ (X (r * τ) ω) (Y (r * τ) ω)
      (G (r * τ) ω) ∂μ :=
    integral_nonneg fun ω ↦ lyapunovV_nonneg gradF xstar τ hγ₀ hL.le hmix.rho_lt_one _ _ _
  linarith [thm_sc_tau hτ hμ hL hγ₀ hγ hconv hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r,
    mul_le_mul_of_nonneg_right hrate hV_nn]

/-- Exact linear convergence specialization of `thm_sc` in the noiseless regime (`σ = 0`). -/
theorem thm_sc_noiseless {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_sc L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hμ : 0 < μ_sc) (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L))
    (hσ : σ = 0) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω)
      (fun k ↦ G k ω))
    (r : ℕ) :
    let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    ∫ ω, lyapunovV gradF xstar γ τ L ρ (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
        (G ((r + 1) * τ) ω) ∂μ ≤
      (1 - min (μ_sc * γ / 2) ((1 - ρ) / 8)) *
        ∫ ω, lyapunovV gradF xstar γ τ L ρ (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω) ∂μ := by
  simpa [hσ] using thm_sc hτ hμ hL hγ₀ hγ hconv hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r

end StronglyConvexConvergence

end Papers.arxiv_2512_01732
