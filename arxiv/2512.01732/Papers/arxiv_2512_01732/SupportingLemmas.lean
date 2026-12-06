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

public import Papers.arxiv_2512_01732.StochasticBounds

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Within-Period Client Divergence and Consensus Contraction

Formalization of the supporting drift, within-period client-divergence (`client_divergence_tight`,
`lem_client_diver`), and round-to-round consensus error contraction (`lem_cons_err`,
`lem_cons_err_of_rho_pos`) inequalities for Spatio-Temporal Gradient Tracking (`ST-GT`) in Yan
Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *Beyond Scaffold: A Unified
Spatio-Temporal Gradient Tracking Method* (`arXiv:2512.01732v1`). None of these results assumes
strong convexity, allowing direct reuse in both the strongly convex and nonconvex convergence
analyses. All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Hilbert-Space, Drift-Sum, and Geometric-Series Helpers -/

section Helpers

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

private lemma norm_sub_sq_le_young {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) {β : ℝ} (hβ : 0 < β) :
    ‖u - v‖ ^ 2 ≤ (1 + β) * ‖u‖ ^ 2 + (1 + β⁻¹) * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_young u (-v) hβ

private lemma norm_add_three_sq_le {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) : ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖a - c‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖b - c‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h1 h2 h3
  have hsum : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪a, c⟫_ℝ + 2 * ⟪b, c⟫_ℝ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    ring
  linarith

private lemma norm_finset_sum_sq_le {κ H : Type*} [SeminormedAddCommGroup H]
    (s : Finset κ) (v : κ → H) :
    ‖∑ t ∈ s, v t‖ ^ 2 ≤ (s.card : ℝ) * ∑ t ∈ s, ‖v t‖ ^ 2 := by
  calc ‖∑ t ∈ s, v t‖ ^ 2
      ≤ (∑ t ∈ s, ‖v t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
    _ ≤ (s.card : ℝ) * ∑ t ∈ s, ‖v t‖ ^ 2 := sq_sum_le_card_mul_sum_sq

private lemma integral_norm_sub_smul_sq_of_inner_zero {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (horth : ∫ ω, ⟪U ω, V ω⟫_ℝ ∂μ = 0) (c : ℝ) :
    ∫ ω, ‖U ω - c • V ω‖ ^ 2 ∂μ =
      ∫ ω, ‖U ω‖ ^ 2 ∂μ + c ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU.integrable_norm_pow two_ne_zero
  have hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV.integrable_norm_pow two_ne_zero
  have hUV_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)
  have hsub_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2 - 2 * c * ⟪U ω, V ω⟫_ℝ) μ :=
    hU_int.sub (hUV_int.const_mul (2 * c))
  have hpt : (fun ω ↦ ‖U ω - c • V ω‖ ^ 2) =
      fun ω ↦ (‖U ω‖ ^ 2 - 2 * c * ⟪U ω, V ω⟫_ℝ) + c ^ 2 * ‖V ω‖ ^ 2 := by
    ext ω
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hpt, integral_add hsub_int (hV_int.const_mul (c ^ 2)),
    integral_sub hU_int (hUV_int.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    horth, mul_zero, sub_zero]

private lemma integral_norm_sub_sq_le_young {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) {β : ℝ} (hβ : 0 < β) :
    ∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ ≤
      (1 + β) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU.integrable_norm_pow two_ne_zero
  have hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV.integrable_norm_pow two_ne_zero
  have hUV_int : Integrable (fun ω ↦ ‖U ω - V ω‖ ^ 2) μ :=
    (hU.sub hV).integrable_norm_pow two_ne_zero
  calc ∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((1 + β) * ‖U ω‖ ^ 2 + (1 + β⁻¹) * ‖V ω‖ ^ 2) ∂μ :=
        integral_mono hUV_int ((hU_int.const_mul _).add (hV_int.const_mul _))
          fun ω ↦ norm_sub_sq_le_young (U ω) (V ω) hβ
    _ = (1 + β) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
        rw [integral_add (hU_int.const_mul _) (hV_int.const_mul _),
          integral_const_mul, integral_const_mul]

/-- Pointwise squared-norm bound on `driftSum` via `L`-smoothness. -/
theorem norm_driftSum_sq_le {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    (X : ℕ → PiLp 2 fun _ : ι ↦ E) (r τ : ℕ) :
    ‖driftSum gradF X r τ‖ ^ 2 ≤ (τ : ℝ) * L ^ 2 *
      ∑ t ∈ Finset.range τ, ‖X (r * τ + t) - consensusVec ι (agentMean (X (r * τ)))‖ ^ 2 := by
  rw [driftSum_def]
  calc ‖∑ t ∈ Finset.range τ, (stackedGrad gradF (X (r * τ + t)) -
          stackedGrad gradF (consensusVec ι (agentMean (X (r * τ)))))‖ ^ 2
      ≤ ((Finset.range τ).card : ℝ) * ∑ t ∈ Finset.range τ,
          ‖stackedGrad gradF (X (r * τ + t)) -
            stackedGrad gradF (consensusVec ι (agentMean (X (r * τ))))‖ ^ 2 :=
        norm_finset_sum_sq_le (Finset.range τ) _
    _ ≤ (τ : ℝ) * ∑ t ∈ Finset.range τ,
          (L * ‖X (r * τ + t) - consensusVec ι (agentMean (X (r * τ)))‖) ^ 2 := by
        rw [Finset.card_range]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg τ)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_stackedGrad_sub_le hsmooth _ _) 2
    _ = (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ,
          ‖X (r * τ + t) - consensusVec ι (agentMean (X (r * τ)))‖ ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum, mul_assoc]

/-- Expected squared-norm bound on `driftSum` in terms of within-period client divergence. -/
theorem integral_norm_driftSum_sq_le {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    ∫ ω, ‖driftSum gradF (fun k ↦ X k ω) r τ‖ ^ 2 ∂μ ≤
      (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ := by
  have hX_L2 := memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
  have hconst_L2 : MemLp (fun ω ↦ consensusVec ι (agentMean (X (r * τ) ω))) 2 μ := by
    convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp' (hX_L2 (r * τ)) using 1
    ext ω; simp
  have hint_t : ∀ t ∈ Finset.range τ, Integrable
      (fun ω ↦ ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2) μ :=
    fun t _ ↦ ((hX_L2 (r * τ + t)).sub hconst_L2).integrable_norm_pow two_ne_zero
  have hd_int : Integrable (fun ω ↦ ‖driftSum gradF (fun k ↦ X k ω) r τ‖ ^ 2) μ :=
    (memLp_two_driftSum hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r).integrable_norm_pow
      two_ne_zero
  calc ∫ ω, ‖driftSum gradF (fun k ↦ X k ω) r τ‖ ^ 2 ∂μ
      ≤ ∫ ω, ((τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ,
          ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2) ∂μ :=
        integral_mono hd_int ((integrable_finsetSum (Finset.range τ) hint_t).const_mul _)
          fun ω ↦ norm_driftSum_sq_le hsmooth (fun k ↦ X k ω) r τ
    _ = (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range τ,
          ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum (Finset.range τ) hint_t]

private lemma exp_le_one_add_add_three_fourths_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 137 / 128) :
    Real.exp x ≤ 1 + x + (3 / 4) * x ^ 2 := by
  have hb := Real.exp_bound' (x := x / 2) (by linarith) (by linarith) (n := 4) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, zero_add, pow_zero, pow_one, Nat.cast_one, div_one] at hb
  norm_num at hb
  have hexp : Real.exp x = Real.exp (x / 2) ^ 2 := by
    conv_lhs => rw [show x = x / 2 + x / 2 by ring]
    rw [Real.exp_add, sq]
  let P : ℝ := 1 + x / 2 + x ^ 2 / 8 + x ^ 3 / 48 + 5 * x ^ 4 / 1536
  have hb' : Real.exp (x / 2) ≤ P := by dsimp [P]; linarith
  have hsq : Real.exp x ≤ P ^ 2 := by
    rw [hexp]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hb' 2
  let Q : ℝ := 1 / 2 + x / 6 + 11 * x ^ 2 / 256 + 13 * x ^ 3 / 1536 +
    23 * x ^ 4 / 18432 + 5 * x ^ 5 / 36864 + 25 * x ^ 6 / 2359296
  have hPQ : P ^ 2 = 1 + x + x ^ 2 * Q := by dsimp [P, Q]; ring
  have hx2 : x ^ 2 ≤ (137 / 128) ^ 2 := pow_le_pow_left₀ hx₀ hx₁ 2
  have hx3 : x ^ 3 ≤ (137 / 128) ^ 3 := pow_le_pow_left₀ hx₀ hx₁ 3
  have hx4 : x ^ 4 ≤ (137 / 128) ^ 4 := pow_le_pow_left₀ hx₀ hx₁ 4
  have hx5 : x ^ 5 ≤ (137 / 128) ^ 5 := pow_le_pow_left₀ hx₀ hx₁ 5
  have hx6 : x ^ 6 ≤ (137 / 128) ^ 6 := pow_le_pow_left₀ hx₀ hx₁ 6
  have hQ : Q ≤ 3 / 4 := by dsimp [Q]; linarith
  have hmul : x ^ 2 * Q ≤ (3 / 4) * x ^ 2 := by nlinarith [sq_nonneg x]
  linarith

private lemma unroll_affine_rec {d : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q) {τ : ℕ}
    (hstep : ∀ s, s + 1 < τ → d (s + 1) ≤ q * d s + C) :
    ∀ t, t < τ → d t ≤ q ^ t * d 0 + C * ∑ s ∈ Finset.range t, q ^ s := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := hstep t ht
    have h2 := ih (Nat.lt_of_succ_lt ht)
    have hmul : q * d t ≤ q * (q ^ t * d 0 + C * ∑ s ∈ Finset.range t, q ^ s) :=
      mul_le_mul_of_nonneg_left h2 hq
    have hsum : ∑ s ∈ Finset.range (t + 1), q ^ s = 1 + q * ∑ s ∈ Finset.range t, q ^ s := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ pow_succ' q s
    rw [pow_succ', hsum]
    linarith

private lemma client_div_geom_bounds {τ : ℕ} (hτ : 2 ≤ τ) {γ L : ℝ} (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1 / (8 * (τ : ℝ) * L)) :
    let q := 1 + (τ : ℝ)⁻¹ + 3 * (1 + (τ : ℝ)) * γ ^ 2 * L ^ 2
    (∑ t ∈ Finset.range τ, q ^ t ≤ 2 * (τ : ℝ)) ∧
    (∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s ≤ (3 / 4) * (τ : ℝ) ^ 2) ∧
    (3 * (1 + (τ : ℝ)) * (∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s) ≤
      (5 / 2) * (τ : ℝ) ^ 3) := by
  intro q
  have hτ_pos : 0 < (τ : ℝ) := by positivity
  have hτ_ge2 : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hγL : γ * (τ : ℝ) * L ≤ 1 / 8 := by
    have hden : 0 < 8 * (τ : ℝ) * L := by positivity
    have := (le_div_iff₀ hden).mp hγ
    linarith
  have hγL_sq : γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ 1 / 64 := by
    have hnn : 0 ≤ γ * (τ : ℝ) * L := by positivity
    have hsq := pow_le_pow_left₀ hnn hγL 2
    linarith
  let x : ℝ := (τ : ℝ) * (q - 1)
  have hq1_pos : 0 < q - 1 := by
    have hnn : 0 ≤ 3 * (1 + (τ : ℝ)) * γ ^ 2 * L ^ 2 := by positivity
    have hinv : 0 < (τ : ℝ)⁻¹ := inv_pos.mpr hτ_pos
    dsimp [q]; linarith
  have hq_ne1 : q ≠ 1 := by linarith
  have hx_pos : 0 < x := mul_pos hτ_pos hq1_pos
  have hx_ge1 : 1 ≤ x := by
    have h1 : (τ : ℝ) * (τ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hτ_pos.ne'
    have hnn : 0 ≤ 3 * (τ : ℝ) * (1 + (τ : ℝ)) * γ ^ 2 * L ^ 2 := by positivity
    have hx_eq : x = 1 + 3 * (τ : ℝ) * (1 + (τ : ℝ)) * γ ^ 2 * L ^ 2 := by
      dsimp [x, q]; linear_combination h1
    linarith
  have hx_le : x ≤ 137 / 128 := by
    have h1 : (τ : ℝ) * (τ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hτ_pos.ne'
    have hx_eq : (τ : ℝ) * x = (τ : ℝ) +
        3 * (1 + (τ : ℝ)) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) := by
      dsimp [x, q]
      linear_combination (τ : ℝ) * h1
    have hmul : 3 * (1 + (τ : ℝ)) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤
        (3 / 64) * (1 + (τ : ℝ)) := by nlinarith
    have htau_x : (τ : ℝ) * x ≤ (τ : ℝ) * (137 / 128) := by linarith
    exact le_of_mul_le_mul_left htau_x hτ_pos
  have hq_pow : q ^ τ ≤ Real.exp x := by
    calc q ^ τ = ((q - 1) + 1) ^ τ := by ring
      _ ≤ Real.exp (q - 1) ^ τ :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (q - 1)) τ
      _ = Real.exp x := by rw [← Real.exp_nat_mul, show (τ : ℝ) * (q - 1) = x from rfl]
  have hexp := exp_le_one_add_add_three_fourths_sq hx_pos.le hx_le
  have hS1_id : (q - 1) * ∑ t ∈ Finset.range τ, q ^ t = q ^ τ - 1 := by
    rw [mul_comm, geom_sum_eq hq_ne1 τ, div_mul_cancel₀ _ hq1_pos.ne']
  have hS1 : ∑ t ∈ Finset.range τ, q ^ t ≤ 2 * (τ : ℝ) := by
    have hnum : q ^ τ - 1 ≤ 2 * x := by nlinarith
    rw [← hS1_id] at hnum
    exact le_of_mul_le_mul_left (by dsimp [x] at hnum; linarith) hq1_pos
  have hS2_id : (q - 1) ^ 2 * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s =
      q ^ τ - 1 - x := by
    have hinner : ∀ t, (q - 1) * ∑ s ∈ Finset.range t, q ^ s = q ^ t - 1 := fun t ↦ by
      rw [mul_comm, geom_sum_eq hq_ne1 t, div_mul_cancel₀ _ hq1_pos.ne']
    have hstep1 : (q - 1) * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s =
        (∑ t ∈ Finset.range τ, q ^ t) - (τ : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun t _ ↦ hinner t, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc (q - 1) ^ 2 * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s
        = (q - 1) * ((q - 1) * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s) := by ring
      _ = (q - 1) * ((∑ t ∈ Finset.range τ, q ^ t) - (τ : ℝ)) := by rw [hstep1]
      _ = (q - 1) * (∑ t ∈ Finset.range τ, q ^ t) - x := by dsimp [x]; ring
      _ = q ^ τ - 1 - x := by rw [hS1_id]
  have hS2 : ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s ≤ (3 / 4) * (τ : ℝ) ^ 2 := by
    have hnum : q ^ τ - 1 - x ≤ (3 / 4) * x ^ 2 := by linarith
    rw [← hS2_id, show (3 / 4) * x ^ 2 = (q - 1) ^ 2 * ((3 / 4) * (τ : ℝ) ^ 2) by
      dsimp [x]; ring] at hnum
    exact le_of_mul_le_mul_left hnum (sq_pos_of_pos hq1_pos)
  refine ⟨hS1, hS2, ?_⟩
  by_cases hτ9 : 9 ≤ τ
  · have hτ9r : (9 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ9
    have h1τ : 1 + (τ : ℝ) ≤ (10 / 9) * (τ : ℝ) := by linarith
    calc 3 * (1 + (τ : ℝ)) * (∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s)
        ≤ 3 * ((10 / 9) * (τ : ℝ)) * ((3 / 4) * (τ : ℝ) ^ 2) := by
          refine mul_le_mul ?_ hS2 (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
            pow_nonneg (by linarith) s) (by positivity)
          linarith
      _ = (5 / 2) * (τ : ℝ) ^ 3 := by ring
  · have hq_ub : q ≤ 1 + (137 / 128) / (τ : ℝ) := by
      have h1 : q - 1 = x / (τ : ℝ) := by dsimp [x]; field_simp [hτ_pos.ne']
      have h2 : x / (τ : ℝ) ≤ (137 / 128) / (τ : ℝ) :=
        div_le_div_of_nonneg_right hx_le hτ_pos.le
      linarith
    have hsum_ub : ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s ≤
        ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, (1 + (137 / 128) / (τ : ℝ)) ^ s :=
      Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
        pow_le_pow_left₀ (by linarith) hq_ub s
    have hmul_ub : 3 * (1 + (τ : ℝ)) * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s ≤
        3 * (1 + (τ : ℝ)) *
          ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, (1 + (137 / 128) / (τ : ℝ)) ^ s :=
      mul_le_mul_of_nonneg_left hsum_ub (by positivity)
    refine hmul_ub.trans ?_
    interval_cases τ <;> norm_num [Finset.sum_range_succ]

end Helpers

/-! ### 2. Within-Period Client Divergence -/

section ClientDivergence

variable {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Tight within-period client-divergence bound for `ST-GT` under `γ ≤ 1 / (8 * τ * L)` without
assuming strong convexity. -/
theorem client_divergence_tight {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1 / (8 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      2 * (τ : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) +
      (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ) +
      (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 *
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2 := by
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  let EX : ℝ := ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let EY : ℝ := ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ
  let EG : ℝ := ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  have hEX_nn : 0 ≤ EX := integral_nonneg fun _ ↦ sq_nonneg _
  have hEY_nn : 0 ≤ EY := integral_nonneg fun _ ↦ sq_nonneg _
  have hEG_nn : 0 ≤ EG := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hτ1 : τ = 1
  · subst hτ1
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.cast_one, one_pow]
    change (Fintype.card ι : ℝ)⁻¹ * EX ≤
      2 * 1 * ((Fintype.card ι : ℝ)⁻¹ * EX) +
      (5 / 2 : ℝ) * γ ^ 2 * 1 * ((Fintype.card ι : ℝ)⁻¹ * EY) +
      (5 / 2 : ℝ) * γ ^ 2 * 1 * EG +
      (3 / 4 : ℝ) * γ ^ 2 * 1 * σ ^ 2
    have ht1 : 0 ≤ (5 / 2 : ℝ) * γ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * EY) := by positivity
    have ht2 : 0 ≤ (5 / 2 : ℝ) * γ ^ 2 * EG := by positivity
    have ht3 : 0 ≤ (3 / 4 : ℝ) * γ ^ 2 * σ ^ 2 := by positivity
    have hX_le : (Fintype.card ι : ℝ)⁻¹ * EX ≤ 2 * ((Fintype.card ι : ℝ)⁻¹ * EX) := by
      have : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * EX := by positivity
      linarith
    linarith
  · have hτ2 : 2 ≤ τ := by omega
    have hτ_pos : 0 < (τ : ℝ) := by positivity
    let d : ℕ → ℝ := fun t ↦
      ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
    have hd0 : d 0 = EX := by simp [d, EX]
    let q : ℝ := 1 + (τ : ℝ)⁻¹ + 3 * (1 + (τ : ℝ)) * γ ^ 2 * L ^ 2
    let C : ℝ := 3 * (1 + (τ : ℝ)) * γ ^ 2 * (EY + (Fintype.card ι : ℝ) * EG) +
      γ ^ 2 * (Fintype.card ι : ℝ) * σ ^ 2
    have hX_meas := stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt
    have hX_L2 := memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
    have hY_L2 := memLp_two_Y hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
    have hG_L2 := memLp_two_G hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
    have hconst_sm : StronglyMeasurable[ℱ (r * τ)]
        (fun ω ↦ consensusVec ι (agentMean (X (r * τ) ω))) :=
      ((continuous_consensusVec ι).comp continuous_agentMean).comp_stronglyMeasurable
        (hX_meas (r * τ))
    have hconst_L2 : MemLp (fun ω ↦ consensusVec ι (agentMean (X (r * τ) ω))) 2 μ := by
      convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp' (hX_L2 (r * τ)) using 1
      ext ω; simp
    have hstep : ∀ s, s + 1 < τ → d (s + 1) ≤ q * d s + C := by
      intro s hs
      let k := r * τ + s
      have hk_le : r * τ ≤ k := Nat.le_add_right (r * τ) s
      let Δ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ X k ω - consensusVec ι (agentMean (X (r * τ) ω))
      let V : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦
        Y (r * τ) ω - G (r * τ) ω + stackedGrad gradF (X k ω)
      let U : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ Δ ω - γ • V ω
      let ξ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ G k ω - stackedGrad gradF (X k ω)
      have hΔ_next : (fun ω ↦ X (r * τ + (s + 1)) ω - consensusVec ι (agentMean (X (r * τ) ω))) =
          fun ω ↦ U ω - γ • ξ ω := by
        ext1 ω
        have hYloc := Y_local_eq (hstgt ω) r s (Nat.lt_of_succ_lt hs)
        rw [show r * τ + (s + 1) = r * τ + s + 1 by ring, ((hstgt ω).local_step hs).1]
        dsimp only [U, Δ, V, ξ, k]
        rw [hYloc]; simp only [smul_add, smul_sub]; abel
      have hΔ_sm : StronglyMeasurable[ℱ k] Δ :=
        (hX_meas k).sub (hconst_sm.mono (ℱ.mono hk_le))
      have hV_sm : StronglyMeasurable[ℱ k] V :=
        ((stronglyMeasurable_Y_sub_G hτ hX₀_meas hmix hgrad hstgt r).mono (ℱ.mono hk_le)).add
          ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable (hX_meas k))
      have hU_sm : StronglyMeasurable[ℱ k] U := hΔ_sm.sub (hV_sm.const_smul γ)
      have hΔ_L2 : MemLp Δ 2 μ := (hX_L2 k).sub hconst_L2
      have hsgk_L2 : MemLp (fun ω ↦ stackedGrad gradF (X k ω)) 2 μ := by
        have hsm := (continuous_stackedGrad hsmooth).comp_stronglyMeasurable
          ((hX_meas k).mono (ℱ.le k))
        refine (((hX_L2 k).norm.const_mul L).add (memLp_const ‖stackedGrad gradF 0‖)).mono
          hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        have hrhs : 0 ≤ L * ‖X k ω‖ + ‖stackedGrad gradF 0‖ :=
          add_nonneg (mul_nonneg hL.le (norm_nonneg _)) (norm_nonneg _)
        simpa [Real.norm_of_nonneg hrhs] using norm_stackedGrad_le hsmooth (X k ω)
      have hV_L2 : MemLp V 2 μ := ((hY_L2 (r * τ)).sub (hG_L2 (r * τ))).add hsgk_L2
      have hU_L2 : MemLp U 2 μ := hΔ_L2.sub (hV_L2.const_smul γ)
      have hξ_L2 : MemLp ξ 2 μ := hgrad.memLp_noise k
      have horth : ∫ ω, ⟪U ω, ξ ω⟫_ℝ ∂μ = 0 :=
        integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le k) hU_sm hU_L2 hξ_L2
          (hgrad.condExp_noise_eq_zero k)
      have hd_succ : d (s + 1) = ∫ ω, ‖U ω‖ ^ 2 ∂μ + γ ^ 2 * ∫ ω, ‖ξ ω‖ ^ 2 ∂μ := by
        dsimp only [d]; simp_rw [congrFun hΔ_next]
        exact integral_norm_sub_smul_sq_of_inner_zero hU_L2 hξ_L2 horth γ
      have hnoise : γ ^ 2 * ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ γ ^ 2 * ((Fintype.card ι : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_norm_noise_sq_le hgrad k) (sq_nonneg γ)
      have hβ_pos : 0 < (τ : ℝ)⁻¹ := inv_pos.mpr hτ_pos
      have hV_pt : ∀ ω, ‖V ω‖ ^ 2 ≤
          3 * ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 +
          3 * L ^ 2 * ‖Δ ω‖ ^ 2 +
          3 * (Fintype.card ι : ℝ) * ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 := by
        intro ω
        have hdecomp : V ω = upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω) +
            (stackedGrad gradF (X k ω) -
              stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))) +
            consensusVec ι (globalGrad gradF (agentMean (X (r * τ) ω))) := by
          dsimp only [V]; rw [upsilon_def]; abel
        have htri := norm_add_three_sq_le
          (upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω))
          (stackedGrad gradF (X k ω) -
            stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω))))
          (consensusVec ι (globalGrad gradF (agentMean (X (r * τ) ω))))
        rw [← hdecomp, Optimization.norm_consensusVec_sq] at htri
        have hlip : ‖stackedGrad gradF (X k ω) -
            stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))‖ ^ 2 ≤
            L ^ 2 * ‖Δ ω‖ ^ 2 := by
          simpa only [Δ, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
            (norm_stackedGrad_sub_le hsmooth (X k ω) (consensusVec ι (agentMean (X (r * τ) ω)))) 2
        linarith
      have hΥ_int :=
        (memLp_two_upsilon hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)).integrable_norm_pow
          two_ne_zero
      have hΔ_int := hΔ_L2.integrable_norm_pow two_ne_zero
      have hG_int :=
        (memLp_two_globalGrad_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
          (r * τ)).integrable_norm_pow two_ne_zero
      have h12_int : Integrable (fun ω ↦
          3 * ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 +
            3 * L ^ 2 * ‖Δ ω‖ ^ 2) μ :=
        (hΥ_int.const_mul 3).add (hΔ_int.const_mul (3 * L ^ 2))
      have hV_int_le : ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤
          3 * EY + 3 * L ^ 2 * d s + 3 * (Fintype.card ι : ℝ) * EG := by
        calc ∫ ω, ‖V ω‖ ^ 2 ∂μ
            ≤ ∫ ω, (3 * ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 +
                3 * L ^ 2 * ‖Δ ω‖ ^ 2 +
                3 * (Fintype.card ι : ℝ) *
                  ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2) ∂μ :=
              integral_mono (hV_L2.integrable_norm_pow two_ne_zero)
                (h12_int.add (hG_int.const_mul (3 * (Fintype.card ι : ℝ)))) hV_pt
          _ = 3 * EY + 3 * L ^ 2 * d s + 3 * (Fintype.card ι : ℝ) * EG := by
              rw [integral_add h12_int (hG_int.const_mul _),
                integral_add (hΥ_int.const_mul 3) (hΔ_int.const_mul _),
                integral_const_mul, integral_const_mul, integral_const_mul]
      have hU_le : ∫ ω, ‖U ω‖ ^ 2 ∂μ ≤
          (1 + (τ : ℝ)⁻¹) * d s + (1 + (τ : ℝ)) * γ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
        have hy := integral_norm_sub_sq_le_young hΔ_L2 (hV_L2.const_smul γ) hβ_pos
        simp only [Pi.smul_apply, inv_inv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          integral_const_mul] at hy
        exact hy.trans_eq (by dsimp only [d]; ring)
      have hV_scaled : (1 + (τ : ℝ)) * γ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤
          (1 + (τ : ℝ)) * γ ^ 2 * (3 * EY + 3 * L ^ 2 * d s + 3 * (Fintype.card ι : ℝ) * EG) :=
        mul_le_mul_of_nonneg_left hV_int_le (by positivity)
      rw [hd_succ]
      dsimp only [q, C]
      linarith
    have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
    have hunroll := unroll_affine_rec hq_nn hstep
    have hsum_d : ∑ t ∈ Finset.range τ, d t ≤
        (∑ t ∈ Finset.range τ, q ^ t) * EX +
          C * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s := by
      calc ∑ t ∈ Finset.range τ, d t
          ≤ ∑ t ∈ Finset.range τ, (q ^ t * d 0 + C * ∑ s ∈ Finset.range t, q ^ s) :=
            Finset.sum_le_sum fun t ht ↦ hunroll t (Finset.mem_range.mp ht)
        _ = (∑ t ∈ Finset.range τ, q ^ t) * EX +
              C * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hd0]
    have ⟨hS1, hS2, hS2_3⟩ := client_div_geom_bounds hτ2 hL hγ₀ hγ
    have hS2_nn : 0 ≤ ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦ pow_nonneg hq_nn s
    have hterm1 : (∑ t ∈ Finset.range τ, q ^ t) * EX ≤ 2 * (τ : ℝ) * EX :=
      mul_le_mul_of_nonneg_right hS1 hEX_nn
    have hterm2 : C * ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s ≤
        (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EY +
        (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ) * EG) +
        (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * σ ^ 2) := by
      have hEYG_nn : 0 ≤ γ ^ 2 * (EY + (Fintype.card ι : ℝ) * EG) := by positivity
      have hA : 3 * (1 + (τ : ℝ)) * γ ^ 2 * (EY + (Fintype.card ι : ℝ) * EG) *
          (∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s) ≤
          (5 / 2 : ℝ) * (τ : ℝ) ^ 3 * (γ ^ 2 * (EY + (Fintype.card ι : ℝ) * EG)) := by
        have := mul_le_mul_of_nonneg_right hS2_3 hEYG_nn
        linarith
      have hB : γ ^ 2 * (Fintype.card ι : ℝ) * σ ^ 2 *
          (∑ t ∈ Finset.range τ, ∑ s ∈ Finset.range t, q ^ s) ≤
          γ ^ 2 * (Fintype.card ι : ℝ) * σ ^ 2 * ((3 / 4) * (τ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
      dsimp [C]
      linarith
    have htotal : ∑ t ∈ Finset.range τ, d t ≤
        2 * (τ : ℝ) * EX +
        (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EY +
        (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ) * EG) +
        (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * σ ^ 2) := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hn_pos.le)
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ, d t
        ≤ (Fintype.card ι : ℝ)⁻¹ * (2 * (τ : ℝ) * EX +
            (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EY +
            (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ) * EG) +
            (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * σ ^ 2)) := hdiv
      _ = 2 * (τ : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * EX) +
          (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ)⁻¹ * EY) +
          (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EG +
          (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2 := by field_simp [hn_ne]

/-- Within-period client-divergence bound with exact constants `(3, 9 / 2, 9 / 2, 3 / 2)` under
`γ ≤ 1 / (8 * τ * L)` and without assuming strong convexity. -/
theorem lem_client_diver {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1 / (8 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      3 * (τ : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) +
      (9 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ) +
      (9 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 *
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      (3 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2 := by
  have htight := client_divergence_tight hτ hL hγ₀ hγ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
  have h1 : 0 ≤ (τ : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
      ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) :=
    mul_nonneg (Nat.cast_nonneg τ)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _))
  have h2 : 0 ≤ γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ)⁻¹ *
      ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ) :=
    mul_nonneg (by positivity)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _))
  have h3 : 0 ≤ γ ^ 2 * (τ : ℝ) ^ 3 *
      ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h4 : 0 ≤ γ ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2 := by positivity
  linarith

end ClientDivergence

/-! ### 3. Round-to-Round Consensus Error Contraction -/

section ConsensusError

variable {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Round-to-round consensus error contraction for `ST-GT` in totalization-safe product form
(`11 * √ρ * γ * τ * L ≤ 1 - ρ` and `γ ≤ 1 / (8 * τ * L)`), valid for all `0 ≤ ρ < 1` including
`ρ = 0` without assuming strong convexity. -/
theorem lem_cons_err {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / (8 * (τ : ℝ) * L))
    (hγ₂ : 11 * Real.sqrt ρ * γ * (τ : ℝ) * L ≤ 1 - ρ)
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    ∫ ω, ‖X ((r + 1) * τ) ω - consensusVec ι (agentMean (X ((r + 1) * τ) ω))‖ ^ 2 ∂μ ≤
      (3 + ρ) / 4 * ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      5 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 *
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ +
      3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 +
      9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) *
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ := by
  have hρ_nn := hmix.rho_nonneg
  have hρ_lt1 := hmix.rho_lt_one
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  let Δ₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
    fun ω ↦ X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))
  let Υ₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
    fun ω ↦ upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)
  let EX : ℝ := ∫ ω, ‖Δ₀ ω‖ ^ 2 ∂μ
  let EY : ℝ := ∫ ω, ‖Υ₀ ω‖ ^ 2 ∂μ
  let EG : ℝ := ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  have hEX_nn : 0 ≤ EX := integral_nonneg fun _ ↦ sq_nonneg _
  have hEY_nn : 0 ≤ EY := integral_nonneg fun _ ↦ sq_nonneg _
  have hEG_nn : 0 ≤ EG := integral_nonneg fun _ ↦ sq_nonneg _
  have hX_meas := stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt
  have hΔ₀_sm : StronglyMeasurable[ℱ (r * τ)] Δ₀ :=
    (hX_meas (r * τ)).sub
      (((continuous_consensusVec ι).comp continuous_agentMean).comp_stronglyMeasurable
        (hX_meas (r * τ)))
  have hΔ₀_pre : StronglyMeasurable[preMix r] Δ₀ :=
    hΔ₀_sm.mono ((ℱ.mono (Nat.le_add_right _ _)).trans (hmix.filtration_le r).1)
  have hΔ₀_L2 : MemLp Δ₀ 2 μ :=
    memLp_two_consensusErr hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)
  rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
  · have hround : (fun ω ↦ X ((r + 1) * τ) ω - consensusVec ι (agentMean (X ((r + 1) * τ) ω))) =
        fun ω ↦ Matrix.kronIdMap (W r ω - completeConsensus ι) (Δ₀ ω) := by
      ext1 ω
      have hs := ((hstgt ω).round_step r).1
      simp only [zero_mul, mul_zero, inv_zero, zero_smul, sub_zero] at hs
      rw [hs]
      exact kronIdMap_sub_consensusVec_eq (hmix.doublyStochastic r ω) (X (r * τ) ω)
    simp_rw [congrFun hround]
    have hcontr := integral_norm_kronIdMap_sub_avgMatrix_sq_le hmix r hΔ₀_pre hΔ₀_L2
    have hρ_le : ρ * EX ≤ (3 + ρ) / 4 * EX :=
      mul_le_mul_of_nonneg_right (by linarith) hEX_nn
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero]
    exact hcontr.trans hρ_le
  · let D₀ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ
    let N₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ
    let V : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ Δ₀ ω - ((τ : ℝ) * γ) • Υ₀ ω - γ • D₀ ω - γ • N₀ ω
    have hΥ₀_sm : StronglyMeasurable[ℱ (r * τ)] Υ₀ :=
      stronglyMeasurable_upsilon hτ hsmooth hX₀_meas hmix hgrad hstgt r
    have hΥ₀_pre : StronglyMeasurable[preMix r] Υ₀ :=
      hΥ₀_sm.mono ((ℱ.mono (Nat.le_add_right _ _)).trans (hmix.filtration_le r).1)
    have hΥ₀_L2 : MemLp Υ₀ 2 μ :=
      memLp_two_upsilon hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)
    have hD₀_pre : StronglyMeasurable[preMix r] D₀ :=
      stronglyMeasurable_driftSum hτ hsmooth hX₀_meas hmix hgrad hstgt r
    have hD₀_L2 : MemLp D₀ 2 μ :=
      memLp_two_driftSum hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
    have hN₀_pre : StronglyMeasurable[preMix r] N₀ :=
      stronglyMeasurable_noiseSum hτ hsmooth hX₀_meas hmix hgrad hstgt r
    have hN₀_L2 : MemLp N₀ 2 μ := memLp_two_noiseSum hgrad r
    have hV_pre : StronglyMeasurable[preMix r] V :=
      (((hΔ₀_pre.sub (hΥ₀_pre.const_smul ((τ : ℝ) * γ))).sub (hD₀_pre.const_smul γ)).sub
        (hN₀_pre.const_smul γ))
    have hV_L2 : MemLp V 2 μ :=
      (((hΔ₀_L2.sub (hΥ₀_L2.const_smul ((τ : ℝ) * γ))).sub (hD₀_L2.const_smul γ)).sub
        (hN₀_L2.const_smul γ))
    have hround : (fun ω ↦ X ((r + 1) * τ) ω - consensusVec ι (agentMean (X ((r + 1) * τ) ω))) =
        fun ω ↦ Matrix.kronIdMap (W r ω - completeConsensus ι) (V ω) :=
      funext fun ω ↦ X_round_sub_constAgent hτ hγ_pos.ne' (fun r' ↦ hmix.doublyStochastic r' ω)
        gradF (hstgt ω) r
    have hcontr : ∫ ω, ‖X ((r + 1) * τ) ω - consensusVec ι (agentMean (X ((r + 1) * τ) ω))‖ ^ 2 ∂μ ≤
        ρ * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
      simp_rw [congrFun hround]
      exact integral_norm_kronIdMap_sub_avgMatrix_sq_le hmix r hV_pre hV_L2
    rcases eq_or_lt_of_le hρ_nn with rfl | hρ_pos
    · simp only [zero_mul, mul_zero, zero_div, add_zero] at hcontr ⊢
      exact hcontr.trans (by positivity)
    · let M₀ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ Δ₀ ω - ((τ : ℝ) * γ) • Υ₀ ω
      have hM₀_sm : StronglyMeasurable[ℱ (r * τ)] M₀ :=
        hΔ₀_sm.sub (hΥ₀_sm.const_smul ((τ : ℝ) * γ))
      have hM₀_L2 : MemLp M₀ 2 μ := hΔ₀_L2.sub (hΥ₀_L2.const_smul ((τ : ℝ) * γ))
      have hV_eq : V = fun ω ↦ (M₀ ω - γ • N₀ ω) - γ • D₀ ω := by
        ext1 ω; dsimp only [V, M₀]; abel
      have hβ1_pos : 0 < (1 - ρ) / 4 := by positivity
      have hV_split : ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤
          (1 + (1 - ρ) / 4) * ∫ ω, ‖M₀ ω - γ • N₀ ω‖ ^ 2 ∂μ +
          (1 + ((1 - ρ) / 4)⁻¹) * (γ ^ 2 * ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ) := by
        rw [hV_eq]
        have hMN_L2 : MemLp (fun ω ↦ M₀ ω - γ • N₀ ω) 2 μ := hM₀_L2.sub (hN₀_L2.const_smul γ)
        have hy := integral_norm_sub_sq_le_young hMN_L2 (hD₀_L2.const_smul γ) hβ1_pos
        simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          integral_const_mul] using hy
      have horth_MN : ∫ ω, ⟪M₀ ω, N₀ ω⟫_ℝ ∂μ = 0 :=
        integral_inner_noiseSum_eq_zero hgrad r hM₀_sm hM₀_L2
      have hMN_eq : ∫ ω, ‖M₀ ω - γ • N₀ ω‖ ^ 2 ∂μ =
          ∫ ω, ‖M₀ ω‖ ^ 2 ∂μ + γ ^ 2 * ∫ ω, ‖N₀ ω‖ ^ 2 ∂μ :=
        integral_norm_sub_smul_sq_of_inner_zero hM₀_L2 hN₀_L2 horth_MN γ
      have hβ2_pos : 0 < (1 - ρ) / (4 * ρ) := by positivity
      have hM₀_le : ∫ ω, ‖M₀ ω‖ ^ 2 ∂μ ≤
          (1 + (1 - ρ) / (4 * ρ)) * EX +
          (1 + ((1 - ρ) / (4 * ρ))⁻¹) * (γ ^ 2 * (τ : ℝ) ^ 2 * EY) := by
        have hy := integral_norm_sub_sq_le_young hΔ₀_L2
          (hΥ₀_L2.const_smul ((τ : ℝ) * γ)) hβ2_pos
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          integral_const_mul] at hy
        exact hy.trans_eq (by dsimp only [EX, EY]; ring)
      have hN₀_le : ∫ ω, ‖N₀ ω‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * (τ : ℝ) * σ ^ 2 :=
        integral_norm_noiseSum_sq_le hτ hsmooth hX₀_meas hmix hgrad hstgt r
      have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
      have hCD := client_divergence_tight hτ hL hγ₀ hγ₁ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
      have hD₀_le : ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ ≤
          (τ : ℝ) * L ^ 2 * (2 * (τ : ℝ) * EX +
            (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EY +
            (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * (Fintype.card ι : ℝ) * EG +
            (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * σ ^ 2) := by
        have hdr := integral_norm_driftSum_sq_le hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
        have hCD_mul := mul_le_mul_of_nonneg_left hCD hn_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at hCD_mul
        have hCD_clean : ∑ t ∈ Finset.range τ,
            ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
            2 * (τ : ℝ) * EX +
            (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EY +
            (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * (Fintype.card ι : ℝ) * EG +
            (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * σ ^ 2 := by
          have heq : (Fintype.card ι : ℝ) * (2 * (τ : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * EX) +
              (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ)⁻¹ * EY) +
              (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EG +
              (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2) =
              2 * (τ : ℝ) * EX + (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * EY +
              (5 / 2 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 3 * (Fintype.card ι : ℝ) * EG +
              (3 / 4 : ℝ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * σ ^ 2 := by
            field_simp [hn_ne]
          linarith
        exact hdr.trans (mul_le_mul_of_nonneg_left hCD_clean (by positivity))
      have hτ_pos : 0 < (τ : ℝ) := by positivity
      have hγL1 : γ * (τ : ℝ) * L ≤ 1 / 8 := by
        have hden : 0 < 8 * (τ : ℝ) * L := by positivity
        have := (le_div_iff₀ hden).mp hγ₁
        linarith
      have hγL_sq : γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ 1 / 64 := by
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ γ * (τ : ℝ) * L) hγL1 2
        linarith
      have h121 : 121 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ (1 - ρ) ^ 2 := by
        have hnn : 0 ≤ 11 * Real.sqrt ρ * γ * (τ : ℝ) * L := by positivity
        have hsq := pow_le_pow_left₀ hnn hγ₂ 2
        have hsq_eq : (11 * Real.sqrt ρ * γ * (τ : ℝ) * L) ^ 2 =
            121 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hρ_nn]; ring
        linarith
      have hcX1 : ρ * (1 + (1 - ρ) / 4) * (1 + (1 - ρ) / (4 * ρ)) ≤
          (3 + ρ) / 4 - (1 - ρ) / 4 := by
        have hid : ρ * (1 + (1 - ρ) / 4) * (1 + (1 - ρ) / (4 * ρ)) =
            (5 - ρ) * (1 + 3 * ρ) / 16 := by field_simp [hρ_pos.ne']; ring
        rw [hid]; nlinarith only [hρ_pos, hρ_lt1]
      have hcY1 : ρ * (1 + (1 - ρ) / 4) * (1 + ((1 - ρ) / (4 * ρ))⁻¹) ≤
          4 * ρ / (1 - ρ) := by
        have hid : ρ * (1 + (1 - ρ) / 4) * (1 + ((1 - ρ) / (4 * ρ))⁻¹) =
            ρ * ((5 - ρ) * (1 + 3 * ρ) / 4) / (1 - ρ) := by
          field_simp [hρ_pos.ne', h1ρ_pos.ne']; ring
        rw [hid, div_le_div_iff_of_pos_right h1ρ_pos]
        have hq : (5 - ρ) * (1 + 3 * ρ) / 4 ≤ 4 := by nlinarith only [sq_nonneg (1 - ρ), hρ_lt1]
        exact (mul_le_mul_of_nonneg_left hq hρ_nn).trans_eq (mul_comm ρ 4)
      have hcD : ρ * (1 + ((1 - ρ) / 4)⁻¹) ≤ 5 * ρ / (1 - ρ) := by
        have hid : ρ * (1 + ((1 - ρ) / 4)⁻¹) = (5 - ρ) * ρ / (1 - ρ) := by
          field_simp [h1ρ_pos.ne']; ring
        rw [hid, div_le_div_iff_of_pos_right h1ρ_pos]
        nlinarith only [hρ_pos, hρ_lt1]
      have hcN1 : ρ * (1 + (1 - ρ) / 4) ≤ (5 / 4) * ρ := by nlinarith only [hρ_pos, hρ_lt1]
      have hcX2 : 5 * ρ / (1 - ρ) * γ ^ 2 * ((τ : ℝ) * L ^ 2 * (2 * (τ : ℝ))) ≤
          (1 - ρ) / 4 := by
        rw [show 5 * ρ / (1 - ρ) * γ ^ 2 * ((τ : ℝ) * L ^ 2 * (2 * (τ : ℝ))) =
          (10 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) / (1 - ρ) by ring,
          div_le_iff₀ h1ρ_pos]
        have h121' : 10 * (ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤ (10 / 121 : ℝ) * (1 - ρ) ^ 2 := by
          linarith only [h121]
        have hsq : (10 / 121 : ℝ) * (1 - ρ) ^ 2 ≤ (1 - ρ) / 4 * (1 - ρ) := by
          nlinarith only [sq_nonneg (1 - ρ)]
        linarith only [h121', hsq]
      have hcY2 :
          5 * ρ / (1 - ρ) * γ ^ 2 * ((τ : ℝ) * L ^ 2 * ((5 / 2) * γ ^ 2 * (τ : ℝ) ^ 3)) ≤
            ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 := by
        have hfac : 5 * (5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤ 1 := by
          linarith only [hγL_sq]
        have hpos_fac : 0 ≤ ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 := by positivity
        calc 5 * ρ / (1 - ρ) * γ ^ 2 * ((τ : ℝ) * L ^ 2 * ((5 / 2) * γ ^ 2 * (τ : ℝ) ^ 3))
            = ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 *
                (5 * (5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) := by ring
          _ ≤ ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hfac hpos_fac
          _ = ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 := mul_one _
      have hcG2 :
          5 * ρ / (1 - ρ) * γ ^ 2 * ((τ : ℝ) * L ^ 2 * ((5 / 2) * γ ^ 2 * (τ : ℝ) ^ 3)) ≤
            9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 := by
        have hpos_fac : 0 ≤ ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 := by positivity
        exact hcY2.trans (by
          rw [show 9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 =
            9 * (ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2) by ring]
          linarith only [hpos_fac])
      have hcN2 :
          5 * ρ / (1 - ρ) * γ ^ 2 * ((τ : ℝ) * L ^ 2 * ((3 / 4) * γ ^ 2 * (τ : ℝ) ^ 2)) ≤
            (7 / 4) * ρ * γ ^ 2 * (τ : ℝ) := by
        rw [show 5 * ρ / (1 - ρ) * γ ^ 2 *
            ((τ : ℝ) * L ^ 2 * ((3 / 4) * γ ^ 2 * (τ : ℝ) ^ 2)) =
          ((15 / 4) * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 / (1 - ρ)) * (γ ^ 2 * (τ : ℝ)) by ring,
          show (7 / 4) * ρ * γ ^ 2 * (τ : ℝ) = ((7 / 4) * ρ) * (γ ^ 2 * (τ : ℝ)) by ring]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ γ ^ 2 * (τ : ℝ))
        rw [div_le_iff₀ h1ρ_pos]
        by_cases hρ_half : ρ ≤ 1 / 2
        · calc (15 / 4) * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2
              = (15 / 4) * ρ * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) := by ring
            _ ≤ (15 / 4) * ρ * (1 / 64) := mul_le_mul_of_nonneg_left hγL_sq (by positivity)
            _ ≤ (7 / 4) * ρ * (1 - ρ) := by nlinarith only [hρ_nn, hρ_half]
        · calc (15 / 4) * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2
              = (15 / 484) * (121 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) := by ring
            _ ≤ (15 / 484) * (1 - ρ) ^ 2 := mul_le_mul_of_nonneg_left h121 (by positivity)
            _ ≤ (7 / 4) * ρ * (1 - ρ) := by nlinarith only [hρ_half, hρ_lt1]
      have h1 : ρ * ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤ ρ * (1 + (1 - ρ) / 4) * ∫ ω, ‖M₀ ω‖ ^ 2 ∂μ +
          ρ * (1 + (1 - ρ) / 4) * (γ ^ 2 * ∫ ω, ‖N₀ ω‖ ^ 2 ∂μ) +
          ρ * (1 + ((1 - ρ) / 4)⁻¹) * (γ ^ 2 * ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ) := by
        have := mul_le_mul_of_nonneg_left hV_split hρ_nn; rw [hMN_eq] at this; linarith
      have h2 : ρ * (1 + (1 - ρ) / 4) * ∫ ω, ‖M₀ ω‖ ^ 2 ∂μ ≤
          ((3 + ρ) / 4 - (1 - ρ) / 4) * EX + 4 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * EY := by
        have hm := mul_le_mul_of_nonneg_left hM₀_le (by positivity : 0 ≤ ρ * (1 + (1 - ρ) / 4))
        have hx := mul_le_mul_of_nonneg_right hcX1 hEX_nn
        have hy := mul_le_mul_of_nonneg_right hcY1 (by positivity : 0 ≤ γ ^ 2 * (τ : ℝ) ^ 2 * EY)
        exact (hm.trans_eq (by ring)).trans ((add_le_add hx hy).trans_eq (by ring))
      have h3 : ρ * (1 + (1 - ρ) / 4) * (γ ^ 2 * ∫ ω, ‖N₀ ω‖ ^ 2 ∂μ) ≤
          (5 / 4) * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 := by
        have hn1 := mul_le_mul_of_nonneg_left hN₀_le (sq_nonneg γ)
        exact (mul_le_mul hcN1 hn1 (mul_nonneg (sq_nonneg γ)
          (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)).trans_eq (by ring)
      have h4 : ρ * (1 + ((1 - ρ) / 4)⁻¹) * (γ ^ 2 * ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ) ≤
          (1 - ρ) / 4 * EX + ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * EY +
          9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * EG +
          (7 / 4) * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 := by
        have hd1 := mul_le_mul_of_nonneg_left hD₀_le (sq_nonneg γ)
        have hd2 := mul_le_mul hcD hd1
          (mul_nonneg (sq_nonneg γ) (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
        have hx := mul_le_mul_of_nonneg_right hcX2 hEX_nn
        have hy := mul_le_mul_of_nonneg_right hcY2 hEY_nn
        have hg := mul_le_mul_of_nonneg_right hcG2 (mul_nonneg hn_pos.le hEG_nn)
        have hs := mul_le_mul_of_nonneg_right hcN2
          (by positivity : 0 ≤ (Fintype.card ι : ℝ) * σ ^ 2)
        exact (hd2.trans_eq (by ring)).trans
          ((add_le_add (add_le_add (add_le_add hx hy) hg) hs).trans_eq (by ring))
      have hsum : ρ * ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤ (3 + ρ) / 4 * EX +
          5 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * EY +
          3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 +
          9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * EG := by
        calc ρ * ∫ ω, ‖V ω‖ ^ 2 ∂μ
            ≤ (((3 + ρ) / 4 - (1 - ρ) / 4) * EX + 4 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * EY) +
              (5 / 4) * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 +
              ((1 - ρ) / 4 * EX + ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * EY +
                9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * EG +
                (7 / 4) * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2) := by
              linarith only [h1, h2, h3, h4]
          _ = (3 + ρ) / 4 * EX + 5 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * EY +
              3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 +
              9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) * EG := by ring
      exact hcontr.trans hsum

/-- Round-to-round consensus error contraction for `ST-GT` when `0 < ρ`, stated with the explicit
minimum stepsize bound `γ ≤ min ((1 - ρ) / (11 * τ * L * √ρ)) (1 / (8 * τ * L))`. -/
theorem lem_cons_err_of_rho_pos {L ρ σ γ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ)
    (hγ : γ ≤ min ((1 - ρ) / (11 * (τ : ℝ) * L * Real.sqrt ρ)) (1 / (8 * (τ : ℝ) * L)))
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    ∫ ω, ‖X ((r + 1) * τ) ω - consensusVec ι (agentMean (X ((r + 1) * τ) ω))‖ ^ 2 ∂μ ≤
      (3 + ρ) / 4 * ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      5 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 *
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ +
      3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 +
      9 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) *
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ := by
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hden : 0 < 11 * (τ : ℝ) * L * Real.sqrt ρ := by positivity
  have hγ₂ : 11 * Real.sqrt ρ * γ * (τ : ℝ) * L ≤ 1 - ρ := by
    have := (le_div_iff₀ hden).mp (hγ.trans (min_le_left _ _))
    linarith
  exact lem_cons_err hτ hL hγ₀ (hγ.trans (min_le_right _ _)) hγ₂ hsmooth hX₀_meas hX₀_L2
    hmix hgrad hstgt r

end ConsensusError

end Papers.arxiv_2512_01732
