module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_24489.StochasticConvergence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Stochastic Linear Convergence

Formalizes Section 4.2 of Qin, Tang, and Peng (`arXiv:2510.24489v2`, L918–1105):

- **Repaired Theorem 4.2** (`stochX_rLinear_convergence`, eqs. `\label{38}`–
  `\label{46}`): under Assumption 4.1, `ρ`-strong monotonicity of `B` w.r.t. `S`, `p ∈ (0, 1)`,
  uniformly bounded kernel Lipschitz constants `LSeq k ≤ L₀` with `0 < L₀`, `0 < α`, strict
  interior bound `L₀ + α < (1 - √p) / 4`, `ε₃ > 0`, `L ≥ (3 - p) / 2`, and
  `γ = min (√p / (2 θ)) (min (p / β) (α / (L₀ θ)))`, the solution set `zer(A + B + C)` is a
  singleton `{xStar}` and `{x_k}` converges `R`-linearly to `xStar` in mean squared norm and
  almost surely under the paper's exact third branch `c`.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open MonotoneOperator VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

section StochasticLinearConvergence

private lemma integrable_metricNorm_sq_slc {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (T : H →L[ℝ] H) {Y : Ω → H} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ metricNorm T (Y ω) ^ 2) P := by
  have hnorm_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hsm : AEStronglyMeasurable (fun ω ↦ metricNorm T (Y ω) ^ 2) P :=
    ((continuous_pow 2).comp (continuous_metricNorm T)).comp_aestronglyMeasurable
      hY.aestronglyMeasurable
  refine (hnorm_sq.const_mul ‖T‖).mono' hsm (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), metricNorm_def]
  have hle_max : ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := by
    calc
      ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖Y ω‖ * ‖T (Y ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖Y ω‖ * (‖T‖ * ‖Y ω‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖Y ω‖ ^ 2 := by ring
  calc
    Real.sqrt ⟪Y ω, T (Y ω)⟫_ℝ ^ 2 ≤ max 0 ⟪Y ω, T (Y ω)⟫_ℝ := by
      rcases le_total 0 ⟪Y ω, T (Y ω)⟫_ℝ with h0 | h0
      · rw [Real.sq_sqrt h0, max_eq_right h0]
      · rw [Real.sqrt_eq_zero_of_nonpos h0, sq, mul_zero, max_eq_left h0]
    _ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := max_le (mul_nonneg (norm_nonneg T) (sq_nonneg _)) hle_max

/-! ### Repaired Theorem 4.2 (`\label{linear2}`, eqs. `\label{38}`–`\label{46}`) -/

private lemma isStronglyMonotoneWrt_threeOpSum_of_B
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H} {ρ : ℝ}
    (hA : IsSetMonotone A) (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B))
    (hC : IsMonotoneOperator C) : IsStronglyMonotoneWrt S ρ (threeOpSum A B C) := by
  refine isStronglyMonotoneWrt_iff.mpr ⟨hStrB.pos, fun x y u v hu hv ↦ ?_⟩
  have hA_in : 0 ≤ ⟪(u - (B x + C x)) - (v - (B y + C y)), x - y⟫_ℝ := by
    simpa [real_inner_comm] using hA (mem_threeOpSum_iff.mp hu) (mem_threeOpSum_iff.mp hv)
  have hB_in := hStrB.le_inner (x := x) (y := y) (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  have hC_in := hC x y
  have hsplit : u - v = ((u - (B x + C x)) - (v - (B y + C y))) + (B x - B y) + (C x - C y) := by
    abel
  rw [hsplit, inner_add_left, inner_add_left]
  linarith

private lemma stronglyMonotoneWrt_le_oracle_lip
    {Ω Ξ_idx H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Nontrivial H] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ ℱ_half : Filtration ℕ mΩ} {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p : ℝ}
    {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    {ρ : ℝ} (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B)) :
    ρ ≤ θ := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne H
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hS_pos : 0 < metricNorm S (x - y) :=
    lt_of_le_of_ne (metricNorm_nonneg _ _)
      (Ne.symm (mt hAssump.mem_P.metricNorm_eq_zero_iff.mp hdiff))
  have hstr := hStrB.le_inner (x := x) (y := y) (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  have hcs : ⟪B x - B y, x - y⟫_ℝ ≤
      metricNorm (metricInv S) (B x - B y) * metricNorm S (x - y) :=
    (le_abs_self _).trans (abs_inner_le_metricNorm_metricInv_mul_metricNorm hAssump.mem_P _ _)
  have hlip := hAssump.lipschitz_B.bound x y
  have hsq : ρ * metricNorm S (x - y) ^ 2 ≤ θ * metricNorm S (x - y) ^ 2 := by
    nlinarith [metricNorm_nonneg S (x - y)]
  exact le_of_mul_le_mul_right hsq (sq_pos_of_pos hS_pos)

private lemma stoch_d_succ_bound_unsplit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {L₀ ε₃ : ℝ} (hL₀ : 0 < L₀) (hε₃ : 0 < ε₃)
    {u_k1 x_k1 y_k xBar_k xStar : H}
    (hu_le : metricNorm (metricInv S) u_k1 ≤ L₀ * metricNorm S (y_k - xBar_k)) :
    2 * ⟪u_k1, x_k1 - xStar⟫_ℝ + L₀ * metricNorm S (y_k - xBar_k) ^ 2 ≤
      L₀ * (ε₃ + 1) * metricNorm S (y_k - xBar_k) ^ 2 +
        (L₀ / ε₃) * metricNorm S (x_k1 - xStar) ^ 2 := by
  have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS u_k1 (x_k1 - xStar)
  set a := metricNorm S (y_k - xBar_k)
  set b := metricNorm S (x_k1 - xStar)
  have hmul := mul_le_mul_of_nonneg_right hu_le (metricNorm_nonneg S (x_k1 - xStar))
  have h2in : 2 * ⟪u_k1, x_k1 - xStar⟫_ℝ ≤ 2 * (L₀ * a * b) := by
    have h1 : ⟪u_k1, x_k1 - xStar⟫_ℝ ≤ metricNorm (metricInv S) u_k1 * b :=
      (le_abs_self _).trans habs
    linarith
  have hyoung : 2 * (a * b) ≤ ε₃ * a ^ 2 + ε₃⁻¹ * b ^ 2 := by
    have hsq := mul_nonneg hε₃.le (sq_nonneg (a - ε₃⁻¹ * b))
    have hid : ε₃ * (a - ε₃⁻¹ * b) ^ 2 = ε₃ * a ^ 2 - 2 * (a * b) + ε₃⁻¹ * b ^ 2 := by
      field_simp [hε₃.ne']; ring
    linarith
  have hmul_u := mul_le_mul_of_nonneg_left hyoung hL₀.le
  have hdiv_eq : L₀ * (ε₃⁻¹ * b ^ 2) = (L₀ / ε₃) * b ^ 2 := by ring
  nlinarith

private lemma integral_metricNorm_combo_sq_le
    {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (S : H →L[ℝ] H)
    (hS : IsStronglyPositiveSelfAdjoint S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Real.sqrt (∫ ω, metricNorm S ((1 - p) • f ω + p • g ω) ^ 2 ∂P) ≤
      (1 - p) * Real.sqrt (∫ ω, metricNorm S (f ω) ^ 2 ∂P) +
        p * Real.sqrt (∫ ω, metricNorm S (g ω) ^ 2 ∂P) := by
  set nf : Ω → ℝ := fun ω ↦ metricNorm S (f ω)
  set ng : Ω → ℝ := fun ω ↦ metricNorm S (g ω)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hnf_int : Integrable (fun ω ↦ nf ω ^ 2) P := integrable_metricNorm_sq_slc S hf
  have hng_int : Integrable (fun ω ↦ ng ω ^ 2) P := integrable_metricNorm_sq_slc S hg
  have hnf_L2 : MemLp nf 2 P := (memLp_two_iff_integrable_sq_norm
    ((continuous_metricNorm S).comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    (hnf_int.congr (ae_of_all P fun ω ↦ by simp [nf, Real.norm_eq_abs, sq_abs]))
  have hng_L2 : MemLp ng 2 P := (memLp_two_iff_integrable_sq_norm
    ((continuous_metricNorm S).comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr
    (hng_int.congr (ae_of_all P fun ω ↦ by simp [ng, Real.norm_eq_abs, sq_abs]))
  have hfg_int : Integrable (fun ω ↦ nf ω * ng ω) P := hnf_L2.integrable_mul hng_L2
  have hcs : ∫ ω, nf ω * ng ω ∂P ≤
      Real.sqrt (∫ ω, nf ω ^ 2 ∂P) * Real.sqrt (∫ ω, ng ω ^ 2 ∂P) := by
    set A : ℝ := ∫ ω, nf ω ^ 2 ∂P
    set B : ℝ := ∫ ω, nf ω * ng ω ∂P
    set C : ℝ := ∫ ω, ng ω ^ 2 ∂P
    have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
      have hnn : 0 ≤ ∫ ω, (t ^ 2 * nf ω ^ 2 - 2 * t * (nf ω * ng ω) + ng ω ^ 2) ∂P :=
        integral_nonneg fun ω ↦ by
          have hsq : 0 ≤ (t * nf ω - ng ω) ^ 2 := sq_nonneg _
          have hid_pt : (t * nf ω - ng ω) ^ 2 =
              t ^ 2 * nf ω ^ 2 - 2 * t * (nf ω * ng ω) + ng ω ^ 2 := by ring
          exact hid_pt ▸ hsq
      have ha1 := integral_add ((hnf_int.const_mul (t ^ 2)).sub (hfg_int.const_mul (2 * t)))
        hng_int
      have ha2 := integral_sub (hnf_int.const_mul (t ^ 2)) (hfg_int.const_mul (2 * t))
      have hsub_eq : (∫ ω, (t ^ 2 * nf ω ^ 2 - 2 * t * (nf ω * ng ω)) ∂P) =
          t ^ 2 * A - 2 * t * B := by
        simpa [Pi.sub_apply, integral_const_mul] using ha2
      have hadd_eq : ∫ ω, (t ^ 2 * nf ω ^ 2 - 2 * t * (nf ω * ng ω) + ng ω ^ 2) ∂P =
          (∫ ω, (t ^ 2 * nf ω ^ 2 - 2 * t * (nf ω * ng ω)) ∂P) + C := by
        simpa [Pi.add_apply] using ha1
      linarith
    have hB_sq : B ^ 2 ≤ A * C := by
      by_cases hA0 : A = 0
      · have hq : ∀ t : ℝ, 0 ≤ -2 * t * B + C := fun t ↦ by
          have := hquad t; rw [hA0, mul_zero, zero_sub] at this; linarith
        have hB0 : B = 0 := by
          by_contra hne
          have h1 := hq ((C + 1) / (2 * B))
          have hid : -2 * ((C + 1) / (2 * B)) * B + C = -1 := by field_simp [hne]; ring
          linarith
        rw [hA0, hB0]; norm_num
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have h1 := hquad (B / A)
        have hmul := mul_le_mul_of_nonneg_left h1 hA_pos.le
        have h2 : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
          field_simp [hA_pos.ne']; ring
        linarith
    have hB_abs : B ≤ Real.sqrt (A * C) := (le_abs_self B).trans (Real.abs_le_sqrt hB_sq)
    rwa [Real.sqrt_mul hA_nn] at hB_abs
  have hpt : ∀ ω, metricNorm S ((1 - p) • f ω + p • g ω) ^ 2 ≤
      ((1 - p) ^ 2 * nf ω ^ 2 + 2 * (1 - p) * p * (nf ω * ng ω)) + p ^ 2 * ng ω ^ 2 := fun ω ↦ by
    have htri : metricNorm S ((1 - p) • f ω + p • g ω) ≤ (1 - p) * nf ω + p * ng ω := by
      calc
        metricNorm S ((1 - p) • f ω + p • g ω) ≤
            metricNorm S ((1 - p) • f ω) + metricNorm S (p • g ω) :=
          hS.metricNorm_add_le _ _
        _ = (1 - p) * nf ω + p * ng ω := by
          rw [metricNorm_smul, metricNorm_smul, abs_of_nonneg h1p, abs_of_nonneg hp0]
    have hsq := pow_le_pow_left₀ (metricNorm_nonneg _ _) htri 2
    linarith
  have hint_sum : Integrable (fun ω ↦
      ((1 - p) ^ 2 * nf ω ^ 2 + 2 * (1 - p) * p * (nf ω * ng ω)) + p ^ 2 * ng ω ^ 2) P :=
    ((hnf_int.const_mul ((1 - p) ^ 2)).add (hfg_int.const_mul (2 * (1 - p) * p))).add
      (hng_int.const_mul (p ^ 2))
  have hint_lhs : Integrable (fun ω ↦ metricNorm S ((1 - p) • f ω + p • g ω) ^ 2) P :=
    integrable_metricNorm_sq_slc S ((hf.const_smul (1 - p)).add (hg.const_smul p))
  have hmon := integral_mono hint_lhs hint_sum hpt
  have ha1 := integral_add ((hnf_int.const_mul ((1 - p) ^ 2)).add
    (hfg_int.const_mul (2 * (1 - p) * p))) (hng_int.const_mul (p ^ 2))
  have ha2 := integral_add (hnf_int.const_mul ((1 - p) ^ 2))
    (hfg_int.const_mul (2 * (1 - p) * p))
  have heq_1 : ∫ ω, ((1 - p) ^ 2 * nf ω ^ 2 + 2 * (1 - p) * p * (nf ω * ng ω)) ∂P =
      (1 - p) ^ 2 * ∫ ω, nf ω ^ 2 ∂P + 2 * (1 - p) * p * ∫ ω, nf ω * ng ω ∂P := by
    simpa [Pi.add_apply, integral_const_mul] using ha2
  have heq_r : ∫ ω, (((1 - p) ^ 2 * nf ω ^ 2 + 2 * (1 - p) * p * (nf ω * ng ω)) +
        p ^ 2 * ng ω ^ 2) ∂P =
      (1 - p) ^ 2 * ∫ ω, nf ω ^ 2 ∂P + 2 * (1 - p) * p * ∫ ω, nf ω * ng ω ∂P +
        p ^ 2 * ∫ ω, ng ω ^ 2 ∂P := by
    simpa [Pi.add_apply, integral_const_mul, heq_1] using ha1
  rw [heq_r] at hmon
  have hcs_mul : 2 * (1 - p) * p * ∫ ω, nf ω * ng ω ∂P ≤
      2 * (1 - p) * p * (Real.sqrt (∫ ω, nf ω ^ 2 ∂P) * Real.sqrt (∫ ω, ng ω ^ 2 ∂P)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsq_eq : Real.sqrt (∫ ω, nf ω ^ 2 ∂P) ^ 2 = ∫ ω, nf ω ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsq_eq2 : Real.sqrt (∫ ω, ng ω ^ 2 ∂P) ^ 2 = ∫ ω, ng ω ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hle_sq : ∫ ω, metricNorm S ((1 - p) • f ω + p • g ω) ^ 2 ∂P ≤
      ((1 - p) * Real.sqrt (∫ ω, nf ω ^ 2 ∂P) + p * Real.sqrt (∫ ω, ng ω ^ 2 ∂P)) ^ 2 := by
    nlinarith [hmon, hcs_mul, hsq_eq, hsq_eq2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle_sq⟩

private lemma thm42_vertex_P0 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let F := (4 - 2 * s ^ 4) / ((1 - s ^ 2) * (4 + s ^ 2))
    let bd := (1 - s) / 4
    0 ≤ 1 / 4 - F * bd - 2 * (1 - s) * (1 + s) ^ 2 * (s * bd) ^ 2 := by
  intro F bd
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have h1ps_ne : 1 + s ≠ 0 := by linarith
  have h4s_ne : 4 + s ^ 2 ≠ 0 := by positivity
  have hF_val : F * bd = (4 - 2 * s ^ 4) / (4 * (1 + s) * (4 + s ^ 2)) := by
    dsimp only [F, bd]
    have h1ms2 : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    rw [h1ms2]; field_simp [h1s_ne, h1ps_ne, h4s_ne]
  have h2_val : 2 * (1 - s) * (1 + s) ^ 2 * (s * bd) ^ 2 =
      (1 - s) ^ 3 * (1 + s) ^ 2 * s ^ 2 / 8 := by dsimp only [bd]; ring
  rw [hF_val, h2_val]
  have hden_pos : 0 < 8 * (1 + s) * (4 + s ^ 2) := by positivity
  have hpoly_eq : 8 * (1 + s) * (4 + s ^ 2) *
      (1 / 4 - (4 - 2 * s ^ 4) / (4 * (1 + s) * (4 + s ^ 2)) -
        (1 - s) ^ 3 * (1 + s) ^ 2 * s ^ 2 / 8) =
      s * (2 * (4 + s + s ^ 2 + 2 * s ^ 3) - s * (1 - s ^ 2) ^ 3 * (4 + s ^ 2)) := by
    field_simp [h1ps_ne, h4s_ne]; ring
  have hms2 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (by nlinarith [hs1.le])
  have hc_lt1 : (1 - s ^ 2) ^ 3 ≤ 1 := by
    have : 1 - s ^ 2 ≤ 1 := by nlinarith [hs0.le]
    exact pow_le_one₀ hms2 this
  have hpoly_u : (1 - s ^ 2) ^ 3 * (4 + s ^ 2) ≤ 4 + s ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc_lt1 (by positivity : 0 ≤ 4 + s ^ 2)
  have hpos_rhs :
      0 ≤ s * (2 * (4 + s + s ^ 2 + 2 * s ^ 3) - s * (1 - s ^ 2) ^ 3 * (4 + s ^ 2)) := by
    have h1 : s * ((1 - s ^ 2) ^ 3 * (4 + s ^ 2)) ≤ s * (4 + s ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly_u hs0.le
    have h2 : s * (4 + s ^ 2) ≤ 2 * (4 + s + s ^ 2 + 2 * s ^ 3) := by
      have hid : 2 * (4 + s + s ^ 2 + 2 * s ^ 3) - s * (4 + s ^ 2) =
          8 - 2 * s + 2 * s ^ 2 + 3 * s ^ 3 := by ring
      have hs_lin : 2 * s ≤ 8 := by linarith
      have : 0 ≤ 8 - 2 * s + 2 * s ^ 2 + 3 * s ^ 3 := by positivity
      linarith
    exact mul_nonneg hs0.le (by linarith)
  rw [← hpoly_eq] at hpos_rhs
  exact nonneg_of_mul_nonneg_right hpos_rhs hden_pos

private lemma thm42_vertex_P1 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let bd := (1 - s) / 4
    0 ≤ 1 / 4 - s ^ 2 * bd - 2 * (1 - s) * (1 + s) ^ 2 * (s * bd + bd / 2) ^ 2 := by
  intro bd
  have hid : 32 * (1 / 4 - s ^ 2 * bd - 2 * (1 - s) * (1 + s) ^ 2 * (s * bd + bd / 2) ^ 2) =
      8 * (1 - s ^ 2 * (1 - s)) - (1 - s ^ 2) ^ 2 * ((1 - s) * (2 * s + 1) ^ 2) := by
    dsimp only [bd]; ring
  have hbd_2s : (1 - s) * (2 * s + 1) ^ 2 ≤ 2 := by
    have hid2 : 2 - (1 - s) * (2 * s + 1) ^ 2 = (1 - 2 * s) ^ 2 * (1 + s) := by ring
    have : 0 ≤ (1 - 2 * s) ^ 2 * (1 + s) := by positivity
    linarith
  have hsq_le : (1 - s ^ 2) ^ 2 ≤ 1 - s ^ 2 := by
    have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs1.le]
    have h1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    nlinarith
  have hmul : (1 - s ^ 2) ^ 2 * ((1 - s) * (2 * s + 1) ^ 2) ≤ 2 * (1 - s ^ 2) :=
    (mul_le_mul_of_nonneg_left hbd_2s (sq_nonneg _)).trans (by linarith)
  have hpos_32 : 0 ≤ 8 * (1 - s ^ 2 * (1 - s)) -
      (1 - s ^ 2) ^ 2 * ((1 - s) * (2 * s + 1) ^ 2) := by
    have h3 : 2 * (1 - s ^ 2) ≤ 8 * (1 - s ^ 2 * (1 - s)) := by
      nlinarith [sq_nonneg s, sq_nonneg (1 - s)]
    linarith
  rw [← hid] at hpos_32
  linarith

private lemma thm42_vertex_P2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let bd := (1 - s) / 4
    0 ≤ 1 / 4 - s ^ 2 * (2 * bd / (2 + s)) -
      (2 + (9 / 16 : ℝ) * s ^ 2) * (s * bd / (2 + s)) -
      2 * (1 - s) * (1 + s) ^ 2 * (s * bd + 2 * bd / (2 + s) / 2) ^ 2 := by
  intro bd
  have h2s : 2 + s ≠ 0 := by linarith
  have hid : 8 * (2 + s) ^ 2 * (1 / 4 - s ^ 2 * (2 * bd / (2 + s)) -
      (2 + (9 / 16 : ℝ) * s ^ 2) * (s * bd / (2 + s)) -
      2 * (1 - s) * (1 + s) ^ 2 * (s * bd + 2 * bd / (2 + s) / 2) ^ 2) =
      2 * (2 + s) ^ 2 - 2 * (2 + s) * (1 - s) * (2 * s + 2 * s ^ 2 + (9 / 16 : ℝ) * s ^ 3) -
        ((1 - s) * (1 + s) ^ 2) ^ 3 := by
    dsimp only [bd]; field_simp [h2s]; ring
  have hcub : (1 - s) * (1 + s) ^ 2 ≤ 32 / 27 := by
    have hidc : (32 / 27 : ℝ) - (1 - s) * (1 + s) ^ 2 = (3 * s - 1) ^ 2 * (3 * s + 5) / 27 := by
      ring
    have : 0 ≤ (3 * s - 1) ^ 2 * (3 * s + 5) / 27 := by positivity
    linarith
  have hcub3 : ((1 - s) * (1 + s) ^ 2) ^ 3 ≤ (32 / 27 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by have : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le; positivity) hcub 3
  have hid_sub : 2 * (2 + s) * ((1 - s) * (2 * s + 2 * s ^ 2 + (9 / 16 : ℝ) * s ^ 3)) =
      2 * (2 + s) * (2 * s - (23 / 16 : ℝ) * s ^ 3 - (9 / 16 : ℝ) * s ^ 4) := by ring
  have h_quad : 6 ≤ 2 * (2 + s) ^ 2 -
      2 * (2 + s) * (1 - s) * (2 * s + 2 * s ^ 2 + (9 / 16 : ℝ) * s ^ 3) := by
    have hmul_eq : 2 * (2 + s) * (1 - s) * (2 * s + 2 * s ^ 2 + (9 / 16 : ℝ) * s ^ 3) =
        2 * (2 + s) * ((1 - s) * (2 * s + 2 * s ^ 2 + (9 / 16 : ℝ) * s ^ 3)) := by ring
    rw [hmul_eq, hid_sub]
    have h_le2s : 2 * s - (23 / 16 : ℝ) * s ^ 3 - (9 / 16 : ℝ) * s ^ 4 ≤ 2 * s := by
      nlinarith [pow_nonneg hs0.le 3, pow_nonneg hs0.le 4]
    have h_mul : 2 * (2 + s) * (2 * s - (23 / 16 : ℝ) * s ^ 3 - (9 / 16 : ℝ) * s ^ 4) ≤
        2 * (2 + s) * (2 * s) := mul_le_mul_of_nonneg_left h_le2s (by linarith)
    nlinarith [sq_nonneg s]
  have hpos_8 : 0 ≤ 2 * (2 + s) ^ 2 -
      2 * (2 + s) * (1 - s) * (2 * s + 2 * s ^ 2 + (9 / 16 : ℝ) * s ^ 3) -
      ((1 - s) * (1 + s) ^ 2) ^ 3 := by
    have : (32 / 27 : ℝ) ^ 3 < 6 := by norm_num
    linarith
  rw [← hid] at hpos_8
  exact nonneg_of_mul_nonneg_right hpos_8 (by positivity)

private lemma thm42_concave_interp {s F bd L₀ y p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hbd_pos : 0 < bd) (hy0 : 0 ≤ y)
    (hbd_eq : bd = (1 - s) / 4) (hcond : L₀ + y ≤ bd) (hy_s : 2 * y / s ≤ L₀) :
    let f : ℝ → ℝ → ℝ := fun x' y' ↦
      1 / 4 - F * (bd - x' - y') - p * x' - (2 + (9 / 16 : ℝ) * p) * y' -
        2 * (1 - s) * (1 + s) ^ 2 * (s * bd + x' / 2) ^ 2
    let w2 : ℝ := (2 + s) * y / (s * bd)
    let w1 : ℝ := (L₀ - 2 * y / s) / bd
    let w0 : ℝ := 1 - w1 - w2
    0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧
      w0 * f 0 0 + w1 * f bd 0 + w2 * f (2 * bd / (2 + s)) (s * bd / (2 + s)) ≤ f L₀ y := by
  intro f w2 w1 w0
  have _ := hbd_eq
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
  have hw1_nn : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr hy_s) hbd_pos.le
  have hw0_nn : 0 ≤ w0 := by
    dsimp only [w0, w1, w2]
    have h1 : 1 - (L₀ - 2 * y / s) / bd - (2 + s) * y / (s * bd) = 1 - (L₀ + y) / bd := by
      field_simp [hs0.ne', hbd_pos.ne']; ring
    have hdiv_le : (L₀ + y) / bd ≤ 1 := (div_le_one hbd_pos).mpr hcond
    linarith
  have h2s : 2 + s ≠ 0 := by linarith
  have hw_sum : w0 + w1 + w2 = 1 := by dsimp only [w0]; ring
  have hwx : w0 * 0 + w1 * bd + w2 * (2 * bd / (2 + s)) = L₀ := by
    dsimp only [w1, w2]; field_simp [hbd_pos.ne', hs0.ne', h2s]; ring
  have hwy : w0 * 0 + w1 * 0 + w2 * (s * bd / (2 + s)) = y := by
    dsimp only [w2]; field_simp [hbd_pos.ne', hs0.ne', h2s]; ring
  have hwx' : w1 * (bd / 2) + w2 * (bd / (2 + s)) = L₀ / 2 := by
    have h1 : 2 * (w1 * (bd / 2) + w2 * (bd / (2 + s))) =
        w0 * 0 + w1 * bd + w2 * (2 * bd / (2 + s)) := by
      ring
    linarith [hwx]
  have ha_sq : (s * bd + L₀ / 2) ^ 2 ≤
      w0 * (s * bd) ^ 2 + w1 * (s * bd + bd / 2) ^ 2 +
        w2 * (s * bd + 2 * bd / (2 + s) / 2) ^ 2 := by
    set a1 : ℝ := bd / 2
    set a2 : ℝ := bd / (2 + s)
    set aL : ℝ := L₀ / 2
    have hid1 : w0 * (s * bd + 0) ^ 2 + w1 * (s * bd + a1) ^ 2 + w2 * (s * bd + a2) ^ 2 -
        (s * bd + aL) ^ 2 =
        ((s * bd) ^ 2 - aL ^ 2) * (w0 + w1 + w2 - 1) +
          2 * (s * bd + aL) * (w0 * 0 + w1 * a1 + w2 * a2 - aL) +
          (w0 * (0 - aL) ^ 2 + w1 * (a1 - aL) ^ 2 + w2 * (a2 - aL) ^ 2) := by ring
    have hz1 : w0 + w1 + w2 - 1 = 0 := by linarith [hw_sum]
    have hz2 : w0 * 0 + w1 * a1 + w2 * a2 - aL = 0 := by
      rw [mul_zero, zero_add]
      have h_eq : w1 * a1 + w2 * a2 = aL := hwx'
      linarith [h_eq]
    have hrhs_nn : 0 ≤ w0 * (0 - aL) ^ 2 + w1 * (a1 - aL) ^ 2 + w2 * (a2 - aL) ^ 2 := by
      positivity
    rw [hz1, hz2, mul_zero, mul_zero, zero_add, zero_add] at hid1
    have h1 : (s * bd + aL) ^ 2 ≤
        w0 * (s * bd + 0) ^ 2 + w1 * (s * bd + a1) ^ 2 + w2 * (s * bd + a2) ^ 2 := by linarith
    have heq2 : 2 * bd / (2 + s) / 2 = bd / (2 + s) := by ring
    simpa only [a1, a2, aL, add_zero, heq2] using h1
  have hc_coeff : 0 ≤ 2 * (1 - s) * (1 + s) ^ 2 := by
    have : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le; positivity
  have hmul_sq := mul_le_mul_of_nonneg_left ha_sq hc_coeff
  have hlin : w0 * (1 / 4 - F * (bd - 0 - 0) - p * 0 - (2 + (9 / 16 : ℝ) * p) * 0) +
      w1 * (1 / 4 - F * (bd - bd - 0) - p * bd - (2 + (9 / 16 : ℝ) * p) * 0) +
      w2 * (1 / 4 - F * (bd - 2 * bd / (2 + s) - s * bd / (2 + s)) - p * (2 * bd / (2 + s)) -
        (2 + (9 / 16 : ℝ) * p) * (s * bd / (2 + s))) =
      1 / 4 - F * (bd - L₀ - y) - p * L₀ - (2 + (9 / 16 : ℝ) * p) * y := by
    linear_combination (1 / 4 - F * bd) * hw_sum + (F - p) * hwx +
      (F - (2 + (9 / 16 : ℝ) * p)) * hwy
  refine ⟨hw0_nn, hw1_nn, hw2_nn, ?_⟩
  dsimp only [f]
  linarith [mul_le_mul_of_nonneg_left ha_sq hc_coeff]

private lemma thm42_poly_cab {s p K_L y L₀ bd ca2 cb2 : ℝ}
    (hp0 : 0 < p) (hs1 : s < 1) (hs_sq : s ^ 2 = p)
    (hKL_nn : 0 ≤ K_L) (hy0 : 0 ≤ y) (hKL_le_bd : K_L ≤ bd) (hy_s : y ≤ s * L₀ / 2)
    (hca2_ge : (1 - s) / 2 ≤ ca2)
    (hcb2_div_nn : 2 * (1 - s) * (1 + s) ^ 2 * (s * bd + L₀ / 2) ^ 2 ≤ cb2 / p) :
    (2 * (K_L * (1 - p) * p + y * (1 - p))) ^ 2 ≤ 4 * ca2 * cb2 := by
  have hcab_bound : K_L * p + y ≤ s * (s * bd + L₀ / 2) := by
    have h1 : K_L * p ≤ bd * s ^ 2 := by
      rw [← hs_sq]; exact mul_le_mul_of_nonneg_right hKL_le_bd (sq_nonneg s)
    linarith
  have h1_nn : 0 ≤ K_L * p + y := by positivity
  have hsq1 : (K_L * p + y) ^ 2 ≤ (s * (s * bd + L₀ / 2)) ^ 2 :=
    pow_le_pow_left₀ h1_nn hcab_bound 2
  have hcab_id : (2 * (K_L * (1 - p) * p + y * (1 - p))) ^ 2 =
      4 * (1 - p) ^ 2 * (K_L * p + y) ^ 2 := by ring
  have h1p_fac : (1 - p) ^ 2 = (1 - s) ^ 2 * (1 + s) ^ 2 := by rw [← hs_sq]; ring
  set T := p * (2 * (1 - s) * (1 + s) ^ 2 * (s * bd + L₀ / 2) ^ 2)
  have hcb_mul : T ≤ cb2 := by
    dsimp only [T]
    rw [mul_comm p _]
    exact (le_div_iff₀ hp0).mp hcb2_div_nn
  have h2_nn : 0 ≤ T := by
    have : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le; positivity
  have h_left : 4 * ((1 - s) / 2) * T ≤ 4 * ca2 * T :=
    mul_le_mul_of_nonneg_right (by linarith [hca2_ge]) h2_nn
  have h_right : 4 * ca2 * T ≤ 4 * ca2 * cb2 :=
    mul_le_mul_of_nonneg_left hcb_mul (by linarith)
  have hid_match : 4 * ((1 - s) / 2) * T = 4 * (1 - p) ^ 2 * (s * (s * bd + L₀ / 2)) ^ 2 := by
    dsimp only [T]; rw [h1p_fac, ← hs_sq]; ring
  have hrhs_lb : 4 * (1 - p) ^ 2 * (s * (s * bd + L₀ / 2)) ^ 2 ≤ 4 * ca2 * cb2 :=
    hid_match ▸ h_left.trans h_right
  rw [hcab_id]
  exact (mul_le_mul_of_nonneg_left hsq1 (by positivity)).trans hrhs_lb

private lemma thm42_RL_le_bd {p L₀ α ε₃ r y s bd : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hL₀ : 0 < L₀) (hα : 0 < α) (hr0 : 0 ≤ r)
    (hs0 : 0 < s) (hs1 : s < 1) (hs_sq : s ^ 2 = p)
    (hbd_eq : bd = (1 - s) / 4) (hcond : L₀ + α < (1 - s) / 4) (hy_a : y ≤ α)
    (hr3 : (1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1)) ≤ p * ((1 - s) / 4 - L₀ - α))
    (hRL_bd : r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤
      if L₀ / (3 - p) ≤ ε₃ then (1 - s) / 4 - L₀ - α else (9 / 16 : ℝ) * y)
    (hε₃ : 0 ≤ ε₃) :
    r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤ bd - L₀ - y := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h4p : 0 < 4 + p := by linarith
  by_cases hcase : L₀ / (3 - p) ≤ ε₃
  · have hRL1 : r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤ (1 - s) / 4 - L₀ - α := by
      simpa [hcase] using hRL_bd
    rw [hbd_eq]; linarith
  · have hrL1 : (1 - p) * (4 + p) * r ≤ p * (bd - L₀ - α) := by
      have hpos : 0 ≤ p * (r * L₀ * (ε₃ + 1)) := by positivity
      rw [hbd_eq]; linarith
    have hr_le : r ≤ p * (bd - L₀ - α) / ((1 - p) * (4 + p)) :=
      (le_div_iff₀ (mul_pos h1p h4p)).mpr (by linarith)
    rw [max_eq_right (le_of_not_ge hcase)]
    have h3mp : 2 ≤ 3 - p := by linarith
    have hL0_bd : L₀ ≤ (1 - s) / 4 := by linarith
    have hdiv : L₀ / (3 - p) ≤ 1 / 8 :=
      (div_le_div_of_nonneg_left hL₀.le zero_lt_two h3mp).trans (by linarith)
    have hfac : p * L₀ * (L₀ / (3 - p) + 1) ≤ (1 - p) * (4 + p) := by
      have h0 : 0 ≤ L₀ / (3 - p) + 1 := by positivity
      have h1 : p * L₀ * (L₀ / (3 - p) + 1) ≤ p * ((1 - s) / 4) * (9 / 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL0_bd hp0.le) (by linarith) h0 (by positivity)
      have h3 : (1 - p) * (4 + p) = ((1 + s) * (4 + p)) * (1 - s) := by rw [← hs_sq]; ring
      have h4 : (9 / 32 : ℝ) * p ≤ (1 + s) * (4 + p) := by nlinarith [hs0.le, hp1.le]
      have h5 := mul_le_mul_of_nonneg_right h4 (sub_pos.mpr hs1).le
      linarith
    have hnon : 0 ≤ bd - L₀ - α := by rw [hbd_eq]; linarith
    have hL0_add_pos : 0 ≤ L₀ / (3 - p) + 1 := by positivity
    calc r * L₀ * (L₀ / (3 - p) + 1)
        ≤ (p * (bd - L₀ - α) / ((1 - p) * (4 + p))) * L₀ * (L₀ / (3 - p) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le hL₀.le) hL0_add_pos
      _ = (bd - L₀ - α) * (p * L₀ * (L₀ / (3 - p) + 1)) / ((1 - p) * (4 + p)) := by ring
      _ ≤ (bd - L₀ - α) * ((1 - p) * (4 + p)) / ((1 - p) * (4 + p)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hnon) (mul_pos h1p h4p).le
      _ = bd - L₀ - α := by field_simp [h1p.ne', h4p.ne']
      _ ≤ bd - L₀ - y := by linarith

private lemma thm42_cb2_div {p L₀ α ε₃ r y s bd F K_L cb2 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hL₀ : 0 < L₀) (hε₃ : 0 < ε₃)
    (hy0 : 0 ≤ y) (hy_a : y ≤ α) (hr0 : 0 ≤ r)
    (hF_def : F = (4 - 2 * p ^ 2) / ((1 - p) * (4 + p)))
    (hKL_def : K_L = L₀ + r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1))
    (hcb2_def : cb2 = p / 4 - (4 - 2 * p ^ 2) * r - K_L * p ^ 2 - 2 * y * p)
    (hbd_eq : bd = (1 - s) / 4)
    (hr3 : (1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1)) ≤ p * ((1 - s) / 4 - L₀ - α))
    (hRL_bd : r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤
      if L₀ / (3 - p) ≤ ε₃ then (1 - s) / 4 - L₀ - α else (9 / 16 : ℝ) * y) :
    (1 / 4 - F * (bd - L₀ - y) - p * L₀ - (2 + (9 / 16 : ℝ) * p) * y -
        2 * (1 - s) * (1 + s) ^ 2 * (s * bd + L₀ / 2) ^ 2) +
      2 * (1 - s) * (1 + s) ^ 2 * (s * bd + L₀ / 2) ^ 2 ≤ cb2 / p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h4p : 0 < 4 + p := by linarith
  have hF_ge_one : 1 ≤ F := by
    rw [hF_def, le_div_iff₀ (mul_pos h1p h4p)]; nlinarith [sq_nonneg p]
  have hid_cb : cb2 / p = 1 / 4 - (4 - 2 * p ^ 2) * r / p - p * K_L - 2 * y := by
    rw [hcb2_def]; field_simp [hp0.ne']
  have hKL_mul : p * K_L = p * L₀ + p * (r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1)) := by
    rw [hKL_def]; ring
  rw [hid_cb, hKL_mul]
  have hy_p : (9 / 16 : ℝ) * p * y ≤ (9 / 16 : ℝ) * y := by nlinarith
  have hy_p2 : 2 * y ≤ (2 + (9 / 16 : ℝ) * p) * y := by nlinarith
  have hFr : (4 - 2 * p ^ 2) * r / p = F * ((1 - p) * (4 + p) * r / p) := by
    rw [hF_def]; field_simp [h1p.ne', h4p.ne', hp0.ne']
  by_cases hc : L₀ / (3 - p) ≤ ε₃
  · have hr3_div : (1 - p) * (4 + p) * r / p + r * L₀ * (ε₃ + 1) ≤ bd - L₀ - y := by
      have h1 : (1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1)) ≤ p * (bd - L₀ - y) :=
        hr3.trans (mul_le_mul_of_nonneg_left (by rw [hbd_eq]; linarith) hp0.le)
      have h2 := div_le_div_of_nonneg_right h1 hp0.le
      have hid1 : ((1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1))) / p =
          (1 - p) * (4 + p) * r / p + r * L₀ * (ε₃ + 1) := by field_simp [hp0.ne']
      have hid2 : p * (bd - L₀ - y) / p = bd - L₀ - y := mul_div_cancel_left₀ _ hp0.ne'
      linarith
    have hRL0 : 0 ≤ r * L₀ * (ε₃ + 1) := by positivity
    have hpRL := mul_le_mul_of_nonneg_right (by linarith : p ≤ F) hRL0
    have hF_mul := mul_le_mul_of_nonneg_left hr3_div (by positivity : 0 ≤ F)
    rw [max_eq_left hc, hFr]; linarith [hpRL, hF_mul, hy_p2]
  · have hRL_bd2 : r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤ (9 / 16 : ℝ) * y := by
      simpa [hc] using hRL_bd
    have hr3_div : (1 - p) * (4 + p) * r / p ≤ bd - L₀ - y := by
      have h0 : 0 ≤ p * (r * L₀ * (ε₃ + 1)) := by positivity
      have hr_bd : (1 - p) * (4 + p) * r ≤ p * (bd - L₀ - α) := by rw [hbd_eq]; linarith
      have h1 := hr_bd.trans (mul_le_mul_of_nonneg_left
        (by linarith : bd - L₀ - α ≤ bd - L₀ - y) hp0.le)
      have h2 := div_le_div_of_nonneg_right h1 hp0.le
      have hid2 : p * (bd - L₀ - y) / p = bd - L₀ - y := mul_div_cancel_left₀ _ hp0.ne'
      linarith
    have h1 : (4 - 2 * p ^ 2) * r / p ≤ F * (bd - L₀ - y) :=
      hFr ▸ mul_le_mul_of_nonneg_left hr3_div (by positivity)
    have h2 : p * (r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1)) ≤ (9 / 16 : ℝ) * p * y :=
      (mul_le_mul_of_nonneg_left hRL_bd2 hp0.le).trans_eq (by ring)
    linarith [h1, h2, hy_p, hy_p2]

private lemma thm42_poly_nonneg {p L₀ α ε₃ r K_L y : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hL₀ : 0 < L₀) (hα : 0 < α)
    (hcond : L₀ + α < (1 - Real.sqrt p) / 4) (hε₃ : 0 < ε₃)
    (hy0 : 0 ≤ y) (hy_a : y ≤ α) (hy_s : y ≤ Real.sqrt p * L₀ / 2) (hr0 : 0 ≤ r)
    (hr3 : (1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1)) ≤ p * ((1 - Real.sqrt p) / 4 - L₀ - α))
    (hRL_bd : r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤
      if L₀ / (3 - p) ≤ ε₃ then (1 - Real.sqrt p) / 4 - L₀ - α else (9 / 16 : ℝ) * y)
    (hKL_def : K_L = L₀ + r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1)) :
    let ca2 := 1 - p - L₀ - K_L * (1 - p) ^ 2
    let cb2 := p / 4 - (4 - 2 * p ^ 2) * r - K_L * p ^ 2 - 2 * y * p
    let cab := 2 * (K_L * (1 - p) * p + y * (1 - p))
    0 ≤ ca2 ∧ 0 ≤ cb2 ∧ cab ^ 2 ≤ 4 * ca2 * cb2 := by
  intro ca2 cb2 cab
  set s := Real.sqrt p
  have hs0 : 0 < s := Real.sqrt_pos.mpr hp0
  have hs1 : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hp1)
  have hs_sq : s ^ 2 = p := Real.sq_sqrt hp0.le
  set bd := (1 - s) / 4
  have hbd_pos : 0 < bd := by dsimp only [bd]; linarith
  have hRL_nn : 0 ≤ r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) := by
    have : 0 ≤ L₀ / (3 - p) := div_nonneg hL₀.le (by linarith)
    have : 0 ≤ max ε₃ (L₀ / (3 - p)) + 1 := by linarith [le_max_left ε₃ (L₀ / (3 - p))]
    positivity
  have hRL_le_bd := thm42_RL_le_bd hp0 hp1 hL₀ hα hr0 hs0 hs1 hs_sq
    (rfl : bd = (1 - s) / 4) hcond hy_a hr3 hRL_bd hε₃.le
  have hKL_le_bd : K_L ≤ bd := by rw [hKL_def]; linarith
  have hL₀_lt_bd : L₀ < bd := hcond.trans_le' (by linarith)
  have hca2_ge : (1 - s) / 2 ≤ ca2 := by
    dsimp only [ca2]
    have h1 : L₀ ≤ bd := hL₀_lt_bd.le
    have h2 : K_L * (1 - p) ^ 2 ≤ bd * (1 - p) ^ 2 :=
      mul_le_mul_of_nonneg_right hKL_le_bd (sq_nonneg _)
    have hpoly : 0 ≤ 1 - p - bd - bd * (1 - p) ^ 2 - (1 - s) / 2 := by
      dsimp only [bd]; rw [← hs_sq]
      have hid : 1 - s ^ 2 - (1 - s) / 4 - (1 - s) / 4 * (1 - s ^ 2) ^ 2 - (1 - s) / 2 =
          (1 - s) * (4 * s + 2 * s ^ 2 - s ^ 4) / 4 := by ring
      rw [hid]
      have hpos_f : 0 ≤ 4 * s + 2 * s ^ 2 - s ^ 4 := by nlinarith [sq_nonneg s, hs0.le, hs1.le]
      have : 0 < 1 - s := sub_pos.mpr hs1; positivity
    linarith
  have hca2_nn : 0 ≤ ca2 := by linarith
  set F : ℝ := (4 - 2 * p ^ 2) / ((1 - p) * (4 + p))
  set f : ℝ → ℝ → ℝ := fun x' y' ↦
    1 / 4 - F * (bd - x' - y') - p * x' - (2 + (9 / 16 : ℝ) * p) * y' -
      2 * (1 - s) * (1 + s) ^ 2 * (s * bd + x' / 2) ^ 2
  have hcb2_div := thm42_cb2_div hp0 hp1 hL₀ hε₃ hy0 hy_a hr0 rfl hKL_def rfl
    (rfl : bd = (1 - s) / 4) hr3 hRL_bd
  have hf_P0 : 0 ≤ f 0 0 := by
    dsimp only [f, F, bd]; rw [← hs_sq]
    simpa only [sub_zero, mul_zero, zero_div, add_zero, show (s ^ 2) ^ 2 = s ^ 4 by ring] using
      thm42_vertex_P0 hs0 hs1
  have hf_P1 : 0 ≤ f bd 0 := by
    dsimp only [f, bd]; rw [← hs_sq]
    simpa only [sub_self, sub_zero, mul_zero] using thm42_vertex_P1 hs0 hs1
  have hf_P2 : 0 ≤ f (2 * bd / (2 + s)) (s * bd / (2 + s)) := by
    dsimp only [f]
    have hx_sum : bd - 2 * bd / (2 + s) - s * bd / (2 + s) = 0 := by
      field_simp [(by linarith : 2 + s ≠ 0)]; ring
    rw [hx_sum, mul_zero, sub_zero, ← hs_sq]; exact thm42_vertex_P2 hs0 hs1
  rcases thm42_concave_interp (F := F) (p := p) hs0 hs1 hbd_pos hy0 rfl
      (by change L₀ + y ≤ (1 - s) / 4; have : L₀ + α < (1 - s) / 4 := hcond; linarith)
      ((div_le_iff₀ hs0).mpr (by linarith)) with ⟨hw0_nn, hw1_nn, hw2_nn, hf_conc⟩
  have hf_nn : 0 ≤ f L₀ y :=
    (by positivity : 0 ≤ (1 - (L₀ - 2 * y / s) / bd - (2 + s) * y / (s * bd)) * f 0 0 +
      (L₀ - 2 * y / s) / bd * f bd 0 +
      ((2 + s) * y / (s * bd)) * f (2 * bd / (2 + s)) (s * bd / (2 + s))).trans hf_conc
  have hcb2_div_nn : 2 * (1 - s) * (1 + s) ^ 2 * (s * bd + L₀ / 2) ^ 2 ≤ cb2 / p := by
    dsimp only [f, F] at hf_nn; linarith
  have hcb2_nn : 0 ≤ cb2 := by
    have hprod_nn : 0 ≤ 2 * (1 - s) * (1 + s) ^ 2 * (s * bd + L₀ / 2) ^ 2 := by
      have : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le; positivity
    simpa only [zero_mul] using (le_div_iff₀ hp0).mp (hprod_nn.trans hcb2_div_nn)
  exact ⟨hca2_nn, hcb2_nn, thm42_poly_cab hp0 hs1 hs_sq (by rw [hKL_def]; linarith) hy0
    hKL_le_bd hy_s hca2_ge hcb2_div_nn⟩

private lemma thm42_eliminate_eta {EGk1 EGk Eyx Eyw Eyb R_rem b A_bar G_const p L₀ : ℝ}
    (hb_nn : 0 ≤ b) (hA_nn : 0 ≤ A_bar) (hG_nn : 0 ≤ G_const)
    (h_core : ∀ η₀ : ℝ, 0 < η₀ →
      R_rem + EGk1 ≤ EGk - (1 - p - L₀) * Eyx - (p / 4) * Eyw + L₀ * Eyb +
        G_const * (η₀ * A_bar ^ 2 + b ^ 2 / η₀)) :
    R_rem + EGk1 ≤ EGk - (1 - p - L₀) * Eyx - (p / 4) * Eyw + L₀ * Eyb +
      2 * G_const * A_bar * b := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hA0 : A_bar = 0
  · have hstep := h_core ((G_const * b ^ 2 + 1) / δ) (by positivity)
    have hden : 0 < G_const * b ^ 2 + 1 := by positivity
    have h1 : G_const * b ^ 2 / ((G_const * b ^ 2 + 1) / δ) ≤ δ := by
      rw [div_div_eq_mul_div, div_le_iff₀ hden]; nlinarith [hδ.le]
    have h2 : G_const * (((G_const * b ^ 2 + 1) / δ) * A_bar ^ 2 +
        b ^ 2 / ((G_const * b ^ 2 + 1) / δ)) ≤ 2 * G_const * A_bar * b + δ := by
      rw [hA0]
      have hid : G_const * (((G_const * b ^ 2 + 1) / δ) * 0 ^ 2 +
          b ^ 2 / ((G_const * b ^ 2 + 1) / δ)) =
          G_const * b ^ 2 / ((G_const * b ^ 2 + 1) / δ) := by ring
      rw [hid, mul_zero, zero_mul, zero_add]; exact h1
    linarith
  · by_cases hb0 : b = 0
    · have hstep := h_core (δ / (G_const * A_bar ^ 2 + 1)) (by positivity)
      have hden : 0 < G_const * A_bar ^ 2 + 1 := by positivity
      have h1 : G_const * A_bar ^ 2 * δ / (G_const * A_bar ^ 2 + 1) ≤ δ := by
        rw [div_le_iff₀ hden]; nlinarith [hδ.le]
      have h2 : G_const * ((δ / (G_const * A_bar ^ 2 + 1)) * A_bar ^ 2 +
          b ^ 2 / (δ / (G_const * A_bar ^ 2 + 1))) ≤ 2 * G_const * A_bar * b + δ := by
        rw [hb0]
        have hid : G_const * ((δ / (G_const * A_bar ^ 2 + 1)) * A_bar ^ 2 +
            0 ^ 2 / (δ / (G_const * A_bar ^ 2 + 1))) =
            G_const * A_bar ^ 2 * δ / (G_const * A_bar ^ 2 + 1) := by ring
        rw [hid, mul_zero, zero_add]; exact h1
      linarith
    · have hA_pos : 0 < A_bar := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hstep := h_core (b / A_bar) (div_pos hb_pos hA_pos)
      have hid : G_const * ((b / A_bar) * A_bar ^ 2 + b ^ 2 / (b / A_bar)) =
          2 * G_const * A_bar * b := by
        field_simp [hA_pos.ne', hb_pos.ne']; ring
      linarith

private lemma thm42_RL_bound {c p L₀ θ γ ρ L α ε₃ : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hL₀ : 0 < L₀) (hα : 0 < α) (hθ : 0 < θ) (hγ : 0 < γ)
    (hρ : ρ ≤ θ) (hL : 0 < L) (hε₃ : 0 < ε₃) (hc0 : 0 ≤ c)
    (hcond : L₀ + α < (1 - Real.sqrt p) / 4)
    (hc_le1 : c ≤ γ * ρ / (1 + L₀ / (2 * L * ε₃)))
    (hr3_bd : (1 - p) * (4 + p) * (c / (2 * L)) + p * (c / (2 * L) * L₀ * (ε₃ + 1)) ≤
      p * ((1 - Real.sqrt p) / 4 - L₀ - α)) :
    (c / (2 * L)) * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤
      if L₀ / (3 - p) ≤ ε₃
      then (1 - Real.sqrt p) / 4 - L₀ - α else (9 / 16 : ℝ) * (γ * L₀ * θ) := by
  set r : ℝ := c / (2 * L)
  have h3mp_pos : 0 < 3 - p := by linarith
  by_cases hc : L₀ / (3 - p) ≤ ε₃
  · simp only [hc, ↓reduceIte, max_eq_left]
    have hmax : r * L₀ * (ε₃ + 1) ≤ (1 - p) * (4 + p) * r / p + r * L₀ * (ε₃ + 1) := by
      have : 0 ≤ (1 - p) * (4 + p) * r / p := by have := sub_pos.mpr hp1; positivity
      linarith
    have h1 := div_le_div_of_nonneg_right hr3_bd hp.le
    have hid1 : ((1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1))) / p =
        (1 - p) * (4 + p) * r / p + r * L₀ * (ε₃ + 1) := by field_simp [hp.ne']
    have hid2 : p * ((1 - Real.sqrt p) / 4 - L₀ - α) / p =
        (1 - Real.sqrt p) / 4 - L₀ - α := mul_div_cancel_left₀ _ hp.ne'
    linarith
  · simp only [hc, ↓reduceIte, max_eq_right (le_of_not_ge hc)]
    have hlt : ε₃ < L₀ / (3 - p) := lt_of_not_ge hc
    have h2 : c * (L₀ / (2 * L * ε₃)) ≤ γ * ρ := by
      have h1 : c * (1 + L₀ / (2 * L * ε₃)) ≤ γ * ρ := (le_div_iff₀ (by positivity)).mp hc_le1
      have hadd : c * (L₀ / (2 * L * ε₃)) ≤ c * (1 + L₀ / (2 * L * ε₃)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc0
      exact hadd.trans h1
    have hrL₀ : r * L₀ ≤ γ * θ * (L₀ / (3 - p)) := by
      have hmul : r * L₀ / ε₃ ≤ γ * θ := by
        have hid : r * L₀ / ε₃ = c * (L₀ / (2 * L * ε₃)) := by
          dsimp only [r]; field_simp [hL.ne', hε₃.ne']
        exact hid ▸ h2.trans (mul_le_mul_of_nonneg_left hρ hγ.le)
      have h1 : r * L₀ ≤ γ * θ * ε₃ := (div_le_iff₀ hε₃).mp hmul
      exact h1.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))
    have hfac : (L₀ / (3 - p)) * (L₀ / (3 - p) + 1) ≤ (9 / 16 : ℝ) * L₀ := by
      have hbd_4 : L₀ < (1 - Real.sqrt p) / 4 := by linarith
      have hbd_quarter : L₀ ≤ 1 / 4 := by linarith [Real.sqrt_nonneg p]
      have h3mp_ge2 : 2 ≤ 3 - p := by linarith
      have h_div : L₀ / (3 - p) ≤ 1 / 8 :=
        (div_le_div_of_nonneg_left hL₀.le zero_lt_two h3mp_ge2).trans (by linarith)
      have h_mul : (L₀ / (3 - p)) * (L₀ / (3 - p) + 1) ≤ (L₀ / 2) * (9 / 8) :=
        mul_le_mul (div_le_div_of_nonneg_left hL₀.le zero_lt_two h3mp_ge2)
          (by linarith) (by positivity) (by positivity)
      linarith
    have hL0p_nn : 0 ≤ L₀ / (3 - p) + 1 := add_nonneg (div_nonneg hL₀.le h3mp_pos.le) zero_le_one
    calc
      r * L₀ * (L₀ / (3 - p) + 1) ≤ (γ * θ * (L₀ / (3 - p))) * (L₀ / (3 - p) + 1) :=
        mul_le_mul_of_nonneg_right hrL₀ hL0p_nn
      _ = γ * θ * ((L₀ / (3 - p)) * (L₀ / (3 - p) + 1)) := by ring
      _ ≤ γ * θ * ((9 / 16 : ℝ) * L₀) := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (9 / 16 : ℝ) * (γ * L₀ * θ) := by ring

private lemma thm42_combine_step
    {p L₀ α ε₃ y r R_L K_L K_req EGk1 EGk Ex Ew Ed Eyx Eyw Eyb R_rem a b A_bar : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hL₀ : 0 < L₀) (hα : 0 < α) (hε₃ : 0 < ε₃)
    (hcond : L₀ + α < (1 - Real.sqrt p) / 4)
    (hy0 : 0 ≤ y) (hy_a : y ≤ α) (hy_s : y ≤ Real.sqrt p * L₀ / 2)
    (hr0 : 0 ≤ r) (hb_nn : 0 ≤ b) (hA_nn : 0 ≤ A_bar)
    (ha_sq : a ^ 2 = Eyx) (hb_sq : b ^ 2 = Eyw) (hA_sq : A_bar ^ 2 = Eyb)
    (hRL_def : R_L = r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1))
    (hKL_def : K_L = L₀ + R_L)
    (hr3_bd : (1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1)) ≤
      p * ((1 - Real.sqrt p) / 4 - L₀ - α))
    (hRL_bd : R_L ≤ if L₀ / (3 - p) ≤ ε₃ then (1 - Real.sqrt p) / 4 - L₀ - α else (9 / 16 : ℝ) * y)
    (h_no_eta : R_rem + EGk1 ≤ EGk - (1 - p - L₀) * Eyx - (p / 4) * Eyw + L₀ * Eyb +
      2 * y * A_bar * b)
    (hA_le_tri : A_bar ≤ (1 - p) * a + p * b)
    (heq40_Kreq : K_req * Ex ≤ R_rem + (3 - p) * p * r * Eyw)
    (heq42 : r * Ew - (1 - p) * (4 + p) * r * Eyw ≤ 2 * r * Ex)
    (hr_Ed : r * Ed ≤ R_L * Eyb + (r * L₀ / max ε₃ (L₀ / (3 - p))) * Ex)
    (hE_Gamk1 : EGk1 = (1 - p) * Ex + Ew + Ed)
    (hK_req_def : K_req = r * ((3 - p) + L₀ / max ε₃ (L₀ / (3 - p)))) :
    (1 + r) * EGk1 ≤ EGk := by
  have hRL_bd' : r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) ≤
      if L₀ / (3 - p) ≤ ε₃ then (1 - Real.sqrt p) / 4 - L₀ - α else (9 / 16 : ℝ) * y :=
    hRL_def ▸ hRL_bd
  have hKL_def' : K_L = L₀ + r * L₀ * (max ε₃ (L₀ / (3 - p)) + 1) := by rw [hKL_def, hRL_def]
  have hpoly := thm42_poly_nonneg hp0 hp1 hL₀ hα hcond hε₃ hy0 hy_a hy_s hr0 hr3_bd hRL_bd' hKL_def'
  rcases hpoly with ⟨hca2_nn, hcb2_nn, hcab_sq⟩
  set ca2 := 1 - p - L₀ - K_L * (1 - p) ^ 2
  set cb2 := p / 4 - (4 - 2 * p ^ 2) * r - K_L * p ^ 2 - 2 * y * p
  set cab := 2 * (K_L * (1 - p) * p + y * (1 - p))
  have h_quad_nn : 0 ≤ ca2 * Eyx - cab * a * b + cb2 * Eyw := by
    rw [← ha_sq, ← hb_sq]
    by_cases hca0 : ca2 = 0
    · have hcab0 : cab = 0 := by
        have hsq0 : cab ^ 2 ≤ 0 := by
          have : 4 * ca2 * cb2 = 0 := by rw [hca0]; ring
          linarith [hcab_sq]
        exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      have hz : ca2 * a ^ 2 - cab * a * b + cb2 * b ^ 2 = cb2 * b ^ 2 := by rw [hca0, hcab0]; ring
      rw [hz]; exact mul_nonneg hcb2_nn (sq_nonneg b)
    · have hca_pos : 0 < ca2 := lt_of_le_of_ne hca2_nn (Ne.symm hca0)
      have hcomp : 4 * ca2 * (ca2 * a ^ 2 - cab * a * b + cb2 * b ^ 2) =
          (2 * ca2 * a - cab * b) ^ 2 + (4 * ca2 * cb2 - cab ^ 2) * b ^ 2 := by ring
      have hrhs : 0 ≤ (2 * ca2 * a - cab * b) ^ 2 + (4 * ca2 * cb2 - cab ^ 2) * b ^ 2 := by
        have : 0 ≤ 4 * ca2 * cb2 - cab ^ 2 := sub_nonneg.mpr hcab_sq
        positivity
      rw [← hcomp] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs (by positivity)
  have hA_sq_le : Eyb ≤ ((1 - p) * a + p * b) ^ 2 := hA_sq ▸ pow_le_pow_left₀ hA_nn hA_le_tri 2
  have hRL_nn : 0 ≤ R_L := by
    rw [hRL_def]
    have : 0 ≤ L₀ / (3 - p) := div_nonneg hL₀.le (by linarith)
    have : 0 ≤ max ε₃ (L₀ / (3 - p)) + 1 := by linarith [le_max_left ε₃ (L₀ / (3 - p))]
    positivity
  have hKL_nn : 0 ≤ K_L := by rw [hKL_def]; linarith
  have hA_lin_le : K_L * Eyb + 2 * y * A_bar * b ≤
      K_L * (1 - p) ^ 2 * Eyx + 2 * (K_L * (1 - p) * p + y * (1 - p)) * a * b +
        (K_L * p ^ 2 + 2 * y * p) * Eyw := by
    have h1 := mul_le_mul_of_nonneg_left hA_sq_le hKL_nn
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le_tri hb_nn)
      (by positivity : 0 ≤ 2 * y)
    have hid1 : K_L * ((1 - p) * a + p * b) ^ 2 + 2 * y * (((1 - p) * a + p * b) * b) =
        K_L * (1 - p) ^ 2 * Eyx + 2 * (K_L * (1 - p) * p + y * (1 - p)) * a * b +
          (K_L * p ^ 2 + 2 * y * p) * Eyw := by rw [← ha_sq, ← hb_sq]; ring
    linarith
  have h_step_sum : (1 + r) * EGk1 =
      EGk1 + K_req * Ex + r * Ew - 2 * r * Ex - (r * L₀ / max ε₃ (L₀ / (3 - p))) * Ex + r * Ed := by
    rw [hE_Gamk1, hK_req_def]; ring
  have h_comb_r : (1 + r) * EGk1 ≤ EGk1 + R_rem +
      (4 - 2 * p ^ 2) * r * Eyw + R_L * Eyb := by
    have hr_id : (3 - p) * p * r * Eyw + (1 - p) * (4 + p) * r * Eyw =
        (4 - 2 * p ^ 2) * r * Eyw := by ring
    linarith [h_step_sum, heq40_Kreq, heq42, hr_Ed, hr_id]
  have hKL_Eyb : K_L * Eyb = L₀ * Eyb + R_L * Eyb := by rw [hKL_def]; ring
  dsimp only [ca2, cb2, cab] at h_quad_nn
  linarith [h_comb_r, h_no_eta, hA_lin_le, h_quad_nn, hKL_Eyb]

private theorem stoch_rLinear_step_dec
    {Ω Ξ_idx H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ ℱ_half : Filtration ℕ mΩ} {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p ρ L₀ α L ε₃ : ℝ}
    {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}
    (hAssump₀ : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M (fun _ ↦ L₀) θ β γ p ξ δ)
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B))
    (hp1 : p < 1) (hL₀_pos : 0 < L₀) (hL_le : ∀ k : ℕ, LSeq k ≤ L₀)
    (hα_pos : 0 < α) (hcond : L₀ + α < (1 - Real.sqrt p) / 4)
    (hε₃ : 0 < ε₃) (hL_ge : (3 - p) / 2 ≤ L)
    (hγ_eq : γ = min (Real.sqrt p / (2 * θ)) (min (p / β) (α / (L₀ * θ))))
    (x₀ w₀ u₀ xStar : H) (hxStar : xStar ∈ zeroSet (threeOpSum A B C))
    (h_gap_x : 0 < 1 - p - L₀ - α - (1 - p) * (α + L₀))
    (k : ℕ) (hk : 1 ≤ k) :
    let lam : ℝ := 1 - p
    let c : ℝ := min (γ * ρ / (1 + L₀ / (2 * L * ε₃)))
      (min (2 * L * (1 - p - L₀ - α - (1 - p) * (α + L₀)) / ((1 - p) * L₀ * (ε₃ + 1)))
        (L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) /
          (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1))))
    (1 + c / (2 * L)) * ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
        x₀ w₀ u₀ (k + 1) xStar ω ∂P ≤
      ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ k xStar ω ∂P := by
  intro lam c
  have hp : 0 < p := hAssump.p_pos
  have hθ : 0 < θ := hAssump.θ_pos
  have hβ : 0 < β := hAssump.cocoercive_C.pos
  have hρ : 0 < ρ := hStrB.pos
  have hγ : 0 < γ := hAssump.γ_pos
  have hS := hAssump.mem_P
  have hL_pos_val : 0 < L := by linarith
  have hsqrtp_lt1 : Real.sqrt p < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hp1)
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith
  have h_one_sub_lam : 1 - lam = p := by dsimp only [lam]; ring
  have h_gap_w : 0 < 1 - Real.sqrt p - 4 * (L₀ + α) := by linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 < γ * ρ / (1 + L₀ / (2 * L * ε₃)) := by positivity
    have h2 : 0 < 2 * L * (1 - p - L₀ - α - (1 - p) * (α + L₀)) /
        ((1 - p) * L₀ * (ε₃ + 1)) := by
      have hden : 0 < (1 - p) * L₀ * (ε₃ + 1) := by
        have : 0 < 1 - p := sub_pos.mpr hp1
        positivity
      exact div_pos (mul_pos (mul_pos zero_lt_two hL_pos_val) h_gap_x) hden
    have h3 : 0 < L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) /
        (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1)) := by
      have hden : 0 < 2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1) := by
        have : 0 < 1 - p := sub_pos.mpr hp1
        positivity
      exact div_pos (mul_pos (mul_pos hL_pos_val hp) h_gap_w) hden
    exact lt_min h1 (lt_min h2 h3)
  have hc_le1 : c ≤ γ * ρ / (1 + L₀ / (2 * L * ε₃)) := min_le_left _ _
  have hc_le3 : c ≤ L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) /
      (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hγ₁ : γ ≤ Real.sqrt p / (2 * θ) := hγ_eq ▸ min_le_left _ _
  have hγ₂ : γ ≤ p / β := hγ_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hγ₃ : γ ≤ α / (L₀ * θ) := hγ_eq ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hγL₀θ : γ * L₀ * θ ≤ α := by
    have := (le_div_iff₀ (mul_pos hL₀_pos hθ)).mp hγ₃
    linarith
  have hγβ2 : γ * β / 2 ≤ p / 2 := by
    have := (le_div_iff₀ hβ).mp hγ₂
    linarith
  have hγθ_halfp : γ * θ ≤ Real.sqrt p / 2 := by
    have hmul := (le_div_iff₀ (mul_pos zero_lt_two hθ)).mp hγ₁
    linarith
  have hγ2θ2 : γ ^ 2 * θ ^ 2 ≤ p / 4 := by
    have h2 : (γ * θ) ^ 2 ≤ (Real.sqrt p / 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hγ.le hθ.le) hγθ_halfp 2
    rw [mul_pow, div_pow, Real.sq_sqrt hp.le] at h2
    linarith
  by_cases hH : Subsingleton H
  · have hzero : ∀ j, (fun ω ↦ stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
        x₀ w₀ u₀ j xStar ω) = 0 := fun j ↦ funext fun ω ↦ by
      have hx : stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ j ω = xStar := hH.elim _ _
      have hw : stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ j ω = xStar := hH.elim _ _
      have hu : stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ j ω = 0 := hH.elim _ _
      have hy : stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (j - 1) ω =
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (j - 1) ω := hH.elim _ _
      rw [stochLyapunov_def, hx, hw, hu, hy, sub_self, sub_self, metricNorm_zero,
        zero_pow two_ne_zero, mul_zero, mul_zero, inner_zero_left, mul_zero, mul_zero,
        add_zero, add_zero, add_zero]
      rfl
    simp only [hzero k, hzero (k + 1), Pi.zero_apply, integral_zero, mul_zero, le_refl]
  · rw [not_subsingleton_iff_nontrivial] at hH
    have hρ_le_θ : ρ ≤ θ := stronglyMonotoneWrt_le_oracle_lip hAssump hStrB
    set xk := stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
    set wk := stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
    set xBark := stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
    set yk := stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
    set xk1 := stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)
    set wk1 := stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)
    set uk1 := stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)
    have hxk1_L2 := (memLp_stochX hAssump₀ lam x₀ w₀ u₀ (k + 1)).sub (memLp_const xStar)
    have hwk1_L2 := (memLp_stochW hAssump₀ lam x₀ w₀ u₀ (k + 1)).sub (memLp_const xStar)
    have huk1_L2 := memLp_stochU hAssump₀ lam x₀ w₀ u₀ (k + 1)
    have hyk_L2 := (memLp_stochY hAssump₀ lam x₀ w₀ u₀ k).sub (memLp_const xStar)
    have hyx_L2 := (memLp_stochY hAssump₀ lam x₀ w₀ u₀ k).sub
      (memLp_stochX hAssump₀ lam x₀ w₀ u₀ k)
    have hyw_L2 := (memLp_stochY hAssump₀ lam x₀ w₀ u₀ k).sub
      (memLp_stochW hAssump₀ lam x₀ w₀ u₀ k)
    have hyb_L2 := (memLp_stochY hAssump₀ lam x₀ w₀ u₀ k).sub
      (memLp_stochXBar hAssump₀ lam x₀ w₀ u₀ k)
    have hint_xk1 : Integrable (fun ω ↦ metricNorm S (xk1 ω - xStar) ^ 2) P :=
      integrable_metricNorm_sq_slc S hxk1_L2
    have hint_wk1 : Integrable (fun ω ↦ metricNorm S (wk1 ω - xStar) ^ 2) P :=
      integrable_metricNorm_sq_slc S hwk1_L2
    have hint_uk1 : Integrable (fun ω ↦ 2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ) P :=
      (huk1_L2.integrable_inner hxk1_L2).const_mul 2
    have hint_yk : Integrable (fun ω ↦ metricNorm S (yk ω - xStar) ^ 2) P :=
      integrable_metricNorm_sq_slc S hyk_L2
    have hint_yx : Integrable (fun ω ↦ metricNorm S (yk ω - xk ω) ^ 2) P :=
      integrable_metricNorm_sq_slc S hyx_L2
    have hint_yw : Integrable (fun ω ↦ metricNorm S (yk ω - wk ω) ^ 2) P :=
      integrable_metricNorm_sq_slc S hyw_L2
    have hint_yb : Integrable (fun ω ↦ metricNorm S (yk ω - xBark ω) ^ 2) P :=
      integrable_metricNorm_sq_slc S hyb_L2
    have hint_Gamk := integrable_stochLyapunov hAssump₀ lam x₀ w₀ u₀ xStar k
    have hint_Gamk1 := integrable_stochLyapunov hAssump₀ lam x₀ w₀ u₀ xStar (k + 1)
    have hint_xk1_yk : Integrable (fun ω ↦ metricNorm S (xk1 ω - yk ω) ^ 2) P :=
      integrable_metricNorm_sq_slc S
        ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ (k + 1)).sub (memLp_stochY hAssump₀ lam x₀ w₀ u₀ k))
    have hvar_cond := condExp_stochX_succ_sub_stochY_sq_le hAssump₀ lam x₀ w₀ u₀ k
    have hvar_int : ∫ ω, metricNorm S (xk1 ω - yk ω) ^ 2 ∂P ≤
        γ ^ 2 * θ ^ 2 * ∫ ω, metricNorm S (yk ω - wk ω) ^ 2 ∂P := by
      have hmon := integral_mono_ae integrable_condExp (hint_yw.const_mul (γ ^ 2 * θ ^ 2))
        hvar_cond
      rw [integral_condExp (ℱ.le k), integral_const_mul] at hmon
      exact hmon
    have hxw_cond := (condExp_stochX_succ_sub_stochW_succ_sq hAssump₀ lam x₀ w₀ u₀ k).2
    have hint_xw1 : Integrable (fun ω ↦ metricNorm S (xk1 ω - wk1 ω) ^ 2) P :=
      integrable_metricNorm_sq_slc S
        ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ (k + 1)).sub
          (memLp_stochW hAssump₀ lam x₀ w₀ u₀ (k + 1)))
    have hint_xw : Integrable (fun ω ↦ metricNorm S (xk1 ω - wk ω) ^ 2) P :=
      integrable_metricNorm_sq_slc S
        ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ (k + 1)).sub (memLp_stochW hAssump₀ lam x₀ w₀ u₀ k))
    have hxwk_pt : ∀ ω : Ω,
        metricNorm S (xk1 ω - wk ω) ^ 2 ≤
          2 * metricNorm S (xk1 ω - yk ω) ^ 2 + 2 * metricNorm S (yk ω - wk ω) ^ 2 := fun ω ↦ by
      have htri : metricNorm S (xk1 ω - wk ω) ≤
          metricNorm S (xk1 ω - yk ω) + metricNorm S (yk ω - wk ω) := by
        have hsub : xk1 ω - wk ω = (xk1 ω - yk ω) + (yk ω - wk ω) := by abel
        rw [hsub]; exact hS.metricNorm_add_le _ _
      have hsq := pow_le_pow_left₀ (metricNorm_nonneg _ _) htri 2
      have hdiff : 0 ≤ (metricNorm S (xk1 ω - yk ω) - metricNorm S (yk ω - wk ω)) ^ 2 :=
        sq_nonneg _
      linarith
    have hxw_int : ∫ ω, metricNorm S (xk1 ω - wk1 ω) ^ 2 ∂P ≤
        2 * (1 - p) * (1 + γ ^ 2 * θ ^ 2) * ∫ ω, metricNorm S (yk ω - wk ω) ^ 2 ∂P := by
      have hmon1 := integral_mono_ae integrable_condExp (integrable_condExp.const_mul (1 - p))
        hxw_cond.le
      rw [integral_condExp (ℱ.le k), integral_const_mul, integral_condExp (ℱ.le k)] at hmon1
      have hmon2 : ∫ ω, metricNorm S (xk1 ω - wk ω) ^ 2 ∂P ≤
          ∫ ω, (2 * metricNorm S (xk1 ω - yk ω) ^ 2 + 2 * metricNorm S (yk ω - wk ω) ^ 2) ∂P :=
        integral_mono hint_xw ((hint_xk1_yk.const_mul 2).add (hint_yw.const_mul 2)) hxwk_pt
      rw [integral_add (hint_xk1_yk.const_mul 2) (hint_yw.const_mul 2), integral_const_mul,
        integral_const_mul] at hmon2
      have hmon2' : ∫ ω, metricNorm S (xk1 ω - wk ω) ^ 2 ∂P ≤
          2 * (1 + γ ^ 2 * θ ^ 2) * ∫ ω, metricNorm S (yk ω - wk ω) ^ 2 ∂P := by
        dsimp only [xk1, wk, yk] at hmon2
        linarith [hvar_int]
      have hmul := mul_le_mul_of_nonneg_left hmon2' (sub_nonneg.mpr hp1.le)
      dsimp only [xk1, wk1, wk] at hmon1 ⊢
      linarith [hmon1, hmul]
    set Ex := ∫ ω, metricNorm S (xk1 ω - xStar) ^ 2 ∂P
    set Ew := ∫ ω, metricNorm S (wk1 ω - xStar) ^ 2 ∂P
    set Exw1 := ∫ ω, metricNorm S (xk1 ω - wk1 ω) ^ 2 ∂P
    set Eyx := ∫ ω, metricNorm S (yk ω - xk ω) ^ 2 ∂P
    set Eyw := ∫ ω, metricNorm S (yk ω - wk ω) ^ 2 ∂P
    set Eyb := ∫ ω, metricNorm S (yk ω - xBark ω) ^ 2 ∂P
    set Eyk := ∫ ω, metricNorm S (yk ω - xStar) ^ 2 ∂P
    set Ed := ∫ ω, (2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ + L₀ * metricNorm S (yk ω - xBark ω) ^ 2) ∂P
    set EGk := ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ k xStar ω ∂P
    set EGk1 := ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
      x₀ w₀ u₀ (k + 1) xStar ω ∂P
    have hEx_nn : 0 ≤ Ex := integral_nonneg fun _ ↦ sq_nonneg _
    have hEyx_nn : 0 ≤ Eyx := integral_nonneg fun _ ↦ sq_nonneg _
    have hEyw_nn : 0 ≤ Eyw := integral_nonneg fun _ ↦ sq_nonneg _
    have hEyb_nn : 0 ≤ Eyb := integral_nonneg fun _ ↦ sq_nonneg _
    have hEyk_nn : 0 ≤ Eyk := integral_nonneg fun _ ↦ sq_nonneg _
    set r : ℝ := c / (2 * L)
    have hr_pos : 0 < r := div_pos hc_pos (mul_pos zero_lt_two hL_pos_val)
    set ε₃' : ℝ := max ε₃ (L₀ / (3 - p))
    have hε₃'_pos : 0 < ε₃' := lt_of_lt_of_le hε₃ (le_max_left _ _)
    set R_L : ℝ := r * L₀ * (ε₃' + 1)
    set K_L : ℝ := L₀ + R_L
    set K_req : ℝ := r * ((3 - p) + L₀ / ε₃')
    have h3mp_pos : 0 < 3 - p := by linarith
    have hK_req_pos : 0 < K_req := by positivity
    have hK_req_le_gam_rho : K_req ≤ γ * ρ := by
      have h1 : (3 - p) + L₀ / ε₃' ≤ 2 * L + L₀ / ε₃ := by
        have hle1 : 3 - p ≤ 2 * L := by linarith
        have hle2 : L₀ / ε₃' ≤ L₀ / ε₃ :=
          div_le_div_of_nonneg_left hL₀_pos.le hε₃ (le_max_left _ _)
        linarith
      have h2 : c * (1 + L₀ / (2 * L * ε₃)) ≤ γ * ρ :=
        (le_div_iff₀ (by positivity)).mp hc_le1
      have hid : r * (2 * L + L₀ / ε₃) = c * (1 + L₀ / (2 * L * ε₃)) := by
        dsimp only [r]
        field_simp [hL_pos_val.ne', hε₃.ne']
      calc
        K_req = r * ((3 - p) + L₀ / ε₃') := rfl
        _ ≤ r * (2 * L + L₀ / ε₃) := mul_le_mul_of_nonneg_left h1 hr_pos.le
        _ = c * (1 + L₀ / (2 * L * ε₃)) := hid
        _ ≤ γ * ρ := h2
    have hK_req_le_3mp : K_req ≤ 2 * (3 - p) * r := by
      have h1 : L₀ / ε₃' ≤ 3 - p :=
        (div_le_iff₀ hε₃'_pos).mpr (by
          calc
            L₀ = (3 - p) * (L₀ / (3 - p)) := by field_simp [h3mp_pos.ne']
            _ ≤ (3 - p) * ε₃' := mul_le_mul_of_nonneg_left (le_max_right _ _) h3mp_pos.le)
      have h2 : (3 - p) + L₀ / ε₃' ≤ 2 * (3 - p) := by linarith
      calc
        K_req = r * ((3 - p) + L₀ / ε₃') := rfl
        _ ≤ r * (2 * (3 - p)) := mul_le_mul_of_nonneg_left h2 hr_pos.le
        _ = 2 * (3 - p) * r := by ring
    -- Tight eq. (40) with `s_40 = 2 γ ρ / K_req - 1 ≥ 1`
    set s_40 : ℝ := 2 * γ * ρ / K_req - 1
    have hs40_ge1 : 1 ≤ s_40 := by
      dsimp only [s_40]
      have h2 : 2 ≤ 2 * γ * ρ / K_req := (le_div_iff₀ hK_req_pos).mpr (by linarith)
      linarith
    have heq40_pt : ∀ ω : Ω,
        metricNorm S (xk1 ω - xStar) ^ 2 ≤
          (1 + s_40) * metricNorm S (yk ω - xStar) ^ 2 +
            (1 + 1 / s_40) * metricNorm S (xk1 ω - yk ω) ^ 2 := fun ω ↦ by
      have htri : metricNorm S (xk1 ω - xStar) ≤
          metricNorm S (yk ω - xStar) + metricNorm S (xk1 ω - yk ω) := by
        have hsub : xk1 ω - xStar = (yk ω - xStar) + (xk1 ω - yk ω) := by abel
        rw [hsub]; exact hS.metricNorm_add_le _ _
      set u := metricNorm S (yk ω - xStar)
      set v := metricNorm S (xk1 ω - yk ω)
      have hsq : metricNorm S (xk1 ω - xStar) ^ 2 ≤ (u + v) ^ 2 :=
        pow_le_pow_left₀ (metricNorm_nonneg _ _) htri 2
      have hyoung : 2 * (u * v) ≤ s_40 * u ^ 2 + (1 / s_40) * v ^ 2 := by
        have hp : 0 ≤ s_40 * (u - v / s_40) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have hid : s_40 * (u - v / s_40) ^ 2 = s_40 * u ^ 2 - 2 * (u * v) + (1 / s_40) * v ^ 2 := by
          field_simp [(by linarith : s_40 ≠ 0)]; ring
        linarith
      linarith
    have heq40_Kreq : K_req * Ex ≤ 2 * γ * ρ * Eyk + (3 - p) * p * r * Eyw := by
      have hmon : Ex ≤ (1 + s_40) * Eyk +
          (1 + 1 / s_40) * ∫ ω, metricNorm S (xk1 ω - yk ω) ^ 2 ∂P := by
        have hadd : Integrable (fun ω ↦ (1 + s_40) * metricNorm S (yk ω - xStar) ^ 2 +
            (1 + 1 / s_40) * metricNorm S (xk1 ω - yk ω) ^ 2) P :=
          (hint_yk.const_mul (1 + s_40)).add (hint_xk1_yk.const_mul (1 + 1 / s_40))
        have hm := integral_mono hint_xk1 hadd heq40_pt
        have heq_r : ∫ ω, ((1 + s_40) * metricNorm S (yk ω - xStar) ^ 2 +
              (1 + 1 / s_40) * metricNorm S (xk1 ω - yk ω) ^ 2) ∂P =
            (1 + s_40) * Eyk + (1 + 1 / s_40) * ∫ ω, metricNorm S (xk1 ω - yk ω) ^ 2 ∂P := by
          rw [integral_add (hint_yk.const_mul _) (hint_xk1_yk.const_mul _),
            integral_const_mul, integral_const_mul]
        exact hm.trans_eq heq_r
      have hmul := mul_le_mul_of_nonneg_left hmon hK_req_pos.le
      have hid1 : K_req * (1 + s_40) = 2 * γ * ρ := by
        dsimp only [s_40]
        field_simp [hK_req_pos.ne']
        ring
      have h1s : 1 + 1 / s_40 ≤ 2 := by
        have : 1 / s_40 ≤ 1 := (div_le_one (by linarith)).mpr hs40_ge1
        linarith
      have hcoeff_bd : K_req * (1 + 1 / s_40) * (γ ^ 2 * θ ^ 2) ≤ (3 - p) * p * r := by
        have h_nonneg : 0 ≤ K_req * (1 + 1 / s_40) := by positivity
        have h1 : K_req * (1 + 1 / s_40) * (γ ^ 2 * θ ^ 2) ≤
            K_req * (1 + 1 / s_40) * (p / 4) :=
          mul_le_mul_of_nonneg_left hγ2θ2 h_nonneg
        have h2 : K_req * (1 + 1 / s_40) ≤ 2 * (3 - p) * r * 2 :=
          mul_le_mul hK_req_le_3mp h1s (by positivity) (by positivity)
        have h3 : K_req * (1 + 1 / s_40) * (p / 4) ≤ (2 * (3 - p) * r * 2) * (p / 4) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        linarith
      have h_var_mul :=
        mul_le_mul_of_nonneg_left hvar_int (by positivity : 0 ≤ K_req * (1 + 1 / s_40))
      have h_ew_mul := mul_le_mul_of_nonneg_right hcoeff_bd hEyw_nn
      calc
        K_req * Ex ≤ K_req * (1 + s_40) * Eyk +
            K_req * (1 + 1 / s_40) * ∫ ω, metricNorm S (xk1 ω - yk ω) ^ 2 ∂P := by
          linarith
        _ = 2 * γ * ρ * Eyk + K_req * (1 + 1 / s_40) * ∫ ω, metricNorm S (xk1 ω - yk ω) ^ 2 ∂P := by
          rw [hid1]
        _ ≤ 2 * γ * ρ * Eyk + (K_req * (1 + 1 / s_40) * (γ ^ 2 * θ ^ 2)) * Eyw := by
          linarith
        _ ≤ 2 * γ * ρ * Eyk + (3 - p) * p * r * Eyw := by linarith
    -- Eq. (42): `r * Ew ≤ 2 * r * Ex + (1 - p) * (4 + p) * r * Eyw`
    have heq42 : r * Ew - (1 - p) * (4 + p) * r * Eyw ≤ 2 * r * Ex := by
      have hpt : ∀ ω : Ω,
          metricNorm S (wk1 ω - xStar) ^ 2 ≤
            2 * metricNorm S (xk1 ω - xStar) ^ 2 + 2 * metricNorm S (xk1 ω - wk1 ω) ^ 2 :=
        fun ω ↦ by
          have htri : metricNorm S (wk1 ω - xStar) ≤
              metricNorm S (xk1 ω - xStar) + metricNorm S (xk1 ω - wk1 ω) := by
            have hsub : wk1 ω - xStar = (xk1 ω - xStar) + -(xk1 ω - wk1 ω) := by abel
            rw [hsub]
            exact (hS.metricNorm_add_le _ _).trans_eq (by rw [metricNorm_neg])
          have hsq := pow_le_pow_left₀ (metricNorm_nonneg _ _) htri 2
          have hdiff : 0 ≤ (metricNorm S (xk1 ω - xStar) - metricNorm S (xk1 ω - wk1 ω)) ^ 2 :=
            sq_nonneg _
          linarith
      have hmon : Ew ≤ 2 * Ex + 2 * Exw1 := by
        have hadd : Integrable (fun ω ↦ 2 * metricNorm S (xk1 ω - xStar) ^ 2 +
            2 * metricNorm S (xk1 ω - wk1 ω) ^ 2) P :=
          (hint_xk1.const_mul 2).add (hint_xw1.const_mul 2)
        have hm := integral_mono hint_wk1 hadd hpt
        have heq_r : ∫ ω, (2 * metricNorm S (xk1 ω - xStar) ^ 2 +
              2 * metricNorm S (xk1 ω - wk1 ω) ^ 2) ∂P = 2 * Ex + 2 * Exw1 := by
          rw [integral_add (hint_xk1.const_mul 2) (hint_xw1.const_mul 2), integral_const_mul,
            integral_const_mul]
        exact hm.trans_eq heq_r
      have hmul := mul_le_mul_of_nonneg_left hmon hr_pos.le
      have hmul_xw := mul_le_mul_of_nonneg_left hxw_int (by positivity : 0 ≤ 2 * r)
      have h1pg : (1 - p) * (1 + γ ^ 2 * θ ^ 2) ≤ (1 - p) * (4 + p) / 4 := by
        have h1 : 1 + γ ^ 2 * θ ^ 2 ≤ (4 + p) / 4 := by linarith
        exact (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1.le)).trans_eq (by ring)
      have hmul_c : (2 * r) * (2 * (1 - p) * (1 + γ ^ 2 * θ ^ 2)) ≤ (1 - p) * (4 + p) * r := by
        calc
          (2 * r) * (2 * (1 - p) * (1 + γ ^ 2 * θ ^ 2)) =
              (4 * r) * ((1 - p) * (1 + γ ^ 2 * θ ^ 2)) := by ring
          _ ≤ (4 * r) * ((1 - p) * (4 + p) / 4) := mul_le_mul_of_nonneg_left h1pg (by positivity)
          _ = (1 - p) * (4 + p) * r := by ring
      have hbd2 := mul_le_mul_of_nonneg_right hmul_c hEyw_nn
      linarith
    -- Unsplit `d_{k+1}` bound with `ε₃'`
    have heq47_pt : ∀ ω : Ω,
        2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ + L₀ * metricNorm S (yk ω - xBark ω) ^ 2 ≤
          L₀ * (ε₃' + 1) * metricNorm S (yk ω - xBark ω) ^ 2 +
            (L₀ / ε₃') * metricNorm S (xk1 ω - xStar) ^ 2 := fun ω ↦ by
      have hu_le : metricNorm (metricInv S) (uk1 ω) ≤ L₀ * metricNorm S (yk ω - xBark ω) := by
        dsimp only [uk1, yk, xBark]
        rw [stochU_succ]
        exact ((hAssump.lipschitz_kernel k).mono (hL_le k)).bound _ _
      exact stoch_d_succ_bound_unsplit hS hL₀_pos hε₃'_pos hu_le
    have heq47 : Ed ≤ L₀ * (ε₃' + 1) * Eyb + (L₀ / ε₃') * Ex := by
      have hint_r : Integrable (fun ω ↦ L₀ * (ε₃' + 1) * metricNorm S (yk ω - xBark ω) ^ 2 +
          (L₀ / ε₃') * metricNorm S (xk1 ω - xStar) ^ 2) P :=
        (hint_yb.const_mul _).add (hint_xk1.const_mul _)
      have hint_l : Integrable (fun ω ↦
          2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ + L₀ * metricNorm S (yk ω - xBark ω) ^ 2) P :=
        hint_uk1.add (hint_yb.const_mul L₀)
      have hmon := integral_mono hint_l hint_r heq47_pt
      have heq_r : ∫ ω, (L₀ * (ε₃' + 1) * metricNorm S (yk ω - xBark ω) ^ 2 +
            (L₀ / ε₃') * metricNorm S (xk1 ω - xStar) ^ 2) ∂P =
          L₀ * (ε₃' + 1) * Eyb + (L₀ / ε₃') * Ex := by
        rw [integral_add (hint_yb.const_mul _) (hint_xk1.const_mul _),
          integral_const_mul, integral_const_mul]
      exact hmon.trans_eq heq_r
    have hE_Gamk1 : EGk1 = (1 - p) * Ex + Ew + Ed := by
      have hfun : stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar =
          fun ω ↦ (1 - p) * metricNorm S (xk1 ω - xStar) ^ 2 +
            metricNorm S (wk1 ω - xStar) ^ 2 +
            (2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ + L₀ * metricNorm S (yk ω - xBark ω) ^ 2) := by
        ext ω; rw [stochLyapunov_succ]
        dsimp only [lam, xk1, wk1, uk1, yk, xBark]
        have hp_div : (1 - (1 - p)) / p = 1 := by field_simp [hp.ne']; ring
        rw [hp_div, one_mul]; ring
      have hint_lhs1 : Integrable (fun ω ↦
          (1 - p) * metricNorm S (xk1 ω - xStar) ^ 2 + metricNorm S (wk1 ω - xStar) ^ 2) P :=
        (hint_xk1.const_mul (1 - p)).add hint_wk1
      have hint_lhs2 : Integrable (fun ω ↦
          2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ + L₀ * metricNorm S (yk ω - xBark ω) ^ 2) P :=
        hint_uk1.add (hint_yb.const_mul L₀)
      dsimp only [EGk1, Ex, Ew, Ed]
      rw [hfun, integral_add hint_lhs1 hint_lhs2,
        integral_add (hint_xk1.const_mul (1 - p)) hint_wk1, integral_const_mul]
    -- Apply `stochLyapunov_condExp_succ_le_of_stronglyMonotone_young` for arbitrary `η₀ > 0`
    have hyoung_step : ∀ η₀ : ℝ, 0 < η₀ →
        2 * γ * ρ * Eyk + EGk1 ≤
          EGk - (lam - L₀) * Eyx -
            (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * L₀ * θ / η₀) * Eyw +
            (γ * L₀ * θ * η₀ + L₀) * Eyb := fun η₀ hη₀ ↦ by
      have h39 := stochLyapunov_condExp_succ_le_of_stronglyMonotone_young hAssump₀ hStrB hη₀
        lam x₀ w₀ u₀ hxStar hk
      have hint_sub1 : Integrable (fun ω ↦
          stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
            (lam - L₀) * metricNorm S (yk ω - xk ω) ^ 2) P :=
        hint_Gamk.sub (hint_yx.const_mul _)
      have hint_sub2 : Integrable (fun ω ↦
          (stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
            (lam - L₀) * metricNorm S (yk ω - xk ω) ^ 2) -
            (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * L₀ * θ / η₀) *
              metricNorm S (yk ω - wk ω) ^ 2) P :=
        hint_sub1.sub (hint_yw.const_mul _)
      have hint_rhs : Integrable (fun ω ↦
          ((stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
            (lam - L₀) * metricNorm S (yk ω - xk ω) ^ 2) -
            (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * L₀ * θ / η₀) *
              metricNorm S (yk ω - wk ω) ^ 2) +
            (γ * L₀ * θ * η₀ + L₀) * metricNorm S (yk ω - xBark ω) ^ 2) P :=
        hint_sub2.add (hint_yb.const_mul _)
      have hmon := integral_mono_ae integrable_condExp hint_rhs h39
      rw [integral_condExp (ℱ.le k), integral_add (hint_yk.const_mul (2 * γ * ρ)) hint_Gamk1,
        integral_const_mul, integral_add hint_sub2 (hint_yb.const_mul _),
        integral_sub hint_sub1 (hint_yw.const_mul _), integral_sub hint_Gamk (hint_yx.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hmon
      exact hmon
    set a := Real.sqrt Eyx
    set b := Real.sqrt Eyw
    set A_bar := Real.sqrt Eyb
    have ha_sq : a ^ 2 = Eyx := Real.sq_sqrt hEyx_nn
    have hb_sq : b ^ 2 = Eyw := Real.sq_sqrt hEyw_nn
    have hA_sq : A_bar ^ 2 = Eyb := Real.sq_sqrt hEyb_nn
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have hA_nn : 0 ≤ A_bar := Real.sqrt_nonneg _
    -- Eliminate `η₀` to obtain `2 γ L₀ θ A_bar b`
    have h_no_eta : 2 * γ * ρ * Eyk + EGk1 ≤
        EGk - (1 - p - L₀) * Eyx - (p / 4) * Eyw + L₀ * Eyb + 2 * (γ * L₀ * θ) * A_bar * b := by
      refine thm42_eliminate_eta (Eyx := Eyx) hb_nn hA_nn (by positivity) fun η₀ hη₀ ↦ ?_
      have hstep := hyoung_step η₀ hη₀
      have hp_bd : p / 4 - γ * L₀ * θ / η₀ ≤
          1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * L₀ * θ / η₀ := by
        rw [h_one_sub_lam]; linarith [hγ2θ2, hγβ2]
      have hm1 := mul_le_mul_of_nonneg_right hp_bd hEyw_nn
      rw [h_one_sub_lam] at hstep hm1
      have hid_r : (EGk - (1 - p - L₀) * Eyx - (p / 4) * Eyw + L₀ * Eyb) +
            (γ * L₀ * θ) * (η₀ * A_bar ^ 2 + b ^ 2 / η₀) =
          EGk - (1 - p - L₀) * Eyx - (p / 4 - γ * L₀ * θ / η₀) * Eyw +
            (γ * L₀ * θ * η₀ + L₀) * Eyb := by
        rw [hb_sq, hA_sq]; ring
      rw [hid_r]; linarith
    -- Triangle inequality in `L²(P)`: `A_bar ≤ (1 - p) a + p b`
    have hA_le_tri : A_bar ≤ (1 - p) * a + p * b := by
      have htri := integral_metricNorm_combo_sq_le S hS hp.le hp1.le hyx_L2 hyw_L2
      dsimp only [A_bar, a, b, Eyb, Eyx, Eyw, yk, xBark, xk, wk]
      refine le_trans (le_of_eq ?_) htri
      congr 1; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      simp only [Pi.sub_apply]
      rw [stochXBar_def]; dsimp only [lam]
      simp only [smul_sub, sub_smul, one_smul]; abel_nf
    have hr3_bd : (1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1)) ≤
        p * ((1 - Real.sqrt p) / 4 - L₀ - α) := by
      have hdiv : c * (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1)) ≤
          L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) :=
        (le_div_iff₀ (by have := sub_pos.mpr hp1; positivity)).mp hc_le3
      have hdiv2 := div_le_div_of_nonneg_right hdiv (by positivity : 0 ≤ 4 * L)
      have hid1 : c * (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1)) / (4 * L) =
          (1 - p) * (4 + p) * r + p * (r * L₀ * (ε₃ + 1)) := by
        dsimp only [r]; field_simp [hL_pos_val.ne']; ring
      have hid2 : L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) / (4 * L) =
          p * ((1 - Real.sqrt p) / 4 - L₀ - α) := by field_simp [hL_pos_val.ne']; ring
      linarith
    have hRL_bd : R_L ≤ if L₀ / (3 - p) ≤ ε₃
        then (1 - Real.sqrt p) / 4 - L₀ - α else (9 / 16 : ℝ) * (γ * L₀ * θ) :=
      thm42_RL_bound hp hp1 hL₀_pos hα_pos hθ hγ hρ_le_θ hL_pos_val hε₃ hc_pos.le
        hcond hc_le1 hr3_bd
    have hγL₀θ_sq : γ * L₀ * θ ≤ Real.sqrt p * L₀ / 2 := by
      calc
        γ * L₀ * θ = (γ * θ) * L₀ := by ring
        _ ≤ (Real.sqrt p / 2) * L₀ := mul_le_mul_of_nonneg_right hγθ_halfp hL₀_pos.le
        _ = Real.sqrt p * L₀ / 2 := by ring
    have hr_Ed : r * Ed ≤ R_L * Eyb + (r * L₀ / ε₃') * Ex := by
      have hmul := mul_le_mul_of_nonneg_left heq47 hr_pos.le
      have hid : r * (L₀ * (ε₃' + 1) * Eyb + L₀ / ε₃' * Ex) = R_L * Eyb + (r * L₀ / ε₃') * Ex := by
        dsimp only [R_L]; ring
      exact hmul.trans_eq hid
    exact thm42_combine_step hp hp1 hL₀_pos hα_pos hε₃ hcond (by positivity) hγL₀θ
      hγL₀θ_sq hr_pos.le hb_nn hA_nn ha_sq hb_sq hA_sq rfl rfl hr3_bd hRL_bd
      h_no_eta hA_le_tri heq40_Kreq heq42 hr_Ed hE_Gamk1 rfl

/-- Theorem 4.2 (`\label{linear2}`, eqs. `\label{38}`–`\label{46}`, L920–1105):
under Assumption 4.1 on a real Hilbert space where `B` is `ρ`-strongly monotone w.r.t. `S`,
with `p ∈ (0, 1)`, `λ = 1 - p`, uniform Lipschitz bound `0 < L₀` (`∀ k, L_k ≤ L₀`), `α > 0`,
strict interior step-size budget `L₀ + α < (1 - √p) / 4`, `ε₃ > 0`, `L ≥ (3 - p) / 2`, and
`γ = min (√p / (2 θ)) (min (p / β) (α / (L₀ θ)))`:
1. `zer(A + B + C)` is a singleton `{xStar}`;
2. for the paper's exact rate constant `c > 0`, the deterministic-weighted `S`-norm residual decays
   `R`-linearly in expectation:
   `(1 - p - L₀) * E‖x_{k+1} - x*‖_S^2 ≤ E[Γ₁(x*)] / (1 + c / (2 L))^k` for all `k ≥ 1`;
3. `E‖x_k - x*‖^2` and `E‖x_k - x*‖_S^2` decay geometrically at rate `(1 + c / (2 L))⁻¹`; and
4. `x_k(ω) → x*` strongly `P`-almost surely. -/
theorem stochX_rLinear_convergence
    {Ω Ξ_idx H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ ℱ_half : Filtration ℕ mΩ} {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p ρ L₀ α L ε₃ : ℝ}
    {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B))
    (hp1 : p < 1)
    (hL₀_pos : 0 < L₀) (hL_le : ∀ k : ℕ, LSeq k ≤ L₀)
    (hα_pos : 0 < α)
    (hcond : L₀ + α < (1 - Real.sqrt p) / 4)
    (hε₃ : 0 < ε₃) (hL_ge : (3 - p) / 2 ≤ L)
    (hγ_eq : γ = min (Real.sqrt p / (2 * θ)) (min (p / β) (α / (L₀ * θ))))
    (x₀ w₀ u₀ : H) :
    let lam : ℝ := 1 - p
    let c : ℝ := min (γ * ρ / (1 + L₀ / (2 * L * ε₃)))
      (min (2 * L * (1 - p - L₀ - α - (1 - p) * (α + L₀)) / ((1 - p) * L₀ * (ε₃ + 1)))
        (L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) /
          (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1))))
    (∃! xStar : H, xStar ∈ zeroSet (threeOpSum A B C)) ∧
      ∀ xStar ∈ zeroSet (threeOpSum A B C),
        0 < c ∧ 0 < 1 - p - L₀ ∧
        (∀ k : ℕ, 1 ≤ k →
          (1 - p - L₀) * ∫ ω, metricNorm S
              (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - xStar) ^ 2 ∂P ≤
            (∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
              x₀ w₀ u₀ 1 xStar ω ∂P) / (1 + c / (2 * L)) ^ k) ∧
        (∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ k : ℕ,
          ∫ ω, ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar‖ ^ 2 ∂P ≤
            C_bd * (1 / (1 + c / (2 * L))) ^ k) ∧
        (∀ᵐ ω ∂P,
          Tendsto (fun k ↦ stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 xStar)) := by
  intro lam c
  have hStrSum := isStronglyMonotoneWrt_threeOpSum_of_B
    hAssump.maximalMonotone_A.isSetMonotone hStrB hAssump.cocoercive_C.isMonotoneOperator
  have hSub := hStrSum.subsingleton_zeroSet hAssump.mem_P
  obtain ⟨z₀, hz₀⟩ := hAssump.nonempty_sol
  refine ⟨⟨z₀, hz₀, fun y hy ↦ hSub hy hz₀⟩, fun xStar hxStar ↦ ?_⟩
  have hp : 0 < p := hAssump.p_pos
  have hθ : 0 < θ := hAssump.θ_pos
  have hβ : 0 < β := hAssump.cocoercive_C.pos
  have hρ : 0 < ρ := hStrB.pos
  have hγ : 0 < γ := hAssump.γ_pos
  have hS := hAssump.mem_P
  have hL_pos_val : 0 < L := by linarith
  have hsqrtp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsqrtp_lt1 : Real.sqrt p < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hp1)
  have hL₀_lt_one : L₀ < 1 := by linarith [hsqrtp_pos]
  have hAssump₀ : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M (fun _ ↦ L₀) θ β γ p ξ δ :=
    { hAssump with
      lipschitz_kernel := fun k ↦ (hAssump.lipschitz_kernel k).mono (hL_le k)
      L_nonneg := fun _ ↦ hL₀_pos.le
      L_lt_one := fun _ ↦ hL₀_lt_one }
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith
  have h_gap_x : 0 < 1 - p - L₀ - α - (1 - p) * (α + L₀) := by
    set s := Real.sqrt p
    have hs_sq : s ^ 2 = p := Real.sq_sqrt hp.le
    have hpoly : 0 < (1 - s) * (2 + 4 * s + s ^ 2) := by
      have hs1 : 0 < 1 - s := sub_pos.mpr hsqrtp_lt1
      have hpos2 : 0 < 2 + 4 * s + s ^ 2 := by positivity
      exact mul_pos hs1 hpos2
    have hpoly_id : 4 * ((1 - p) - (2 - p) * ((1 - s) / 4)) = (1 - s) * (2 + 4 * s + s ^ 2) := by
      rw [← hs_sq]; ring
    have hpos4 : 0 < (1 - p) - (2 - p) * ((1 - s) / 4) := by linarith
    have h2p_pos : 0 < 2 - p := by linarith
    have hlt_2p : (2 - p) * (α + L₀) < (2 - p) * ((1 - s) / 4) :=
      mul_lt_mul_of_pos_left (by rw [add_comm]; exact hcond) h2p_pos
    linarith
  have h1pL₀_pos : 0 < 1 - p - L₀ := by
    have hnn : 0 ≤ α + (1 - p) * (α + L₀) := by positivity
    linarith
  have h_gap_w : 0 < 1 - Real.sqrt p - 4 * (L₀ + α) := by linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 < γ * ρ / (1 + L₀ / (2 * L * ε₃)) := by positivity
    have h2 : 0 < 2 * L * (1 - p - L₀ - α - (1 - p) * (α + L₀)) /
        ((1 - p) * L₀ * (ε₃ + 1)) := by
      have hden : 0 < (1 - p) * L₀ * (ε₃ + 1) := by
        have : 0 < 1 - p := sub_pos.mpr hp1
        positivity
      exact div_pos (mul_pos (mul_pos zero_lt_two hL_pos_val) h_gap_x) hden
    have h3 : 0 < L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) /
        (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1)) := by
      have hden : 0 < 2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1) := by
        have : 0 < 1 - p := sub_pos.mpr hp1
        positivity
      exact div_pos (mul_pos (mul_pos hL_pos_val hp) h_gap_w) hden
    exact lt_min h1 (lt_min h2 h3)
  have hstep_dec : ∀ k : ℕ, 1 ≤ k →
      (1 + c / (2 * L)) * ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
          x₀ w₀ u₀ (k + 1) xStar ω ∂P ≤
        ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ k xStar ω ∂P :=
    fun k hk ↦ stoch_rLinear_step_dec hAssump₀ hAssump hStrB hp1 hL₀_pos hL_le hα_pos hcond
      hε₃ hL_ge hγ_eq x₀ w₀ u₀ xStar hxStar h_gap_x k hk
  have h1cL_pos : 0 < 1 + c / (2 * L) := by positivity
  have hGam_pow : ∀ k : ℕ, 1 ≤ k →
      ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω ∂P ≤
        (∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
          x₀ w₀ u₀ 1 xStar ω ∂P) / (1 + c / (2 * L)) ^ k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      simp only [zero_add, pow_one]
      exact (le_div_iff₀ h1cL_pos).mpr (by linarith [hstep_dec 1 le_rfl])
    | succ m ih =>
      have h1 : ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
            x₀ w₀ u₀ (m + 3) xStar ω ∂P ≤
          (∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
            x₀ w₀ u₀ (m + 2) xStar ω ∂P) / (1 + c / (2 * L)) :=
        (le_div_iff₀ h1cL_pos).mpr (by linarith [hstep_dec (m + 2) (by omega)])
      have h2 := div_le_div_of_nonneg_right (ih (by omega)) h1cL_pos.le
      rw [div_div, ← pow_succ] at h2
      exact h1.trans h2
  have hS_decay : ∀ k : ℕ, 1 ≤ k →
      (1 - p - L₀) * ∫ ω, metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - xStar) ^ 2 ∂P ≤
        (∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ
          x₀ w₀ u₀ 1 xStar ω ∂P) / (1 + c / (2 * L)) ^ k := fun k hk ↦ by
    have hlow_pt : ∀ ω : Ω, (1 - p - L₀) * metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - xStar) ^ 2 ≤
        stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω := fun ω ↦ by
      have hlb := stochLyapunov_lower_bound (A := A) (B := B) (C := C) (B_ξ := B_ξ)
        (M := M) (LSeq := fun _ ↦ L₀) (γ := γ) (p := p) (lam := lam) hS
        hAssump₀.lipschitz_kernel hAssump₀.L_nonneg ξ δ x₀ w₀ u₀ (Nat.le_add_left 1 k) xStar ω
      have hw_nn : 0 ≤ ((1 - lam) / p) * metricNorm S
          (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - xStar) ^ 2 := by positivity
      dsimp only [lam] at hlb hw_nn ⊢; linarith
    have hint_x := integrable_metricNorm_sq_slc S
      ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ (k + 1)).sub (memLp_const xStar))
    have hmon := integral_mono (hint_x.const_mul (1 - p - L₀))
      (integrable_stochLyapunov hAssump₀ lam x₀ w₀ u₀ xStar (k + 1)) hlow_pt
    rw [integral_const_mul] at hmon
    exact hmon.trans (hGam_pow k hk)
  -- Uniform geometric decay in `L²(P)` for all `k : ℕ`, plus `P`-a.s. strong convergence
  set E1 := ∫ ω, stochLyapunov S A B C B_ξ M (fun _ ↦ L₀) γ lam p ξ δ x₀ w₀ u₀ 1 xStar ω ∂P
  have hE1_nn : 0 ≤ E1 := integral_nonneg fun ω ↦
    stochLyapunov_nonneg hS hp hlam1 hAssump₀.lipschitz_kernel hAssump₀.L_nonneg ξ δ x₀ w₀ u₀
      le_rfl (by dsimp only [lam]; linarith [h_gap_x, hα_pos, hL₀_pos]) xStar ω
  obtain ⟨_, C₂, _, hC₂, hEqS⟩ := hS.norm_equiv
  set r : ℝ := 1 / (1 + c / (2 * L))
  have hr_pos : 0 < r := div_pos zero_lt_one h1cL_pos
  have hr_lt1 : r < 1 :=
    (div_lt_one h1cL_pos).mpr (by linarith [div_pos hc_pos (by linarith : 0 < 2 * L)])
  set C_bd : ℝ := max (∫ ω, ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 ω - xStar‖ ^ 2 ∂P)
    (max ((∫ ω, ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 1 ω - xStar‖ ^ 2 ∂P) / r)
      ((E1 * (1 + c / (2 * L))) / ((1 - p - L₀) * C₂ ^ 2)))
  have hC_bd_nn : 0 ≤ C_bd := (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_max_left _ _)
  have hL2_geom : ∀ k : ℕ,
      ∫ ω, ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar‖ ^ 2 ∂P ≤ C_bd * r ^ k := fun k ↦ by
    rcases k with _ | _ | m
    · simp only [pow_zero, mul_one]; exact le_max_left _ _
    · rw [pow_one]; exact (div_le_iff₀ hr_pos).mp ((le_max_left _ _).trans (le_max_right _ _))
    · have hS_m := hS_decay (m + 1) (Nat.le_add_left 1 m)
      have hint_std : Integrable (fun ω ↦
          ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 2) ω - xStar‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ (m + 2)).sub
            (memLp_const xStar)).aestronglyMeasurable).mp
          ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ (m + 2)).sub (memLp_const xStar))
      have hint_S : Integrable (fun ω ↦ metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 2) ω - xStar) ^ 2) P :=
        integrable_metricNorm_sq_slc S
          ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ (m + 2)).sub (memLp_const xStar))
      have hpt : ∀ ω : Ω, C₂ ^ 2 * ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 2) ω - xStar‖ ^ 2 ≤
          metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 2) ω - xStar) ^ 2 := fun ω ↦ by
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity)
          (hEqS (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 2) ω - xStar)).1 2
      have hmon := integral_mono (hint_std.const_mul (C₂ ^ 2)) hint_S hpt
      rw [integral_const_mul] at hmon
      have hcomb : ((1 - p - L₀) * C₂ ^ 2) *
          ∫ ω, ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 2) ω - xStar‖ ^ 2 ∂P ≤
          E1 / (1 + c / (2 * L)) ^ (m + 1) := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hmon h1pL₀_pos.le).trans hS_m
      have hden_pos : 0 < (1 - p - L₀) * C₂ ^ 2 := mul_pos h1pL₀_pos (sq_pos_of_pos hC₂)
      have hle_K : ∫ ω, ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 2) ω - xStar‖ ^ 2 ∂P ≤
          ((E1 * (1 + c / (2 * L))) / ((1 - p - L₀) * C₂ ^ 2)) * r ^ (m + 2) := by
        refine ((le_div_iff₀' hden_pos).mpr hcomb).trans_eq ?_
        have hr_pow : r ^ (m + 2) = (1 + c / (2 * L))⁻¹ ^ (m + 2) := by simp only [r, one_div]
        rw [hr_pow, inv_pow, pow_succ (1 + c / (2 * L)) (m + 1)]
        field_simp [h1cL_pos.ne', hden_pos.ne']
      exact hle_K.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (pow_nonneg hr_pos.le _))
  have hae_conv : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 xStar) := by
    have hsm_tsum : Summable (fun k ↦
        ∫ ω, ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar‖ ^ 2 ∂P) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hL2_geom
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left C_bd)
    have hint_norm : ∀ k : ℕ, Integrable
        (fun ω ↦ ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar‖ ^ 2) P := fun k ↦
      (memLp_two_iff_integrable_sq_norm
        ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ k).sub
          (memLp_const xStar)).aestronglyMeasurable).mp
        ((memLp_stochX hAssump₀ lam x₀ w₀ u₀ k).sub (memLp_const xStar))
    have hae_sum : ∀ᵐ ω ∂P,
        Summable (fun k ↦ ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar‖ ^ 2) :=
      ae_summable_of_nonneg_of_summable_integral hint_norm
        (fun _ ↦ ae_of_all P fun _ ↦ sq_nonneg _) hsm_tsum
    filter_upwards [hae_sum] with ω hsum
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hc_pos, h1pL₀_pos, hS_decay, ⟨C_bd, hC_bd_nn, hL2_geom⟩, hae_conv⟩

end StochasticLinearConvergence

end Papers.arxiv_2510_24489
