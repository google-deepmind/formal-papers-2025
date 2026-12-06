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

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2512_01732.StronglyConvex

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Strongly Convex Multi-Round Convergence, Communication Complexity, and Witness

Multi-round unrolling (`thm_sc_unroll`), communication complexity (`thm_sc_comm_complexity`), and
a genuine heterogeneous multi-node dynamic-network stochastic `ST-GT` witness
(`exists_nontrivial_stgt_sc_instance`) for Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik
Johansson, *Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method*
(`arXiv:2512.01732v1`). All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Multi-Round Unrolling and Communication Complexity -/

section Complexity

private lemma unroll_affine_contraction {α M : ℝ} (hα₁ : α ≤ 1) (hM : 0 ≤ M)
    {V : ℕ → ℝ} (hstep : ∀ r, V (r + 1) ≤ (1 - α) * V r + α * M) (R : ℕ) :
    V R ≤ (1 - α) ^ R * V 0 + M := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have hrec : ∀ r, V r ≤ (1 - α) ^ r * V 0 + (1 - (1 - α) ^ r) * M := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hm := mul_le_mul_of_nonneg_left ih h1α
      have hid : (1 - α) * ((1 - α) ^ r * V 0 + (1 - (1 - α) ^ r) * M) + α * M =
          (1 - α) ^ (r + 1) * V 0 + (1 - (1 - α) ^ (r + 1)) * M := by ring
      linarith [hstep r]
  have hpow_nn : 0 ≤ (1 - α) ^ R := pow_nonneg h1α R
  have hm_le : (1 - (1 - α) ^ R) * M ≤ M := by nlinarith
  linarith [hrec R]

/-- Multi-round unrolling of `thm_sc_tau` over `R` communication rounds under
`γ ≤ (1 - ρ) ^ 2 / (439 * τ * L)`. -/
theorem thm_sc_unroll {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_sc L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hμ : 0 < μ_sc) (hL : 0 < L) (hγ_pos : 0 < γ) (hγ : γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E} (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (R : ℕ) :
    let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    ∫ ω, ‖agentMean (X (R * τ) ω) - xstar‖ ^ 2 ∂μ ≤
      (1 - γ * μ_sc * (τ : ℝ) / 2) ^ R *
        ∫ ω, lyapunovV gradF xstar γ τ L ρ (X 0 ω) (Y 0 ω) (G 0 ω) ∂μ +
      2 * γ * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ)) +
      50274 * γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) := by
  intro xstar
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_pos : 0 < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hmix.rho_lt_one
  by_cases hnt : Nontrivial E
  · have hμL : μ_sc ≤ L :=
      (strongConvexOn_globalObj hconv).le_of_hasLipschitzGrad (hasLipschitzGrad_globalObj hsmooth)
    have hρ_nn := hmix.rho_nonneg
    have h1ρ_le1 : 1 - ρ ≤ 1 := by linarith
    have h1ρ_sq : (1 - ρ) ^ 2 ≤ 1 - ρ := by nlinarith
    have hγτL : γ * (τ : ℝ) * L ≤ (1 - ρ) ^ 2 / 439 := by
      have := (le_div_iff₀ (by positivity : 0 < 439 * (τ : ℝ) * L)).mp hγ
      linarith
    let α : ℝ := γ * μ_sc * (τ : ℝ) / 2
    have hα_pos : 0 < α := by positivity
    have hα_le_rho : α ≤ (1 - ρ) / 8 := by
      have h1 : α ≤ γ * (τ : ℝ) * L / 2 := by
        dsimp only [α]; nlinarith [mul_nonneg hγ_pos.le hτ_pos.le]
      linarith
    have hα_le1 : α ≤ 1 := hα_le_rho.trans (by linarith)
    have hmin_α : min α ((1 - ρ) / 8) = α := min_eq_left hα_le_rho
    let V : ℕ → ℝ := fun r ↦
      ∫ ω, lyapunovV gradF xstar γ τ L ρ (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω) ∂μ
    let s₀ : ℝ := γ ^ 2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ))
    let s₂ : ℝ :=
      (5 + 240 * ρ / (1 - ρ) + 24892 / (1 - ρ) ^ 3) * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2
    let M : ℝ := (s₀ + s₂) / α
    have hM_nn : 0 ≤ M := by positivity
    have hstep : ∀ r, V (r + 1) ≤ (1 - α) * V r + α * M := fun r ↦ by
      have htau := thm_sc_tau hτ hμ hL hγ_pos.le hγ hconv hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
      rw [hmin_α] at htau
      have hαM : α * M = s₀ + s₂ := mul_div_cancel₀ _ hα_pos.ne'
      dsimp only [V, s₀, s₂] at htau ⊢; linarith
    have hunroll := unroll_affine_contraction hα_le1 hM_nn hstep R
    rw [show V 0 = ∫ ω, lyapunovV gradF xstar γ τ L ρ (X 0 ω) (Y 0 ω) (G 0 ω) ∂μ by
      simp [V]] at hunroll
    have hcoef : 5 + 240 * ρ / (1 - ρ) + 24892 / (1 - ρ) ^ 3 ≤ 25137 / (1 - ρ) ^ 3 := by
      have h1ρ_cube : (1 - ρ) ^ 3 ≤ 1 := pow_le_one₀ h1ρ_pos.le h1ρ_le1
      have h1ρ_sq1 : (1 - ρ) ^ 2 ≤ 1 := pow_le_one₀ h1ρ_pos.le h1ρ_le1
      have hρ_sq : ρ * (1 - ρ) ^ 2 ≤ 1 := by nlinarith
      rw [← sub_nonneg, show 25137 / (1 - ρ) ^ 3 - (5 + 240 * ρ / (1 - ρ) +
          24892 / (1 - ρ) ^ 3) = (25137 - (5 * (1 - ρ) ^ 3 + 240 * ρ * (1 - ρ) ^ 2 + 24892)) /
          (1 - ρ) ^ 3 by field_simp [h1ρ_pos.ne']]
      exact div_nonneg (by linarith) (pow_nonneg h1ρ_pos.le 3)
    have hM_le : M ≤ 2 * γ * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ)) +
        50274 * γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) := by
      have hs0_div : s₀ / α = 2 * γ * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ)) := by
        dsimp only [s₀, α]; field_simp [hγ_pos.ne', hμ.ne', hτ_pos.ne', hn_pos.ne']
      have hs2_div : s₂ / α ≤ 50274 * γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) := by
        have hs2_le : s₂ ≤ 25137 / (1 - ρ) ^ 3 * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 := by
          dsimp only [s₂]; gcongr
        refine (div_le_div_of_nonneg_right hs2_le hα_pos.le).trans_eq ?_
        dsimp only [α]; field_simp [hγ_pos.ne', hμ.ne', hτ_pos.ne', h1ρ_pos.ne']; ring
      rw [show M = s₀ / α + s₂ / α from add_div s₀ s₂ α]; linarith
    have hint_le : ∫ ω, ‖agentMean (X (R * τ) ω) - xstar‖ ^ 2 ∂μ ≤ V R :=
      integral_mono
        (((memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (R * τ)).sub
          (memLp_const xstar)).integrable_norm_pow two_ne_zero)
        (integrable_lyapunovV hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt xstar (R * τ))
        fun ω ↦ norm_agentMean_sub_sq_le_lyapunovV gradF xstar τ hγ_pos.le hL.le hmix.rho_lt_one
          _ _ _
    dsimp only [α] at hunroll; linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0_E : ∀ x y : E, ‖x - y‖ ^ 2 = 0 := fun x y ↦ by
      rw [Subsingleton.elim x y, sub_self, norm_zero, zero_pow two_ne_zero]
    have h0_Pi : ∀ Z : PiLp 2 fun _ : ι ↦ E, ‖Z‖ ^ 2 = 0 := fun Z ↦ by
      rw [show Z = 0 from by ext i; exact Subsingleton.elim _ _, norm_zero, zero_pow two_ne_zero]
    simp only [lyapunovV_apply, h0_E, h0_Pi, mul_zero, add_zero, integral_zero, zero_add]
    positivity

/-- Communication complexity of strongly convex `ST-GT` (`Eq_thm_sc_comm`): for any target accuracy
`ε > 0` and uniform initial Lyapunov bound `V₀ ≥ 0`, there exist stepsize `γ ∈ (0, γ_max]` and
communication round count `R : ℕ` attaining `𝔼[‖x̄_{R τ} - x*‖²] ≤ ε` within the three-term
complexity bound. -/
theorem thm_sc_comm_complexity {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_sc L ρ σ ε V₀ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hμ : 0 < μ_sc) (hL : 0 < L) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hε : 0 < ε) (hV₀ : 0 ≤ V₀)
    {f : ι → E → ℝ} {gradF : ι → E → E} (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : ℝ → Filtration ℕ mΩ} {preMix : ℝ → ℕ → MeasurableSpace Ω}
    {W : ℝ → ℕ → Ω → Matrix ι ι ℝ} {X Y G : ℝ → ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hX₀_meas : ∀ γ, 0 < γ → γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) →
      StronglyMeasurable[ℱ γ 0] (X γ 0))
    (hX₀_L2 : ∀ γ, 0 < γ → γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) → MemLp (X γ 0) 2 μ)
    (hmix : ∀ γ, 0 < γ → γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) →
      HasGraphMixing μ ρ (ℱ γ) (preMix γ) τ (W γ))
    (hgrad : ∀ γ, 0 < γ → γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) →
      IsStochasticGrad μ (ℱ γ) (preMix γ) τ gradF σ (X γ) (G γ))
    (hstgt : ∀ γ, 0 < γ → γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) →
      ∀ ω, IsSTGTSeq τ γ (fun r ↦ W γ r ω) (fun k ↦ X γ k ω) (fun k ↦ Y γ k ω)
        (fun k ↦ G γ k ω))
    (hinit : ∀ γ, 0 < γ → γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) →
      ∫ ω, lyapunovV gradF (globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth) γ τ L ρ
        (X γ 0 ω) (Y γ 0 ω) (G γ 0 ω) ∂μ ≤ V₀) :
    let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    ∃ (γ : ℝ) (R : ℕ), 0 < γ ∧ γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) ∧
      ∫ ω, ‖agentMean (X γ (R * τ) ω) - xstar‖ ^ 2 ∂μ ≤ ε ∧
      (R : ℝ) ≤ 1 + 2 * Real.log (max 2 (3 * V₀ / ε)) *
        (439 * L / ((1 - ρ) ^ 2 * μ_sc) +
         6 * σ ^ 2 / (μ_sc ^ 2 * (Fintype.card ι : ℝ) * (τ : ℝ) * ε) +
         Real.sqrt (150822 * L * σ ^ 2 / (μ_sc ^ 3 * (1 - ρ) ^ 3 * (τ : ℝ) * ε))) := by
  intro xstar
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_pos : 0 < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ₁
  let γ_max : ℝ := (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L)
  have hγmax_pos : 0 < γ_max := by positivity
  let B : ℝ := max 2 (3 * V₀ / ε)
  have hB_ge2 : 2 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB_ge2
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  by_cases hnt : Nontrivial E
  · have hμL : μ_sc ≤ L :=
      (strongConvexOn_globalObj hconv).le_of_hasLipschitzGrad (hasLipschitzGrad_globalObj hsmooth)
    have hV₀_div : V₀ / B ≤ ε / 3 := by
      have h2 : 3 * V₀ ≤ B * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
      rw [div_le_div_iff₀ hB_pos (by norm_num)]; linarith
    have hmain : ∀ (γ : ℝ), 0 < γ → γ ≤ γ_max →
        2 * γ * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ)) ≤ ε / 3 →
        50274 * γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) ≤ ε / 3 →
        (γ * μ_sc * (τ : ℝ))⁻¹ ≤
          439 * L / ((1 - ρ) ^ 2 * μ_sc) +
            6 * σ ^ 2 / (μ_sc ^ 2 * (Fintype.card ι : ℝ) * (τ : ℝ) * ε) +
            Real.sqrt (150822 * L * σ ^ 2 / (μ_sc ^ 3 * (1 - ρ) ^ 3 * (τ : ℝ) * ε)) →
        ∃ R : ℕ, ∫ ω, ‖agentMean (X γ (R * τ) ω) - xstar‖ ^ 2 ∂μ ≤ ε ∧
          (R : ℝ) ≤ 1 + 2 * Real.log B *
            (439 * L / ((1 - ρ) ^ 2 * μ_sc) +
             6 * σ ^ 2 / (μ_sc ^ 2 * (Fintype.card ι : ℝ) * (τ : ℝ) * ε) +
             Real.sqrt (150822 * L * σ ^ 2 / (μ_sc ^ 3 * (1 - ρ) ^ 3 * (τ : ℝ) * ε))) := by
      intro γ hγ_pos hγ_max hn1 hn2 hinv
      let α : ℝ := γ * μ_sc * (τ : ℝ) / 2
      have hα_pos : 0 < α := by positivity
      have hα_le1 : α ≤ 1 := by
        have h1 : α ≤ γ_max * L * (τ : ℝ) / 2 := by dsimp only [α]; gcongr
        have h2 : γ_max * L * (τ : ℝ) / 2 = (1 - ρ) ^ 2 / 878 := by
          dsimp only [γ_max]; field_simp [hτ_pos.ne', hL.ne']; ring
        have h3 : (1 - ρ) ^ 2 ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith only [hρ₀])
        linarith
      let R : ℕ := Nat.ceil (Real.log B / α)
      refine ⟨R, ?_, ?_⟩
      · have hun := thm_sc_unroll hτ hμ hL hγ_pos hγ_max hconv hsmooth (hX₀_meas γ hγ_pos hγ_max)
          (hX₀_L2 γ hγ_pos hγ_max) (hmix γ hγ_pos hγ_max) (hgrad γ hγ_pos hγ_max)
          (hstgt γ hγ_pos hγ_max) R
        have hlog_le : Real.log B ≤ (R : ℝ) * α := (div_le_iff₀ hα_pos).mp (Nat.le_ceil _)
        have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα_le1
        have hexp_le : (1 - α) ^ R ≤ B⁻¹ := calc
          (1 - α) ^ R ≤ (Real.exp (-α)) ^ R := pow_le_pow_left₀ h1α (Real.one_sub_le_exp_neg α) R
          _ = Real.exp ((R : ℝ) * (-α)) := (Real.exp_nat_mul (-α) R).symm
          _ ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (by linarith)
          _ = B⁻¹ := by rw [Real.exp_neg, Real.exp_log hB_pos]
        have hV_le : (1 - α) ^ R *
            ∫ ω, lyapunovV gradF xstar γ τ L ρ (X γ 0 ω) (Y γ 0 ω) (G γ 0 ω) ∂μ ≤ ε / 3 := calc
          (1 - α) ^ R * ∫ ω, lyapunovV gradF xstar γ τ L ρ (X γ 0 ω) (Y γ 0 ω) (G γ 0 ω) ∂μ
              ≤ (1 - α) ^ R * V₀ :=
            mul_le_mul_of_nonneg_left (hinit γ hγ_pos hγ_max) (pow_nonneg h1α R)
          _ ≤ B⁻¹ * V₀ := mul_le_mul_of_nonneg_right hexp_le hV₀
          _ = V₀ / B := by rw [div_eq_mul_inv, mul_comm]
          _ ≤ ε / 3 := hV₀_div
        dsimp only [α] at hV_le; linarith
      · have hR_lt : (R : ℝ) < Real.log B / α + 1 := Nat.ceil_lt_add_one (by positivity)
        have hdiv_eq : Real.log B / α = 2 * Real.log B * (γ * μ_sc * (τ : ℝ))⁻¹ := by
          dsimp only [α]; field_simp [hγ_pos.ne', hμ.ne', hτ_pos.ne']
        have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * Real.log B)
        linarith
    by_cases hσ : σ = 0
    · have hinv : (γ_max * μ_sc * (τ : ℝ))⁻¹ ≤
          439 * L / ((1 - ρ) ^ 2 * μ_sc) +
            6 * σ ^ 2 / (μ_sc ^ 2 * (Fintype.card ι : ℝ) * (τ : ℝ) * ε) +
            Real.sqrt (150822 * L * σ ^ 2 / (μ_sc ^ 3 * (1 - ρ) ^ 3 * (τ : ℝ) * ε)) := by
        have h1 : (γ_max * μ_sc * (τ : ℝ))⁻¹ = 439 * L / ((1 - ρ) ^ 2 * μ_sc) := by
          dsimp only [γ_max]; field_simp [h1ρ_pos.ne', hτ_pos.ne', hL.ne', hμ.ne']
        rw [h1, hσ, zero_pow two_ne_zero]; simp
      obtain ⟨R, hR_err, hR_bd⟩ := hmain γ_max hγmax_pos le_rfl
        (by rw [hσ, zero_pow two_ne_zero, mul_zero, zero_div]; positivity)
        (by rw [hσ, zero_pow two_ne_zero, mul_zero, zero_div]; positivity) hinv
      exact ⟨γ_max, R, hγmax_pos, le_rfl, hR_err, hR_bd⟩
    · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      let b : ℝ := μ_sc * (Fintype.card ι : ℝ) * ε / (6 * σ ^ 2)
      let c : ℝ := Real.sqrt (μ_sc * (1 - ρ) ^ 3 * ε / (150822 * (τ : ℝ) * L * σ ^ 2))
      have hb_pos : 0 < b := by positivity
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
      let γ : ℝ := min γ_max (min b c)
      have hγ_pos : 0 < γ := lt_min hγmax_pos (lt_min hb_pos hc_pos)
      have hγ_max : γ ≤ γ_max := min_le_left _ _
      have hγ_b : γ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
      have hγ_c : γ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
      have hn1 : 2 * γ * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ)) ≤ ε / 3 := by
        have hid : 2 * b * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ)) = ε / 3 := by
          dsimp only [b]; field_simp [hμ.ne', hn_pos.ne', hσ2.ne']; ring
        exact (by gcongr : 2 * γ * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ)) ≤
          2 * b * σ ^ 2 / (μ_sc * (Fintype.card ι : ℝ))).trans_eq hid
      have hn2 : 50274 * γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) ≤ ε / 3 := by
        have hγ2_le : γ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hγ_pos.le hγ_c 2
        have hc2 : c ^ 2 = μ_sc * (1 - ρ) ^ 3 * ε / (150822 * (τ : ℝ) * L * σ ^ 2) :=
          Real.sq_sqrt (by positivity)
        have h1 : 50274 * γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) ≤
            50274 * c ^ 2 * (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) := by gcongr
        have hid : 50274 * (μ_sc * (1 - ρ) ^ 3 * ε / (150822 * (τ : ℝ) * L * σ ^ 2)) *
            (τ : ℝ) * L * σ ^ 2 / (μ_sc * (1 - ρ) ^ 3) = ε / 3 := by
          field_simp [hτ_pos.ne', hL.ne', hσ2.ne', hμ.ne', h1ρ_pos.ne']; ring
        exact (h1.trans_eq (by rw [hc2])).trans_eq hid
      have hγ_inv : γ⁻¹ ≤ γ_max⁻¹ + b⁻¹ + c⁻¹ := by
        dsimp only [γ]
        rcases min_choice γ_max (min b c) with h | h
        · rw [h]; linarith [inv_nonneg.mpr hb_pos.le, inv_nonneg.mpr hc_pos.le]
        · rcases min_choice b c with h' | h' <;> rw [h, h'] <;>
            linarith [inv_nonneg.mpr hγmax_pos.le, inv_nonneg.mpr hb_pos.le,
              inv_nonneg.mpr hc_pos.le]
      have hinv : (γ * μ_sc * (τ : ℝ))⁻¹ ≤
          439 * L / ((1 - ρ) ^ 2 * μ_sc) +
            6 * σ ^ 2 / (μ_sc ^ 2 * (Fintype.card ι : ℝ) * (τ : ℝ) * ε) +
            Real.sqrt (150822 * L * σ ^ 2 / (μ_sc ^ 3 * (1 - ρ) ^ 3 * (τ : ℝ) * ε)) := by
        have hmul : (γ * μ_sc * (τ : ℝ))⁻¹ ≤ (γ_max⁻¹ + b⁻¹ + c⁻¹) / (μ_sc * (τ : ℝ)) := by
          rw [mul_assoc, mul_inv_rev, mul_comm (μ_sc * (τ : ℝ))⁻¹, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right hγ_inv (mul_pos hμ hτ_pos).le
        have ha_eq : γ_max⁻¹ / (μ_sc * (τ : ℝ)) = 439 * L / ((1 - ρ) ^ 2 * μ_sc) := by
          dsimp only [γ_max]; field_simp [h1ρ_pos.ne', hτ_pos.ne', hL.ne', hμ.ne']
        have hb_eq : b⁻¹ / (μ_sc * (τ : ℝ)) =
            6 * σ ^ 2 / (μ_sc ^ 2 * (Fintype.card ι : ℝ) * (τ : ℝ) * ε) := by
          dsimp only [b]; field_simp [hμ.ne', hn_pos.ne', hε.ne', hσ2.ne', hτ_pos.ne']
        have hc_eq : c⁻¹ / (μ_sc * (τ : ℝ)) =
            Real.sqrt (150822 * L * σ ^ 2 / (μ_sc ^ 3 * (1 - ρ) ^ 3 * (τ : ℝ) * ε)) := by
          have h1 : c⁻¹ = Real.sqrt (150822 * (τ : ℝ) * L * σ ^ 2 /
              (μ_sc * (1 - ρ) ^ 3 * ε)) := by
            dsimp only [c]; rw [← Real.sqrt_inv, inv_div]
          have h2 : μ_sc * (τ : ℝ) = Real.sqrt ((μ_sc * (τ : ℝ)) ^ 2) :=
            (Real.sqrt_sq (mul_pos hμ hτ_pos).le).symm
          rw [h1, h2, ← Real.sqrt_div (by positivity)]
          congr 1; field_simp [hτ_pos.ne', hL.ne', hσ2.ne', hμ.ne', h1ρ_pos.ne', hε.ne']
        have hsplit : (γ_max⁻¹ + b⁻¹ + c⁻¹) / (μ_sc * (τ : ℝ)) =
            γ_max⁻¹ / (μ_sc * (τ : ℝ)) + b⁻¹ / (μ_sc * (τ : ℝ)) + c⁻¹ / (μ_sc * (τ : ℝ)) := by
          ring
        linarith
      obtain ⟨R, hR_err, hR_bd⟩ := hmain γ hγ_pos hγ_max hn1 hn2 hinv
      exact ⟨γ, R, hγ_pos, hγ_max, hR_err, hR_bd⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨γ_max, 0, hγmax_pos, le_rfl, ?_, ?_⟩
    · have h0 : ∀ ω, ‖agentMean (X γ_max (0 * τ) ω) - xstar‖ ^ 2 = 0 := fun ω ↦ by
        rw [Subsingleton.elim (agentMean (X γ_max (0 * τ) ω)) xstar, sub_self, norm_zero,
          zero_pow two_ne_zero]
      simp only [h0, integral_zero, hε.le]
    · simp only [Nat.cast_zero]; positivity

end Complexity

/-! ### 2. Genuine Heterogeneous Stochastic Dynamic-Network Witness -/

section Witness

private noncomputable def causalSTGTPair {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) :
    ℕ → (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 => (X₀, stackedGrad gradF X₀ + ξ 0)
  | k + 1 =>
    let p := causalSTGTPair τ γ W gradF X₀ ξ k
    let pStart := causalSTGTPair τ γ W gradF X₀ ξ (k / τ * τ)
    if _hmod : (k + 1) % τ = 0 then
      let r := k / τ
      let Z := (γ * (τ : ℝ))⁻¹ • (pStart.1 - p.1 + γ • p.2)
      let xNext := Matrix.kronIdMap (W r) (pStart.1 - ((τ : ℝ) * γ) • Z)
      let gNext := stackedGrad gradF xNext + ξ (k + 1)
      let gSum := ∑ t ∈ (Finset.range τ).attach,
        (stackedGrad gradF (causalSTGTPair τ γ W gradF X₀ ξ (r * τ + t.1)).1 + ξ (r * τ + t.1))
      (xNext, Matrix.kronIdMap (W r) Z + gNext - (τ : ℝ)⁻¹ • gSum)
    else
      let xNext := p.1 - γ • p.2
      let gNext := stackedGrad gradF xNext + ξ (k + 1)
      let gPrev := stackedGrad gradF p.1 + ξ k
      (xNext, p.2 + gNext - gPrev)
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · exact Nat.lt_succ_of_le (Nat.div_mul_le_self k τ)
  · have ht := Finset.mem_range.mp t.2
    have hτ0 : τ ≠ 0 := by intro h0; subst h0; simp at _hmod
    have hdiv := Nat.div_add_mod k τ
    have hmod_k : k % τ = τ - 1 := by
      have hlt : k % τ < τ := Nat.mod_lt k (Nat.pos_of_ne_zero hτ0)
      by_contra hne
      have h1 : k % τ + 1 < τ := by omega
      have hk1 : (k + 1) % τ = k % τ + 1 := by
        conv_lhs => rw [← hdiv, add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h1]
      omega
    rw [Nat.mul_comm] at hdiv; omega

private noncomputable def causalX {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E :=
  (causalSTGTPair τ γ W gradF X₀ ξ k).1

private noncomputable def causalY {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E :=
  (causalSTGTPair τ γ W gradF X₀ ξ k).2

private noncomputable def causalG {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : ℕ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E :=
  stackedGrad gradF (causalX τ γ W gradF X₀ ξ k) + ξ k

private lemma isSTGTSeq_causal {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ : ℕ} (hτ : 1 ≤ τ) (γ : ℝ) (W : ℕ → Matrix ι ι ℝ)
    (gradF : ι → E → E) (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) :
    IsSTGTSeq τ γ W (causalX τ γ W gradF X₀ ξ) (causalY τ γ W gradF X₀ ξ)
      (causalG τ γ W gradF X₀ ξ) := by
  refine isSTGTSeq_iff.mpr
    ⟨by simp only [causalY, causalG, causalX]; rw [causalSTGTPair], fun r t ht ↦ ?_, fun r ↦ ?_⟩
  · have hmod : (r * τ + t + 1) % τ ≠ 0 := by
      rw [show r * τ + t + 1 = (t + 1) + τ * r by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ht]
      exact Nat.succ_ne_zero t
    have hc : (causalX τ γ W gradF X₀ ξ (r * τ + t + 1),
        causalY τ γ W gradF X₀ ξ (r * τ + t + 1)) =
        causalSTGTPair τ γ W gradF X₀ ξ (r * τ + t + 1) := rfl
    rw [causalSTGTPair, dite_eq_right hmod] at hc
    have hx : causalX τ γ W gradF X₀ ξ (r * τ + t + 1) =
        causalX τ γ W gradF X₀ ξ (r * τ + t) - γ • causalY τ γ W gradF X₀ ξ (r * τ + t) :=
      congrArg Prod.fst hc
    have hy : causalY τ γ W gradF X₀ ξ (r * τ + t + 1) =
        causalY τ γ W gradF X₀ ξ (r * τ + t) + causalG τ γ W gradF X₀ ξ (r * τ + t + 1) -
          causalG τ γ W gradF X₀ ξ (r * τ + t) := by
      have hy0 := congrArg Prod.snd hc
      dsimp only at hy0
      rw [hy0, causalG, hx]; rfl
    exact ⟨hx, hy⟩
  · have hsucc : r * τ + τ - 1 + 1 = (r + 1) * τ := by rw [Nat.succ_mul]; omega
    have hdiv : (r * τ + τ - 1) / τ = r := by
      have h1 : r * τ + τ - 1 = (τ - 1) + τ * r := by rw [Nat.mul_comm]; omega
      rw [h1, Nat.add_mul_div_left _ _ hτ, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : (r * τ + τ - 1 + 1) % τ = 0 := by rw [hsucc]; exact Nat.mul_mod_left (r + 1) τ
    have hc : (causalX τ γ W gradF X₀ ξ ((r + 1) * τ),
        causalY τ γ W gradF X₀ ξ ((r + 1) * τ)) =
        causalSTGTPair τ γ W gradF X₀ ξ ((r * τ + τ - 1) + 1) := by rw [hsucc]; rfl
    rw [causalSTGTPair, dite_eq_left hmod, hdiv] at hc
    have hsum : ∑ t ∈ (Finset.range τ).attach,
        (stackedGrad gradF (causalSTGTPair τ γ W gradF X₀ ξ (r * τ + t.1)).1 +
          ξ (r * τ + t.1)) =
        ∑ t ∈ Finset.range τ, causalG τ γ W gradF X₀ ξ (r * τ + t) := by
      simpa [causalG, causalX] using Finset.sum_attach (Finset.range τ)
        (fun t ↦ causalG τ γ W gradF X₀ ξ (r * τ + t))
    have hx := congrArg Prod.fst hc
    have hy0 := congrArg Prod.snd hc
    dsimp only at hx hy0
    refine ⟨hx, ?_⟩
    rw [hy0, hsum, causalG, hx, hsucc]; rfl

private noncomputable def fin2SqProb : Measure (Fin 2 × Fin 2) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_fin2SqProb : IsProbabilityMeasure fin2SqProb := by
  refine ⟨?_⟩
  simp only [fin2SqProb, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

private lemma integral_fin2SqProb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Fin 2 × Fin 2 → F) :
    ∫ ω, g ω ∂fin2SqProb = (4 : ℝ)⁻¹ • (g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1)) := by
  let _ : IsProbabilityMeasure fin2SqProb := isProbabilityMeasure_fin2SqProb
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ ω : Fin 2 × Fin 2, fin2SqProb.real {ω} = (4 : ℝ)⁻¹ := fun ω ↦ by
    simp [Measure.real, fin2SqProb]
  simp_rw [hreal, Fintype.sum_prod_type, Fin.sum_univ_two, smul_add]; abel

private lemma indep_snd_fst_fin2SqProb :
    Indep (MeasurableSpace.comap (Prod.snd : Fin 2 × Fin 2 → Fin 2) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance) fin2SqProb := by
  classical
  rw [ProbabilityTheory.Indep_iff]
  rintro _ _ ⟨s₂, _, rfl⟩ ⟨s₁, _, rfl⟩
  let fs : Set (Fin 2) → Finset (Fin 2) := fun a ↦ Finset.univ.filter (· ∈ a)
  have hcount : ∀ a b : Set (Fin 2),
      fin2SqProb (a ×ˢ b) =
        (4 : ℝ≥0∞)⁻¹ * (((fs a).card : ℝ≥0∞) * ((fs b).card : ℝ≥0∞)) := fun a b ↦ by
    have hset : a ×ˢ b = ((fs a ×ˢ fs b : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)) := by
      ext ⟨x, y⟩; simp [fs]
    rw [hset, fin2SqProb, smul_apply, smul_eq_mul, Measure.count_apply_finset,
      Finset.card_product, Nat.cast_mul]
  rw [show (Prod.snd ⁻¹' s₂) ∩ (Prod.fst ⁻¹' s₁) = s₁ ×ˢ s₂ by ext; simp [and_comm],
    show (Prod.snd ⁻¹' s₂) = (Set.univ : Set (Fin 2)) ×ˢ s₂ by ext; simp,
    show (Prod.fst ⁻¹' s₁) = s₁ ×ˢ (Set.univ : Set (Fin 2)) by ext; simp,
    hcount s₁ s₂, hcount Set.univ s₂, hcount s₁ Set.univ,
    show ((fs Set.univ).card : ℝ≥0∞) = 2 by simp [fs]]
  have hhalf : (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top), mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
      ENNReal.ofNat_ne_top, mul_one]
  calc (4 : ℝ≥0∞)⁻¹ * (((fs s₁).card : ℝ≥0∞) * ((fs s₂).card : ℝ≥0∞))
      = ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) * (((fs s₁).card : ℝ≥0∞) * ((fs s₂).card : ℝ≥0∞)) := by
        rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
    _ = (4 : ℝ≥0∞)⁻¹ * (2 * ((fs s₂).card : ℝ≥0∞)) *
          ((4 : ℝ≥0∞)⁻¹ * (((fs s₁).card : ℝ≥0∞) * 2)) := by
        rw [← hhalf]; ring

private lemma stronglyMeasurable_fin2Sq {F : Type*} [TopologicalSpace F]
    {m : MeasurableSpace (Fin 2 × Fin 2)} (hm : ∀ s : Set (Fin 2 × Fin 2), MeasurableSet[m] s)
    (g : Fin 2 × Fin 2 → F) : StronglyMeasurable[m] g := by
  rw [show g = fun ω ↦ if ω ∈ ({(0, 0)} : Set (Fin 2 × Fin 2)) then g (0, 0)
      else if ω ∈ ({(0, 1)} : Set (Fin 2 × Fin 2)) then g (0, 1)
      else if ω ∈ ({(1, 0)} : Set (Fin 2 × Fin 2)) then g (1, 0) else g (1, 1) by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp]
  exact stronglyMeasurable_const.ite (hm _)
    (stronglyMeasurable_const.ite (hm _)
      (stronglyMeasurable_const.ite (hm _) stronglyMeasurable_const))

private lemma stronglyMeasurable_fst_fin2Sq {F : Type*} [TopologicalSpace F]
    (h : Fin 2 → F) :
    StronglyMeasurable[MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance]
      (fun ω ↦ h ω.1) := by
  classical
  rw [show (fun ω : Fin 2 × Fin 2 ↦ h ω.1) =
      fun ω ↦ if ω ∈ Prod.fst ⁻¹' ({0} : Set (Fin 2)) then h 0 else h 1 by
    ext ⟨a, b⟩; fin_cases a <;> simp]
  exact stronglyMeasurable_const.ite ⟨{0}, MeasurableSet.singleton 0, rfl⟩ stronglyMeasurable_const

private def fin2SqFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance
    | _ + 2 => ⊤
  mono' i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | exact bot_le | exact le_rfl | exact le_top | omega
  le' i := by
    rcases i with _ | _ | i <;> first
      | exact bot_le | exact measurable_fst.comap_le | exact fun _ _ ↦ MeasurableSet.of_discrete

private lemma hasLipschitzGrad_shifted_sq (a : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (x - a) ^ 2 / 2) (fun x : ℝ ↦ x - a) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun z : ℝ ↦ (z - a) ^ 2 / 2) (x - a) x := by
      convert (((hasDerivAt_id x).sub_const a).pow 2).div_const 2 using 1 <;> simp
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
  · rw [show (x - a) - (y - a) = x - y by ring, one_mul]

private lemma strongConvexOn_shifted_sq (a : ℝ) :
    StrongConvexOn univ 1 (fun x : ℝ ↦ (x - a) ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hv : v = 1 - u := by linarith
  subst hv
  linarith [show u * ((x - a) ^ 2 / 2) + (1 - u) * ((y - a) ^ 2 / 2) -
      u * (1 - u) * (1 / 2 * (x - y) ^ 2) - (u * x + (1 - u) * y - a) ^ 2 / 2 = 0 by ring]

/-- Genuine non-trivial strongly convex smooth stochastic dynamic-network `ST-GT` witness
(`ι = Fin 2`, `E = ℝ`, `τ = 2`, `μ_sc = L = 1`, `ρ = 1 / 2`, `σ = 1`, `γ = 1 / 4000`) on
`Ω = Fin 2 × Fin 2`, simultaneously satisfying all hypotheses of `thm_sc_tau`, `thm_sc`, and
`thm_sc_unroll` with heterogeneous objectives, genuine random dynamic mixing matrices, positive
gradient noise, and strictly positive round-1 Lyapunov potential. -/
theorem exists_nontrivial_stgt_sc_instance :
    let τ : ℕ := 2
    let μ_sc : ℝ := 1
    let L : ℝ := 1
    let ρ : ℝ := 1 / 2
    let σ : ℝ := 1
    let γ : ℝ := 1 / 4000
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ (x - if i = 0 then 1 else -1) ^ 2 / 2
    let gradF : Fin 2 → ℝ → ℝ := fun i x ↦ x - if i = 0 then 1 else -1
    let P : Measure (Fin 2 × Fin 2) := (4 : ℝ≥0∞)⁻¹ • Measure.count
    let W : ℕ → Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun r ω ↦
      if r = 0 then (if ω.2 = 0 then 1 else completeConsensus (Fin 2))
      else completeConsensus (Fin 2)
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 × Fin 2)))
      (preMix : ℕ → MeasurableSpace (Fin 2 × Fin 2))
      (X Y G : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ)
      (hμ : 0 < μ_sc) (hL : 0 < L)
      (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
      (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)),
      IsProbabilityMeasure P ∧ 1 < Fintype.card (Fin 2) ∧ 2 ≤ τ ∧ 0 < ρ ∧ 0 < σ ∧
      0 < γ ∧ γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) ∧
      f 0 1 ≠ f 1 1 ∧ W 0 (0, 0) ≠ W 0 (0, 1) ∧
      StronglyMeasurable[ℱ 0] (X 0) ∧ MemLp (X 0) 2 P ∧
      HasGraphMixing P ρ ℱ preMix τ W ∧
      IsStochasticGrad P ℱ preMix τ gradF σ X G ∧
      (∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) ∧
      (let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
       0 < ∫ ω, lyapunovV gradF xstar γ τ L ρ (X (1 * τ) ω) (Y (1 * τ) ω) (G (1 * τ) ω) ∂P) := by
  intro τ μ_sc L ρ σ γ f gradF P W
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_fin2SqProb
  have hμ : 0 < μ_sc := zero_lt_one
  have hL : 0 < L := zero_lt_one
  have hconv : ∀ i : Fin 2, StrongConvexOn univ μ_sc (f i) := fun i ↦ by
    simpa [f, μ_sc] using strongConvexOn_shifted_sq (if i = 0 then 1 else -1)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (gradF i) := fun i ↦ by
    simpa [f, gradF, L] using hasLipschitzGrad_shifted_sq (if i = 0 then 1 else -1)
  let ξ : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ
    | 0, ω => WithLp.toLp 2 fun i ↦ if i = 0 then (if ω.1 = 0 then 1 else -1) else 0
    | _ + 1, _ => 0
  let X : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ causalX τ γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) k
  let Y : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ causalY τ γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) k
  let G : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ causalG τ γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) k
  let preMix : ℕ → MeasurableSpace (Fin 2 × Fin 2)
    | 0 => MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance
    | _ + 1 => ⊤
  have hstgt : ∀ ω,
      IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω) :=
    fun ω ↦ isSTGTSeq_causal (by decide : 1 ≤ τ) γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω)
  have hX0 : X 0 = 0 := by ext ω i; simp [X, causalX, causalSTGTPair]
  have hmix : HasGraphMixing P ρ fin2SqFiltration preMix τ W := by
    refine hasGraphMixing_iff.mpr ⟨by norm_num [ρ], by norm_num [ρ], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | r)
      · exact ⟨le_rfl, le_top⟩
      · have hr1 : (r + 1) * 2 + (2 - 1) = (2 * r + 1) + 2 := by ring
        have hr2 : ((r + 1) + 1) * 2 = (2 * r + 2) + 2 := by ring
        dsimp only [τ, preMix, fin2SqFiltration]; rw [hr1, hr2]; exact ⟨le_rfl, le_rfl⟩
    · intro r
      have hr : (r + 1) * 2 = 2 * r + 2 := by ring
      rw [hr]; intro _ _; trivial
    · rintro (_ | r)
      · have hle : MeasurableSpace.comap (W 0) inferInstance ≤
            MeasurableSpace.comap (Prod.snd : Fin 2 × Fin 2 → Fin 2) inferInstance := by
          intro s ⟨t, _, ht⟩; rw [← ht]
          refine ⟨{b | (if b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ)
              else completeConsensus (Fin 2)) ∈ t}, MeasurableSet.of_discrete, ?_⟩
          ext ω; simp [W]
        exact indep_of_indep_of_le_left indep_snd_fst_fin2SqProb hle
      · have hcomap : MeasurableSpace.comap (W (r + 1)) inferInstance ≤ ⊥ := by
          intro s ⟨t, _, ht⟩; rw [← ht]
          by_cases h : completeConsensus (Fin 2) ∈ t <;> simp [W, h]
        exact indep_of_indep_of_le_left (indep_bot_left (preMix (r + 1))) hcomap
    · rintro (_ | r) ω
      · by_cases h0 : ω.2 = 0
        · simp only [W, ↓reduceIte, h0]; exact Matrix.IsBalancedConsensus.one
        · simp only [W, ↓reduceIte, h0]; exact Matrix.IsBalancedConsensus.completeConsensus
      · simp only [W, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact Matrix.IsBalancedConsensus.completeConsensus
    · intro _; exact Integrable.of_finite
    · rintro (_ | r)
      · have h1 : Matrix.spectralNorm
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) - completeConsensus (Fin 2)) ^ 2 ≤ 1 := by
          rw [← Matrix.consensusProjMatrix_eq_one_sub_completeConsensus]
          have hsp := spectralNorm_consensusProjMatrix_le_one (ι := Fin 2)
          nlinarith [Matrix.spectralNorm_nonneg (Matrix.consensusProjMatrix (Fin 2))]
        have hpt : ∀ ω : Fin 2 × Fin 2,
            Matrix.spectralNorm (W 0 ω - completeConsensus (Fin 2)) ^ 2 ≤
              if ω.2 = 0 then 1 else 0 := by
          intro ω
          by_cases h2 : ω.2 = 0
          · simpa [W, h2] using h1
          · simp [W, h2, Matrix.spectralNorm_zero]
        let _ : IsProbabilityMeasure fin2SqProb := isProbabilityMeasure_fin2SqProb
        change ∫ ω, Matrix.spectralNorm (W 0 ω - completeConsensus (Fin 2)) ^ 2 ∂fin2SqProb ≤ 1 / 2
        refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
        rw [integral_fin2SqProb]; norm_num
      · change ∫ ω, Matrix.spectralNorm (W (r + 1) ω - completeConsensus (Fin 2)) ^ 2 ∂fin2SqProb ≤
          1 / 2
        simp [W, Matrix.spectralNorm_zero]
  have hgrad : IsStochasticGrad P fin2SqFiltration preMix τ gradF σ X G := by
    let h0 : Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ := fun b ↦
      stackedGrad gradF 0 + WithLp.toLp 2 (fun i ↦ if i = 0 then (if b = 0 then 1 else -1) else 0)
    have hh0 : ∀ ω, G 0 ω = h0 ω.1 := fun ω ↦ by
      ext i; simp [G, causalG, causalX, causalSTGTPair, h0, ξ]
    let h1 : Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ := fun b ↦ stackedGrad gradF (0 - γ • h0 b)
    have hh1 : ∀ ω, G 1 ω = h1 ω.1 := fun ω ↦ by
      have hX1 : causalX τ γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) 1 = 0 - γ • h0 ω.1 := by
        simp [causalX, causalSTGTPair, τ, h0, ξ]
      simp [G, causalG, hX1, h1, ξ]
    refine isStochasticGrad_iff.mpr ⟨by norm_num [σ], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | k)
      · rw [show G 0 = fun ω ↦ h0 ω.1 from funext hh0]; exact stronglyMeasurable_fst_fin2Sq h0
      · exact stronglyMeasurable_fin2Sq (m := ⊤) (fun _ ↦ trivial) (G (k + 1))
    · rintro (_ | r) t ht
      · have ht01 : t = 0 ∨ t = 1 := by omega
        rcases ht01 with rfl | rfl
        · rw [show G (0 * 2 + 0) = fun ω ↦ h0 ω.1 from funext hh0]
          exact stronglyMeasurable_fst_fin2Sq h0
        · rw [show G (0 * 2 + 1) = fun ω ↦ h1 ω.1 from funext hh1]
          exact stronglyMeasurable_fst_fin2Sq h1
      · exact stronglyMeasurable_fin2Sq (m := ⊤) (fun _ ↦ trivial) _
    · intro k
      refine (memLp_two_iff_integrable_sq_norm ?_).mpr (Integrable.of_finite (μ := P))
      exact (stronglyMeasurable_fin2Sq
        (fun _ ↦ MeasurableSet.of_discrete) _).aestronglyMeasurable
    · intro k
      rw [show (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) = ξ k by ext ω i; simp [G, X, causalG]]
      cases k with
      | zero =>
        rw [show fin2SqFiltration 0 = ⊥ from rfl, condExp_bot]
        have hint : ∫ ω, ξ 0 ω ∂fin2SqProb = 0 := by
          rw [integral_fin2SqProb]; ext i; fin_cases i <;> simp [ξ]
        change (fun _ ↦ ∫ ω, ξ 0 ω ∂fin2SqProb) =ᵐ[fin2SqProb] 0; rw [hint]; rfl
      | succ k =>
        change P[(0 : Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ) | fin2SqFiltration (k + 1)] =ᵐ[P] 0
        rw [condExp_zero]
    · intro k i
      rw [show (fun ω ↦ ‖G k ω i - gradF i (X k ω i)‖ ^ 2) = fun ω ↦ ‖ξ k ω i‖ ^ 2 by
        ext ω; simp [G, X, causalG]]
      change ∫ ω, ‖ξ k ω i‖ ^ 2 ∂fin2SqProb ≤ σ ^ 2
      rw [integral_fin2SqProb]
      cases k with
      | zero => fin_cases i <;> simp [ξ, σ]; norm_num
      | succ k => simp [ξ, σ]
    · intro k i j hij
      rw [show (fun ω ↦ ⟪G k ω i - gradF i (X k ω i), G k ω j - gradF j (X k ω j)⟫_ℝ) =
        fun ω ↦ ⟪ξ k ω i, ξ k ω j⟫_ℝ by ext ω; simp [G, X, causalG]]
      change ∫ ω, ⟪ξ k ω i, ξ k ω j⟫_ℝ ∂fin2SqProb = 0
      rw [integral_fin2SqProb]
      cases k with
      | zero => fin_cases i <;> fin_cases j <;> simp_all [ξ]
      | succ k => simp [ξ]
  refine ⟨fin2SqFiltration, preMix, X, Y, G, hμ, hL, hconv, hsmooth, hP, by decide, by decide,
    by norm_num [ρ], by norm_num [σ], by norm_num [γ], by norm_num [γ, ρ, τ, L], ?_, ?_, ?_, ?_,
    hmix, hgrad, hstgt, ?_⟩
  · norm_num [f]
  · intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [W, Matrix.completeConsensus_apply] at h00
  · rw [hX0]; exact stronglyMeasurable_zero
  · rw [hX0]; exact MemLp.zero
  · dsimp only
    set xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    have hxstar : xstar = 0 := by
      symm
      refine eq_globalMinimizer_of_isMinOn hμ hL hconv hsmooth (isMinOn_univ_iff.mpr fun y ↦ ?_)
      simp only [globalObj_apply, Fin.sum_univ_two, f, Fintype.card_fin, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)]
      nlinarith [sq_nonneg y]
    have hmean_pos : ∀ ω : Fin 2 × Fin 2, 0 < ‖agentMean (X (1 * τ) ω) - xstar‖ ^ 2 := fun ω ↦ by
      have hround := agentMean_X_round (by decide : 1 ≤ τ) (by norm_num [γ] : γ ≠ 0)
        (fun r ↦ hmix.doublyStochastic r ω) (hstgt ω) 0
      simp only [zero_mul, one_mul, zero_add] at hround
      have hmX0 : agentMean (X 0 ω) = 0 := by simp [hX0]
      have hx0 : causalX τ γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) 0 = 0 := by
        simp [causalX, causalSTGTPair]
      have hmG0 : agentMean (G 0 ω) = (if ω.1 = 0 then (1 : ℝ) else -1) / 2 := by
        simp only [G, causalG, hx0, ξ, Matrix.agentMean_apply, Fin.sum_univ_two, gradF, Fin.isValue,
          PiLp.add_apply]
        rcases ω with ⟨a, _⟩; fin_cases a <;> norm_num
      have hX1 : X 1 ω = (-γ) • G 0 ω := by
        simp only [X, causalX, causalSTGTPair, zero_add, Nat.mod_succ, one_ne_zero, ↓reduceDIte,
          smul_add, zero_sub, neg_add_rev, add_sub_cancel_left, causalG, neg_smul, τ, G]
        rw [add_comm]
      have hmG1 : agentMean (G 1 ω) = -γ * (if ω.1 = 0 then (1 : ℝ) else -1) / 2 := by
        have hg1 : agentMean (G 1 ω) = agentMean (X 1 ω) := by
          simp only [G, causalG, X, ξ, Matrix.agentMean_apply, Fin.sum_univ_two, stackedGrad_apply,
            gradF, add_zero, Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
          ring
        rw [hg1, hX1, agentMean_smul, hmG0]; simp only [smul_eq_mul]; ring
      have hmX2 : agentMean (X τ ω) = -γ * (1 - γ) * (if ω.1 = 0 then (1 : ℝ) else -1) / 2 := by
        dsimp only [τ] at hround ⊢
        rw [hround, hmX0, Finset.sum_range_succ, Finset.sum_range_one, hmG0, hmG1]
        simp only [smul_eq_mul]; ring
      rw [show (1 * τ : ℕ) = τ by ring, hmX2, hxstar, sub_zero]
      rcases ω with ⟨a, _⟩; fin_cases a <;> norm_num [γ]
    have hlow : ∀ ω : Fin 2 × Fin 2, 0 <
        lyapunovV gradF xstar γ τ L ρ (X (1 * τ) ω) (Y (1 * τ) ω) (G (1 * τ) ω) := fun ω ↦
      lt_of_lt_of_le (hmean_pos ω)
        (norm_agentMean_sub_sq_le_lyapunovV gradF xstar τ (by norm_num [γ]) hL.le hmix.rho_lt_one
          _ _ _)
    change 0 < ∫ ω, lyapunovV gradF xstar γ τ L ρ
        (X (1 * τ) ω) (Y (1 * τ) ω) (G (1 * τ) ω) ∂fin2SqProb
    rw [integral_fin2SqProb]; simp only [smul_eq_mul]
    exact mul_pos (by norm_num) (by linarith [hlow (0, 0), hlow (0, 1), hlow (1, 0), hlow (1, 1)])

end Witness

end Papers.arxiv_2512_01732
