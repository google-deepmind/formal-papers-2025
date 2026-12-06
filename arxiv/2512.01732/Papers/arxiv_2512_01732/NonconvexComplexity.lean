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

public import Papers.arxiv_2512_01732.Nonconvex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Nonconvex Communication Complexity and Non-Vacuity Witness

Communication complexity bound (`thm_nc_comm_complexity`, eq. `Eq_thm_nc_comm`,
`main_arXiv.tex:702-709` & `1276-1288`) and nontrivial dynamic-network heterogeneous nonconvex
stochastic `ST-GT` witness (`exists_nontrivial_stgt_nc_instance`) for `arXiv:2512.01732v1`.
Proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Nonconvex Communication Complexity -/

section NonconvexComplexity

private lemma inv_min_le_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ ≤ a⁻¹ + b⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; linarith [inv_nonneg.mpr hb.le]
  · rw [min_eq_right h]; linarith [inv_nonneg.mpr ha.le]

private lemma sqrt_denom_inv_eq {L ρ σ ε τ : ℝ} (hL : 0 < L) (h1ρ : 0 < 1 - ρ) (hσ : σ ≠ 0)
    (hε : 0 < ε) (hτ : 0 < τ) :
    (Real.sqrt (ε * (1 - ρ) ^ 3 / (4 * 165000 * τ * L ^ 2 * σ ^ 2)) * (τ * ε))⁻¹ =
      Real.sqrt (660000 * L ^ 2 * σ ^ 2 / (τ * (1 - ρ) ^ 3 * ε ^ 3)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h1 : 0 < ε * (1 - ρ) ^ 3 / (4 * 165000 * τ * L ^ 2 * σ ^ 2) := by positivity
  have h2 : 0 < 660000 * L ^ 2 * σ ^ 2 / (τ * (1 - ρ) ^ 3 * ε ^ 3) := by positivity
  rw [← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), inv_pow, mul_pow,
    Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  field_simp [hL.ne', h1ρ.ne', hσ, hε.ne', hτ.ne']
  ring

/-- **Nonconvex communication complexity** (`Thm_nc`, eq. `Eq_thm_nc_comm`,
`main_arXiv.tex:702-709` & `1276-1288`): for every `ε > 0`, choosing stepsize `γ` and round count
`R ≥ 1` ensures `R⁻¹ ∑_{r < R} 𝔼[‖∇f(x̄_{rτ})‖²] ≤ ε` within the stated round budget. -/
theorem thm_nc_comm_complexity {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L ρ σ ε f_inf Δf Υ₀ : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hL : 0 < L) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hε : 0 < ε) (hΔf : 0 ≤ Δf) (hΥ₀ : 0 ≤ Υ₀)
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    (hf_low : ∀ x, f_inf ≤ globalObj f x)
    {ℱ : ℝ → Filtration ℕ mΩ}
    {preMix : ℝ → ℕ → MeasurableSpace Ω}
    {W : ℝ → ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℝ → ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hX₀_meas : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      StronglyMeasurable[ℱ γ 0] (X γ 0))
    (hX₀_L2 : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      MemLp (X γ 0) 2 μ)
    (hX₀_cons : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      ∀ ω, X γ 0 ω = consensusVec ι (agentMean (X γ 0 ω)))
    (hf_init : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      ∫ ω, globalObj f (agentMean (X γ 0 ω)) ∂μ - f_inf ≤ Δf)
    (hΥ_init : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      ∫ ω, ‖upsilon gradF (X γ 0 ω) (Y γ 0 ω) (G γ 0 ω)‖ ^ 2 ∂μ ≤ Υ₀)
    (hmix : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      HasGraphMixing μ ρ (ℱ γ) (preMix γ) τ (W γ))
    (hgrad : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      IsStochasticGrad μ (ℱ γ) (preMix γ) τ gradF σ (X γ) (G γ))
    (hstgt : ∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 →
      ∀ ω, IsSTGTSeq τ γ (fun r ↦ W γ r ω) (fun k ↦ X γ k ω) (fun k ↦ Y γ k ω)
        (fun k ↦ G γ k ω)) :
    ∃ (γ : ℝ) (R : ℕ),
      0 < γ ∧ γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) ∧
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 ∧ 1 ≤ R ∧
      (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
          ∫ ω, ‖globalGrad gradF (agentMean (X γ (r * τ) ω))‖ ^ 2 ∂μ ≤ ε ∧
      (R : ℝ) ≤ 1 + 64 * Δf * (178 * L / ((1 - ρ) * ε) +
        625 * Real.sqrt ρ * L / ((1 - ρ) ^ 2 * ε) +
        392 * L * σ ^ 2 / ((Fintype.card ι : ℝ) * (τ : ℝ) * ε ^ 2) +
        Real.sqrt (660000 * L ^ 2 * σ ^ 2 / ((τ : ℝ) * (1 - ρ) ^ 3 * ε ^ 3))) +
        4 * Υ₀ / ((Fintype.card ι : ℝ) * ε) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hτ_pos : 0 < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let a₁ : ℝ := (1 - ρ) / (178 * (τ : ℝ) * L)
  let a₂ : ℝ := (1 - ρ) ^ 2 / (625 * Real.sqrt ρ * (τ : ℝ) * L)
  let γ_max : ℝ := if ρ = 0 then a₁ else min a₁ a₂
  have ha₁_pos : 0 < a₁ := by positivity
  have hγ_max_pos : 0 < γ_max := by
    by_cases hρ0 : ρ = 0
    · simpa [γ_max, hρ0] using ha₁_pos
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ₀ (Ne.symm hρ0)
      have ha₂_pos : 0 < a₂ := by positivity
      simpa [γ_max, hρ0] using lt_min ha₁_pos ha₂_pos
  have hγ_max_le1 : γ_max ≤ a₁ := by
    by_cases hρ0 : ρ = 0
    · simp [γ_max, hρ0]
    · simp only [γ_max, hρ0, ↓reduceIte]; exact min_le_left _ _
  have hγ_max_le2 : 625 * Real.sqrt ρ * (τ : ℝ) * L * γ_max ≤ (1 - ρ) ^ 2 := by
    by_cases hρ0 : ρ = 0
    · simp [hρ0]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ₀ (Ne.symm hρ0)
      have hden_pos : 0 < 625 * Real.sqrt ρ * (τ : ℝ) * L := by positivity
      have hmin : γ_max ≤ a₂ := by
        simp only [γ_max, hρ0, ↓reduceIte]; exact min_le_right _ _
      linarith only [(le_div_iff₀ hden_pos).mp hmin]
  let b₁ : ℝ := ε * (Fintype.card ι : ℝ) / (4 * 98 * L * σ ^ 2)
  let b₂ : ℝ := Real.sqrt (ε * (1 - ρ) ^ 3 / (4 * 165000 * (τ : ℝ) * L ^ 2 * σ ^ 2))
  let γ : ℝ := if σ = 0 then γ_max else min γ_max (min b₁ b₂)
  have hγ_pos : 0 < γ := by
    by_cases hσ0 : σ = 0
    · simpa [γ, hσ0] using hγ_max_pos
    · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
      have hb₁ : 0 < b₁ := by positivity
      have hb₂ : 0 < b₂ := Real.sqrt_pos.mpr (by positivity)
      simpa [γ, hσ0] using lt_min hγ_max_pos (lt_min hb₁ hb₂)
  have hγ_le_max : γ ≤ γ_max := by
    by_cases hσ0 : σ = 0
    · simp [γ, hσ0]
    · simp only [γ, hσ0, ↓reduceIte]; exact min_le_left _ _
  have hγ₁ : γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) := hγ_le_max.trans hγ_max_le1
  have hγ₂ : 625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hγ_le_max (by positivity)).trans hγ_max_le2
  have hX₀_m := hX₀_meas γ hγ_pos hγ₁ hγ₂
  have hX₀_2 := hX₀_L2 γ hγ_pos hγ₁ hγ₂
  have hm := hmix γ hγ_pos hγ₁ hγ₂
  have hg := hgrad γ hγ_pos hγ₁ hγ₂
  have hs := hstgt γ hγ_pos hγ₁ hγ₂
  let S : ℝ := 64 * Δf / (γ * (τ : ℝ) * ε) + 4 * Υ₀ / ((Fintype.card ι : ℝ) * ε)
  have hS_nn : 0 ≤ S := by positivity
  let R : ℕ := max 1 (Nat.ceil S)
  have hR : 1 ≤ R := le_max_left 1 _
  have hR_pos : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hS_le_R : S ≤ (R : ℝ) :=
    (Nat.le_ceil S).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hterm1 : 16 * (∫ ω, (globalObj f (agentMean (X γ 0 ω)) -
      globalObj f (agentMean (X γ (R * τ) ω))) ∂μ) / (γ * (τ : ℝ) * (R : ℝ)) ≤ ε / 4 := by
    have hint0 := integrable_globalObj_agentMean hτ hsmooth hX₀_m hX₀_2 hm hg hs 0
    have hintR := integrable_globalObj_agentMean hτ hsmooth hX₀_m hX₀_2 hm hg hs (R * τ)
    have hlowR : f_inf ≤ ∫ ω, globalObj f (agentMean (X γ (R * τ) ω)) ∂μ := by
      simpa using integral_mono (integrable_const f_inf) hintR fun ω ↦ hf_low _
    have hgap : ∫ ω, (globalObj f (agentMean (X γ 0 ω)) -
        globalObj f (agentMean (X γ (R * τ) ω))) ∂μ ≤ Δf := by
      rw [integral_sub hint0 hintR]; linarith [hf_init γ hγ_pos hγ₁ hγ₂, hlowR]
    have h1 : 64 * Δf / (γ * (τ : ℝ) * ε) ≤ (R : ℝ) := by
      linarith [hS_le_R, (by positivity : 0 ≤ 4 * Υ₀ / ((Fintype.card ι : ℝ) * ε))]
    have h2 : 16 * Δf ≤ (ε / 4) * (γ * (τ : ℝ) * (R : ℝ)) := by
      linarith only [(div_le_iff₀ (by positivity : 0 < γ * (τ : ℝ) * ε)).mp h1]
    exact (div_le_iff₀ (by positivity : 0 < γ * (τ : ℝ) * (R : ℝ))).mpr
      (by linarith only [hgap, h2])
  have hterm2 : (∫ ω, ‖upsilon gradF (X γ 0 ω) (Y γ 0 ω) (G γ 0 ω)‖ ^ 2 ∂μ) /
      ((Fintype.card ι : ℝ) * (R : ℝ)) ≤ ε / 4 := by
    have h1 : 4 * Υ₀ / ((Fintype.card ι : ℝ) * ε) ≤ (R : ℝ) := by
      linarith [hS_le_R, (by positivity : 0 ≤ 64 * Δf / (γ * (τ : ℝ) * ε))]
    have h2 : Υ₀ ≤ (ε / 4) * ((Fintype.card ι : ℝ) * (R : ℝ)) := by
      linarith only [(div_le_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ) * ε)).mp h1]
    exact (div_le_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ) * (R : ℝ))).mpr
      ((hΥ_init γ hγ_pos hγ₁ hγ₂).trans h2)
  have hterm3 : 98 * (γ * L * (σ ^ 2 / (Fintype.card ι : ℝ))) ≤ ε / 4 := by
    by_cases hσ0 : σ = 0
    · rw [hσ0]; simp only [zero_pow two_ne_zero, zero_div, mul_zero]; positivity
    · have hγ_b1 : γ ≤ b₁ := by
        simp only [γ, hσ0, ↓reduceIte]; exact (min_le_right _ _).trans (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hγ_b1
        (by positivity : 0 ≤ 98 * L * (σ ^ 2 / (Fintype.card ι : ℝ)))
      have heq : 98 * L * (σ ^ 2 / (Fintype.card ι : ℝ)) * b₁ = ε / 4 := by
        dsimp only [b₁]; field_simp [hL.ne', hσ0, hn_pos.ne']
      linarith only [hmul, heq]
  have hterm4 : 165000 * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) ≤ ε / 4 := by
    by_cases hσ0 : σ = 0
    · rw [hσ0]; simp only [zero_pow two_ne_zero, mul_zero, zero_div]; positivity
    · have hγ_b2 : γ ≤ b₂ := by
        simp only [γ, hσ0, ↓reduceIte]; exact (min_le_right _ _).trans (min_le_right _ _)
      have hγ_sq : γ ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ hγ_pos.le hγ_b2 2
      have hb2_sq : b₂ ^ 2 = ε * (1 - ρ) ^ 3 / (4 * 165000 * (τ : ℝ) * L ^ 2 * σ ^ 2) :=
        Real.sq_sqrt (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (hγ_sq.trans_eq hb2_sq)
        (by positivity : 0 ≤ 165000 * ((τ : ℝ) * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3))
      have heq : 165000 * ((τ : ℝ) * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) *
          (ε * (1 - ρ) ^ 3 / (4 * 165000 * (τ : ℝ) * L ^ 2 * σ ^ 2)) = ε / 4 := by
        field_simp [h1ρ.ne', hτ_pos.ne', hL.ne', hσ0]
      rw [show 165000 * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) =
        165000 * ((τ : ℝ) * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) * γ ^ 2 by ring]
      linarith only [hmul, heq]
  have hconv := thm_nc hτ hR hL hγ_pos hγ₁ hγ₂ hsmooth hX₀_m hX₀_2
    (hX₀_cons γ hγ_pos hγ₁ hγ₂) hm hg hs
  have hR_le : (R : ℝ) ≤ 1 + S := by
    dsimp only [R]
    rcases le_total 1 (Nat.ceil S) with h | h
    · rw [max_eq_right h]; exact (Nat.ceil_lt_add_one hS_nn).le.trans_eq (add_comm S 1)
    · rw [max_eq_left h]; norm_num; exact hS_nn
  have hγ_max_inv : (γ_max * ((τ : ℝ) * ε))⁻¹ ≤ 178 * L / ((1 - ρ) * ε) +
      625 * Real.sqrt ρ * L / ((1 - ρ) ^ 2 * ε) := by
    by_cases hρ0 : ρ = 0
    · have h1 : (γ_max * ((τ : ℝ) * ε))⁻¹ = 178 * L / ((1 - ρ) * ε) := by
        simp only [γ_max, hρ0, ↓reduceIte, a₁]
        field_simp [h1ρ.ne', hτ_pos.ne', hL.ne', hε.ne']
      simp [hρ0, h1]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ₀ (Ne.symm hρ0)
      have ha₂_pos : 0 < a₂ := by positivity
      have hmin_inv : γ_max⁻¹ ≤ a₁⁻¹ + a₂⁻¹ := by
        simp only [γ_max, hρ0, ↓reduceIte]; exact inv_min_le_add_inv ha₁_pos ha₂_pos
      have hmul := mul_le_mul_of_nonneg_right hmin_inv (by positivity : 0 ≤ ((τ : ℝ) * ε)⁻¹)
      have h1 : (γ_max * ((τ : ℝ) * ε))⁻¹ = γ_max⁻¹ * ((τ : ℝ) * ε)⁻¹ := by
        rw [mul_inv_rev, mul_comm γ_max⁻¹]
      have h2 : (a₁⁻¹ + a₂⁻¹) * ((τ : ℝ) * ε)⁻¹ = 178 * L / ((1 - ρ) * ε) +
          625 * Real.sqrt ρ * L / ((1 - ρ) ^ 2 * ε) := by
        dsimp only [a₁, a₂]; field_simp [h1ρ.ne', hτ_pos.ne', hL.ne', hε.ne', hρ_pos.ne']
      linarith only [hmul, h1, h2]
  have hγ_inv : (γ * (τ : ℝ) * ε)⁻¹ ≤ 178 * L / ((1 - ρ) * ε) +
      625 * Real.sqrt ρ * L / ((1 - ρ) ^ 2 * ε) +
      392 * L * σ ^ 2 / ((Fintype.card ι : ℝ) * (τ : ℝ) * ε ^ 2) +
      Real.sqrt (660000 * L ^ 2 * σ ^ 2 / ((τ : ℝ) * (1 - ρ) ^ 3 * ε ^ 3)) := by
    by_cases hσ0 : σ = 0
    · have hγ_eq : γ = γ_max := by simp [γ, hσ0]
      simpa only [hγ_eq, mul_assoc, hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div, add_zero, Real.sqrt_zero] using hγ_max_inv
    · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
      have hb₁ : 0 < b₁ := by positivity
      have hb₂ : 0 < b₂ := Real.sqrt_pos.mpr (by positivity)
      have hmin_inv : γ⁻¹ ≤ γ_max⁻¹ + b₁⁻¹ + b₂⁻¹ := by
        simp only [γ, hσ0, ↓reduceIte]
        linarith only [inv_min_le_add_inv hγ_max_pos (lt_min hb₁ hb₂), inv_min_le_add_inv hb₁ hb₂]
      have hmul := mul_le_mul_of_nonneg_right hmin_inv (by positivity : 0 ≤ ((τ : ℝ) * ε)⁻¹)
      have hb1_eq : b₁⁻¹ * ((τ : ℝ) * ε)⁻¹ =
          392 * L * σ ^ 2 / ((Fintype.card ι : ℝ) * (τ : ℝ) * ε ^ 2) := by
        dsimp only [b₁]; field_simp [hε.ne', hn_pos.ne', hL.ne', hσ0, hτ_pos.ne']; ring
      have hb2_eq : b₂⁻¹ * ((τ : ℝ) * ε)⁻¹ =
          Real.sqrt (660000 * L ^ 2 * σ ^ 2 / ((τ : ℝ) * (1 - ρ) ^ 3 * ε ^ 3)) := by
        rw [mul_comm b₂⁻¹, ← mul_inv_rev]; exact sqrt_denom_inv_eq hL h1ρ hσ0 hε hτ_pos
      have hmax_le : γ_max⁻¹ * ((τ : ℝ) * ε)⁻¹ ≤ 178 * L / ((1 - ρ) * ε) +
          625 * Real.sqrt ρ * L / ((1 - ρ) ^ 2 * ε) := by
        rwa [mul_comm γ_max⁻¹, ← mul_inv_rev]
      calc (γ * (τ : ℝ) * ε)⁻¹ = γ⁻¹ * ((τ : ℝ) * ε)⁻¹ := by
            rw [mul_assoc, mul_inv_rev, mul_comm γ⁻¹]
        _ ≤ (γ_max⁻¹ + b₁⁻¹ + b₂⁻¹) * ((τ : ℝ) * ε)⁻¹ := hmul
        _ = γ_max⁻¹ * ((τ : ℝ) * ε)⁻¹ + b₁⁻¹ * ((τ : ℝ) * ε)⁻¹ + b₂⁻¹ * ((τ : ℝ) * ε)⁻¹ := by ring
        _ ≤ _ := by linarith only [hmax_le, hb1_eq, hb2_eq]
  have hS_le : S ≤ 64 * Δf * (178 * L / ((1 - ρ) * ε) +
      625 * Real.sqrt ρ * L / ((1 - ρ) ^ 2 * ε) +
      392 * L * σ ^ 2 / ((Fintype.card ι : ℝ) * (τ : ℝ) * ε ^ 2) +
      Real.sqrt (660000 * L ^ 2 * σ ^ 2 / ((τ : ℝ) * (1 - ρ) ^ 3 * ε ^ 3))) +
      4 * Υ₀ / ((Fintype.card ι : ℝ) * ε) := by
    have h64 := mul_le_mul_of_nonneg_left hγ_inv (by positivity : 0 ≤ 64 * Δf)
    dsimp only [S]
    rw [div_eq_mul_inv (64 * Δf) (γ * (τ : ℝ) * ε)]
    linarith only [h64]
  refine ⟨γ, R, hγ_pos, hγ₁, hγ₂, hR, by linarith only [hconv, hterm1, hterm2, hterm3, hterm4],
    by linarith only [hR_le, hS_le]⟩

end NonconvexComplexity

/-! ### 2. Constructive `τ = 2` Causal Trajectory and Non-Vacuity Helpers -/

section WitnessHelpers

section TwoStep

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E) (X₀ : PiLp 2 fun _ : ι ↦ E)
  (ξ : ℕ → PiLp 2 fun _ : ι ↦ E)

private noncomputable def twoStepPair :
    ℕ → (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 => (X₀, stackedGrad gradF X₀ + ξ 0)
  | k + 1 =>
    let p := twoStepPair k
    if k % 2 = 1 then
      let p0 := twoStepPair (k - 1)
      let Z := (γ * 2)⁻¹ • (p0.1 - p.1 + γ • p.2)
      let xNext := Matrix.kronIdMap (W (k / 2)) (p0.1 - (2 * γ) • Z)
      (xNext, Matrix.kronIdMap (W (k / 2)) Z + (stackedGrad gradF xNext + ξ (k + 1)) -
        (2 : ℝ)⁻¹ • ((stackedGrad gradF p0.1 + ξ (k - 1)) + (stackedGrad gradF p.1 + ξ k)))
    else
      let xNext := p.1 - γ • p.2
      (xNext, p.2 + (stackedGrad gradF xNext + ξ (k + 1)) - (stackedGrad gradF p.1 + ξ k))

private noncomputable def twoStepX (k : ℕ) : PiLp 2 fun _ : ι ↦ E :=
  (twoStepPair γ W gradF X₀ ξ k).1

private noncomputable def twoStepY (k : ℕ) : PiLp 2 fun _ : ι ↦ E :=
  (twoStepPair γ W gradF X₀ ξ k).2

private noncomputable def twoStepG (k : ℕ) : PiLp 2 fun _ : ι ↦ E :=
  stackedGrad gradF (twoStepX γ W gradF X₀ ξ k) + ξ k

private lemma twoStep_eq_stgt :
    (∀ k,
      twoStepX γ W gradF X₀ ξ k = stgtX 2 γ W X₀ (twoStepG γ W gradF X₀ ξ) k ∧
      twoStepY γ W gradF X₀ ξ k = stgtY 2 γ W X₀ (twoStepG γ W gradF X₀ ξ) k) ∧
    IsSTGTSeq 2 γ W (twoStepX γ W gradF X₀ ξ) (twoStepY γ W gradF X₀ ξ)
      (twoStepG γ W gradF X₀ ξ) := by
  have heq : ∀ k,
      twoStepX γ W gradF X₀ ξ k = stgtX 2 γ W X₀ (twoStepG γ W gradF X₀ ξ) k ∧
      twoStepY γ W gradF X₀ ξ k = stgtY 2 γ W X₀ (twoStepG γ W gradF X₀ ξ) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp [twoStepX, twoStepY, twoStepG, twoStepPair]
      | succ k =>
        have hp := stgtPair_succ 2 γ W X₀ (twoStepG γ W gradF X₀ ξ) k
        rw [stgtStep_def] at hp
        have ihk := ih k (Nat.lt_succ_self k)
        by_cases hmod : k % 2 = 1
        · have ih0 := ih (k - 1) (by omega)
          have hdiv : (k + 1) % 2 = 0 := by omega
          have hk0 : k / 2 * 2 = k - 1 := by omega
          have hsum : ∑ t ∈ Finset.range 2, twoStepG γ W gradF X₀ ξ (k - 1 + t) =
              twoStepG γ W gradF X₀ ξ (k - 1) + twoStepG γ W gradF X₀ ξ k := by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              add_zero, show k - 1 + 1 = k by omega]
          have hpair : twoStepPair γ W gradF X₀ ξ (k + 1) =
              (Matrix.kronIdMap (W (k / 2)) (twoStepX γ W gradF X₀ ξ (k - 1) - (2 * γ) •
                ((γ * 2)⁻¹ • (twoStepX γ W gradF X₀ ξ (k - 1) - twoStepX γ W gradF X₀ ξ k +
                  γ • twoStepY γ W gradF X₀ ξ k))),
               Matrix.kronIdMap (W (k / 2)) ((γ * 2)⁻¹ • (twoStepX γ W gradF X₀ ξ (k - 1) -
                  twoStepX γ W gradF X₀ ξ k + γ • twoStepY γ W gradF X₀ ξ k)) +
                (stackedGrad gradF (Matrix.kronIdMap (W (k / 2))
                  (twoStepX γ W gradF X₀ ξ (k - 1) - (2 * γ) • ((γ * 2)⁻¹ •
                    (twoStepX γ W gradF X₀ ξ (k - 1) - twoStepX γ W gradF X₀ ξ k +
                      γ • twoStepY γ W gradF X₀ ξ k)))) + ξ (k + 1)) -
                (2 : ℝ)⁻¹ • (twoStepG γ W gradF X₀ ξ (k - 1) + twoStepG γ W gradF X₀ ξ k)) := by
            rw [twoStepPair, ite_eq_left_iff.mpr fun h ↦ absurd hmod h]; rfl
          simp only [hdiv, ↓reduceIte, Nat.cast_ofNat, hk0, ← ihk.1, ← ihk.2, ← ih0.1] at hp
          rw [hsum] at hp
          have hX1 := congrArg Prod.fst hpair
          have hY1 := congrArg Prod.snd hpair
          dsimp only at hX1 hY1
          rw [← hX1, show stackedGrad gradF (twoStepPair γ W gradF X₀ ξ (k + 1)).1 + ξ (k + 1) =
            twoStepG γ W gradF X₀ ξ (k + 1) from rfl] at hY1
          exact ⟨hX1.trans (congrArg Prod.fst hp).symm, hY1.trans (congrArg Prod.snd hp).symm⟩
        · have hdiv : (k + 1) % 2 ≠ 0 := by omega
          have hpair : twoStepPair γ W gradF X₀ ξ (k + 1) =
              (twoStepX γ W gradF X₀ ξ k - γ • twoStepY γ W gradF X₀ ξ k,
               twoStepY γ W gradF X₀ ξ k +
                (stackedGrad gradF (twoStepX γ W gradF X₀ ξ k - γ • twoStepY γ W gradF X₀ ξ k) +
                  ξ (k + 1)) - twoStepG γ W gradF X₀ ξ k) := by
            rw [twoStepPair, ite_eq_right_iff.mpr fun h ↦ absurd h hmod]; rfl
          simp only [hdiv, ↓reduceIte, ← ihk.1, ← ihk.2] at hp
          have hX1 := congrArg Prod.fst hpair
          have hY1 := congrArg Prod.snd hpair
          dsimp only at hX1 hY1
          rw [← hX1, show stackedGrad gradF (twoStepPair γ W gradF X₀ ξ (k + 1)).1 + ξ (k + 1) =
            twoStepG γ W gradF X₀ ξ (k + 1) from rfl] at hY1
          exact ⟨hX1.trans (congrArg Prod.fst hp).symm, hY1.trans (congrArg Prod.snd hp).symm⟩
  refine ⟨heq, ?_⟩
  have hrec := isSTGTSeq_stgtRec (by decide : 1 ≤ 2) γ W X₀ (twoStepG γ W gradF X₀ ξ)
  rwa [show stgtX 2 γ W X₀ (twoStepG γ W gradF X₀ ξ) = twoStepX γ W gradF X₀ ξ from
        funext fun k ↦ (heq k).1.symm,
       show stgtY 2 γ W X₀ (twoStepG γ W gradF X₀ ξ) = twoStepY γ W gradF X₀ ξ from
        funext fun k ↦ (heq k).2.symm] at hrec

end TwoStep

private noncomputable def prodProb : Measure (Fin 2 × Fin 2) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_prodProb : IsProbabilityMeasure prodProb := by
  refine ⟨?_⟩
  simp only [prodProb, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

private lemma integral_prodProb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Fin 2 × Fin 2 → F) :
    ∫ ω, g ω ∂prodProb = (4 : ℝ)⁻¹ • (g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1)) := by
  let _ : IsProbabilityMeasure prodProb := isProbabilityMeasure_prodProb
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hreal : ∀ ω : Fin 2 × Fin 2, prodProb.real {ω} = (4 : ℝ)⁻¹ := fun ω ↦ by
    simp [Measure.real, prodProb]
  simp only [hreal, smul_add, add_assoc]

private lemma indep_snd_fst_prodProb :
    Indep (MeasurableSpace.comap (Prod.snd : Fin 2 × Fin 2 → Fin 2) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance) prodProb := by
  rw [ProbabilityTheory.Indep_iff]
  rintro t₁ t₂ ⟨s₁, _, rfl⟩ ⟨s₂, _, rfl⟩
  let A : Finset (Fin 2) := s₁.toFinite.toFinset
  let B : Finset (Fin 2) := s₂.toFinite.toFinset
  have hA : (A : Set (Fin 2)) = s₁ := s₁.toFinite.coe_toFinset
  have hB : (B : Set (Fin 2)) = s₂ := s₂.toFinite.coe_toFinset
  have hinter : Prod.snd ⁻¹' s₁ ∩ Prod.fst ⁻¹' s₂ = ((B ×ˢ A : Finset _) : Set _) := by
    rw [← hA, ← hB]; ext ⟨a, b⟩; simp [and_comm]
  have h1 : Prod.snd ⁻¹' s₁ =
      ((Finset.univ ×ˢ A : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)) := by
    rw [← hA]; ext ⟨a, b⟩; simp
  have h2 : Prod.fst ⁻¹' s₂ =
      ((B ×ˢ Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)) := by
    rw [← hB]; ext ⟨a, b⟩; simp
  rw [hinter, h1, h2]
  simp only [prodProb, smul_apply, smul_eq_mul, Measure.count_apply_finset, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have h4 : (4 : ℝ≥0∞)⁻¹ * 4 = 1 := ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top
  calc (4 : ℝ≥0∞)⁻¹ * ((B.card : ℝ≥0∞) * (A.card : ℝ≥0∞))
      = ((4 : ℝ≥0∞)⁻¹ * 4) * (4 : ℝ≥0∞)⁻¹ * ((B.card : ℝ≥0∞) * (A.card : ℝ≥0∞)) := by
          rw [h4, one_mul]
    _ = ((4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (A.card : ℝ≥0∞))) *
          ((4 : ℝ≥0∞)⁻¹ * ((B.card : ℝ≥0∞) * 2)) := by ring

private lemma stronglyMeasurable_comap_fst {F : Type*} [TopologicalSpace F]
    (h : Fin 2 → F) :
    StronglyMeasurable[MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance]
      (fun ω : Fin 2 × Fin 2 ↦ h ω.1) := by
  have heq : (fun ω : Fin 2 × Fin 2 ↦ h ω.1) =
      fun ω ↦ if ω.1 = 0 then h 0 else h 1 := by
    ext ⟨a, b⟩; fin_cases a <;> simp
  rw [heq]
  have hm : MeasurableSet[MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance]
      {ω : Fin 2 × Fin 2 | ω.1 = 0} :=
    ⟨{0}, MeasurableSet.of_discrete, by ext ⟨a, b⟩; simp⟩
  exact stronglyMeasurable_const.ite hm stronglyMeasurable_const

private lemma stronglyMeasurable_top_prod {F : Type*} [TopologicalSpace F]
    (g : Fin 2 × Fin 2 → F) : StronglyMeasurable[⊤] g := by
  have heq : g = fun ω ↦ if ω = (0, 0) then g (0, 0) else
      if ω = (0, 1) then g (0, 1) else if ω = (1, 0) then g (1, 0) else g (1, 1) := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  rw [heq]
  exact stronglyMeasurable_const.ite trivial
    (stronglyMeasurable_const.ite trivial
      (stronglyMeasurable_const.ite trivial stronglyMeasurable_const))

private def prodFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => ⊤
  mono' i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | exact bot_le | exact le_rfl | exact le_top | omega
  le' _ _ _ := MeasurableSet.of_discrete

private lemma hasLipschitzGrad_het_trig :
    ∀ i : Fin 2, TauCeti.HasLipschitzGrad 2
      (fun x : ℝ ↦ 1 - Real.cos x +
        (if i = 0 then (1 / 2) * Real.sin x else -(1 / 2) * Real.sin x) + 1)
      (fun x : ℝ ↦ Real.sin x +
        (if i = 0 then (1 / 2) * Real.cos x else -(1 / 2) * Real.cos x)) := by
  intro i
  let c : ℝ := if i = 0 then 1 / 2 else -(1 / 2)
  have hc : |c| ≤ 1 / 2 := by by_cases hi : i = 0 <;> simp [c, hi]
  have hf_eq : (fun x : ℝ ↦ 1 - Real.cos x +
      (if i = 0 then (1 / 2) * Real.sin x else -(1 / 2) * Real.sin x) + 1) =
      fun x : ℝ ↦ 1 - Real.cos x + c * Real.sin x + 1 := by
    ext x; by_cases hi : i = 0 <;> simp [c, hi]
  have hg_eq : (fun x : ℝ ↦ Real.sin x +
      (if i = 0 then (1 / 2) * Real.cos x else -(1 / 2) * Real.cos x)) =
      fun x : ℝ ↦ Real.sin x + c * Real.cos x := by
    ext x; by_cases hi : i = 0 <;> simp [c, hi]
  rw [hf_eq, hg_eq]
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : HasDerivAt (fun z : ℝ ↦ 1 - Real.cos z) (Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).const_sub 1
    have h2 : HasDerivAt (fun z : ℝ ↦ c * Real.sin z) (c * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul c
    exact ((h1.add h2).add_const 1).hasFDerivAt.congr_fderiv (by ext; simp)
  · have hsin : |Real.sin x - Real.sin y| ≤ |x - y| := by
      simpa [dist_eq_norm] using Real.lipschitzWith_sin.dist_le_mul x y
    have hcos : |Real.cos x - Real.cos y| ≤ |x - y| := by
      simpa [dist_eq_norm] using Real.lipschitzWith_cos.dist_le_mul x y
    have htri : |Real.sin x + c * Real.cos x - (Real.sin y + c * Real.cos y)| ≤
        |Real.sin x - Real.sin y| + |c| * |Real.cos x - Real.cos y| := by
      calc |Real.sin x + c * Real.cos x - (Real.sin y + c * Real.cos y)|
          = |(Real.sin x - Real.sin y) + c * (Real.cos x - Real.cos y)| := by ring_nf
        _ ≤ |Real.sin x - Real.sin y| + |c * (Real.cos x - Real.cos y)| := abs_add_le _ _
        _ = |Real.sin x - Real.sin y| + |c| * |Real.cos x - Real.cos y| := by rw [abs_mul]
    have hc_mul : |c| * |Real.cos x - Real.cos y| ≤ (1 / 2) * |x - y| :=
      mul_le_mul hc hcos (abs_nonneg _) (by norm_num)
    simp only [Real.norm_eq_abs]; linarith [abs_nonneg (x - y)]

end WitnessHelpers

/-! ### 3. Nontrivial Nonconvex Stochastic Dynamic-Network Witness -/

/-- **Non-vacuity and nontriviality witness for Theorem 2** (`thm_nc`, `thm_nc_general_init`,
`thm_nc_of_rho_pos`): constructs a genuine `2`-node heterogeneous nonconvex bounded-below
`2`-smooth stochastic `ST-GT` instance with `τ = 2`, `R = 2`, `ρ = 1 / 2 > 0`, `σ = 1 > 0`,
`γ = 1 / 10000`, dynamic random network `W_0 ∈ {I, J}`, two-point Rademacher gradient noise, and
strictly positive expected global gradient norm. -/
theorem exists_nontrivial_stgt_nc_instance :
    ∃ (τ R : ℕ) (L ρ σ γ : ℝ) (f : Fin 2 → ℝ → ℝ) (gradF : Fin 2 → ℝ → ℝ)
      (P : Measure (Fin 2 × Fin 2))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 × Fin 2)))
      (preMix : ℕ → MeasurableSpace (Fin 2 × Fin 2))
      (W : ℕ → Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (X Y G : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ),
      IsProbabilityMeasure P ∧ 1 < Fintype.card (Fin 2) ∧ 2 ≤ τ ∧ 1 ≤ R ∧
      0 < L ∧ 0 < ρ ∧ 0 < σ ∧ 0 < γ ∧
      γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) ∧
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 ∧
      γ ≤ min ((1 - ρ) / (178 * (τ : ℝ) * L))
        ((1 - ρ) ^ 2 / (625 * Real.sqrt ρ * (τ : ℝ) * L)) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) ∧
      (∀ x, 1 ≤ globalObj f x) ∧ f 0 ≠ f 1 ∧ ¬ ConvexOn ℝ univ (globalObj f) ∧
      StronglyMeasurable[ℱ 0] (X 0) ∧ MemLp (X 0) 2 P ∧
      (∀ ω, X 0 ω = consensusVec (Fin 2) (agentMean (X 0 ω))) ∧
      HasGraphMixing P ρ ℱ preMix τ W ∧
      IsStochasticGrad P ℱ preMix τ gradF σ X G ∧
      (∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) ∧
      W 0 (0, 0) ≠ W 0 (0, 1) ∧ G 0 (0, 0) ≠ stackedGrad gradF (X 0 (0, 0)) ∧
      0 < (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂P := by
  let τ : ℕ := 2
  let R : ℕ := 2
  let L : ℝ := 2
  let ρ : ℝ := 1 / 2
  let σ : ℝ := 1
  let γ : ℝ := 1 / 10000
  let f : Fin 2 → ℝ → ℝ := fun i x ↦
    1 - Real.cos x + (if i = 0 then (1 / 2) * Real.sin x else -(1 / 2) * Real.sin x) + 1
  let gradF : Fin 2 → ℝ → ℝ := fun i x ↦
    Real.sin x + (if i = 0 then (1 / 2) * Real.cos x else -(1 / 2) * Real.cos x)
  let P : Measure (Fin 2 × Fin 2) := prodProb
  let ℱ := prodFiltration
  let preMix : ℕ → MeasurableSpace (Fin 2 × Fin 2) :=
    fun r ↦ if r = 0 then MeasurableSpace.comap Prod.fst inferInstance else ⊤
  let W : ℕ → Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun r ω ↦
    if r = 0 then (if ω.2 = 0 then 1 else completeConsensus (Fin 2)) else completeConsensus (Fin 2)
  let X₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ := consensusVec (Fin 2) (Real.pi / 2)
  let ξ : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ := fun k ω ↦
    if k = 0 then WithLp.toLp 2 fun i ↦ if i = 0 then (if ω.1 = 0 then 1 else -1) else 0 else 0
  let X : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ twoStepX γ (fun r ↦ W r ω) gradF X₀ (fun j ↦ ξ j ω) k
  let Y : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ twoStepY γ (fun r ↦ W r ω) gradF X₀ (fun j ↦ ξ j ω) k
  let G : ℕ → Fin 2 × Fin 2 → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ twoStepG γ (fun r ↦ W r ω) gradF X₀ (fun j ↦ ξ j ω) k
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_prodProb
  have hγ₁ : γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) := by norm_num [γ, ρ, τ, L]
  have hγ₂ : 625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 := by
    have hsq : Real.sqrt (1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    calc 625 * Real.sqrt ρ * (τ : ℝ) * L * γ
        = (1 / 4 : ℝ) * Real.sqrt (1 / 2) := by
          dsimp only [ρ, τ, L, γ]; norm_num [show (2 : ℝ) = 2 from rfl]; ring
      _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (1 - ρ) ^ 2 := by norm_num [ρ]
  have hγ_min : γ ≤ min ((1 - ρ) / (178 * (τ : ℝ) * L))
      ((1 - ρ) ^ 2 / (625 * Real.sqrt ρ * (τ : ℝ) * L)) :=
    le_min hγ₁ ((le_div_iff₀ (by positivity)).mpr (by linarith only [hγ₂]))
  have hlow : ∀ x, 1 ≤ globalObj f x := fun x ↦ by
    have hc : Real.cos x ≤ 1 := Real.cos_le_one x
    simp only [globalObj_apply, Fin.sum_univ_two, f, Fintype.card_fin]; norm_num; linarith
  have hhet : f 0 ≠ f 1 := by
    intro h; have h1 := congrFun h (Real.pi / 2)
    simp [f, Real.sin_pi_div_two, Real.cos_pi_div_two] at h1; norm_num at h1
  have hnc : ¬ ConvexOn ℝ univ (globalObj f) := by
    intro hconv
    have h0 : globalObj f (0 : ℝ) = 1 := by simp [globalObj_apply, f]
    have h2pi : globalObj f (2 * Real.pi) = 1 := by simp [globalObj_apply, f]
    have hpi : globalObj f Real.pi = 3 := by simp [globalObj_apply, f]; ring
    have h := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 * Real.pi))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1 / 2 : ℝ) * 0 + (1 / 2) * (2 * Real.pi) = Real.pi by ring,
      h0, h2pi, hpi] at h
    norm_num at h
  have hX0 : X 0 = fun _ ↦ X₀ := funext fun ω ↦ by simp [X, twoStepX, twoStepPair]
  have hmix : HasGraphMixing P ρ ℱ preMix τ W := by
    refine hasGraphMixing_iff.mpr ⟨by norm_num [ρ], by norm_num [ρ], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; cases r with
      | zero =>
        change prodFiltration (0 * 2 + (2 - 1)) ≤ MeasurableSpace.comap Prod.fst inferInstance ∧
          MeasurableSpace.comap Prod.fst inferInstance ≤ prodFiltration ((0 + 1) * 2)
        exact ⟨le_rfl, le_top⟩
      | succ r =>
        change prodFiltration ((r + 1) * 2 + (2 - 1)) ≤ ⊤ ∧
          ⊤ ≤ prodFiltration ((r + 1 + 1) * 2)
        rw [show (r + 1) * 2 + (2 - 1) = r * 2 + 1 + 2 by ring,
          show (r + 1 + 1) * 2 = r * 2 + 2 + 2 by ring]
        exact ⟨le_rfl, le_rfl⟩
    · intro r; cases r with
      | zero => change Measurable[⊤] (W 0); intro s _; trivial
      | succ r =>
        rw [show W (r + 1) = fun _ ↦ completeConsensus (Fin 2) from by ext ω i j; simp [W]]
        exact measurable_const
    · intro r; cases r with
      | zero =>
        have hle : MeasurableSpace.comap (W 0) inferInstance ≤
            MeasurableSpace.comap (Prod.snd : Fin 2 × Fin 2 → Fin 2) inferInstance := by
          rw [← measurable_iff_comap_le]; intro s _
          let B : Set (Fin 2) :=
            {b : Fin 2 | (if b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ)
              else completeConsensus (Fin 2)) ∈ s}
          rw [show W 0 ⁻¹' s = Prod.snd ⁻¹' B by ext ⟨a, b⟩; simp [W, B]]
          exact ⟨B, MeasurableSet.of_discrete, rfl⟩
        simpa [preMix] using indep_of_indep_of_le_left indep_snd_fst_prodProb hle
      | succ r =>
        have hcomap : MeasurableSpace.comap (W (r + 1)) inferInstance ≤ ⊥ := by
          intro s ⟨t, _, ht⟩; rw [← ht]
          by_cases h : completeConsensus (Fin 2) ∈ t <;> simp [W, h]
        exact indep_of_indep_of_le_left (indep_bot_left (preMix (r + 1))) hcomap
    · intro r ω; cases r with
      | zero =>
        by_cases hω : ω.2 = 0
        · simp only [W, ↓reduceIte, hω, Matrix.isBalancedConsensus_iff_sum]
          exact ⟨fun i ↦ by simp [Matrix.one_apply], fun j ↦ by simp [Matrix.one_apply]⟩
        · simp only [W, ↓reduceIte, hω]; exact Matrix.IsBalancedConsensus.completeConsensus
      | succ r =>
        simp only [W, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact Matrix.IsBalancedConsensus.completeConsensus
    · intro _; exact Integrable.of_finite
    · intro r; cases r with
      | zero =>
        have hpt : ∀ ω : Fin 2 × Fin 2,
            Matrix.spectralNorm (W 0 ω - completeConsensus (Fin 2)) ^ 2 ≤
              if ω.2 = 0 then (1 : ℝ) else 0 := fun ω ↦ by
          by_cases hω : ω.2 = 0
          · simp only [W, ↓reduceIte, hω]
            rw [← Matrix.consensusProjMatrix_eq_one_sub_completeConsensus]
            have h0 := Matrix.spectralNorm_nonneg (Matrix.consensusProjMatrix (Fin 2))
            have h1 := spectralNorm_consensusProjMatrix_le_one (ι := Fin 2)
            nlinarith
          · simp [W, hω, Matrix.spectralNorm_zero]
        have hmono : ∫ ω, Matrix.spectralNorm (W 0 ω - completeConsensus (Fin 2)) ^ 2 ∂P ≤
            ∫ ω, (if ω.2 = 0 then (1 : ℝ) else 0) ∂P :=
          integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt
        have hrhs : ∫ ω, (if ω.2 = 0 then (1 : ℝ) else 0) ∂P = ρ := by
          change ∫ ω, (if ω.2 = 0 then (1 : ℝ) else 0) ∂prodProb = 1 / 2
          rw [integral_prodProb]; norm_num
        exact hmono.trans_eq hrhs
      | succ r => simp [W, Matrix.spectralNorm_zero, ρ]
  have hgrad : IsStochasticGrad P ℱ preMix τ gradF σ X G := by
    have hsm0 : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2)
        inferInstance] (G 0) := by
      rw [show G 0 = fun ω : Fin 2 × Fin 2 ↦
          (fun a : Fin 2 ↦ stackedGrad gradF X₀ + ξ 0 (a, 0)) ω.1 by
        ext ⟨a, b⟩ i; simp [G, twoStepG, twoStepX, twoStepPair, ξ]]
      exact stronglyMeasurable_comap_fst (fun a : Fin 2 ↦ stackedGrad gradF X₀ + ξ 0 (a, 0))
    refine isStochasticGrad_iff.mpr ⟨by norm_num [σ], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; cases k with
      | zero => exact hsm0
      | succ k => exact stronglyMeasurable_top_prod _
    · intro r t ht; cases r with
      | zero =>
        change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] (G (0 * τ + t))
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · simpa only [zero_mul, add_zero] using hsm0
        · have heq : G (0 * τ + 1) = fun ω : Fin 2 × Fin 2 ↦ (fun a : Fin 2 ↦
              stackedGrad gradF (X₀ - γ • (stackedGrad gradF X₀ + ξ 0 (a, 0)))) ω.1 := by
            ext ⟨a, b⟩ i
            have h1 : twoStepX γ (fun r ↦ W r (a, b)) gradF X₀ (fun j ↦ ξ j (a, b)) 1 =
                X₀ - γ • (stackedGrad gradF X₀ + ξ 0 (a, 0)) := by
              rw [twoStepX, twoStepPair]
              simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte]
              rw [twoStepPair]
            simp [G, twoStepG, h1, ξ]
          rw [heq]
          exact stronglyMeasurable_comap_fst
            (fun a : Fin 2 ↦ stackedGrad gradF (X₀ - γ • (stackedGrad gradF X₀ + ξ 0 (a, 0))))
      | succ r =>
        change StronglyMeasurable[⊤] (G ((r + 1) * τ + t))
        exact stronglyMeasurable_top_prod _
    · intro k
      exact (memLp_two_iff_integrable_sq_norm
        ((stronglyMeasurable_top_prod _).mono
          (fun _ _ ↦ MeasurableSet.of_discrete)).aestronglyMeasurable).mpr Integrable.of_finite
    · intro k
      rw [show (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) = ξ k by
        ext ω i; dsimp only [G, X]; simp [twoStepG]]
      cases k with
      | zero =>
        change P[ξ 0 | ⊥] =ᵐ[P] 0
        rw [condExp_bot]
        have hint : ∫ ω, ξ 0 ω ∂P = 0 := by
          rw [integral_prodProb]; ext i; fin_cases i <;> simp [ξ]
        rw [hint]; exact Filter.EventuallyEq.rfl
      | succ k =>
        rw [show ξ (k + 1) = 0 by ext ω i; simp [ξ], condExp_zero]
    · intro k i
      rw [show (fun ω ↦ ‖G k ω i - gradF i (X k ω i)‖ ^ 2) = fun ω ↦ ‖ξ k ω i‖ ^ 2 by
        ext ω; dsimp only [G, X]; simp [twoStepG], integral_prodProb]
      cases k with
      | zero =>
        fin_cases i
        · simp [ξ, σ]; norm_num
        · simp [ξ, σ]
      | succ k => simp [ξ, σ]
    · intro k i j hij
      rw [show (fun ω ↦ ⟪G k ω i - gradF i (X k ω i), G k ω j - gradF j (X k ω j)⟫_ℝ) =
          fun ω ↦ ⟪ξ k ω i, ξ k ω j⟫_ℝ by
        ext ω; dsimp only [G, X]; simp [twoStepG], integral_prodProb]
      cases k with
      | zero => fin_cases i <;> fin_cases j <;> simp_all [ξ]
      | succ k => simp [ξ]
  have hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω)
      (fun k ↦ G k ω) :=
    fun ω ↦ (twoStep_eq_stgt γ (fun r ↦ W r ω) gradF X₀ (fun j ↦ ξ j ω)).2
  have hW_diff : W 0 (0, 0) ≠ W 0 (0, 1) := by
    intro h; have h0 := congrFun (congrFun h 0) 0; simp [W, Matrix.completeConsensus_apply] at h0
  have hG_diff : G 0 (0, 0) ≠ stackedGrad gradF (X 0 (0, 0)) := by
    intro h; have h0 := congrArg (fun v : PiLp 2 fun _ : Fin 2 ↦ ℝ ↦ v 0) h
    dsimp only [G, X] at h0; simp [twoStepG, ξ] at h0
  have hlhs_pos : 0 < (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
      ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂P := by
    have hg0 : ∀ ω, globalGrad gradF (agentMean (X 0 ω)) = 1 := fun ω ↦ by
      rw [show agentMean (X 0 ω) = Real.pi / 2 by simp [X, twoStepX, twoStepPair, X₀]]
      simp [globalGrad_apply, gradF, Real.sin_pi_div_two]
    have hint0 : ∫ ω, ‖globalGrad gradF (agentMean (X (0 * τ) ω))‖ ^ 2 ∂P = 1 := by
      simp only [zero_mul, hg0, norm_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    have hint1 : 0 ≤ ∫ ω, ‖globalGrad gradF (agentMean (X (1 * τ) ω))‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
          ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂P =
        (2 : ℝ)⁻¹ * (1 + ∫ ω, ‖globalGrad gradF (agentMean (X (1 * τ) ω))‖ ^ 2 ∂P) by
      simp only [R, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hint0, Nat.cast_ofNat]]
    exact mul_pos (by norm_num) (by linarith)
  exact ⟨τ, R, L, ρ, σ, γ, f, gradF, P, ℱ, preMix, W, X, Y, G,
    isProbabilityMeasure_prodProb, by decide, le_rfl, by decide, by norm_num, by norm_num,
    by norm_num, by norm_num, hγ₁, hγ₂, hγ_min, hasLipschitzGrad_het_trig, hlow, hhet, hnc,
    hX0 ▸ stronglyMeasurable_const, hX0 ▸ memLp_const X₀,
    fun ω ↦ by simp [X, twoStepX, twoStepPair, X₀],
    hmix, hgrad, hstgt, hW_diff, hG_diff, hlhs_pos⟩

end Papers.arxiv_2512_01732
