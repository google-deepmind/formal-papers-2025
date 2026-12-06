module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, "Semantics of Instability in Networked
Control", arXiv:2501.13226 (v1), https://arxiv.org/abs/2501.13226. Original paper copyright (c)
2025 Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_13226.TrajectoryObjective

/-!
# Bellman Equation, Monotonicity, and Multi-Threshold Optimality

This module formalizes Section III.A (Eq. (2)), Lemma 1 (Appendix A), and Theorem 1 (Appendix B)
of Kriouile, Assaad, and Soleymani (`arXiv:2501.13226v1`).

## Main declarations

* **Bellman operators & RVI iterates**: `Papers.arxiv_2501_13226.bellmanActionVal`,
  `Papers.arxiv_2501_13226.bellmanActionVal_eq`, `Papers.arxiv_2501_13226.bellmanOp`,
  `Papers.arxiv_2501_13226.bellmanOp_le_iff`,
  `Papers.arxiv_2501_13226.exists_min_bellmanActionVal`,
  `Papers.arxiv_2501_13226.IsBellmanSolution`, `Papers.arxiv_2501_13226.rawRviIterate`,
  `Papers.arxiv_2501_13226.rviIterate`.
* **Monotonicity (Lemma 1)**: `Papers.arxiv_2501_13226.bellmanActionVal_succ_sub_self`,
  `Papers.arxiv_2501_13226.le_bellmanActionVal_one_sub_zero`,
  `Papers.arxiv_2501_13226.monotone_bellmanOp`,
  `Papers.arxiv_2501_13226.monotone_rawRviIterate`,
  `Papers.arxiv_2501_13226.monotone_rviIterate`,
  `Papers.arxiv_2501_13226.monotone_of_tendsto_rvi`.
* **Optimal multi-threshold policy (Theorem 1)**:
  `Papers.arxiv_2501_13226.bellmanActionVal_one_sub_zero`,
  `Papers.arxiv_2501_13226.bellmanActionVal_two_sub_zero`,
  `Papers.arxiv_2501_13226.bellmanActionVal_two_sub_one`,
  `Papers.arxiv_2501_13226.bellman_optimal_enatMultiThresholdPolicy`,
  `Papers.arxiv_2501_13226.bellman_optimal_multiThresholdPolicy`,
  `Papers.arxiv_2501_13226.bellmanSolution_optimal_multiThresholdPolicy`.

## Source correspondence

`arXiv:2501.13226v1` (`main_appendix_conf.tex`):

* Section III.A (Eq. (2)): `bellmanActionVal`, `bellmanActionVal_eq`, `bellmanOp`,
  `IsBellmanSolution`.
* Lemma 1 & Appendix A: `rawRviIterate`, `rviIterate`, `bellmanActionVal_succ_sub_self`,
  `le_bellmanActionVal_one_sub_zero`, `monotone_bellmanOp`, `monotone_rawRviIterate`,
  `monotone_rviIterate`, `monotone_of_tendsto_rvi`.
* Theorem 1 & Appendix B: `bellmanActionVal_one_sub_zero`, `bellmanActionVal_two_sub_zero`,
  `bellmanActionVal_two_sub_one`, `bellman_optimal_enatMultiThresholdPolicy`,
  `bellman_optimal_multiThresholdPolicy`, `bellmanSolution_optimal_multiThresholdPolicy`.

## Formalization notes

See `README.md` regarding centered RVI normalization, the finite-threshold positivity guards
`0 < r₁` and `0 < ρ` alongside `p < q`, and `ENat`-valued thresholds at boundary parameters.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13226

open Filter
open scoped Topology

/-! ### Bellman Operators and Relative Value Iteration -/

/-- State-action Bellman Q-value `V^{δ}(s)` at AoSI state `s` and sensor action `δ : Fin 3` for
relative value function `V : ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
def bellmanActionVal (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) (δ : Fin 3) : ℝ :=
  aosiStageCost lam₁ lam₂ s δ + ∑' s', aosiTransProb r₀ r₁ ρ p q s δ s' * V s'

theorem bellmanActionVal_def (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) (δ : Fin 3) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ =
      aosiStageCost lam₁ lam₂ s δ + ∑' s', aosiTransProb r₀ r₁ ρ p q s δ s' * V s' := by
  unfold bellmanActionVal; rfl

/-- Two-branch closed form of `bellmanActionVal` separating the increment state `s + 1` and the
reset state `0`. -/
theorem bellmanActionVal_eq (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) (δ : Fin 3) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ =
      aosiStageCost lam₁ lam₂ s δ +
        aosiIncrementProb r₀ r₁ ρ p q s δ * V (s + 1) +
        aosiResetProb r₀ r₁ ρ p q s δ * V 0 := by
  rw [bellmanActionVal_def, tsum_aosiTransProb_mul, add_assoc]

/-- Action-value formula under the idle action `0`. -/
theorem bellmanActionVal_zero (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0 =
      (s : ℝ) + baseInstabilityProb r₀ r₁ s * V (s + 1) +
        (1 - baseInstabilityProb r₀ r₁ s) * V 0 := by
  rw [bellmanActionVal_eq, aosiStageCost_zero, aosiIncrementProb_eq_mul, aosiResetProb_apply,
    aosiIncrementProb_eq_mul, stabilizationEff_zero]
  ring

/-- Action-value formula under the compressed transmission action `1`. -/
theorem bellmanActionVal_one (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 =
      (s : ℝ) + lam₁ + (1 - ρ * p) * baseInstabilityProb r₀ r₁ s * V (s + 1) +
        ((1 - ρ * p) * (1 - baseInstabilityProb r₀ r₁ s) + ρ * p) * V 0 := by
  rw [bellmanActionVal_eq, aosiStageCost_one, aosiIncrementProb_eq_mul, aosiResetProb_apply,
    aosiIncrementProb_eq_mul, stabilizationEff_one]
  ring

/-- Action-value formula under the uncompressed transmission action `2`. -/
theorem bellmanActionVal_two (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 =
      (s : ℝ) + lam₂ + (1 - ρ * q) * baseInstabilityProb r₀ r₁ s * V (s + 1) +
        ((1 - ρ * q) * (1 - baseInstabilityProb r₀ r₁ s) + ρ * q) * V 0 := by
  rw [bellmanActionVal_eq, aosiStageCost_two, aosiIncrementProb_eq_mul, aosiResetProb_apply,
    aosiIncrementProb_eq_mul, stabilizationEff_two]
  ring

/-- Constant shift invariance of `bellmanActionVal`. -/
theorem bellmanActionVal_add_const (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (c : ℝ)
    (s : ℕ) (δ : Fin 3) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ (fun s' ↦ V s' + c) s δ =
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ + c := by
  rw [bellmanActionVal_eq, bellmanActionVal_eq]
  linear_combination c * aosiIncrementProb_add_aosiResetProb r₀ r₁ ρ p q s δ

/-- Pointwise monotonicity of `bellmanActionVal` in `V` under valid transition parameters. -/
theorem bellmanActionVal_mono {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {V W : ℕ → ℝ} (hVW : ∀ s', V s' ≤ W s') (s : ℕ) (δ : Fin 3) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ ≤
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ W s δ := by
  rw [bellmanActionVal_eq, bellmanActionVal_eq]
  have hinc := mul_le_mul_of_nonneg_left (hVW (s + 1))
    (aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ)
  have hres := mul_le_mul_of_nonneg_left (hVW 0)
    (aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ)
  linarith

/-- Average-cost Bellman optimality operator minimizing `bellmanActionVal` over `δ : Fin 3`. -/
@[nolint defsWithUnderscore]
def bellmanOp (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) : ℝ :=
  min (bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0)
    (min (bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1)
      (bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2))

theorem bellmanOp_def (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s =
      min (bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0)
        (min (bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1)
          (bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2)) := by
  unfold bellmanOp; rfl

/-- `bellmanOp` is bounded above by `bellmanActionVal` at every action `δ : Fin 3`. -/
theorem bellmanOp_le_actionVal (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) (δ : Fin 3) :
    bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s ≤ bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ := by
  rw [bellmanOp_def]
  fin_cases δ
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Characterization of upper bounds on `bellmanOp` via existence of a witnessing action. -/
theorem bellmanOp_le_iff (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s ≤ x ↔
      ∃ δ : Fin 3, bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ ≤ x := by
  rw [bellmanOp_def, min_le_iff, min_le_iff]
  constructor
  · rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨δ, hδ⟩; fin_cases δ; exacts [Or.inl hδ, Or.inr (Or.inl hδ), Or.inr (Or.inr hδ)]

/-- Characterization of lower bounds on `bellmanOp` across all three actions. -/
theorem le_bellmanOp_iff (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    x ≤ bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s ↔
      ∀ δ : Fin 3, x ≤ bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ := by
  rw [bellmanOp_def, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ δ; fin_cases δ <;> assumption
  · intro h; exact ⟨h 0, h 1, h 2⟩

/-- At every AoSI state `s`, there exists a greedy action `δ : Fin 3` attaining `bellmanOp`. -/
theorem exists_min_bellmanActionVal (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    ∃ δ : Fin 3, bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ =
      bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s := by
  rw [bellmanOp_def]
  set a := bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0
  set b := bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1
  set c := bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2
  rcases le_total a (min b c) with h1 | h1
  · exact ⟨0, (min_eq_left h1).symm⟩
  · rcases le_total b c with h2 | h2
    · exact ⟨1, by rw [min_eq_right h1, min_eq_left h2]⟩
    · exact ⟨2, by rw [min_eq_right h1, min_eq_right h2]⟩

/-- Constant shift invariance of `bellmanOp`. -/
theorem bellmanOp_add_const (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (c : ℝ) (s : ℕ) :
    bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (fun s' ↦ V s' + c) s =
      bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s + c := by
  simp only [bellmanOp_def, bellmanActionVal_add_const, min_add_add_right]

/-- Pointwise monotonicity of `bellmanOp` in `V`. -/
theorem bellmanOp_mono {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {V W : ℕ → ℝ} (hVW : ∀ s', V s' ≤ W s') (s : ℕ) :
    bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s ≤ bellmanOp r₀ r₁ ρ p q lam₁ lam₂ W s := by
  rw [le_bellmanOp_iff]
  intro δ
  exact (bellmanOp_le_actionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ).trans
    (bellmanActionVal_mono hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hVW s δ)

/-- Average-cost Bellman optimality equation `θ + V(s) = bellmanOp V s` for all `s : ℕ`
(Section III.A, eq. (2)). -/
@[nolint defsWithUnderscore]
def IsBellmanSolution (r₀ r₁ ρ p q lam₁ lam₂ θ : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ s : ℕ, θ + V s = bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s

theorem isBellmanSolution_def (r₀ r₁ ρ p q lam₁ lam₂ θ : ℝ) (V : ℕ → ℝ) :
    IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V ↔
      ∀ s : ℕ, θ + V s = bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s := by
  unfold IsBellmanSolution; rfl

/-- Unnormalized value-iteration sequence starting from `0` (Appendix A). -/
@[nolint defsWithUnderscore]
def rawRviIterate (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ t)

@[simp] theorem rawRviIterate_zero (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (s : ℕ) :
    rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ 0 s = 0 := by
  unfold rawRviIterate; rfl

@[simp] theorem rawRviIterate_succ (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (t s : ℕ) :
    rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ (t + 1) s =
      bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ t) s := by
  conv_lhs => unfold rawRviIterate

/-- Normalized relative value-iteration sequence pinned at state `0`. -/
@[nolint defsWithUnderscore]
def rviIterate (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => fun s ↦
      bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (rviIterate r₀ r₁ ρ p q lam₁ lam₂ t) s -
        bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (rviIterate r₀ r₁ ρ p q lam₁ lam₂ t) 0

@[simp] theorem rviIterate_zero (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (s : ℕ) :
    rviIterate r₀ r₁ ρ p q lam₁ lam₂ 0 s = 0 := by
  unfold rviIterate; rfl

@[simp] theorem rviIterate_succ (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (t s : ℕ) :
    rviIterate r₀ r₁ ρ p q lam₁ lam₂ (t + 1) s =
      bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (rviIterate r₀ r₁ ρ p q lam₁ lam₂ t) s -
        bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (rviIterate r₀ r₁ ρ p q lam₁ lam₂ t) 0 := by
  conv_lhs => unfold rviIterate

@[simp] theorem rviIterate_apply_zero (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (t : ℕ) :
    rviIterate r₀ r₁ ρ p q lam₁ lam₂ t 0 = 0 := by
  cases t <;> simp

/-- Exact relation `Ṽ_t(s) = V_t(s) - V_t(0)` between normalized and unnormalized RVI iterates. -/
theorem rviIterate_eq_rawRviIterate_sub_zero (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (t s : ℕ) :
    rviIterate r₀ r₁ ρ p q lam₁ lam₂ t s =
      rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ t s - rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ t 0 := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    have hfun : rviIterate r₀ r₁ ρ p q lam₁ lam₂ t =
        fun s' ↦ rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ t s' +
          (-rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ t 0) := by
      funext s'; rw [ih s', sub_eq_add_neg]
    rw [rviIterate_succ, hfun, bellmanOp_add_const, bellmanOp_add_const, rawRviIterate_succ,
      rawRviIterate_succ]
    ring

/-! ### Monotonicity of Bellman Operator and RVI Iterates (Lemma 1) -/

/-- Exact one-step state difference of `bellmanActionVal` for positive states `s > 0`
(Appendix A). -/
theorem bellmanActionVal_succ_sub_self (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ)
    {s : ℕ} (hs : 0 < s) (δ : Fin 3) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V (s + 1) δ -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ =
      1 + (1 - stabilizationEff ρ p q δ) * r₁ * (V (s + 2) - V (s + 1)) := by
  rw [bellmanActionVal_eq, bellmanActionVal_eq, aosiStageCost_apply, aosiStageCost_apply,
    aosiResetProb_apply, aosiResetProb_apply, aosiIncrementProb_eq_mul, aosiIncrementProb_eq_mul,
    baseInstabilityProb_succ, baseInstabilityProb_of_pos r₀ r₁ hs]
  push_cast; ring

/-- Lower bound on `V^{δ}(1) - V^{δ}(0)` for monotone `V` (Appendix A). -/
theorem le_bellmanActionVal_one_sub_zero {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ} (hV : Monotone V) (δ : Fin 3) :
    1 + (1 - stabilizationEff ρ p q δ) * (r₀ + r₁ - 1) * (V 1 - V 0) ≤
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V 1 δ -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V 0 δ := by
  have heta : 0 ≤ 1 - stabilizationEff ρ p q δ :=
    sub_nonneg.mpr (stabilizationEff_le_one hρ₀ hρ₁ hp₁ hq₁ δ)
  have hmul : (1 - stabilizationEff ρ p q δ) * r₁ * V 1 ≤
      (1 - stabilizationEff ρ p q δ) * r₁ * V 2 :=
    mul_le_mul_of_nonneg_left (hV (by omega)) (mul_nonneg heta hr₁)
  rw [bellmanActionVal_eq, bellmanActionVal_eq, aosiStageCost_apply, aosiStageCost_apply,
    aosiResetProb_apply, aosiResetProb_apply, aosiIncrementProb_eq_mul, aosiIncrementProb_eq_mul,
    baseInstabilityProb_of_pos r₀ r₁ Nat.one_pos, baseInstabilityProb_zero]
  push_cast; linarith

/-- Every state step increases `bellmanActionVal` by at least `1` when `V` is monotone. -/
theorem one_le_bellmanActionVal_succ_sub_self {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ} (hV : Monotone V) (s : ℕ) (δ : Fin 3) :
    1 ≤ bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V (s + 1) δ -
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ := by
  have heta : 0 ≤ 1 - stabilizationEff ρ p q δ :=
    sub_nonneg.mpr (stabilizationEff_le_one hρ₀ hρ₁ hp₁ hq₁ δ)
  cases s with
  | zero =>
    have h0 := le_bellmanActionVal_one_sub_zero (r₀ := r₀) (lam₁ := lam₁) (lam₂ := lam₂)
      hr₁ hρ₀ hρ₁ hp₁ hq₁ hV δ
    have hnn : 0 ≤ (1 - stabilizationEff ρ p q δ) * (r₀ + r₁ - 1) * (V 1 - V 0) :=
      mul_nonneg (mul_nonneg heta (sub_nonneg.mpr hsum)) (sub_nonneg.mpr (hV (Nat.zero_le 1)))
    linarith
  | succ k =>
    rw [bellmanActionVal_succ_sub_self r₀ r₁ ρ p q lam₁ lam₂ V (Nat.succ_pos k) δ]
    have hnn : 0 ≤ (1 - stabilizationEff ρ p q δ) * r₁ * (V (k.succ + 2) - V (k.succ + 1)) :=
      mul_nonneg (mul_nonneg heta hr₁) (sub_nonneg.mpr (hV (Nat.le_succ (k.succ + 1))))
    linarith

/-- Every state step increases `bellmanOp V` by at least `1` when `V` is monotone. -/
theorem one_le_bellmanOp_succ_sub_self {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ} (hV : Monotone V) (s : ℕ) :
    1 ≤ bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V (s + 1) - bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s := by
  rcases exists_min_bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V (s + 1) with ⟨δ, hδ⟩
  have h1 := one_le_bellmanActionVal_succ_sub_self (lam₁ := lam₁) (lam₂ := lam₂)
    hr₁ hsum hρ₀ hρ₁ hp₁ hq₁ hV s δ
  have hle := bellmanOp_le_actionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ
  linarith

/-- Preservation of monotonicity under `bellmanOp` (Lemma 1 induction step). -/
theorem monotone_bellmanOp {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (_hr₀ : 0 ≤ r₀) (_hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (_hr₁₁ : r₁ ≤ 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (_hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (_hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ} (hV : Monotone V) :
    Monotone (bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V) := by
  refine monotone_nat_of_le_succ fun s ↦ ?_
  linarith [one_le_bellmanOp_succ_sub_self (lam₁ := lam₁) (lam₂ := lam₂)
    hr₁ hsum hρ₀ hρ₁ hp₁ hq₁ hV s]

/-- Every unnormalized RVI iterate `rawRviIterate ... t` is monotone in the AoSI state `s`. -/
theorem monotone_rawRviIterate {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (t : ℕ) :
    Monotone (rawRviIterate r₀ r₁ ρ p q lam₁ lam₂ t) := by
  induction t with
  | zero => intro _ _ _; simp
  | succ t ih =>
    intro s₁ s₂ hs; rw [rawRviIterate_succ, rawRviIterate_succ]
    exact monotone_bellmanOp hr₀ hr₀₁ hr₁ hr₁₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ ih hs

/-- Every normalized RVI iterate `rviIterate ... t` is monotone in the AoSI state `s`. -/
theorem monotone_rviIterate {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (t : ℕ) :
    Monotone (rviIterate r₀ r₁ ρ p q lam₁ lam₂ t) := by
  induction t with
  | zero => intro _ _ _; simp
  | succ t ih =>
    intro s₁ s₂ hs
    simp only [rviIterate_succ, sub_le_sub_iff_right]
    exact monotone_bellmanOp hr₀ hr₀₁ hr₁ hr₁₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ ih hs

/-- Lemma 1: any pointwise limit `V` of the normalized RVI iterates
`rviIterate ... t` as `t → ∞` is monotone in the AoSI state `s`. -/
theorem monotone_of_tendsto_rvi {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ}
    (hlim : ∀ s : ℕ,
      Filter.Tendsto (fun t ↦ rviIterate r₀ r₁ ρ p q lam₁ lam₂ t s) Filter.atTop (𝓝 (V s))) :
    Monotone V := by
  intro s₁ s₂ hs
  exact le_of_tendsto_of_tendsto (hlim s₁) (hlim s₂)
    (Eventually.of_forall fun t ↦
      monotone_rviIterate hr₀ hr₀₁ hr₁ hr₁₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ t hs)

/-- Any monotone solution to the average-cost Bellman equation grows by at least `1` per step. -/
theorem isBellmanSolution_one_le_succ_sub {r₀ r₁ ρ p q lam₁ lam₂ θ : ℝ}
    (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ} (hV : Monotone V)
    (hsol : IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V) (s : ℕ) :
    1 ≤ V (s + 1) - V s := by
  have h1 := one_le_bellmanOp_succ_sub_self (lam₁ := lam₁) (lam₂ := lam₂)
    hr₁ hsum hρ₀ hρ₁ hp₁ hq₁ hV s
  linarith [hsol s, hsol (s + 1)]

/-- Linear lower bound `(s : ℝ) ≤ V s - V 0` for any monotone Bellman solution. -/
theorem isBellmanSolution_self_le_sub_zero {r₀ r₁ ρ p q lam₁ lam₂ θ : ℝ}
    (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ} (hV : Monotone V)
    (hsol : IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V) (s : ℕ) :
    (s : ℝ) ≤ V s - V 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := isBellmanSolution_one_le_succ_sub hr₁ hsum hρ₀ hρ₁ hp₁ hq₁ hV hsol s
    push_cast; linarith

/-! ### Multi-Threshold Optimality of Bellman Solutions (Theorem 1) -/

/-- Exact Appendix B action-value difference `V¹(s) - V⁰(s)`. -/
theorem bellmanActionVal_one_sub_zero (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0 =
      lam₁ + ρ * p * baseInstabilityProb r₀ r₁ s * (V 0 - V (s + 1)) := by
  rw [bellmanActionVal_one, bellmanActionVal_zero]; ring

/-- Exact Appendix B action-value difference `V²(s) - V⁰(s)`. -/
theorem bellmanActionVal_two_sub_zero (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0 =
      lam₂ + ρ * q * baseInstabilityProb r₀ r₁ s * (V 0 - V (s + 1)) := by
  rw [bellmanActionVal_two, bellmanActionVal_zero]; ring

/-- Exact Appendix B action-value difference `V²(s) - V¹(s)`. -/
theorem bellmanActionVal_two_sub_one (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 =
      (lam₂ - lam₁) + ρ * (q - p) * baseInstabilityProb r₀ r₁ s * (V 0 - V (s + 1)) := by
  rw [bellmanActionVal_two, bellmanActionVal_one]; ring

private lemma antitone_baseInstabilityProb_mul_sub {r₀ r₁ : ℝ}
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    {V : ℕ → ℝ} (hV : Monotone V) :
    Antitone (fun s : ℕ ↦ baseInstabilityProb r₀ r₁ s * (V 0 - V (s + 1))) := by
  intro s₁ s₂ hs
  have hr_nn : 0 ≤ baseInstabilityProb r₀ r₁ s₁ := baseInstabilityProb_nonneg hr₀₁ hr₁ s₁
  have hr_le : baseInstabilityProb r₀ r₁ s₁ ≤ baseInstabilityProb r₀ r₁ s₂ :=
    monotone_baseInstabilityProb hsum hs
  have hv_nn : 0 ≤ V (s₁ + 1) - V 0 := sub_nonneg.mpr (hV (Nat.zero_le _))
  have hv_le : V (s₁ + 1) - V 0 ≤ V (s₂ + 1) - V 0 :=
    sub_le_sub_right (hV (Nat.add_le_add_right hs 1)) _
  linarith [mul_le_mul hr_le hv_le hv_nn (hr_nn.trans hr_le)]

/-- Antitonicity of `V¹(s) - V⁰(s)` in `s` when `V` is monotone (Appendix B). -/
theorem antitone_bellmanActionVal_one_sub_zero {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ : 0 ≤ ρ) (hp : 0 ≤ p) {V : ℕ → ℝ} (hV : Monotone V) :
    Antitone (fun s ↦
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0) := by
  intro s₁ s₂ hs
  simp only [bellmanActionVal_one_sub_zero, add_le_add_iff_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (antitone_baseInstabilityProb_mul_sub hr₀₁ hr₁ hsum hV hs) hp) hρ

/-- Antitonicity of `V²(s) - V⁰(s)` in `s` when `V` is monotone (Appendix B). -/
theorem antitone_bellmanActionVal_two_sub_zero {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ : 0 ≤ ρ) (hq : 0 ≤ q) {V : ℕ → ℝ} (hV : Monotone V) :
    Antitone (fun s ↦
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0) := by
  intro s₁ s₂ hs
  simp only [bellmanActionVal_two_sub_zero, add_le_add_iff_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (antitone_baseInstabilityProb_mul_sub hr₀₁ hr₁ hsum hV hs) hq) hρ

/-- Antitonicity of `V²(s) - V¹(s)` in `s` when `V` is monotone and `p ≤ q` (Appendix B). -/
theorem antitone_bellmanActionVal_two_sub_one {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ : 0 ≤ ρ) (hpq : p ≤ q) {V : ℕ → ℝ} (hV : Monotone V) :
    Antitone (fun s ↦
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1) := by
  intro s₁ s₂ hs
  simp only [bellmanActionVal_two_sub_one, add_le_add_iff_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (antitone_baseInstabilityProb_mul_sub hr₀₁ hr₁ hsum hV hs)
      (sub_nonneg.mpr hpq)) hρ

private noncomputable def antitoneCrossingThresh (d : ℕ → ℝ) : ENat := by
  classical
  exact if h : ∃ s : ℕ, d s ≤ 0 then (Nat.find h : ENat) else ⊤

private lemma lt_antitoneCrossingThresh_iff {d : ℕ → ℝ} (hd : Antitone d) (s : ℕ) :
    (s : ENat) < antitoneCrossingThresh d ↔ 0 < d s := by
  classical
  unfold antitoneCrossingThresh
  split_ifs with h
  · rw [Nat.cast_lt]
    refine ⟨fun hs ↦ lt_of_not_ge (Nat.find_min h hs), fun hds ↦ ?_⟩
    by_contra hle; push Not at hle
    exact not_le_of_gt hds ((hd hle).trans (Nat.find_spec h))
  · push Not at h; simp [h s]

private lemma antitoneCrossingThresh_le_iff {d : ℕ → ℝ} (hd : Antitone d) (s : ℕ) :
    antitoneCrossingThresh d ≤ (s : ENat) ↔ d s ≤ 0 := by
  rw [← not_lt, lt_antitoneCrossingThresh_iff hd, not_lt]

private lemma enatThresholds_optimal {r₀ r₁ ρ p q lam₁ lam₂ : ℝ} {V : ℕ → ℝ}
    {d₁₀ d₂₀ d₂₁ : ℕ → ℝ}
    (hd₁₀_def : ∀ s, d₁₀ s =
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0)
    (hd₂₀_def : ∀ s, d₂₀ s =
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0)
    (hd₂₁_def : ∀ s, d₂₁ s =
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 -
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1)
    (hd₁₀ : Antitone d₁₀) (hd₂₀ : Antitone d₂₀) (hd₂₁ : Antitone d₂₁) (s : ℕ) :
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s
        (enatMultiThresholdPolicy
          (min (antitoneCrossingThresh d₁₀) (antitoneCrossingThresh d₂₀))
          (max (antitoneCrossingThresh d₂₁)
            (min (antitoneCrossingThresh d₁₀) (antitoneCrossingThresh d₂₀))) s) =
      bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s := by
  set s₁ : ENat := antitoneCrossingThresh d₁₀
  set s₂ : ENat := antitoneCrossingThresh d₂₀
  set s₃ : ENat := antitoneCrossingThresh d₂₁
  set n₁ : ENat := min s₁ s₂
  set n₂ : ENat := max s₃ n₁
  by_cases hlt₁ : (s : ENat) < n₁
  · rw [enatMultiThresholdPolicy_of_lt n₁ n₂ hlt₁]
    have hs₁ := (lt_antitoneCrossingThresh_iff hd₁₀ s).mp (lt_of_lt_of_le hlt₁ (min_le_left _ _))
    have hs₂ := (lt_antitoneCrossingThresh_iff hd₂₀ s).mp (lt_of_lt_of_le hlt₁ (min_le_right _ _))
    rw [hd₁₀_def] at hs₁; rw [hd₂₀_def] at hs₂
    refine le_antisymm ?_ (bellmanOp_le_actionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0)
    rw [le_bellmanOp_iff]; intro δ; fin_cases δ
    · exact le_rfl
    · simp; linarith
    · simp; linarith
  · have hge₁ : n₁ ≤ (s : ENat) := not_lt.mp hlt₁
    have hnot_both :
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 ≤
          bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0 ∨
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 ≤
          bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0 := by
      rcases min_le_iff.mp hge₁ with h | h
      · left; have hle := (antitoneCrossingThresh_le_iff hd₁₀ s).mp h
        rw [hd₁₀_def] at hle; linarith
      · right; have hle := (antitoneCrossingThresh_le_iff hd₂₀ s).mp h
        rw [hd₂₀_def] at hle; linarith
    by_cases hlt₂ : (s : ENat) < n₂
    · rw [enatMultiThresholdPolicy_of_ge_of_lt n₁ n₂ hge₁ hlt₂]
      have hs₃_lt : (s : ENat) < s₃ := by
        rcases lt_max_iff.mp hlt₂ with h | h; exacts [h, absurd h hlt₁]
      have hs₃ := (lt_antitoneCrossingThresh_iff hd₂₁ s).mp hs₃_lt
      rw [hd₂₁_def] at hs₃
      have hv₁₂ : bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 ≤
          bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 := by linarith
      have hv₁₀ : bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 ≤
          bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0 := by
        rcases hnot_both with h | h; exacts [h, hv₁₂.trans h]
      refine le_antisymm ?_ (bellmanOp_le_actionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1)
      rw [le_bellmanOp_iff]; intro δ; fin_cases δ
      · exact hv₁₀
      · exact le_rfl
      · exact hv₁₂
    · have hge₂ : n₂ ≤ (s : ENat) := not_lt.mp hlt₂
      rw [enatMultiThresholdPolicy_of_ge n₁ n₂ (le_max_right _ _) hge₂]
      have hs₃ := (antitoneCrossingThresh_le_iff hd₂₁ s).mp ((le_max_left _ _).trans hge₂)
      rw [hd₂₁_def] at hs₃
      have hv₂₁ : bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 ≤
          bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 := by linarith
      have hv₂₀ : bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 ≤
          bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0 := by
        rcases hnot_both with h | h; exacts [hv₂₁.trans h, h]
      refine le_antisymm ?_ (bellmanOp_le_actionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2)
      rw [le_bellmanOp_iff]; intro δ; fin_cases δ
      · exact hv₂₀
      · exact hv₂₁
      · exact le_rfl

/-- Theorem 1 (extended thresholds): for any monotone function
`V : ℕ → ℝ`, there exist `n₁ ≤ n₂` in `ENat` such that `enatMultiThresholdPolicy n₁ n₂` attains
`bellmanOp ... V s` at every AoSI state `s : ℕ`. -/
theorem bellman_optimal_enatMultiThresholdPolicy {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hpq : p ≤ q) {V : ℕ → ℝ} (hV : Monotone V) :
    ∃ n₁ n₂ : ENat, n₁ ≤ n₂ ∧
      ∀ s : ℕ,
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s (enatMultiThresholdPolicy n₁ n₂ s) =
          bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s := by
  let d₁₀ : ℕ → ℝ := fun s ↦
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 - bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0
  let d₂₀ : ℕ → ℝ := fun s ↦
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 - bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0
  let d₂₁ : ℕ → ℝ := fun s ↦
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 - bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1
  refine ⟨min (antitoneCrossingThresh d₁₀) (antitoneCrossingThresh d₂₀),
    max (antitoneCrossingThresh d₂₁)
      (min (antitoneCrossingThresh d₁₀) (antitoneCrossingThresh d₂₀)),
    le_max_right _ _,
    enatThresholds_optimal (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (antitone_bellmanActionVal_one_sub_zero hr₀₁ hr₁ hsum hρ hp hV)
      (antitone_bellmanActionVal_two_sub_zero hr₀₁ hr₁ hsum hρ (hp.trans hpq) hV)
      (antitone_bellmanActionVal_two_sub_one hr₀₁ hr₁ hsum hρ hpq hV)⟩

/-- Theorem 1 (finite thresholds): under `0 < r₁`, `0 < ρ`,
`0 ≤ p < q`, and coercivity `∀ M, ∃ s, M ≤ V (s + 1) - V 0`, there exist finite thresholds
`n₁ n₂ : ℕ` with `n₁ ≤ n₂` such that `multiThresholdPolicy n₁ n₂` is Bellman-optimal. -/
theorem bellman_optimal_multiThresholdPolicy {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 < r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ : 0 < ρ) (hp : 0 ≤ p) (hpq : p < q)
    {V : ℕ → ℝ} (hV : Monotone V)
    (hcoerc : ∀ M : ℝ, ∃ s : ℕ, M ≤ V (s + 1) - V 0) :
    ∃ n₁ n₂ : ℕ, n₁ ≤ n₂ ∧
      ∀ s : ℕ,
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s (multiThresholdPolicy n₁ n₂ s) =
          bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s := by
  let d₁₀ : ℕ → ℝ := fun s ↦
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1 - bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0
  let d₂₀ : ℕ → ℝ := fun s ↦
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 - bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 0
  let d₂₁ : ℕ → ℝ := fun s ↦
    bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 2 - bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s 1
  have hd₁₀ := antitone_bellmanActionVal_one_sub_zero
    (q := q) (lam₁ := lam₁) (lam₂ := lam₂) hr₀₁ hr₁.le hsum hρ.le hp hV
  have hd₂₀ := antitone_bellmanActionVal_two_sub_zero
    (p := p) (lam₁ := lam₁) (lam₂ := lam₂) hr₀₁ hr₁.le hsum hρ.le (hp.trans hpq.le) hV
  have hd₂₁ := antitone_bellmanActionVal_two_sub_one
    (lam₁ := lam₁) (lam₂ := lam₂) hr₀₁ hr₁.le hsum hρ.le hpq.le hV
  have hqp_pos : 0 < ρ * (q - p) * r₁ := mul_pos (mul_pos hρ (sub_pos.mpr hpq)) hr₁
  rcases hcoerc ((max lam₂ (lam₂ - lam₁)) / (ρ * (q - p) * r₁) + 1) with ⟨s₀, hs₀⟩
  let s_big : ℕ := s₀ + 1
  have hV_big : (max lam₂ (lam₂ - lam₁)) / (ρ * (q - p) * r₁) + 1 ≤ V (s_big + 1) - V 0 :=
    hs₀.trans (sub_le_sub_right (hV (Nat.le_succ _)) _)
  have hprod_big : max lam₂ (lam₂ - lam₁) ≤ ρ * (q - p) * r₁ * (V (s_big + 1) - V 0) := by
    have hmul := mul_le_mul_of_nonneg_left hV_big hqp_pos.le
    have hdiv : ρ * (q - p) * r₁ *
        ((max lam₂ (lam₂ - lam₁)) / (ρ * (q - p) * r₁) + 1) =
        max lam₂ (lam₂ - lam₁) + ρ * (q - p) * r₁ := by field_simp [hqp_pos.ne']
    linarith
  have hd₂₁_big : d₂₁ s_big ≤ 0 := by
    dsimp only [d₂₁]; rw [bellmanActionVal_two_sub_one, baseInstabilityProb_succ]
    linarith [le_max_right lam₂ (lam₂ - lam₁)]
  have hd₂₀_big : d₂₀ s_big ≤ 0 := by
    dsimp only [d₂₀]; rw [bellmanActionVal_two_sub_zero, baseInstabilityProb_succ]
    have hq_ge : ρ * (q - p) * r₁ * (V (s_big + 1) - V 0) ≤
        ρ * q * r₁ * (V (s_big + 1) - V 0) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hρ.le, hr₁.le, hp])
        (sub_nonneg.mpr (hV (Nat.zero_le _)))
    linarith [le_max_left lam₂ (lam₂ - lam₁)]
  have hs₂_fin : antitoneCrossingThresh d₂₀ ≤ (s_big : ENat) :=
    (antitoneCrossingThresh_le_iff hd₂₀ s_big).mpr hd₂₀_big
  have hs₃_fin : antitoneCrossingThresh d₂₁ ≤ (s_big : ENat) :=
    (antitoneCrossingThresh_le_iff hd₂₁ s_big).mpr hd₂₁_big
  let n₁ : ENat := min (antitoneCrossingThresh d₁₀) (antitoneCrossingThresh d₂₀)
  let n₂ : ENat := max (antitoneCrossingThresh d₂₁) n₁
  have hn₁_ne : n₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top s_big) ((min_le_right _ _).trans hs₂_fin)
  have hn₂_ne : n₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top s_big)
      (max_le hs₃_fin ((min_le_right _ _).trans hs₂_fin))
  refine ⟨n₁.toNat, n₂.toNat, ENat.toNat_le_toNat (le_max_right _ _) hn₂_ne, fun s ↦ ?_⟩
  rw [← enatMultiThresholdPolicy_coe, ENat.natCast_toNat hn₁_ne, ENat.natCast_toNat hn₂_ne]
  exact enatThresholds_optimal (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hd₁₀ hd₂₀ hd₂₁ s

/-- Theorem 1 specialized to any monotone Bellman solution `V`. -/
theorem bellmanSolution_optimal_multiThresholdPolicy {r₀ r₁ ρ p q lam₁ lam₂ θ : ℝ}
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 < r₁) (hsum : 1 ≤ r₀ + r₁)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hp : 0 ≤ p) (hpq : p < q) (hq₁ : q ≤ 1)
    {V : ℕ → ℝ} (hV : Monotone V)
    (hsol : IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V) :
    ∃ n₁ n₂ : ℕ, n₁ ≤ n₂ ∧
      ∀ s : ℕ,
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s (multiThresholdPolicy n₁ n₂ s) =
          bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s := by
  refine bellman_optimal_multiThresholdPolicy hr₀₁ hr₁ hsum hρ hp hpq hV fun M ↦ ?_
  rcases exists_nat_ge M with ⟨s, hs⟩
  have hlin := isBellmanSolution_self_le_sub_zero hr₁.le hsum hρ.le hρ₁ (hpq.le.trans hq₁) hq₁
    hV hsol (s + 1)
  push_cast at hlin; exact ⟨s, by linarith⟩

end Papers.arxiv_2501_13226
