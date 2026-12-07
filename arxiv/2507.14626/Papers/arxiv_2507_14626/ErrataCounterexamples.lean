module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2507_14626.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2507.14626`

Formalizes explicit counterexamples on genuine carriers for the statement discrepancies in
`arXiv:2507.14626`:

1. **Post-Proposition 4.2 and 4.3 examples**: the examples `f(x) = c x` and `f(x) = c'(1 - x)` are
   swapped between `(C1)` and `(C2)` and omit `c, c' ≤ 1`, while `f(x) = c'' exp(x)` omits
   `c'' ≤ exp(-1)`.
2. **Proposition 4.3**: the stated index range `j ∈ [k] ∪ {0}` evaluates
   `f` at `(j + 2) / k > 1` for `j ∈ {k - 1, k}` and fails to imply strict convexity or strict
   concavity of `H`.
3. **Theorems 4.5 and 4.11**: having a unique fixed
   point `xStar ∈ [-1, 1]` implies only `H'(xStar) ≤ 1` (`τ ≥ 0`), not `H'(xStar) < 1` (`τ > 0`).
4. **Criteria `\eqref{series_convergence_criterion_5}`–`\eqref{series_convergence_criterion_7}`**:
   pulling `(i + 1)^{2κ}` outside the inner sum produces a double sum whose second condition
   diverges for all `τ > 0` and all schedules `k(n)` with `1 ≤ k(1)`.
5. **Theorem 5.7 (`\label{thm:approx_F_{n}_k(n)_grows}`, `\eqref{general_linear_operator}`)**:
   omitting `L(e_0) = e_0` admits the positive linear operator `L = 0` on `C([0, 1], ℝ)`, for
   which `f = 1` gives `LHS = 1` and `RHS = 0`.
6. **Off-grid bound for `F_n` (`\eqref{F_{n}_defn}`)**: at non-lattice points `x ∈ [-1, 1]`,
   generalized binomial weights can be negative, so `F_n(x)` can exceed `1`.

## Main declarations

* `Papers.arxiv_2507_14626.prop_main_2_k_one_affine_counterexample`: for `k = 1`, `H` is affine
  and neither strictly convex nor strictly concave on `[-1, 1]`.
* `Papers.arxiv_2507_14626.prop_main_2_index_range_counterexample`: for `k = 2` and `p = 3 / 4`,
  an explicit `f` satisfies `(D1)` on `{0, 1, 2}` with strict inequality at `j = 1`, yet `H ≡ 0`.
* `Papers.arxiv_2507_14626.thm_main_2_inflection_fixedPoint_counterexample`: for `k = 3`,
  `p = 5 / 6`, `H(x) = x - x^3 / 3` has unique fixed point `0` yet `τ = 1 - H'(0) = 0`.
* `Papers.arxiv_2507_14626.post_prop_4_2_swapped_examples_counterexample`: witnesses the swapped
  `(C1)`/`(C2)` examples and missing `[0, 1]`-range bounds for `c`, `c'`, and `c''`.
* `Papers.arxiv_2507_14626.series_convergence_criterion_5_to_7_diverges`: proves divergence of
  the literal second conditions in `\eqref{series_convergence_criterion_5}`–
  `\eqref{series_convergence_criterion_7}` for all `τ > 0` and `k 1 ≥ 1`.
* `Papers.arxiv_2507_14626.gonska_tachev_zero_operator_counterexample`: refutes
  `\eqref{general_linear_operator}` for `L = 0` on `C([0, 1], ℝ)` and `f = 1`.
* `Papers.arxiv_2507_14626.hypergeomDrift_off_grid_exceeds_one_counterexample`: witnesses
  `1 < hypergeomDrift 5 4 (99 / 100) f 0` (`= 1617 / 1600`).

## Source correspondence

* `Revision_first_draft.tex`:
  - Post-`\label{prop:main_1}`, post-`\label{prop:main_2}`:
    `post_prop_4_2_swapped_examples_counterexample`.
  - `\label{prop:main_2}`:
    `prop_main_2_k_one_affine_counterexample`, `prop_main_2_index_range_counterexample`.
  - `\label{thm:main_2}`, `\label{thm:main_7}`:
    `thm_main_2_inflection_fixedPoint_counterexample`.
  - `\eqref{series_convergence_criterion_5}`–`\eqref{series_convergence_criterion_7}`:
    `series_convergence_criterion_5_to_7_diverges`.
  - `\label{thm:approx_F_{n}_k(n)_grows}` (`\eqref{general_linear_operator}`):
    `gonska_tachev_zero_operator_counterexample`.
  - `\eqref{F_{n}_defn}`, `\eqref{0th_moment}`:
    `hypergeomDrift_off_grid_exceeds_one_counterexample`.

## Formalization notes

Documents statement discrepancies in `arXiv:2507.14626v2`.
-/

public section

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2507_14626

noncomputable section

/-- For `k = 1`, `driftPoly 1 p f` is affine on `ℝ`, so it is neither strictly convex nor strictly
concave on `[-1, 1]` for any `p` and `f`. -/
theorem prop_main_2_k_one_affine_counterexample (p : ℝ) (f : ℝ → ℝ) :
    ¬ StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly 1 p f) ∧
      ¬ StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly 1 p f) := by
  have hlin : ∀ x : ℝ, driftPoly 1 p f x =
      (reinforcementProb p f 0 + reinforcementProb p f 1 - 1) +
        (reinforcementProb p f 1 - reinforcementProb p f 0) * x := by
    intro x
    rw [driftPoly_def]
    norm_num [Finset.sum_range_succ]
    ring
  have hmid : driftPoly 1 p f 0 = (driftPoly 1 p f (-1) + driftPoly 1 p f 1) / 2 := by
    rw [hlin 0, hlin (-1), hlin 1]; ring
  refine ⟨fun hc ↦ ?_, fun hcc ↦ ?_⟩
  · have hlt := hc.2 (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Icc (-1) 1)
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Icc (-1) 1) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have h0 : (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 = 0 := by norm_num
    rw [h0, hmid] at hlt
    linarith
  · have hgt := hcc.2 (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Icc (-1) 1)
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Icc (-1) 1) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hgt
    have h0 : (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 = 0 := by norm_num
    rw [h0, hmid] at hgt
    linarith

/-- Counterexample to the literal index range `j ∈ [k] ∪ {0}` in Proposition 4.3 (`prop:main_2`):
with `k = 2`, `p = 3 / 4 ∈ (0, 1) \ {1/2}`, and `f(x) = if x ≤ 1 then 1/2 else 2x - 3/2`, we have
`f([0, 1]) ⊆ [0, 1]` and `f((j+2)/2) + f(j/2) ≥ 2 f((j+1)/2)` for all `j ∈ {0, 1, 2}` with strict
inequality at `j = 1`, yet `driftPoly 2 (3/4) f x = 0` for all `x ∈ [-1, 1]`. -/
theorem prop_main_2_index_range_counterexample :
    let p : ℝ := 3 / 4
    let f : ℝ → ℝ := fun x ↦ if x ≤ 1 then 1 / 2 else 2 * x - 3 / 2
    p ∈ Ioo (0 : ℝ) 1 \ {1 / 2} ∧
    (∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) ∧
    (∀ j ∈ Finset.Icc (0 : ℕ) 2,
      2 * f (((j : ℝ) + 1) / 2) ≤ f (((j : ℝ) + 2) / 2) + f ((j : ℝ) / 2)) ∧
    (∃ j ∈ Finset.Icc (0 : ℕ) 2,
      2 * f (((j : ℝ) + 1) / 2) < f (((j : ℝ) + 2) / 2) + f ((j : ℝ) / 2)) ∧
    (∀ x : ℝ, driftPoly 2 p f x = 0) ∧
    ¬ StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly 2 p f) ∧
    ¬ StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly 2 p f) := by
  dsimp only
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    split_ifs <;> constructor <;> linarith [hx.2]
  · intro j hj
    fin_cases hj <;> norm_num
  · refine ⟨(1 : ℕ), by decide, by norm_num⟩
  · intro x
    rw [driftPoly_def]
    norm_num [Finset.sum_range_succ, reinforcementProb_apply]
    ring
  · intro hc
    have hlt := hc.2 (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Icc (-1) 1)
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Icc (-1) 1) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h0 : ∀ x : ℝ, driftPoly 2 (3 / 4)
        (fun x ↦ if x ≤ 1 then 1 / 2 else 2 * x - 3 / 2) x = 0 := by
      intro x; rw [driftPoly_def]; norm_num [Finset.sum_range_succ, reinforcementProb_apply]; ring
    simp only [h0, smul_eq_mul, mul_zero, add_zero, lt_self_iff_false] at hlt
  · intro hcc
    have hgt := hcc.2 (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Icc (-1) 1)
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Icc (-1) 1) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h0 : ∀ x : ℝ, driftPoly 2 (3 / 4)
        (fun x ↦ if x ≤ 1 then 1 / 2 else 2 * x - 3 / 2) x = 0 := by
      intro x; rw [driftPoly_def]; norm_num [Finset.sum_range_succ, reinforcementProb_apply]; ring
    simp only [h0, smul_eq_mul, mul_zero, add_zero, lt_self_iff_false] at hgt

/-- Counterexample showing that unique fixed point `xStar ∈ [-1, 1]` of `H = driftPoly k p f` does
not imply `τ = 1 - H'(xStar) > 0` in Theorems 4.5 (`thm:main_2`) and 4.11 (`thm:main_7`):
for `k = 3`, `p = 5 / 6`, and `f(x) = max 0 (min 1 (3 x - 1))`, we have `H(x) = x - x^3 / 3`,
so `xStar = 0` is the unique fixed point in `[-1, 1]`, yet `deriv H 0 = 1` (`τ = 0`). -/
theorem thm_main_2_inflection_fixedPoint_counterexample :
    let k : ℕ := 3
    let p : ℝ := 5 / 6
    let f : ℝ → ℝ := fun x ↦ max 0 (min 1 (3 * x - 1))
    p ∈ Ioo (0 : ℝ) 1 \ {1 / 2} ∧
    (∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x : ℝ, driftPoly k p f x = x - x ^ 3 / 3) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = 0) ∧
    1 - deriv (driftPoly k p f) 0 = 0 := by
  dsimp only
  have hH : ∀ x : ℝ,
      driftPoly 3 (5 / 6) (fun x ↦ max 0 (min 1 (3 * x - 1))) x = x - x ^ 3 / 3 := by
    intro x
    rw [driftPoly_def]
    norm_num [Finset.sum_range_succ, reinforcementProb_apply]
    ring
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_, hH, ?_, ?_⟩
  · intro x _
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · intro x _
    rw [hH x]
    constructor
    · intro h
      have hprod : x * x ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hx0 | hx2
      · exact hx0
      · nlinarith
    · rintro rfl; ring
  · have heq : driftPoly 3 (5 / 6) (fun x ↦ max 0 (min 1 (3 * x - 1))) =
        fun x : ℝ ↦ x - x ^ 3 / 3 := funext hH
    rw [heq]
    have hd : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3)
        ((Polynomial.X - Polynomial.C ((1 : ℝ) / 3) * Polynomial.X ^ 3).derivative.eval 0) 0 := by
      convert (Polynomial.X - Polynomial.C ((1 : ℝ) / 3) * Polynomial.X ^ 3).hasDerivAt 0 using 1
      ext x
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow]
      ring
    rw [hd.deriv]
    norm_num [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow]

/-- Counterexamples to the swapped post-Proposition 4.2 examples (`f(x) = c x` for `(C1)` and
`f(x) = c'(1 - x)` for `(C2)`), their unguarded upper bounds allowing `f([0, 1]) ⊈ [0, 1]`, and
the missing `c'' ≤ exp(-1)` range condition for the post-Proposition 4.3 exponential example
`f(x) = c'' exp(x)`. -/
theorem post_prop_4_2_swapped_examples_counterexample :
    let k : ℕ := 1
    let p₁ : ℝ := 3 / 4
    let c₁ : ℝ := 1 / 2
    let c₁' : ℝ := 5 / 4
    let p₂ : ℝ := 1 / 4
    let c₂ : ℝ := 1 / 2
    let c₂' : ℝ := 5 / 4
    (p₁ ∈ Ioo (1 / 2 : ℝ) 1 ∧ 0 < c₁ ∧ c₁ < p₁ / (2 * p₁ - 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, c₁ * x ∈ Icc (0 : ℝ) 1) ∧
      ¬ (∀ i ∈ Finset.Icc 1 k,
        c₁ * ((i : ℝ) / k) ≤ c₁ * (((i - 1 : ℕ) : ℝ) / k)) ∧
      0 < c₁' ∧ c₁' < p₁ / (2 * p₁ - 1) ∧ c₁' * 1 ∉ Icc (0 : ℝ) 1) ∧
    (p₂ ∈ Ioo (0 : ℝ) (1 / 2) ∧ 0 < c₂ ∧ c₂ < (1 - p₂) / (1 - 2 * p₂) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, c₂ * (1 - x) ∈ Icc (0 : ℝ) 1) ∧
      ¬ (∀ i ∈ Finset.Icc 1 k,
        c₂ * (1 - ((i - 1 : ℕ) : ℝ) / k) ≤ c₂ * (1 - (i : ℝ) / k)) ∧
      0 < c₂' ∧ c₂' < (1 - p₂) / (1 - 2 * p₂) ∧ c₂' * (1 - 0) ∉ Icc (0 : ℝ) 1) ∧
    (p₂ ∈ Ioo (0 : ℝ) (1 / 2) ∧ 0 < c₂ ∧ c₂ < (1 - p₂) / (1 - 2 * p₂) ∧
      c₂ * Real.exp 1 ∉ Icc (0 : ℝ) 1) := by
  dsimp only
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_,
      by norm_num, by norm_num, ?_⟩,
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_,
      by norm_num, by norm_num, ?_⟩,
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩⟩
  · intro x hx
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    norm_num at h1
  · intro h
    norm_num at h
  · intro x hx
    exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    norm_num at h1
  · intro h
    norm_num at h
  · have hexp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    intro h
    linarith [h.2]

/-- For any `τ > 0` and any `k : ℕ → ℕ` with `1 ≤ k 1`, the literal second conditions in
`\eqref{series_convergence_criterion_5}`–`\eqref{series_convergence_criterion_7}` diverge across
all three regimes `τ < 1/2`, `τ = 1/2`, and `τ > 1/2`. -/
theorem series_convergence_criterion_5_to_7_diverges {τ : ℝ} (hτ : 0 < τ) {k : ℕ → ℕ}
    (hk1 : 1 ≤ k 1) :
    let S : ℕ → ℝ := fun i ↦ ∑ t ∈ Finset.Icc 1 (i - 1), ((t : ℝ) + 1)⁻¹ * (k t : ℝ)⁻¹
    (τ < 1 / 2 → ¬ Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 1) * S i)) ∧
    (τ = 1 / 2 → Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
      ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * S i) atTop atTop) ∧
    (1 / 2 < τ → Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
      ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) + 1) ^ (τ - 1) * S i) atTop atTop) := by
  dsimp only
  let S : ℕ → ℝ := fun i ↦ ∑ t ∈ Finset.Icc 1 (i - 1), ((t : ℝ) + 1)⁻¹ * (k t : ℝ)⁻¹
  let c : ℝ := (2 * (k 1 : ℝ))⁻¹
  have hk1_pos : (0 : ℝ) < (k 1 : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hS_nonneg : ∀ i : ℕ, 0 ≤ S i := fun i ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_ge : ∀ i ≥ 2, c ≤ S i := by
    intro i hi
    have hmem : 1 ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum
      (f := fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹ * (k t : ℝ)⁻¹)
      (fun _ _ ↦ by positivity) hmem
    rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, ← mul_inv] at hle
    simpa [c, mul_comm (k 1 : ℝ) 2] using hle
  refine ⟨fun _ hs ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hs_shift : Summable (fun m : ℕ ↦
        (((m + 2 : ℕ) : ℝ) + 1) ^ (τ - 1) * S (m + 2)) :=
      (summable_nat_add_iff 2).mpr hs
    have hs_inv : Summable (fun m : ℕ ↦ c * (((m + 2 : ℕ) : ℝ) + 1)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hs_shift
      have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : 1 ≤ m + 2 + 1)
      have hpow : (((m + 2 : ℕ) : ℝ) + 1)⁻¹ ≤
          (((m + 2 : ℕ) : ℝ) + 1) ^ (τ - 1) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      have hS := hS_ge (m + 2) (by omega)
      calc c * (((m + 2 : ℕ) : ℝ) + 1)⁻¹
          ≤ (((m + 2 : ℕ) : ℝ) + 1) ^ (τ - 1) * c := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow hc_pos.le
        _ ≤ (((m + 2 : ℕ) : ℝ) + 1) ^ (τ - 1) * S (m + 2) :=
            mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg (by positivity) _)
    have hs_one : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 3 : ℕ) : ℝ)) := by
      have h1 := hs_inv.mul_left c⁻¹
      refine h1.congr fun m ↦ ?_
      have hmul : c⁻¹ * (c * (((m + 2 : ℕ) : ℝ) + 1)⁻¹) =
          (((m + 2 : ℕ) : ℝ) + 1)⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      rw [hmul, one_div]
      push_cast
      ring_nf
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).mp hs_one)
  · have h_low : ∀ n : ℕ, 3 ≤ n → (c / 4) * ((n : ℝ) + 1) ^ (3 / 8 : ℝ) ≤
        (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * S i := by
      intro n hn
      set u : ℝ := (n : ℝ) + 1
      have hu4 : (4 : ℝ) ≤ u := by
        dsimp [u]; exact_mod_cast (by omega : 4 ≤ n + 1)
      have hu_pos : 0 < u := by linarith
      have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
      have hlog_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
        have hq : Real.log (u ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log u :=
          Real.log_rpow hu_pos (1 / 4)
        have h1 : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
        linarith
      have hlog_pow : (1 / 2 : ℝ) * u ^ (-(1 / 8 : ℝ)) ≤
          (Real.log u) ^ (-(1 / 2 : ℝ)) := by
        have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
          norm_num [Real.rpow_neg_one]
        have heq : (1 / 2 : ℝ) * u ^ (-(1 / 8 : ℝ)) =
            (4 * u ^ (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu_pos.le _), h4,
            ← Real.rpow_mul hu_pos.le]
          norm_num
        rw [heq]
        exact Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le (by norm_num)
      have hsum_ge : (c / 2) * u ^ (1 / 2 : ℝ) ≤
          ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * S i := by
        have hsub : Finset.Icc (2 : ℕ) n ⊆ Finset.Icc (1 : ℕ) n :=
          Finset.Icc_subset_Icc_left (by omega)
        have h1 : ∑ i ∈ Finset.Icc (2 : ℕ) n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * S i ≤
            ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * S i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (hS_nonneg i)
        have h2 : ∑ _i ∈ Finset.Icc (2 : ℕ) n, (c * u ^ (-(1 / 2 : ℝ))) ≤
            ∑ i ∈ Finset.Icc (2 : ℕ) n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * S i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
          have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
          have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          have hpow : u ^ (-(1 / 2 : ℝ)) ≤ ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hi_pos
              (by dsimp [u]; exact_mod_cast (by omega : i + 1 ≤ n + 1)) (by norm_num)
          calc c * u ^ (-(1 / 2 : ℝ))
              ≤ c * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow hc_pos.le
            _ = ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * c := by ring
            _ ≤ ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * S i :=
                mul_le_mul_of_nonneg_left (hS_ge i hi2) (Real.rpow_nonneg (by positivity) _)
        have hcard : u / 2 ≤ ((Finset.Icc (2 : ℕ) n).card : ℝ) := by
          rw [Nat.card_Icc]
          have hnat : n + 1 ≤ 2 * (n + 1 - 2) := by omega
          have hreal : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          have hu_cast : ((n + 1 : ℕ) : ℝ) = u := by dsimp [u]; push_cast; ring
          linarith
        have hconst : ∑ _i ∈ Finset.Icc (2 : ℕ) n, (c * u ^ (-(1 / 2 : ℝ))) =
            ((Finset.Icc (2 : ℕ) n).card : ℝ) * (c * u ^ (-(1 / 2 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have hmul_c : (c / 2) * u ^ (1 / 2 : ℝ) = (u / 2) * (c * u ^ (-(1 / 2 : ℝ))) := by
          have hu1 : u ^ (1 / 2 : ℝ) = u * u ^ (-(1 / 2 : ℝ)) := by
            conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by norm_num,
              Real.rpow_add hu_pos, Real.rpow_one]
          rw [hu1]; ring
        have h3 : (u / 2) * (c * u ^ (-(1 / 2 : ℝ))) ≤
            ((Finset.Icc (2 : ℕ) n).card : ℝ) * (c * u ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg hc_pos.le (Real.rpow_nonneg hu_pos.le _))
        linarith
      have hcomb : ((1 / 2 : ℝ) * u ^ (-(1 / 8 : ℝ))) * ((c / 2) * u ^ (1 / 2 : ℝ)) =
          (c / 4) * u ^ (3 / 8 : ℝ) := by
        have hpow : u ^ (-(1 / 8 : ℝ)) * u ^ (1 / 2 : ℝ) = u ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_add hu_pos]; norm_num
        calc ((1 / 2 : ℝ) * u ^ (-(1 / 8 : ℝ))) * ((c / 2) * u ^ (1 / 2 : ℝ))
            = (c / 4) * (u ^ (-(1 / 8 : ℝ)) * u ^ (1 / 2 : ℝ)) := by ring
          _ = (c / 4) * u ^ (3 / 8 : ℝ) := by rw [hpow]
      have hmul := mul_le_mul hlog_pow hsum_ge
        (mul_nonneg (by positivity) (Real.rpow_nonneg hu_pos.le _))
        (Real.rpow_nonneg hlog_pos.le _)
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ (c / 4) * ((n : ℝ) + 1) ^ (3 / 8 : ℝ)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact (tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop 3 |>.mono h_low) hlim
  · let d : ℝ := min 1 ((2 : ℝ) ^ (1 - τ))
    have hd_pos : 0 < d := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
    have h_low : ∀ n : ℕ, 4 ≤ n → (c * d / 4) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤
        ((n : ℝ) + 1) ^ (1 / 2 - τ) *
          ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) + 1) ^ (τ - 1) * S i := by
      intro n hn
      set u : ℝ := (n : ℝ) + 1
      have hu_pos : 0 < u := by dsimp [u]; positivity
      have hsub : Finset.Icc (n / 2 + 1) n ⊆ Finset.Icc (1 : ℕ) n :=
        Finset.Icc_subset_Icc_left (by omega)
      have h1 : ∑ i ∈ Finset.Icc (n / 2 + 1) n, ((i : ℝ) + 1) ^ (τ - 1) * S i ≤
          ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) + 1) ^ (τ - 1) * S i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (hS_nonneg i)
      have h2 : ∑ _i ∈ Finset.Icc (n / 2 + 1) n, (c * d * u ^ (τ - 1)) ≤
          ∑ i ∈ Finset.Icc (n / 2 + 1) n, ((i : ℝ) + 1) ^ (τ - 1) * S i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lo : n / 2 + 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi_hi : i ≤ n := (Finset.mem_Icc.mp hi).2
        have hi2 : 2 ≤ i := by omega
        have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hpow_ge : d * u ^ (τ - 1) ≤ ((i : ℝ) + 1) ^ (τ - 1) := by
          rcases le_or_gt τ 1 with hτ1 | hτ1
          · have hle : u ^ (τ - 1) ≤ ((i : ℝ) + 1) ^ (τ - 1) :=
              Real.rpow_le_rpow_of_nonpos hi_pos
                (by dsimp [u]; exact_mod_cast (by omega : i + 1 ≤ n + 1)) (by linarith)
            have hd1 : d ≤ 1 := min_le_left _ _
            calc d * u ^ (τ - 1) ≤ 1 * u ^ (τ - 1) :=
                  mul_le_mul_of_nonneg_right hd1 (Real.rpow_nonneg hu_pos.le _)
              _ = u ^ (τ - 1) := one_mul _
              _ ≤ ((i : ℝ) + 1) ^ (τ - 1) := hle
          · have hhalf_nat : n + 1 ≤ 2 * (i + 1) := by omega
            have hhalf : u / 2 ≤ (i : ℝ) + 1 := by
              dsimp [u]
              have hr : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hhalf_nat
              push_cast at hr
              linarith
            have hle : (u / 2) ^ (τ - 1) ≤ ((i : ℝ) + 1) ^ (τ - 1) :=
              Real.rpow_le_rpow (by positivity) hhalf (by linarith)
            have hdiv : (u / 2) ^ (τ - 1) = (2 : ℝ) ^ (1 - τ) * u ^ (τ - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hu_pos.le (by positivity),
                ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]
              ring_nf
            have hd2 : d ≤ (2 : ℝ) ^ (1 - τ) := min_le_right _ _
            calc d * u ^ (τ - 1) ≤ (2 : ℝ) ^ (1 - τ) * u ^ (τ - 1) :=
                  mul_le_mul_of_nonneg_right hd2 (Real.rpow_nonneg hu_pos.le _)
              _ = (u / 2) ^ (τ - 1) := hdiv.symm
              _ ≤ ((i : ℝ) + 1) ^ (τ - 1) := hle
        calc c * d * u ^ (τ - 1) = c * (d * u ^ (τ - 1)) := by ring
          _ ≤ c * ((i : ℝ) + 1) ^ (τ - 1) :=
              mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
          _ = ((i : ℝ) + 1) ^ (τ - 1) * c := by ring
          _ ≤ ((i : ℝ) + 1) ^ (τ - 1) * S i :=
              mul_le_mul_of_nonneg_left (hS_ge i hi2) (Real.rpow_nonneg (by positivity) _)
      have hcard : u / 4 ≤ ((Finset.Icc (n / 2 + 1) n).card : ℝ) := by
        rw [Nat.card_Icc]
        have hnat : n + 1 ≤ 4 * (n + 1 - (n / 2 + 1)) := by omega
        have hreal : ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 - (n / 2 + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hu_cast : ((n + 1 : ℕ) : ℝ) = u := by dsimp [u]; push_cast; ring
        linarith
      have hconst : ∑ _i ∈ Finset.Icc (n / 2 + 1) n, (c * d * u ^ (τ - 1)) =
          ((Finset.Icc (n / 2 + 1) n).card : ℝ) * (c * d * u ^ (τ - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : (u / 4) * (c * d * u ^ (τ - 1)) ≤
          ((Finset.Icc (n / 2 + 1) n).card : ℝ) * (c * d * u ^ (τ - 1)) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg hc_pos.le hd_pos.le) (Real.rpow_nonneg hu_pos.le _))
      have hsum_ge : (u / 4) * (c * d * u ^ (τ - 1)) ≤
          ∑ i ∈ Finset.Icc (1 : ℕ) n, ((i : ℝ) + 1) ^ (τ - 1) * S i := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (Real.rpow_nonneg hu_pos.le (1 / 2 - τ))
      have hcomb : u ^ (1 / 2 - τ) * ((u / 4) * (c * d * u ^ (τ - 1))) =
          (c * d / 4) * u ^ (1 / 2 : ℝ) := by
        have hpow : u ^ (1 / 2 - τ) * (u * u ^ (τ - 1)) = u ^ (1 / 2 : ℝ) := by
          have huτ : u * u ^ (τ - 1) = u ^ τ := by
            conv_rhs => rw [show τ = 1 + (τ - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
          rw [huτ, ← Real.rpow_add hu_pos]
          ring_nf
        calc u ^ (1 / 2 - τ) * ((u / 4) * (c * d * u ^ (τ - 1)))
            = (c * d / 4) * (u ^ (1 / 2 - τ) * (u * u ^ (τ - 1))) := by ring
          _ = (c * d / 4) * u ^ (1 / 2 : ℝ) := by rw [hpow]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ (c * d / 4) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact (tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop 4 |>.mono h_low) hlim

/-- Counterexample to the literal inequality `\eqref{general_linear_operator}` (Theorem 5.7) when
the unitality condition `L(e_0) = e_0` is omitted: the zero linear operator `L = 0` on
`C([0, 1], ℝ)` is positive, yet for `f = 1` (`f'' = 0`), the left-hand side of
`\eqref{general_linear_operator}` equals `1` while the right-hand side equals `0` for every
`x ∈ [0, 1]`. -/
theorem gonska_tachev_zero_operator_counterexample :
    let L : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) 1, ℝ) := 0
    let e₁ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩
    let f₀ : ℝ → ℝ := fun _ ↦ 1
    let f : C(Icc (0 : ℝ) 1, ℝ) := 1
    (∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ x, 0 ≤ φ x) → ∀ x, 0 ≤ L φ x) ∧
    ContDiff ℝ 2 f₀ ∧ (∀ x : ℝ, deriv (deriv f₀) x = 0) ∧
    ∀ (x : Icc (0 : ℝ) 1) (ωTilde : (ℝ → ℝ) → ℝ → ℝ),
      let lhs := |L f x - f x -
        (1 / 2 : ℝ) * deriv (deriv f₀) (x : ℝ) *
          L ((e₁ - ContinuousMap.const _ (x : ℝ)) ^ 2) x|
      let rhs := (1 / 2 : ℝ) * L ((e₁ - ContinuousMap.const _ (x : ℝ)) ^ 2) x *
        ωTilde (deriv (deriv f₀)) ((1 / 3 : ℝ) * Real.sqrt
          (L ((e₁ - ContinuousMap.const _ (x : ℝ)) ^ 4) x /
            L ((e₁ - ContinuousMap.const _ (x : ℝ)) ^ 2) x))
      lhs = 1 ∧ rhs = 0 ∧ ¬ (lhs ≤ rhs) := by
  dsimp only
  refine ⟨fun _ _ _ ↦ le_rfl, contDiff_const, fun x ↦ by simp, fun x ωTilde ↦ ?_⟩
  simp

private lemma ring_choose_succ_real (r : ℝ) (i : ℕ) :
    Ring.choose r (i + 1) = Ring.choose r i * (r - i) / ((i : ℝ) + 1) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ i)
  have hsub : i.succ - i = 1 := by omega
  rw [Nat.choose_succ_self_right, hsub, Ring.choose_one_right, nsmul_eq_mul] at h
  have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hi1]
  push_cast at h ⊢
  linarith

/-- Counterexample showing that `hypergeomDrift n k p f x` (`\eqref{F_{n}_defn}`) can exceed `1`
at off-grid points `x ∈ [-1, 1]` because generalized binomial weights may be negative: for
`n = 5`, `k = 4`, `p = 99 / 100`, and `f(x) = if x = 0 ∨ x = 1 then 0 else 1`, we have
`hypergeomDrift 5 4 (99 / 100) f 0 = 1617 / 1600 > 1`. -/
theorem hypergeomDrift_off_grid_exceeds_one_counterexample :
    let n : ℕ := 5
    let k : ℕ := 4
    let p : ℝ := 99 / 100
    let f : ℝ → ℝ := fun x ↦ if x = 0 ∨ x = 1 then 0 else 1
    1 ≤ k ∧ k < n ∧ p ∈ Ioo (0 : ℝ) 1 \ {1 / 2} ∧
    (∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) ∧
    (0 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
    hypergeomDrift n k p f 0 = 1617 / 1600 ∧
    1 < hypergeomDrift n k p f 0 := by
  dsimp only
  have hval : hypergeomDrift 5 4 (99 / 100)
      (fun x ↦ if x = 0 ∨ x = 1 then 0 else 1) 0 = 1617 / 1600 := by
    rw [hypergeomDrift_def]
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.sub_zero, Nat.reduceSub, reinforcementProb_apply, Ring.choose_zero_right,
      ring_choose_succ_real]
    norm_num
  refine ⟨by omega, by omega, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_, ?_, hval, ?_⟩
  · intro x _
    split_ifs <;> norm_num
  · norm_num
  · linarith

end

end Papers.arxiv_2507_14626
