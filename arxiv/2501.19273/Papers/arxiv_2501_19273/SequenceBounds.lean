module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Model
   Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation",
   arXiv:2501.19273v4, https://arxiv.org/abs/2501.19273v4, DOI:
   https://doi.org/10.1109/tit.2025.3649611. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sequence and Power-Sum Bounds for Self-Consuming Distribution Estimation

Real-analytic sequence inequalities, telescopic quadratic prefix bounds, finite power-sum bounds,
and polynomial sample-schedule validity theorems (proved under standard Lean axioms) for
multi-stage self-consuming distribution estimation
(`self-consumption_final_arxiv.tex`, `arXiv:2501.19273v4`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_19273`:

* `recursiveSqrtConst`, `recursiveSqrtConst_def`: explicit constant
  $1 + \sqrt{1 + \sup_{s \ge 1} a_s / \sum_{i < s} a_i}$ governing weighted inverse square-root
  prefix sums.
* `bddAbove_range_div_prefix_sum`, `one_le_recursiveSqrtConst`, `recursiveSqrtConst_le`:
  boundedness of the ratio range and two-sided bounds
  $1 \le \mathrm{recursiveSqrtConst}(a) \le 1 + \sqrt{1 + M}$ under $a_s \le M \sum_{i < s} a_i$.
* `sum_div_sqrt_prefix_le`, `sum_div_sqrt_prefix_le_of_nonneg`: recursive square-root prefix-sum
  bound $\sum_{i=1}^t a_i / \sqrt{\sum_{j < i} a_j} \le \mathrm{recursiveSqrtConst}(a)
  \sqrt{\sum_{i=0}^t a_i}$ with and without $0 < a_0$.
* `sum_sq_weight_le_mul_sqrt_sum`: constructive telescopic bound
  $\sum_{i=0}^t n_i \alpha_i^2 \le \sqrt{n_0 \alpha_0 + C(2 + M_1)}
  \sqrt{\sum_{i=0}^t n_i \alpha_i}$ for antitone $[0, 1]$-valued mixing schedules $\alpha$
  satisfying $\alpha_s \sum_{i < s} n_i \alpha_i^2 \le C$ and
  $n_s \alpha_s \le M_1 \sum_{i < s} n_i \alpha_i$.
* `pos_initial_of_tendsto_of_prefix_bound`, `sum_range_pos_of_tendsto_of_prefix_bound`: strict
  positivity of $a_0$ and all nonempty prefix sums $\sum_{i < s} a_i$ ($s \ge 1$) for a nonnegative
  sequence with linear prefix growth bound whose cumulative sums diverge to $+\infty$.
* `rpow_sum_lower_bound_of_nonneg`, `rpow_sum_lower_bound`: sharp finite power-sum lower bounds on
  $\sum_{i=0}^t (i + 1)^p$ for $p \ge 0$ and $-1 < p$.
* `rpow_Icc_sum_upper_bound_of_nonpos`, `rpow_sub_one_Icc_sum_upper_bound`, `rpow_sum_upper_bound`:
  sharp finite power-sum upper bounds on $\sum_{i=1}^t i^p$, $\sum_{i=1}^t i^{p - 1}$, and
  $\sum_{i=0}^t (i + 1)^p$.
* `rpow_le_sum_rpow_sub`, `exact_schedule_valid_of_beta_le_one`,
  `rounded_schedule_valid_of_beta_le_one`, `not_exact_schedule_valid_of_beta_gt_one`:
  polynomial-schedule inequality $(i + 1)^\beta \le \sum_{j=0}^i (j + 1)^{\beta - \gamma}$ for
  $\beta, \gamma \le 1$, the resulting stagewise validity inequality
  $n_i \alpha_i \le \sum_{j=0}^i n_j \alpha_j^2$ for exact and integer-rounded polynomial schedules,
  and the sharpness disproof for $\beta > 1$.

## Source correspondence

Anchored to `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`):

* Lemma 12 (lines 613–621, 738–752): `recursiveSqrtConst`,
  `recursiveSqrtConst_def`, `bddAbove_range_div_prefix_sum`, `one_le_recursiveSqrtConst`,
  `recursiveSqrtConst_le`, `sum_div_sqrt_prefix_le`, `sum_div_sqrt_prefix_le_of_nonneg`.
* Proposition 3, Part 1 and positivity setup (lines 388–400, 624–652):
  `sum_sq_weight_le_mul_sqrt_sum`, `pos_initial_of_tendsto_of_prefix_bound`,
  `sum_range_pos_of_tendsto_of_prefix_bound`.
* Theorem 2 schedule hypothesis & Claims 1–2 (lines 293–346): `rpow_sum_lower_bound_of_nonneg`,
  `rpow_sum_lower_bound`, `rpow_Icc_sum_upper_bound_of_nonpos`,
  `rpow_sub_one_Icc_sum_upper_bound`, `rpow_sum_upper_bound`, `rpow_le_sum_rpow_sub`,
  `exact_schedule_valid_of_beta_le_one`, `rounded_schedule_valid_of_beta_le_one`,
  `not_exact_schedule_valid_of_beta_gt_one`.
-/

public section

namespace Papers.arxiv_2501_19273

/-! ### 1. Recursive Square-Root Prefix-Sum Bound -/

/-- The universal constant
$1 + \sqrt{1 + \sup_{s \ge 1} \frac{a_s}{\sum_{i=0}^{s-1} a_i}}$ bounding weighted inverse
square-root prefix sums of a nonnegative sequence `a`. -/
@[expose] noncomputable def recursiveSqrtConst (a : ℕ → ℝ) : ℝ :=
  1 + Real.sqrt (1 + ⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i)

/-- Explicit formula for `recursiveSqrtConst`. -/
theorem recursiveSqrtConst_def (a : ℕ → ℝ) :
    recursiveSqrtConst a =
      1 + Real.sqrt (1 + ⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i) :=
  rfl

private lemma sum_range_pos_of_pos_zero {a : ℕ → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i) (ha₀ : 0 < a 0)
    {s : ℕ} (hs : 1 ≤ s) :
    0 < ∑ i ∈ Finset.range s, a i := by
  have h0_mem : 0 ∈ Finset.range s := Finset.mem_range.mpr (by omega)
  exact lt_of_lt_of_le ha₀ (Finset.single_le_sum (fun i _ ↦ ha_nonneg i) h0_mem)

/-- Under nonnegativity, strict initial positivity `0 < a 0`, and the linear prefix bound
`a s ≤ M * ∑ i < s, a i` (`0 ≤ M`), the ratios `a s / ∑ i < s, a i` (`1 ≤ s`) are bounded above. -/
theorem bddAbove_range_div_prefix_sum {a : ℕ → ℝ} {M : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha₀ : 0 < a 0) (hM : 0 ≤ M)
    (ha_rec : ∀ s, 1 ≤ s → a s ≤ M * ∑ i ∈ Finset.range s, a i) :
    BddAbove (Set.range fun s : {s : ℕ // 1 ≤ s} ↦ a s.1 / ∑ i ∈ Finset.range s.1, a i) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hS : 0 < ∑ i ∈ Finset.range s.1, a i := sum_range_pos_of_pos_zero ha_nonneg ha₀ s.2
  exact div_le_of_le_mul₀ hS.le hM (ha_rec s.1 s.2)

/-- For a nonnegative sequence `a` with `0 < a 0` and linear prefix bound `a s ≤ M * ∑ i < s, a i`
(`0 ≤ M`), `1 ≤ recursiveSqrtConst a` holds with non-degenerate supremum and square root. -/
theorem one_le_recursiveSqrtConst {a : ℕ → ℝ} {M : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha₀ : 0 < a 0) (hM : 0 ≤ M)
    (ha_rec : ∀ s, 1 ≤ s → a s ≤ M * ∑ i ∈ Finset.range s, a i) :
    1 ≤ recursiveSqrtConst a := by
  have hbdd := bddAbove_range_div_prefix_sum ha_nonneg ha₀ hM ha_rec
  have h0_le_sup :
      0 ≤ ⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i := by
    have h1_nonneg : 0 ≤ a 1 / ∑ i ∈ Finset.range 1, a i :=
      div_nonneg (ha_nonneg 1) (sum_range_pos_of_pos_zero ha_nonneg ha₀ le_rfl).le
    exact h1_nonneg.trans (le_ciSup hbdd ⟨1, le_rfl⟩)
  have hsqrt_ge_one :
      1 ≤ Real.sqrt (1 + ⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i) :=
        Real.sqrt_le_sqrt (by linarith)
  rw [recursiveSqrtConst_def]
  linarith

/-- Guarded upper bound `recursiveSqrtConst a ≤ 1 + √(1 + M)` when `a s ≤ M * ∑ i < s, a i` for all
`s ≥ 1` and `0 ≤ M`. -/
theorem recursiveSqrtConst_le {a : ℕ → ℝ} {M : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha₀ : 0 < a 0) (hM : 0 ≤ M)
    (ha_rec : ∀ s, 1 ≤ s → a s ≤ M * ∑ i ∈ Finset.range s, a i) :
    recursiveSqrtConst a ≤ 1 + Real.sqrt (1 + M) := by
  have _ : Nonempty {s : ℕ // 1 ≤ s} := ⟨⟨1, le_rfl⟩⟩
  have hsup_le : (⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i) ≤ M := by
    refine ciSup_le fun s ↦ ?_
    have hS : 0 < ∑ i ∈ Finset.range s.1, a i := sum_range_pos_of_pos_zero ha_nonneg ha₀ s.2
    exact div_le_of_le_mul₀ hS.le hM (ha_rec s.1 s.2)
  rw [recursiveSqrtConst_def]
  gcongr

/-- For any nonnegative sequence `a` with `0 < a 0` and `a s ≤ M * ∑ i < s, a i` for all `s ≥ 1`
and `0 < M`, the weighted sum of `a i / √(∑ j < i, a j)` over `1 ≤ i ≤ t` is at most
`recursiveSqrtConst a * √(∑ i ≤ t, a i)`. -/
theorem sum_div_sqrt_prefix_le {a : ℕ → ℝ} {M : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha₀ : 0 < a 0) (hM : 0 < M)
    (ha_rec : ∀ s, 1 ≤ s → a s ≤ M * ∑ i ∈ Finset.range s, a i) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, a i / Real.sqrt (∑ j ∈ Finset.range i, a j) ≤
      recursiveSqrtConst a * Real.sqrt (∑ i ∈ Finset.range (t + 1), a i) := by
  have hbdd := bddAbove_range_div_prefix_sum ha_nonneg ha₀ hM.le ha_rec
  have hD_ge_one := one_le_recursiveSqrtConst ha_nonneg ha₀ hM.le ha_rec
  induction t with
  | zero =>
    simp only [Nat.reduceAdd, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.sum_empty]
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  | succ t ih =>
    let u := t + 1
    have hu : 1 ≤ u := Nat.le_add_left 1 t
    let S := ∑ j ∈ Finset.range u, a j
    have hS_pos : 0 < S := sum_range_pos_of_pos_zero ha_nonneg ha₀ hu
    have hsqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    let x := a u / S
    have hx_nonneg : 0 ≤ x := div_nonneg (ha_nonneg u) hS_pos.le
    have hx_le_sup : x ≤ ⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i :=
      le_ciSup hbdd ⟨u, hu⟩
    let r := Real.sqrt (1 + x)
    have hr_ge_one : 1 ≤ r := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
    have hr_sq : r ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
    have hr_add_one_le : r + 1 ≤ recursiveSqrtConst a := by
      rw [recursiveSqrtConst_def]
      have hle :
          r ≤ Real.sqrt (1 + ⨆ s : {s : ℕ // 1 ≤ s}, a s.1 / ∑ i ∈ Finset.range s.1, a i) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    have hx_step : recursiveSqrtConst a + x ≤ recursiveSqrtConst a * r := by
      have hx_fac : x = (r - 1) * (r + 1) := by linarith
      have hmul : (r - 1) * (r + 1) ≤ (r - 1) * recursiveSqrtConst a :=
        mul_le_mul_of_nonneg_left hr_add_one_le (by linarith)
      linarith
    have hterm_eq : a u / Real.sqrt S = x * Real.sqrt S := by
      calc
        a u / Real.sqrt S = (x * S) / Real.sqrt S := by
          rw [div_mul_cancel₀ (a u) hS_pos.ne']
        _ = (x * (Real.sqrt S * Real.sqrt S)) / Real.sqrt S := by
          rw [Real.mul_self_sqrt hS_pos.le]
        _ = x * Real.sqrt S := by
          rw [← mul_assoc, mul_div_cancel_right₀ _ hsqrtS_pos.ne']
    have hnext_sqrt : Real.sqrt (∑ i ∈ Finset.range (u + 1), a i) = Real.sqrt S * r := by
      have hsum_u : ∑ i ∈ Finset.range (u + 1), a i = S * (1 + x) := by
        rw [Finset.sum_range_succ, mul_add, mul_one, mul_div_cancel₀ _ hS_pos.ne']
      rw [hsum_u, Real.sqrt_mul hS_pos.le]
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]
    calc
      (∑ i ∈ Finset.Icc 1 t, a i / Real.sqrt (∑ j ∈ Finset.range i, a j)) + a u / Real.sqrt S
        ≤ recursiveSqrtConst a * Real.sqrt S + x * Real.sqrt S := by
          rw [hterm_eq]; linarith
      _ = (recursiveSqrtConst a + x) * Real.sqrt S := by ring
      _ ≤ (recursiveSqrtConst a * r) * Real.sqrt S :=
          mul_le_mul_of_nonneg_right hx_step hsqrtS_pos.le
      _ = recursiveSqrtConst a * Real.sqrt (∑ i ∈ Finset.range (u + 1), a i) := by
          rw [hnext_sqrt]; ring

/-- For any nonnegative sequence `a` satisfying `a s ≤ M * ∑ i < s, a i` for all `s ≥ 1` and
`0 < M`, the weighted sum of `a i / √(∑ j < i, a j)` over `1 ≤ i ≤ t` is at most
`recursiveSqrtConst a * √(∑ i ≤ t, a i)`. -/
theorem sum_div_sqrt_prefix_le_of_nonneg {a : ℕ → ℝ} {M : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (hM : 0 < M)
    (ha_rec : ∀ s, 1 ≤ s → a s ≤ M * ∑ i ∈ Finset.range s, a i) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, a i / Real.sqrt (∑ j ∈ Finset.range i, a j) ≤
      recursiveSqrtConst a * Real.sqrt (∑ i ∈ Finset.range (t + 1), a i) := by
  rcases eq_or_lt_of_le (ha_nonneg 0) with ha₀_zero | ha₀_pos
  · have hall_zero : ∀ i, a i = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | m
        · exact ha₀_zero.symm
        · have hsum_zero : ∑ j ∈ Finset.range (m + 1), a j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ ih j (Finset.mem_range.mp hj)
          have hle : a (m + 1) ≤ 0 := by
            have hr := ha_rec (m + 1) (Nat.le_add_left 1 m)
            rw [hsum_zero, mul_zero] at hr
            exact hr
          exact le_antisymm hle (ha_nonneg (m + 1))
    simp [hall_zero]
  · exact sum_div_sqrt_prefix_le ha_nonneg ha₀_pos hM ha_rec t

/-! ### 2. Telescopic Quadratic Prefix Bound and Initial Positivity -/

/-- Constructive telescopic quadratic prefix bound: if `α : ℕ → ℝ` is antitone with values in
`[0, 1]`, `α s * ∑_{i < s} n_i α_i^2 ≤ C`, and `n_s α_s ≤ M₁ * ∑_{i < s} n_i α_i` for all `s ≥ 1`,
then `∑_{i ≤ t} n_i α_i^2 ≤ √(n_0 α_0 + C (2 + M₁)) * √(∑_{i ≤ t} n_i α_i)` for every `t : ℕ`. -/
theorem sum_sq_weight_le_mul_sqrt_sum (n : ℕ → ℕ) (α : ℕ → ℝ) {C M₁ : ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (hα_anti : Antitone α)
    (hC_nonneg : 0 ≤ C)
    (hC : ∀ s, 1 ≤ s → α s * (∑ i ∈ Finset.range s, (n i : ℝ) * α i ^ 2) ≤ C)
    (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ s, 1 ≤ s → (n s : ℝ) * α s ≤ M₁ * ∑ i ∈ Finset.range s, (n i : ℝ) * α i)
    (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 ≤
      Real.sqrt ((n 0 : ℝ) * α 0 + C * (2 + M₁)) *
        Real.sqrt (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) := by
  let A : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range (m + 1), (n i : ℝ) * α i
  let B : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range (m + 1), (n i : ℝ) * α i ^ 2
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ (hα_mem i).1
  have hA_nonneg : ∀ m, 0 ≤ A m := fun m ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hα_nonneg i)
  have hB_nonneg : ∀ m, 0 ≤ B m := fun m ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hK_nonneg : 0 ≤ (n 0 : ℝ) * α 0 + C * (2 + M₁) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hα_nonneg 0))
      (mul_nonneg hC_nonneg (by linarith))
  have hB_sq : ∀ m, B m ^ 2 ≤ ((n 0 : ℝ) * α 0 + C * (2 + M₁)) * A m := by
    intro m
    induction m with
    | zero =>
      have hA0 : A 0 = (n 0 : ℝ) * α 0 := by simp [A]
      have hB0 : B 0 = (n 0 : ℝ) * α 0 ^ 2 := by simp [B]
      have h1 : B 0 ≤ A 0 := by
        rw [hB0, hA0]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [hα_nonneg 0, (hα_mem 0).2] : α 0 ^ 2 ≤ α 0) (Nat.cast_nonneg _)
      have h2 : B 0 ^ 2 ≤ A 0 * A 0 :=
        mul_le_mul h1 h1 (hB_nonneg 0) (hA_nonneg 0) |>.trans_eq' (sq (B 0)).symm
      have h3 : A 0 * A 0 ≤ ((n 0 : ℝ) * α 0 + C * (2 + M₁)) * A 0 := by
        rw [← hA0]
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hC_nonneg (by linarith))) (hA_nonneg 0)
      exact h2.trans h3
    | succ m ih =>
      have hs : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hstep1 : α (m + 1) * A m ≤ B m := by
        dsimp only [A, B]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hi)
        have hanti : α (m + 1) ≤ α i := hα_anti hi_le
        have hni_nonneg : 0 ≤ (n i : ℝ) * α i := mul_nonneg (Nat.cast_nonneg _) (hα_nonneg i)
        calc
          α (m + 1) * ((n i : ℝ) * α i) ≤ α i * ((n i : ℝ) * α i) :=
            mul_le_mul_of_nonneg_right hanti hni_nonneg
          _ = (n i : ℝ) * α i ^ 2 := by ring
      have hB_diff : B (m + 1) - B m = (n (m + 1) : ℝ) * α (m + 1) ^ 2 := by
        simp [B, Finset.sum_range_succ]
      have hstep2 : B (m + 1) + B m ≤ (2 + M₁) * B m := by
        have hdiff_le : B (m + 1) - B m ≤ M₁ * B m := by
          calc
            B (m + 1) - B m = ((n (m + 1) : ℝ) * α (m + 1)) * α (m + 1) := by
              rw [hB_diff]; ring
            _ ≤ (M₁ * A m) * α (m + 1) :=
              mul_le_mul_of_nonneg_right (hM₁ (m + 1) hs) (hα_nonneg (m + 1))
            _ = M₁ * (α (m + 1) * A m) := by ring
            _ ≤ M₁ * B m := mul_le_mul_of_nonneg_left hstep1 hM₁_nonneg
        linarith
      have hstep3 : α (m + 1) * B m ≤ C := hC (m + 1) hs
      have hstep4 : B (m + 1) ^ 2 - B m ^ 2 ≤
          C * (2 + M₁) * ((n (m + 1) : ℝ) * α (m + 1)) := by
        have hdiff_nonneg : 0 ≤ B (m + 1) - B m := by
          rw [hB_diff]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        have hw_nonneg : 0 ≤ (2 + M₁) * ((n (m + 1) : ℝ) * α (m + 1)) :=
          mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (hα_nonneg (m + 1)))
        calc
          B (m + 1) ^ 2 - B m ^ 2 = (B (m + 1) - B m) * (B (m + 1) + B m) := by ring
          _ ≤ (B (m + 1) - B m) * ((2 + M₁) * B m) :=
            mul_le_mul_of_nonneg_left hstep2 hdiff_nonneg
          _ = ((2 + M₁) * ((n (m + 1) : ℝ) * α (m + 1))) * (α (m + 1) * B m) := by
            rw [hB_diff]; ring
          _ ≤ ((2 + M₁) * ((n (m + 1) : ℝ) * α (m + 1))) * C :=
            mul_le_mul_of_nonneg_left hstep3 hw_nonneg
          _ = C * (2 + M₁) * ((n (m + 1) : ℝ) * α (m + 1)) := by ring
      have hA_succ : A (m + 1) = A m + (n (m + 1) : ℝ) * α (m + 1) := by
        simp [A, Finset.sum_range_succ]
      have hextra : 0 ≤ ((n 0 : ℝ) * α 0) * ((n (m + 1) : ℝ) * α (m + 1)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hα_nonneg 0))
          (mul_nonneg (Nat.cast_nonneg _) (hα_nonneg (m + 1)))
      rw [hA_succ]
      linarith
  calc
    B t = Real.sqrt (B t ^ 2) := (Real.sqrt_sq (hB_nonneg t)).symm
    _ ≤ Real.sqrt (((n 0 : ℝ) * α 0 + C * (2 + M₁)) * A t) := Real.sqrt_le_sqrt (hB_sq t)
    _ = Real.sqrt ((n 0 : ℝ) * α 0 + C * (2 + M₁)) * Real.sqrt (A t) :=
      Real.sqrt_mul hK_nonneg (A t)

/-- If a nonnegative sequence `a` satisfies `a s ≤ M₁ * ∑_{i < s} a i` for all `s ≥ 1` and its
cumulative sums `∑_{i ≤ t} a i` diverge to `+∞`, then `0 < a 0`. -/
theorem pos_initial_of_tendsto_of_prefix_bound {a : ℕ → ℝ} {M₁ : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_rec : ∀ s, 1 ≤ s → a s ≤ M₁ * ∑ i ∈ Finset.range s, a i)
    (ha_tendsto : Filter.Tendsto (fun t ↦ ∑ i ∈ Finset.range (t + 1), a i)
      Filter.atTop Filter.atTop) :
    0 < a 0 := by
  by_contra hnot_pos
  have ha0 : a 0 = 0 := le_antisymm (not_lt.mp hnot_pos) (ha_nonneg 0)
  have hall_zero : ∀ i, a i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | m
      · exact ha0
      · have hsum_zero : ∑ j ∈ Finset.range (m + 1), a j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ ih j (Finset.mem_range.mp hj)
        have hle : a (m + 1) ≤ 0 := by
          have hr := ha_rec (m + 1) (Nat.le_add_left 1 m)
          rw [hsum_zero, mul_zero] at hr
          exact hr
        exact le_antisymm hle (ha_nonneg (m + 1))
  obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp ha_tendsto 1).exists
  have hsum_t : ∑ i ∈ Finset.range (t + 1), a i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hall_zero i
  linarith

/-- If a nonnegative sequence `a` satisfies `a s ≤ M₁ * ∑_{i < s} a i` for all `s ≥ 1` and its
cumulative sums `∑_{i ≤ t} a i` diverge to `+∞`, then every nonempty prefix sum
`∑_{i < s} a i` (`1 ≤ s`) is strictly positive. -/
theorem sum_range_pos_of_tendsto_of_prefix_bound {a : ℕ → ℝ} {M₁ : ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_rec : ∀ s, 1 ≤ s → a s ≤ M₁ * ∑ i ∈ Finset.range s, a i)
    (ha_tendsto : Filter.Tendsto (fun t ↦ ∑ i ∈ Finset.range (t + 1), a i)
      Filter.atTop Filter.atTop)
    {s : ℕ} (hs : 1 ≤ s) :
    0 < ∑ i ∈ Finset.range s, a i :=
  sum_range_pos_of_pos_zero ha_nonneg
    (pos_initial_of_tendsto_of_prefix_bound ha_nonneg ha_rec ha_tendsto) hs

/-! ### 3. Finite Power-Sum Lower and Upper Bounds -/

private lemma exists_rpow_add_one_sub_eq {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∃ c ∈ Set.Ioo a (a + 1), (a + 1) ^ q - a ^ q = q * c ^ (q - 1) := by
  have hlt : a < a + 1 := lt_add_one a
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q) (Set.Icc a (a + 1)) := fun x hx ↦
    (Real.continuousAt_rpow_const x q (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt (fun y : ℝ ↦ y ^ q) (q * x ^ (q - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (p := q) (Or.inl (ha.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q) (fun x ↦ q * x ^ (q - 1)) hlt hcont hderiv
  refine ⟨c, hc, ?_⟩
  have hsub : a + 1 - a = 1 := by ring
  rw [hsub, div_one] at hslope
  exact hslope.symm

/-- Sharp finite power-sum lower bound for nonnegative exponents `0 ≤ p`:
`((t + 1) ^ (p + 1)) / (p + 1) ≤ ∑_{i=0}^t (i + 1) ^ p` for every `t : ℕ`. -/
theorem rpow_sum_lower_bound_of_nonneg {p : ℝ} (hp : 0 ≤ p) (t : ℕ) :
    ((t + 1 : ℝ) ^ (p + 1)) / (p + 1) ≤
      ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [div_le_iff₀ hp1]
  induction t with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      Real.one_rpow, one_mul]
    linarith
  | succ t ih =>
    rw [Finset.sum_range_succ, add_mul]
    let a : ℝ := (t : ℝ) + 1
    have ha : 0 < a := by positivity
    obtain ⟨c, hc, hdiff⟩ := exists_rpow_add_one_sub_eq ha (p + 1)
    rw [add_sub_cancel_right] at hdiff
    have hc_le : c ^ p ≤ (a + 1) ^ p :=
      Real.rpow_le_rpow (ha.trans hc.1).le hc.2.le hp
    have hstep : (a + 1) ^ (p + 1) - a ^ (p + 1) ≤ ((a + 1) ^ p) * (p + 1) := by
      rw [hdiff, mul_comm]
      exact mul_le_mul_of_nonneg_right hc_le hp1.le
    have hcast : (((t + 1 : ℕ) : ℝ) + 1) = a + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- Finite power-sum lower bound for all `-1 < p`:
`min (1 / (p + 1)) 1 * ((t + 1) ^ (p + 1)) ≤ ∑_{i=0}^t (i + 1) ^ p` for every `t : ℕ`. -/
theorem rpow_sum_lower_bound {p : ℝ} (hp : -1 < p) (t : ℕ) :
    min (1 / (p + 1)) 1 * ((t + 1 : ℝ) ^ (p + 1)) ≤
      ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p) := by
  rcases le_or_gt 0 p with hp_nonneg | hp_neg
  · have hmin : min (1 / (p + 1)) 1 ≤ 1 / (p + 1) := min_le_left _ _
    have hpos : 0 ≤ ((t + 1 : ℝ) ^ (p + 1)) := Real.rpow_nonneg (by positivity) _
    calc
      min (1 / (p + 1)) 1 * ((t + 1 : ℝ) ^ (p + 1))
        ≤ (1 / (p + 1)) * ((t + 1 : ℝ) ^ (p + 1)) := mul_le_mul_of_nonneg_right hmin hpos
      _ = ((t + 1 : ℝ) ^ (p + 1)) / (p + 1) := one_div_mul_eq_div _ _
      _ ≤ ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p) :=
        rpow_sum_lower_bound_of_nonneg hp_nonneg t
  · have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hp1 : 0 < p + 1 := by linarith
    have hmin : min (1 / (p + 1)) 1 = 1 :=
      min_eq_right ((one_le_div hp1).mpr (by linarith))
    have hterm : ∀ i ∈ Finset.range (t + 1), ((t + 1 : ℝ) ^ p) ≤ ((i + 1 : ℝ) ^ p) := by
      intro i hi
      have hi_le : (i : ℝ) + 1 ≤ (t : ℝ) + 1 := by
        have hi_lt : i < t + 1 := Finset.mem_range.mp hi
        exact_mod_cast Nat.succ_le_of_lt hi_lt
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hi_le hp_neg.le
    calc
      min (1 / (p + 1)) 1 * ((t + 1 : ℝ) ^ (p + 1))
        = (((t + 1 : ℕ) : ℝ)) * ((t + 1 : ℝ) ^ p) := by
          rw [hmin, one_mul, Real.rpow_add_one ht1_pos.ne' p, mul_comm]; push_cast; rfl
      _ = ∑ _i ∈ Finset.range (t + 1), ((t + 1 : ℝ) ^ p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p) := Finset.sum_le_sum hterm

/-- Sharp finite power-sum upper bound on `Icc 1 t` for `-1 < p ≤ 0`:
`∑_{i=1}^t i ^ p ≤ t ^ (p + 1) / (p + 1)` for every `t : ℕ`. -/
theorem rpow_Icc_sum_upper_bound_of_nonpos {p : ℝ} (hp_gt : -1 < p) (hp_le : p ≤ 0) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ p ≤ ((t : ℝ) ^ (p + 1)) / (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [le_div_iff₀ hp1]
  induction t with
  | zero =>
    simp [Real.zero_rpow hp1.ne']
  | succ m ih =>
    rcases m with _ | k
    · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
        one_mul]
      linarith
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1), add_mul]
      let a : ℝ := ((k + 1 : ℕ) : ℝ)
      have ha : 0 < a := by positivity
      obtain ⟨c, hc, hdiff⟩ := exists_rpow_add_one_sub_eq ha (p + 1)
      rw [add_sub_cancel_right] at hdiff
      have hle_c : (a + 1) ^ p ≤ c ^ p :=
        Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le hp_le
      have hstep : ((a + 1) ^ p) * (p + 1) ≤ (a + 1) ^ (p + 1) - a ^ (p + 1) := by
        calc
          ((a + 1) ^ p) * (p + 1) ≤ c ^ p * (p + 1) := mul_le_mul_of_nonneg_right hle_c hp1.le
          _ = (a + 1) ^ (p + 1) - a ^ (p + 1) := by rw [hdiff]; ring
      have hcast : (((k + 1 + 1 : ℕ) : ℝ)) = a + 1 := by dsimp only [a]; push_cast; ring
      rw [hcast]
      linarith

/-- Sharp finite power-sum upper bound on `Icc 1 t` for `0 < p`:
`∑_{i=1}^t i ^ (p - 1) ≤ ((t + 1) ^ p) / p` for every `t : ℕ`. -/
theorem rpow_sub_one_Icc_sum_upper_bound {p : ℝ} (hp : 0 < p) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (p - 1) ≤ ((t + 1 : ℝ) ^ p) / p := by
  rcases le_or_gt p 1 with hp_le | hp_gt
  · have h1 := rpow_Icc_sum_upper_bound_of_nonpos (p := p - 1) (by linarith) (by linarith) t
    rw [sub_add_cancel] at h1
    have ht_le : (t : ℝ) ^ p ≤ ((t + 1 : ℝ) ^ p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg t) (by linarith) hp.le
    exact h1.trans (div_le_div_of_nonneg_right ht_le hp.le)
  · rw [le_div_iff₀ hp]
    induction t with
    | zero =>
      simp only [Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.sum_empty, zero_mul]
      positivity
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), add_mul]
      let a : ℝ := ((k + 1 : ℕ) : ℝ)
      have ha : 0 < a := by positivity
      obtain ⟨c, hc, hdiff⟩ := exists_rpow_add_one_sub_eq ha p
      have hc_ge : a ^ (p - 1) ≤ c ^ (p - 1) :=
        Real.rpow_le_rpow ha.le hc.1.le (by linarith)
      have hstep : a ^ (p - 1) * p ≤ (a + 1) ^ p - a ^ p := by
        calc
          a ^ (p - 1) * p ≤ c ^ (p - 1) * p := mul_le_mul_of_nonneg_right hc_ge hp.le
          _ = (a + 1) ^ p - a ^ p := by rw [hdiff]; ring
      have hcast_a : ((k : ℝ) + 1) = a := by dsimp only [a]; push_cast; ring
      have hcast_b : (((k + 1 : ℕ) : ℝ) + 1) = a + 1 := rfl
      rw [hcast_a] at ih
      rw [hcast_b]
      linarith

/-- Finite power-sum upper bound on `range (t + 1)` for all `-1 < p`:
`∑_{i=0}^t (i + 1) ^ p ≤ max 1 (1 / (p + 1)) * ((t + 1) ^ (p + 1))` for every `t : ℕ`. -/
theorem rpow_sum_upper_bound {p : ℝ} (hp : -1 < p) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p) ≤
      max 1 (1 / (p + 1)) * ((t + 1 : ℝ) ^ (p + 1)) := by
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rcases le_or_gt 0 p with hp_nonneg | hp_neg
  · have hterm : ∀ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p) ≤ ((t + 1 : ℝ) ^ p) := by
      intro i hi
      have hi_le : (i : ℝ) + 1 ≤ (t : ℝ) + 1 := by
        have hi_lt : i < t + 1 := Finset.mem_range.mp hi
        exact_mod_cast Nat.succ_le_of_lt hi_lt
      exact Real.rpow_le_rpow (by positivity) hi_le hp_nonneg
    calc
      ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p)
        ≤ ∑ _i ∈ Finset.range (t + 1), ((t + 1 : ℝ) ^ p) := Finset.sum_le_sum hterm
      _ = (((t + 1 : ℕ) : ℝ)) * ((t + 1 : ℝ) ^ p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 1 * ((t + 1 : ℝ) ^ (p + 1)) := by
          rw [one_mul, Real.rpow_add_one ht1_pos.ne' p, mul_comm]; push_cast; rfl
      _ ≤ max 1 (1 / (p + 1)) * ((t + 1 : ℝ) ^ (p + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht1_pos.le _)
  · have hsum_eq : ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p) =
        ∑ m ∈ Finset.Icc 1 (t + 1), (m : ℝ) ^ p := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_Icc]
        omega
      · intro i₁ _ i₂ _ h
        omega
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        push_cast
        rfl
    have hupper := rpow_Icc_sum_upper_bound_of_nonpos hp hp_neg.le (t + 1)
    have hcast : (((t + 1 : ℕ) : ℝ)) = (t : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hupper
    calc
      ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ p)
        ≤ ((t + 1 : ℝ) ^ (p + 1)) / (p + 1) := by rwa [hsum_eq]
      _ = (1 / (p + 1)) * ((t + 1 : ℝ) ^ (p + 1)) := (one_div_mul_eq_div _ _).symm
      _ ≤ max 1 (1 / (p + 1)) * ((t + 1 : ℝ) ^ (p + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht1_pos.le _)

/-! ### 4. Polynomial Schedule Validity -/

/-- For `β ≤ 1`, `γ ≤ 1`, and every stage `i : ℕ`,
`(i + 1) ^ β ≤ ∑_{j=0}^i (j + 1) ^ (β - γ)`. -/
theorem rpow_le_sum_rpow_sub {β γ : ℝ} (hβ : β ≤ 1) (hγ : γ ≤ 1) (i : ℕ) :
    ((i + 1 : ℝ) ^ β) ≤ ∑ j ∈ Finset.range (i + 1), ((j + 1 : ℝ) ^ (β - γ)) := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    let y : ℝ := (i : ℝ) + 1
    let x : ℝ := y + 1
    have hy_pos : 0 < y := by positivity
    have hx_pos : 0 < x := by positivity
    have hx_ge_one : 1 ≤ x := by dsimp only [x, y]; linarith
    let u : ℝ := y / x
    have hu_pos : 0 < u := div_pos hy_pos hx_pos
    have hu_le_one : u ≤ 1 := (div_le_one hx_pos).mpr (by dsimp only [x]; linarith)
    have hu_eq : 1 - 1 / x = u := by
      dsimp only [u, x]
      field_simp [hx_pos.ne']
      ring
    have hu_rpow : u ≤ u ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le_one hβ
    have hdiv_rpow : u ^ β = y ^ β / x ^ β := Real.div_rpow hy_pos.le hx_pos.le β
    have hxβ_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
    have hmul_step : (1 - 1 / x) * x ^ β ≤ y ^ β := by
      rw [hu_eq, ← le_div_iff₀ hxβ_pos, ← hdiv_rpow]
      exact hu_rpow
    have hdiff_le_sub_one : x ^ β - y ^ β ≤ x ^ (β - 1) := by
      have hdiv_x : x ^ β / x = x ^ (β - 1) := by
        rw [Real.rpow_sub hx_pos β 1, Real.rpow_one]
      have hexpand : (1 - 1 / x) * x ^ β = x ^ β - x ^ β / x := by ring
      rw [hexpand, hdiv_x] at hmul_step
      linarith
    have hsub_one_le : x ^ (β - 1) ≤ x ^ (β - γ) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge_one (by linarith)
    have hcast : (((i + 1 : ℕ) : ℝ) + 1) = x := by dsimp only [x, y]; push_cast; ring
    rw [Finset.sum_range_succ, hcast]
    linarith [hdiff_le_sub_one.trans hsub_one_le]

/-- Exact polynomial schedule validity: if `0 ≤ a`, `β ≤ 1`, `γ ≤ 1`,
`n j = a * (j + 1) ^ (β + γ)`, and `α j = (j + 1) ^ (-γ)` for all `j : ℕ`, then
`n i * α i ≤ ∑_{j=0}^i n j * α j ^ 2` for every stage `i : ℕ`. -/
theorem exact_schedule_valid_of_beta_le_one {a β γ : ℝ} (n α : ℕ → ℝ)
    (ha : 0 ≤ a) (hβ : β ≤ 1) (hγ : γ ≤ 1)
    (hn : ∀ j : ℕ, n j = a * ((j + 1 : ℝ) ^ (β + γ)))
    (hα : ∀ j : ℕ, α j = ((j + 1 : ℝ) ^ (-γ))) (i : ℕ) :
    n i * α i ≤ ∑ j ∈ Finset.range (i + 1), n j * α j ^ 2 := by
  have hlhs : n i * α i = a * ((i + 1 : ℝ) ^ β) := by
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [hn i, hα i, mul_assoc, ← Real.rpow_add hi_pos, add_neg_cancel_right]
  have hrhs : ∀ j : ℕ, n j * α j ^ 2 = a * ((j + 1 : ℝ) ^ (β - γ)) := by
    intro j
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hsq : (((j + 1 : ℝ) ^ (-γ)) ^ 2) = (j + 1 : ℝ) ^ (-2 * γ) := by
      rw [sq, ← Real.rpow_add hj_pos]
      ring_nf
    rw [hn j, hα j, hsq, mul_assoc, ← Real.rpow_add hj_pos]
    congr 2
    ring
  rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hrhs j, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (rpow_le_sum_rpow_sub hβ hγ i) ha

/-- Integer-rounded polynomial schedule validity: if `0 ≤ a`, `β ≤ 1`, `0 ≤ γ ≤ 1`,
`α j = (j + 1) ^ (-γ)`, `a + 1 / 4 ≤ n 0`, `a * (j + 1) ^ (β + γ) ≤ n j` for all `j`, and
`n j ≤ a * (j + 1) ^ (β + γ) + 1` for all `j ≥ 1`, then
`n i * α i ≤ ∑_{j=0}^i n j * α j ^ 2` for every stage `i : ℕ`. -/
theorem rounded_schedule_valid_of_beta_le_one {a β γ : ℝ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (ha : 0 ≤ a) (hβ : β ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hα : ∀ j : ℕ, α j = ((j + 1 : ℝ) ^ (-γ)))
    (hn₀ : a + 1 / 4 ≤ (n 0 : ℝ))
    (hn_lo : ∀ j : ℕ, a * ((j + 1 : ℝ) ^ (β + γ)) ≤ (n j : ℝ))
    (hn_hi : ∀ j : ℕ, 1 ≤ j → (n j : ℝ) ≤ a * ((j + 1 : ℝ) ^ (β + γ)) + 1) (i : ℕ) :
    (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2 := by
  have hα_zero : α 0 = 1 := by simp [hα 0]
  rcases i with _ | m
  · simp [hα_zero]
  · let k := m + 1
    have hk : 1 ≤ k := Nat.le_add_left 1 m
    have hα_pos : ∀ j : ℕ, 0 < α j := fun j ↦ by
      rw [hα j]
      exact Real.rpow_pos_of_pos (by positivity) (-γ)
    have hα_le_one : ∀ j : ℕ, α j ≤ 1 := fun j ↦ by
      rw [hα j]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (neg_nonpos.mpr hγ₀)
    have hprod1 : ∀ j : ℕ, (a * ((j + 1 : ℝ) ^ (β + γ))) * α j = a * ((j + 1 : ℝ) ^ β) := by
      intro j
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [hα j, mul_assoc, ← Real.rpow_add hj_pos, add_neg_cancel_right]
    have hprod2 : ∀ j : ℕ, (a * ((j + 1 : ℝ) ^ (β + γ))) * α j ^ 2 =
        a * ((j + 1 : ℝ) ^ (β - γ)) := by
      intro j
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hsq : (((j + 1 : ℝ) ^ (-γ)) ^ 2) = (j + 1 : ℝ) ^ (-2 * γ) := by
        rw [sq, ← Real.rpow_add hj_pos]
        ring_nf
      rw [hα j, hsq, mul_assoc, ← Real.rpow_add hj_pos]
      congr 2
      ring
    have hdiff_k : (n k : ℝ) * α k - (n k : ℝ) * α k ^ 2 ≤
        a * ((k + 1 : ℝ) ^ β) - a * ((k + 1 : ℝ) ^ (β - γ)) + 1 / 4 := by
      have hsub_nonneg : 0 ≤ α k - α k ^ 2 := by
        have h0 := (hα_pos k).le
        have h1 := hα_le_one k
        nlinarith
      have hquad : α k - α k ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_nonneg (α k - 1 / 2)]
      calc
        (n k : ℝ) * α k - (n k : ℝ) * α k ^ 2 = (n k : ℝ) * (α k - α k ^ 2) := by ring
        _ ≤ (a * ((k + 1 : ℝ) ^ (β + γ)) + 1) * (α k - α k ^ 2) :=
          mul_le_mul_of_nonneg_right (hn_hi k hk) hsub_nonneg
        _ = (a * ((k + 1 : ℝ) ^ (β + γ))) * α k -
            (a * ((k + 1 : ℝ) ^ (β + γ))) * α k ^ 2 + (α k - α k ^ 2) := by ring
        _ = a * ((k + 1 : ℝ) ^ β) - a * ((k + 1 : ℝ) ^ (β - γ)) + (α k - α k ^ 2) := by
          rw [hprod1 k, hprod2 k]
        _ ≤ a * ((k + 1 : ℝ) ^ β) - a * ((k + 1 : ℝ) ^ (β - γ)) + 1 / 4 := by linarith
    have hprefix_lo :
        1 / 4 + a * ∑ j ∈ Finset.range k, ((j + 1 : ℝ) ^ (β - γ)) ≤
          ∑ j ∈ Finset.range k, (n j : ℝ) * α j ^ 2 := by
      have hr0_split : ∀ f : ℕ → ℝ,
          ∑ j ∈ Finset.range (m + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 m, f j := by
        intro f
        have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_Icc]
          omega
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), hIco]
      rw [show k = m + 1 from rfl, hr0_split, hr0_split, mul_add]
      have h0_term : 1 / 4 + a * (((0 : ℕ) + 1 : ℝ) ^ (β - γ)) ≤ (n 0 : ℝ) * α 0 ^ 2 := by
        simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, hα_zero, one_pow]
        linarith
      have hrest : a * ∑ j ∈ Finset.Icc 1 m, ((j + 1 : ℝ) ^ (β - γ)) ≤
          ∑ j ∈ Finset.Icc 1 m, (n j : ℝ) * α j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← hprod2 j]
        exact mul_le_mul_of_nonneg_right (hn_lo j) (sq_nonneg (α j))
      linarith
    have hpoly : a * ((k + 1 : ℝ) ^ β) - a * ((k + 1 : ℝ) ^ (β - γ)) ≤
        a * ∑ j ∈ Finset.range k, ((j + 1 : ℝ) ^ (β - γ)) := by
      have hr := mul_le_mul_of_nonneg_left (rpow_le_sum_rpow_sub hβ hγ₁ k) ha
      rw [Finset.sum_range_succ, mul_add] at hr
      linarith
    rw [Finset.sum_range_succ]
    linarith

/-- Sharpness of `β ≤ 1` for polynomial schedule validity: there exist `k : ℕ` (`2 ≤ k`) and
`a, β, γ > 0` satisfying `k / 4 ≤ a` and `γ ≤ min 1 ((1 + β) / 2)` such that the schedule
`n j = a * (j + 1) ^ (β + γ)` and `α j = (j + 1) ^ (-γ)` violates
`n i * α i ≤ ∑_{j=0}^i n j * α j ^ 2` (witnessed at `k = 2, a = 1, β = 2, γ = 1, i = 1`, where
`n 1 * α 1 = 4 > 3`). -/
theorem not_exact_schedule_valid_of_beta_gt_one :
    ∃ (k : ℕ) (a β γ : ℝ), 2 ≤ k ∧ 0 < a ∧ 0 < β ∧ 0 < γ ∧
      (k : ℝ) / 4 ≤ a ∧ γ ≤ min 1 ((1 + β) / 2) ∧
      let n : ℕ → ℝ := fun j ↦ a * ((j + 1 : ℝ) ^ (β + γ))
      let α : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ) ^ (-γ))
      ¬ (∀ i : ℕ, n i * α i ≤ ∑ j ∈ Finset.range (i + 1), n j * α j ^ 2) := by
  refine ⟨2, 1, 2, 1, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n α h
  have h1 := h 1
  dsimp only [n, α] at h1
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h1
  norm_num at h1

end Papers.arxiv_2501_19273
