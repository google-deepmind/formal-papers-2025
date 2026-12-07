module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.LocalLemmaBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Refutations of `lem: large gadget` and the `thm: impossible4` Single-Assignment Remark

Formal standard-Lean-axiom refutations of two claims in `arXiv:2502.07135`:

1. **Refutation of `lem: large gadget` (`arxiv_sub3.tex:717–730`)**:
   For `b₀ = 3`, `k₀ = 400`, and `d₀ = 400 ^ 3 * (3 ^ 200 / 2 ^ 200 + 1)` (which satisfy all
   standing and local hypotheses of `lem: large gadget`, witnessed by
   `lem_large_gadget_hypotheses_nonvacuous`), every formula `Ψ₂ : KSATFormula n k₀` with
   `Ψ₂.InClass d₀` and `k₀ ≤ n` admits a satisfying assignment `σ ≠ allTrue n` with
   `(falseCount σ : ℝ) < (n : ℝ) / b₀` (`lem_large_gadget_disproved`), and symmetrically every
   `Ψ₃` admits a satisfying assignment `σ ≠ allFalse n` with `(trueCount σ : ℝ) < (n : ℝ) / b₀`
   (`lem_large_gadget_symm_disproved`), directly negating `lem: large gadget`
   (`lem_large_gadget_not_exists`).
2. **Refutation of the `Remark` on `thm: impossible4` (`arxiv_sub3.tex:207–211`)**:
   For `β₁ = 2`, `k₁ = 800`, and `d₁ = 800 ^ 3 * (159 ^ 400 / 100 ^ 400 + 1)` (which satisfy all
   hypotheses of `thm: impossible4`, witnessed by
   `remark_impossible4_single_assignment_nonvacuous`), every formula `Φ : KSATFormula n k₁` with
   `Φ.InClass d₁` and `k₁ ≤ n` satisfies `gibbsProb Φ β₁ σ₀ ≤ Real.exp (-(1 / 100 : ℝ) * n)`
   for every single assignment `σ₀` (`remark_impossible4_single_assignment_disproved`).

## Source correspondence

- `arxiv_sub3.tex`: `lem: large gadget` (`717–730`) and `Remark`
  on `thm: impossible4` (`207–211`). Both claims are false under all standing assumptions.
- Parameter unfolding lemmas: `b₀_def`, `k₀_def`, `d₀_def`, `β₁_def`, `k₁_def`, `d₁_def`.
-/

public section

namespace Papers.arxiv_2502_07135

open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Counterexample Parameters and Numerical Helpers -/

/-- Counterexample gap parameter `b₀ = 3` for `lem: large gadget`. -/
@[expose] def b₀ : ℝ := 3

/-- Definitional unfolding of `b₀`. -/
lemma b₀_def : b₀ = 3 := by rfl

/-- Counterexample clause width `k₀ = 400` for `lem: large gadget`. -/
@[expose] def k₀ : ℕ := 400

/-- Definitional unfolding of `k₀`. -/
lemma k₀_def : k₀ = 400 := by rfl

/-- Counterexample degree bound `d₀ = 400^3 * (3^200 / 2^200 + 1)` for `lem: large gadget`. -/
@[expose] def d₀ : ℕ := 400 ^ 3 * (3 ^ 200 / 2 ^ 200 + 1)

/-- Definitional unfolding of `d₀`. -/
lemma d₀_def : d₀ = 400 ^ 3 * (3 ^ 200 / 2 ^ 200 + 1) := by rfl

/-- Counterexample inverse temperature `β₁ = 2` for the `Remark` on `thm: impossible4`. -/
@[expose] def β₁ : ℝ := 2

/-- Definitional unfolding of `β₁`. -/
lemma β₁_def : β₁ = 2 := by rfl

/-- Counterexample clause width `k₁ = 800` for the `Remark` on `thm: impossible4`. -/
@[expose] def k₁ : ℕ := 800

/-- Definitional unfolding of `k₁`. -/
lemma k₁_def : k₁ = 800 := by rfl

/-- Counterexample degree bound `d₁ = 800^3 * (159^400 / 100^400 + 1)` for `thm: impossible4`. -/
@[expose] def d₁ : ℕ := 800 ^ 3 * (159 ^ 400 / 100 ^ 400 + 1)

/-- Definitional unfolding of `d₁`. -/
lemma d₁_def : d₁ = 800 ^ 3 * (159 ^ 400 / 100 ^ 400 + 1) := by rfl

private lemma nat_div_add_one_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) ∧
      ((a / b + 1 : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hlt : a ≤ (a / b + 1) * b := by
    have hdm := Nat.div_add_mod a b
    have hmod := Nat.mod_lt a hb
    nlinarith
  have hle : a / b * b ≤ a := Nat.div_mul_le_self a b
  refine ⟨(div_le_iff₀ hb_r).mpr (by exact_mod_cast hlt), ?_⟩
  push_cast
  have hdiv : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
    (le_div_iff₀ hb_r).mpr (by exact_mod_cast hle)
  linarith

private lemma pow_div_pow_le_div_add_one {a b k : ℕ} (hb : 0 < b) :
    (a : ℝ) ^ k / (b : ℝ) ^ k ≤ ((a ^ k / b ^ k + 1 : ℕ) : ℝ) := by
  simpa only [Nat.cast_pow] using (nat_div_add_one_bounds (a ^ k) (pow_pos hb k)).1

private lemma div_add_one_le_two_mul_div_pow {a b k : ℕ} (ha : b ≤ a) (hb : 0 < b) :
    ((a ^ k / b ^ k + 1 : ℕ) : ℝ) ≤ 2 * ((a : ℝ) / (b : ℝ)) ^ k := by
  have h2 := (nat_div_add_one_bounds (a ^ k) (pow_pos hb k)).2
  have hdiv : ((a ^ k : ℕ) : ℝ) / ((b ^ k : ℕ) : ℝ) = ((a : ℝ) / (b : ℝ)) ^ k := by
    simp only [Nat.cast_pow, div_pow]
  rw [hdiv] at h2
  have h1 : (1 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ k := by
    apply one_le_pow₀
    rw [one_le_div (Nat.cast_pos.mpr hb)]
    exact_mod_cast ha
  linarith

private lemma nat_mul_add_one_pos {a b : ℕ} (ha : 1 ≤ a) : 1 ≤ a * (b + 1) :=
  Nat.mul_pos ha (Nat.succ_pos b)

private lemma d0_degree_ineq :
    (k₀ : ℝ) ^ 3 * (1 - 1 / b₀) ^ (-(k₀ : ℝ) / 2) ≤ (d₀ : ℝ) := by
  rw [k₀_def, b₀_def, d₀_def]
  have hpow : ((1 - 1 / (3 : ℝ)) ^ (-((400 : ℕ) : ℝ) / 2)) = (3 : ℝ) ^ 200 / (2 : ℝ) ^ 200 := by
    rw [show (1 - 1 / (3 : ℝ)) = (2 / 3 : ℝ) by norm_num,
      show -((400 : ℕ) : ℝ) / 2 = -(200 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div,
      show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
  have hdiv' : (3 : ℝ) ^ 200 / (2 : ℝ) ^ 200 ≤ ((3 ^ 200 / 2 ^ 200 + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using pow_div_pow_le_div_add_one (a := 3) (b := 2) (k := 200)
      (by decide)
  have hcast : ((400 ^ 3 * (3 ^ 200 / 2 ^ 200 + 1) : ℕ) : ℝ) =
      (400 : ℝ) ^ 3 * ((3 ^ 200 / 2 ^ 200 + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow, hcast]
  exact mul_le_mul_of_nonneg_left hdiv' (by norm_num)

private lemma d0_lll_criterion (p : unitInterval) (hp : max (p : ℝ) (1 - (p : ℝ)) = 3 / 4) :
    Real.exp 1 * (max (p : ℝ) (1 - (p : ℝ))) ^ k₀ * ((k₀ * d₀ : ℕ) + 1 : ℝ) ≤ 1 := by
  rw [hp, k₀_def]
  have hdiv : ((3 ^ 200 / 2 ^ 200 + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ 200 := by
    simpa only [Nat.cast_ofNat] using
      div_add_one_le_two_mul_div_pow (a := 3) (b := 2) (k := 200) (by decide) (by decide)
  have hd_le : (d₀ : ℝ) ≤ (400 : ℝ) ^ 3 * (2 * (3 / 2 : ℝ) ^ 200) := by
    rw [d₀_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hkd_le : ((400 * d₀ : ℕ) + 1 : ℝ) ≤
      3 * (400 : ℝ) ^ 4 * (3 / 2 : ℝ) ^ 200 := by
    have h1 : (1 : ℝ) ≤ (400 : ℝ) ^ 4 * (3 / 2 : ℝ) ^ 200 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
    have h400 := mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 400)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hpow_le : (3 / 4 : ℝ) ^ 400 * (3 / 2 : ℝ) ^ 200 ≤ (1 / 2 : ℝ) ^ 40 := by
    have hprod : (3 / 4 : ℝ) ^ 400 * (3 / 2 : ℝ) ^ 200 = ((27 / 32 : ℝ) ^ 5) ^ 40 := by
      rw [show (400 : ℕ) = 2 * 200 by norm_num, pow_mul, ← mul_pow,
        show ((3 / 4 : ℝ) ^ 2) * (3 / 2 : ℝ) = (27 / 32 : ℝ) by norm_num,
        show (200 : ℕ) = 5 * 40 by norm_num, pow_mul]
    rw [hprod]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (27 / 32 : ℝ) ^ 5 ≤ 1 / 2) 40
  have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 1 * (3 / 4 : ℝ) ^ 400 * ((400 * d₀ : ℕ) + 1 : ℝ)
    _ ≤ 3 * (3 / 4 : ℝ) ^ 400 * (3 * (400 : ℝ) ^ 4 * (3 / 2 : ℝ) ^ 200) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hexp (by positivity)) hkd_le
          (by positivity) (by positivity)
    _ = 9 * (400 : ℝ) ^ 4 * ((3 / 4 : ℝ) ^ 400 * (3 / 2 : ℝ) ^ 200) := by
        rw [mul_assoc, mul_left_comm ((3 / 4 : ℝ) ^ 400) (3 * (400 : ℝ) ^ 4),
          ← mul_assoc (3 : ℝ) (3 * (400 : ℝ) ^ 4),
          show (3 : ℝ) * (3 * (400 : ℝ) ^ 4) = 9 * (400 : ℝ) ^ 4 by norm_num, mul_assoc]
    _ ≤ 9 * (400 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 40 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ 1 := by norm_num

private lemma exp_tail_gap_400 {n : ℕ} (hn : 400 ≤ n) :
    2 * Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) < Real.exp (-2 * (n : ℝ) / ((k₀ : ℝ) ^ 2)) := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hmul : 2 * Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) <
      Real.exp 1 * Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) :=
    mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
  refine hmul.trans_le ?_
  rw [← Real.exp_add, Real.exp_le_exp, k₀_def]
  have hnr : (400 : ℝ) ≤ n := Nat.cast_le.mpr hn
  push_cast
  linarith

private lemma chernoff_9_8_div_3_2_le (n : ℕ) :
    (9 / 8 : ℝ) ^ n / (3 / 2 : ℝ) ^ ((n : ℝ) / 3) ≤ Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := by
  have hnum : (9 / 8 : ℝ) ^ n = ((9 / 8 : ℝ) ^ 3) ^ ((n : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (9 / 8 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hdiv : ((9 / 8 : ℝ) ^ 3) ^ ((n : ℝ) / 3) / (3 / 2 : ℝ) ^ ((n : ℝ) / 3) =
      (243 / 256 : ℝ) ^ ((n : ℝ) / 3) := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1; norm_num
  rw [hnum, hdiv]
  have hbase : (243 / 256 : ℝ) ≤ Real.exp (-(13 / 256 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(13 / 256 : ℝ))]
  calc (243 / 256 : ℝ) ^ ((n : ℝ) / 3)
    _ ≤ (Real.exp (-(13 / 256 : ℝ))) ^ ((n : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) hbase (by positivity)
    _ = Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; ring

/-! ### 2. Refutation of `lem: large gadget` (`arxiv_sub3.tex:717–730`) -/

/-- Non-vacuity witness showing all standing and local hypotheses of `lem: large gadget` hold
jointly for `k₀ = 400`, `b₀ = 3`, `d₀ = 400^3 * (3^200 / 2^200 + 1)`. -/
theorem lem_large_gadget_hypotheses_nonvacuous :
    4 ≤ k₀ ∧ Even k₀ ∧ (1 : ℝ) < b₀ ∧
      (k₀ : ℝ) ^ 3 * (1 - 1 / b₀) ^ (-(k₀ : ℝ) / 2) ≤ (d₀ : ℝ) ∧
      ∀ n : ℕ, k₀ ≤ n → (k₀ / 2) ∣ n →
        ∃ Φ : KSATFormula n k₀, Φ.InClass d₀ ∧ Φ.IsSatisfiable := by
  refine ⟨by rw [k₀_def]; norm_num, ⟨200, by rw [k₀_def]⟩, by rw [b₀_def]; norm_num,
    d0_degree_ineq, fun n _ _ ↦ ?_⟩
  exact ⟨KSATFormula.emptyFormula n k₀, KSATFormula.emptyFormula_inClass n k₀ d₀,
    KSATFormula.isSatisfiable_emptyFormula n k₀⟩

/-- Formal refutation of `lem: large gadget` (`arxiv_sub3.tex:717–730`): for all `n ≥ 400`,
every formula `Ψ₂ ∈ Φ_{n, 400, d₀}` admits a satisfying assignment `σ ≠ σ⁺` with strictly
fewer than `n / 3` variables set to `false`. -/
theorem lem_large_gadget_disproved {n : ℕ} (hn : k₀ ≤ n) (Ψ₂ : KSATFormula n k₀)
    (hΨ₂ : Ψ₂.InClass d₀) :
    ∃ σ : Fin n → Bool,
      Ψ₂.Satisfies σ ∧ trueCount σ ≠ n ∧ (falseCount σ : ℝ) < (n : ℝ) / b₀ := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hmax : max (p : ℝ) (1 - (p : ℝ)) = 3 / 4 := by dsimp [p]; norm_num
  have hd0_pos : 1 ≤ d₀ := by rw [d₀_def]; exact nat_mul_add_one_pos (by decide)
  have hk0_pos : 1 ≤ k₀ := by rw [k₀_def]; norm_num
  have hlll := (lll_satisfies_lower_bound Ψ₂ hΨ₂ hk0_pos hd0_pos p
    (d0_lll_criterion p hmax)).2
  have htail : (bernoulliHomMeasure (Fin n) p).real {σ | (n : ℝ) / b₀ ≤ (falseCount σ : ℝ)} ≤
      Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := by
    have hch := bernoulliHomMeasure_real_falseCount_ge_le n p (t := 3 / 2) (by norm_num)
      ((n : ℝ) / b₀)
    have hp_eq : (p : ℝ) + (1 - (p : ℝ)) * (3 / 2 : ℝ) = 9 / 8 := by dsimp [p]; norm_num
    rw [hp_eq, b₀_def] at hch
    exact hch.trans (chernoff_9_8_div_3_2_le n)
  have hsing : (bernoulliHomMeasure (Fin n) p).real {allTrue n} ≤
      Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    have hprod : (∏ i : Fin n, if allTrue n i = true then (p : ℝ) else 1 - (p : ℝ)) =
        (3 / 4 : ℝ) ^ n := by
      have hp34 : (p : ℝ) = 3 / 4 := by rfl
      simp only [allTrue_apply, ↓reduceIte, hp34, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod]
    have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    calc (3 / 4 : ℝ) ^ n
      _ ≤ (Real.exp (-(1 / 4 : ℝ))) ^ n := pow_le_pow_left₀ (by norm_num) h34 n
      _ = Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr (by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hn400 : 400 ≤ n := by simpa only [k₀_def] using hn
  have hnot : ¬ ({σ : Fin n → Bool | Ψ₂.Satisfies σ} ⊆
      {allTrue n} ∪ {σ : Fin n → Bool | (n : ℝ) / b₀ ≤ (falseCount σ : ℝ)}) := by
    intro hsub
    have hmono := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := bernoulliHomMeasure (Fin n) p)
        {allTrue n} {σ : Fin n → Bool | (n : ℝ) / b₀ ≤ (falseCount σ : ℝ)})
    linarith [hlll, htail, hsing, exp_tail_gap_400 hn400]
  obtain ⟨σ, hsat, hnot_in⟩ := Set.not_subset.mp hnot
  rw [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_le] at hnot_in
  exact ⟨σ, Set.mem_ofPred_eq.mp hsat,
    fun htc ↦ hnot_in.1 (trueCount_eq_iff_allTrue.mp htc), hnot_in.2⟩

/-- Formal refutation of the symmetric `Ψ₃` half of `lem: large gadget`
(`arxiv_sub3.tex:729–730`): for all `n ≥ 400`, every formula `Ψ₃ ∈ Φ_{n, 400, d₀}` admits a
satisfying assignment `σ ≠ σ⁻` with strictly fewer than `n / 3` variables set to `true`. -/
theorem lem_large_gadget_symm_disproved {n : ℕ} (hn : k₀ ≤ n) (Ψ₃ : KSATFormula n k₀)
    (hΨ₃ : Ψ₃.InClass d₀) :
    ∃ σ : Fin n → Bool,
      Ψ₃.Satisfies σ ∧ falseCount σ ≠ n ∧ (trueCount σ : ℝ) < (n : ℝ) / b₀ := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hmax : max (p : ℝ) (1 - (p : ℝ)) = 3 / 4 := by dsimp [p]; norm_num
  have hd0_pos : 1 ≤ d₀ := by rw [d₀_def]; exact nat_mul_add_one_pos (by decide)
  have hk0_pos : 1 ≤ k₀ := by rw [k₀_def]; norm_num
  have hlll := (lll_satisfies_lower_bound Ψ₃ hΨ₃ hk0_pos hd0_pos p
    (d0_lll_criterion p hmax)).2
  have htail : (bernoulliHomMeasure (Fin n) p).real {σ | (n : ℝ) / b₀ ≤ (trueCount σ : ℝ)} ≤
      Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := by
    have hch := bernoulliHomMeasure_real_trueCount_ge_le n p (t := 3 / 2) (by norm_num)
      ((n : ℝ) / b₀)
    have hp_eq : (p : ℝ) * (3 / 2 : ℝ) + (1 - (p : ℝ)) = 9 / 8 := by dsimp [p]; norm_num
    rw [hp_eq, b₀_def] at hch
    exact hch.trans (chernoff_9_8_div_3_2_le n)
  have hsing : (bernoulliHomMeasure (Fin n) p).real {allFalse n} ≤
      Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    have hprod : (∏ i : Fin n, if allFalse n i = true then (p : ℝ) else 1 - (p : ℝ)) =
        (3 / 4 : ℝ) ^ n := by
      simp [allFalse_apply, p]; norm_num
    rw [hprod]
    have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    calc (3 / 4 : ℝ) ^ n
      _ ≤ (Real.exp (-(1 / 4 : ℝ))) ^ n := pow_le_pow_left₀ (by norm_num) h34 n
      _ = Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(13 / 768 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr (by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hn400 : 400 ≤ n := by simpa only [k₀_def] using hn
  have hnot : ¬ ({σ : Fin n → Bool | Ψ₃.Satisfies σ} ⊆
      {allFalse n} ∪ {σ : Fin n → Bool | (n : ℝ) / b₀ ≤ (trueCount σ : ℝ)}) := by
    intro hsub
    have hmono := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := bernoulliHomMeasure (Fin n) p)
        {allFalse n} {σ : Fin n → Bool | (n : ℝ) / b₀ ≤ (trueCount σ : ℝ)})
    linarith [hlll, htail, hsing, exp_tail_gap_400 hn400]
  obtain ⟨σ, hsat, hnot_in⟩ := Set.not_subset.mp hnot
  rw [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_le] at hnot_in
  exact ⟨σ, Set.mem_ofPred_eq.mp hsat,
    fun hfc ↦ hnot_in.1 (falseCount_eq_iff_allFalse.mp hfc), hnot_in.2⟩

/-- Direct asymptotic negation of `lem: large gadget` (`arxiv_sub3.tex:717–730`) at `(k₀, b₀, d₀)`:
there is no threshold `n₀` beyond which a qualifying gap gadget exists. -/
theorem lem_large_gadget_not_exists :
    ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → k₀ ≤ n → (k₀ / 2) ∣ n →
      ∃ Ψ₂ : KSATFormula n k₀, Ψ₂.InClass d₀ ∧
        (∀ σ : Fin n → Bool, Ψ₂.Satisfies σ →
          trueCount σ = n ∨ (n : ℝ) / b₀ ≤ (falseCount σ : ℝ)) := by
  rintro ⟨n₀, h⟩
  let n := (n₀ + 2) * (k₀ / 2)
  have hn_ge : n₀ ≤ n := by dsimp [n]; rw [k₀_def]; omega
  have hkn : k₀ ≤ n := by dsimp [n]; rw [k₀_def]; omega
  obtain ⟨Ψ₂, hIn, hgap⟩ := h n hn_ge hkn (dvd_mul_left (k₀ / 2) (n₀ + 2))
  obtain ⟨σ, hsat, hne, hlt⟩ := lem_large_gadget_disproved hkn Ψ₂ hIn
  rcases hgap σ hsat with htc | hfc
  · exact hne htc
  · linarith

/-! ### 3. Refutation of the `Remark` on `thm: impossible4` (`arxiv_sub3.tex:207–211`) -/

private lemma d1_degree_ineq :
    (k₁ : ℝ) ^ 3 * (1 + Real.exp 1 / (Real.exp |β₁| - Real.exp 1)) ^ ((k₁ : ℝ) / 2) ≤
      (d₁ : ℝ) := by
  rw [k₁_def, β₁_def, d₁_def]
  have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp |(2 : ℝ)| = Real.exp 1 * Real.exp 1 := by
    rw [abs_of_pos (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hden : 0 < Real.exp 1 - 1 := by linarith
  have hsub_pos : 0 < Real.exp |(2 : ℝ)| - Real.exp 1 := by
    rw [he2]; nlinarith
  have hbase_eq : 1 + Real.exp 1 / (Real.exp |(2 : ℝ)| - Real.exp 1) =
      Real.exp 1 / (Real.exp 1 - 1) := by
    rw [he2]; field_simp [hden.ne', (Real.exp_pos (1 : ℝ)).ne']; ring
  have hbase_le : Real.exp 1 / (Real.exp 1 - 1) ≤ 159 / 100 := by
    rw [div_le_div_iff₀ hden (by norm_num)]; linarith
  have hpow_le : (Real.exp 1 / (Real.exp 1 - 1)) ^ (((800 : ℕ) : ℝ) / 2) ≤
      (159 : ℝ) ^ 400 / (100 : ℝ) ^ 400 := by
    rw [show ((800 : ℕ) : ℝ) / 2 = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le hden.le) hbase_le 400
  have hdiv' : (159 : ℝ) ^ 400 / (100 : ℝ) ^ 400 ≤
      ((159 ^ 400 / 100 ^ 400 + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      pow_div_pow_le_div_add_one (a := 159) (b := 100) (k := 400) (by decide)
  have hcast : ((800 ^ 3 * (159 ^ 400 / 100 ^ 400 + 1) : ℕ) : ℝ) =
      (800 : ℝ) ^ 3 * ((159 ^ 400 / 100 ^ 400 + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hbase_eq, hcast]
  exact mul_le_mul_of_nonneg_left (hpow_le.trans hdiv') (by norm_num)

private lemma d1_lll_criterion (p : unitInterval) (hp : max (p : ℝ) (1 - (p : ℝ)) = 3 / 4) :
    Real.exp 1 * (max (p : ℝ) (1 - (p : ℝ))) ^ k₁ * ((k₁ * d₁ : ℕ) + 1 : ℝ) ≤ 1 := by
  rw [hp, k₁_def]
  have hdiv : ((159 ^ 400 / 100 ^ 400 + 1 : ℕ) : ℝ) ≤ 2 * (159 / 100 : ℝ) ^ 400 := by
    simpa only [Nat.cast_ofNat] using
      div_add_one_le_two_mul_div_pow (a := 159) (b := 100) (k := 400) (by decide) (by decide)
  have hd_le : (d₁ : ℝ) ≤ (800 : ℝ) ^ 3 * (2 * (159 / 100 : ℝ) ^ 400) := by
    rw [d₁_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hkd_le : ((800 * d₁ : ℕ) + 1 : ℝ) ≤
      3 * (800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400 := by
    have h1 : (1 : ℝ) ≤ (800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
    have h800 : (800 : ℝ) * (d₁ : ℝ) ≤ 2 * ((800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400) := by
      calc (800 : ℝ) * (d₁ : ℝ)
        _ ≤ 800 * ((800 : ℝ) ^ 3 * (2 * (159 / 100 : ℝ) ^ 400)) :=
            mul_le_mul_of_nonneg_left hd_le (by norm_num)
        _ = 2 * ((800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400) := by
            rw [← mul_assoc, mul_comm (800 : ℝ) ((800 : ℝ) ^ 3), ← pow_succ,
              mul_left_comm ((800 : ℝ) ^ 4) 2]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc (800 : ℝ) * (d₁ : ℝ) + 1
      _ ≤ 2 * ((800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400) +
            1 * ((800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400) := by
          rw [one_mul]; exact add_le_add h800 h1
      _ = 3 * (800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400 := by
          rw [← add_mul, show (2 : ℝ) + 1 = 3 by norm_num, mul_assoc]
  have hpow_le : (3 / 4 : ℝ) ^ 800 * (159 / 100 : ℝ) ^ 400 ≤ (1 / 2 : ℝ) ^ 57 := by
    have hprod : (3 / 4 : ℝ) ^ 800 * (159 / 100 : ℝ) ^ 400 = (1431 / 1600 : ℝ) ^ 400 := by
      rw [show (800 : ℕ) = 2 * 400 by norm_num, pow_mul, ← mul_pow]
      congr 1; norm_num
    have h910 : (1431 / 1600 : ℝ) ^ 400 ≤ (9 / 10 : ℝ) ^ 400 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 400
    have h57 : (9 / 10 : ℝ) ^ 400 ≤ (1 / 2 : ℝ) ^ 57 := by
      rw [show (400 : ℕ) = 7 * 57 + 1 by norm_num, pow_add, pow_mul, pow_one]
      have h7 : ((9 / 10 : ℝ) ^ 7) ^ 57 ≤ (1 / 2 : ℝ) ^ 57 :=
        pow_le_pow_left₀ (by positivity) (by norm_num) 57
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 57]
    exact hprod.symm ▸ h910.trans h57
  have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 1 * (3 / 4 : ℝ) ^ 800 * ((800 * d₁ : ℕ) + 1 : ℝ)
    _ ≤ 3 * (3 / 4 : ℝ) ^ 800 * (3 * (800 : ℝ) ^ 4 * (159 / 100 : ℝ) ^ 400) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hexp (by positivity)) hkd_le
          (by positivity) (by positivity)
    _ = 9 * (800 : ℝ) ^ 4 * ((3 / 4 : ℝ) ^ 800 * (159 / 100 : ℝ) ^ 400) := by
        rw [mul_assoc, mul_left_comm ((3 / 4 : ℝ) ^ 800) (3 * (800 : ℝ) ^ 4),
          ← mul_assoc (3 : ℝ) (3 * (800 : ℝ) ^ 4),
          show (3 : ℝ) * (3 * (800 : ℝ) ^ 4) = 9 * (800 : ℝ) ^ 4 by norm_num, mul_assoc]
    _ ≤ 9 * (800 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 57 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ 1 := by norm_num

private lemma chernoff_28_pct_le (n : ℕ) :
    (29 / 28 : ℝ) ^ n / (8 / 7 : ℝ) ^ ((7 / 25 : ℝ) * (n : ℝ)) ≤
      Real.exp (-(n : ℝ) / 500) := by
  have hnum : (29 / 28 : ℝ) ^ n = ((29 / 28 : ℝ) ^ 25) ^ ((n : ℝ) / 25) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (29 / 28 : ℝ) 25, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hden : (8 / 7 : ℝ) ^ ((7 / 25 : ℝ) * (n : ℝ)) = ((8 / 7 : ℝ) ^ 7) ^ ((n : ℝ) / 25) := by
    rw [← Real.rpow_natCast (8 / 7 : ℝ) 7, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hnum, hden, ← Real.div_rpow (by positivity) (by positivity)]
  have hrat : (29 / 28 : ℝ) ^ 25 / (8 / 7 : ℝ) ^ 7 ≤ 19 / 20 := by norm_num
  have hexp : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
  calc ((29 / 28 : ℝ) ^ 25 / (8 / 7 : ℝ) ^ 7) ^ ((n : ℝ) / 25)
    _ ≤ (Real.exp (-(1 / 20 : ℝ))) ^ ((n : ℝ) / 25) :=
        Real.rpow_le_rpow (by positivity) (hrat.trans hexp) (by positivity)
    _ = Real.exp (-(n : ℝ) / 500) := by rw [← Real.exp_mul]; congr 1; ring

private lemma bernoulli_3_4_weight_eq {n : ℕ} (p : unitInterval) (hp : (p : ℝ) = 3 / 4)
    (σ : Fin n → Bool) :
    gibbsWeight 2 σ = (4 : ℝ) ^ n * (Real.exp 2 / 3) ^ trueCount σ *
      (bernoulliHomMeasure (Fin n) p).real {σ} := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton, hp,
    show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num]
  have hprod : (∏ i : Fin n, if σ i = true then (3 / 4 : ℝ) else (1 / 4 : ℝ)) =
      (3 / 4 : ℝ) ^ trueCount σ * (1 / 4 : ℝ) ^ falseCount σ := by
    have hf : Finset.univ.filter (fun i : Fin n ↦ ¬ σ i = true) =
        Finset.univ.filter (fun i : Fin n ↦ σ i = false) := by
      ext i; cases σ i <;> simp
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hf, trueCount_def, falseCount_def]
  have hpow4 : (4 : ℝ) ^ n = (4 : ℝ) ^ trueCount σ * (4 : ℝ) ^ falseCount σ := by
    rw [← pow_add]
    exact congrArg ((4 : ℝ) ^ ·) (trueCount_add_falseCount σ).symm
  rw [hprod, hpow4, gibbsWeight_def,
    show (2 : ℝ) * (trueCount σ : ℝ) = (trueCount σ : ℕ) * (2 : ℝ) by ring, Real.exp_nat_mul]
  have hmul : (4 : ℝ) ^ trueCount σ * (4 : ℝ) ^ falseCount σ *
      (Real.exp 2 / 3) ^ trueCount σ * ((3 / 4 : ℝ) ^ trueCount σ * (1 / 4 : ℝ) ^ falseCount σ) =
      ((4 : ℝ) * (Real.exp 2 / 3) * (3 / 4 : ℝ)) ^ trueCount σ *
        ((4 : ℝ) * (1 / 4 : ℝ)) ^ falseCount σ := by
    rw [mul_pow, mul_pow, mul_pow]; ring
  rw [hmul, show (4 : ℝ) * (Real.exp 2 / 3) * (3 / 4 : ℝ) = Real.exp 2 by ring,
    show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_pow, mul_one]

private lemma exp_50_half_le_base :
    Real.exp (101 / 2 : ℝ) ≤ (4 : ℝ) ^ 25 * (Real.exp 2 / 3) ^ 18 := by
  have he1_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he14 : Real.exp 14 < (272 / 100 : ℝ) ^ 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)
  have h14_bound : 2 * Real.exp 14 ≤ (4 : ℝ) ^ 25 / (3 : ℝ) ^ 18 := by
    have hnum : 2 * (272 / 100 : ℝ) ^ 14 ≤ (4 : ℝ) ^ 25 / (3 : ℝ) ^ 18 := by norm_num
    linarith
  have he36_pos : 0 ≤ Real.exp 36 := (Real.exp_pos 36).le
  have h50_bound : 2 * Real.exp 50 ≤ (4 : ℝ) ^ 25 * (Real.exp 2 / 3) ^ 18 := by
    have hmul := mul_le_mul_of_nonneg_right h14_bound he36_pos
    rw [mul_assoc, ← Real.exp_add, show (14 : ℝ) + 36 = 50 by norm_num,
      div_mul_eq_mul_div, show (36 : ℝ) = ((18 : ℕ) : ℝ) * 2 by norm_num,
      Real.exp_nat_mul] at hmul
    calc 2 * Real.exp 50
      _ ≤ (4 : ℝ) ^ 25 * (Real.exp 2) ^ 18 / (3 : ℝ) ^ 18 := hmul
      _ = (4 : ℝ) ^ 25 * (Real.exp 2 / 3) ^ 18 := by rw [div_pow, mul_div_assoc']
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc Real.exp (101 / 2 : ℝ)
    _ = Real.exp (1 / 2 : ℝ) * Real.exp 50 := by
        rw [← Real.exp_add]; congr 1; norm_num
    _ ≤ 2 * Real.exp 50 := mul_le_mul_of_nonneg_right hehalf (Real.exp_pos 50).le
    _ ≤ (4 : ℝ) ^ 25 * (Real.exp 2 / 3) ^ 18 := h50_bound

/-- Non-vacuity witness showing all standing and local hypotheses of `thm: impossible4` hold
jointly for `β₁ = 2`, `k₁ = 800`, `d₁ = 800^3 * (159^400 / 100^400 + 1)`. -/
theorem remark_impossible4_single_assignment_nonvacuous :
    1 < |β₁| ∧ 4 ≤ k₁ ∧ Even k₁ ∧
      (k₁ : ℝ) ^ 3 * (1 + Real.exp 1 / (Real.exp |β₁| - Real.exp 1)) ^ ((k₁ : ℝ) / 2) ≤
        (d₁ : ℝ) ∧
      ∀ n : ℕ, k₁ ≤ n → (k₁ / 2) ∣ n →
        ∃ Φ : KSATFormula n k₁, Φ.InClass d₁ ∧ Φ.IsSatisfiable := by
  refine ⟨by rw [β₁_def, abs_of_pos (by norm_num)]; norm_num, by rw [k₁_def]; norm_num,
    ⟨400, by rw [k₁_def]⟩, d1_degree_ineq, fun n _ _ ↦ ?_⟩
  exact ⟨KSATFormula.emptyFormula n k₁, KSATFormula.emptyFormula_inClass n k₁ d₁,
    KSATFormula.isSatisfiable_emptyFormula n k₁⟩

/-- Formal refutation of the `Remark` on `thm: impossible4` (`arxiv_sub3.tex:207–211`):
for `β₁ = 2`, `k₁ = 800`, `d₁ = 800^3 * (159^400 / 100^400 + 1)`, and EVERY `n ≥ 800`, EVERY
formula `Φ ∈ Φ_{n, k₁, d₁}` is satisfiable and puts exponentially small Gibbs mass
`≤ exp(-n / 100)` on EVERY single assignment `σ₀`. -/
theorem remark_impossible4_single_assignment_disproved {n : ℕ} (hn : k₁ ≤ n)
    (Φ : KSATFormula n k₁) (hΦ : Φ.InClass d₁) (σ₀ : Fin n → Bool) :
    Φ.IsSatisfiable ∧
      gibbsProb Φ β₁ σ₀ ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hmax : max (p : ℝ) (1 - (p : ℝ)) = 3 / 4 := by dsimp [p]; norm_num
  have hd1_pos : 1 ≤ d₁ := by rw [d₁_def]; exact nat_mul_add_one_pos (by decide)
  have hk1_pos : 1 ≤ k₁ := by rw [k₁_def]; norm_num
  obtain ⟨hSat, hlll⟩ := lll_satisfies_lower_bound Φ hΦ hk1_pos hd1_pos p
    (d1_lll_criterion p hmax)
  have hlll' : Real.exp (-(n : ℝ) / 320000) ≤
      (bernoulliHomMeasure (Fin n) p).real {σ | Φ.Satisfies σ} := by
    have hkq : ((k₁ : ℝ) ^ 2) = (800 : ℝ) ^ 2 := by rw [k₁_def]; norm_num
    rwa [show -2 * (n : ℝ) / ((k₁ : ℝ) ^ 2) = -(n : ℝ) / 320000 by rw [hkq]; ring] at hlll
  have htail : (bernoulliHomMeasure (Fin n) p).real
      {σ | (7 / 25 : ℝ) * (n : ℝ) ≤ (falseCount σ : ℝ)} ≤ Real.exp (-(n : ℝ) / 500) := by
    have hch := bernoulliHomMeasure_real_falseCount_ge_le n p (t := 8 / 7) (by norm_num)
      ((7 / 25 : ℝ) * (n : ℝ))
    have hp_eq : (p : ℝ) + (1 - (p : ℝ)) * (8 / 7 : ℝ) = 29 / 28 := by dsimp [p]; norm_num
    rw [hp_eq] at hch
    exact hch.trans (chernoff_28_pct_le n)
  let Good : Set (Fin n → Bool) :=
    {σ | Φ.Satisfies σ ∧ (falseCount σ : ℝ) < (7 / 25 : ℝ) * (n : ℝ)}
  have hn800 : (800 : ℝ) ≤ n := Nat.cast_le.mpr (by simpa only [k₁_def] using hn)
  have hGood_lb : (1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 320000) ≤
      (bernoulliHomMeasure (Fin n) p).real Good := by
    have hsub : {σ : Fin n → Bool | Φ.Satisfies σ} ⊆
        Good ∪ {σ : Fin n → Bool | (7 / 25 : ℝ) * (n : ℝ) ≤ (falseCount σ : ℝ)} := by
      intro σ hsat
      by_cases hlt : (falseCount σ : ℝ) < (7 / 25 : ℝ) * (n : ℝ)
      · exact Or.inl ⟨Set.mem_ofPred_eq.mp hsat, hlt⟩
      · exact Or.inr (Set.mem_ofPred_eq.mpr (not_lt.mp hlt))
    have hmono := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := bernoulliHomMeasure (Fin n) p)
        Good {σ : Fin n → Bool | (7 / 25 : ℝ) * (n : ℝ) ≤ (falseCount σ : ℝ)})
    have h2 : (2 : ℝ) * Real.exp (-(n : ℝ) / 500) ≤ Real.exp (-(n : ℝ) / 320000) := by
      have hlt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) * Real.exp (-(n : ℝ) / 500)
        _ ≤ Real.exp 1 * Real.exp (-(n : ℝ) / 500) :=
            mul_le_mul_of_nonneg_right hlt2.le (Real.exp_pos _).le
        _ = Real.exp (1 - (n : ℝ) / 500) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(n : ℝ) / 320000) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have he2_ge : 1 ≤ Real.exp 2 / 3 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith
  have hwt_lb : ∀ σ ∈ Good, Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) *
      (bernoulliHomMeasure (Fin n) p).real {σ} ≤ gibbsWeight 2 σ := by
    intro σ hσ
    have hfc : (falseCount σ : ℝ) < (7 / 25 : ℝ) * (n : ℝ) := hσ.2
    have htc : (18 / 25 : ℝ) * (n : ℝ) ≤ (trueCount σ : ℝ) := by
      have hsum : (trueCount σ : ℝ) + (falseCount σ : ℝ) = n := by
        exact_mod_cast trueCount_add_falseCount σ
      linarith
    have hpow_ge : (Real.exp 2 / 3) ^ ((18 / 25 : ℝ) * (n : ℝ)) ≤
        (Real.exp 2 / 3) ^ trueCount σ := by
      rw [← Real.rpow_natCast (Real.exp 2 / 3) (trueCount σ)]
      exact Real.rpow_le_rpow_of_exponent_le he2_ge htc
    have hbase_lb : Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) ≤
        (4 : ℝ) ^ n * (Real.exp 2 / 3) ^ ((18 / 25 : ℝ) * (n : ℝ)) := by
      have hlhs : Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) =
          (Real.exp (101 / 2 : ℝ)) ^ ((n : ℝ) / 25) := by
        rw [← Real.exp_mul]; congr 1; ring
      have hrhs : (4 : ℝ) ^ n * (Real.exp 2 / 3) ^ ((18 / 25 : ℝ) * (n : ℝ)) =
          ((4 : ℝ) ^ 25 * (Real.exp 2 / 3) ^ 18) ^ ((n : ℝ) / 25) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (4 : ℝ) n,
          ← Real.rpow_natCast (4 : ℝ) 25, ← Real.rpow_natCast (Real.exp 2 / 3) 18,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)]
        congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hlhs, hrhs]
      exact Real.rpow_le_rpow (Real.exp_pos _).le exp_50_half_le_base (by positivity)
    rw [bernoulli_3_4_weight_eq p (by dsimp [p]) σ]
    calc Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) * (bernoulliHomMeasure (Fin n) p).real {σ}
      _ ≤ ((4 : ℝ) ^ n * (Real.exp 2 / 3) ^ ((18 / 25 : ℝ) * (n : ℝ))) *
          (bernoulliHomMeasure (Fin n) p).real {σ} :=
          mul_le_mul_of_nonneg_right hbase_lb measureReal_nonneg
      _ ≤ ((4 : ℝ) ^ n * (Real.exp 2 / 3) ^ trueCount σ) *
          (bernoulliHomMeasure (Fin n) p).real {σ} :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_ge (by positivity)) measureReal_nonneg
      _ = (4 : ℝ) ^ n * (Real.exp 2 / 3) ^ trueCount σ *
          (bernoulliHomMeasure (Fin n) p).real {σ} := by ring
  have hZ_lb : (1 / 2 : ℝ) * Real.exp (2 * (n : ℝ) + (1 / 50 - 1 / 320000) * (n : ℝ)) ≤
      gibbsPartition Φ 2 := by
    classical
    have hGood_sum : (bernoulliHomMeasure (Fin n) p).real Good =
        ∑ σ : Fin n → Bool, if σ ∈ Good then (bernoulliHomMeasure (Fin n) p).real {σ} else 0 := by
      rw [bernoulliHomMeasure_real_eq_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : σ ∈ Good
      · rw [Set.indicator_of_mem hσ, ite_eq_left_of_eq_true _ _ (eq_true hσ)]
      · rw [Set.indicator_of_notMem hσ, ite_eq_right_of_eq_false _ _ (eq_false hσ)]
    have hpart_ge : ∑ σ : Fin n → Bool, (if σ ∈ Good then gibbsWeight 2 σ else 0) ≤
        gibbsPartition Φ 2 := by
      rw [gibbsPartition_def]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      by_cases hσ : σ ∈ Good
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hσ),
          ite_eq_left_of_eq_true _ _ (eq_true hσ.1)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hσ)]
        split_ifs <;> [exact (gibbsWeight_pos 2 σ).le; exact le_rfl]
    have hsum_ge : Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) *
        (bernoulliHomMeasure (Fin n) p).real Good ≤
        ∑ σ : Fin n → Bool, (if σ ∈ Good then gibbsWeight 2 σ else 0) := by
      rw [hGood_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      by_cases hσ : σ ∈ Good
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hσ),
          ite_eq_left_of_eq_true _ _ (eq_true hσ)]
        exact hwt_lb σ hσ
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hσ),
          ite_eq_right_of_eq_false _ _ (eq_false hσ), mul_zero]
    have hprod : (1 / 2 : ℝ) * Real.exp (2 * (n : ℝ) + (1 / 50 - 1 / 320000) * (n : ℝ)) ≤
        Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) * (bernoulliHomMeasure (Fin n) p).real Good := by
      calc (1 / 2 : ℝ) * Real.exp (2 * (n : ℝ) + (1 / 50 - 1 / 320000) * (n : ℝ))
        _ = Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) *
              ((1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 320000)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (2 * (n : ℝ) + (n : ℝ) / 50) * (bernoulliHomMeasure (Fin n) p).real Good :=
            mul_le_mul_of_nonneg_left hGood_lb (Real.exp_pos _).le
    exact hprod.trans (hsum_ge.trans hpart_ge)
  refine ⟨hSat, ?_⟩
  rw [β₁_def, gibbsProb_def]
  have hnum_le : (if Φ.Satisfies σ₀ then gibbsWeight 2 σ₀ else 0) ≤ Real.exp (2 * (n : ℝ)) := by
    by_cases hσ₀ : Φ.Satisfies σ₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hσ₀), gibbsWeight_def]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by exact_mod_cast trueCount_le σ₀) (by norm_num))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hσ₀)]
      exact (Real.exp_pos _).le
  have hden_pos : 0 < (1 / 2 : ℝ) * Real.exp (2 * (n : ℝ) + (1 / 50 - 1 / 320000) * (n : ℝ)) := by
    positivity
  have hprob_le : (if Φ.Satisfies σ₀ then gibbsWeight 2 σ₀ else 0) / gibbsPartition Φ 2 ≤
      2 * Real.exp (-(1 / 50 - 1 / 320000) * (n : ℝ)) := by
    refine (div_le_div₀ (by positivity) hnum_le hden_pos hZ_lb).trans_eq ?_
    rw [show Real.exp (2 * (n : ℝ)) /
          ((1 / 2 : ℝ) * Real.exp (2 * (n : ℝ) + (1 / 50 - 1 / 320000) * (n : ℝ))) =
          2 * (Real.exp (2 * (n : ℝ)) /
            Real.exp (2 * (n : ℝ) + (1 / 50 - 1 / 320000) * (n : ℝ))) by ring,
      ← Real.exp_sub,
      show 2 * (n : ℝ) - (2 * (n : ℝ) + (1 / 50 - 1 / 320000) * (n : ℝ)) =
        -(1 / 50 - 1 / 320000) * (n : ℝ) by ring]
  refine hprob_le.trans ?_
  have h2_lt : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc 2 * Real.exp (-(1 / 50 - 1 / 320000) * (n : ℝ))
    _ ≤ Real.exp 1 * Real.exp (-(1 / 50 - 1 / 320000) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h2_lt (Real.exp_pos _).le
    _ = Real.exp (1 - (1 / 50 - 1 / 320000) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Direct asymptotic negation of the `Remark` on `thm: impossible4` (`arxiv_sub3.tex:207–211`):
for `(β₁, k₁, d₁)`, no family `Φ_n ∈ Φ_{n, k₁, d₁}` and assignments `σ_n` can achieve
`1 - exp(-c * n) ≤ gibbsProb (Φ_n) β₁ (σ_n)` for any `c > 0`. -/
theorem remark_impossible4_no_dominant_assignment :
    ¬ ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ n : ℕ, n₀ ≤ n → k₁ ≤ n → (k₁ / 2) ∣ n →
        ∃ (Φ : KSATFormula n k₁) (σ₀ : Fin n → Bool),
          Φ.InClass d₁ ∧ 1 - Real.exp (-c * (n : ℝ)) ≤ gibbsProb Φ β₁ σ₀ := by
  rintro ⟨c, n₀, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  let n := (n₀ + m + 4) * (k₁ / 2)
  have hn₀ : n₀ ≤ n := by dsimp [n]; rw [k₁_def]; omega
  have hkn : k₁ ≤ n := by dsimp [n]; rw [k₁_def]; omega
  obtain ⟨Φ, σ₀, hIn, hlb⟩ := h n hn₀ hkn (dvd_mul_left (k₁ / 2) (n₀ + m + 4))
  have hub := (remark_impossible4_single_assignment_disproved hkn Φ hIn σ₀).2
  have hn_pos : (800 : ℝ) ≤ n := Nat.cast_le.mpr (by simpa only [k₁_def] using hkn)
  have hcn : 1 ≤ c * (n : ℝ) := by
    have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr (by dsimp [n]; rw [k₁_def]; omega)
    have h1 : 1 < c * (m : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hm
    exact h1.le.trans (mul_le_mul_of_nonneg_left hm_le hc.le)
  have hexp1 : Real.exp (-c * (n : ℝ)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) ≤ Real.exp (-8) :=
    Real.exp_le_exp.mpr (by linarith)
  have h8 : Real.exp (-8 : ℝ) < 1 - Real.exp (-1 : ℝ) := by
    have h1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have h2 : Real.exp (-8 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      have hpow : (2 : ℝ) < (Real.exp 1) ^ 8 := by
        have hlt : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num : 8 ≠ 0)
        linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
      exact inv_strictAnti₀ (by norm_num) hpow
    linarith
  linarith

end Papers.arxiv_2502_07135
