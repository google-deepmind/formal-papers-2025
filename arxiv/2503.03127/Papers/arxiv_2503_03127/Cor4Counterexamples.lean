module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Ye, Yisheng Song, "Positive Definiteness
   of $4$th Order $3$-Dimensional Symmetric Tensors with entries $-1$, $0$, $1$",
   arXiv:2503.03127 (v1), https://arxiv.org/abs/2503.03127v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03127.Basic

/-!
# Counterexamples for Corollary `\label{cor4}` (Errata 2a and 2b)

Explicit positive-semidefinite symmetric `{-1, 0, 1}` tensors with diagonal `(0, 1, 1)` refuting
two omissions in the literal text of Corollary `\label{cor4}` (`arXiv:2503.03127`,
`main.tex`, lines 2546--2583):

* **Erratum 2a (`erratum2aCounterexample`)**: `T` has a single nonzero edge `t_{0111} = 1`
  (`t_{0222} = t_{1112} = t_{1222} = 0`), `t_{0011} = t_{0022} = t_{1122} = 1`, and zero mixed
  entries. Its quartic form is `x₁²(x₁ + 2x₀)² + 2x₀²x₁² + x₂⁴ + 6x₀²x₂² + 6x₁²x₂² ≥ 0`, yet
  it satisfies none of the literal clauses `(a)`--`(h)` of `\label{cor4}`.
* **Erratum 2b (`erratum2bCounterexample`)**: `T` has all edge entries zero, `t_{0011} =
  t_{1122} = 1`, `t_{0022} = 0`, and unique nonzero mixed entry `t_{0112} = 1`. Its quartic form
  is `x₁⁴ + x₂⁴ + 6x₁²(x₀ + x₂)² ≥ 0`, refuting fixed-index readings of clause `(a_4)` (both
  with `t_{iijk} = ±1` and under the relaxed "two mixed entries zero, `t_{iijj} = t_{iikk} = 1`").

## Main declarations

* `Papers.arxiv_2503_03127.erratum2aCounterexample`,
  `Papers.arxiv_2503_03127.cor4_literal_2a_counterexample`,
  `Papers.arxiv_2503_03127.cor4_literal_2a_not_iff`: refutation of the omitted single-edge case.
* `Papers.arxiv_2503_03127.erratum2bCounterexample`,
  `Papers.arxiv_2503_03127.cor4_literal_2b_counterexample`,
  `Papers.arxiv_2503_03127.cor4_literal_2b_not_iff`: refutation of fixed-index `(a_4)`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

private lemma count_def (idx : Fin 4 → Fin 3) (a : Fin 3) :
    countModeIdx idx a = (if idx 0 = a then 1 else 0) + (if idx 1 = a then 1 else 0) +
      (if idx 2 = a then 1 else 0) + (if idx 3 = a then 1 else 0) := by
  rw [countModeIdx_def, Fin.sum_univ_four]

private lemma fin3_distinct_cases' {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-! ### Erratum 2a: omitted single-edge case (`t_{ijjj} = ±1`) -/

/-- Symmetric 4th-order 3-dimensional tensor in `\mathcal{E}_{4,3}` with diagonal `(0, 1, 1)`,
single nonzero edge `t_{0111} = 1`, pair entries `t_{0011} = t_{0022} = t_{1122} = 1`, and zero
mixed entries. Its quartic form is `x₁²(x₁ + 2x₀)² + 2x₀²x₁² + x₂⁴ + 6x₀²x₂² + 6x₁²x₂² ≥ 0`. -/
def erratum2aCounterexample : CubicTensor 4 3 ℝ := fun idx ↦
  let c0 := countModeIdx idx 0; let c1 := countModeIdx idx 1; let c2 := countModeIdx idx 2
  if c1 = 4 ∨ c2 = 4 then 1
  else if c0 = 1 ∧ c1 = 3 then 1
  else if (c0 = 2 ∧ c1 = 2) ∨ (c0 = 2 ∧ c2 = 2) ∨ (c1 = 2 ∧ c2 = 2) then 1
  else 0

/-- `erratum2aCounterexample` lies in `\mathcal{E}_{4,3}`. -/
theorem erratum2aCounterexample_inSetE : InSetE erratum2aCounterexample := by
  rw [inSetE_iff]
  refine ⟨fun _ _ ↦ by simp only [erratum2aCounterexample, countModeIdx_comp_perm], fun idx ↦ ?_⟩
  simp only [erratum2aCounterexample]; split_ifs <;> simp

/-- `erratum2aCounterexample` has diagonal `(0, 1, 1)`. -/
theorem erratum2aCounterexample_diag :
    erratum2aCounterexample ![0, 0, 0, 0] = 0 ∧ erratum2aCounterexample ![1, 1, 1, 1] = 1 ∧
      erratum2aCounterexample ![2, 2, 2, 2] = 1 := by
  simp [erratum2aCounterexample, count_def]

/-- Evaluating the quartic form of `erratum2aCounterexample` gives an explicit sum of squares. -/
theorem erratum2aCounterexample_homogForm (x : Fin 3 → ℝ) :
    erratum2aCounterexample.homogForm x =
      (x 1 ^ 2 + 2 * x 0 * x 1) ^ 2 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 2 ^ 4 +
        6 * x 0 ^ 2 * x 2 ^ 2 + 6 * x 1 ^ 2 * x 2 ^ 2 := by
  rw [homogForm_three_eq, homogForm_three_eval erratum2aCounterexample_inSetE.isSymmetric]
  simp only [erratum2aCounterexample, count_def]; norm_num; ring

/-- `erratum2aCounterexample` is positive semidefinite. -/
theorem erratum2aCounterexample_isPosSemidef : erratum2aCounterexample.IsPosSemidef := fun x ↦ by
  rw [erratum2aCounterexample_homogForm]; positivity

/-- `erratum2aCounterexample` satisfies the hypotheses of `\label{cor4}`, is positive
semidefinite, and yet fails every edge signature in clauses `(a)`--`(h)` of `\label{cor4}`. -/
theorem cor4_literal_2a_counterexample :
    InSetE erratum2aCounterexample ∧
      ((0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2 ∧
        erratum2aCounterexample ![0, 0, 0, 0] = 0 ∧ erratum2aCounterexample ![1, 1, 1, 1] = 1 ∧
        erratum2aCounterexample ![2, 2, 2, 2] = 1) ∧
      erratum2aCounterexample.IsPosSemidef ∧
      ¬ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        erratum2aCounterexample ![i, i, i, i] = 0 ∧ erratum2aCounterexample ![j, j, j, j] = 1 ∧
        erratum2aCounterexample ![k, k, k, k] = 1 ∧
        erratum2aCounterexample ![i, i, i, j] = 0 ∧ erratum2aCounterexample ![i, i, i, k] = 0 ∧
        ((erratum2aCounterexample ![i, j, j, j] = 0 ∧ erratum2aCounterexample ![j, j, j, k] = 0 ∧
            erratum2aCounterexample ![i, k, k, k] = 0 ∧
            erratum2aCounterexample ![j, k, k, k] = 0) ∨
         (erratum2aCounterexample ![j, j, j, k] = 0 ∧
            (erratum2aCounterexample ![i, j, j, j] * erratum2aCounterexample ![j, k, k, k] *
              erratum2aCounterexample ![i, k, k, k] = -1 ∨
             erratum2aCounterexample ![i, j, j, j] * erratum2aCounterexample ![j, k, k, k] *
              erratum2aCounterexample ![i, k, k, k] = 1)) ∨
         ((erratum2aCounterexample ![j, k, k, k] = -1 ∨
            erratum2aCounterexample ![j, k, k, k] = 1) ∧
            erratum2aCounterexample ![i, j, j, j] = 0 ∧ erratum2aCounterexample ![j, j, j, k] = 0 ∧
            erratum2aCounterexample ![i, k, k, k] = 0) ∨
         (erratum2aCounterexample ![i, j, j, j] = 0 ∧ erratum2aCounterexample ![j, j, j, k] = 0 ∧
            (erratum2aCounterexample ![i, k, k, k] = -1 ∨
             erratum2aCounterexample ![i, k, k, k] = 1) ∧
            (erratum2aCounterexample ![j, k, k, k] = -1 ∨
             erratum2aCounterexample ![j, k, k, k] = 1)) ∨
         ((erratum2aCounterexample ![i, j, j, j] = -1 ∨
            erratum2aCounterexample ![i, j, j, j] = 1) ∧
            (erratum2aCounterexample ![i, k, k, k] = -1 ∨
             erratum2aCounterexample ![i, k, k, k] = 1) ∧
            erratum2aCounterexample ![j, j, j, k] = 0 ∧
            erratum2aCounterexample ![j, k, k, k] = 0) ∨
         ((erratum2aCounterexample ![i, j, j, j] = -1 ∨
            erratum2aCounterexample ![i, j, j, j] = 1) ∧
            (erratum2aCounterexample ![j, k, k, k] = -1 ∨
             erratum2aCounterexample ![j, k, k, k] = 1) ∧
            erratum2aCounterexample ![i, k, k, k] = 0 ∧
            erratum2aCounterexample ![j, j, j, k] = 0) ∨
         ((erratum2aCounterexample ![j, j, j, k] = -1 ∨
            erratum2aCounterexample ![j, j, j, k] = 1) ∧
            erratum2aCounterexample ![j, j, j, k] = erratum2aCounterexample ![j, k, k, k]) ∨
         ((erratum2aCounterexample ![j, j, j, k] = -1 ∨
            erratum2aCounterexample ![j, j, j, k] = 1) ∧
            erratum2aCounterexample ![j, j, j, k] = -erratum2aCounterexample ![j, k, k, k])) := by
  refine ⟨erratum2aCounterexample_inSetE,
    ⟨by decide, by decide, by decide, erratum2aCounterexample_diag⟩,
    erratum2aCounterexample_isPosSemidef, ?_⟩
  rintro ⟨i, j, k, hij, hjk, hik, hi, hj, hk, -, -, hrest⟩
  rcases fin3_distinct_cases' hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [erratum2aCounterexample, count_def] at hi hj hk hrest

/-- The literal `\label{cor4}` statement listing only clauses `(a)`--`(h)` fails over
`\mathcal{E}_{4,3}`: `erratum2aCounterexample` is positive semidefinite yet violates every clause
`(a)`--`(h)` (even when `(a_4)` is quantified over distinct indices). -/
theorem cor4_literal_2a_not_iff :
    ¬ ∀ (T : CubicTensor 4 3 ℝ), InSetE T →
      (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 1 ∧ T ![k, k, k, k] = 1) →
      (T.IsPosSemidef ↔
        ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
          T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 1 ∧ T ![k, k, k, k] = 1 ∧
          T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧
          ((T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
              T ![j, k, k, k] = 0 ∧
              ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
                  T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
               (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                  (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
                  (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
                  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
               (((T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
                 (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
                 (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1)) ∧
                  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
               (∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
                  (T ![a, a, b, c] = -1 ∨ T ![a, a, b, c] = 1) ∧
                  T ![a, b, b, c] = 0 ∧ T ![a, b, c, c] = 0 ∧
                  T ![a, a, b, b] = 1 ∧ T ![a, a, c, c] = 1 ∧
                  (T ![b, b, c, c] = 0 ∨ T ![b, b, c, c] = 1)))) ∨
           (T ![j, j, j, k] = 0 ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧
              T ![i, i, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
              T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] =
                T ![i, j, k, k] * T ![i, j, j, j] ∧
              (T ![i, j, k, k] * T ![i, j, j, j] = -1 ∨
               T ![i, j, k, k] * T ![i, j, j, j] = 1)) ∨
           ((T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
              T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
              ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                  T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
                  (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
               ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, k, k] = 0 ∧
                  T ![i, j, j, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
                  T ![0, 0, 2, 2] = 1) ∨
               (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                  (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧
                  T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
           (T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
              (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧
              (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧
              T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧
              T ![i, i, k, k] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧
              T ![i, j, j, k] = 0 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
           ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
              (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧
              T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
              ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                  (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
                  T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1) ∨
               (T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
                  T ![i, i, j, k] * T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧
                  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
           ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
              (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧
              T ![i, k, k, k] = 0 ∧ T ![j, j, j, k] = 0 ∧
              T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
              (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
              T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
           ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
              T ![j, j, j, k] = T ![j, k, k, k] ∧
              ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
                  T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                  T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
                  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
               ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
                  T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
               (T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧
                  T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
                  T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
                  T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
                  T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
                  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
           ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
              T ![j, j, j, k] = -T ![j, k, k, k] ∧
              ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
                  T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                  T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
                  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
               ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
                  T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
               ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
                  T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                  T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
                  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))))) := by
  intro hall
  obtain ⟨hE, ⟨hij, hjk, hik, hd0, hd1, hd2⟩, hpsd, hnot⟩ := cor4_literal_2a_counterexample
  have hiff := hall erratum2aCounterexample hE ⟨0, 1, 2, hij, hjk, hik, hd0, hd1, hd2⟩
  rcases hiff.mp hpsd with ⟨i, j, k, hij', hjk', hik', hi, hj, hk, h01, h02, hrest⟩
  refine hnot ⟨i, j, k, hij', hjk', hik', hi, hj, hk, h01, h02, ?_⟩
  rcases hrest with ⟨h1, h2, h3, h4, _⟩ | ⟨h1, _, _, _, _, _, h2, h3⟩ | ⟨h1, h2, h3, h4, _⟩ |
      ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · exact Or.inr (Or.inl ⟨h1, by rw [h2]; exact h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))))

/-! ### Erratum 2b: fixed-index clause `(a_4)` -/

/-- Symmetric 4th-order 3-dimensional tensor in `\mathcal{E}_{4,3}` with diagonal `(0, 1, 1)`,
all edge entries zero, `t_{0011} = t_{1122} = 1`, `t_{0022} = 0`, and unique nonzero mixed entry
`t_{0112} = 1`. Its quartic form is `x₁⁴ + x₂⁴ + 6x₁²(x₀ + x₂)² ≥ 0`, refuting fixed-`(i, j, k)`
clause `(a_4)` of `\label{cor4}`. -/
def erratum2bCounterexample : CubicTensor 4 3 ℝ := fun idx ↦
  let c0 := countModeIdx idx 0; let c1 := countModeIdx idx 1; let c2 := countModeIdx idx 2
  if c1 = 4 ∨ c2 = 4 then 1
  else if (c0 = 2 ∧ c1 = 2) ∨ (c1 = 2 ∧ c2 = 2) then 1
  else if c0 = 1 ∧ c1 = 2 ∧ c2 = 1 then 1
  else 0

/-- `erratum2bCounterexample` lies in `\mathcal{E}_{4,3}`. -/
theorem erratum2bCounterexample_inSetE : InSetE erratum2bCounterexample := by
  rw [inSetE_iff]
  refine ⟨fun _ _ ↦ by simp only [erratum2bCounterexample, countModeIdx_comp_perm], fun idx ↦ ?_⟩
  simp only [erratum2bCounterexample]; split_ifs <;> simp

/-- `erratum2bCounterexample` has diagonal `(0, 1, 1)`. -/
theorem erratum2bCounterexample_diag :
    erratum2bCounterexample ![0, 0, 0, 0] = 0 ∧ erratum2bCounterexample ![1, 1, 1, 1] = 1 ∧
      erratum2bCounterexample ![2, 2, 2, 2] = 1 := by
  simp [erratum2bCounterexample, count_def]

/-- Evaluating the quartic form of `erratum2bCounterexample` gives `x₁⁴ + x₂⁴ + 6x₁²(x₀ + x₂)²`. -/
theorem erratum2bCounterexample_homogForm (x : Fin 3 → ℝ) :
    erratum2bCounterexample.homogForm x =
      x 1 ^ 4 + x 2 ^ 4 + 6 * x 1 ^ 2 * (x 0 + x 2) ^ 2 := by
  rw [homogForm_three_eq, homogForm_three_eval erratum2bCounterexample_inSetE.isSymmetric]
  simp only [erratum2bCounterexample, count_def]; norm_num; ring

/-- `erratum2bCounterexample` is positive semidefinite. -/
theorem erratum2bCounterexample_isPosSemidef : erratum2bCounterexample.IsPosSemidef := fun x ↦ by
  rw [erratum2bCounterexample_homogForm]; positivity

/-- `erratum2bCounterexample` satisfies the hypotheses of `\label{cor4}`, is positive
semidefinite, and yet fails the literal fixed-`(i, j, k)` condition `(a)`--`(h)` (even with the
single-edge repair `(i)` included and even if `(a_4)` only requires two of `{t_{iijk}, t_{ijjk},
t_{ijkk}}` to be `0` and `t_{iijj} = t_{iikk} = 1` at the fixed `(i, j, k)`). -/
theorem cor4_literal_2b_counterexample :
    InSetE erratum2bCounterexample ∧
      ((0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2 ∧
        erratum2bCounterexample ![0, 0, 0, 0] = 0 ∧ erratum2bCounterexample ![1, 1, 1, 1] = 1 ∧
        erratum2bCounterexample ![2, 2, 2, 2] = 1) ∧
      erratum2bCounterexample.IsPosSemidef ∧
      ¬ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        erratum2bCounterexample ![i, i, i, i] = 0 ∧ erratum2bCounterexample ![j, j, j, j] = 1 ∧
        erratum2bCounterexample ![k, k, k, k] = 1 ∧
        ((erratum2bCounterexample ![0, 0, 1, 2] = 1 ∧
            erratum2bCounterexample ![0, 1, 1, 2] = 1 ∧
            erratum2bCounterexample ![0, 1, 2, 2] = 1) ∨
         (erratum2bCounterexample ![0, 0, 1, 2] = 0 ∧
            erratum2bCounterexample ![0, 1, 1, 2] = 0 ∧
            erratum2bCounterexample ![0, 1, 2, 2] = 0) ∨
         (((erratum2bCounterexample ![0, 0, 1, 2] = -1 ∧
              erratum2bCounterexample ![0, 1, 1, 2] = -1 ∧
              erratum2bCounterexample ![0, 1, 2, 2] = 1) ∨
             (erratum2bCounterexample ![0, 0, 1, 2] = -1 ∧
              erratum2bCounterexample ![0, 1, 1, 2] = 1 ∧
              erratum2bCounterexample ![0, 1, 2, 2] = -1) ∨
             (erratum2bCounterexample ![0, 0, 1, 2] = 1 ∧
              erratum2bCounterexample ![0, 1, 1, 2] = -1 ∧
              erratum2bCounterexample ![0, 1, 2, 2] = -1))) ∨
         ((((erratum2bCounterexample ![i, i, j, k] = -1 ∨
                erratum2bCounterexample ![i, i, j, k] = 1) ∧
              erratum2bCounterexample ![i, j, j, k] = 0 ∧
              erratum2bCounterexample ![i, j, k, k] = 0) ∨
             (erratum2bCounterexample ![i, i, j, k] = 0 ∧
              (erratum2bCounterexample ![i, j, j, k] = -1 ∨
                erratum2bCounterexample ![i, j, j, k] = 1) ∧
              erratum2bCounterexample ![i, j, k, k] = 0) ∨
             (erratum2bCounterexample ![i, i, j, k] = 0 ∧
              erratum2bCounterexample ![i, j, j, k] = 0 ∧
              (erratum2bCounterexample ![i, j, k, k] = -1 ∨
                erratum2bCounterexample ![i, j, k, k] = 1))) ∧
            erratum2bCounterexample ![i, i, j, j] = 1 ∧
            erratum2bCounterexample ![i, i, k, k] = 1) ∨
         (erratum2bCounterexample ![i, j, j, j] = -1 ∨
            erratum2bCounterexample ![i, j, j, j] = 1) ∨
         (erratum2bCounterexample ![i, k, k, k] = -1 ∨
            erratum2bCounterexample ![i, k, k, k] = 1) ∨
         (erratum2bCounterexample ![j, j, j, k] = -1 ∨
            erratum2bCounterexample ![j, j, j, k] = 1) ∨
         (erratum2bCounterexample ![j, k, k, k] = -1 ∨
            erratum2bCounterexample ![j, k, k, k] = 1)) := by
  refine ⟨erratum2bCounterexample_inSetE,
    ⟨by decide, by decide, by decide, erratum2bCounterexample_diag⟩,
    erratum2bCounterexample_isPosSemidef, ?_⟩
  rintro ⟨i, j, k, hij, hjk, hik, hi, hj, hk, hrest⟩
  rcases fin3_distinct_cases' hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [erratum2bCounterexample, count_def] at hi hj hk hrest

/-- The literal `\label{cor4}` statement with fixed-`(i, j, k)` clause `(a_4)` fails over
`\mathcal{E}_{4,3}` (even if the omitted single-edge clause `(i)` is supplied):
`erratum2bCounterexample` is positive semidefinite yet violates every literal disjunct. -/
theorem cor4_literal_2b_not_iff :
    ¬ ∀ (T : CubicTensor 4 3 ℝ), InSetE T →
      (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 1 ∧ T ![k, k, k, k] = 1) →
      (T.IsPosSemidef ↔
        ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
          T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 1 ∧ T ![k, k, k, k] = 1 ∧
          T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧
          ((T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
              T ![j, k, k, k] = 0 ∧
              ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
                  T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
               (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
                  (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
                  (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
                  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
               (((T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
                 (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
                 (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1)) ∧
                  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
               ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
                  T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
                  T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧
                  (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)))) ∨
           (T ![j, j, j, k] = 0 ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧
              T ![i, i, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
              T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] =
                T ![i, j, k, k] * T ![i, j, j, j] ∧
              (T ![i, j, k, k] * T ![i, j, j, j] = -1 ∨
               T ![i, j, k, k] * T ![i, j, j, j] = 1)) ∨
           ((T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
              T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0) ∨
           (T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
              (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧
              (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1)) ∨
           ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
              (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1)) ∨
           ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
              (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1)) ∨
           ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
              T ![j, j, j, k] = T ![j, k, k, k]) ∨
           ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
              T ![j, j, j, k] = -T ![j, k, k, k]) ∨
           ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
              T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0))) := by
  intro hall
  obtain ⟨hE, ⟨hij, hjk, hik, hd0, hd1, hd2⟩, hpsd, hnot⟩ := cor4_literal_2b_counterexample
  have hiff := hall erratum2bCounterexample hE ⟨0, 1, 2, hij, hjk, hik, hd0, hd1, hd2⟩
  rcases hiff.mp hpsd with ⟨i, j, k, hij', hjk', hik', hi, hj, hk, -, -, hrest⟩
  refine hnot ⟨i, j, k, hij', hjk', hik', hi, hj, hk, ?_⟩
  rcases hrest with ⟨_, _, _, _, ha1 | ha2 | ha3 | ⟨ha4a, ha4b, ha4c, p1, p2, _⟩⟩ |
      ⟨_, _, _, _, _, _, hb⟩ | ⟨hc, _⟩ | ⟨_, _, hd, _⟩ | ⟨he, _⟩ | ⟨hf, _⟩ | ⟨hg, _⟩ |
      ⟨hh, _⟩ | ⟨hi', _⟩
  · exact Or.inl ⟨ha1.1, ha1.2.1, ha1.2.2.1⟩
  · exact Or.inr (Or.inl ⟨ha2.1, ha2.2.1, ha2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ha3.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨ha4a, ha4b, ha4c⟩, p1, p2⟩)))
  · exfalso
    have he' :
        erratum2bCounterexample ![i, j, j, j] * erratum2bCounterexample ![i, j, k, k] = 0 := by
      rcases fin3_distinct_cases' hij' hjk' hik' with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [erratum2bCounterexample, count_def]
    rcases hb.2 with h | h <;> linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi'))))

end Papers.arxiv_2503_03127
