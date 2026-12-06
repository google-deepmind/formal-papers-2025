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
public import Papers.arxiv_2503_03127.Cor4Augment

/-!
# Necessity Refutation Witnesses for Corollary `\label{cor4}`

Explicit negative quartic-form witnesses on normalized `(0, 1, 1)`-diagonal tensors in
`\mathcal{E}_{4,3}` eliminating all non-PSD structural branches produced when applying
`cor2`, `th3_13`, and `th3_14` to the augmented tensor `addDiag0 U` (`arXiv:2503.03127`,
`main.tex`, lines 2587--2641).

## Main declarations

* `Papers.arxiv_2503_03127.cor4_refute_8b2`, `cor4_refute_9c1`, `cor4_refute_9a2_102`,
  `cor4_refute_9a3_1_102`, `cor4_refute_9a3_2_102`, `cor4_refute_9b2_210`,
  `cor4_refute_9b3_210`, `cor4_refute_10b_102`, `cor4_refute_10b_210`,
  `cor4_refute_10d_102`, `cor4_refute_th3_13_a2neg`, `cor4_refute_th3_14_c2`,
  `cor4_refute_th3_14_e1`, `cor4_refute_th3_14_e2`: refutations of all non-PSD necessity cases.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

private lemma refute_cor4_eval {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (e10 e20 e12 e21 p01 p02 p12 m0 m1 m2 : ℝ)
    (he10 : U ![0, 1, 1, 1] = e10) (he20 : U ![0, 2, 2, 2] = e20)
    (he12 : U ![1, 1, 1, 2] = e12) (he21 : U ![1, 2, 2, 2] = e21)
    (hp01 : U ![0, 0, 1, 1] = p01) (hp02 : U ![0, 0, 2, 2] = p02) (hp12 : U ![1, 1, 2, 2] = p12)
    (hm0 : U ![0, 0, 1, 2] = m0) (hm1 : U ![0, 1, 1, 2] = m1) (hm2 : U ![0, 1, 2, 2] = m2)
    (x0 x1 x2 : ℝ)
    (hlt : x1 ^ 4 + x2 ^ 4 + 4 * e10 * x0 * x1 ^ 3 + 4 * e20 * x0 * x2 ^ 3 +
      4 * e12 * x1 ^ 3 * x2 + 4 * e21 * x1 * x2 ^ 3 +
      6 * (p01 * x0 ^ 2 * x1 ^ 2 + p02 * x0 ^ 2 * x2 ^ 2 + p12 * x1 ^ 2 * x2 ^ 2) +
      12 * (m0 * x0 ^ 2 * x1 * x2 + m1 * x0 * x1 ^ 2 * x2 + m2 * x0 * x1 * x2 ^ 2) < 0) :
    False := by
  have hf := cor4_reindexed_form hU.isSymmetric hu0 hu1 hu2 ue01 ue02 ![x0, x1, x2]
  have hx0 : (![x0, x1, x2] : Fin 3 → ℝ) 0 = x0 := rfl
  have hx1 : (![x0, x1, x2] : Fin 3 → ℝ) 1 = x1 := rfl
  have hx2 : (![x0, x1, x2] : Fin 3 → ℝ) 2 = x2 := rfl
  rw [hx0, hx1, hx2, he10, he20, he12, he21, hp01, hp02, hp12, hm0, hm1, hm2] at hf
  exact not_isPosSemidef_of_homogForm_neg (by rw [hf]; exact hlt) hUpsd

private lemma sq_one_of_or {a : ℝ} (ha : a = -1 ∨ a = 1) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma mul_sq_eq_one {a b : ℝ}
    (hprod : a * b = 1) (ha : a ^ 2 = 1) : b = a := by
  linear_combination a * hprod - b * ha

private lemma mul3_eq_one_last {a b c : ℝ} (hprod : a * b * c = 1)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) : c = a * b := by
  linear_combination a * b * hprod - c * b ^ 2 * ha - c * hb

/-- Refutes the non-PSD branch `8b2` from `Th3_8Condition` on `addDiag0 U`. -/
theorem cor4_refute_8b2 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1)
    (he12 : U ![1, 1, 1, 2] = 0)
    (hprod : U ![0, 1, 1, 1] * U ![1, 2, 2, 2] * U ![0, 2, 2, 2] = 1)
    (hm0 : -(U ![0, 0, 1, 2] * U ![1, 2, 2, 2]) = 1)
    (hm1 : -(U ![0, 1, 1, 2] * U ![0, 2, 2, 2]) = 1)
    (hm2 : U ![0, 1, 2, 2] = 0)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have sa := sq_one_of_or he10; have sb := sq_one_of_or he20
  have he21 : U ![1, 2, 2, 2] = U ![0, 1, 1, 1] * U ![0, 2, 2, 2] :=
    mul3_eq_one_last (by linarith) sa sb
  have sc := sq_one_of_or (show U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1 by
    rcases he10 with a | a <;> rcases he20 with b | b <;> rw [he21, a, b] <;> norm_num)
  have hm0v : U ![0, 0, 1, 2] = -(U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) := by
    have : U ![0, 0, 1, 2] = -U ![1, 2, 2, 2] := by
      linear_combination -U ![1, 2, 2, 2] * hm0 - U ![0, 0, 1, 2] * sc
    rw [this, he21]
  have hm1v : U ![0, 1, 1, 2] = -U ![0, 2, 2, 2] := by
    linear_combination -U ![0, 2, 2, 2] * hm1 - U ![0, 1, 1, 2] * sb
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ _ 0 (U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) 1 1 1
    (-(U ![0, 1, 1, 1] * U ![0, 2, 2, 2])) (-U ![0, 2, 2, 2]) 0
    rfl rfl he12 he21 hp01 hp02 hp12 hm0v hm1v hm2 (-4) (-U ![0, 1, 1, 1]) (-U ![0, 2, 2, 2]) ?_
  rcases he10 with a | a <;> rcases he20 with b | b <;> rw [a, b] <;> norm_num

/-- Refutes the non-PSD branch `9c1` from `Th3_9Condition` on `addDiag0 U`. -/
theorem cor4_refute_9c1 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he12 : U ![1, 1, 1, 2] = -1 ∨ U ![1, 1, 1, 2] = 1)
    (he20 : U ![0, 2, 2, 2] = 0) (he21 : U ![1, 2, 2, 2] = 0)
    (hm1 : U ![0, 1, 1, 1] * U ![1, 1, 1, 2] * U ![0, 1, 1, 2] = 1)
    (hm2 : U ![0, 1, 1, 1] * U ![0, 1, 2, 2] = 1)
    (hm0 : U ![1, 1, 1, 2] * U ![0, 0, 1, 2] = 1)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have sa := sq_one_of_or he10; have sb := sq_one_of_or he12
  have hm1v : U ![0, 1, 1, 2] = U ![0, 1, 1, 1] * U ![1, 1, 1, 2] :=
    mul3_eq_one_last hm1 sa sb
  have hm2v : U ![0, 1, 2, 2] = U ![0, 1, 1, 1] := by
    linear_combination U ![0, 1, 1, 1] * hm2 - U ![0, 1, 2, 2] * sa
  have hm0v : U ![0, 0, 1, 2] = U ![1, 1, 1, 2] := by
    linear_combination U ![1, 1, 1, 2] * hm0 - U ![0, 0, 1, 2] * sb
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ 0 _ 0 1 1 1 (U ![1, 1, 1, 2]) (U ![0, 1, 1, 1] * U ![1, 1, 1, 2]) (U ![0, 1, 1, 1])
    rfl he20 rfl he21 hp01 hp02 hp12 hm0v hm1v hm2v (-2) (U ![0, 1, 1, 1])
    (-(U ![0, 1, 1, 1] * U ![1, 1, 1, 2])) ?_
  rcases he10 with a | a <;> rcases he12 with b | b <;> rw [a, b] <;> norm_num

/-- Refutes the non-PSD branch `(1, 0, 2)`-`9a2` (negative product) on `addDiag0 U`. -/
theorem cor4_refute_9a2_102 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1)
    (he12 : U ![1, 1, 1, 2] = 0) (he21 : U ![1, 2, 2, 2] = 0)
    (hm0 : U ![0, 0, 1, 2] * U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = -1)
    (hm1 : U ![0, 1, 1, 2] = 0) (hm2 : U ![0, 1, 2, 2] = 0)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have sa := sq_one_of_or he10; have sb := sq_one_of_or he20
  have hm0v : U ![0, 0, 1, 2] = -(U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) := by
    linear_combination U ![0, 1, 1, 1] * U ![0, 2, 2, 2] * hm0 -
      U ![0, 0, 1, 2] * U ![0, 2, 2, 2] ^ 2 * sa - U ![0, 0, 1, 2] * sb
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ _ 0 0 1 1 1 (-(U ![0, 1, 1, 1] * U ![0, 2, 2, 2])) 0 0
    rfl rfl he12 he21 hp01 hp02 hp12 hm0v hm1 hm2 (-2) (U ![0, 1, 1, 1]) (U ![0, 2, 2, 2]) ?_
  rcases he10 with a | a <;> rcases he20 with b | b <;> rw [a, b] <;> norm_num

/-- Refutes the non-PSD branch `(1, 0, 2)`-`9a3_1` from `Th3_9Condition` on `addDiag0 U`. -/
theorem cor4_refute_9a3_1_102 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1)
    (he12 : U ![1, 1, 1, 2] = 0) (he21 : U ![1, 2, 2, 2] = 0)
    (hm0 : -(U ![0, 1, 1, 1] * U ![0, 2, 2, 2] * U ![0, 0, 1, 2]) = 1)
    (hm1 : U ![0, 1, 1, 2] * U ![0, 2, 2, 2] = -1) (hm2 : U ![0, 1, 2, 2] = 0)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have sa := sq_one_of_or he10; have sb := sq_one_of_or he20
  have hm0v : U ![0, 0, 1, 2] = -(U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) := by
    rw [← neg_mul]
    exact mul3_eq_one_last (by linarith) (by linear_combination sa) sb
  have hm1v : U ![0, 1, 1, 2] = -U ![0, 2, 2, 2] := by
    linear_combination U ![0, 2, 2, 2] * hm1 - U ![0, 1, 1, 2] * sb
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ _ 0 0 1 1 1 (-(U ![0, 1, 1, 1] * U ![0, 2, 2, 2])) (-U ![0, 2, 2, 2]) 0
    rfl rfl he12 he21 hp01 hp02 hp12 hm0v hm1v hm2 (-3) (-U ![0, 1, 1, 1]) (-U ![0, 2, 2, 2]) ?_
  rcases he10 with a | a <;> rcases he20 with b | b <;> rw [a, b] <;> norm_num

/-- Refutes the non-PSD branch `(1, 0, 2)`-`9a3_2` from `Th3_9Condition` on `addDiag0 U`. -/
theorem cor4_refute_9a3_2_102 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1)
    (he12 : U ![1, 1, 1, 2] = 0) (he21 : U ![1, 2, 2, 2] = 0)
    (hm0 : -(U ![0, 1, 1, 1] * U ![0, 2, 2, 2] * U ![0, 0, 1, 2]) = 1)
    (hm2 : U ![0, 1, 2, 2] * U ![0, 1, 1, 1] = -1) (hm1 : U ![0, 1, 1, 2] = 0)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have sa := sq_one_of_or he10; have sb := sq_one_of_or he20
  have hm0v : U ![0, 0, 1, 2] = -(U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) := by
    rw [← neg_mul]
    exact mul3_eq_one_last (by linarith) (by linear_combination sa) sb
  have hm2v : U ![0, 1, 2, 2] = -U ![0, 1, 1, 1] := by
    linear_combination U ![0, 1, 1, 1] * hm2 - U ![0, 1, 2, 2] * sa
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ _ 0 0 1 1 1 (-(U ![0, 1, 1, 1] * U ![0, 2, 2, 2])) 0 (-U ![0, 1, 1, 1])
    rfl rfl he12 he21 hp01 hp02 hp12 hm0v hm1 hm2v (-3) (-U ![0, 1, 1, 1]) (-U ![0, 2, 2, 2]) ?_
  rcases he10 with a | a <;> rcases he20 with b | b <;> rw [a, b] <;> norm_num

/-- Refutes the non-PSD branch `(2, 1, 0)`-`9b2` from `Th3_9Condition` on `addDiag0 U`. -/
theorem cor4_refute_9b2_210 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he21 : U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1)
    (he20 : U ![0, 2, 2, 2] = 0) (he12 : U ![1, 1, 1, 2] = 0)
    (hm0 : U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1)
    (hm1 : U ![0, 1, 1, 2] = 0) (hm2 : U ![0, 1, 2, 2] = 0)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  by_cases hdm : U ![1, 2, 2, 2] * U ![0, 0, 1, 2] = -1
  · refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
      _ 0 0 _ 1 1 1 _ 0 0 rfl he20 he12 rfl hp01 hp02 hp12 rfl hm1 hm2
      (-4) (U ![0, 1, 1, 1]) (-(U ![0, 1, 1, 1] * U ![0, 0, 1, 2])) ?_
    rcases he10 with a | a <;> rcases he21 with d | d <;> rcases hm0 with m | m
    all_goals simp only [a, d, m] at hdm ⊢
    all_goals first | (norm_num at hdm; done) | norm_num
  · refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
      _ 0 0 _ 1 1 1 _ 0 0 rfl he20 he12 rfl hp01 hp02 hp12 rfl hm1 hm2
      (-2) (U ![0, 1, 1, 1]) (-(U ![0, 1, 1, 1] * U ![0, 0, 1, 2])) ?_
    rcases he10 with a | a <;> rcases he21 with d | d <;> rcases hm0 with m | m
    all_goals simp only [a, d, m] at hdm ⊢
    all_goals first | (exfalso; apply hdm; norm_num; done) | norm_num

/-- Refutes the non-PSD branch `(2, 1, 0)`-`9b3` from `Th3_9Condition` on `addDiag0 U`. -/
theorem cor4_refute_9b3_210 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he21 : U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1)
    (he20 : U ![0, 2, 2, 2] = 0) (he12 : U ![1, 1, 1, 2] = 0)
    (hm1 : -(U ![0, 1, 1, 1] * U ![1, 2, 2, 2] * U ![0, 1, 1, 2]) = 1)
    (hm0 : -(U ![0, 0, 1, 2] * U ![1, 2, 2, 2]) = 1) (hm2 : U ![0, 1, 2, 2] = 0)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have sa := sq_one_of_or he10; have sd := sq_one_of_or he21
  have hm1v : U ![0, 1, 1, 2] = -(U ![0, 1, 1, 1] * U ![1, 2, 2, 2]) := by
    rw [← neg_mul]
    exact mul3_eq_one_last (by linarith) (by linear_combination sa) sd
  have hm0v : U ![0, 0, 1, 2] = -U ![1, 2, 2, 2] := by
    linear_combination -U ![1, 2, 2, 2] * hm0 - U ![0, 0, 1, 2] * sd
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ 0 0 _ 1 1 1 (-U ![1, 2, 2, 2]) (-(U ![0, 1, 1, 1] * U ![1, 2, 2, 2])) 0
    rfl he20 he12 rfl hp01 hp02 hp12 hm0v hm1v hm2
    (-2) (-U ![0, 1, 1, 1]) (-(U ![0, 1, 1, 1] * U ![1, 2, 2, 2])) ?_
  rcases he10 with a | a <;> rcases he21 with d | d <;> rw [a, d] <;> norm_num

/-- Refutes the non-PSD branch `(1, 0, 2)`-`10b` from `Th3_10Condition` on `addDiag0 U`. -/
theorem cor4_refute_10b_102 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he20 : U ![0, 2, 2, 2] = 0) (he12 : U ![1, 1, 1, 2] = 0) (he21 : U ![1, 2, 2, 2] = 0)
    (hm2 : U ![0, 1, 2, 2] = 0)
    (hprod : U ![0, 1, 1, 2] * U ![0, 0, 1, 2] * U ![0, 1, 1, 1] = 1)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have hm0_pm : U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at hprod
  have sa := sq_one_of_or he10; have sm0 := sq_one_of_or hm0_pm
  have hm1v : U ![0, 1, 1, 2] = U ![0, 1, 1, 1] * U ![0, 0, 1, 2] := by
    linear_combination U ![0, 0, 1, 2] * U ![0, 1, 1, 1] * hprod -
      U ![0, 1, 1, 2] * U ![0, 1, 1, 1] ^ 2 * sm0 - U ![0, 1, 1, 2] * sa
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ 0 0 0 1 1 1 _ (U ![0, 1, 1, 1] * U ![0, 0, 1, 2]) 0
    rfl he20 he12 he21 hp01 hp02 hp12 rfl hm1v hm2
    (-2) (-U ![0, 1, 1, 1]) (U ![0, 1, 1, 1] * U ![0, 0, 1, 2]) ?_
  rcases he10 with a | a <;> rcases hm0_pm with m | m <;> rw [a, m] <;> norm_num

/-- Refutes the non-PSD branch `(2, 1, 0)`-`10b` from `Th3_10Condition` on `addDiag0 U`. -/
theorem cor4_refute_10b_210 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he21 : U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1)
    (he10 : U ![0, 1, 1, 1] = 0) (he20 : U ![0, 2, 2, 2] = 0) (he12 : U ![1, 1, 1, 2] = 0)
    (hm0 : U ![0, 0, 1, 2] = 0)
    (hprod : U ![0, 1, 2, 2] * U ![0, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have hm1_pm : U ![0, 1, 1, 2] = -1 ∨ U ![0, 1, 1, 2] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at hprod
  have sd := sq_one_of_or he21; have sm1 := sq_one_of_or hm1_pm
  have hm2v : U ![0, 1, 2, 2] = U ![1, 2, 2, 2] * U ![0, 1, 1, 2] := by
    linear_combination U ![0, 1, 1, 2] * U ![1, 2, 2, 2] * hprod -
      U ![0, 1, 2, 2] * U ![1, 2, 2, 2] ^ 2 * sm1 - U ![0, 1, 2, 2] * sd
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    0 0 0 _ 1 1 1 0 _ (U ![1, 2, 2, 2] * U ![0, 1, 1, 2])
    he10 he20 he12 rfl hp01 hp02 hp12 hm0 rfl hm2v
    (-3) (4 * U ![1, 2, 2, 2] * U ![0, 1, 1, 2]) (3 * U ![0, 1, 1, 2]) ?_
  rcases he21 with d | d <;> rcases hm1_pm with m | m <;> rw [d, m] <;> norm_num

/-- Refutes the non-PSD branch `(1, 0, 2)`-`10d` from `Th3_10Condition` on `addDiag0 U`. -/
theorem cor4_refute_10d_102 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (he20 : U ![0, 2, 2, 2] = 0) (he12 : U ![1, 1, 1, 2] = 0) (he21 : U ![1, 2, 2, 2] = 0)
    (hm1 : U ![0, 1, 1, 2] = 0) (hm2 : U ![0, 1, 2, 2] = 0)
    (hm0 : U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ 0 0 0 1 1 1 _ 0 0 rfl he20 he12 he21 hp01 hp02 hp12 rfl hm1 hm2
    (-3) (U ![0, 1, 1, 1]) (-(U ![0, 1, 1, 1] * U ![0, 0, 1, 2])) ?_
  rcases he10 with a | a <;> rcases hm0 with m | m <;> rw [a, m] <;> norm_num

/-- Refutes the non-PSD `(a2-)` branch from `th3_13` when `(p01, p02) ≠ (1, 1)`. -/
theorem cor4_refute_th3_13_a2neg {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = 0) (he20 : U ![0, 2, 2, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hm0 : U ![0, 0, 1, 2] * U ![1, 1, 1, 2] = -1)
    (hm1 : U ![0, 1, 1, 2] = 0) (hm2 : U ![0, 1, 2, 2] = 0)
    (hp12 : U ![1, 1, 2, 2] = 1)
    (hp0 : (U ![0, 0, 1, 1] = 1 ∧ U ![0, 0, 2, 2] = 0) ∨
      (U ![0, 0, 1, 1] = 0 ∧ U ![0, 0, 2, 2] = 1)) : False := by
  have he12 : U ![1, 1, 1, 2] = -1 ∨ U ![1, 1, 1, 2] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at he12_prod
  have sc := sq_one_of_or he12
  have he21 : U ![1, 2, 2, 2] = U ![1, 1, 1, 2] :=
    mul_sq_eq_one he12_prod sc
  have hm0v : U ![0, 0, 1, 2] = -U ![1, 1, 1, 2] := by
    linear_combination U ![1, 1, 1, 2] * hm0 - U ![0, 0, 1, 2] * sc
  rcases hp0 with ⟨hp01, hp02⟩ | ⟨hp01, hp02⟩
  · refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
      0 0 _ _ 1 0 1 (-U ![1, 1, 1, 2]) 0 0
      he10 he20 rfl he21 hp01 hp02 hp12 hm0v hm1 hm2 (-2) (-1) (-U ![1, 1, 1, 2]) ?_
    rcases he12 with c | c <;> rw [c] <;> norm_num
  · refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
      0 0 _ _ 0 1 1 (-U ![1, 1, 1, 2]) 0 0
      he10 he20 rfl he21 hp01 hp02 hp12 hm0v hm1 hm2 (-2) (-1) (-U ![1, 1, 1, 2]) ?_
    rcases he12 with c | c <;> rw [c] <;> norm_num

/-- Refutes the non-PSD branch `(c2)` from `th3_14` on `addDiag0 U`. -/
theorem cor4_refute_th3_14_c2 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1) (he20 : U ![0, 2, 2, 2] = 0)
    (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1)
    (hm0 : U ![0, 0, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hm1 : U ![0, 1, 1, 2] = 0) (hm2 : U ![0, 1, 2, 2] = 0)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have he21 : U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at he12_prod
  have sd := sq_one_of_or he21
  have he12 : U ![1, 1, 1, 2] = -U ![1, 2, 2, 2] := by
    linear_combination U ![1, 2, 2, 2] * he12_prod - U ![1, 1, 1, 2] * sd
  have hm0v : U ![0, 0, 1, 2] = U ![1, 2, 2, 2] := by
    linear_combination U ![1, 2, 2, 2] * hm0 - U ![0, 0, 1, 2] * sd
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ 0 (-U ![1, 2, 2, 2]) _ 1 1 1 (U ![1, 2, 2, 2]) 0 0
    rfl he20 he12 rfl hp01 hp02 hp12 hm0v hm1 hm2
    (-3) (U ![0, 1, 1, 1]) (-(U ![0, 1, 1, 1] * U ![1, 2, 2, 2])) ?_
  rcases he10 with a | a <;> rcases he21 with d | d <;> rw [a, d] <;> norm_num

/-- Refutes the non-PSD branch `(e1)` from `th3_14` on `addDiag0 U`. -/
theorem cor4_refute_th3_14_e1 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12 : U ![1, 1, 1, 2] = 1) (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1)
    (heprod : U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = 1)
    (hm0 : -U ![0, 0, 1, 2] = 1) (hm1 : U ![0, 1, 1, 2] = 0)
    (hm2 : -(U ![0, 1, 2, 2] * U ![0, 1, 1, 1]) = 1)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at heprod
  have sa := sq_one_of_or he10
  have he20 : U ![0, 2, 2, 2] = U ![0, 1, 1, 1] :=
    mul_sq_eq_one heprod sa
  have he21 : U ![1, 2, 2, 2] = -1 := by rw [he12, one_mul] at he12_prod; exact he12_prod
  have hm0v : U ![0, 0, 1, 2] = -1 := by linarith
  have hm2v : U ![0, 1, 2, 2] = -U ![0, 1, 1, 1] := by
    linear_combination -U ![0, 1, 1, 1] * hm2 - U ![0, 1, 2, 2] * sa
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ _ 1 (-1) 1 1 1 (-1) 0 (-U ![0, 1, 1, 1])
    rfl he20 he12 he21 hp01 hp02 hp12 hm0v hm1 hm2v (-3) (-U ![0, 1, 1, 1]) (-U ![0, 1, 1, 1]) ?_
  rcases he10 with a | a <;> rw [a] <;> norm_num

/-- Refutes the non-PSD branch `(e2)` from `th3_14` on `addDiag0 U`. -/
theorem cor4_refute_th3_14_e2 {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12 : U ![1, 1, 1, 2] = 1) (he12_prod : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1)
    (heprod : U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = -1)
    (hm0 : -U ![0, 0, 1, 2] = -1) (hm2 : U ![0, 1, 2, 2] = 0)
    (hm1 : -(U ![0, 1, 1, 2] * U ![0, 1, 1, 1]) = -1)
    (hp01 : U ![0, 0, 1, 1] = 1) (hp02 : U ![0, 0, 2, 2] = 1) (hp12 : U ![1, 1, 2, 2] = 1) :
    False := by
  have he10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at heprod
  have sa := sq_one_of_or he10
  have he20 : U ![0, 2, 2, 2] = -U ![0, 1, 1, 1] := by
    linear_combination U ![0, 1, 1, 1] * heprod - U ![0, 2, 2, 2] * sa
  have he21 : U ![1, 2, 2, 2] = -1 := by rw [he12, one_mul] at he12_prod; exact he12_prod
  have hm0v : U ![0, 0, 1, 2] = 1 := by linarith
  have hm1v : U ![0, 1, 1, 2] = U ![0, 1, 1, 1] := by
    linear_combination -U ![0, 1, 1, 1] * hm1 - U ![0, 1, 1, 2] * sa
  refine refute_cor4_eval hU hUpsd hu0 hu1 hu2 ue01 ue02
    _ _ 1 (-1) 1 1 1 1 _ 0
    rfl he20 he12 he21 hp01 hp02 hp12 hm0v hm1v hm2 (-3) (-U ![0, 1, 1, 1]) (U ![0, 1, 1, 1]) ?_
  rcases he10 with a | a <;> rw [a] <;> norm_num

end Papers.arxiv_2503_03127
