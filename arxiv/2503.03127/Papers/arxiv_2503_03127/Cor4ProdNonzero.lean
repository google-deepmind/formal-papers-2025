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
import Papers.arxiv_2503_03127.Cor4Augment
import Papers.arxiv_2503_03127.Cor4Refutations
import Papers.arxiv_2503_03127.ZeroNegOneTh314
import Papers.arxiv_2503_03127.ZeroZeroOneEdge

/-!
# Nonzero-Product Necessity Cases for Corollary `\label{cor4}`

Defines the structural body predicate `Cor4Body` for Corollary `\label{cor4}`
(`arXiv:2503.03127`, `main.tex`, lines 2546--2641), establishes its
reindexing invariance `cor4Body_of_reindex`, and proves the two nonzero-edge-product necessity cases
`t_{jjjk} t_{jkkk} = 1` (`cor4_nec_one_prod`) and `t_{jjjk} t_{jkkk} = -1` (`cor4_nec_neg_prod`)
on `(0, 1, 1)`-diagonal symmetric tensors in `\mathcal{E}_{4,3}`.

## Main declarations

* `Papers.arxiv_2503_03127.Cor4Body`: structural disjunction `(a)`--`(i)` of `\label{cor4}`.
* `Papers.arxiv_2503_03127.cor4Body_def`, `Papers.arxiv_2503_03127.cor4Body_iff`:
  definitional and `simp` unfolding lemmas for `Cor4Body`.
* `Papers.arxiv_2503_03127.cor4Body_of_reindex`: transfer of `Cor4Body` from `T.reindex` back
  to `T`.
* `Papers.arxiv_2503_03127.cor4_nec_one_prod`: necessity when
  `U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1`.
* `Papers.arxiv_2503_03127.cor4_nec_neg_prod`: necessity when
  `U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-- Structural disjunction `(a)`--`(i)` characterizing positive semidefiniteness for
`T ∈ \mathcal{E}_{4,3}` with diagonal `(t_{iiii}, t_{jjjj}, t_{kkkk}) = (0, 1, 1)` and
`t_{iiij} = t_{iiik} = 0`. -/
def Cor4Body (T : CubicTensor 4 3 ℝ) (i j k : Fin 3) : Prop :=
  ((T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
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
   (T ![j, j, j, k] = 0 ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1 ∧
      T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
      T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = T ![i, j, k, k] * T ![i, j, j, j] ∧
      (T ![i, j, k, k] * T ![i, j, j, j] = -1 ∨ T ![i, j, k, k] * T ![i, j, j, j] = 1)) ∨
   ((T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
      T ![i, k, k, k] = 0 ∧
      ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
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
      T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧ T ![i, i, k, k] = 1 ∧
      T ![j, j, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
      (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
   ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
      (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧ T ![j, j, j, k] = 0 ∧
      T ![j, k, k, k] = 0 ∧
      ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
          (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧
          T ![i, i, k, k] = 1) ∨
       (T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          T ![i, i, j, k] * T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧
          T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
   ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
      (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, k, k, k] = 0 ∧
      T ![j, j, j, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
      (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧
      T ![j, j, k, k] = 1) ∨
   ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧ T ![j, j, j, k] = T ![j, k, k, k] ∧
      ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
          T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
          (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
       ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
          T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
       (T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧ T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
          T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
          T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
          T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧
          T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
   ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧ T ![j, j, j, k] = -T ![j, k, k, k] ∧
      ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
          T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
          (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
       ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
          T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
          T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
          T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧
          T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
   ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
      T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
      ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![i, i, j, j] = 1 ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
          (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
       (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          (T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧
          T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))))

/-- Definitional equation for `Cor4Body`. -/
theorem cor4Body_def (T : CubicTensor 4 3 ℝ) (i j k : Fin 3) :
    Cor4Body T i j k =
      (((T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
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
          T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧ T ![i, i, k, k] = 1 ∧
          T ![j, j, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
          (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧ T ![j, j, j, k] = 0 ∧
          T ![j, k, k, k] = 0 ∧
          ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
              (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧
              T ![i, i, k, k] = 1) ∨
           (T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
              T ![i, i, j, k] * T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
          (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, k, k, k] = 0 ∧
          T ![j, j, j, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
          T ![0, 1, 2, 2] = 0 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
       ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧ T ![j, j, j, k] = T ![j, k, k, k] ∧
          ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
              T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
              (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
              (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
           ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
              T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
           (T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧ T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
              T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
              T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
              T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
       ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧ T ![j, j, j, k] = -T ![j, k, k, k] ∧
          ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
              T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
              (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
              (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
           ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
              T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
           ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
              T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
              T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
          T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
          ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
              T ![i, i, j, j] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
              (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
           (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
              (T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧
              T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))))) :=
  rfl

/-- `simp` unfolding equivalence for `Cor4Body`. -/
@[simp]
theorem cor4Body_iff (T : CubicTensor 4 3 ℝ) (i j k : Fin 3) :
    Cor4Body T i j k ↔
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
          T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧ T ![i, i, k, k] = 1 ∧
          T ![j, j, k, k] = 1 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
          (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧ T ![j, j, j, k] = 0 ∧
          T ![j, k, k, k] = 0 ∧
          ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
              (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧
              T ![i, i, k, k] = 1) ∨
           (T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
              T ![i, i, j, k] * T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
          (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, k, k, k] = 0 ∧
          T ![j, j, j, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
          T ![0, 1, 2, 2] = 0 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
       ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧ T ![j, j, j, k] = T ![j, k, k, k] ∧
          ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
              T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
              (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
              (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
           ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
              T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
           (T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧ T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
              T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
              T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
              T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
       ((T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧ T ![j, j, j, k] = -T ![j, k, k, k] ∧
          ((T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![0, 0, 1, 2] = 0 ∧
              T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
              (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
              (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
           ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
              T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
           ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
              T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
              T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
          T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
          ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
              T ![i, i, j, j] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
              (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
           (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
              (T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧
              T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)))) :=
  Iff.rfl

/-- Transfers `Cor4Body` from the reindexed tensor `T.reindex (permFin3 i j k ...)` at `(0, 1, 2)`
back to `T` at `(i, j, k)`. -/
theorem cor4Body_of_reindex {T : CubicTensor 4 3 ℝ} (hs : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h : Cor4Body (T.reindex (permFin3 i j k hij hjk hik)) 0 1 2) : Cor4Body T i j k := by
  let σ := permFin3 i j k hij hjk hik
  have r4 := reindex_four_apply T σ
  have s0 : σ 0 = i := rfl; have s1 : σ 1 = j := rfl; have s2 : σ 2 = k := rfl
  change Cor4Body (T.reindex σ) 0 1 2 at h
  have ziff := (offDiag_zero_iff_reindex4 hs hij hjk hik).mp
  have oiff := (offDiag_one_iff_reindex4 hs hij hjk hik).mp
  have niff := (offDiag_two_neg_one_pos_iff_reindex4 hs hij hjk hik).mp
  have piff := (pairDiag_one_iff_reindex4 hs hij hjk hik).mp
  simp only [Cor4Body] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, ha1 | ha2 | ha3 | ⟨a, b, c, hab, hbc, hac, ma, mb, mc, pab, pac,
      pbc⟩⟩ | hb | ⟨h1, h2, h3, h4, hc1 | hc2 | hc3⟩ | hd | ⟨h1, h2, h3, h4, he1 | he2⟩ | hf |
      ⟨h1, h2, hg1 | hg2 | hg3⟩ | ⟨h1, h2, hh1 | hh2 | hh3⟩ | ⟨h1, h2, h3, h4, hi1 | hi2⟩
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 ha1
    obtain ⟨m0, m1, m2⟩ := oiff ⟨ha1.1, ha1.2.1, ha1.2.2.1⟩
    exact Or.inl ⟨h1, h2, h3, h4, Or.inl ⟨m0, m1, m2, ha1.2.2.2⟩⟩
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 ha2
    obtain ⟨m0, m1, m2⟩ := ziff ⟨ha2.1, ha2.2.1, ha2.2.2.1⟩
    exact Or.inl ⟨h1, h2, h3, h4, Or.inr (Or.inl ⟨m0, m1, m2, ha2.2.2.2⟩)⟩
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 ha3
    have hnm : (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
        (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
        (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1) := by
      rcases niff ha3.1 with h' | h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
    obtain ⟨p0, p1, p2⟩ := piff ⟨ha3.2.1, ha3.2.2.1, ha3.2.2.2⟩
    exact Or.inl ⟨h1, h2, h3, h4, Or.inr (Or.inr (Or.inl ⟨hnm, p0, p1, p2⟩))⟩
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 ma mb mc pab pac pbc
    refine Or.inl ⟨h1, h2, h3, h4, Or.inr (Or.inr (Or.inr ⟨σ a, σ b, σ c, σ.injective.ne hab,
      σ.injective.ne hbc, σ.injective.ne hac, ma, mb, mc, pab, pac, pbc⟩))⟩
  · simp only [r4, s0, s1, s2] at hb; exact Or.inr (Or.inl hb)
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 hc1
    obtain ⟨m0, m1, m2⟩ := ziff ⟨hc1.1, hc1.2.1, hc1.2.2.1⟩
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, Or.inl ⟨m0, m1, m2, hc1.2.2.2⟩⟩))
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 hc2
    obtain ⟨p0, p1, p2⟩ := piff ⟨hc2.2.2.2.1, hc2.2.2.2.2.1, hc2.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, Or.inr (Or.inl ⟨hc2.1, hc2.2.1, hc2.2.2.1, p0,
      p1, p2⟩)⟩))
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 hc3
    obtain ⟨p0, p1, p2⟩ := piff ⟨hc3.2.2.2.1, hc3.2.2.2.2.1, hc3.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, Or.inr (Or.inr ⟨hc3.1, hc3.2.1, hc3.2.2.1, p0,
      p1, p2⟩)⟩))
  · simp only [r4, s0, s1, s2] at hd; exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 he1
    obtain ⟨m0, m1, m2⟩ := ziff ⟨he1.1, he1.2.1, he1.2.2.1⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, Or.inl ⟨m0, m1, m2,
      he1.2.2.2⟩⟩))))
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 he2
    obtain ⟨p0, p1, p2⟩ := piff ⟨he2.2.2.2.1, he2.2.2.2.2.1, he2.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, Or.inr ⟨he2.1, he2.2.1,
      he2.2.2.1, p0, p1, p2⟩⟩))))
  · simp only [r4, s0, s1, s2] at hf
    obtain ⟨m0, m1, m2⟩ := ziff ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
      m0, m1, m2, hf.2.2.2.2.2.2.2⟩)))))
  · simp only [r4, s0, s1, s2] at h1 h2 hg1
    obtain ⟨m0, m1, m2⟩ := ziff ⟨hg1.2.2.1, hg1.2.2.2.1, hg1.2.2.2.2.1⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl ⟨hg1.1, hg1.2.1,
      m0, m1, m2, hg1.2.2.2.2.2⟩⟩))))))
  · simp only [r4, s0, s1, s2] at h1 h2 hg2
    obtain ⟨p0, p1, p2⟩ := piff ⟨hg2.2.2.2.2.2.1, hg2.2.2.2.2.2.2.1, hg2.2.2.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inl ⟨hg2.1,
      hg2.2.1, hg2.2.2.1, hg2.2.2.2.1, hg2.2.2.2.2.1, p0, p1, p2⟩)⟩))))))
  · simp only [r4, s0, s1, s2] at h1 h2 hg3
    obtain ⟨p0, p1, p2⟩ := piff ⟨hg3.2.2.2.2.2.1, hg3.2.2.2.2.2.2.1, hg3.2.2.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inr ⟨hg3.1,
      hg3.2.1, hg3.2.2.1, hg3.2.2.2.1, hg3.2.2.2.2.1, p0, p1, p2⟩)⟩))))))
  · simp only [r4, s0, s1, s2] at h1 h2 hh1
    obtain ⟨m0, m1, m2⟩ := ziff ⟨hh1.2.2.1, hh1.2.2.2.1, hh1.2.2.2.2.1⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl ⟨hh1.1,
      hh1.2.1, m0, m1, m2, hh1.2.2.2.2.2⟩⟩)))))))
  · simp only [r4, s0, s1, s2] at h1 h2 hh2
    obtain ⟨p0, p1, p2⟩ := piff ⟨hh2.2.2.2.2.2.1, hh2.2.2.2.2.2.2.1, hh2.2.2.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inl
      ⟨hh2.1, hh2.2.1, hh2.2.2.1, hh2.2.2.2.1, hh2.2.2.2.2.1, p0, p1, p2⟩)⟩)))))))
  · simp only [r4, s0, s1, s2] at h1 h2 hh3
    obtain ⟨p0, p1, p2⟩ := piff ⟨hh3.2.2.2.2.2.1, hh3.2.2.2.2.2.2.1, hh3.2.2.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inr
      ⟨hh3.1, hh3.2.1, hh3.2.2.1, hh3.2.2.2.1, hh3.2.2.2.2.1, p0, p1, p2⟩)⟩)))))))
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 hi1
    obtain ⟨m0, m1, m2⟩ := ziff ⟨hi1.1, hi1.2.1, hi1.2.2.1⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4,
      Or.inl ⟨m0, m1, m2, hi1.2.2.2⟩⟩)))))))
  · simp only [r4, s0, s1, s2] at h1 h2 h3 h4 hi2
    obtain ⟨p0, p1, p2⟩ := piff ⟨hi2.2.2.2.1, hi2.2.2.2.2.1, hi2.2.2.2.2.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4,
      Or.inr ⟨hi2.1, hi2.2.1, hi2.2.2.1, p0, p1, p2⟩⟩)))))))

private lemma fin3_distinct_ordered {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma addDiag0_apply_distinct {U : CubicTensor 4 3 ℝ} {a b c d : Fin 3}
    (u v : Fin 4) (huv : ![a, b, c, d] u ≠ ![a, b, c, d] v) :
    addDiag0 U ![a, b, c, d] = U ![a, b, c, d] :=
  addDiag0_apply_ne fun h ↦ huv (by rw [h u, h v])

private lemma addDiag0_swap12_eval (U : CubicTensor 4 3 ℝ) (a b c d : Fin 3) :
    addDiag0 U ![a, b, c, d] =
      addDiag0 (U.reindex (Equiv.swap 1 2))
        ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] := by
  rw [addDiag0_reindex_of_zero U (by decide), reindex_four_apply]
  congr 1; funext k; fin_cases k <;> simp [Equiv.swap_apply_self]

private lemma swap12_val0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
private lemma swap12_val1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
private lemma swap12_val2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl

private lemma ad_0001 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 0, 1] = U ![0, 0, 0, 1] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_0002 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 0, 2] = U ![0, 0, 0, 2] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_0111 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 1, 1, 1] = U ![0, 1, 1, 1] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_0222 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 2, 2, 2] = U ![0, 2, 2, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_1112 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 1, 1, 2] = U ![1, 1, 1, 2] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_1222 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 2, 2, 2] = U ![1, 2, 2, 2] :=
  addDiag0_apply_distinct 0 3 (by decide)
private lemma ad_0011 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 1, 1] = U ![0, 0, 1, 1] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_0022 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 2, 2] = U ![0, 0, 2, 2] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_1122 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![1, 1, 2, 2] = U ![1, 1, 2, 2] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_0012 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 0, 1, 2] = U ![0, 0, 1, 2] :=
  addDiag0_apply_distinct 0 2 (by decide)
private lemma ad_0112 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 1, 1, 2] = U ![0, 1, 1, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)
private lemma ad_0122 (U : CubicTensor 4 3 ℝ) : addDiag0 U ![0, 1, 2, 2] = U ![0, 1, 2, 2] :=
  addDiag0_apply_distinct 0 1 (by decide)

private lemma nec_one_ordered {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hc : (addDiag0 U ![0, 0, 0, 1] = 0 ∧ addDiag0 U ![0, 1, 1, 1] = 0 ∧
        addDiag0 U ![0, 0, 0, 2] = 0 ∧ addDiag0 U ![0, 2, 2, 2] = 0 ∧
        ((addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
            addDiag0 U ![0, 1, 2, 2] = 0 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            (addDiag0 U ![0, 0, 1, 1] = 0 ∨ addDiag0 U ![0, 0, 1, 1] = 1) ∧
            (addDiag0 U ![0, 0, 2, 2] = 0 ∨ addDiag0 U ![0, 0, 2, 2] = 1)) ∨
         ((addDiag0 U ![0, 0, 1, 2] = -1 ∨ addDiag0 U ![0, 0, 1, 2] = 1) ∧
            addDiag0 U ![0, 1, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1) ∨
         (addDiag0 U ![0, 0, 1, 2] * addDiag0 U ![1, 1, 1, 2] = -1 ∧
            addDiag0 U ![0, 1, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
            addDiag0 U ![1, 1, 2, 2] = 1 ∧
            (addDiag0 U ![0, 0, 1, 1] = 0 ∨ addDiag0 U ![0, 0, 1, 1] = 1) ∧
            (addDiag0 U ![0, 0, 2, 2] = 0 ∨ addDiag0 U ![0, 0, 2, 2] = 1) ∧
            1 ≤ addDiag0 U ![0, 0, 1, 1] + addDiag0 U ![0, 0, 2, 2]))) ∨
      (addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
        addDiag0 U ![0, 1, 2, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 1] = 0 ∧
        addDiag0 U ![0, 2, 2, 2] = 0 ∧ addDiag0 U ![0, 0, 0, 2] = 0 ∧
        (addDiag0 U ![0, 0, 0, 1] = -1 ∨ addDiag0 U ![0, 0, 0, 1] = 1) ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        (addDiag0 U ![0, 0, 2, 2] = 0 ∨ addDiag0 U ![0, 0, 2, 2] = 1)) ∨
      (addDiag0 U ![0, 1, 1, 1] = 0 ∧ addDiag0 U ![0, 2, 2, 2] = 0 ∧
        addDiag0 U ![0, 1, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
        addDiag0 U ![0, 0, 1, 2] * addDiag0 U ![0, 0, 0, 1] * addDiag0 U ![0, 0, 0, 2] = 1 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1) ∨
      (addDiag0 U ![0, 0, 0, 1] = 0 ∧ addDiag0 U ![0, 0, 0, 2] = 0 ∧
        addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![0, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 2, 2, 2] * addDiag0 U ![0, 1, 1, 2] = 1 ∧
        addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![0, 2, 2, 2] * addDiag0 U ![0, 0, 1, 2] = 1 ∧
        addDiag0 U ![0, 2, 2, 2] * addDiag0 U ![1, 1, 1, 2] * addDiag0 U ![0, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![1, 1, 1, 2] * addDiag0 U ![0, 1, 1, 2] = 1 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1)) : Cor4Body U 0 1 2 := by
  simp only [ad_0001, ad_0002, ad_0111, ad_0222, ad_1112, ad_0011, ad_0022, ad_1122,
    ad_0012, ad_0112, ad_0122] at hc
  have he12_pm : U ![1, 1, 1, 2] = -1 ∨ U ![1, 1, 1, 2] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at he12
  have heq12 : U ![1, 1, 1, 2] = U ![1, 2, 2, 2] := by
    rcases he12_pm with h | h <;> rw [h] at he12 ⊢ <;> linarith
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he12_pm, heq12, ?_⟩))))))
  rcases hc with ⟨_, e10, _, e20, ⟨m0, m1, m2, p12, p01, p02⟩ |
      ⟨m0, m1, m2, p01, p12, p02⟩ | ⟨hprod, m1, m2, p12, p01, p02, hsum⟩⟩ |
      ⟨_, _, _, _, _, _, e01, _⟩ | ⟨_, _, _, _, hprod, _⟩ | ⟨_, _, r1, r2, r3, r4, r5, d0, d1, d2⟩
  · exact Or.inl ⟨e10, e20, m0, m1, m2, p12, p01, p02⟩
  · exact Or.inr (Or.inl ⟨m0, e10, e20, m1, m2, p01, p12, p02⟩)
  · by_cases hboth : U ![0, 0, 1, 1] = 1 ∧ U ![0, 0, 2, 2] = 1
    · have hm0 : U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1 :=
        hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at hprod
      exact Or.inr (Or.inl ⟨hm0, e10, e20, m1, m2, hboth.1, p12, hboth.2⟩)
    · exfalso
      have hp_xor : (U ![0, 0, 1, 1] = 1 ∧ U ![0, 0, 2, 2] = 0) ∨
          (U ![0, 0, 1, 1] = 0 ∧ U ![0, 0, 2, 2] = 1) := by
        rcases p01 with a | a <;> rcases p02 with b | b
        · exfalso; linarith
        · exact Or.inr ⟨a, b⟩
        · exact Or.inl ⟨a, b⟩
        · exact absurd ⟨a, b⟩ hboth
      exact cor4_refute_th3_13_a2neg hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e20 he12 hprod m1 m2 p12
        hp_xor
  · rcases e01 with h | h <;> linarith
  · simp [ue01] at hprod
  · exact Or.inr (Or.inr ⟨r1, r2, r3, r4, r5, d0, d1, d2⟩)

/-- Necessity in Corollary `\label{cor4}` when `U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1` on a
normalized `(0, 1, 1)`-diagonal tensor `U ∈ \mathcal{E}_{4,3}` with zero `0`-edges. -/
theorem cor4_nec_one_prod {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1) :
    Cor4Body U 0 1 2 ∨ Cor4Body (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
  have hU₁ : InHatSetE (addDiag0 U) := addDiag0_inHatSetE hU hu0 hu1 hu2
  have hU₁psd : (addDiag0 U).IsPosSemidef := addDiag0_isPosSemidef hU.isSymmetric hUpsd hu0
  have h13 := (th3_13 hU₁ ⟨0, 1, 2, by decide, by decide, by decide,
    by rw [ad_0001, ue01, zero_mul], by rw [ad_0002, ue02, zero_mul],
    by rw [ad_1112, ad_1222]; exact he12⟩).mp hU₁psd
  rcases h13 with ⟨i', j', k', hij', hjk', hik', _, _, hk12, hc⟩
  have hz0 : ∀ a : Fin 3, a ≠ 0 →
      addDiag0 U ![0, 0, 0, a] * addDiag0 U ![0, a, a, a] = 0 := fun a ha ↦ by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact absurd rfl ha
    · rw [ad_0001, ue01, zero_mul]
    · rw [ad_0002, ue02, zero_mul]
  have hs0 : ∀ a : Fin 3, a ≠ 0 →
      addDiag0 U ![a, a, a, 0] * addDiag0 U ![a, 0, 0, 0] = 0 := fun a ha ↦ by
    rw [← symm_ijjj hU₁.isSymmetric 0 a, symm_ijjj hU₁.isSymmetric a 0, mul_comm]; exact hz0 a ha
  rcases fin3_distinct_ordered hij' hjk' hik' with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl (nec_one_ordered hU hUpsd hu0 hu1 hu2 ue01 ue02 he12 hc)
  · set V := U.reindex (Equiv.swap 1 2)
    have rV (a b c d : Fin 3) : V ![a, b, c, d] =
        U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
      reindex_four_apply U (Equiv.swap 1 2) a b c d
    have addDiag0_swap12_V (a b c d : Fin 3) :
        addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
      addDiag0_swap12_eval U a b c d
    have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
    have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
    have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
    have hcV : (addDiag0 V ![0, 0, 0, 1] = 0 ∧ addDiag0 V ![0, 1, 1, 1] = 0 ∧
        addDiag0 V ![0, 0, 0, 2] = 0 ∧ addDiag0 V ![0, 2, 2, 2] = 0 ∧
        ((addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
            addDiag0 V ![0, 1, 2, 2] = 0 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
            (addDiag0 V ![0, 0, 1, 1] = 0 ∨ addDiag0 V ![0, 0, 1, 1] = 1) ∧
            (addDiag0 V ![0, 0, 2, 2] = 0 ∨ addDiag0 V ![0, 0, 2, 2] = 1)) ∨
         ((addDiag0 V ![0, 0, 1, 2] = -1 ∨ addDiag0 V ![0, 0, 1, 2] = 1) ∧
            addDiag0 V ![0, 1, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
            addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
            addDiag0 V ![0, 0, 2, 2] = 1) ∨
         (addDiag0 V ![0, 0, 1, 2] * addDiag0 V ![1, 1, 1, 2] = -1 ∧
            addDiag0 V ![0, 1, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
            addDiag0 V ![1, 1, 2, 2] = 1 ∧
            (addDiag0 V ![0, 0, 1, 1] = 0 ∨ addDiag0 V ![0, 0, 1, 1] = 1) ∧
            (addDiag0 V ![0, 0, 2, 2] = 0 ∨ addDiag0 V ![0, 0, 2, 2] = 1) ∧
            1 ≤ addDiag0 V ![0, 0, 1, 1] + addDiag0 V ![0, 0, 2, 2]))) ∨
      (addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
        addDiag0 V ![0, 1, 2, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 1] = 0 ∧
        addDiag0 V ![0, 2, 2, 2] = 0 ∧ addDiag0 V ![0, 0, 0, 2] = 0 ∧
        (addDiag0 V ![0, 0, 0, 1] = -1 ∨ addDiag0 V ![0, 0, 0, 1] = 1) ∧
        addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
        (addDiag0 V ![0, 0, 2, 2] = 0 ∨ addDiag0 V ![0, 0, 2, 2] = 1)) ∨
      (addDiag0 V ![0, 1, 1, 1] = 0 ∧ addDiag0 V ![0, 2, 2, 2] = 0 ∧
        addDiag0 V ![0, 1, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
        addDiag0 V ![0, 0, 1, 2] * addDiag0 V ![0, 0, 0, 1] * addDiag0 V ![0, 0, 0, 2] = 1 ∧
        addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
        addDiag0 V ![0, 0, 2, 2] = 1) ∨
      (addDiag0 V ![0, 0, 0, 1] = 0 ∧ addDiag0 V ![0, 0, 0, 2] = 0 ∧
        addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![0, 1, 2, 2] = 1 ∧
        addDiag0 V ![0, 2, 2, 2] * addDiag0 V ![0, 1, 1, 2] = 1 ∧
        addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![0, 2, 2, 2] * addDiag0 V ![0, 0, 1, 2] = 1 ∧
        addDiag0 V ![0, 2, 2, 2] * addDiag0 V ![1, 1, 1, 2] * addDiag0 V ![0, 1, 2, 2] = 1 ∧
        addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![1, 1, 1, 2] * addDiag0 V ![0, 1, 1, 2] = 1 ∧
        addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
        addDiag0 V ![0, 0, 2, 2] = 1) := by
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijk hV1 0 1 2, symm_ikjj hV1 0 1 2, ← symm_ikjj hV1 0 2 1,
        symm_iijj hV1 1 2] at hc
      rcases hc with ⟨a1, a2, a3, a4, ⟨m0, m1, m2, p12, p01, p02⟩ |
          ⟨m0, m1, m2, p01, p12, p02⟩ | ⟨hp, m1, m2, p12, p01, p02, hsum⟩⟩ |
          ⟨m0, m1, m2, e1, e2, e3, e4, p1, p2, p3⟩ |
          ⟨e1, e2, m1, m2, hp, p1, p2, p3⟩ |
          ⟨e1, e2, r1, r2, r3, r4, r5, d1, d2, d3⟩
      · exact Or.inl ⟨a1, a2, a3, a4, Or.inl ⟨m0, m2, m1, p12, p01, p02⟩⟩
      · exact Or.inl ⟨a1, a2, a3, a4, Or.inr (Or.inl ⟨m0, m1, m2, p02, p12, p01⟩)⟩
      · exact Or.inl ⟨a1, a2, a3, a4, Or.inr (Or.inr ⟨hp, m1, m2, p12, p01, p02, hsum⟩)⟩
      · exact Or.inr (Or.inl ⟨m0, m2, m1, e1, e2, e3, e4, p1, p2, p3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e1, e2, m1, m2, hp, p3, p2, p1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e1, e2, r1, r2, r3, r4, r5, d3, d2, d1⟩))
    refine Or.inr (nec_one_ordered hV hVpsd (by rw [rV]; exact hu0) (by rw [rV]; exact hu2)
      (by rw [rV]; exact hu1) (by rw [rV]; exact ue02) (by rw [rV]; exact ue01)
      (by simp only [rV, swap12_val1, swap12_val2]
          rw [← symm_ijjj hU.isSymmetric 1 2, symm_ijjj hU.isSymmetric 2 1, mul_comm]
          exact he12) hcV)
  · exfalso; rw [hz0 2 (by decide)] at hk12; norm_num at hk12
  · exfalso; rw [hs0 2 (by decide)] at hk12; norm_num at hk12
  · exfalso; rw [hz0 1 (by decide)] at hk12; norm_num at hk12
  · exfalso; rw [hs0 1 (by decide)] at hk12; norm_num at hk12

private lemma nec_neg_ordered {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1)
    (hc : (addDiag0 U ![0, 0, 0, 1] = 0 ∧ addDiag0 U ![0, 1, 1, 1] = 0 ∧
        addDiag0 U ![0, 0, 0, 2] = 0 ∧ addDiag0 U ![0, 2, 2, 2] = 0 ∧
        ((addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
            addDiag0 U ![0, 1, 2, 2] = 0 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            (addDiag0 U ![0, 0, 1, 1] = 0 ∨ addDiag0 U ![0, 0, 1, 1] = 1) ∧
            (addDiag0 U ![0, 0, 2, 2] = 0 ∨ addDiag0 U ![0, 0, 2, 2] = 1)) ∨
         ((addDiag0 U ![0, 0, 1, 2] = -1 ∨ addDiag0 U ![0, 0, 1, 2] = 1) ∧
            addDiag0 U ![0, 1, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1))) ∨
      ((addDiag0 U ![0, 0, 0, 1] = -1 ∨ addDiag0 U ![0, 0, 0, 1] = 1) ∧
        addDiag0 U ![0, 1, 1, 1] = 0 ∧ addDiag0 U ![0, 2, 2, 2] = 0 ∧
        addDiag0 U ![0, 0, 0, 2] = 0 ∧
        ((addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 1, 2] = 0 ∧
            addDiag0 U ![0, 1, 2, 2] = 0 ∧ addDiag0 U ![0, 0, 1, 1] = 1 ∧
            addDiag0 U ![1, 1, 2, 2] = 1 ∧
            (addDiag0 U ![0, 0, 2, 2] = 0 ∨ addDiag0 U ![0, 0, 2, 2] = 1)) ∨
         (addDiag0 U ![0, 1, 2, 2] = 0 ∧
            addDiag0 U ![0, 0, 1, 2] * addDiag0 U ![1, 2, 2, 2] = 1 ∧
            addDiag0 U ![0, 1, 1, 2] * addDiag0 U ![0, 0, 0, 1] * addDiag0 U ![1, 2, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
            addDiag0 U ![0, 0, 2, 2] = 1))) ∨
      ((addDiag0 U ![0, 1, 1, 1] = -1 ∨ addDiag0 U ![0, 1, 1, 1] = 1) ∧
        addDiag0 U ![0, 0, 0, 1] = 0 ∧ addDiag0 U ![0, 2, 2, 2] = 0 ∧
        addDiag0 U ![0, 0, 0, 2] = 0 ∧ addDiag0 U ![0, 0, 1, 1] = 1 ∧
        addDiag0 U ![1, 1, 2, 2] = 1 ∧ addDiag0 U ![0, 0, 2, 2] = 1 ∧
        ((addDiag0 U ![0, 0, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
            addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![1, 1, 1, 2] *
              addDiag0 U ![0, 1, 1, 2] = 1) ∨
         (addDiag0 U ![0, 1, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
            addDiag0 U ![0, 0, 1, 2] * addDiag0 U ![1, 2, 2, 2] = 1))) ∨
      (addDiag0 U ![0, 1, 1, 1] = 0 ∧ addDiag0 U ![0, 2, 2, 2] = 0 ∧
        addDiag0 U ![0, 1, 1, 2] = 0 ∧ addDiag0 U ![0, 1, 2, 2] = 0 ∧
        addDiag0 U ![0, 0, 1, 2] * addDiag0 U ![0, 0, 0, 1] * addDiag0 U ![0, 0, 0, 2] = 1 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1) ∨
      (addDiag0 U ![0, 0, 0, 1] = 0 ∧ addDiag0 U ![0, 0, 0, 2] = 0 ∧
        addDiag0 U ![1, 1, 1, 2] = 1 ∧ addDiag0 U ![0, 0, 1, 1] = 1 ∧
        addDiag0 U ![1, 1, 2, 2] = 1 ∧ addDiag0 U ![0, 0, 2, 2] = 1 ∧
        ((addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![0, 2, 2, 2] = 1 ∧
            -addDiag0 U ![0, 0, 1, 2] = 1 ∧
            -(addDiag0 U ![0, 1, 2, 2] * addDiag0 U ![0, 1, 1, 1]) = 1 ∧
            addDiag0 U ![0, 1, 1, 2] = 0) ∨
         (addDiag0 U ![0, 1, 1, 1] * addDiag0 U ![0, 2, 2, 2] = -1 ∧
            -addDiag0 U ![0, 0, 1, 2] = -1 ∧
            -(addDiag0 U ![0, 1, 1, 2] * addDiag0 U ![0, 1, 1, 1]) = -1 ∧
            addDiag0 U ![0, 1, 2, 2] = 0))) ∨
      (addDiag0 U ![0, 1, 1, 1] = 0 ∧ addDiag0 U ![0, 0, 0, 2] = 0 ∧
        addDiag0 U ![0, 0, 1, 2] = 0 ∧
        addDiag0 U ![0, 2, 2, 2] * addDiag0 U ![1, 2, 2, 2] * addDiag0 U ![0, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 1, 1] = 1 ∧ addDiag0 U ![1, 1, 2, 2] = 1 ∧
        addDiag0 U ![0, 0, 2, 2] = 1 ∧
        (addDiag0 U ![0, 1, 1, 2] = 0 ∨
          (addDiag0 U ![0, 0, 0, 1] * addDiag0 U ![0, 2, 2, 2] * addDiag0 U ![1, 1, 1, 2] = 1 ∧
            -(addDiag0 U ![0, 1, 1, 2] * addDiag0 U ![0, 2, 2, 2]) = 1 ∧
            -(addDiag0 U ![0, 1, 2, 2] * addDiag0 U ![0, 0, 0, 1]) = 1)))) :
    Cor4Body U 0 1 2 ∨ Cor4Body (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
  simp only [ad_0001, ad_0002, ad_0111, ad_0222, ad_1112, ad_1222, ad_0011, ad_0022,
    ad_1122, ad_0012, ad_0112, ad_0122] at hc
  have he12_pm : U ![1, 1, 1, 2] = -1 ∨ U ![1, 1, 1, 2] = 1 :=
    hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at he12
  have heq12 : U ![1, 1, 1, 2] = -U ![1, 2, 2, 2] := by
    rcases he12_pm with h | h <;> rw [h] at he12 ⊢ <;> linarith
  rcases hc with ⟨_, e10, _, e20, ⟨m0, m1, m2, p12, p01, p02⟩ | ⟨m0, m1, m2, p01, p12, p02⟩⟩ |
      ⟨e01, _⟩ | ⟨e10, _, e20, _, p01, p12, p02, ⟨m0, m2, hprod⟩ | ⟨m1, m2, hprod⟩⟩ |
      ⟨_, _, _, _, hprod, _⟩ | ⟨_, _, e12, p01, p12, p02, ⟨heprod, hm0, hm2, hm1⟩ |
      ⟨heprod, hm0, hm1, hm2⟩⟩ | ⟨e10, _, m0, hprod, p01, p12, p02, hm1 | ⟨hprod', _⟩⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he12_pm, heq12,
      Or.inl ⟨e10, e20, m0, m1, m2, p12, p01, p02⟩⟩))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he12_pm, heq12,
      Or.inr (Or.inl ⟨m0, e10, e20, m1, m2, p01, p12, p02⟩)⟩))))))))
  · exfalso; rcases e01 with h | h <;> linarith
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he12_pm, heq12,
      Or.inr (Or.inr ⟨e10, e20, m0, m2, hprod, p01, p12, p02⟩)⟩))))))))
  · exfalso; exact cor4_refute_th3_14_c2 hU hUpsd hu0 hu1 hu2 ue01 ue02 e10 e20 he12 hprod m1 m2 p01
      p02 p12
  · exfalso; simp [ue01] at hprod
  · exfalso; exact cor4_refute_th3_14_e1 hU hUpsd hu0 hu1 hu2 ue01 ue02 e12 he12 heprod hm0 hm1 hm2
      p01 p02 p12
  · exfalso; exact cor4_refute_th3_14_e2 hU hUpsd hu0 hu1 hu2 ue01 ue02 e12 he12 heprod hm0 hm2 hm1
      p01 p02 p12
  · set V := U.reindex (Equiv.swap 1 2)
    have rV (a b c d : Fin 3) : V ![a, b, c, d] =
        U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
      reindex_four_apply U (Equiv.swap 1 2) a b c d
    have hs := hU.isSymmetric
    have hV12_pm : V ![1, 1, 1, 2] = -1 ∨ V ![1, 1, 1, 2] = 1 := by
      simp only [rV, swap12_val1, swap12_val2]
      rw [← symm_ijjj hs 1 2]
      exact hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at he12
    have hVeq : V ![1, 1, 1, 2] = -V ![1, 2, 2, 2] := by
      simp only [rV, swap12_val1, swap12_val2]
      rw [← symm_ijjj hs 1 2, symm_ijjj hs 2 1, heq12]; ring
    have hV20_pm : V ![0, 1, 1, 1] = -1 ∨ V ![0, 1, 1, 1] = 1 := by
      simp only [rV, swap12_val0, swap12_val1]
      exact hU.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at hprod
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hV12_pm, hVeq,
      Or.inr (Or.inr ⟨hV20_pm, by simp only [rV, swap12_val0, swap12_val2]; exact e10,
        ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩))))))))
    · simp only [rV, swap12_val0, swap12_val1, swap12_val2]; rw [symm_iijk hs 0 1 2]; exact m0
    · simp only [rV, swap12_val0, swap12_val1, swap12_val2]; rw [symm_ikjj hs 0 1 2]; exact hm1
    · simp only [rV, swap12_val0, swap12_val1, swap12_val2]
      rw [← symm_ijjj hs 1 2, ← symm_ikjj hs 0 2 1]; exact hprod
    · rw [rV]; exact p02
    · simp only [rV, swap12_val1, swap12_val2]; rw [symm_iijj hs 1 2]; exact p12
    · rw [rV]; exact p01
  · exfalso; simp [ue01] at hprod'

/-- Necessity in Corollary `\label{cor4}` when `U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1` on a
normalized `(0, 1, 1)`-diagonal tensor `U ∈ \mathcal{E}_{4,3}` with zero `0`-edges. -/
theorem cor4_nec_neg_prod {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hUpsd : U.IsPosSemidef)
    (hu0 : U ![0, 0, 0, 0] = 0) (hu1 : U ![1, 1, 1, 1] = 1) (hu2 : U ![2, 2, 2, 2] = 1)
    (ue01 : U ![0, 0, 0, 1] = 0) (ue02 : U ![0, 0, 0, 2] = 0)
    (he12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) :
    Cor4Body U 0 1 2 ∨ Cor4Body (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
  have hU₁ : InHatSetE (addDiag0 U) := addDiag0_inHatSetE hU hu0 hu1 hu2
  have hU₁pd : (addDiag0 U).IsPosDef :=
    (addDiag0_isPosDef_iff hU hUpsd hu0 hu1 hu2).mpr (Or.inr he12)
  have h14 := (th3_14 hU₁ ⟨0, 1, 2, by decide, by decide, by decide,
    by rw [ad_0001, ue01, zero_mul], by rw [ad_0002, ue02, zero_mul],
    by rw [ad_1112, ad_1222]; exact he12⟩).mp hU₁pd
  rcases h14 with ⟨i', j', k', hij', hjk', hik', _, _, hk12, hc⟩
  have hz0 : ∀ a : Fin 3, a ≠ 0 →
      addDiag0 U ![0, 0, 0, a] * addDiag0 U ![0, a, a, a] = 0 := fun a ha ↦ by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact absurd rfl ha
    · rw [ad_0001, ue01, zero_mul]
    · rw [ad_0002, ue02, zero_mul]
  have hs0 : ∀ a : Fin 3, a ≠ 0 →
      addDiag0 U ![a, a, a, 0] * addDiag0 U ![a, 0, 0, 0] = 0 := fun a ha ↦ by
    rw [← symm_ijjj hU₁.isSymmetric 0 a, symm_ijjj hU₁.isSymmetric a 0, mul_comm]; exact hz0 a ha
  rcases fin3_distinct_ordered hij' hjk' hik' with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact nec_neg_ordered hU hUpsd hu0 hu1 hu2 ue01 ue02 he12 hc
  · set V := U.reindex (Equiv.swap 1 2)
    have rV (a b c d : Fin 3) : V ![a, b, c, d] =
        U ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
      reindex_four_apply U (Equiv.swap 1 2) a b c d
    have addDiag0_swap12_V (a b c d : Fin 3) :
        addDiag0 U ![a, b, c, d] =
          addDiag0 V ![Equiv.swap 1 2 a, Equiv.swap 1 2 b, Equiv.swap 1 2 c, Equiv.swap 1 2 d] :=
      addDiag0_swap12_eval U a b c d
    have hV : InSetE V := hU.reindex (Equiv.swap 1 2)
    have hVpsd : V.IsPosSemidef := (isPosSemidef_reindex_iff U (Equiv.swap 1 2)).mpr hUpsd
    have hV1 : (addDiag0 V).IsSymmetric := addDiag0_isSymmetric hV.isSymmetric
    have hswap : V.reindex (Equiv.swap 1 2) = U := by
      ext idx; simp only [V, CubicTensor.reindex_apply]; congr 1; funext a
      exact Equiv.swap_apply_self 1 2 (idx a)
    have hcV : (addDiag0 V ![0, 0, 0, 1] = 0 ∧ addDiag0 V ![0, 1, 1, 1] = 0 ∧
        addDiag0 V ![0, 0, 0, 2] = 0 ∧ addDiag0 V ![0, 2, 2, 2] = 0 ∧
        ((addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
            addDiag0 V ![0, 1, 2, 2] = 0 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
            (addDiag0 V ![0, 0, 1, 1] = 0 ∨ addDiag0 V ![0, 0, 1, 1] = 1) ∧
            (addDiag0 V ![0, 0, 2, 2] = 0 ∨ addDiag0 V ![0, 0, 2, 2] = 1)) ∨
         ((addDiag0 V ![0, 0, 1, 2] = -1 ∨ addDiag0 V ![0, 0, 1, 2] = 1) ∧
            addDiag0 V ![0, 1, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
            addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
            addDiag0 V ![0, 0, 2, 2] = 1))) ∨
      ((addDiag0 V ![0, 0, 0, 1] = -1 ∨ addDiag0 V ![0, 0, 0, 1] = 1) ∧
        addDiag0 V ![0, 1, 1, 1] = 0 ∧ addDiag0 V ![0, 2, 2, 2] = 0 ∧
        addDiag0 V ![0, 0, 0, 2] = 0 ∧
        ((addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 1, 2] = 0 ∧
            addDiag0 V ![0, 1, 2, 2] = 0 ∧ addDiag0 V ![0, 0, 1, 1] = 1 ∧
            addDiag0 V ![1, 1, 2, 2] = 1 ∧
            (addDiag0 V ![0, 0, 2, 2] = 0 ∨ addDiag0 V ![0, 0, 2, 2] = 1)) ∨
         (addDiag0 V ![0, 1, 2, 2] = 0 ∧
            addDiag0 V ![0, 0, 1, 2] * addDiag0 V ![1, 2, 2, 2] = 1 ∧
            addDiag0 V ![0, 1, 1, 2] * addDiag0 V ![0, 0, 0, 1] * addDiag0 V ![1, 2, 2, 2] = 1 ∧
            addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
            addDiag0 V ![0, 0, 2, 2] = 1))) ∨
      ((addDiag0 V ![0, 1, 1, 1] = -1 ∨ addDiag0 V ![0, 1, 1, 1] = 1) ∧
        addDiag0 V ![0, 0, 0, 1] = 0 ∧ addDiag0 V ![0, 2, 2, 2] = 0 ∧
        addDiag0 V ![0, 0, 0, 2] = 0 ∧ addDiag0 V ![0, 0, 1, 1] = 1 ∧
        addDiag0 V ![1, 1, 2, 2] = 1 ∧ addDiag0 V ![0, 0, 2, 2] = 1 ∧
        ((addDiag0 V ![0, 0, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
            addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![1, 1, 1, 2] *
              addDiag0 V ![0, 1, 1, 2] = 1) ∨
         (addDiag0 V ![0, 1, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
            addDiag0 V ![0, 0, 1, 2] * addDiag0 V ![1, 2, 2, 2] = 1))) ∨
      (addDiag0 V ![0, 1, 1, 1] = 0 ∧ addDiag0 V ![0, 2, 2, 2] = 0 ∧
        addDiag0 V ![0, 1, 1, 2] = 0 ∧ addDiag0 V ![0, 1, 2, 2] = 0 ∧
        addDiag0 V ![0, 0, 1, 2] * addDiag0 V ![0, 0, 0, 1] * addDiag0 V ![0, 0, 0, 2] = 1 ∧
        addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
        addDiag0 V ![0, 0, 2, 2] = 1) ∨
      (addDiag0 V ![0, 0, 0, 1] = 0 ∧ addDiag0 V ![0, 0, 0, 2] = 0 ∧
        addDiag0 V ![1, 1, 1, 2] = 1 ∧ addDiag0 V ![0, 0, 1, 1] = 1 ∧
        addDiag0 V ![1, 1, 2, 2] = 1 ∧ addDiag0 V ![0, 0, 2, 2] = 1 ∧
        ((addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![0, 2, 2, 2] = 1 ∧
            -addDiag0 V ![0, 0, 1, 2] = 1 ∧
            -(addDiag0 V ![0, 1, 2, 2] * addDiag0 V ![0, 1, 1, 1]) = 1 ∧
            addDiag0 V ![0, 1, 1, 2] = 0) ∨
         (addDiag0 V ![0, 1, 1, 1] * addDiag0 V ![0, 2, 2, 2] = -1 ∧
            -addDiag0 V ![0, 0, 1, 2] = -1 ∧
            -(addDiag0 V ![0, 1, 1, 2] * addDiag0 V ![0, 1, 1, 1]) = -1 ∧
            addDiag0 V ![0, 1, 2, 2] = 0))) ∨
      (addDiag0 V ![0, 1, 1, 1] = 0 ∧ addDiag0 V ![0, 0, 0, 2] = 0 ∧
        addDiag0 V ![0, 0, 1, 2] = 0 ∧
        addDiag0 V ![0, 2, 2, 2] * addDiag0 V ![1, 2, 2, 2] * addDiag0 V ![0, 1, 2, 2] = 1 ∧
        addDiag0 V ![0, 0, 1, 1] = 1 ∧ addDiag0 V ![1, 1, 2, 2] = 1 ∧
        addDiag0 V ![0, 0, 2, 2] = 1 ∧
        (addDiag0 V ![0, 1, 1, 2] = 0 ∨
          (addDiag0 V ![0, 0, 0, 1] * addDiag0 V ![0, 2, 2, 2] * addDiag0 V ![1, 1, 1, 2] = 1 ∧
            -(addDiag0 V ![0, 1, 1, 2] * addDiag0 V ![0, 2, 2, 2]) = 1 ∧
            -(addDiag0 V ![0, 1, 2, 2] * addDiag0 V ![0, 0, 0, 1]) = 1))) := by
      simp only [addDiag0_swap12_V, swap12_val0, swap12_val1, swap12_val2,
        symm_iijk hV1 0 1 2, symm_ikjj hV1 0 1 2, ← symm_ikjj hV1 0 2 1,
        symm_iijj hV1 1 2] at hc
      rcases hc with ⟨a1, a2, a3, a4, ⟨m0, m1, m2, p12, p01, p02⟩ | ⟨m0, m1, m2, p01, p12, p02⟩⟩ |
          ⟨a1, a2, a3, a4, ⟨m0, m1, m2, p01, p12, p02⟩ | ⟨m2, hp1, hp2, p01, p12, p02⟩⟩ |
          ⟨a1, a2, a3, a4, p01, p12, p02, ⟨m0, m2, hp⟩ | ⟨m1, m2, hp⟩⟩ |
          ⟨a1, a2, m1, m2, hp, p01, p12, p02⟩ |
          ⟨a1, a2, a3, p01, p12, p02, ⟨hp1, hp2, hp3, m1⟩ | ⟨hp1, hp2, hp3, m2⟩⟩ |
          ⟨a1, a2, a3, hp, p01, p12, p02, hm | ⟨h1, h2, h3⟩⟩
      · exact Or.inl ⟨a1, a2, a3, a4, Or.inl ⟨m0, m2, m1, p12, p01, p02⟩⟩
      · exact Or.inl ⟨a1, a2, a3, a4, Or.inr ⟨m0, m1, m2, p02, p12, p01⟩⟩
      · exact Or.inr (Or.inl ⟨a1, a2, a3, a4, Or.inl ⟨m0, m2, m1, p01, p12, p02⟩⟩)
      · exact Or.inr (Or.inl ⟨a1, a2, a3, a4, Or.inr ⟨m2, hp1, hp2, p02, p12, p01⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, a4, p02, p12, p01, Or.inl ⟨m0, m2, hp⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, a4, p02, p12, p01, Or.inr ⟨m1, m2, hp⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, m1, m2, hp, p02, p12, p01⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, p02, p12, p01,
          Or.inl ⟨hp1, hp2, hp3, m1⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, p02, p12, p01,
          Or.inr ⟨hp1, hp2, hp3, m2⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, a2, a3, hp, p02, p12, p01, Or.inl hm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, a2, a3, hp, p02, p12, p01,
          Or.inr ⟨h1, h2, h3⟩⟩))))
    rcases nec_neg_ordered hV hVpsd (by rw [rV]; exact hu0) (by rw [rV]; exact hu2)
        (by rw [rV]; exact hu1) (by rw [rV]; exact ue02) (by rw [rV]; exact ue01)
        (by simp only [rV, swap12_val1, swap12_val2]
            rw [← symm_ijjj hU.isSymmetric 1 2, symm_ijjj hU.isSymmetric 2 1, mul_comm]
            exact he12) hcV with h1 | h2
    · exact Or.inr h1
    · rw [hswap] at h2; exact Or.inl h2
  · exfalso; rw [hz0 2 (by decide)] at hk12; norm_num at hk12
  · exfalso; rw [hs0 2 (by decide)] at hk12; norm_num at hk12
  · exfalso; rw [hz0 1 (by decide)] at hk12; norm_num at hk12
  · exfalso; rw [hs0 1 (by decide)] at hk12; norm_num at hk12

end Papers.arxiv_2503_03127
