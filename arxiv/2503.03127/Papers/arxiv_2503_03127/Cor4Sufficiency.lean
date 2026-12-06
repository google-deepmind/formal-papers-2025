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
# Sufficiency Certificates for Corollary `\label{cor4}`

Sum-of-squares positive-semidefiniteness certificates for every clause `(a)`--`(i)` of the
single-zero-diagonal characterization Corollary `\label{cor4}` (`arXiv:2503.03127`,
`main.tex`, lines 2546--2585), including the single-edge clause
`(i)` (`t_{ijjj} = ±1` with all other edges zero) and quantified `(a_4)`.

## Main declarations

* `Papers.arxiv_2503_03127.cor4_suff_a` through `Papers.arxiv_2503_03127.cor4_suff_i`:
  explicit SOS sufficiency proofs for clauses `(a)`--`(i)` of `\label{cor4}`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

private lemma cor4_reindexed_form_perm {T : CubicTensor 4 3 ℝ} (hs : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0) (x : Fin 3 → ℝ) :
    (T.reindex (permFin3 i j k hij hjk hik)).homogForm x =
      x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
        4 * T ![i, k, k, k] * x 0 * x 2 ^ 3 + 4 * T ![j, j, j, k] * x 1 ^ 3 * x 2 +
        4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
        6 * (T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 +
          T ![j, j, k, k] * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![i, i, j, k] * x 0 ^ 2 * x 1 * x 2 + T ![i, j, j, k] * x 0 * x 1 ^ 2 * x 2 +
          T ![i, j, k, k] * x 0 * x 1 * x 2 ^ 2) := by
  let σ := permFin3 i j k hij hjk hik
  have r4 := reindex_four_apply T σ
  rw [cor4_reindexed_form (hs.reindex σ) (by rw [r4]; exact hi) (by rw [r4]; exact hj)
    (by rw [r4]; exact hk) (by rw [r4]; exact h01) (by rw [r4]; exact h02),
    r4, r4, r4, r4, r4, r4, r4, r4, r4, r4, permFin3_zero, permFin3_one, permFin3_two]

private lemma fin3_distinct' {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma sq_eq_one_of_or {a : ℝ} (ha : a = -1 ∨ a = 1) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma zero_or_one_nonneg {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases ha with rfl | rfl <;> norm_num

private lemma diag_nonneg_of_zero_one_one {T : CubicTensor 4 3 ℝ}
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1) :
    ∀ a : Fin 3, 0 ≤ T ![a, a, a, a] := by
  intro a
  rcases fin3_distinct' hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> linarith

private lemma all_edges_zero_of_one_zero {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0)
    (h20 : T ![i, k, k, k] = 0) (h21 : T ![j, k, k, k] = 0) :
    ∀ u v : Fin 3, u ≠ v → T ![u, u, u, v] = 0 := by
  have e10 : T ![j, j, j, i] = 0 := by rw [← symm_ijjj hT]; exact h10
  have e20 : T ![k, k, k, i] = 0 := by rw [← symm_ijjj hT]; exact h20
  have e21 : T ![k, k, k, j] = 0 := by rw [← symm_ijjj hT]; exact h21
  intro u v huv
  rcases fin3_distinct' hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | assumption

private lemma cor4_reindexed_zero_edge {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (he : ∀ u v : Fin 3, u ≠ v → U ![u, u, u, v] = 0) (x : Fin 3 → ℝ) :
    U ![0, 0, 0, 0] * x 0 ^ 4 + U ![1, 1, 1, 1] * x 1 ^ 4 + U ![2, 2, 2, 2] * x 2 ^ 4 +
      6 * (U ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        U ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) +
      12 * (U ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + U ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        U ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) = U.homogForm x := by
  rw [homogForm_three_eq U x, homogForm_three_eval hU,
    he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    symm_ijjj hU 0 1, he 1 0 (by decide), symm_ijjj hU 0 2, he 2 0 (by decide),
    symm_ijjj hU 1 2, he 2 1 (by decide)]
  ring

/-! ### Sufficiency certificates for `\label{cor4}` clauses `(a)`--`(i)` -/

/-- Sufficiency certificate for clause `(a)` of `\label{cor4}`. -/
theorem cor4_suff_a {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0)
    (h20 : T ![i, k, k, k] = 0) (h21 : T ![j, k, k, k] = 0)
    (ha : (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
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
        (T ![b, b, c, c] = 0 ∨ T ![b, b, c, c] = 1))) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  have hd := diag_nonneg_of_zero_one_one hij hjk hik hi hj hk
  have he := all_edges_zero_of_one_zero hs hij hjk hik h01 h02 h10 h12 h20 h21
  have hdiag_nn : ∀ x : Fin 3 → ℝ, 0 ≤ T ![0, 0, 0, 0] * x 0 ^ 4 +
      T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 := fun x ↦ by
    have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; positivity
  rcases ha with ⟨m0, m1, m2, d0, d1, d2⟩ | ⟨m0, m1, m2, d0, d1, d2⟩ |
      ⟨hm, d0, d1, d2⟩ | ⟨a, b, c, hab, hbc, hac, ma, mb, mc, pab, pac, pbc⟩
  · intro x
    obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mp ⟨d0, d1, d2⟩
    rw [← cor4_reindexed_zero_edge hs he x, p0, p1, p2, m0, m1, m2]
    linarith [hdiag_nn x, sq_nonneg (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)]
  · intro x
    have hpair_nn : ∀ u v : Fin 3, u ≠ v →
        (T ![u, u, v, v] = 0 ∨ T ![u, u, v, v] = 1) := by
      have p01' : T ![0, 0, 1, 1] = 0 ∨ T ![0, 0, 1, 1] = 1 := by
        rcases fin3_distinct' hij hjk hik with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first | exact d0 | exact d1 | exact d2 |
            (rw [symm_iijj hs]; exact d0) | (rw [symm_iijj hs]; exact d1) |
            (rw [symm_iijj hs]; exact d2)
      have p02' : T ![0, 0, 2, 2] = 0 ∨ T ![0, 0, 2, 2] = 1 := by
        rcases fin3_distinct' hij hjk hik with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first | exact d0 | exact d1 | exact d2 |
            (rw [symm_iijj hs]; exact d0) | (rw [symm_iijj hs]; exact d1) |
            (rw [symm_iijj hs]; exact d2)
      have p12' : T ![1, 1, 2, 2] = 0 ∨ T ![1, 1, 2, 2] = 1 := by
        rcases fin3_distinct' hij hjk hik with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first | exact d0 | exact d1 | exact d2 |
            (rw [symm_iijj hs]; exact d0) | (rw [symm_iijj hs]; exact d1) |
            (rw [symm_iijj hs]; exact d2)
      intro u v huv
      fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl huv | exact p01' | exact p02' | exact p12' |
          (rw [symm_iijj hs]; exact p01') | (rw [symm_iijj hs]; exact p02') |
          (rw [symm_iijj hs]; exact p12')
    have hp01 := zero_or_one_nonneg (hpair_nn 0 1 (by decide))
    have hp02 := zero_or_one_nonneg (hpair_nn 0 2 (by decide))
    have hp12 := zero_or_one_nonneg (hpair_nn 1 2 (by decide))
    rw [← cor4_reindexed_zero_edge hs he x, m0, m1, m2]
    linarith [hdiag_nn x, show 0 ≤ 6 * (T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 +
      T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 + T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) by positivity]
  · intro x
    rw [← cor4_reindexed_zero_edge hs he x, d0, d1, d2]
    rcases hm with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;> rw [e0, e1, e2]
    · linarith [hdiag_nn x, sq_nonneg (x 0 * x 1 - x 0 * x 2 - x 1 * x 2)]
    · linarith [hdiag_nn x, sq_nonneg (x 0 * x 1 - x 0 * x 2 + x 1 * x 2)]
    · linarith [hdiag_nn x, sq_nonneg (x 0 * x 1 + x 0 * x 2 - x 1 * x 2)]
  · let σ := permFin3 a b c hab hbc hac
    refine (CubicTensor.isPosSemidef_reindex_iff T σ).mp fun x ↦ ?_
    have hU := hs.reindex σ
    have r4 := reindex_four_apply T σ
    have heU : ∀ u v : Fin 3, u ≠ v → (T.reindex σ) ![u, u, u, v] = 0 := fun u v huv ↦ by
      rw [r4]; exact he (σ u) (σ v) (σ.injective.ne huv)
    rw [← cor4_reindexed_zero_edge hU heU x,
      r4, r4, r4, r4, r4, r4, r4, r4, r4, permFin3_zero, permFin3_one, permFin3_two,
      mb, mc, pab, pac]
    have d0' := hd a; have d1' := hd b; have d2' := hd c
    have hpbc := zero_or_one_nonneg pbc
    rcases ma with ma1 | ma1 <;> rw [ma1]
    · linarith [sq_nonneg (x 0 * x 1 - x 0 * x 2),
        show 0 ≤ T ![a, a, a, a] * x 0 ^ 4 + T ![b, b, b, b] * x 1 ^ 4 +
          T ![c, c, c, c] * x 2 ^ 4 + 6 * T ![b, b, c, c] * x 1 ^ 2 * x 2 ^ 2 by positivity]
    · linarith [sq_nonneg (x 0 * x 1 + x 0 * x 2),
        show 0 ≤ T ![a, a, a, a] * x 0 ^ 4 + T ![b, b, b, b] * x 1 ^ 4 +
          T ![c, c, c, c] * x 2 ^ 4 + 6 * T ![b, b, c, c] * x 1 ^ 2 * x 2 ^ 2 by positivity]

/-- Sufficiency certificate for clause `(b)` of `\label{cor4}`. -/
theorem cor4_suff_b {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0) (h12 : T ![j, j, j, k] = 0)
    (p01 : T ![i, i, j, j] = 1) (p12 : T ![j, j, k, k] = 1) (p02 : T ![i, i, k, k] = 1)
    (m0 : T ![i, i, j, k] = 0) (m1 : T ![i, j, j, k] = 0)
    (heq : T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] =
      T ![i, j, k, k] * T ![i, j, j, j])
    (hpm : T ![i, j, k, k] * T ![i, j, j, j] = -1 ∨ T ![i, j, k, k] * T ![i, j, j, j] = 1) :
    T.IsPosSemidef := by
  have hne_prod : T ![i, j, k, k] * T ![i, j, j, j] ≠ 0 := by rcases hpm with h | h <;> norm_num [h]
  have he10 : T ![i, j, j, j] ≠ 0 := fun e ↦ hne_prod (by simp [e])
  have he21 : T ![j, k, k, k] ≠ 0 := fun e ↦ hne_prod (by rw [← heq, e]; ring)
  have he20 : T ![i, k, k, k] ≠ 0 := fun e ↦ hne_prod (by rw [← heq, e]; ring)
  have sq10 := hT.sq_eq_one_of_ne_zero he10
  have sq21 := hT.sq_eq_one_of_ne_zero he21
  have sq20 := hT.sq_eq_one_of_ne_zero he20
  have hm2 : T ![i, j, k, k] = T ![j, k, k, k] * T ![i, k, k, k] := by
    linear_combination -T ![i, j, j, j] * heq +
      (T ![j, k, k, k] * T ![i, k, k, k] - T ![i, j, k, k]) * sq10
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  rw [cor4_reindexed_form_perm hT.isSymmetric hij hjk hik hi hj hk h01 h02,
    h12, p01, p02, p12, m0, m1, hm2]
  have heq' : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
      4 * T ![i, k, k, k] * x 0 * x 2 ^ 3 + 4 * 0 * x 1 ^ 3 * x 2 +
      4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
      6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
      12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
        T ![j, k, k, k] * T ![i, k, k, k] * x 0 * x 1 * x 2 ^ 2) =
      (x 1 ^ 2 + 2 * T ![i, j, j, j] * x 0 * x 1) ^ 2 +
        (x 2 ^ 2 + 2 * T ![j, k, k, k] * x 1 * x 2 + 2 * T ![i, k, k, k] * x 0 * x 2) ^ 2 +
        2 * (x 1 * x 2 + T ![j, k, k, k] * T ![i, k, k, k] * x 0 * x 2) ^ 2 +
        2 * x 0 ^ 2 * x 1 ^ 2 -
        4 * x 0 ^ 2 * x 1 ^ 2 * (T ![i, j, j, j] ^ 2 - 1) -
        4 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 - 1) -
        4 * x 0 ^ 2 * x 2 ^ 2 * (T ![i, k, k, k] ^ 2 - 1) -
        2 * x 0 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 * T ![i, k, k, k] ^ 2 - 1) := by ring
  rw [heq', sq10, sq21, sq20]; norm_num; positivity

/-- Sufficiency certificate for clause `(c)` of `\label{cor4}`. -/
theorem cor4_suff_c {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0) (h20 : T ![i, k, k, k] = 0)
    (h21 : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1)
    (hc : (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
        (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
      ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, k, k] = 0 ∧
        T ![i, j, j, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
        T ![0, 0, 2, 2] = 1) ∨
      (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
        (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧
        T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  rw [cor4_reindexed_form_perm hs hij hjk hik hi hj hk h01 h02, h10, h20, h12]
  have hsq21 := sq_eq_one_of_or h21
  rcases hc with ⟨z0, z1, z2, p12, p02, p01⟩ | ⟨m0, m2, m1, d0, d1, d2⟩ |
      ⟨m0, m2, m1, d0, d1, d2⟩
  · obtain ⟨u0, u1, u2⟩ := (offDiag_zero_iff_reindex4 hs hij hjk hik).mpr ⟨z0, z1, z2⟩
    have hp01 := zero_or_one_nonneg p01; have hp02 := zero_or_one_nonneg p02
    rw [u0, u1, u2, p12]
    have heq : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
        4 * 0 * x 1 ^ 3 * x 2 + 4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
        6 * (T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 +
          1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 + 0 * x 0 * x 1 * x 2 ^ 2) =
        x 1 ^ 4 + (x 2 ^ 2 + 2 * T ![j, k, k, k] * x 1 * x 2) ^ 2 + 2 * x 1 ^ 2 * x 2 ^ 2 +
          6 * T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + 6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 -
          4 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 - 1) := by ring
    rw [heq, hsq21, sub_self, mul_zero, sub_zero]; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    have hsqm := sq_eq_one_of_or m0
    rw [p0, p1, p2, m1, m2]
    have heq : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
        4 * 0 * x 1 ^ 3 * x 2 + 4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![i, i, j, k] * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
          0 * x 0 * x 1 * x 2 ^ 2) =
        x 1 ^ 4 + (x 2 ^ 2 + 2 * T ![j, k, k, k] * x 1 * x 2) ^ 2 + 2 * x 1 ^ 2 * x 2 ^ 2 +
          6 * x 0 ^ 2 * (x 1 + T ![i, i, j, k] * x 2) ^ 2 -
          4 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 - 1) -
          6 * x 0 ^ 2 * x 2 ^ 2 * (T ![i, i, j, k] ^ 2 - 1) := by ring
    rw [heq, hsq21, hsqm]; norm_num; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    have hsqm := sq_eq_one_of_or m1
    rw [p0, p1, p2, m0, m2]
    have heq : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
        4 * 0 * x 1 ^ 3 * x 2 + 4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + T ![i, j, j, k] * x 0 * x 1 ^ 2 * x 2 +
          0 * x 0 * x 1 * x 2 ^ 2) =
        (x 2 ^ 2 + 2 * T ![j, k, k, k] * x 1 * x 2 +
            2 * T ![j, k, k, k] * T ![i, j, j, k] * x 0 * x 1) ^ 2 +
          (x 1 ^ 2 + 2 * T ![i, j, j, k] * x 0 * x 2) ^ 2 +
          2 * (x 1 * x 2 - T ![j, k, k, k] * T ![i, j, j, k] * x 0 * x 2) ^ 2 +
          2 * x 0 ^ 2 * x 1 ^ 2 -
          4 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 - 1) -
          4 * x 0 ^ 2 * x 1 ^ 2 * (T ![j, k, k, k] ^ 2 * T ![i, j, j, k] ^ 2 - 1) -
          4 * x 0 ^ 2 * x 2 ^ 2 * (T ![i, j, j, k] ^ 2 - 1) -
          2 * x 0 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 * T ![i, j, j, k] ^ 2 - 1) -
          8 * x 0 * x 1 ^ 2 * x 2 * T ![i, j, j, k] * (T ![j, k, k, k] ^ 2 - 1) := by ring
    rw [heq, hsq21, hsqm]; norm_num; positivity

/-- Sufficiency certificate for clause `(d)` of `\label{cor4}`. -/
theorem cor4_suff_d {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0)
    (h20 : T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1)
    (h21 : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1)
    (hprod : T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1)
    (p02 : T ![i, i, k, k] = 1) (p12 : T ![j, j, k, k] = 1)
    (m0 : T ![i, i, j, k] = 0) (m1 : T ![i, j, j, k] = 0)
    (p01 : T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) : T.IsPosSemidef := by
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  rw [cor4_reindexed_form_perm hT.isSymmetric hij hjk hik hi hj hk h01 h02,
    h10, h12, p02, p12, m0, m1]
  have hsqa := sq_eq_one_of_or h20; have hsqb := sq_eq_one_of_or h21
  have hm2 : T ![i, j, k, k] = T ![i, k, k, k] * T ![j, k, k, k] := by
    linear_combination T ![i, k, k, k] * T ![j, k, k, k] * hprod -
      T ![i, j, k, k] * T ![j, k, k, k] ^ 2 * hsqa - T ![i, j, k, k] * hsqb
  have hp01 := zero_or_one_nonneg p01
  rw [hm2]
  have heq : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * T ![i, k, k, k] * x 0 * x 2 ^ 3 +
      4 * 0 * x 1 ^ 3 * x 2 + 4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
      6 * (T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
      12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
        T ![i, k, k, k] * T ![j, k, k, k] * x 0 * x 1 * x 2 ^ 2) =
      x 1 ^ 4 + (x 2 ^ 2 + 2 * T ![i, k, k, k] * x 0 * x 2 + 2 * T ![j, k, k, k] * x 1 * x 2) ^ 2 +
        2 * (x 0 * x 2 + T ![i, k, k, k] * T ![j, k, k, k] * x 1 * x 2) ^ 2 +
        6 * T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 -
        4 * x 0 ^ 2 * x 2 ^ 2 * (T ![i, k, k, k] ^ 2 - 1) -
        2 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 * T ![i, k, k, k] ^ 2 +
          2 * T ![j, k, k, k] ^ 2 - 3) := by ring
  rw [heq, hsqa, hsqb]; norm_num; positivity

/-- Sufficiency certificate for clause `(e)` of `\label{cor4}`. -/
theorem cor4_suff_e {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1)
    (h20 : T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1)
    (h12 : T ![j, j, j, k] = 0) (h21 : T ![j, k, k, k] = 0)
    (he : (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
        T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1) ∨
      (T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
        T ![i, i, j, k] * T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  rw [cor4_reindexed_form_perm hs hij hjk hik hi hj hk h01 h02, h12, h21]
  have sq10 := sq_eq_one_of_or h10; have sq20 := sq_eq_one_of_or h20
  rcases he with ⟨z0, z1, z2, p12, p01, p02⟩ | ⟨m2, m1, hprod, d0, d1, d2⟩
  · obtain ⟨u0, u1, u2⟩ := (offDiag_zero_iff_reindex4 hs hij hjk hik).mpr ⟨z0, z1, z2⟩
    have hp12 := zero_or_one_nonneg p12
    rw [u0, u1, u2, p01, p02]
    have heq : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
        4 * T ![i, k, k, k] * x 0 * x 2 ^ 3 + 4 * 0 * x 1 ^ 3 * x 2 + 4 * 0 * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 +
          T ![j, j, k, k] * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 + 0 * x 0 * x 1 * x 2 ^ 2) =
        (x 1 ^ 2 + 2 * T ![i, j, j, j] * x 0 * x 1) ^ 2 +
          (x 2 ^ 2 + 2 * T ![i, k, k, k] * x 0 * x 2) ^ 2 +
          2 * x 0 ^ 2 * x 1 ^ 2 + 2 * x 0 ^ 2 * x 2 ^ 2 +
          6 * T ![j, j, k, k] * x 1 ^ 2 * x 2 ^ 2 -
          4 * x 0 ^ 2 * x 1 ^ 2 * (T ![i, j, j, j] ^ 2 - 1) -
          4 * x 0 ^ 2 * x 2 ^ 2 * (T ![i, k, k, k] ^ 2 - 1) := by ring
    rw [heq, sq10, sq20]; norm_num; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    have hm0 : T ![i, i, j, k] = T ![i, j, j, j] * T ![i, k, k, k] := by
      linear_combination T ![i, j, j, j] * T ![i, k, k, k] * hprod -
        T ![i, i, j, k] * T ![i, k, k, k] ^ 2 * sq10 - T ![i, i, j, k] * sq20
    rw [p0, p1, p2, m1, m2, hm0]
    have heq : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
        4 * T ![i, k, k, k] * x 0 * x 2 ^ 3 + 4 * 0 * x 1 ^ 3 * x 2 + 4 * 0 * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![i, j, j, j] * T ![i, k, k, k] * x 0 ^ 2 * x 1 * x 2 +
          0 * x 0 * x 1 ^ 2 * x 2 + 0 * x 0 * x 1 * x 2 ^ 2) =
        6 * (x 0 * (T ![i, j, j, j] * x 1 + T ![i, k, k, k] * x 2) +
            (x 1 ^ 2 - T ![i, j, j, j] * T ![i, k, k, k] * x 1 * x 2 + x 2 ^ 2) / 3) ^ 2 +
          (1 / 3) * (T ![i, j, j, j] * x 1 + T ![i, k, k, k] * x 2) ^ 4 +
          2 * x 1 ^ 2 * x 2 ^ 2 := by
      rcases h10 with h | h <;> rcases h20 with g | g <;> rw [h, g] <;> ring
    rw [heq]; positivity

/-- Sufficiency certificate for clause `(f)` of `\label{cor4}`. -/
theorem cor4_suff_f {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1)
    (h21 : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1)
    (h20 : T ![i, k, k, k] = 0) (h12 : T ![j, j, j, k] = 0)
    (z0 : T ![0, 0, 1, 2] = 0) (z1 : T ![0, 1, 1, 2] = 0) (z2 : T ![0, 1, 2, 2] = 0)
    (p02 : T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)
    (p01 : T ![i, i, j, j] = 1) (p12 : T ![j, j, k, k] = 1) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  obtain ⟨u0, u1, u2⟩ := (offDiag_zero_iff_reindex4 hs hij hjk hik).mpr ⟨z0, z1, z2⟩
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  rw [cor4_reindexed_form_perm hs hij hjk hik hi hj hk h01 h02,
    h20, h12, p01, p12, u0, u1, u2]
  have sq10 := sq_eq_one_of_or h10; have sq21 := sq_eq_one_of_or h21
  have hp02 := zero_or_one_nonneg p02
  have heq : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
      4 * 0 * x 1 ^ 3 * x 2 + 4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
      6 * (1 * x 0 ^ 2 * x 1 ^ 2 + T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
      12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 + 0 * x 0 * x 1 * x 2 ^ 2) =
      (x 1 ^ 2 + 2 * T ![i, j, j, j] * x 0 * x 1) ^ 2 +
        (x 2 ^ 2 + 2 * T ![j, k, k, k] * x 1 * x 2) ^ 2 + 2 * x 0 ^ 2 * x 1 ^ 2 +
        2 * x 1 ^ 2 * x 2 ^ 2 + 6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 -
        4 * x 0 ^ 2 * x 1 ^ 2 * (T ![i, j, j, j] ^ 2 - 1) -
        4 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 - 1) := by ring
  rw [heq, sq10, sq21]; norm_num; positivity

/-- Sufficiency certificate for clause `(g)` of `\label{cor4}`. -/
theorem cor4_suff_g {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h12 : T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) (heq12 : T ![j, j, j, k] = T ![j, k, k, k])
    (hg : (T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
        T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
        (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
      ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
        T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
      (T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧ T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
        T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
        T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
        T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  rw [cor4_reindexed_form_perm hs hij hjk hik hi hj hk h01 h02, ← heq12]
  rcases hg with ⟨h10, h20, z0, z1, z2, p12, p01, p02⟩ |
      ⟨m0, h10, h20, m1, m2, d0, d1, d2⟩ |
      ⟨r1, r2, r3, r4', _, d0, d1, d2⟩
  · obtain ⟨u0, u1, u2⟩ := (offDiag_zero_iff_reindex4 hs hij hjk hik).mpr ⟨z0, z1, z2⟩
    have hp01 := zero_or_one_nonneg p01; have hp02 := zero_or_one_nonneg p02
    rw [h10, h20, u0, u1, u2, p12]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
        4 * T ![j, j, j, k] * x 1 ^ 3 * x 2 + 4 * T ![j, j, j, k] * x 1 * x 2 ^ 3 +
        6 * (T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 +
          1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 + 0 * x 0 * x 1 * x 2 ^ 2) =
        (x 1 + T ![j, j, j, k] * x 2) ^ 4 +
          6 * T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + 6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 := by
      rcases h12 with h | h <;> rw [h] <;> ring
    rw [hsos]; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    rw [h10, h20, m1, m2, p0, p1, p2]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
        4 * T ![j, j, j, k] * x 1 ^ 3 * x 2 + 4 * T ![j, j, j, k] * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![i, i, j, k] * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
          0 * x 0 * x 1 * x 2 ^ 2) =
        (x 1 + T ![j, j, j, k] * x 2) ^ 4 +
          6 * x 0 ^ 2 * (x 1 + T ![i, i, j, k] * x 2) ^ 2 := by
      rcases h12 with h | h <;> rcases m0 with m | m <;> rw [h, m] <;> ring
    rw [hsos]; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    have h10_pm : T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1 :=
      hT.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at r1
    have h20_pm : T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1 :=
      hT.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at r2
    have sq10 := sq_eq_one_of_or h10_pm; have sq20 := sq_eq_one_of_or h20_pm
    have hm2 : T ![i, j, k, k] = T ![i, j, j, j] := by
      linear_combination T ![i, j, j, j] * r1 - T ![i, j, k, k] * sq10
    have hm1 : T ![i, j, j, k] = T ![i, k, k, k] := by
      linear_combination T ![i, k, k, k] * r2 - T ![i, j, j, k] * sq20
    have hm0 : T ![i, i, j, k] = T ![i, j, j, j] * T ![i, k, k, k] := by
      linear_combination T ![i, j, j, j] * T ![i, k, k, k] * r3 -
        T ![i, i, j, k] * T ![i, k, k, k] ^ 2 * sq10 - T ![i, i, j, k] * sq20
    have h12e : T ![j, j, j, k] = T ![i, j, j, j] * T ![i, k, k, k] := by
      rw [hm2] at r4'
      linear_combination T ![i, k, k, k] * T ![i, j, j, j] * r4' -
        T ![j, j, j, k] * T ![i, j, j, j] ^ 2 * sq20 - T ![j, j, j, k] * sq10
    rw [p0, p1, p2, hm2, hm1, hm0, h12e]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
        4 * T ![i, k, k, k] * x 0 * x 2 ^ 3 +
        4 * (T ![i, j, j, j] * T ![i, k, k, k]) * x 1 ^ 3 * x 2 +
        4 * (T ![i, j, j, j] * T ![i, k, k, k]) * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![i, j, j, j] * T ![i, k, k, k] * x 0 ^ 2 * x 1 * x 2 +
          T ![i, k, k, k] * x 0 * x 1 ^ 2 * x 2 + T ![i, j, j, j] * x 0 * x 1 * x 2 ^ 2) =
        (T ![i, j, j, j] * x 1 + T ![i, k, k, k] * x 2) ^ 2 *
          ((T ![i, j, j, j] * x 1 + T ![i, k, k, k] * x 2 + 2 * x 0) ^ 2 + 2 * x 0 ^ 2) := by
      rcases h10_pm with a | a <;> rcases h20_pm with b | b <;> rw [a, b] <;> ring
    rw [hsos]; positivity

/-- Sufficiency certificate for clause `(h)` of `\label{cor4}`. -/
theorem cor4_suff_h {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h12 : T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) (heq12 : T ![j, j, j, k] = -T ![j, k, k, k])
    (hh : (T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
        T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
        (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
      ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, j] = 0 ∧
        T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
      ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, k, k, k] = 0 ∧
        T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
        T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  have he21 : T ![j, k, k, k] = -T ![j, j, j, k] := by linarith
  rw [cor4_reindexed_form_perm hs hij hjk hik hi hj hk h01 h02, he21]
  rcases hh with ⟨h10, h20, z0, z1, z2, p12, p01, p02⟩ |
      ⟨m0, h10, h20, m1, m2, d0, d1, d2⟩ |
      ⟨h10, h20, m0, m2, hprod, d0, d1, d2⟩
  · obtain ⟨u0, u1, u2⟩ := (offDiag_zero_iff_reindex4 hs hij hjk hik).mpr ⟨z0, z1, z2⟩
    have hp01 := zero_or_one_nonneg p01; have hp02 := zero_or_one_nonneg p02
    rw [h10, h20, u0, u1, u2, p12]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
        4 * T ![j, j, j, k] * x 1 ^ 3 * x 2 + 4 * -T ![j, j, j, k] * x 1 * x 2 ^ 3 +
        6 * (T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 +
          1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 + 0 * x 0 * x 1 * x 2 ^ 2) =
        (x 1 ^ 2 - x 2 ^ 2 + 2 * T ![j, j, j, k] * x 1 * x 2) ^ 2 + 4 * x 1 ^ 2 * x 2 ^ 2 +
          6 * T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + 6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 := by
      rcases h12 with h | h <;> rw [h] <;> ring
    rw [hsos]; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    rw [h10, h20, m1, m2, p0, p1, p2]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * 0 * x 0 * x 1 ^ 3 + 4 * 0 * x 0 * x 2 ^ 3 +
        4 * T ![j, j, j, k] * x 1 ^ 3 * x 2 + 4 * -T ![j, j, j, k] * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![i, i, j, k] * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
          0 * x 0 * x 1 * x 2 ^ 2) =
        (x 1 ^ 2 - x 2 ^ 2 + 2 * T ![j, j, j, k] * x 1 * x 2) ^ 2 + 4 * x 1 ^ 2 * x 2 ^ 2 +
          6 * x 0 ^ 2 * (x 1 + T ![i, i, j, k] * x 2) ^ 2 := by
      rcases h12 with h | h <;> rcases m0 with m | m <;> rw [h, m] <;> ring
    rw [hsos]; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    have sq10 := sq_eq_one_of_or h10; have sq12 := sq_eq_one_of_or h12
    have hm1 : T ![i, j, j, k] = T ![i, j, j, j] * T ![j, j, j, k] := by
      linear_combination T ![i, j, j, j] * T ![j, j, j, k] * hprod -
        T ![i, j, j, k] * T ![j, j, j, k] ^ 2 * sq10 - T ![i, j, j, k] * sq12
    rw [h20, m0, m2, p0, p1, p2, hm1]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
        4 * 0 * x 0 * x 2 ^ 3 + 4 * T ![j, j, j, k] * x 1 ^ 3 * x 2 +
        4 * -T ![j, j, j, k] * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + T ![i, j, j, j] * T ![j, j, j, k] * x 0 * x 1 ^ 2 * x 2 +
          0 * x 0 * x 1 * x 2 ^ 2) =
        (x 1 ^ 2 + 2 * x 1 * (T ![i, j, j, j] * x 0 + T ![j, j, j, k] * x 2) - x 2 ^ 2) ^ 2 +
          2 * x 1 ^ 2 * (T ![i, j, j, j] * x 0 + T ![j, j, j, k] * x 2) ^ 2 +
          2 * x 2 ^ 2 * (T ![i, j, j, j] * x 0 + x 1) ^ 2 + 4 * x 0 ^ 2 * x 2 ^ 2 := by
      rcases h10 with a | a <;> rcases h12 with b | b <;> rw [a, b] <;> ring
    rw [hsos]; positivity

/-- Sufficiency certificate for the single-edge clause `(i)` of `\label{cor4}`. -/
theorem cor4_suff_i {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 1) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1)
    (h20 : T ![i, k, k, k] = 0) (h12 : T ![j, j, j, k] = 0) (h21 : T ![j, k, k, k] = 0)
    (hi_sub : (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        T ![i, i, j, j] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
        (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
      (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
        (T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  refine (CubicTensor.isPosSemidef_reindex_iff T (permFin3 i j k hij hjk hik)).mp fun x ↦ ?_
  rw [cor4_reindexed_form_perm hs hij hjk hik hi hj hk h01 h02, h20, h12, h21]
  rcases hi_sub with ⟨z0, z1, z2, p01, p02, p12⟩ | ⟨m0, m1, m2, d0, d1, d2⟩
  · obtain ⟨u0, u1, u2⟩ := (offDiag_zero_iff_reindex4 hs hij hjk hik).mpr ⟨z0, z1, z2⟩
    have hp02 := zero_or_one_nonneg p02; have hp12 := zero_or_one_nonneg p12
    rw [u0, u1, u2, p01]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
        4 * 0 * x 0 * x 2 ^ 3 + 4 * 0 * x 1 ^ 3 * x 2 + 4 * 0 * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 +
          T ![j, j, k, k] * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 + 0 * x 0 * x 1 * x 2 ^ 2) =
        (x 1 ^ 2 + 2 * T ![i, j, j, j] * x 0 * x 1) ^ 2 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 2 ^ 4 +
          6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 + 6 * T ![j, j, k, k] * x 1 ^ 2 * x 2 ^ 2 := by
      rcases h10 with a | a <;> rw [a] <;> ring
    rw [hsos]; positivity
  · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex4 hs hij hjk hik).mpr ⟨d0, d1, d2⟩
    rw [m0, m1, p0, p1, p2]
    have hsos : x 1 ^ 4 + x 2 ^ 4 + 4 * T ![i, j, j, j] * x 0 * x 1 ^ 3 +
        4 * 0 * x 0 * x 2 ^ 3 + 4 * 0 * x 1 ^ 3 * x 2 + 4 * 0 * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
          T ![i, j, k, k] * x 0 * x 1 * x 2 ^ 2) =
        (x 1 ^ 2 + 2 * T ![i, j, j, j] * x 0 * x 1) ^ 2 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 2 ^ 4 +
          6 * x 2 ^ 2 * (x 0 + T ![i, j, k, k] * x 1) ^ 2 := by
      rcases h10 with a | a <;> rcases m2 with b | b <;> rw [a, b] <;> ring
    rw [hsos]; positivity

end Papers.arxiv_2503_03127
