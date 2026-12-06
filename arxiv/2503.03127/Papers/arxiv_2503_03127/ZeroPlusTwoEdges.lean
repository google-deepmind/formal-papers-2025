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
# Positive Definiteness for Zero-Sum and Two Nonzero-Sum Edges in `\widehat{\mathcal{E}}_{4,3}`

Formalization of Theorem `\label{th3.9}` from Li Ye and Yisheng Song (`arXiv:2503.03127`,
`main.tex` lines 761--1046).

## Main declarations

* `Papers.arxiv_2503_03127.th3_9`: positive-definiteness equivalence.

## Source correspondence

* `main.tex` (`arXiv:2503.03127`, lines 761--1046):
  - `\label{th3.9}` -> `th3_9`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private symmetry, normalization, and evaluation helpers -/

private lemma perm_four {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (idx jdx : Fin 4 → Fin 3) (π : Equiv.Perm (Fin 4)) (h : idx ∘ π = jdx) : T jdx = T idx := by
  rw [← h]; exact hT π idx

private lemma symm_swap01 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b c d : Fin 3) :
    T ![b, a, c, d] = T ![a, b, c, d] :=
  perm_four hT _ _ (Equiv.swap 0 1) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma symm_swap12 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, c, b, d] = T ![a, b, c, d] :=
  perm_four hT _ _ (Equiv.swap 1 2) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma symm_swap23 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, b, d, c] = T ![a, b, c, d] :=
  perm_four hT _ _ (Equiv.swap 2 3) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma fin3_distinct_cases {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma offDiag_zero_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ↔
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0) := by
  rcases fin3_distinct_cases hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · rw [symm_iijk hT 0 1 2, symm_ikjj hT 0 1 2, ← symm_ikjj hT 0 2 1]; tauto
  · rw [symm_ijjk hT 0 1 2, perm_four hT ![0, 0, 1, 2] ![1, 0, 0, 2] (Equiv.swap 0 2)
      (funext fun x ↦ by fin_cases x <;> rfl), symm_swap01 hT 0 1 2 2]; tauto
  · rw [symm_swap23 hT 1 1 0 2, symm_ijjk hT 0 1 2, symm_swap23 hT 1 2 0 2,
      symm_swap12 hT 1 0 2 2, symm_swap01 hT 0 1 2 2, ← symm_ijkk hT 1 2 0]; tauto
  · rw [symm_ijkk hT 0 1 2, symm_swap01 hT 0 2 0 1, symm_swap12 hT 0 0 2 1, symm_iijk hT 0 1 2,
      symm_swap01 hT 0 2 1 1, symm_ikjj hT 0 1 2]; tauto
  · rw [symm_swap23 hT 2 2 0 1, symm_ijkk hT 0 1 2, perm_four hT ![0, 1, 1, 2] ![2, 1, 1, 0]
      (Equiv.swap 0 3) (funext fun x ↦ by fin_cases x <;> rfl), ← symm_ijkk hT 2 1 0,
      symm_iijk hT 0 1 2]; tauto

private lemma pairDiag_one_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ↔
      (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  have s10 := symm_iijj hT 0 1; have s20 := symm_iijj hT 0 2; have s21 := symm_iijj hT 1 2
  rcases fin3_distinct_cases hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all <;> tauto

private lemma sq_eq_one_of_or {a : ℝ} (ha : a = -1 ∨ a = 1) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma edge_zero_or_pm_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {a b : Fin 3}
    (hmul : T ![a, a, a, b] * T ![a, b, b, b] = 0)
    (hsum : T ![a, a, a, b] + T ![a, b, b, b] ≠ 0) :
    ((T ![a, a, a, b] = -1 ∨ T ![a, a, a, b] = 1) ∧ T ![a, b, b, b] = 0) ∨
      (T ![a, a, a, b] = 0 ∧ (T ![a, b, b, b] = -1 ∨ T ![a, b, b, b] = 1)) := by
  rcases mul_eq_zero.mp hmul with h | h
  · exact Or.inr ⟨h, hT.inSetE.eq_neg_one_or_one_of_ne_zero (fun h' ↦ hsum (by simp [h, h']))⟩
  · exact Or.inl ⟨hT.inSetE.eq_neg_one_or_one_of_ne_zero (fun h' ↦ hsum (by simp [h, h'])), h⟩

private lemma edge_both_zero {a b : ℝ} (hmul : a * b = 0) (hsum : a + b = 0) : a = 0 ∧ b = 0 := by
  rcases mul_eq_zero.mp hmul with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

private lemma edge_zero_of_mul_pm {a b : ℝ} (hmul : a * b = 0) (ha : a = -1 ∨ a = 1) : b = 0 := by
  rcases ha with rfl | rfl <;> linarith

private lemma eq3_zero_or_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) : T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1 := by
  rcases eq3 hT hpd hij with ⟨h, _, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]

private lemma eq3_one_of_ne_zero {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) (hne : T ![i, i, i, j] ≠ 0 ∨ T ![i, j, j, j] ≠ 0) :
    T ![i, i, j, j] = 1 := by
  rcases eq3 hT hpd hij with ⟨_, h1, h2⟩ | ⟨h, _⟩
  · rcases hne with hne1 | hne2 <;> contradiction
  · exact h

private lemma homogForm_inHatSetE_eval {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (x₀ x₁ x₂ : ℝ) :
    T.homogForm ![x₀, x₁, x₂] = x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
      4 * T ![0, 0, 0, 1] * x₀ ^ 3 * x₁ + 4 * T ![0, 0, 0, 2] * x₀ ^ 3 * x₂ +
      4 * T ![0, 1, 1, 1] * x₀ * x₁ ^ 3 + 4 * T ![1, 1, 1, 2] * x₁ ^ 3 * x₂ +
      4 * T ![0, 2, 2, 2] * x₀ * x₂ ^ 3 + 4 * T ![1, 2, 2, 2] * x₁ * x₂ ^ 3 +
      6 * T ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 + 6 * T ![0, 0, 2, 2] * x₀ ^ 2 * x₂ ^ 2 +
      6 * T ![1, 1, 2, 2] * x₁ ^ 2 * x₂ ^ 2 + 12 * T ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ +
      12 * T ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ + 12 * T ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2 := by
  rw [homogForm_three_eval hT.isSymmetric, diag_eq_apply_const T 0, diag_eq_apply_const T 1,
    diag_eq_apply_const T 2, hT.diag_eq_one 0, hT.diag_eq_one 1, hT.diag_eq_one 2]; ring

private lemma isPosDef_of_homogForm_eq_zero {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (hz : ∀ x : Fin 3 → ℝ, U.homogForm x = 0 → x = 0) : U.IsPosDef :=
  (lem2_1 (by decide : 0 < 3)).mpr
    ⟨hz, ![1, 0, 0], vec3_ne_zero (Or.inl one_ne_zero), by
      rw [homogForm_inHatSetE_eval hU]; norm_num⟩

private lemma zero_of_add2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩

private lemma zero_of_add3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by linarith, by linarith, by linarith⟩

private lemma zero_of_add4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma zero_of_add5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (h : a + b + c + d + e = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma zero_of_pow4 {a : ℝ} (h : a ^ 4 = 0) : a = 0 :=
  sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linear_combination h))

private lemma vec3_eq_zero_of_coords {x : Fin 3 → ℝ} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    x = 0 := funext fun k ↦ by fin_cases k <;> assumption

private noncomputable def normTensor (T : CubicTensor 4 3 ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s₀ s₂ : ℝ) : CubicTensor 4 3 ℝ :=
  (T.reindex (permFin3 i j k hij hjk hik)).signFlip ![s₀, 1, s₂]

private lemma signFlip_reindex_spec {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {s₀ s₂ : ℝ} (hs₀ : s₀ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (hc0 : T ![i, i, i, k] = 0) (hc1 : T ![i, k, k, k] = 0) :
    let W := normTensor T hij hjk hik s₀ s₂
    InHatSetE W ∧ (W.IsPosDef ↔ T.IsPosDef) ∧
    W ![0, 0, 0, 1] = T ![i, i, i, j] * s₀ ∧ W ![0, 1, 1, 1] = T ![i, j, j, j] * s₀ ∧
    W ![1, 1, 1, 2] = T ![j, j, j, k] * s₂ ∧ W ![1, 2, 2, 2] = T ![j, k, k, k] * s₂ ∧
    W ![0, 0, 0, 2] = 0 ∧ W ![0, 2, 2, 2] = 0 ∧
    W ![0, 0, 1, 1] = T ![i, i, j, j] ∧ W ![1, 1, 2, 2] = T ![j, j, k, k] ∧
    W ![0, 0, 2, 2] = T ![i, i, k, k] ∧ W ![0, 0, 1, 2] = T ![i, i, j, k] * s₂ ∧
    W ![0, 1, 1, 2] = T ![i, j, j, k] * s₀ * s₂ ∧ W ![0, 1, 2, 2] = T ![i, j, k, k] * s₀ := by
  let σ := permFin3 i j k hij hjk hik
  have hsv := isSignVec_vec3 (sq_eq_one_iff.mp hs₀).symm (Or.inr rfl)
    (sq_eq_one_iff.mp hs₂).symm
  dsimp only [normTensor]
  refine ⟨hT.reindex_signFlip σ hsv,
    (isPosDef_signFlip_iff_of_isSignVec _ hsv).trans (isPosDef_reindex_iff T σ), ?_⟩
  have c0 : (![s₀, 1, s₂] : Fin 3 → ℝ) 0 = s₀ := rfl
  have c1 : (![s₀, 1, s₂] : Fin 3 → ℝ) 1 = 1 := rfl
  have c2 : (![s₀, 1, s₂] : Fin 3 → ℝ) 2 = s₂ := rfl
  simp only [signFlip_four_apply, reindex_four_apply,
    permFin3_zero, permFin3_one, permFin3_two, c0, c1, c2, hc0, hc1]
  exact ⟨by linear_combination (T ![i, i, i, j] * s₀) * hs₀,
    by ring, by ring, by linear_combination (T ![j, k, k, k] * s₂) * hs₂,
    by ring, by ring, by linear_combination T ![i, i, j, j] * hs₀,
    by linear_combination T ![j, j, k, k] * hs₂,
    by linear_combination (T ![i, i, k, k] * s₂ ^ 2) * hs₀ + T ![i, i, k, k] * hs₂,
    by linear_combination (T ![i, i, j, k] * s₂) * hs₀, by ring,
    by linear_combination (T ![i, j, k, k] * s₀) * hs₂⟩

/-! ### Normalized sufficiency (`←`) certificates -/

private lemma suff_a1_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0) (h12 : W ![1, 1, 1, 2] = 0)
    (h21 : W ![1, 2, 2, 2] = 1) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 0) (hm1 : W ![0, 1, 1, 2] = 0) (hm2 : W ![0, 1, 2, 2] = 0)
    (hp0 : W ![0, 0, 1, 1] = 1) (hp1 : W ![1, 1, 2, 2] = 1)
    (hp2 : W ![0, 0, 2, 2] = 0 ∨ W ![0, 0, 2, 2] = 1) : W.IsPosDef := by
  have hp2nn : 0 ≤ W ![0, 0, 2, 2] := by rcases hp2 with h | h <;> norm_num [h]
  refine isPosDef_of_homogForm_eq_zero hW fun x hx ↦ ?_
  have hform : W.homogForm x = x 1 ^ 4 + (x 0 ^ 2 + 2 * x 0 * x 1) ^ 2 +
      (x 2 ^ 2 + 2 * x 1 * x 2) ^ 2 + 2 * (x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2) +
      6 * W ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
      hm2, hp0, hp1]; ring
  rw [hform] at hx
  obtain ⟨t1, t2, t3, _, _⟩ := zero_of_add5 (by positivity) (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity) hx
  have hx1 : x 1 = 0 := zero_of_pow4 t1
  exact vec3_eq_zero_of_coords (by simpa [hx1] using sq_eq_zero_iff.mp t2) hx1
    (by simpa [hx1] using sq_eq_zero_iff.mp t3)

private lemma suff_a2_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0) (h12 : W ![1, 1, 1, 2] = 0)
    (h21 : W ![1, 2, 2, 2] = 1) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 0) (hm2 : W ![0, 1, 2, 2] = 0) (hp0 : W ![0, 0, 1, 1] = 1)
    (hp1 : W ![1, 1, 2, 2] = 1) (hp2 : W ![0, 0, 2, 2] = 1)
    (hm1 : W ![0, 1, 1, 2] = -1 ∨ W ![0, 1, 1, 2] = 1) : W.IsPosDef := by
  refine isPosDef_of_homogForm_eq_zero hW fun x hx ↦ ?_
  rcases hm1 with hm1 | hm1
  · have hform : W.homogForm x =
        (x 2 ^ 2 + 2 * x 1 * x 2 - x 0 ^ 2 - 2 * x 0 * x 1) ^ 2 +
        (x 0 * x 1 + x 1 * x 2 + 2 * x 0 * x 2) ^ 2 +
        (x 1 * x 2 - x 0 * x 1) ^ 2 + (x 1 ^ 2 - 2 * x 0 * x 2) ^ 2 := by
      rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0,
        hm1, hm2, hp0, hp1, hp2]; ring
    rw [hform] at hx
    obtain ⟨z1, z2, z3, z4⟩ :=
      zero_of_add4 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hx
    have s1 := sq_eq_zero_iff.mp z1; have s2 := sq_eq_zero_iff.mp z2
    have s3 : x 1 * (x 2 - x 0) = 0 := by linear_combination sq_eq_zero_iff.mp z3
    have s4 := sq_eq_zero_iff.mp z4
    rcases mul_eq_zero.mp s3 with hx1 | hx20
    · have h02z : x 0 * x 2 = 0 := by linear_combination -(1 / 2) * s4 + (1 / 2) * hx1 * x 1
      have h0sq : x 0 ^ 2 = x 2 ^ 2 := by linear_combination -s1 + 2 * (x 2 - x 0) * hx1
      rcases mul_eq_zero.mp h02z with hx0 | hx2
      · exact vec3_eq_zero_of_coords hx0 hx1 (sq_eq_zero_iff.mp (by rw [← h0sq, hx0]; norm_num))
      · exact vec3_eq_zero_of_coords (sq_eq_zero_iff.mp (by rw [h0sq, hx2]; norm_num)) hx1 hx2
    · have hx2 : x 2 = x 0 := by linarith
      rw [hx2] at s2 s4
      rcases mul_eq_zero.mp (by linear_combination (1 / 2) * s2 : x 0 * (x 1 + x 0) = 0) with
        hx0 | hx10
      · exact vec3_eq_zero_of_coords hx0
          (sq_eq_zero_iff.mp (by linear_combination s4 + 2 * x 0 * hx0)) (by rw [hx2, hx0])
      · have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linear_combination -s4 + (x 1 - x 0) * hx10)
        exact vec3_eq_zero_of_coords hx0 (by linarith) (by rw [hx2, hx0])
  · have hform : W.homogForm x =
        (x 0 ^ 2 + 2 * x 0 * x 1 + x 2 ^ 2 + 2 * x 1 * x 2) ^ 2 + x 1 ^ 4 +
        (x 1 * x 2 + x 0 * x 1 - 2 * x 0 * x 2) ^ 2 + (x 1 * x 2 + x 0 * x 1) ^ 2 := by
      rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0,
        hm1, hm2, hp0, hp1, hp2]; ring
    rw [hform] at hx
    obtain ⟨z1, z2, _, _⟩ :=
      zero_of_add4 (sq_nonneg _) (by positivity) (sq_nonneg _) (sq_nonneg _) hx
    have hx1 : x 1 = 0 := zero_of_pow4 z2
    obtain ⟨h0, h2⟩ := zero_of_add2 (sq_nonneg (x 0)) (sq_nonneg (x 2))
      (by simpa [hx1] using sq_eq_zero_iff.mp z1)
    exact vec3_eq_zero_of_coords (sq_eq_zero_iff.mp h0) hx1 (sq_eq_zero_iff.mp h2)

private lemma suff_a3_norm_1 {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0) (h12 : W ![1, 1, 1, 2] = 0)
    (h21 : W ![1, 2, 2, 2] = 1) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = -1) (hm1 : W ![0, 1, 1, 2] = -1) (hm2 : W ![0, 1, 2, 2] = 0)
    (hp0 : W ![0, 0, 1, 1] = 1) (hp1 : W ![1, 1, 2, 2] = 1) (hp2 : W ![0, 0, 2, 2] = 1) :
    W.IsPosDef := by
  refine isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 32) fun x ↦ ?_
  let S : ℝ := (31 : ℝ) / 32 * (x 0 ^ 2 + (-32 : ℝ) / 93 * x 1 ^ 2 + (-16 : ℝ) / 31 * x 2 ^ 2 +
      (64 : ℝ) / 31 * x 0 * x 1 + (-64 : ℝ) / 31 * x 1 * x 2) ^ 2 +
    (7625 : ℝ) / 8928 * (x 1 ^ 2 + (-4512 : ℝ) / 7625 * x 2 ^ 2 + (6144 : ℝ) / 7625 * x 0 * x 1 +
      (-11904 : ℝ) / 7625 * x 0 * x 2 + (-6144 : ℝ) / 7625 * x 1 * x 2) ^ 2 +
    (100439 : ℝ) / 244000 * (x 2 ^ 2 + (107232 : ℝ) / 100439 * x 0 * x 1 +
      (-4096 : ℝ) / 2137 * x 0 * x 2 + (64 : ℝ) / 47 * x 1 * x 2) ^ 2 +
    (456172 : ℝ) / 301317 * (x 0 * x 1 + (-156933 : ℝ) / 114043 * x 0 * x 2 +
      (-87617 : ℝ) / 228086 * x 1 * x 2) ^ 2 + (56746 : ℝ) / 61513 * (x 1 * x 2) ^ 2 +
    (61513 : ℝ) / 114043 * (x 0 * x 2 + (22777 : ℝ) / 61513 * x 1 * x 2) ^ 2
  have hform : W.homogForm x = (1 : ℝ) / 32 * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) + S := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
      hm2, hp0, hp1, hp2]; dsimp only [S]; ring1
  rw [Fin.sum_univ_three]; linarith [show 0 ≤ S by dsimp only [S]; positivity]

private lemma suff_a3_norm_2 {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0) (h12 : W ![1, 1, 1, 2] = 0)
    (h21 : W ![1, 2, 2, 2] = 1) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 0) (hm1 : W ![0, 1, 1, 2] = -1) (hm2 : W ![0, 1, 2, 2] = -1)
    (hp0 : W ![0, 0, 1, 1] = 1) (hp1 : W ![1, 1, 2, 2] = 1) (hp2 : W ![0, 0, 2, 2] = 1) :
    W.IsPosDef := by
  refine isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 32) fun x ↦ ?_
  let S : ℝ := (31 : ℝ) / 32 * (x 0 ^ 2 + (-32 : ℝ) / 93 * x 1 ^ 2 + (-16 : ℝ) / 31 * x 2 ^ 2 +
      (64 : ℝ) / 31 * x 0 * x 1 + (-32 : ℝ) / 31 * x 1 * x 2) ^ 2 +
    (7625 : ℝ) / 8928 * (x 1 ^ 2 + (-4512 : ℝ) / 7625 * x 2 ^ 2 + (6144 : ℝ) / 7625 * x 0 * x 1 +
      (-11904 : ℝ) / 7625 * x 0 * x 2 + (-3072 : ℝ) / 7625 * x 1 * x 2) ^ 2 +
    (100439 : ℝ) / 244000 * (x 2 ^ 2 + (-64 : ℝ) / 47 * x 0 * x 1 +
      (-4096 : ℝ) / 2137 * x 0 * x 2 + (312384 : ℝ) / 100439 * x 1 * x 2) ^ 2 +
    (172 : ℝ) / 141 * (x 0 * x 1 + (141 : ℝ) / 172 * x 0 * x 2 + (-41 : ℝ) / 86 * x 1 * x 2) ^ 2 +
    (950671 : ℝ) / 367564 * (x 0 * x 2 + (-590510 : ℝ) / 950671 * x 1 * x 2) ^ 2 +
    (226984 : ℝ) / 950671 * (x 1 * x 2) ^ 2
  have hform : W.homogForm x = (1 : ℝ) / 32 * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) + S := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
      hm2, hp0, hp1, hp2]; dsimp only [S]; ring1
  rw [Fin.sum_univ_three]; linarith [show 0 ≤ S by dsimp only [S]; positivity]

private lemma suff_b1_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0) (h12 : W ![1, 1, 1, 2] = 1)
    (h21 : W ![1, 2, 2, 2] = 0) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 0) (hm1 : W ![0, 1, 1, 2] = 0) (hm2 : W ![0, 1, 2, 2] = 0)
    (hp0 : W ![0, 0, 1, 1] = 1) (hp1 : W ![1, 1, 2, 2] = 1)
    (hp2 : W ![0, 0, 2, 2] = 0 ∨ W ![0, 0, 2, 2] = 1) : W.IsPosDef := by
  have hp2nn : 0 ≤ W ![0, 0, 2, 2] := by rcases hp2 with h | h <;> norm_num [h]
  refine isPosDef_of_homogForm_eq_zero hW fun x hx ↦ ?_
  have hform : W.homogForm x = (x 0 ^ 2 + 2 * x 0 * x 1) ^ 2 + (x 1 ^ 2 + 2 * x 1 * x 2) ^ 2 +
      x 2 ^ 4 + 2 * (x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2) +
      6 * W ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
      hm2, hp0, hp1]; ring
  rw [hform] at hx
  obtain ⟨t1, t2, t3, _, _⟩ := zero_of_add5 (sq_nonneg _) (sq_nonneg _) (by positivity)
    (by positivity) (by positivity) hx
  have hx2 : x 2 = 0 := zero_of_pow4 t3
  have hx1 : x 1 = 0 := by simpa [hx2] using sq_eq_zero_iff.mp t2
  exact vec3_eq_zero_of_coords (by simpa [hx1] using sq_eq_zero_iff.mp t1) hx1 hx2

private lemma suff_b2_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0) (h12 : W ![1, 1, 1, 2] = 1)
    (h21 : W ![1, 2, 2, 2] = 0) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 0) (hm1 : W ![0, 1, 1, 2] = 0) (hp0 : W ![0, 0, 1, 1] = 1)
    (hp1 : W ![1, 1, 2, 2] = 1) (hp2 : W ![0, 0, 2, 2] = 1)
    (hm2 : W ![0, 1, 2, 2] = -1 ∨ W ![0, 1, 2, 2] = 1) : W.IsPosDef := by
  rcases hm2 with hm2 | hm2
  · refine isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 16) fun x ↦ ?_
    let S : ℝ := (15 : ℝ) / 16 * (x 0 ^ 2 + (-8 : ℝ) / 15 * x 2 ^ 2 + (32 : ℝ) / 15 * x 0 * x 1 +
        (4 : ℝ) / 15 * x 1 * x 2) ^ 2 + (11942996 : ℝ) / 21072465 * (x 1 * x 2) ^ 2 +
      (15 : ℝ) / 16 * (x 1 ^ 2 + (-16 : ℝ) / 9 * x 0 * x 2 + (32 : ℝ) / 15 * x 1 * x 2) ^ 2 +
      (161 : ℝ) / 240 * (x 2 ^ 2 + (-44 : ℝ) / 161 * x 0 * x 1 + (32 : ℝ) / 161 * x 1 * x 2) ^ 2 +
      (271 : ℝ) / 161 * (x 0 * x 1 + (-161 : ℝ) / 1084 * x 0 * x 2 +
        (565 : ℝ) / 813 * x 1 * x 2) ^ 2 +
      (468277 : ℝ) / 117072 * (x 0 * x 2 + (-119496 : ℝ) / 468277 * x 1 * x 2) ^ 2
    have hform : W.homogForm x = (1 : ℝ) / 16 * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) + S := by
      rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
        hm2, hp0, hp1, hp2]; dsimp only [S]; ring1
    rw [Fin.sum_univ_three]; linarith [show 0 ≤ S by dsimp only [S]; positivity]
  · refine isPosDef_of_homogForm_eq_zero hW fun x hx ↦ ?_
    have hform : W.homogForm x = (x 0 ^ 2 + 2 * x 0 * x 1 + x 2 ^ 2) ^ 2 +
        (x 1 ^ 2 + 2 * x 1 * x 2 + 2 * x 0 * x 2) ^ 2 + 2 * (x 1 * x 2 - x 0 * x 1) ^ 2 := by
      rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
        hm2, hp0, hp1, hp2]; ring
    rw [hform] at hx
    obtain ⟨z1, z2, z3⟩ := zero_of_add3 (sq_nonneg _) (sq_nonneg _) (by positivity) hx
    have s1 := sq_eq_zero_iff.mp z1; have s2 := sq_eq_zero_iff.mp z2
    have s3 : x 1 * (x 2 - x 0) = 0 := by linear_combination sq_eq_zero_iff.mp (by linarith :
      (x 1 * x 2 - x 0 * x 1) ^ 2 = 0)
    rcases mul_eq_zero.mp s3 with hx1 | hx20
    · obtain ⟨h0, h2⟩ := zero_of_add2 (sq_nonneg (x 0)) (sq_nonneg (x 2))
        (by rw [hx1] at s1; linear_combination s1)
      exact vec3_eq_zero_of_coords (sq_eq_zero_iff.mp h0) hx1 (sq_eq_zero_iff.mp h2)
    · have hx2 : x 2 = x 0 := by linarith
      rw [hx2] at s1 s2
      rcases mul_eq_zero.mp (by linear_combination (1 / 2) * s1 : x 0 * (x 0 + x 1) = 0) with
        hx0 | hx01
      · exact vec3_eq_zero_of_coords hx0
          (sq_eq_zero_iff.mp (by linear_combination s2 - 2 * (x 1 + x 0) * hx0)) (by rw [hx2, hx0])
      · have hx1' : x 1 = -x 0 := by linarith
        rw [hx1'] at s2
        have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linear_combination s2)
        exact vec3_eq_zero_of_coords hx0 (by rw [hx1', hx0, neg_zero]) (by rw [hx2, hx0])

private lemma suff_b3_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0) (h12 : W ![1, 1, 1, 2] = 1)
    (h21 : W ![1, 2, 2, 2] = 0) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 0) (hm1 : W ![0, 1, 1, 2] = -1) (hm2 : W ![0, 1, 2, 2] = -1)
    (hp0 : W ![0, 0, 1, 1] = 1) (hp1 : W ![1, 1, 2, 2] = 1) (hp2 : W ![0, 0, 2, 2] = 1) :
    W.IsPosDef := by
  refine isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 128) fun x ↦ ?_
  let S : ℝ := (127 : ℝ) / 128 * (x 0 ^ 2 + (256 : ℝ) / 127 * x 0 * x 1 +
      (-512 : ℝ) / 381 * x 1 * x 2) ^ 2 + (179721617 : ℝ) / 4167390240 * (x 1 * x 2) ^ 2 +
    (127 : ℝ) / 128 * (x 1 ^ 2 + (-256 : ℝ) / 635 * x 2 ^ 2 + (-256 : ℝ) / 127 * x 0 * x 2 +
      (256 : ℝ) / 127 * x 1 * x 2) ^ 2 +
    (337689 : ℝ) / 406400 * (x 2 ^ 2 + (-508000 : ℝ) / 337689 * x 0 * x 1 +
      (-327680 : ℝ) / 337689 * x 0 * x 2 + (327680 : ℝ) / 337689 * x 1 * x 2) ^ 2 +
    (3777250 : ℝ) / 42886503 * (x 0 * x 1 + (2581402 : ℝ) / 1888625 * x 0 * x 2 +
      (-85246 : ℝ) / 75545 * x 1 * x 2) ^ 2 +
    (5788042 : ℝ) / 5665875 * (x 0 * x 2 + (4526775 : ℝ) / 23152168 * x 1 * x 2) ^ 2
  have hform : W.homogForm x = (1 : ℝ) / 128 * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) + S := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
      hm2, hp0, hp1, hp2]; dsimp only [S]; ring1
  rw [Fin.sum_univ_three]; linarith [show 0 ≤ S by dsimp only [S]; positivity]

private lemma suff_c1_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 0) (h10 : W ![0, 1, 1, 1] = 1) (h12 : W ![1, 1, 1, 2] = 1)
    (h21 : W ![1, 2, 2, 2] = 0) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 1) (hm1 : W ![0, 1, 1, 2] = 1) (hm2 : W ![0, 1, 2, 2] = 1)
    (hp0 : W ![0, 0, 1, 1] = 1) (hp1 : W ![1, 1, 2, 2] = 1) (hp2 : W ![0, 0, 2, 2] = 1) :
    W.IsPosDef := by
  refine isPosDef_of_homogForm_eq_zero hW fun x hx ↦ ?_
  have hform : W.homogForm x = (x 0 ^ 2 - x 2 ^ 2) ^ 2 +
      (x 1 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 * x 2 + 2 * x 0 * x 2) ^ 2 +
      2 * (x 0 * x 1 + x 0 * x 2) ^ 2 + 2 * (x 0 * x 2 + x 1 * x 2) ^ 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
      hm2, hp0, hp1, hp2]; ring
  rw [hform] at hx
  obtain ⟨z1, z2, z3, z4⟩ :=
    zero_of_add4 (sq_nonneg _) (sq_nonneg _) (by positivity) (by positivity) hx
  have s1 := sq_eq_zero_iff.mp z1; have s2 := sq_eq_zero_iff.mp z2
  have s3 : x 0 * (x 1 + x 2) = 0 := by
    linear_combination sq_eq_zero_iff.mp (by linarith : (x 0 * x 1 + x 0 * x 2) ^ 2 = 0)
  have s4 : x 2 * (x 0 + x 1) = 0 := by
    linear_combination sq_eq_zero_iff.mp (by linarith : (x 0 * x 2 + x 1 * x 2) ^ 2 = 0)
  by_cases hx0 : x 0 = 0
  · have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linear_combination -s1 + x 0 * hx0)
    exact vec3_eq_zero_of_coords hx0 (sq_eq_zero_iff.mp (by simpa [hx0, hx2] using s2)) hx2
  · have hx12 : x 1 + x 2 = 0 := (mul_eq_zero.mp s3).resolve_left hx0
    have hx2ne : x 2 ≠ 0 := fun h ↦ hx0 (sq_eq_zero_iff.mp (by simpa [h] using s1))
    have hx01 : x 0 + x 1 = 0 := (mul_eq_zero.mp s4).resolve_left hx2ne
    rw [show x 0 = x 2 by linarith, show x 1 = -x 2 by linarith] at s2
    exact absurd (sq_eq_zero_iff.mp (by linear_combination -s2)) hx2ne

private lemma suff_c2_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    (h01 : W ![0, 0, 0, 1] = 0) (h10 : W ![0, 1, 1, 1] = 1) (h12 : W ![1, 1, 1, 2] = 1)
    (h21 : W ![1, 2, 2, 2] = 0) (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (hm0 : W ![0, 0, 1, 2] = 0) (hm1 : W ![0, 1, 1, 2] = 1) (hm2 : W ![0, 1, 2, 2] = 0)
    (hp0 : W ![0, 0, 1, 1] = 1) (hp1 : W ![1, 1, 2, 2] = 1)
    (hp2 : W ![0, 0, 2, 2] = 0 ∨ W ![0, 0, 2, 2] = 1) : W.IsPosDef := by
  have hp2nn : 0 ≤ W ![0, 0, 2, 2] := by rcases hp2 with h | h <;> norm_num [h]
  refine isPosDef_of_homogForm_eq_zero hW fun x hx ↦ ?_
  have hform : W.homogForm x = x 0 ^ 4 + x 2 ^ 4 +
      (x 1 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 * x 2) ^ 2 +
      2 * (x 0 * x 1 + x 1 * x 2) ^ 2 + 6 * W ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hW, h01, h10, h12, h21, h02, h20, hm0, hm1,
      hm2, hp0, hp1]; ring
  rw [hform] at hx
  obtain ⟨z0, z2, z1, _, _⟩ := zero_of_add5 (by positivity) (by positivity) (sq_nonneg _)
    (by positivity) (by positivity) hx
  have hx0 : x 0 = 0 := zero_of_pow4 z0; have hx2 : x 2 = 0 := zero_of_pow4 z2
  exact vec3_eq_zero_of_coords hx0 (by simpa [hx0, hx2] using sq_eq_zero_iff.mp z1) hx2

/-! ### Decidable witness refutations for normalized necessity (`→`) -/

private def form12Z (e01 e10 e12 e21 e02 e20 p0 p1 p2 p q r x₀ x₁ x₂ : ℤ) : ℤ :=
  x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
    4 * e01 * x₀ ^ 3 * x₁ + 4 * e02 * x₀ ^ 3 * x₂ +
    4 * e10 * x₀ * x₁ ^ 3 + 4 * e12 * x₁ ^ 3 * x₂ +
    4 * e20 * x₀ * x₂ ^ 3 + 4 * e21 * x₁ * x₂ ^ 3 +
    6 * p0 * x₀ ^ 2 * x₁ ^ 2 + 6 * p2 * x₀ ^ 2 * x₂ ^ 2 + 6 * p1 * x₁ ^ 2 * x₂ ^ 2 +
    12 * p * x₀ ^ 2 * x₁ * x₂ + 12 * q * x₀ * x₁ ^ 2 * x₂ + 12 * r * x₀ * x₁ * x₂ ^ 2

private def checkWitnesses (e01 e10 e12 e21 e02 e20 : ℤ)
    (allowed : ℤ → ℤ → ℤ → ℤ → Bool) (ws : List (ℤ × ℤ × ℤ)) : Bool :=
  ([0, 1] : List ℤ).all fun p2 ↦ ([-1, 0, 1] : List ℤ).all fun p ↦
    ([-1, 0, 1] : List ℤ).all fun q ↦ ([-1, 0, 1] : List ℤ).all fun r ↦
      allowed p2 p q r ||
        ws.any fun y ↦ decide (form12Z e01 e10 e12 e21 e02 e20 1 1 p2 p q r y.1 y.2.1 y.2.2 < 0)

private def okA (p2 p q r : ℤ) : Bool :=
  (p == 0 && q == 0 && r == 0) ||
    (p2 == 1 && ((p == 0 && r == 0 && (q == -1 || q == 1)) ||
      (q == -1 && ((p == -1 && r == 0) || (r == -1 && p == 0)))))

private def okB (p2 p q r : ℤ) : Bool :=
  (p == 0 && q == 0 && r == 0) ||
    (p2 == 1 && ((p == 0 && q == 0 && (r == -1 || r == 1)) || (p == 0 && q == -1 && r == -1)))

private def okC (p2 p q r : ℤ) : Bool :=
  q == 1 && ((p == 1 && r == 1 && p2 == 1) || (p == 0 && r == 0))

private lemma mem_signList {x : ℝ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    ∃ z : ℤ, z ∈ ([-1, 0, 1] : List ℤ) ∧ (z : ℝ) = x := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨-1, by simp, by norm_num⟩
  · exact ⟨0, by simp, by norm_num⟩
  · exact ⟨1, by simp, by norm_num⟩

private lemma mem_zeroOneList {x : ℝ} (hx : x = 0 ∨ x = 1) :
    ∃ z : ℤ, z ∈ ([0, 1] : List ℤ) ∧ (z : ℝ) = x := by
  rcases hx with rfl | rfl <;> [exact ⟨0, by simp, by norm_num⟩; exact ⟨1, by simp, by norm_num⟩]

private lemma nec_norm_of_checkWitnesses {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hpd : T.IsPosDef) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {s₀ s₂ : ℝ} (hs₀ : s₀ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (e01 e10 e12 e21 : ℤ)
    (h01 : T ![i, i, i, j] * s₀ = e01) (h10 : T ![i, j, j, j] * s₀ = e10)
    (h12 : T ![j, j, j, k] * s₂ = e12) (h21 : T ![j, k, k, k] * s₂ = e21)
    (hc0 : T ![i, i, i, k] = 0) (hc1 : T ![i, k, k, k] = 0)
    (hp0 : T ![i, i, j, j] = 1) (hp1 : T ![j, j, k, k] = 1)
    (allowed : ℤ → ℤ → ℤ → ℤ → Bool) (ws : List (ℤ × ℤ × ℤ))
    (hchk : checkWitnesses e01 e10 e12 e21 0 0 allowed ws = true) :
    ∃ p2 p q r : ℤ, (p2 : ℝ) = T ![i, i, k, k] ∧ (p : ℝ) = T ![i, i, j, k] * s₂ ∧
      (q : ℝ) = T ![i, j, j, k] * s₀ * s₂ ∧ (r : ℝ) = T ![i, j, k, k] * s₀ ∧
      allowed p2 p q r = true := by
  obtain ⟨hW, hWpd, w01, w10, w12, w21, w02, w20, wp0, wp1, wp2, wm0, wm1, wm2⟩ :=
    signFlip_reindex_spec hT hij hjk hik hs₀ hs₂ hc0 hc1
  obtain ⟨p2, hp2m, hp2e⟩ := mem_zeroOneList (eq3_zero_or_one hT hpd hik)
  obtain ⟨p, hpm, hpe⟩ := mem_signList (hW.entry_mem ![0, 0, 1, 2])
  obtain ⟨q, hqm, hqe⟩ := mem_signList (hW.entry_mem ![0, 1, 1, 2])
  obtain ⟨r, hrm, hre⟩ := mem_signList (hW.entry_mem ![0, 1, 2, 2])
  have h1 := List.all_eq_true.mp hchk p2 hp2m; have h2 := List.all_eq_true.mp h1 p hpm
  have h3 := List.all_eq_true.mp h2 q hqm; have h4 := List.all_eq_true.mp h3 r hrm
  rcases Bool.or_eq_true _ _ |>.mp h4 with hok | hany
  · rw [wm0] at hpe; rw [wm1] at hqe; rw [wm2] at hre
    exact ⟨p2, p, q, r, hp2e, hpe, hqe, hre, hok⟩
  · exfalso
    obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hany
    have hlt : (normTensor T hij hjk hik s₀ s₂).homogForm ![y.1, y.2.1, y.2.2] < 0 := by
      have hev : (normTensor T hij hjk hik s₀ s₂).homogForm ![y.1, y.2.1, y.2.2] =
          ((form12Z e01 e10 e12 e21 0 0 1 1 p2 p q r y.1 y.2.1 y.2.2 : ℤ) : ℝ) := by
        rw [homogForm_inHatSetE_eval hW, w01, w10, w12, w21, w02, w20, wp0, wp1, wp2,
          h01, h10, h12, h21, hp0, hp1, ← hp2e, ← hpe, ← hqe, ← hre]
        dsimp only [form12Z]; push_cast; ring
      rw [hev]; exact Int.cast_lt_zero.mpr (decide_eq_true_eq.mp hy)
    exact not_isPosDef_of_homogForm_neg hlt (hWpd.mpr hpd)

private lemma eq_zero_of_mul_sq1 {x s : ℝ} (hs : s ^ 2 = 1) (h : (0 : ℝ) = x * s) : x = 0 := by
  linear_combination -s * h - x * hs

private lemma eq_zero_of_mul_sq2 {x s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (h : (0 : ℝ) = x * s₁ * s₂) : x = 0 := by
  linear_combination -s₁ * s₂ * h - x * s₂ ^ 2 * hs₁ - x * hs₂

private lemma sq_eq_one_of_mul_sq1 {x a c : ℝ} (ha : a ^ 2 = 1) (h : c = x * a)
    (hc : c = -1 ∨ c = 1) : x = -1 ∨ x = 1 :=
  (sq_eq_one_iff.mp (by
    linear_combination (sq_eq_one_of_or hc) - x ^ 2 * ha - (c + x * a) * h)).symm

private lemma sq_eq_one_of_mul_sq2 {x a b c : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (h : c = x * a * b) (hc : c = -1 ∨ c = 1) : x = -1 ∨ x = 1 :=
  (sq_eq_one_iff.mp (by
    linear_combination (sq_eq_one_of_or hc) - x ^ 2 * b ^ 2 * ha - x ^ 2 * hb -
      (c + x * a * b) * h)).symm

private lemma mul_pm1 {x a : ℝ} (hx : x = -1 ∨ x = 1) (ha : a ^ 2 = 1) :
    x * a = -1 ∨ x * a = 1 :=
  (sq_eq_one_iff.mp (by rw [mul_pow, sq_eq_one_of_or hx, ha, one_mul])).symm

private lemma mul_pm2 {x a b : ℝ} (hx : x = -1 ∨ x = 1) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    x * a * b = -1 ∨ x * a * b = 1 :=
  (sq_eq_one_iff.mp (by
    rw [mul_pow, mul_pow, sq_eq_one_of_or hx, ha, hb, one_mul, one_mul])).symm

private lemma nec_a_norm {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha : T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) (ha0 : T ![i, j, j, j] = 0)
    (hb0 : T ![j, j, j, k] = 0) (hb : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1)
    (hc0 : T ![i, i, i, k] = 0) (hc1 : T ![i, k, k, k] = 0) :
    (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
      (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
    ((T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
    (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      -(T ![i, i, i, j] * T ![j, k, k, k] * T ![i, j, j, k]) = 1 ∧
      ((T ![i, i, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, j, k, k] = 0) ∨
       (T ![i, j, k, k] * T ![i, i, i, j] = -1 ∧ T ![i, i, j, k] = 0))) := by
  have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
  have hp0T := eq3_one_of_ne_zero hT hpd hij (Or.inl (by rcases ha with h | h <;> simp [h]))
  have hp1T := eq3_one_of_ne_zero hT hpd hjk (Or.inr (by rcases hb with h | h <;> simp [h]))
  have hp2T := eq3_zero_or_one hT hpd hik
  obtain ⟨p2, p, q, r, hp2e, hpe, hqe, hre, hok⟩ := nec_norm_of_checkWitnesses hT hpd hij hjk hik
    hsqa hsqb 1 0 0 1 (by push_cast; linear_combination hsqa) (by rw [ha0]; simp)
    (by rw [hb0]; simp) (by push_cast; linear_combination hsqb) hc0 hc1 hp0T hp1T okA
    [(-4, 2, -3), (-4, 2, 1), (-3, -3, 6), (-1, -1, -1), (-5, 4, -6)] (by decide)
  simp only [okA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  rcases hok with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hrest⟩
  · simp only [Int.cast_zero] at hpe hqe hre
    obtain ⟨z0, z1, z2⟩ := (offDiag_zero_iff_reindex hT.isSymmetric hij hjk hik).mp
      ⟨eq_zero_of_mul_sq1 hsqb hpe, eq_zero_of_mul_sq2 hsqa hsqb hqe, eq_zero_of_mul_sq1 hsqa hre⟩
    exact Or.inl ⟨z0, z1, z2, hp2T, hp0T, hp1T⟩
  · simp only [Int.cast_one] at hp2e
    obtain ⟨d0, d1, d2⟩ :=
      (pairDiag_one_iff_reindex hT.isSymmetric hij hjk hik).mp ⟨hp0T, hp1T, hp2e.symm⟩
    rcases hrest with ⟨rfl, rfl, hq⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [Int.cast_zero] at hpe hre
      have hm1 := sq_eq_one_of_mul_sq2 hsqa hsqb hqe (by rcases hq with rfl | rfl <;> norm_num)
      exact Or.inr (Or.inl ⟨hm1, eq_zero_of_mul_sq1 hsqb hpe, eq_zero_of_mul_sq1 hsqa hre, d0, d1,
        d2⟩)
    · simp only [Int.cast_zero, Int.cast_neg] at hpe hqe hre
      exact Or.inr (Or.inr ⟨d0, d1, d2, by linear_combination hqe,
        Or.inl ⟨by linear_combination -hpe, eq_zero_of_mul_sq1 hsqa hre⟩⟩)
    · simp only [Int.cast_zero, Int.cast_neg] at hpe hqe hre
      exact Or.inr (Or.inr ⟨d0, d1, d2, by linear_combination hqe,
        Or.inr ⟨by linear_combination -hre, eq_zero_of_mul_sq1 hsqb hpe⟩⟩)

private lemma nec_b_norm {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha : T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) (ha0 : T ![i, j, j, j] = 0)
    (hb : T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) (hb0 : T ![j, k, k, k] = 0)
    (hc0 : T ![i, i, i, k] = 0) (hc1 : T ![i, k, k, k] = 0) :
    (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
      (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
    ((T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
    (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      -(T ![i, i, i, j] * T ![j, j, j, k] * T ![i, j, j, k]) = 1 ∧
      -(T ![i, j, k, k] * T ![i, i, i, j]) = 1 ∧ T ![i, i, j, k] = 0) := by
  have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
  have hp0T := eq3_one_of_ne_zero hT hpd hij (Or.inl (by rcases ha with h | h <;> simp [h]))
  have hp1T := eq3_one_of_ne_zero hT hpd hjk (Or.inl (by rcases hb with h | h <;> simp [h]))
  have hp2T := eq3_zero_or_one hT hpd hik
  obtain ⟨p2, p, q, r, hp2e, hpe, hqe, hre, hok⟩ := nec_norm_of_checkWitnesses hT hpd hij hjk hik
    hsqa hsqb 1 0 1 0 (by push_cast; linear_combination hsqa) (by rw [ha0]; simp)
    (by push_cast; linear_combination hsqb) (by rw [hb0]; simp) hc0 hc1 hp0T hp1T okB
    [(-6, 3, -2), (-6, 3, 2), (-4, -5, 6), (-1, -1, -1), (-2, 6, -3), (-5, 2, 1), (-3, -6, 4)]
    (by decide)
  simp only [okB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  rcases hok with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hrest⟩
  · simp only [Int.cast_zero] at hpe hqe hre
    obtain ⟨z0, z1, z2⟩ := (offDiag_zero_iff_reindex hT.isSymmetric hij hjk hik).mp
      ⟨eq_zero_of_mul_sq1 hsqb hpe, eq_zero_of_mul_sq2 hsqa hsqb hqe, eq_zero_of_mul_sq1 hsqa hre⟩
    exact Or.inl ⟨z0, z1, z2, hp2T, hp0T, hp1T⟩
  · simp only [Int.cast_one] at hp2e
    obtain ⟨d0, d1, d2⟩ :=
      (pairDiag_one_iff_reindex hT.isSymmetric hij hjk hik).mp ⟨hp0T, hp1T, hp2e.symm⟩
    rcases hrest with ⟨rfl, rfl, hr⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Int.cast_zero] at hpe hqe
      have hm2 := sq_eq_one_of_mul_sq1 hsqa hre (by rcases hr with rfl | rfl <;> norm_num)
      exact Or.inr (Or.inl ⟨hm2, eq_zero_of_mul_sq1 hsqb hpe,
        eq_zero_of_mul_sq2 hsqa hsqb hqe, d0, d1, d2⟩)
    · simp only [Int.cast_zero, Int.cast_neg] at hpe hqe hre
      exact Or.inr (Or.inr ⟨d0, d1, d2, by linear_combination hqe,
        by linear_combination hre, eq_zero_of_mul_sq1 hsqb hpe⟩)

private lemma nec_c_norm {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha0 : T ![i, i, i, j] = 0) (ha : T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1)
    (hb : T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) (hb0 : T ![j, k, k, k] = 0)
    (hc0 : T ![i, i, i, k] = 0) (hc1 : T ![i, k, k, k] = 0) :
    T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
    ((T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧ T ![j, j, j, k] * T ![i, i, j, k] = 1 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
     (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
      (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
        T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1)) := by
  have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
  have hp0T := eq3_one_of_ne_zero hT hpd hij (Or.inr (by rcases ha with h | h <;> simp [h]))
  have hp1T := eq3_one_of_ne_zero hT hpd hjk (Or.inl (by rcases hb with h | h <;> simp [h]))
  have hp2T := eq3_zero_or_one hT hpd hik
  obtain ⟨p2, p, q, r, hp2e, hpe, hqe, hre, hok⟩ := nec_norm_of_checkWitnesses hT hpd hij hjk hik
    hsqa hsqb 0 1 1 0 (by rw [ha0]; simp) (by push_cast; linear_combination hsqa)
    (by push_cast; linear_combination hsqb) (by rw [hb0]; simp) hc0 hc1 hp0T hp1T okC
    [(-1, 4, -1), (-4, 5, 2), (-6, -6, 5), (-6, -4, -6), (-6, 1, -6)] (by decide)
  simp only [okC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  rcases hok with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simp only [Int.cast_one] at hp2e hpe hqe hre
    obtain ⟨d0, d1, d2⟩ :=
      (pairDiag_one_iff_reindex hT.isSymmetric hij hjk hik).mp ⟨hp0T, hp1T, hp2e.symm⟩
    exact ⟨by linear_combination -hqe,
      Or.inl ⟨by linear_combination -hre, by linear_combination -hpe, d0, d1, d2⟩⟩
  · simp only [Int.cast_zero, Int.cast_one] at hpe hqe hre
    exact ⟨by linear_combination -hqe,
      Or.inr ⟨eq_zero_of_mul_sq1 hsqb hpe, eq_zero_of_mul_sq1 hsqa hre, hp2T, hp0T, hp1T⟩⟩

/-! ### Main Theorem `\label{th3.9}` -/

/-- Theorem `\label{th3.9}`: positive definiteness criterion for `T ∈ \widehat{\mathcal{E}}_{4,3}`
when `t_{iiik} t_{ikkk} = t_{iiik} + t_{ikkk} = 0` and `t_{iiij} t_{ijjj} = t_{jjjk} t_{jkkk} = 0`
with `t_{iiij} + t_{ijjj} ≠ 0` and `t_{jjjk} + t_{jkkk} ≠ 0`. -/
theorem th3_9 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧ T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧
      T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧ T ![j, j, j, k] + T ![j, k, k, k] ≠ 0) :
    T.IsPosDef ↔ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧ T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧
      T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧ T ![j, j, j, k] + T ![j, k, k, k] ≠ 0 ∧
      (((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
        (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧
        ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
         ((T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧
          T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
         (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
          -(T ![i, i, i, j] * T ![j, k, k, k] * T ![i, j, j, k]) = 1 ∧
          ((T ![i, i, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, j, k, k] = 0) ∨
           (T ![i, j, k, k] * T ![i, i, i, j] = -1 ∧ T ![i, i, j, k] = 0))))) ∨
       ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
        (T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
        ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
         ((T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧
          T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
         (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
          -(T ![i, i, i, j] * T ![j, j, j, k] * T ![i, j, j, k]) = 1 ∧
          -(T ![i, j, k, k] * T ![i, i, i, j]) = 1 ∧ T ![i, i, j, k] = 0))) ∨
       ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
        (T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
        T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
        ((T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧
          T ![j, j, j, k] * T ![i, i, j, k] = 1 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
         (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1)))) := by
  have hs := hT.isSymmetric
  constructor
  · intro hpd
    rcases hedge with ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he02s, he01s, he12s⟩
    obtain ⟨hc0, hc1⟩ := edge_both_zero he02m he02s
    rcases edge_zero_or_pm_one hT he01m he01s with ⟨ha, ha0⟩ | ⟨ha0, ha⟩ <;>
      rcases edge_zero_or_pm_one hT he12m he12s with ⟨hb, hb0⟩ | ⟨hb0, hb⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he02s, he01s, he12s,
        Or.inr (Or.inl ⟨ha, hb, nec_b_norm hT hpd hij hjk hik ha ha0 hb hb0 hc0 hc1⟩)⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he02s, he01s, he12s,
        Or.inl ⟨ha, hb, nec_a_norm hT hpd hij hjk hik ha ha0 hb0 hb hc0 hc1⟩⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he02s, he01s, he12s,
        Or.inr (Or.inr ⟨ha, hb, nec_c_norm hT hpd hij hjk hik ha0 ha hb hb0 hc0 hc1⟩)⟩
    · have ha' : T ![k, k, k, j] = -1 ∨ T ![k, k, k, j] = 1 := by rwa [← symm_ijjj hs j k]
      have ha0' : T ![k, j, j, j] = 0 := by rwa [symm_ijjj hs k j]
      have hb' : T ![j, j, j, i] = -1 ∨ T ![j, j, j, i] = 1 := by rwa [← symm_ijjj hs i j]
      have hb0' : T ![j, i, i, i] = 0 := by rwa [symm_ijjj hs j i]
      have hc0' : T ![k, k, k, i] = 0 := by rwa [← symm_ijjj hs i k]
      have hc1' : T ![k, i, i, i] = 0 := by rwa [symm_ijjj hs k i]
      exact ⟨k, j, i, hjk.symm, hij.symm, hik.symm, by simp [ha0'], by simp [hb0'],
        by simp [hc0'], by simp [hc0', hc1'],
        by rcases ha' with h | h <;> norm_num [ha0', h],
        by rcases hb' with h | h <;> norm_num [hb0', h],
        Or.inr (Or.inl ⟨ha', hb',
          nec_b_norm hT hpd hjk.symm hij.symm hik.symm ha' ha0' hb' hb0' hc0' hc1'⟩)⟩
  · rintro ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he02s, _, _,
        ⟨ha, hb, branchA⟩ | ⟨ha, hb, branchB⟩ | ⟨ha, hb, hprod, branchC⟩⟩
    · obtain ⟨hc0, hc1⟩ := edge_both_zero he02m he02s
      have ha0 := edge_zero_of_mul_pm he01m ha
      have hb0 := edge_zero_of_mul_pm (by rw [mul_comm]; exact he12m) hb
      have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
      let W := normTensor T hij hjk hik (T ![i, i, i, j]) (T ![j, k, k, k])
      obtain ⟨hW, hWpd, w01, w10, w12, w21, w02, w20, wp0, wp1, wp2, wm0, wm1, wm2⟩ :=
        signFlip_reindex_spec hT hij hjk hik hsqa hsqb hc0 hc1
      refine hWpd.mp ?_
      have w01' : W ![0, 0, 0, 1] = 1 := by dsimp only [W]; rw [w01]; linear_combination hsqa
      have w10' : W ![0, 1, 1, 1] = 0 := by dsimp only [W]; rw [w10, ha0]; ring
      have w12' : W ![1, 1, 1, 2] = 0 := by dsimp only [W]; rw [w12, hb0]; ring
      have w21' : W ![1, 2, 2, 2] = 1 := by dsimp only [W]; rw [w21]; linear_combination hsqb
      rcases branchA with ⟨z0, z1, z2, hp2, hp0, hp1⟩ | ⟨hm1, hm0, hm2, d0, d1, d2⟩ |
          ⟨d0, d1, d2, hprod, ⟨hm0, hm2⟩ | ⟨hm2, hm0⟩⟩
      · obtain ⟨hz0, hz1, hz2⟩ := (offDiag_zero_iff_reindex hs hij hjk hik).mpr ⟨z0, z1, z2⟩
        exact suff_a1_norm hW w01' w10' w12' w21' w02 w20 (by rw [wm0, hz0]; ring)
          (by rw [wm1, hz1]; ring) (by rw [wm2, hz2]; ring) (by rw [wp0, hp0]) (by rw [wp1, hp1])
          (by rw [wp2]; exact hp2)
      · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨d0, d1, d2⟩
        exact suff_a2_norm hW w01' w10' w12' w21' w02 w20 (by rw [wm0, hm0]; ring)
          (by rw [wm2, hm2]; ring) (by rw [wp0, p0]) (by rw [wp1, p1]) (by rw [wp2, p2])
          (by rw [wm1]; exact mul_pm2 hm1 hsqa hsqb)
      · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨d0, d1, d2⟩
        exact suff_a3_norm_1 hW w01' w10' w12' w21' w02 w20 (by rw [wm0]; exact hm0)
          (by rw [wm1]; linear_combination -hprod) (by rw [wm2, hm2]; ring)
          (by rw [wp0, p0]) (by rw [wp1, p1]) (by rw [wp2, p2])
      · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨d0, d1, d2⟩
        exact suff_a3_norm_2 hW w01' w10' w12' w21' w02 w20 (by rw [wm0, hm0]; ring)
          (by rw [wm1]; linear_combination -hprod) (by rw [wm2]; exact hm2)
          (by rw [wp0, p0]) (by rw [wp1, p1]) (by rw [wp2, p2])
    · obtain ⟨hc0, hc1⟩ := edge_both_zero he02m he02s
      have ha0 := edge_zero_of_mul_pm he01m ha; have hb0 := edge_zero_of_mul_pm he12m hb
      have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
      let W := normTensor T hij hjk hik (T ![i, i, i, j]) (T ![j, j, j, k])
      obtain ⟨hW, hWpd, w01, w10, w12, w21, w02, w20, wp0, wp1, wp2, wm0, wm1, wm2⟩ :=
        signFlip_reindex_spec hT hij hjk hik hsqa hsqb hc0 hc1
      refine hWpd.mp ?_
      have w01' : W ![0, 0, 0, 1] = 1 := by dsimp only [W]; rw [w01]; linear_combination hsqa
      have w10' : W ![0, 1, 1, 1] = 0 := by dsimp only [W]; rw [w10, ha0]; ring
      have w12' : W ![1, 1, 1, 2] = 1 := by dsimp only [W]; rw [w12]; linear_combination hsqb
      have w21' : W ![1, 2, 2, 2] = 0 := by dsimp only [W]; rw [w21, hb0]; ring
      rcases branchB with ⟨z0, z1, z2, hp2, hp0, hp1⟩ | ⟨hm2, hm0, hm1, d0, d1, d2⟩ |
          ⟨d0, d1, d2, hprod, hm2, hm0⟩
      · obtain ⟨hz0, hz1, hz2⟩ := (offDiag_zero_iff_reindex hs hij hjk hik).mpr ⟨z0, z1, z2⟩
        exact suff_b1_norm hW w01' w10' w12' w21' w02 w20 (by rw [wm0, hz0]; ring)
          (by rw [wm1, hz1]; ring) (by rw [wm2, hz2]; ring) (by rw [wp0, hp0]) (by rw [wp1, hp1])
          (by rw [wp2]; exact hp2)
      · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨d0, d1, d2⟩
        exact suff_b2_norm hW w01' w10' w12' w21' w02 w20 (by rw [wm0, hm0]; ring)
          (by rw [wm1, hm1]; ring) (by rw [wp0, p0]) (by rw [wp1, p1]) (by rw [wp2, p2])
          (by rw [wm2]; exact mul_pm1 hm2 hsqa)
      · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨d0, d1, d2⟩
        exact suff_b3_norm hW w01' w10' w12' w21' w02 w20 (by rw [wm0, hm0]; ring)
          (by rw [wm1]; linear_combination -hprod) (by rw [wm2]; linear_combination -hm2)
          (by rw [wp0, p0]) (by rw [wp1, p1]) (by rw [wp2, p2])
    · obtain ⟨hc0, hc1⟩ := edge_both_zero he02m he02s
      have ha0 := edge_zero_of_mul_pm (by rw [mul_comm]; exact he01m) ha
      have hb0 := edge_zero_of_mul_pm he12m hb
      have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
      let W := normTensor T hij hjk hik (T ![i, j, j, j]) (T ![j, j, j, k])
      obtain ⟨hW, hWpd, w01, w10, w12, w21, w02, w20, wp0, wp1, wp2, wm0, wm1, wm2⟩ :=
        signFlip_reindex_spec hT hij hjk hik hsqa hsqb hc0 hc1
      refine hWpd.mp ?_
      have w01' : W ![0, 0, 0, 1] = 0 := by dsimp only [W]; rw [w01, ha0]; ring
      have w10' : W ![0, 1, 1, 1] = 1 := by dsimp only [W]; rw [w10]; linear_combination hsqa
      have w12' : W ![1, 1, 1, 2] = 1 := by dsimp only [W]; rw [w12]; linear_combination hsqb
      have w21' : W ![1, 2, 2, 2] = 0 := by dsimp only [W]; rw [w21, hb0]; ring
      rcases branchC with ⟨hm2, hm0, d0, d1, d2⟩ | ⟨hm0, hm2, hp2, hp0, hp1⟩
      · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨d0, d1, d2⟩
        exact suff_c1_norm hW w01' w10' w12' w21' w02 w20 (by rw [wm0]; linear_combination hm0)
          (by rw [wm1]; linear_combination hprod) (by rw [wm2]; linear_combination hm2)
          (by rw [wp0, p0]) (by rw [wp1, p1]) (by rw [wp2, p2])
      · exact suff_c2_norm hW w01' w10' w12' w21' w02 w20 (by rw [wm0, hm0]; ring)
          (by rw [wm1]; linear_combination hprod) (by rw [wm2, hm2]; ring)
          (by rw [wp0, hp0]) (by rw [wp1, hp1]) (by rw [wp2]; exact hp2)

end Papers.arxiv_2503_03127
