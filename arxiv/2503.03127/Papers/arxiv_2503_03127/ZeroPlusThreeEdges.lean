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
# Positive Definiteness for Zero-Product Nonzero-Sum Edges in `\widehat{\mathcal{E}}_{4,3}`

Formalization of Theorem `\label{th3.8}` from Li Ye and Yisheng Song (`arXiv:2503.03127`,
`main.tex` lines 557--759), characterizing positive definiteness for 4th-order 3-dimensional
symmetric `{-1, 0, 1}` unit-diagonal tensors satisfying `t_{iiij} t_{ijjj} = 0` and
`t_{iiij} + t_{ijjj} ≠ 0` for all `i ≠ j`.

## Main declarations

* `Papers.arxiv_2503_03127.th3_8`: positive-definiteness equivalence.

## Source correspondence

* `main.tex` (`arXiv:2503.03127`, lines 557--759):
  - `\label{th3.8}` -> `th3_8`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private symmetry, entry-bound, and quartic evaluation helpers -/

private lemma perm_four {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (idx jdx : Fin 4 → Fin 3) (π : Equiv.Perm (Fin 4)) (h : idx ∘ π = jdx) : T jdx = T idx := by
  rw [← h]; exact hT π idx

private lemma symm_swap01 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b c d : Fin 3) :
    T ![b, a, c, d] = T ![a, b, c, d] :=
  perm_four hT ![a, b, c, d] ![b, a, c, d] (Equiv.swap 0 1) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma symm_swap12 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, c, b, d] = T ![a, b, c, d] :=
  perm_four hT ![a, b, c, d] ![a, c, b, d] (Equiv.swap 1 2) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma symm_swap23 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b c d : Fin 3) :
    T ![a, b, d, c] = T ![a, b, c, d] :=
  perm_four hT ![a, b, c, d] ![a, b, d, c] (Equiv.swap 2 3) (funext fun x ↦ by fin_cases x <;> rfl)

private lemma offDiag_zero_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ↔
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0) := by
  have f0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have f1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have f2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals dsimp only; simp only [f0, f1, f2]
  · rw [symm_iijk hT 0 1 2, symm_ikjj hT 0 1 2, ← symm_ikjj hT 0 2 1]; tauto
  · have h1 : T ![1, 0, 0, 2] = T ![0, 0, 1, 2] := perm_four hT ![0, 0, 1, 2] ![1, 0, 0, 2]
      (Equiv.swap 0 2) (funext fun x ↦ by fin_cases x <;> rfl)
    rw [symm_ijjk hT 0 1 2, h1, symm_swap01 hT 0 1 2 2]; tauto
  · rw [symm_swap23 hT 1 1 0 2, symm_ijjk hT 0 1 2, symm_swap23 hT 1 2 0 2,
      symm_swap12 hT 1 0 2 2, symm_swap01 hT 0 1 2 2, ← symm_ijkk hT 1 2 0]; tauto
  · rw [symm_ijkk hT 0 1 2, symm_swap01 hT 0 2 0 1, symm_swap12 hT 0 0 2 1, symm_iijk hT 0 1 2,
      symm_swap01 hT 0 2 1 1, symm_ikjj hT 0 1 2]; tauto
  · have h1 : T ![2, 1, 1, 0] = T ![0, 1, 1, 2] := perm_four hT ![0, 1, 1, 2] ![2, 1, 1, 0]
      (Equiv.swap 0 3) (funext fun x ↦ by fin_cases x <;> rfl)
    rw [symm_swap23 hT 2 2 0 1, symm_ijkk hT 0 1 2, h1, ← symm_ijkk hT 2 1 0,
      symm_iijk hT 0 1 2]; tauto

private lemma sq_eq_one_of_or {a : ℝ} (ha : a = 1 ∨ a = -1) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma homogForm_inHatSetE_eval {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (x₀ x₁ x₂ : ℝ) :
    T.homogForm ![x₀, x₁, x₂] = x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
      4 * T ![0, 0, 0, 1] * x₀ ^ 3 * x₁ + 4 * T ![0, 0, 0, 2] * x₀ ^ 3 * x₂ +
      4 * T ![0, 1, 1, 1] * x₀ * x₁ ^ 3 + 4 * T ![1, 1, 1, 2] * x₁ ^ 3 * x₂ +
      4 * T ![0, 2, 2, 2] * x₀ * x₂ ^ 3 + 4 * T ![1, 2, 2, 2] * x₁ * x₂ ^ 3 +
      6 * T ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 + 6 * T ![0, 0, 2, 2] * x₀ ^ 2 * x₂ ^ 2 +
      6 * T ![1, 1, 2, 2] * x₁ ^ 2 * x₂ ^ 2 + 12 * T ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ +
      12 * T ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ + 12 * T ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2 := by
  rw [homogForm_three_eval hT.isSymmetric, diag_eq_apply_const T 0, diag_eq_apply_const T 1,
    diag_eq_apply_const T 2, hT.diag_eq_one 0, hT.diag_eq_one 1, hT.diag_eq_one 2]
  ring

private lemma v0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma v1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma v2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma neg_eq_one_or_neg_one {a : ℝ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> [exact Or.inr (by norm_num); exact Or.inl (by norm_num)]

private lemma signFlip_four_three_entries (U : CubicTensor 4 3 ℝ) {s₀ s₁ s₂ : ℝ}
    (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1) (h2 : s₂ ^ 2 = 1) :
    (U.signFlip ![s₀, s₁, s₂]) ![0, 0, 1, 2] = U ![0, 0, 1, 2] * s₁ * s₂ ∧
    (U.signFlip ![s₀, s₁, s₂]) ![0, 1, 1, 2] = U ![0, 1, 1, 2] * s₀ * s₂ ∧
    (U.signFlip ![s₀, s₁, s₂]) ![0, 1, 2, 2] = U ![0, 1, 2, 2] * s₀ * s₁ := by
  simp only [signFlip_four_apply, v0, v1, v2]
  exact ⟨by linear_combination (U ![0, 0, 1, 2] * s₁ * s₂) * h0,
    by linear_combination (U ![0, 1, 1, 2] * s₀ * s₂) * h1,
    by linear_combination (U ![0, 1, 2, 2] * s₀ * s₁) * h2⟩

private lemma signFlip_reindex_pairs {T : CubicTensor 4 3 ℝ}
    (hp : ∀ u v : Fin 3, u ≠ v → T ![u, u, v, v] = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {s₀ s₁ s₂ : ℝ} (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1) (h2 : s₂ ^ 2 = 1) :
    let U := (T.reindex (permFin3 i j k hij hjk hik)).signFlip ![s₀, s₁, s₂]
    U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1 := by
  simp only [signFlip_four_apply, reindex_four_apply, permFin3_zero, permFin3_one, permFin3_two,
    hp i j hij, hp j k hjk, hp i k hik, v0, v1, v2]
  exact ⟨by linear_combination s₁ ^ 2 * h0 + h1, by linear_combination s₂ ^ 2 * h1 + h2,
    by linear_combination s₂ ^ 2 * h0 + h2⟩

private lemma signFlip_reindex_edge_entries (T : CubicTensor 4 3 ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s₀ s₁ s₂ : ℝ) :
    let U := (T.reindex (permFin3 i j k hij hjk hik)).signFlip ![s₀, s₁, s₂]
    U ![0, 0, 0, 1] = T ![i, i, i, j] * (s₀ * s₀ * s₀ * s₁) ∧
    U ![0, 1, 1, 1] = T ![i, j, j, j] * (s₀ * s₁ * s₁ * s₁) ∧
    U ![1, 1, 1, 2] = T ![j, j, j, k] * (s₁ * s₁ * s₁ * s₂) ∧
    U ![1, 2, 2, 2] = T ![j, k, k, k] * (s₁ * s₂ * s₂ * s₂) ∧
    U ![0, 0, 0, 2] = T ![i, i, i, k] * (s₀ * s₀ * s₀ * s₂) ∧
    U ![0, 2, 2, 2] = T ![i, k, k, k] * (s₀ * s₂ * s₂ * s₂) := by
  simp only [signFlip_four_apply, reindex_four_apply, permFin3_zero, permFin3_one, permFin3_two]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma reindex_perm_entries (T : CubicTensor 4 3 ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let U := T.reindex (permFin3 i j k hij hjk hik)
    U ![0, 0, 0, 1] = T ![i, i, i, j] ∧ U ![0, 1, 1, 1] = T ![i, j, j, j] ∧
    U ![1, 1, 1, 2] = T ![j, j, j, k] ∧ U ![1, 2, 2, 2] = T ![j, k, k, k] ∧
    U ![0, 0, 0, 2] = T ![i, i, i, k] ∧ U ![0, 2, 2, 2] = T ![i, k, k, k] ∧
    U ![0, 0, 1, 1] = T ![i, i, j, j] ∧ U ![1, 1, 2, 2] = T ![j, j, k, k] ∧
    U ![0, 0, 2, 2] = T ![i, i, k, k] ∧ U ![0, 0, 1, 2] = T ![i, i, j, k] ∧
    U ![0, 1, 1, 2] = T ![i, j, j, k] ∧ U ![0, 1, 2, 2] = T ![i, j, k, k] := by
  simp only [reindex_four_apply, permFin3_zero, permFin3_one, permFin3_two, and_self]

private lemma edge_zero_xor {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j →
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0)
    {a b : Fin 3} (hab : a ≠ b) :
    (T ![a, a, a, b] = 0 ∧ (T ![a, b, b, b] = 1 ∨ T ![a, b, b, b] = -1)) ∨
    (T ![a, b, b, b] = 0 ∧ (T ![a, a, a, b] = 1 ∨ T ![a, a, a, b] = -1)) := by
  obtain ⟨hmul, hsum⟩ := hedge a b hab
  rcases hT.entry_mem ![a, a, a, b] with ha | ha | ha <;>
    rcases hT.entry_mem ![a, b, b, b] with hb | hb | hb <;>
    simp only [ha, hb] at hmul hsum
  · norm_num at hmul
  · exact Or.inr ⟨hb, Or.inr ha⟩
  · norm_num at hmul
  · exact Or.inl ⟨ha, Or.inr hb⟩
  · norm_num at hsum
  · exact Or.inl ⟨ha, Or.inl hb⟩
  · norm_num at hmul
  · exact Or.inr ⟨hb, Or.inl ha⟩
  · norm_num at hmul

/-! ### Sufficiency (`←`) certificates -/

private lemma suff_case_a {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hp : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hm0 : T ![0, 0, 1, 2] = 0) (hm1 : T ![0, 1, 1, 2] = 0) (hm2 : T ![0, 1, 2, 2] = 0)
    (hi : T ![i, i, i, j] = 0) (hj : T ![j, j, j, k] = 0) (hk : T ![i, k, k, k] = 0)
    (ha : T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1)
    (hb : T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1)
    (hc : T ![i, i, i, k] = 1 ∨ T ![i, i, i, k] = -1) : T.IsPosDef := by
  let σ := permFin3 i j k hij hjk hik
  let U := T.reindex σ
  rw [← CubicTensor.isPosDef_reindex_iff T σ]
  have hU : InHatSetE U := hT.reindex σ
  obtain ⟨r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2⟩ :=
    reindex_perm_entries T hij hjk hik
  have hmz : U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 0 := by
    dsimp only [U, σ]; rw [rm0, rm1, rm2]
    exact (offDiag_zero_iff_reindex hT.isSymmetric hij hjk hik).mpr ⟨hm0, hm1, hm2⟩
  have hsqa : U ![0, 1, 1, 1] ^ 2 = 1 := by dsimp only [U, σ]; rw [r10]; exact sq_eq_one_of_or ha
  have hsqb : U ![1, 2, 2, 2] ^ 2 = 1 := by dsimp only [U, σ]; rw [r21]; exact sq_eq_one_of_or hb
  have hsqc : U ![0, 0, 0, 2] ^ 2 = 1 := by dsimp only [U, σ]; rw [r02]; exact sq_eq_one_of_or hc
  have hform (x : Fin 3 → ℝ) : U.homogForm x =
      (x 0 ^ 2 + 2 * U ![0, 0, 0, 2] * x 0 * x 2) ^ 2 +
        (x 1 ^ 2 + 2 * U ![0, 1, 1, 1] * x 0 * x 1) ^ 2 +
        (x 2 ^ 2 + 2 * U ![1, 2, 2, 2] * x 1 * x 2) ^ 2 +
        2 * ((x 0 * x 1) ^ 2 + (x 1 * x 2) ^ 2 + (x 0 * x 2) ^ 2) := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, hmz.1, hmz.2.1, hmz.2.2]
    dsimp only [U, σ]
    rw [r01, r12, r20, hi, hj, hk, rp0, rp1, rp2, hp i j hij, hp j k hjk, hp i k hik]
    linear_combination -4 * x 0 ^ 2 * x 2 ^ 2 * hsqc - 4 * x 0 ^ 2 * x 1 ^ 2 * hsqa -
      4 * x 1 ^ 2 * x 2 ^ 2 * hsqb
  intro x hx; rw [hform x]
  have hp1 := sq_nonneg (x 0 ^ 2 + 2 * U ![0, 0, 0, 2] * x 0 * x 2)
  have hp2 := sq_nonneg (x 1 ^ 2 + 2 * U ![0, 1, 1, 1] * x 0 * x 1)
  have hp3 := sq_nonneg (x 2 ^ 2 + 2 * U ![1, 2, 2, 2] * x 1 * x 2)
  have p01 := sq_nonneg (x 0 * x 1); have p12 := sq_nonneg (x 1 * x 2)
  have p02 := sq_nonneg (x 0 * x 2)
  refine lt_of_le_of_ne (by linarith) fun heq ↦ hx ?_
  have hz01 : x 0 * x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz12 : x 1 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz02 : x 0 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx0 : x 0 = 0 := by
    have hs : x 0 ^ 2 + 2 * U ![0, 0, 0, 2] * x 0 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact sq_eq_zero_iff.mp (by linear_combination hs - 2 * U ![0, 0, 0, 2] * hz02)
  have hx1 : x 1 = 0 := by
    have hs : x 1 ^ 2 + 2 * U ![0, 1, 1, 1] * x 0 * x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact sq_eq_zero_iff.mp (by linear_combination hs - 2 * U ![0, 1, 1, 1] * hz01)
  have hx2 : x 2 = 0 := by
    have hs : x 2 ^ 2 + 2 * U ![1, 2, 2, 2] * x 1 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact sq_eq_zero_iff.mp (by linear_combination hs - 2 * U ![1, 2, 2, 2] * hz12)
  funext r; fin_cases r <;> assumption

private lemma suff_case_b1 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hp : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, j] = 0) (hj : T ![j, j, j, k] = 0) (hk : T ![i, i, i, k] = 0)
    (ha : T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1)
    (hb : T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1)
    (hc : T ![i, k, k, k] = 1 ∨ T ![i, k, k, k] = -1)
    (hm0 : T ![i, i, j, k] = 0) (hm1 : T ![i, j, j, k] = 0)
    (hm2 : T ![i, j, k, k] * T ![i, j, j, j] =
      T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k]) : T.IsPosDef := by
  let σ := permFin3 i j k hij hjk hik
  let U := T.reindex σ
  rw [← CubicTensor.isPosDef_reindex_iff T σ]
  have hU : InHatSetE U := hT.reindex σ
  obtain ⟨r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2⟩ :=
    reindex_perm_entries T hij hjk hik
  have hsqa : T ![i, j, j, j] ^ 2 = 1 := sq_eq_one_of_or ha
  have hsqb : T ![j, k, k, k] ^ 2 = 1 := sq_eq_one_of_or hb
  have hsqc : T ![i, k, k, k] ^ 2 = 1 := sq_eq_one_of_or hc
  have hd : T ![i, j, k, k] = T ![j, k, k, k] * T ![i, k, k, k] := by
    rcases ha with ha1 | ha1 <;> rw [ha1] at hm2 <;> linarith
  have hform (x : Fin 3 → ℝ) : U.homogForm x = x 0 ^ 4 +
      (x 1 ^ 2 + 2 * U ![0, 1, 1, 1] * x 0 * x 1) ^ 2 +
      (x 2 ^ 2 + 2 * U ![1, 2, 2, 2] * x 1 * x 2 + 2 * U ![0, 2, 2, 2] * x 0 * x 2) ^ 2 +
      2 * (x 1 * x 2 + U ![0, 1, 2, 2] * x 0 * x 2) ^ 2 + 2 * x 0 ^ 2 * x 1 ^ 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU]
    dsimp only [U, σ]
    rw [r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2,
      hi, hj, hk, hm0, hm1, hd, hp i j hij, hp j k hjk, hp i k hik]
    linear_combination -4 * x 0 ^ 2 * x 1 ^ 2 * hsqa - 4 * x 1 ^ 2 * x 2 ^ 2 * hsqb -
      4 * x 0 ^ 2 * x 2 ^ 2 * hsqc - 2 * x 0 ^ 2 * x 2 ^ 2 * T ![i, k, k, k] ^ 2 * hsqb -
      2 * x 0 ^ 2 * x 2 ^ 2 * hsqc
  intro x hx; rw [hform x]
  have hp1 : 0 ≤ x 0 ^ 4 := by positivity
  have hp2 := sq_nonneg (x 1 ^ 2 + 2 * U ![0, 1, 1, 1] * x 0 * x 1)
  have hp3 :=
    sq_nonneg (x 2 ^ 2 + 2 * U ![1, 2, 2, 2] * x 1 * x 2 + 2 * U ![0, 2, 2, 2] * x 0 * x 2)
  have hp4 : 0 ≤ 2 * (x 1 * x 2 + U ![0, 1, 2, 2] * x 0 * x 2) ^ 2 := by positivity
  have hp5 : 0 ≤ 2 * x 0 ^ 2 * x 1 ^ 2 := by positivity
  refine lt_of_le_of_ne (by linarith) fun heq ↦ hx ?_
  have hx0 : x 0 = 0 :=
    sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linear_combination (by linarith : x 0 ^ 4 = 0)))
  have hx1 : x 1 = 0 := by
    have hs : x 1 ^ 2 + 2 * U ![0, 1, 1, 1] * x 0 * x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    simp only [hx0, mul_zero, zero_mul, add_zero] at hs; exact sq_eq_zero_iff.mp hs
  have hx2 : x 2 = 0 := by
    have hs : x 2 ^ 2 + 2 * U ![1, 2, 2, 2] * x 1 * x 2 + 2 * U ![0, 2, 2, 2] * x 0 * x 2 = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    simp only [hx0, hx1, mul_zero, zero_mul, add_zero] at hs; exact sq_eq_zero_iff.mp hs
  funext r; fin_cases r <;> assumption

private lemma ldlt_identity (x₀ x₁ x₂ : ℝ) :
    x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + 4 * x₀ * x₁ ^ 3 + 4 * x₁ * x₂ ^ 3 + 4 * x₀ * x₂ ^ 3 +
        6 * x₀ ^ 2 * x₁ ^ 2 + 6 * x₀ ^ 2 * x₂ ^ 2 + 6 * x₁ ^ 2 * x₂ ^ 2 -
        12 * x₀ ^ 2 * x₁ * x₂ - 12 * x₀ * x₁ ^ 2 * x₂ =
      (1 : ℝ) / 32 * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4) + (31 : ℝ) / 32 *
          (x₀ ^ 2 + (-64 : ℝ) / 155 * x₁ ^ 2 + (-32 : ℝ) / 93 * x₂ ^ 2 +
            (-224 : ℝ) / 155 * x₁ * x₂) ^ 2 + (19929 : ℝ) / 24800 *
          (x₁ ^ 2 + (-40000 : ℝ) / 59787 * x₂ ^ 2 + (49600 : ℝ) / 19929 * x₀ * x₁ +
            (-14880 : ℝ) / 6643 * x₀ * x₂ + (-2048 : ℝ) / 2847 * x₁ * x₂) ^ 2 +
        (2837375 : ℝ) / 5739552 * (x₂ ^ 2 + (-3799104 : ℝ) / 2837375 * x₀ * x₁ +
            (4567104 : ℝ) / 2837375 * x₀ * x₂ + (32472384 : ℝ) / 14186875 * x₁ * x₂) ^ 2 +
        (2655942 : ℝ) / 2837375 * (x₀ * x₁ + (2682283 : ℝ) / 2655942 * x₀ * x₂ +
            (-5893369 : ℝ) / 4426570 * x₁ * x₂) ^ 2 +
        (5301541 : ℝ) / 13279710 * (x₀ * x₂ + (9456207 : ℝ) / 26507705 * x₁ * x₂) ^ 2 +
        (40417522 : ℝ) / 662692625 * (x₁ * x₂) ^ 2 := by ring

private lemma suff_case_b2 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hp : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, j] = 0) (hj : T ![j, j, j, k] = 0) (hk : T ![i, i, i, k] = 0)
    (hb : T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1)
    (hc : T ![i, k, k, k] = 1 ∨ T ![i, k, k, k] = -1)
    (hprod : T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1)
    (hm0 : -(T ![i, i, j, k] * T ![j, k, k, k]) = 1)
    (hm1 : -(T ![i, j, j, k] * T ![i, k, k, k]) = 1)
    (hm2 : T ![i, j, k, k] = 0) : T.IsPosDef := by
  let σ := permFin3 i j k hij hjk hik
  let s : Fin 3 → ℝ := ![T ![i, k, k, k], T ![j, k, k, k], 1]
  have hsqb : T ![j, k, k, k] ^ 2 = 1 := sq_eq_one_of_or hb
  have hsqc : T ![i, k, k, k] ^ 2 = 1 := sq_eq_one_of_or hc
  have hs : IsSignVec s := isSignVec_vec3 hc.symm hb.symm (Or.inr rfl)
  refine isPosDef_of_signFlip_reindex σ hs ?_
  refine isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 32) fun x ↦ ?_
  have hU : InHatSetE ((T.reindex σ).signFlip s) := hT.reindex_signFlip σ hs
  have hform : ((T.reindex σ).signFlip s).homogForm x =
      x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + 4 * x 0 * x 1 ^ 3 + 4 * x 1 * x 2 ^ 3 + 4 * x 0 * x 2 ^ 3 +
        6 * x 0 ^ 2 * x 1 ^ 2 + 6 * x 0 ^ 2 * x 2 ^ 2 + 6 * x 1 ^ 2 * x 2 ^ 2 -
        12 * x 0 ^ 2 * x 1 * x 2 - 12 * x 0 * x 1 ^ 2 * x 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU]
    simp only [σ, s, signFlip_four_apply, reindex_four_apply, permFin3_zero, permFin3_one,
      permFin3_two, hi, hj, hk, hm2, hp i j hij, hp j k hjk, hp i k hik, v0, v1, v2]
    linear_combination
      4 * x 0 * x 1 ^ 3 * (hprod + T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] * hsqb) +
      4 * x 1 * x 2 ^ 3 * hsqb + 4 * x 0 * x 2 ^ 3 * hsqc +
      6 * x 0 ^ 2 * x 1 ^ 2 * (T ![j, k, k, k] ^ 2 * hsqc + hsqb) +
      6 * x 0 ^ 2 * x 2 ^ 2 * hsqc + 6 * x 1 ^ 2 * x 2 ^ 2 * hsqb +
      12 * x 0 ^ 2 * x 1 * x 2 * (-hm0 + T ![i, i, j, k] * T ![j, k, k, k] * hsqc) +
      12 * x 0 * x 1 ^ 2 * x 2 * (-hm1 + T ![i, j, j, k] * T ![i, k, k, k] * hsqb)
  rw [Fin.sum_univ_three, hform, ldlt_identity]
  simp only [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

/-! ### Necessity (`→`) partition and normalized refutations -/

private lemma edge_partition {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j →
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0) :
    (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
      T ![i, k, k, k] = 0 ∧ (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧
      (T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1) ∧
      (T ![i, i, i, k] = 1 ∨ T ![i, i, i, k] = -1)) ∨
    (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
      T ![i, i, i, k] = 0 ∧ (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧
      (T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1) ∧
      (T ![i, k, k, k] = 1 ∨ T ![i, k, k, k] = -1)) := by
  have hs := hT.isSymmetric
  have s01' := symm_ijjj hs 0 1; have s10' := symm_ijjj hs 1 0; have s12' := symm_ijjj hs 1 2
  have s21' := symm_ijjj hs 2 1; have s02' := symm_ijjj hs 0 2; have s20' := symm_ijjj hs 2 0
  rcases edge_zero_xor hT hedge (by decide : (0 : Fin 3) ≠ 1) with ⟨h01, s10⟩ | ⟨h10, s01⟩ <;>
    rcases edge_zero_xor hT hedge (by decide : (1 : Fin 3) ≠ 2) with ⟨h12, s21⟩ | ⟨h21, s12⟩ <;>
    rcases edge_zero_xor hT hedge (by decide : (0 : Fin 3) ≠ 2) with ⟨h02, s20⟩ | ⟨h20, s02⟩
  · exact Or.inr ⟨0, 1, 2, by decide, by decide, by decide, h01, h12, h02, s10, s21, s20⟩
  · exact Or.inl ⟨0, 1, 2, by decide, by decide, by decide, h01, h12, h20, s10, s21, s02⟩
  · exact Or.inr ⟨0, 2, 1, by decide, by decide, by decide, h02, by rw [← s12']; exact h21, h01,
      s20, by rw [s21']; exact s12, s10⟩
  · exact Or.inr ⟨2, 0, 1, by decide, by decide, by decide, by rw [← s02']; exact h20, h01,
      by rw [← s12']; exact h21, by rw [s20']; exact s02, s10, by rw [s21']; exact s12⟩
  · exact Or.inr ⟨1, 0, 2, by decide, by decide, by decide, by rw [← s01']; exact h10, h02, h12,
      by rw [s10']; exact s01, s20, s21⟩
  · exact Or.inr ⟨1, 2, 0, by decide, by decide, by decide, h12, by rw [← s02']; exact h20,
      by rw [← s01']; exact h10, s21, by rw [s20']; exact s02, by rw [s10']; exact s01⟩
  · exact Or.inl ⟨0, 2, 1, by decide, by decide, by decide, h02, by rw [← s12']; exact h21, h10,
      s20, by rw [s21']; exact s12, s01⟩
  · exact Or.inr ⟨2, 1, 0, by decide, by decide, by decide, by rw [← s12']; exact h21,
      by rw [← s01']; exact h10, by rw [← s02']; exact h20, by rw [s21']; exact s12,
      by rw [s10']; exact s01, by rw [s20']; exact s02⟩

private lemma mixed_ref {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (hp : U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1)
    {c10 c21 c02 c20 : ℝ}
    (h01 : U ![0, 0, 0, 1] = 0) (h12 : U ![1, 1, 1, 2] = 0)
    (h10 : U ![0, 1, 1, 1] = c10) (h21 : U ![1, 2, 2, 2] = c21)
    (h02 : U ![0, 0, 0, 2] = c02) (h20 : U ![0, 2, 2, 2] = c20)
    {a b c : ℝ} (hm0 : U ![0, 0, 1, 2] = a) (hm1 : U ![0, 1, 1, 2] = b)
    (hm2 : U ![0, 1, 2, 2] = c) (x₀ x₁ x₂ : ℝ)
    (hlt : x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
      4 * (c10 * x₀ * x₁ ^ 3 + c21 * x₁ * x₂ ^ 3 + c02 * x₀ ^ 3 * x₂ + c20 * x₀ * x₂ ^ 3) +
      6 * (x₀ ^ 2 * x₁ ^ 2 + x₁ ^ 2 * x₂ ^ 2 + x₀ ^ 2 * x₂ ^ 2) +
      12 * (a * x₀ ^ 2 * x₁ * x₂ + b * x₀ * x₁ ^ 2 * x₂ + c * x₀ * x₁ * x₂ ^ 2) < 0) : False :=
  not_isPosDef_of_homogForm_neg (x := ![x₀, x₁, x₂]) (by
    rw [homogForm_inHatSetE_eval hU, h01, h10, h12, h21, h02, h20, hp.1, hp.2.1, hp.2.2,
      hm0, hm1, hm2]; linarith) hpd

private lemma case_i_mixed_zero {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (he : U ![0, 0, 0, 1] = 0 ∧ U ![1, 1, 1, 2] = 0 ∧ U ![0, 2, 2, 2] = 0 ∧
      U ![0, 1, 1, 1] = 1 ∧ U ![1, 2, 2, 2] = 1 ∧ U ![0, 0, 0, 2] = 1)
    (hp : U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1) :
    U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 0 := by
  have ref {a b c : ℝ} (h0 : U ![0, 0, 1, 2] = a) (h1 : U ![0, 1, 1, 2] = b)
      (h2 : U ![0, 1, 2, 2] = c) :=
    mixed_ref hU hpd hp he.1 he.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2 he.2.2.1 h0 h1 h2
  rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
    rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1 <;>
    rcases hU.entry_mem ![0, 1, 2, 2] with hm2 | hm2 | hm2 <;>
    first
    | exact ⟨hm0, hm1, hm2⟩
    | (refine False.elim (ref hm0 hm1 hm2 2 1 (-1) ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 (-1) 2 1 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 1 (-1) 2 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 2 (-5) 1 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 1 2 (-5) ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 (-5) 1 2 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 1 1 1 ?_); norm_num)

private lemma case_ii_mixed_zero {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (he : U ![0, 0, 0, 1] = 0 ∧ U ![1, 1, 1, 2] = 0 ∧ U ![0, 2, 2, 2] = 0 ∧
      U ![0, 1, 1, 1] = -1 ∧ U ![1, 2, 2, 2] = -1 ∧ U ![0, 0, 0, 2] = -1)
    (hp : U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1) :
    U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 0 := by
  have ref {a b c : ℝ} (h0 : U ![0, 0, 1, 2] = a) (h1 : U ![0, 1, 1, 2] = b)
      (h2 : U ![0, 1, 2, 2] = c) :=
    mixed_ref hU hpd hp he.1 he.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2 he.2.2.1 h0 h1 h2
  rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
    rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1 <;>
    rcases hU.entry_mem ![0, 1, 2, 2] with hm2 | hm2 | hm2 <;>
    first
    | exact ⟨hm0, hm1, hm2⟩
    | (refine False.elim (ref hm0 hm1 hm2 (-1) 1 3 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 3 (-1) 1 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 1 3 (-1) ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 4 1 2 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 2 4 1 ?_); norm_num; done)
    | (refine False.elim (ref hm0 hm1 hm2 1 2 4 ?_); norm_num)

private lemma case_iii_mixed {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (he : U ![0, 0, 0, 1] = 0 ∧ U ![1, 1, 1, 2] = 0 ∧ U ![0, 0, 0, 2] = 0 ∧
      U ![0, 1, 1, 1] = 1 ∧ U ![1, 2, 2, 2] = 1 ∧ U ![0, 2, 2, 2] = 1)
    (hp : U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1) :
    (U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 1) ∨
    (U ![0, 0, 1, 2] = -1 ∧ U ![0, 1, 1, 2] = -1 ∧ U ![0, 1, 2, 2] = 0) := by
  have ref {a b c : ℝ} (h0 : U ![0, 0, 1, 2] = a) (h1 : U ![0, 1, 1, 2] = b)
      (h2 : U ![0, 1, 2, 2] = c) :=
    mixed_ref hU hpd hp he.1 he.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.1 he.2.2.2.2.2 h0 h1 h2
  have h114 : 0 < U.homogForm ![1, 1, -4] := hpd ![1, 1, -4] (vec3_ne_zero (Or.inl (by norm_num)))
  rw [homogForm_inHatSetE_eval hU, he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
    he.2.2.2.2.2, hp.1, hp.2.1, hp.2.2] at h114
  rcases hU.entry_mem ![0, 1, 2, 2] with hm2 | hm2 | hm2
  · exfalso; rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1 <;>
      (rw [hm0, hm1, hm2] at h114; norm_num at h114)
  · right; rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1
    · exact ⟨hm0, hm1, hm2⟩
    all_goals (exfalso; rw [hm0, hm1, hm2] at h114; norm_num at h114)
  · left; rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1 <;>
      first
      | exact ⟨hm0, hm1, hm2⟩
      | (refine False.elim (ref hm0 hm1 hm2 (-1) 2 1 ?_); norm_num; done)
      | (refine False.elim (ref hm0 hm1 hm2 (-3) 1 4 ?_); norm_num; done)
      | (refine False.elim (ref hm0 hm1 hm2 1 (-1) 1 ?_); norm_num)

private lemma case_iv_mixed {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (he : U ![0, 0, 0, 1] = 0 ∧ U ![1, 1, 1, 2] = 0 ∧ U ![0, 0, 0, 2] = 0 ∧
      U ![0, 1, 1, 1] = -1 ∧ U ![1, 2, 2, 2] = -1 ∧ U ![0, 2, 2, 2] = -1)
    (hp : U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1) :
    U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 1 := by
  have ref {a b c : ℝ} (h0 : U ![0, 0, 1, 2] = a) (h1 : U ![0, 1, 1, 2] = b)
      (h2 : U ![0, 1, 2, 2] = c) :=
    mixed_ref hU hpd hp he.1 he.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.1 he.2.2.2.2.2 h0 h1 h2
  have h126 : 0 < U.homogForm ![1, 2, 6] := hpd ![1, 2, 6] (vec3_ne_zero (Or.inl (by norm_num)))
  rw [homogForm_inHatSetE_eval hU, he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
    he.2.2.2.2.2, hp.1, hp.2.1, hp.2.2] at h126
  rcases hU.entry_mem ![0, 1, 2, 2] with hm2 | hm2 | hm2
  · exfalso; rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1 <;>
      (rw [hm0, hm1, hm2] at h126; norm_num at h126)
  · exfalso; rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1
    all_goals first
      | (refine ref hm0 hm1 hm2 2 4 (-1) ?_; norm_num; done)
      | (rw [hm0, hm1, hm2] at h126; norm_num at h126)
  · rcases hU.entry_mem ![0, 0, 1, 2] with hm0 | hm0 | hm0 <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hm1 | hm1 | hm1 <;>
      first
      | exact ⟨hm0, hm1, hm2⟩
      | (refine False.elim (ref hm0 hm1 hm2 3 (-1) 4 ?_); norm_num; done)
      | (refine False.elim (ref hm0 hm1 hm2 (-1) 3 4 ?_); norm_num; done)
      | (refine False.elim (ref hm0 hm1 hm2 2 4 1 ?_); norm_num; done)
      | (refine False.elim (ref hm0 hm1 hm2 (-5) 4 6 ?_); norm_num)

private lemma mixed_zero_of_signFlip {U : CubicTensor 4 3 ℝ} {s₀ s₁ s₂ : ℝ}
    (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1) (h2 : s₂ ^ 2 = 1)
    (hm : (U.signFlip ![s₀, s₁, s₂]) ![0, 0, 1, 2] = 0 ∧
      (U.signFlip ![s₀, s₁, s₂]) ![0, 1, 1, 2] = 0 ∧
      (U.signFlip ![s₀, s₁, s₂]) ![0, 1, 2, 2] = 0) :
    U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 0 := by
  obtain ⟨sf0, sf1, sf2⟩ := signFlip_four_three_entries U h0 h1 h2
  rw [sf0] at hm; rw [sf1] at hm; rw [sf2] at hm
  exact ⟨by linear_combination s₁ * s₂ * hm.1 - U ![0, 0, 1, 2] * (s₂ ^ 2 * h1 + h2),
    by linear_combination s₀ * s₂ * hm.2.1 - U ![0, 1, 1, 2] * (s₂ ^ 2 * h0 + h2),
    by linear_combination s₀ * s₁ * hm.2.2 - U ![0, 1, 2, 2] * (s₁ ^ 2 * h0 + h1)⟩

private lemma prod_cube_eq {x y z u : ℝ} (hz : z ^ 2 = 1) (h : x * y * z = u) :
    y * (x * z * z * z) = u ∧ y * ((-x) * (-z) * (-z) * (-z)) = u :=
  ⟨by linear_combination x * y * z * hz + h, by linear_combination x * y * z * hz + h⟩

private lemma prod_cube_eq' {x y z u : ℝ} (hz : z ^ 2 = 1) (h : y * z * x = u) :
    y * (x * z * z * z) = u ∧ y * ((-x) * (-z) * (-z) * (-z)) = u :=
  prod_cube_eq hz (by linear_combination h)

private lemma cancel_prod_sq {x y z t : ℝ} (hy : y ^ 2 = 1) (hz : z ^ 2 = 1)
    (h : x * y * z = t) : x = t * y * z := by
  linear_combination y * z * h - x * z ^ 2 * hy - x * hz

private lemma mul_three_sign {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : a * b * c = 1 ∨ a * b * c = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num

/-! ### Main Theorem `\label{th3.8}` -/

/-- Theorem `\label{th3.8}`: positive definiteness criterion for `T ∈ \widehat{\mathcal{E}}_{4,3}`
when `T ![i, i, i, j] * T ![i, j, j, j] = 0` and `T ![i, i, i, j] + T ![i, j, j, j] ≠ 0` for all
`i ≠ j`. -/
theorem th3_8 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j →
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0) :
    T.IsPosDef ↔
      (∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1) ∧
      ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
          T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
          (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧
          (T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1) ∧
          (T ![i, i, i, k] = 1 ∨ T ![i, i, i, k] = -1)) ∨
         (T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, i, i, k] = 0 ∧
          (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧
          (T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1) ∧
          (T ![i, k, k, k] = 1 ∨ T ![i, k, k, k] = -1) ∧
          ((T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
            T ![i, j, k, k] * T ![i, j, j, j] =
              T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] ∧
            (T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∨
             T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = -1)) ∨
           (T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∧
            -(T ![i, i, j, k] * T ![j, k, k, k]) = 1 ∧
            -(T ![i, j, j, k] * T ![i, k, k, k]) = 1 ∧
            T ![i, j, k, k] = 0)))) := by
  constructor
  · intro hpd
    have hpair : ∀ u v : Fin 3, u ≠ v → T ![u, u, v, v] = 1 := fun u v huv ↦ by
      rcases eq3 hT hpd huv with ⟨_, h1, h2⟩ | ⟨h1, _⟩
      · exact absurd (by simp [h1, h2]) (hedge u v huv).2
      · exact h1
    refine ⟨hpair, ?_⟩
    have one_sq : (1 : ℝ) ^ 2 = 1 := one_pow 2
    rcases edge_partition hT hedge with
        ⟨i, j, k, hij, hjk, hik, hi, hj, hk, ha, hb, hc⟩ |
        ⟨i, j, k, hij, hjk, hik, hi, hj, hk, ha, hb, hc⟩
    · refine ⟨i, j, k, hij, hjk, hik, Or.inl ?_⟩
      let σ := permFin3 i j k hij hjk hik
      have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
      have hsqc := sq_eq_one_of_or hc
      obtain ⟨_, _, _, _, _, _, _, _, _, rm0, rm1, rm2⟩ := reindex_perm_entries T hij hjk hik
      have hprod := mul_three_sign ha hb hc
      have hmt : T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 := by
        rcases hprod with hP | hP
        · let s : Fin 3 → ℝ := ![1, T ![i, j, j, j], T ![i, i, i, k]]
          have hs : IsSignVec s := isSignVec_vec3 (Or.inr rfl) ha.symm hc.symm
          obtain ⟨e01, e10, e12, e21, e02, e20⟩ :=
            signFlip_reindex_edge_entries T hij hjk hik 1 (T ![i, j, j, j]) (T ![i, i, i, k])
          have hm := case_i_mixed_zero (hT.reindex_signFlip σ hs)
            ((isPosDef_signFlip_iff_of_isSignVec _ hs).mpr ((isPosDef_reindex_iff T σ).mpr hpd))
            ⟨by dsimp only [σ, s]; rw [e01, hi, zero_mul],
              by dsimp only [σ, s]; rw [e12, hj, zero_mul],
              by dsimp only [σ, s]; rw [e20, hk, zero_mul],
              by dsimp only [σ, s]; rw [e10]; linear_combination (T ![i, j, j, j] ^ 2 + 1) * hsqa,
              by dsimp only [σ, s]; rw [e21]; exact (prod_cube_eq hsqc hP).1,
              by dsimp only [σ, s]; rw [e02]; linear_combination hsqc⟩
            (signFlip_reindex_pairs hpair hij hjk hik one_sq hsqa hsqc)
          have hmz := mixed_zero_of_signFlip one_sq hsqa hsqc hm
          dsimp only [σ] at hmz; rwa [rm0, rm1, rm2] at hmz
        · let s : Fin 3 → ℝ := ![1, -T ![i, j, j, j], -T ![i, i, i, k]]
          have hs : IsSignVec s := isSignVec_vec3 (Or.inr rfl)
            (neg_eq_one_or_neg_one ha).symm (neg_eq_one_or_neg_one hc).symm
          have hsqa' : (-T ![i, j, j, j]) ^ 2 = 1 := by linear_combination hsqa
          have hsqc' : (-T ![i, i, i, k]) ^ 2 = 1 := by linear_combination hsqc
          obtain ⟨e01, e10, e12, e21, e02, e20⟩ :=
            signFlip_reindex_edge_entries T hij hjk hik 1 (-T ![i, j, j, j]) (-T ![i, i, i, k])
          have hm := case_ii_mixed_zero (hT.reindex_signFlip σ hs)
            ((isPosDef_signFlip_iff_of_isSignVec _ hs).mpr ((isPosDef_reindex_iff T σ).mpr hpd))
            ⟨by dsimp only [σ, s]; rw [e01, hi, zero_mul],
              by dsimp only [σ, s]; rw [e12, hj, zero_mul],
              by dsimp only [σ, s]; rw [e20, hk, zero_mul],
              by dsimp only [σ, s]; rw [e10]; linear_combination -(T ![i, j, j, j] ^ 2 + 1) * hsqa,
              by dsimp only [σ, s]; rw [e21]; exact (prod_cube_eq hsqc hP).2,
              by dsimp only [σ, s]; rw [e02]; linear_combination -hsqc⟩
            (signFlip_reindex_pairs hpair hij hjk hik one_sq hsqa' hsqc')
          have hmz := mixed_zero_of_signFlip one_sq hsqa' hsqc' hm
          dsimp only [σ] at hmz; rwa [rm0, rm1, rm2] at hmz
      have h012 := (offDiag_zero_iff_reindex hT.isSymmetric hij hjk hik).mp hmt
      exact ⟨h012.1, h012.2.1, h012.2.2, hi, hj, hk, ha, hb, hc⟩
    · refine ⟨i, j, k, hij, hjk, hik, Or.inr ⟨hi, hj, hk, ha, hb, hc, ?_⟩⟩
      let σ := permFin3 i j k hij hjk hik
      have hsqa := sq_eq_one_of_or ha; have hsqb := sq_eq_one_of_or hb
      have hsqc := sq_eq_one_of_or hc
      obtain ⟨_, _, _, _, _, _, _, _, _, rm0, rm1, rm2⟩ := reindex_perm_entries T hij hjk hik
      have hprod := mul_three_sign ha hb hc
      rcases hprod with hP | hP
      · let s : Fin 3 → ℝ := ![T ![i, k, k, k], T ![j, k, k, k], 1]
        have hs : IsSignVec s := isSignVec_vec3 hc.symm hb.symm (Or.inr rfl)
        obtain ⟨e01, e10, e12, e21, e02, e20⟩ :=
          signFlip_reindex_edge_entries T hij hjk hik (T ![i, k, k, k]) (T ![j, k, k, k]) 1
        have hm := case_iii_mixed (hT.reindex_signFlip σ hs)
          ((isPosDef_signFlip_iff_of_isSignVec _ hs).mpr ((isPosDef_reindex_iff T σ).mpr hpd))
          ⟨by dsimp only [σ, s]; rw [e01, hi, zero_mul],
            by dsimp only [σ, s]; rw [e12, hj, zero_mul],
            by dsimp only [σ, s]; rw [e02, hk, zero_mul],
            by dsimp only [σ, s]; rw [e10]; exact (prod_cube_eq' hsqb hP).1,
            by dsimp only [σ, s]; rw [e21]; linear_combination hsqb,
            by dsimp only [σ, s]; rw [e20]; linear_combination hsqc⟩
          (signFlip_reindex_pairs hpair hij hjk hik hsqc hsqb one_sq)
        obtain ⟨sf0, sf1, sf2⟩ := signFlip_four_three_entries (T.reindex σ) hsqc hsqb one_sq
        dsimp only [s] at hm; rw [sf0] at hm; rw [sf1] at hm; rw [sf2] at hm
        dsimp only [σ] at hm; rw [rm0, rm1, rm2] at hm
        rcases hm with ⟨hm0, hm1, hm2⟩ | ⟨hm0, hm1, hm2⟩
        · left
          have hz2 := cancel_prod_sq hsqc hsqb hm2
          exact ⟨by linear_combination T ![j, k, k, k] * hm0 - T ![i, i, j, k] * hsqb,
            by linear_combination T ![i, k, k, k] * hm1 - T ![i, j, j, k] * hsqc,
            by rw [hz2]; ring, Or.inl hP⟩
        · right
          exact ⟨hP, by linear_combination -hm0, by linear_combination -hm1,
            by simpa using cancel_prod_sq hsqc hsqb hm2⟩
      · left
        let s : Fin 3 → ℝ := ![-T ![i, k, k, k], -T ![j, k, k, k], 1]
        have hs : IsSignVec s := isSignVec_vec3
          (neg_eq_one_or_neg_one hc).symm (neg_eq_one_or_neg_one hb).symm (Or.inr rfl)
        have hsqb' : (-T ![j, k, k, k]) ^ 2 = 1 := by linear_combination hsqb
        have hsqc' : (-T ![i, k, k, k]) ^ 2 = 1 := by linear_combination hsqc
        obtain ⟨e01, e10, e12, e21, e02, e20⟩ :=
          signFlip_reindex_edge_entries T hij hjk hik (-T ![i, k, k, k]) (-T ![j, k, k, k]) 1
        have hm := case_iv_mixed (hT.reindex_signFlip σ hs)
          ((isPosDef_signFlip_iff_of_isSignVec _ hs).mpr ((isPosDef_reindex_iff T σ).mpr hpd))
          ⟨by dsimp only [σ, s]; rw [e01, hi, zero_mul],
            by dsimp only [σ, s]; rw [e12, hj, zero_mul],
            by dsimp only [σ, s]; rw [e02, hk, zero_mul],
            by dsimp only [σ, s]; rw [e10]; exact (prod_cube_eq' hsqb hP).2,
            by dsimp only [σ, s]; rw [e21]; linear_combination -hsqb,
            by dsimp only [σ, s]; rw [e20]; linear_combination -hsqc⟩
          (signFlip_reindex_pairs hpair hij hjk hik hsqc' hsqb' one_sq)
        obtain ⟨sf0, sf1, sf2⟩ := signFlip_four_three_entries (T.reindex σ) hsqc' hsqb' one_sq
        dsimp only [s] at hm; rw [sf0] at hm; rw [sf1] at hm; rw [sf2] at hm
        dsimp only [σ] at hm; rw [rm0, rm1, rm2] at hm
        have hz2 := cancel_prod_sq hsqc' hsqb' hm.2.2
        exact ⟨by linear_combination -T ![j, k, k, k] * hm.1 - T ![i, i, j, k] * hsqb,
          by linear_combination -T ![i, k, k, k] * hm.2.1 - T ![i, j, j, k] * hsqc,
          by rw [hz2]; ring, Or.inr hP⟩
  · rintro ⟨hp, i, j, k, hij, hjk, hik,
      ⟨hm0, hm1, hm2, hi, hj, hk, ha, hb, hc⟩ | ⟨hi, hj, hk, ha, hb, hc, hb1 | hb2⟩⟩
    · exact suff_case_a hT hp hij hjk hik hm0 hm1 hm2 hi hj hk ha hb hc
    · exact suff_case_b1 hT hp hij hjk hik hi hj hk ha hb hc hb1.1 hb1.2.1 hb1.2.2.1
    · exact suff_case_b2 hT hp hij hjk hik hi hj hk hb hc hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2

end Papers.arxiv_2503_03127
