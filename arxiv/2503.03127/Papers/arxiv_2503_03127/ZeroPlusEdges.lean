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
public import Papers.arxiv_2503_03127.AllZeroAndSignedEdges
public import Papers.arxiv_2503_03127.ZeroPlusThreeEdges
public import Papers.arxiv_2503_03127.ZeroPlusTwoEdges

/-!
# Positive Definiteness for One Nonzero-Sum Edge in `\widehat{\mathcal{E}}_{4,3}`

Formalization of `\label{th3.10}` and `\label{cor2}` (`arXiv:2503.03127`, `main.tex`
lines 1050--1209).

## Main declarations

* `Papers.arxiv_2503_03127.th3_10`: positive-definiteness equivalence.
* `Papers.arxiv_2503_03127.Th3_1Condition`, `Papers.arxiv_2503_03127.Th3_8Condition`,
  `Papers.arxiv_2503_03127.Th3_9Condition`, `Papers.arxiv_2503_03127.Th3_10Condition`:
  positive-definiteness conditions for the four zero-product edge classes.
* `Papers.arxiv_2503_03127.cor2`: unified positive-definiteness equivalence.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private symmetry, normalization, and evaluation helpers -/

private lemma perm_four {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (idx jdx : Fin 4 → Fin 3)
    (π : Equiv.Perm (Fin 4)) (h : idx ∘ π = jdx) : T jdx = T idx := by rw [← h]; exact hT π idx

private lemma offDiag_zero_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ↔
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0) := by
  have sw01 (a b c d : Fin 3) : T ![b, a, c, d] = T ![a, b, c, d] :=
    perm_four hT _ _ (Equiv.swap 0 1) (funext fun x ↦ by fin_cases x <;> rfl)
  have sw12 (a b c d : Fin 3) : T ![a, c, b, d] = T ![a, b, c, d] :=
    perm_four hT _ _ (Equiv.swap 1 2) (funext fun x ↦ by fin_cases x <;> rfl)
  have sw23 (a b c d : Fin 3) : T ![a, b, d, c] = T ![a, b, c, d] :=
    perm_four hT _ _ (Equiv.swap 2 3) (funext fun x ↦ by fin_cases x <;> rfl)
  have f012 : (∀ h, (⟨0, h⟩ : Fin 3) = 0) ∧ (∀ h, (⟨1, h⟩ : Fin 3) = 1) ∧
      (∀ h, (⟨2, h⟩ : Fin 3) = 2) := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals dsimp only; simp only [f012.1, f012.2.1, f012.2.2]
  · rw [symm_iijk hT 0 1 2, symm_ikjj hT 0 1 2, ← symm_ikjj hT 0 2 1]; tauto
  · rw [symm_ijjk hT 0 1 2, perm_four hT ![0, 0, 1, 2] ![1, 0, 0, 2] (Equiv.swap 0 2)
      (funext fun x ↦ by fin_cases x <;> rfl), sw01 0 1 2 2]; tauto
  · rw [sw23 1 1 0 2, symm_ijjk hT 0 1 2, sw23 1 2 0 2, sw12 1 0 2 2, sw01 0 1 2 2,
      ← symm_ijkk hT 1 2 0]; tauto
  · rw [symm_ijkk hT 0 1 2, sw01 0 2 0 1, sw12 0 0 2 1, symm_iijk hT 0 1 2, sw01 0 2 1 1,
      symm_ikjj hT 0 1 2]; tauto
  · rw [sw23 2 2 0 1, symm_ijkk hT 0 1 2, perm_four hT ![0, 1, 1, 2] ![2, 1, 1, 0]
      (Equiv.swap 0 3) (funext fun x ↦ by fin_cases x <;> rfl), ← symm_ijkk hT 2 1 0,
      symm_iijk hT 0 1 2]; tauto

private lemma pairDiag_one_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ↔
      (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  have := symm_iijj hT 0 1; have := symm_iijj hT 0 2; have := symm_iijj hT 1 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> tauto

private lemma sq_eq_one_of_or {a : ℝ} (ha : a = -1 ∨ a = 1) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma edge_both_zero {a b : ℝ} (hmul : a * b = 0) (hsum : a + b = 0) : a = 0 ∧ b = 0 := by
  rcases mul_eq_zero.mp hmul with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

private lemma edge_zero_or_pm_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {a b : Fin 3}
    (hmul : T ![a, a, a, b] * T ![a, b, b, b] = 0)
    (hsum : T ![a, a, a, b] + T ![a, b, b, b] ≠ 0) :
    ((T ![a, a, a, b] = -1 ∨ T ![a, a, a, b] = 1) ∧ T ![a, b, b, b] = 0) ∨
      (T ![a, a, a, b] = 0 ∧ (T ![a, b, b, b] = -1 ∨ T ![a, b, b, b] = 1)) := by
  rcases mul_eq_zero.mp hmul with h | h
  · exact Or.inr ⟨h, hT.inSetE.eq_neg_one_or_one_of_ne_zero (fun h' ↦ hsum (by simp [h, h']))⟩
  · exact Or.inl ⟨hT.inSetE.eq_neg_one_or_one_of_ne_zero (fun h' ↦ hsum (by simp [h, h'])), h⟩

private lemma eq_zero_of_mul_sq {a b : ℝ} (hb : b ^ 2 = 1) (h : (0 : ℝ) = a * b) : a = 0 := by
  linear_combination -b * h - a * hb

private lemma pm_of_mul_pm {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {idx : Fin 4 → Fin 3}
    {s : ℝ} {z : ℤ} (hz : z = -1 ∨ z = 1) (h : (z : ℝ) = T idx * s) : T idx = -1 ∨ T idx = 1 :=
  hT.inSetE.eq_neg_one_or_one_of_ne_zero fun e ↦ by
    rw [e, zero_mul] at h; rcases hz with rfl | rfl <;> norm_num at h

private lemma eq3_zero_or_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) : T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1 := by
  rcases eq3 hT hpd hij with ⟨h, _, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]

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

private lemma reindex_one_edge_eval {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha0 : T ![i, j, j, j] = 0) (hb0 : T ![j, j, j, k] = 0) (hb1 : T ![j, k, k, k] = 0)
    (hc0 : T ![i, i, i, k] = 0) (hc1 : T ![i, k, k, k] = 0) (x : Fin 3 → ℝ) :
    (T.reindex (permFin3 i j k hij hjk hik)).homogForm x = x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
      4 * T ![i, i, i, j] * x 0 ^ 3 * x 1 + 6 * T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 +
      6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 + 6 * T ![j, j, k, k] * x 1 ^ 2 * x 2 ^ 2 +
      12 * T ![i, i, j, k] * x 0 ^ 2 * x 1 * x 2 + 12 * T ![i, j, j, k] * x 0 * x 1 ^ 2 * x 2 +
      12 * T ![i, j, k, k] * x 0 * x 1 * x 2 ^ 2 := by
  let σ := permFin3 i j k hij hjk hik
  rw [homogForm_three_eq, homogForm_inHatSetE_eval (hT.reindex σ)]
  simp only [σ, reindex_four_apply, permFin3_zero, permFin3_one, permFin3_two,
    ha0, hb0, hb1, hc0, hc1]; ring

private lemma isPosDef_reindex_of_sos {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (L0 L1 R1 R2 : (Fin 3 → ℝ) → ℝ)
    (hform : ∀ x : Fin 3 → ℝ, (T.reindex (permFin3 i j k hij hjk hik)).homogForm x =
      (x 0 ^ 2 + L0 x) ^ 2 + (x 1 ^ 2 + L1 x) ^ 2 + x 2 ^ 4 + R1 x + R2 x)
    (hL0 : ∀ x, x 1 = 0 → x 2 = 0 → L0 x = 0) (hL1 : ∀ x, x 2 = 0 → L1 x = 0)
    (hR1 : ∀ x, 0 ≤ R1 x) (hR2 : ∀ x, 0 ≤ R2 x) : T.IsPosDef := by
  let σ := permFin3 i j k hij hjk hik
  refine (isPosDef_reindex_iff T σ).mp ((lem2_1 (by decide : 0 < 3)).mpr
    ⟨fun x hx ↦ ?_, ![1, 0, 0], vec3_ne_zero (Or.inl one_ne_zero),
      by rw [homogForm_inHatSetE_eval (hT.reindex σ)]; norm_num⟩)
  rw [hform] at hx
  have h0 := sq_nonneg (x 0 ^ 2 + L0 x); have h1 := sq_nonneg (x 1 ^ 2 + L1 x)
  have h2 : 0 ≤ x 2 ^ 4 := by positivity
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp <| sq_eq_zero_iff.mp <|
    by linear_combination (by linarith [hR1 x, hR2 x] : x 2 ^ 4 = 0)
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp <| by
    simpa [hL1 x hx2] using
      sq_eq_zero_iff.mp (by linarith [hR1 x, hR2 x] : (x 1 ^ 2 + L1 x) ^ 2 = 0)
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp <| by
    simpa [hL0 x hx1 hx2] using
      sq_eq_zero_iff.mp (by linarith [hR1 x, hR2 x] : (x 0 ^ 2 + L0 x) ^ 2 = 0)
  exact funext fun a ↦ by fin_cases a <;> assumption

/-! ### Case (b) LDLT certificate and decidable witness refutation for `th3_10` -/

private lemma ldlt_th3_10_b (x₀ x₁ x₂ : ℝ) :
    x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + 4 * x₀ ^ 3 * x₁ + 6 * (x₀ ^ 2 * x₁ ^ 2 + x₁ ^ 2 * x₂ ^ 2 +
        x₀ ^ 2 * x₂ ^ 2) + 12 * (x₀ ^ 2 * x₁ * x₂ + x₀ * x₁ ^ 2 * x₂) =
      (1 : ℝ) / 32 * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4) + (31 : ℝ) / 32 * (x₀ ^ 2 + (-32 : ℝ) / 93 *
        x₁ ^ 2 + (-32 : ℝ) / 93 * x₂ ^ 2 + (64 : ℝ) / 31 * x₀ * x₁ + (64 : ℝ) / 31 * x₁ * x₂) ^ 2
        + (7625 : ℝ) / 8928 * (x₁ ^ 2 + (-1024 : ℝ) / 7625 * x₂ ^ 2 + (6144 : ℝ) / 7625 * x₀ * x₁
        + (11904 : ℝ) / 7625 * x₀ * x₂ + (6144 : ℝ) / 7625 * x₁ * x₂) ^ 2 + (204631 : ℝ) / 244000
        * (x₂ ^ 2 + (68464 : ℝ) / 204631 * x₀ * x₁ + (131072 : ℝ) / 613893 * x₀ * x₂ +
        (6144 : ℝ) / 6601 * x₁ * x₂) ^ 2 + (1159796 : ℝ) / 613893 * (x₀ * x₁ + (39983 : ℝ) /
        26359 * x₀ * x₂ + (-85343 : ℝ) / 579898 * x₁ * x₂) ^ 2 + (47432 : ℝ) / 237231 *
        (x₀ * x₂ + (-151485 : ℝ) / 94864 * x₁ * x₂) ^ 2 + (22283 : ℝ) / 569184 * (x₁ * x₂) ^ 2 := by
  ring

private lemma suff_b {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha : T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) (ha0 : T ![i, j, j, j] = 0)
    (hb0 : T ![j, j, j, k] = 0) (hb1 : T ![j, k, k, k] = 0) (hc0 : T ![i, i, i, k] = 0)
    (hc1 : T ![i, k, k, k] = 0) (hm2 : T ![i, j, k, k] = 0)
    (hprod : T ![i, i, j, k] * T ![i, j, j, k] * T ![i, i, i, j] = 1)
    (hd0 : T ![0, 0, 1, 1] = 1) (hd1 : T ![1, 1, 2, 2] = 1) (hd2 : T ![0, 0, 2, 2] = 1) :
    T.IsPosDef := by
  have hq_pm : T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1 :=
    hT.inSetE.eq_neg_one_or_one_of_ne_zero fun e ↦ by simp [e] at hprod
  have hsqa := sq_eq_one_of_or ha; have hsqq := sq_eq_one_of_or hq_pm
  let σ := permFin3 i j k hij hjk hik; let s : Fin 3 → ℝ := ![1, T ![i, i, i, j], T ![i, j, j, k]]
  have hs : IsSignVec s := isSignVec_vec3 (Or.inr rfl) ha hq_pm
  refine isPosDef_of_signFlip_reindex σ hs
    (isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 32) fun x ↦ ?_)
  obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hT.isSymmetric hij hjk hik).mpr ⟨hd0, hd1, hd2⟩
  have hs0 : s 0 = 1 := rfl; have hs1 : s 1 = T ![i, i, i, j] := rfl
  have hs2 : s 2 = T ![i, j, j, k] := rfl
  have hform : ((T.reindex σ).signFlip s).homogForm x = x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
      4 * x 0 ^ 3 * x 1 + 6 * (x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 0 ^ 2 * x 2 ^ 2) +
      12 * (x 0 ^ 2 * x 1 * x 2 + x 0 * x 1 ^ 2 * x 2) := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval (hT.reindex_signFlip σ hs)]
    simp only [σ, signFlip_four_apply, reindex_four_apply, permFin3_zero, permFin3_one,
      permFin3_two, ha0, hb0, hb1, hc0, hc1, hm2, p0, p1, p2, hs0, hs1, hs2]
    linear_combination 4 * x 0 ^ 3 * x 1 * hsqa + 6 * x 0 ^ 2 * x 1 ^ 2 * hsqa +
      6 * x 0 ^ 2 * x 2 ^ 2 * hsqq + 6 * x 1 ^ 2 * x 2 ^ 2 * (T ![i, j, j, k] ^ 2 * hsqa + hsqq)
      + 12 * x 0 ^ 2 * x 1 * x 2 * hprod +
      12 * x 0 * x 1 ^ 2 * x 2 * (T ![i, j, j, k] ^ 2 * hsqa + hsqq)
  rw [Fin.sum_univ_three, hform, ldlt_th3_10_b]
  simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)

private def form12Z (p1 p2 p q r x₀ x₁ x₂ : ℤ) : ℤ :=
  x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + 4 * x₀ ^ 3 * x₁ + 6 * (x₀ ^ 2 * x₁ ^ 2 + p2 * x₀ ^ 2 * x₂ ^ 2 +
    p1 * x₁ ^ 2 * x₂ ^ 2) +
    12 * (p * x₀ ^ 2 * x₁ * x₂ + q * x₀ * x₁ ^ 2 * x₂ + r * x₀ * x₁ * x₂ ^ 2)

private def ok10 (p1 p2 p q r : ℤ) : Bool :=
  (p == 0 && q == 0 && r == 0) || (p1 == 1 && p2 == 1 && ((r == 0 && p * q == 1) ||
    (p == 0 && q == 0 && (r == -1 || r == 1)) || (p == 0 && r == 0 && (q == -1 || q == 1))))

private def checkWitnesses10 (ws : List (ℤ × ℤ × ℤ)) : Bool :=
  ([0, 1] : List ℤ).all fun p1 ↦ ([0, 1] : List ℤ).all fun p2 ↦ ([-1, 0, 1] : List ℤ).all fun p ↦
    ([-1, 0, 1] : List ℤ).all fun q ↦ ([-1, 0, 1] : List ℤ).all fun r ↦
      ok10 p1 p2 p q r || ws.any fun y ↦ decide (form12Z p1 p2 p q r y.1 y.2.1 y.2.2 < 0)

private lemma mem_signList {x : ℝ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    ∃ z : ℤ, z ∈ ([-1, 0, 1] : List ℤ) ∧ (z : ℝ) = x := by
  rcases hx with rfl | rfl | rfl <;> [exact ⟨-1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

private lemma mem_zeroOneList {x : ℝ} (hx : x = 0 ∨ x = 1) :
    ∃ z : ℤ, z ∈ ([0, 1] : List ℤ) ∧ (z : ℝ) = x := by
  rcases hx with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

private lemma nec_norm_th3_10 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha : T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) (ha0 : T ![i, j, j, j] = 0)
    (hb0 : T ![j, j, j, k] = 0) (hb1 : T ![j, k, k, k] = 0)
    (hc0 : T ![i, i, i, k] = 0) (hc1 : T ![i, k, k, k] = 0) :
    ∃ p1 p2 p q r : ℤ, (p1 : ℝ) = T ![j, j, k, k] ∧ (p2 : ℝ) = T ![i, i, k, k] ∧
      (p : ℝ) = T ![i, i, j, k] ∧ (q : ℝ) = T ![i, j, j, k] * T ![i, i, i, j] ∧
      (r : ℝ) = T ![i, j, k, k] * T ![i, i, i, j] ∧ T ![i, i, j, j] = 1 ∧
      ok10 p1 p2 p q r = true := by
  have hsq : T ![i, i, i, j] ^ 2 = 1 := sq_eq_one_of_or ha
  have hp0T : T ![i, i, j, j] = 1 := by
    rcases eq3 hT hpd hij with ⟨_, h1, _⟩ | ⟨h, _⟩
    · exact absurd h1 (by rcases ha with h | h <;> simp [h])
    · exact h
  let σ := permFin3 i j k hij hjk hik; let s : Fin 3 → ℝ := ![T ![i, i, i, j], 1, 1]
  have hs : IsSignVec s := isSignVec_vec3 ha (Or.inr rfl) (Or.inr rfl)
  let W := (T.reindex σ).signFlip s; have hW : InHatSetE W := hT.reindex_signFlip σ hs
  have hWpd := (isPosDef_signFlip_iff_of_isSignVec _ hs).mpr ((isPosDef_reindex_iff T σ).mpr hpd)
  have hWe (a b c d : Fin 3) :
      W ![a, b, c, d] = T ![σ a, σ b, σ c, σ d] * (s a * s b * s c * s d) := by
    dsimp only [W]; rw [signFlip_four_apply, reindex_four_apply]
  have hs0 : s 0 = T ![i, i, i, j] := rfl; have hs1 : s 1 = 1 := rfl; have hs2 : s 2 = 1 := rfl
  have wm0 : W ![0, 0, 1, 2] = T ![i, i, j, k] := by
    rw [hWe, permFin3_zero, permFin3_one, permFin3_two, hs0, hs1, hs2]
    linear_combination T ![i, i, j, k] * hsq
  have wm1 : W ![0, 1, 1, 2] = T ![i, j, j, k] * T ![i, i, i, j] := by
    rw [hWe, permFin3_zero, permFin3_one, permFin3_two, hs0, hs1, hs2]; ring
  have wm2 : W ![0, 1, 2, 2] = T ![i, j, k, k] * T ![i, i, i, j] := by
    rw [hWe, permFin3_zero, permFin3_one, permFin3_two, hs0, hs1, hs2]; ring
  obtain ⟨p1, hp1m, hp1e⟩ := mem_zeroOneList (eq3_zero_or_one hT hpd hjk)
  obtain ⟨p2, hp2m, hp2e⟩ := mem_zeroOneList (eq3_zero_or_one hT hpd hik)
  obtain ⟨p, hpm, hpe⟩ := mem_signList (hW.entry_mem ![0, 0, 1, 2])
  obtain ⟨q, hqm, hqe⟩ := mem_signList (hW.entry_mem ![0, 1, 1, 2])
  obtain ⟨r, hrm, hre⟩ := mem_signList (hW.entry_mem ![0, 1, 2, 2])
  have hchk : checkWitnesses10 [(1, 1, 1), (-1, 1, 1), (2, -1, 1), (-2, 1, 1), (1, -1, 2),
      (8, -3, 1), (1, -1, 1), (0, -1, 1), (1, 2, -2), (2, 3, 3), (-4, 2, 1), (4, -2, 1),
      (1, 2, 2), (3, 2, 5)] = true := by decide
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hchk p1 hp1m) p2 hp2m) p hpm) q hqm) r hrm) with
    hok | hany
  · exact ⟨p1, p2, p, q, r, hp1e, hp2e, hpe.trans wm0, hqe.trans wm1, hre.trans wm2, hp0T, hok⟩
  · exfalso; obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hany
    have hev : W.homogForm ![y.1, y.2.1, y.2.2] =
        ((form12Z p1 p2 p q r y.1 y.2.1 y.2.2 : ℤ) : ℝ) := by
      rw [homogForm_inHatSetE_eval hW, ← hpe, ← hqe, ← hre]
      simp only [σ, hWe, permFin3_zero, permFin3_one, permFin3_two, hs0, hs1, hs2,
        ha0, hb0, hb1, hc0, hc1, hp0T]
      rw [← hp1e, ← hp2e]; dsimp only [form12Z]; push_cast
      linear_combination 4 * (T ![i, i, i, j] ^ 2 + 1) * (y.1 : ℝ) ^ 3 * (y.2.1 : ℝ) * hsq +
        6 * (y.1 : ℝ) ^ 2 * (y.2.1 : ℝ) ^ 2 * hsq +
        6 * (p2 : ℝ) * (y.1 : ℝ) ^ 2 * (y.2.2 : ℝ) ^ 2 * hsq
    exact not_isPosDef_of_homogForm_neg (hev ▸ Int.cast_lt_zero.mpr (decide_eq_true_eq.mp hy)) hWpd

/-! ### Main Theorem `\label{th3.10}` -/

/-- Theorem `\label{th3.10}`: positive-definiteness criterion for
`T ∈ \widehat{\mathcal{E}}_{4,3}` when only one of `t_{iiij}, t_{ijjj}, t_{jjjk}, t_{jkkk},
t_{iiik}, t_{ikkk}` is nonzero. -/
theorem th3_10 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
      T ![j, j, j, k] + T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧
      T ![i, i, i, j] + T ![i, j, j, j] ≠ 0) :
    T.IsPosDef ↔ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧ T ![j, j, j, k] + T ![j, k, k, k] = 0 ∧
      T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧
      (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
      ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![i, i, j, j] = 1 ∧
        (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
        (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
       (T ![i, j, k, k] = 0 ∧ T ![i, i, j, k] * T ![i, j, j, k] * T ![i, i, i, j] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
       ((T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧
        T ![i, j, j, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
       (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1)
        ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) := by
  have hs := hT.isSymmetric
  constructor
  · intro hpd
    rcases hedge with ⟨i₀, j₀, k₀, hij₀, hjk₀, hik₀, hm01, hm12, hm02, hs12, hs02, hs01⟩
    obtain ⟨hb0₀, hb1₀⟩ := edge_both_zero hm12 hs12; obtain ⟨hc0₀, hc1₀⟩ := edge_both_zero hm02 hs02
    obtain ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he12s, he02s, he01s,
        ha, ha0, hb0, hb1, hc0, hc1⟩ : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧ T ![j, j, j, k] + T ![j, k, k, k] = 0 ∧
        T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧
        (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ T ![i, j, j, j] = 0 ∧
        T ![j, j, j, k] = 0 ∧ T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0 := by
      rcases edge_zero_or_pm_one hT hm01 hs01 with ⟨ha, ha0⟩ | ⟨ha0, ha⟩
      · exact ⟨i₀, j₀, k₀, hij₀, hjk₀, hik₀, hm01, hm12, hm02, hs12, hs02, hs01,
          ha, ha0, hb0₀, hb1₀, hc0₀, hc1₀⟩
      · have he1 : T ![j₀, j₀, j₀, i₀] = T ![i₀, j₀, j₀, j₀] := (symm_ijjj hs i₀ j₀).symm
        have he2 : T ![j₀, i₀, i₀, i₀] = T ![i₀, i₀, i₀, j₀] := symm_ijjj hs j₀ i₀
        exact ⟨j₀, i₀, k₀, hij₀.symm, hik₀, hjk₀, by rw [he1, he2, mul_comm]; exact hm01,
          hm02, hm12, hs02, hs12, by rw [he1, he2, add_comm]; exact hs01,
          by rw [he1]; exact ha, by rw [he2]; exact ha0, hc0₀, hc1₀, hb0₀, hb1₀⟩
    have hsqa := sq_eq_one_of_or ha
    obtain ⟨p1, p2, p, q, r, hp1e, hp2e, hpe, hqe, hre, hp0T, hok⟩ :=
      nec_norm_th3_10 hT hpd hij hjk hik ha ha0 hb0 hb1 hc0 hc1
    refine ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he12s, he02s, he01s, ha, ?_⟩
    simp only [ok10, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, hrest⟩
    · simp only [Int.cast_zero] at hpe hqe hre
      obtain ⟨z0, z1, z2⟩ := (offDiag_zero_iff_reindex hs hij hjk hik).mp
        ⟨hpe.symm, eq_zero_of_mul_sq hsqa hqe, eq_zero_of_mul_sq hsqa hre⟩
      exact Or.inl ⟨z0, z1, z2, hp0T, eq3_zero_or_one hT hpd hik, eq3_zero_or_one hT hpd hjk⟩
    · simp only [Int.cast_one] at hp1e hp2e
      obtain ⟨d0, d1, d2⟩ :=
        (pairDiag_one_iff_reindex hs hij hjk hik).mp ⟨hp0T, hp1e.symm, hp2e.symm⟩
      rcases hrest with (⟨rfl, hpq⟩ | ⟨⟨rfl, rfl⟩, hr⟩) | ⟨⟨rfl, rfl⟩, hq⟩
      · simp only [Int.cast_zero] at hre
        have hpqe : (p : ℝ) * (q : ℝ) = 1 := by exact_mod_cast hpq
        rw [hpe, hqe] at hpqe
        exact Or.inr (Or.inl ⟨eq_zero_of_mul_sq hsqa hre, by linear_combination hpqe, d0, d1, d2⟩)
      · simp only [Int.cast_zero] at hpe hqe
        exact Or.inr (Or.inr (Or.inl
          ⟨pm_of_mul_pm hT hr hre, hpe.symm, eq_zero_of_mul_sq hsqa hqe, d0, d1, d2⟩))
      · simp only [Int.cast_zero] at hpe hre
        exact Or.inr (Or.inr (Or.inr
          ⟨hpe.symm, eq_zero_of_mul_sq hsqa hre, pm_of_mul_pm hT hq hqe, d0, d1, d2⟩))
  · rintro ⟨i, j, k, hij, hjk, hik, he01m, he12m, he02m, he12s, he02s, _, ha, hcases⟩
    have ha0 : T ![i, j, j, j] = 0 := by rcases ha with h | h <;> rw [h] at he01m <;> linarith
    obtain ⟨hb0, hb1⟩ := edge_both_zero he12m he12s; obtain ⟨hc0, hc1⟩ := edge_both_zero he02m he02s
    have hsqa := sq_eq_one_of_or ha
    rcases hcases with ⟨hm0, hm1, hm2, hp0, hp1, hp2⟩ | ⟨hm2, hprod, hd0, hd1, hd2⟩ |
        ⟨hm2, hm0, hm1, hd0, hd1, hd2⟩ | ⟨hm0, hm2, hm1, hd0, hd1, hd2⟩
    · obtain ⟨z0, z1, z2⟩ := (offDiag_zero_iff_reindex hs hij hjk hik).mpr ⟨hm0, hm1, hm2⟩
      have hp1nn : 0 ≤ T ![i, i, k, k] := by rcases hp1 with h | h <;> norm_num [h]
      have hp2nn : 0 ≤ T ![j, j, k, k] := by rcases hp2 with h | h <;> norm_num [h]
      refine isPosDef_reindex_of_sos hT hij hjk hik (fun x ↦ 2 * T ![i, i, i, j] * x 0 * x 1)
        (fun _ ↦ 0) (fun x ↦ 2 * x 0 ^ 2 * x 1 ^ 2)
        (fun x ↦ 6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 + 6 * T ![j, j, k, k] * x 1 ^ 2 * x 2 ^ 2)
        (fun x ↦ ?_) (fun _ h1 _ ↦ by simp [h1]) (fun _ _ ↦ rfl) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)
      rw [reindex_one_edge_eval hT hij hjk hik ha0 hb0 hb1 hc0 hc1 x, hp0, z0, z1, z2]
      linear_combination -4 * x 0 ^ 2 * x 1 ^ 2 * hsqa
    · exact suff_b hT hij hjk hik ha ha0 hb0 hb1 hc0 hc1 hm2 hprod hd0 hd1 hd2
    · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨hd0, hd1, hd2⟩
      have hsqm := sq_eq_one_of_or hm2
      refine isPosDef_reindex_of_sos hT hij hjk hik (fun x ↦ 2 * T ![i, i, i, j] * x 0 * x 1)
        (fun _ ↦ 0) (fun x ↦ 6 * (x 0 * x 2 + T ![i, j, k, k] * x 1 * x 2) ^ 2)
        (fun x ↦ 2 * x 0 ^ 2 * x 1 ^ 2) (fun x ↦ ?_) (fun _ h1 _ ↦ by simp [h1]) (fun _ _ ↦ rfl)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      rw [reindex_one_edge_eval hT hij hjk hik ha0 hb0 hb1 hc0 hc1 x, p0, p1, p2, hm0, hm1]
      linear_combination -4 * x 0 ^ 2 * x 1 ^ 2 * hsqa - 6 * x 1 ^ 2 * x 2 ^ 2 * hsqm
    · obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨hd0, hd1, hd2⟩
      have hsqm := sq_eq_one_of_or hm1
      let a := T ![i, i, i, j]; let m := T ![i, j, j, k]
      refine isPosDef_reindex_of_sos hT hij hjk hik
        (fun x ↦ 2 * a * x 0 * x 1 + 2 * a * m * x 1 * x 2) (fun x ↦ 2 * m * x 0 * x 2)
        (fun x ↦ 2 * (x 0 * x 1 - a * m * x 0 * x 2) ^ 2) (fun x ↦ 2 * x 1 ^ 2 * x 2 ^ 2)
        (fun x ↦ ?_) (fun _ h1 _ ↦ by simp [h1]) (fun _ h2 ↦ by simp [h2])
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      rw [reindex_one_edge_eval hT hij hjk hik ha0 hb0 hb1 hc0 hc1 x, p0, p1, p2, hm0, hm2]
      linear_combination -4 * x 0 ^ 2 * x 1 ^ 2 * hsqa -
        4 * x 1 ^ 2 * x 2 ^ 2 * (m ^ 2 * hsqa + hsqm) - 8 * m * x 0 * x 1 ^ 2 * x 2 * hsqa -
        4 * x 0 ^ 2 * x 2 ^ 2 * hsqm - 2 * x 0 ^ 2 * x 2 ^ 2 * (m ^ 2 * hsqa + hsqm)

/-! ### Condition predicates and Corollary `\label{cor2}` -/

/-- Positive-definiteness characterization predicate in the zero-edge class
(`T ![i, i, i, j] = 0` for all `i ≠ j`). -/
def Th3_1Condition (T : CubicTensor 4 3 ℝ) : Prop :=
  (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) ∧ ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧
  T ![0, 1, 2, 2] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
  (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ ∀ i j : Fin 3, i ≠ j →
  T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∨ (((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧
  T ![0, 1, 2, 2] = -1) ∨ (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
  (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1)) ∧ T ![0, 0, 1, 1] = 1 ∧
  T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨ (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
  (T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
  T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧ (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)))

theorem th3_1Condition_def (T : CubicTensor 4 3 ℝ) : Th3_1Condition T =
  ((∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) ∧ ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧
  T ![0, 1, 2, 2] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
  (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ ∀ i j : Fin 3, i ≠ j →
  T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∨ (((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧
  T ![0, 1, 2, 2] = -1) ∨ (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
  (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1)) ∧ T ![0, 0, 1, 1] = 1 ∧
  T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨ (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
  (T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
  T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧ (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)))) := rfl

@[simp]
theorem th3_1Condition_iff (T : CubicTensor 4 3 ℝ) : Th3_1Condition T ↔
  (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) ∧ ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧
  T ![0, 1, 2, 2] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
  (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ ∀ i j : Fin 3, i ≠ j →
  T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∨ (((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧
  T ![0, 1, 2, 2] = -1) ∨ (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
  (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1)) ∧ T ![0, 0, 1, 1] = 1 ∧
  T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨ (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
  (T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
  T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧ (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1))) :=
  Iff.rfl

/-- Positive-definiteness characterization predicate in the three nonzero-sum zero-product edge
class (`T ![i, i, i, j] * T ![i, j, j, j] = 0` and `T ![i, i, i, j] + T ![i, j, j, j] ≠ 0`
for all `i ≠ j`). -/
def Th3_8Condition (T : CubicTensor 4 3 ℝ) : Prop :=
  (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![i, i, i, j] + T ![i, j, j, j] ≠ 0) ∧ (∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1) ∧
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
  T ![0, 1, 2, 2] = 0 ∧ T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
  (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧ (T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1) ∧
  (T ![i, i, i, k] = 1 ∨ T ![i, i, i, k] = -1)) ∨ (T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
  T ![i, i, i, k] = 0 ∧ (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧ (T ![j, k, k, k] = 1 ∨
  T ![j, k, k, k] = -1) ∧ (T ![i, k, k, k] = 1 ∨ T ![i, k, k, k] = -1) ∧ ((T ![i, i, j, k] = 0 ∧
  T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] * T ![i, j, j, j] = T ![i, j, j, j] * T ![j, k, k, k] *
  T ![i, k, k, k] ∧ (T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∨ T ![i, j, j, j] *
  T ![j, k, k, k] * T ![i, k, k, k] = -1)) ∨ (T ![i, j, j, j] * T ![j, k, k, k] *
  T ![i, k, k, k] = 1 ∧ -(T ![i, i, j, k] * T ![j, k, k, k]) = 1 ∧ -(T ![i, j, j, k] *
  T ![i, k, k, k]) = 1 ∧ T ![i, j, k, k] = 0))))

theorem th3_8Condition_def (T : CubicTensor 4 3 ℝ) : Th3_8Condition T =
  ((∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![i, i, i, j] + T ![i, j, j, j] ≠ 0) ∧ (∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1) ∧
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
  T ![0, 1, 2, 2] = 0 ∧ T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
  (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧ (T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1) ∧
  (T ![i, i, i, k] = 1 ∨ T ![i, i, i, k] = -1)) ∨ (T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
  T ![i, i, i, k] = 0 ∧ (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧ (T ![j, k, k, k] = 1 ∨
  T ![j, k, k, k] = -1) ∧ (T ![i, k, k, k] = 1 ∨ T ![i, k, k, k] = -1) ∧ ((T ![i, i, j, k] = 0 ∧
  T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] * T ![i, j, j, j] = T ![i, j, j, j] * T ![j, k, k, k] *
  T ![i, k, k, k] ∧ (T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∨ T ![i, j, j, j] *
  T ![j, k, k, k] * T ![i, k, k, k] = -1)) ∨ (T ![i, j, j, j] * T ![j, k, k, k] *
  T ![i, k, k, k] = 1 ∧ -(T ![i, i, j, k] * T ![j, k, k, k]) = 1 ∧ -(T ![i, j, j, k] *
  T ![i, k, k, k]) = 1 ∧ T ![i, j, k, k] = 0))))) := rfl

@[simp]
theorem th3_8Condition_iff (T : CubicTensor 4 3 ℝ) : Th3_8Condition T ↔
  (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![i, i, i, j] + T ![i, j, j, j] ≠ 0) ∧ (∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1) ∧
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
  T ![0, 1, 2, 2] = 0 ∧ T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
  (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧ (T ![j, k, k, k] = 1 ∨ T ![j, k, k, k] = -1) ∧
  (T ![i, i, i, k] = 1 ∨ T ![i, i, i, k] = -1)) ∨ (T ![i, i, i, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
  T ![i, i, i, k] = 0 ∧ (T ![i, j, j, j] = 1 ∨ T ![i, j, j, j] = -1) ∧ (T ![j, k, k, k] = 1 ∨
  T ![j, k, k, k] = -1) ∧ (T ![i, k, k, k] = 1 ∨ T ![i, k, k, k] = -1) ∧ ((T ![i, i, j, k] = 0 ∧
  T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] * T ![i, j, j, j] = T ![i, j, j, j] * T ![j, k, k, k] *
  T ![i, k, k, k] ∧ (T ![i, j, j, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∨ T ![i, j, j, j] *
  T ![j, k, k, k] * T ![i, k, k, k] = -1)) ∨ (T ![i, j, j, j] * T ![j, k, k, k] *
  T ![i, k, k, k] = 1 ∧ -(T ![i, i, j, k] * T ![j, k, k, k]) = 1 ∧ -(T ![i, j, j, k] *
  T ![i, k, k, k]) = 1 ∧ T ![i, j, k, k] = 0)))) := Iff.rfl

/-- Positive-definiteness characterization predicate in the two nonzero-sum zero-product edge
class. -/
def Th3_9Condition (T : CubicTensor 4 3 ℝ) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
  T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧
  T ![j, j, j, k] + T ![j, k, k, k] ≠ 0 ∧ (((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
  (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
  T ![0, 1, 2, 2] = 0 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧
  T ![j, j, k, k] = 1) ∨ ((T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![i, i, j, k] = 0 ∧
  T ![i, j, k, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
  (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
  -(T ![i, i, i, j] * T ![j, k, k, k] * T ![i, j, j, k]) = 1 ∧ ((T ![i, i, j, k] *
  T ![j, k, k, k] = -1 ∧ T ![i, j, k, k] = 0) ∨ (T ![i, j, k, k] * T ![i, i, i, j] = -1 ∧
  T ![i, i, j, k] = 0))))) ∨ ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ (T ![j, j, j, k] = -1
  ∨ T ![j, j, j, k] = 1) ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
  ((T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ (T ![0, 0, 1, 1] = 1 ∧
  T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ -(T ![i, i, i, j] * T ![j, j, j, k] *
  T ![i, j, j, k]) = 1 ∧ -(T ![i, j, k, k] * T ![i, i, i, j]) = 1 ∧ T ![i, i, j, k] = 0))) ∨
  ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ (T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
  T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧ ((T ![i, j, j, j] * T ![i, j, k, k] =
  1 ∧ T ![j, j, j, k] * T ![i, i, j, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
  T ![0, 0, 2, 2] = 1) ∨ (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ (T ![i, i, k, k] = 0 ∨
  T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1))))

theorem th3_9Condition_def (T : CubicTensor 4 3 ℝ) : Th3_9Condition T =
  (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
  T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧
  T ![j, j, j, k] + T ![j, k, k, k] ≠ 0 ∧ (((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
  (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
  T ![0, 1, 2, 2] = 0 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧
  T ![j, j, k, k] = 1) ∨ ((T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![i, i, j, k] = 0 ∧
  T ![i, j, k, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
  (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
  -(T ![i, i, i, j] * T ![j, k, k, k] * T ![i, j, j, k]) = 1 ∧ ((T ![i, i, j, k] *
  T ![j, k, k, k] = -1 ∧ T ![i, j, k, k] = 0) ∨ (T ![i, j, k, k] * T ![i, i, i, j] = -1 ∧
  T ![i, i, j, k] = 0))))) ∨ ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ (T ![j, j, j, k] = -1
  ∨ T ![j, j, j, k] = 1) ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
  ((T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ (T ![0, 0, 1, 1] = 1 ∧
  T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ -(T ![i, i, i, j] * T ![j, j, j, k] *
  T ![i, j, j, k]) = 1 ∧ -(T ![i, j, k, k] * T ![i, i, i, j]) = 1 ∧ T ![i, i, j, k] = 0))) ∨
  ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ (T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
  T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧ ((T ![i, j, j, j] * T ![i, j, k, k] =
  1 ∧ T ![j, j, j, k] * T ![i, i, j, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
  T ![0, 0, 2, 2] = 1) ∨ (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ (T ![i, i, k, k] = 0 ∨
  T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1))))) := rfl

@[simp]
theorem th3_9Condition_iff (T : CubicTensor 4 3 ℝ) : Th3_9Condition T ↔
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
  T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧
  T ![j, j, j, k] + T ![j, k, k, k] ≠ 0 ∧ (((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
  (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
  T ![0, 1, 2, 2] = 0 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧
  T ![j, j, k, k] = 1) ∨ ((T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![i, i, j, k] = 0 ∧
  T ![i, j, k, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
  (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
  -(T ![i, i, i, j] * T ![j, k, k, k] * T ![i, j, j, k]) = 1 ∧ ((T ![i, i, j, k] *
  T ![j, k, k, k] = -1 ∧ T ![i, j, k, k] = 0) ∨ (T ![i, j, k, k] * T ![i, i, i, j] = -1 ∧
  T ![i, i, j, k] = 0))))) ∨ ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ (T ![j, j, j, k] = -1
  ∨ T ![j, j, j, k] = 1) ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1) ∨
  ((T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ (T ![0, 0, 1, 1] = 1 ∧
  T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ -(T ![i, i, i, j] * T ![j, j, j, k] *
  T ![i, j, j, k]) = 1 ∧ -(T ![i, j, k, k] * T ![i, i, i, j]) = 1 ∧ T ![i, i, j, k] = 0))) ∨
  ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ (T ![j, j, j, k] = -1 ∨ T ![j, j, j, k] = 1) ∧
  T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧ ((T ![i, j, j, j] * T ![i, j, k, k] =
  1 ∧ T ![j, j, j, k] * T ![i, i, j, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
  T ![0, 0, 2, 2] = 1) ∨ (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ (T ![i, i, k, k] = 0 ∨
  T ![i, i, k, k] = 1) ∧ T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1)))) := Iff.rfl

/-- Positive-definiteness characterization predicate in the one nonzero-sum zero-product edge
class. -/
def Th3_10Condition (T : CubicTensor 4 3 ℝ) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
  T ![j, j, j, k] + T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧
  T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧ (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
  ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![i, i, j, j] = 1 ∧
  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
  (T ![i, j, k, k] = 0 ∧ T ![i, i, j, k] * T ![i, j, j, k] * T ![i, i, i, j] = 1 ∧
  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ ((T ![i, j, k, k] = -1 ∨
  T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧
  T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
  (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
  T ![0, 0, 2, 2] = 1))

theorem th3_10Condition_def (T : CubicTensor 4 3 ℝ) : Th3_10Condition T =
  (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
  T ![j, j, j, k] + T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧
  T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧ (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
  ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![i, i, j, j] = 1 ∧
  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
  (T ![i, j, k, k] = 0 ∧ T ![i, i, j, k] * T ![i, j, j, k] * T ![i, i, i, j] = 1 ∧
  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ ((T ![i, j, k, k] = -1 ∨
  T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧
  T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
  (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
  T ![0, 0, 2, 2] = 1))) := rfl

@[simp]
theorem th3_10Condition_iff (T : CubicTensor 4 3 ℝ) : Th3_10Condition T ↔
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
  T ![j, j, j, k] * T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
  T ![j, j, j, k] + T ![j, k, k, k] = 0 ∧ T ![i, i, i, k] + T ![i, k, k, k] = 0 ∧
  T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 ∧ (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
  ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![i, i, j, j] = 1 ∧
  (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧ (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) ∨
  (T ![i, j, k, k] = 0 ∧ T ![i, i, j, k] * T ![i, j, j, k] * T ![i, i, i, j] = 1 ∧
  T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ ((T ![i, j, k, k] = -1 ∨
  T ![i, j, k, k] = 1) ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧
  T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨ (T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
  (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
  T ![0, 0, 2, 2] = 1)) := Iff.rfl

/-- Corollary `\label{cor2}`: unified positive-definiteness criterion for
`T ∈ \widehat{\mathcal{E}}_{4,3}` when `T ![i, i, i, j] * T ![i, j, j, j] = 0` for all
`i ≠ j`. -/
theorem cor2 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] * T ![i, j, j, j] = 0) :
    T.IsPosDef ↔ Th3_1Condition T ∨ Th3_8Condition T ∨ Th3_9Condition T ∨ Th3_10Condition T := by
  have hs := hT.isSymmetric
  have sum_symm {a b : Fin 3} (h : T ![a, a, a, b] + T ![a, b, b, b] = 0) :
      T ![b, b, b, a] + T ![b, a, a, a] = 0 := by
    rw [← symm_ijjj hs a b, symm_ijjj hs b a, add_comm]; exact h
  have sum_symm_ne {a b : Fin 3} (h : T ![a, a, a, b] + T ![a, b, b, b] ≠ 0) :
      T ![b, b, b, a] + T ![b, a, a, a] ≠ 0 := fun h' ↦ h (sum_symm h')
  constructor
  · intro hpd
    by_cases h01 : T ![0, 0, 0, 1] + T ![0, 1, 1, 1] = 0 <;>
      by_cases h12 : T ![1, 1, 1, 2] + T ![1, 2, 2, 2] = 0 <;>
      by_cases h02 : T ![0, 0, 0, 2] + T ![0, 2, 2, 2] = 0
    · have hedge0 : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0 := by
        obtain ⟨e01, e01'⟩ := edge_both_zero (hedge 0 1 (by decide)) h01
        obtain ⟨e12, e12'⟩ := edge_both_zero (hedge 1 2 (by decide)) h12
        obtain ⟨e02, e02'⟩ := edge_both_zero (hedge 0 2 (by decide)) h02
        intro i j hij; fin_cases i <;> fin_cases j <;>
          (first | exact absurd rfl hij | exact e01 | exact e02 | exact e12 |
            exact (symm_ijjj hs 0 1).symm.trans e01' | exact (symm_ijjj hs 0 2).symm.trans e02' |
            exact (symm_ijjj hs 1 2).symm.trans e12')
      exact Or.inl ⟨hedge0, (th3_1 hT hedge0).mp hpd⟩
    · exact Or.inr <| Or.inr <| Or.inr <| (th3_10 hT ⟨0, 2, 1, by decide, by decide, by decide,
        hedge 0 2 (by decide), hedge 2 1 (by decide), hedge 0 1 (by decide), sum_symm h12, h01,
        h02⟩).mp hpd
    · exact Or.inr <| Or.inr <| Or.inr <| (th3_10 hT ⟨1, 2, 0, by decide, by decide, by decide,
        hedge 1 2 (by decide), hedge 2 0 (by decide), hedge 1 0 (by decide), sum_symm h02,
        sum_symm h01, h12⟩).mp hpd
    · exact Or.inr <| Or.inr <| Or.inl <| (th3_9 hT ⟨0, 2, 1, by decide, by decide, by decide,
        hedge 0 2 (by decide), hedge 2 1 (by decide), hedge 0 1 (by decide), h01, h02,
        sum_symm_ne h12⟩).mp hpd
    · exact Or.inr <| Or.inr <| Or.inr <| (th3_10 hT ⟨0, 1, 2, by decide, by decide, by decide,
        hedge 0 1 (by decide), hedge 1 2 (by decide), hedge 0 2 (by decide), h12, h02, h01⟩).mp hpd
    · exact Or.inr <| Or.inr <| Or.inl <| (th3_9 hT ⟨1, 0, 2, by decide, by decide, by decide,
        hedge 1 0 (by decide), hedge 0 2 (by decide), hedge 1 2 (by decide), h12, sum_symm_ne h01,
        h02⟩).mp hpd
    · exact Or.inr <| Or.inr <| Or.inl <| (th3_9 hT ⟨0, 1, 2, by decide, by decide, by decide,
        hedge 0 1 (by decide), hedge 1 2 (by decide), hedge 0 2 (by decide), h02, h01, h12⟩).mp hpd
    · have hedge8 : ∀ i j : Fin 3, i ≠ j →
          T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] + T ![i, j, j, j] ≠ 0 := by
        intro i j hij; refine ⟨hedge i j hij, ?_⟩
        fin_cases i <;> fin_cases j <;>
          (first | exact absurd rfl hij | exact h01 | exact h02 | exact h12 |
            exact sum_symm_ne h01 | exact sum_symm_ne h02 | exact sum_symm_ne h12)
      exact Or.inr <| Or.inl ⟨hedge8, (th3_8 hT hedge8).mp hpd⟩
  · rintro (⟨h1, h1c⟩ | ⟨h8, h8c⟩ | h9 | h10)
    · exact (th3_1 hT h1).mpr h1c
    · exact (th3_8 hT h8).mpr h8c
    · have ⟨i, j, k, hij, hjk, hik, he1, he2, he3, he4, he5, he6, _⟩ := h9
      exact (th3_9 hT ⟨i, j, k, hij, hjk, hik, he1, he2, he3, he4, he5, he6⟩).mpr h9
    · have ⟨i, j, k, hij, hjk, hik, he1, he2, he3, he4, he5, he6, _⟩ := h10
      exact (th3_10 hT ⟨i, j, k, hij, hjk, hik, he1, he2, he3, he4, he5, he6⟩).mpr h10

end Papers.arxiv_2503_03127
