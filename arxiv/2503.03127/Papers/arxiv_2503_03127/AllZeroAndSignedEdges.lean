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
# Positive (Semi-)Definiteness for Zero-Edge and Signed-Edge `4 × 3` Tensors

Formalization of Section 3 of Li Ye and Yisheng Song (`arXiv:2503.03127`, `main.tex` lines
267–553): `\label{th3.1}`, and `\label{th3.5}`.

## Main declarations

* `Papers.arxiv_2503_03127.th3_1`: positive definiteness for `T ∈ \widehat{\mathcal{E}}_{4,3}`
  when `T ![i, i, i, j] = 0` for all `i ≠ j`.
* `Papers.arxiv_2503_03127.cor1`: positive semidefiniteness for `T ∈ \mathcal{E}_{4,3}` with
  zero diagonal `T (fun _ ↦ i) = 0`.
* `Papers.arxiv_2503_03127.th3_3`: positive semidefiniteness for `T ∈ \widehat{\mathcal{E}}_{4,3}`
  when `T ![i, i, i, j] * T ![i, j, j, j] = 1` for all `i ≠ j`.
* `Papers.arxiv_2503_03127.th3_5`: positive semidefiniteness for `T ∈ \widehat{\mathcal{E}}_{4,3}`
  when `-(T ![i, i, i, j] * T ![i, j, j, j]) = 1`, `-(T ![j, j, j, k] * T ![j, k, k, k]) = 1`,
  and `T ![i, i, i, k] * T ![i, k, k, k] = 1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private symmetry, entry-bound, and quartic evaluation helpers -/

private lemma symm4 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (idx jdx : Fin 4 → Fin 3) (π : Equiv.Perm (Fin 4))
    (h : ∀ a, idx (π a) = jdx a := by intro a; fin_cases a <;> rfl) : T jdx = T idx := by
  rw [show jdx = idx ∘ π from funext fun a ↦ (h a).symm]; exact hT π idx

private lemma entry_bounds_of_inHatSetE {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (idx : Fin 4 → Fin 3) : -1 ≤ T idx ∧ T idx ≤ 1 := by
  rcases hT.entry_mem idx with h | h | h <;> constructor <;> linarith

private lemma eq_of_mul_eq_one_inHatSetE {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {idx jdx : Fin 4 → Fin 3} (hmul : T idx * T jdx = 1) :
    T idx = T jdx ∧ (T idx = -1 ∨ T idx = 1) := by
  rcases hT.entry_mem idx with h1 | h1 | h1 <;> rcases hT.entry_mem jdx with h2 | h2 | h2 <;>
    simp only [h1, h2] at hmul <;> try (norm_num at hmul; done)
  · exact ⟨by rw [h1, h2], Or.inl h1⟩
  · exact ⟨by rw [h1, h2], Or.inr h1⟩

private lemma eq_neg_of_neg_mul_eq_one_inHatSetE {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {idx jdx : Fin 4 → Fin 3} (hmul : -(T idx * T jdx) = 1) :
    T jdx = -T idx ∧ (T idx = -1 ∨ T idx = 1) := by
  rcases hT.entry_mem idx with h1 | h1 | h1 <;> rcases hT.entry_mem jdx with h2 | h2 | h2 <;>
    simp only [h1, h2] at hmul <;> try (norm_num at hmul; done)
  · exact ⟨by linarith, Or.inl h1⟩
  · exact ⟨by linarith, Or.inr h1⟩

private lemma diagPairs_perm_iff {T : CubicTensor 4 3 ℝ} (hsym : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ↔
      (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  have s10 := symm_iijj hsym 0 1; have s20 := symm_iijj hsym 0 2; have s21 := symm_iijj hsym 1 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> tauto

private lemma homogForm_of_edge_zero {T : CubicTensor 4 3 ℝ} (hsym : T.IsSymmetric)
    (hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) (x : Fin 3 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 +
        6 * (T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
          T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
          T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
  rw [homogForm_three_eq T x, homogForm_three_eval hsym,
    hedge 0 1 (by decide), hedge 0 2 (by decide), hedge 1 2 (by decide),
    symm_ijjj hsym 0 1, hedge 1 0 (by decide), symm_ijjj hsym 0 2, hedge 2 0 (by decide),
    symm_ijjj hsym 1 2, hedge 2 1 (by decide)]
  ring

private lemma diagSum_reindex {T : CubicTensor 4 3 ℝ} (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    T.reindex σ ![0, 0, 0, 0] * (x ∘ σ) 0 ^ 4 + T.reindex σ ![1, 1, 1, 1] * (x ∘ σ) 1 ^ 4 +
        T.reindex σ ![2, 2, 2, 2] * (x ∘ σ) 2 ^ 4 =
      T ![0, 0, 0, 0] * x 0 ^ 4 + T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 := by
  rw [reindex_four_apply, reindex_four_apply, reindex_four_apply]
  simpa [Fin.sum_univ_three, ← diag_eq_apply_const T] using
    Equiv.sum_comp σ (fun b ↦ T (fun _ ↦ b) * x b ^ 4)

private lemma homogForm_th3_1_ge {T : CubicTensor 4 3 ℝ} (hsym : T.IsSymmetric)
    (hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0)
    (hdisj :
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∨
      (((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1) ∨
        (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
        (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1)) ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        (T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
        T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
        T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧
        (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)))
    (x : Fin 3 → ℝ) :
    T ![0, 0, 0, 0] * x 0 ^ 4 + T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 ≤
      T.homogForm x := by
  rcases hdisj with
    ⟨ha, hb, hc, hp, hq, hr⟩ | ⟨ha, hb, hc, hpair⟩ | ⟨hcases, hp, hq, hr⟩ |
    ⟨i, j, k, hij, hjk, hik, ha, hb, hc, hp, hq, hr⟩
  · rw [homogForm_of_edge_zero hsym hedge, ha, hb, hc, hp, hq, hr]
    linarith [sq_nonneg (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)]
  · rw [homogForm_of_edge_zero hsym hedge, ha, hb, hc]
    have h01 : 0 ≤ T ![0, 0, 1, 1] := by rcases hpair 0 1 (by decide) with h | h <;> linarith
    have h02 : 0 ≤ T ![0, 0, 2, 2] := by rcases hpair 0 2 (by decide) with h | h <;> linarith
    have h12 : 0 ≤ T ![1, 1, 2, 2] := by rcases hpair 1 2 (by decide) with h | h <;> linarith
    linarith [show 0 ≤ 6 * (T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 +
      T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 + T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) by positivity]
  · rw [homogForm_of_edge_zero hsym hedge, hp, hq, hr]
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rw [ha, hb, hc]; linarith [sq_nonneg (x 0 * x 1 + x 0 * x 2 - x 1 * x 2)]
    · rw [ha, hb, hc]; linarith [sq_nonneg (x 0 * x 1 - x 0 * x 2 + x 1 * x 2)]
    · rw [ha, hb, hc]; linarith [sq_nonneg (-x 0 * x 1 + x 0 * x 2 + x 1 * x 2)]
  · let σ := permFin3 i j k hij hjk hik
    have hy : T.homogForm x = (T.reindex σ).homogForm (x ∘ σ) := by
      rw [homogForm_reindex]; congr 1; funext a; simp
    have hedge' : ∀ u v : Fin 3, u ≠ v → (T.reindex σ) ![u, u, u, v] = 0 := fun u v huv ↦ by
      rw [reindex_four_apply]; exact hedge (σ u) (σ v) (σ.injective.ne huv)
    have r := reindex_four_apply T σ
    rw [hy, homogForm_of_edge_zero (hsym.reindex σ) hedge', diagSum_reindex σ x]
    have hrem : 0 ≤ 6 * ((T.reindex σ) ![1, 1, 2, 2] * (x ∘ σ) 1 ^ 2 * (x ∘ σ) 2 ^ 2) := by
      have : 0 ≤ (T.reindex σ) ![1, 1, 2, 2] := by
        rw [r]; simp only [σ, permFin3_one, permFin3_two]; rcases hr with h | h <;> linarith
      positivity
    rw [show (T.reindex σ) ![0, 1, 1, 2] = 0 by rw [r]; exact hb,
      show (T.reindex σ) ![0, 1, 2, 2] = 0 by rw [r]; exact hc,
      show (T.reindex σ) ![0, 0, 1, 1] = 1 by rw [r]; exact hp,
      show (T.reindex σ) ![0, 0, 2, 2] = 1 by rw [r]; exact hq]
    rcases show (T.reindex σ) ![0, 0, 1, 2] = -1 ∨ (T.reindex σ) ![0, 0, 1, 2] = 1 by
        rw [r]; exact ha with ha1 | ha1
    · rw [ha1]; linarith [sq_nonneg ((x ∘ σ) 0 * (x ∘ σ) 1 - (x ∘ σ) 0 * (x ∘ σ) 2)]
    · rw [ha1]; linarith [sq_nonneg ((x ∘ σ) 0 * (x ∘ σ) 1 + (x ∘ σ) 0 * (x ∘ σ) 2)]

private lemma th3_1_refute {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) (hpd : T.IsPosDef)
    (x₀ x₁ x₂ : ℝ)
    (hlt : x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
      6 * (T ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 + T ![0, 0, 2, 2] * x₀ ^ 2 * x₂ ^ 2 +
        T ![1, 1, 2, 2] * x₁ ^ 2 * x₂ ^ 2) +
      12 * (T ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ + T ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ +
        T ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2) < 0) : False := by
  refine not_isPosDef_of_homogForm_neg (x := ![x₀, x₁, x₂]) ?_ hpd
  simpa [homogForm_of_edge_zero hT.isSymmetric hedge, diag_eq_apply_const T, hT.diag_eq_one]
    using hlt

private lemma add_identity_apply_of_ne {T : CubicTensor 4 3 ℝ} {idx : Fin 4 → Fin 3}
    {j k : Fin 4} (hjk : idx j ≠ idx k) :
    (T + (identity 4 3 : CubicTensor 4 3 ℝ)) idx = T idx := by
  simp only [Pi.add_apply, identity_apply_of_ne hjk, add_zero]

/-! ### Theorems `th3_1` and `cor1` -/

private lemma th3_1_prod_one_zero_pair {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) (hpd : T.IsPosDef)
    (ha : T ![0, 0, 1, 2] = -1 ∨ T ![0, 0, 1, 2] = 1)
    (hb : T ![0, 1, 1, 2] = -1 ∨ T ![0, 1, 1, 2] = 1)
    (hc : T ![0, 1, 2, 2] = -1 ∨ T ![0, 1, 2, 2] = 1)
    (hprod : T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1)
    (hp : T ![0, 0, 1, 1] ≤ 1) (hq : T ![0, 0, 2, 2] ≤ 1) (hr : T ![1, 1, 2, 2] ≤ 1)
    (hzero : T ![0, 0, 1, 1] = 0 ∨ T ![0, 0, 2, 2] = 0 ∨ T ![1, 1, 2, 2] = 0) : False := by
  rcases ha with ha1 | ha1 <;> rcases hb with hb1 | hb1 <;> rcases hc with hc1 | hc1 <;>
    simp only [ha1, hb1, hc1] at hprod <;> try (norm_num at hprod; done)
  all_goals
    rcases hzero with h0 | h0 | h0
    · exact th3_1_refute hT hedge hpd (2 * T ![0, 0, 1, 2]) (2 * T ![0, 1, 1, 2])
        (-T ![0, 1, 2, 2]) (by norm_num [ha1, hb1, hc1, h0]; linarith)
    · exact th3_1_refute hT hedge hpd (2 * T ![0, 0, 1, 2]) (-T ![0, 1, 1, 2])
        (2 * T ![0, 1, 2, 2]) (by norm_num [ha1, hb1, hc1, h0]; linarith)
    · exact th3_1_refute hT hedge hpd (-T ![0, 0, 1, 2]) (2 * T ![0, 1, 1, 2])
        (2 * T ![0, 1, 2, 2]) (by norm_num [ha1, hb1, hc1, h0]; linarith)

/-- Theorem `\label{th3.1}`: positive definiteness criterion for `T ∈ \widehat{\mathcal{E}}_{4,3}`
when `T ![i, i, i, j] = 0` for all `i ≠ j`. -/
theorem th3_1 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) :
    T.IsPosDef ↔
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∨
      (((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1) ∨
        (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
        (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1)) ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        (T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
        T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
        T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧
        (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1)) := by
  constructor
  · intro hpd
    have hpair : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1 := fun i j hij ↦
      by rcases eq3 hT hpd hij with ⟨h0, _, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h0; exact Or.inr h1]
    have hp := hpair 0 1 (by decide); have hq := hpair 0 2 (by decide)
    have hr := hpair 1 2 (by decide)
    have hp_le : T ![0, 0, 1, 1] ≤ 1 := by rcases hp with h | h <;> linarith
    have hq_le : T ![0, 0, 2, 2] ≤ 1 := by rcases hq with h | h <;> linarith
    have hr_le : T ![1, 1, 2, 2] ≤ 1 := by rcases hr with h | h <;> linarith
    have hsum_le : ∀ {u v : ℝ}, (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) → ¬(u = 1 ∧ v = 1) →
        u + v ≤ 1 := fun hu hv h ↦ by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | (norm_num; done) | exact absurd ⟨rfl, rfl⟩ h
    by_cases ha : T ![0, 0, 1, 2] = 0 <;> by_cases hb : T ![0, 1, 1, 2] = 0 <;>
      by_cases hc : T ![0, 1, 2, 2] = 0
    · exact Or.inr (Or.inl ⟨ha, hb, hc, hpair⟩)
    · by_cases hqr : T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1
      · exact Or.inr (Or.inr (Or.inr ⟨2, 0, 1, by decide, by decide, by decide,
          by rw [symm_ijkk hT.isSymmetric]; exact hT.inSetE.eq_neg_one_or_one_of_ne_zero hc,
          by rw [symm4 hT.isSymmetric ![0, 0, 1, 2] ![2, 0, 0, 1]
              (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 2 3)]; exact ha,
          by rw [symm4 hT.isSymmetric ![0, 1, 1, 2] ![2, 0, 1, 1]
              (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 3)]; exact hb,
          by rw [symm_iijj hT.isSymmetric]; exact hqr.1,
          by rw [symm_iijj hT.isSymmetric]; exact hqr.2, hp⟩))
      · exfalso; refine th3_1_refute hT hedge hpd 2 (-2 * T ![0, 1, 2, 2]) 3 ?_
        have := hsum_le hq hr hqr
        rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero hc with h | h <;> rw [ha, hb, h] <;> linarith
    · by_cases hpr : T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1
      · exact Or.inr (Or.inr (Or.inr ⟨1, 0, 2, by decide, by decide, by decide,
          by rw [symm_ijjk hT.isSymmetric]; exact hT.inSetE.eq_neg_one_or_one_of_ne_zero hb,
          by rw [← symm_ijjk hT.isSymmetric 1 0 2]; exact ha,
          by
            rw [symm4 hT.isSymmetric ![0, 1, 2, 2] ![1, 0, 2, 2] (Equiv.swap (0 : Fin 4) 1)]
            exact hc,
          by rw [symm_iijj hT.isSymmetric]; exact hpr.1, hpr.2, hq⟩))
      · exfalso; refine th3_1_refute hT hedge hpd 2 3 (-2 * T ![0, 1, 1, 2]) ?_
        have := hsum_le hp hr hpr
        rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero hb with h | h <;> rw [ha, h, hc] <;> linarith
    · exfalso; refine th3_1_refute hT hedge hpd 1 (-T ![0, 1, 2, 2]) (-T ![0, 1, 1, 2]) ?_
      rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero hb with hb1 | hb1 <;>
        rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero hc with hc1 | hc1 <;> rw [ha, hb1, hc1] <;>
        linarith
    · by_cases hpq : T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1
      · exact Or.inr (Or.inr (Or.inr ⟨0, 1, 2, by decide, by decide, by decide,
          hT.inSetE.eq_neg_one_or_one_of_ne_zero ha, hb, hc, hpq.1, hpq.2, hr⟩))
      · exfalso; refine th3_1_refute hT hedge hpd 3 2 (-2 * T ![0, 0, 1, 2]) ?_
        have := hsum_le hp hq hpq
        rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero ha with h | h <;> rw [h, hb, hc] <;> linarith
    · exfalso; refine th3_1_refute hT hedge hpd (-T ![0, 1, 2, 2]) 1 (-T ![0, 0, 1, 2]) ?_
      rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero ha with ha1 | ha1 <;>
        rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero hc with hc1 | hc1 <;> rw [ha1, hb, hc1] <;>
        linarith
    · exfalso; refine th3_1_refute hT hedge hpd (-T ![0, 1, 1, 2]) (-T ![0, 0, 1, 2]) 1 ?_
      rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero ha with ha1 | ha1 <;>
        rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero hb with hb1 | hb1 <;> rw [ha1, hb1, hc] <;>
        linarith
    · have ha_pm := hT.inSetE.eq_neg_one_or_one_of_ne_zero ha
      have hb_pm := hT.inSetE.eq_neg_one_or_one_of_ne_zero hb
      have hc_pm := hT.inSetE.eq_neg_one_or_one_of_ne_zero hc
      by_cases hprod : T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1
      · by_cases hzero : T ![0, 0, 1, 1] = 0 ∨ T ![0, 0, 2, 2] = 0 ∨ T ![1, 1, 2, 2] = 0
        · exact False.elim (th3_1_prod_one_zero_pair hT hedge hpd ha_pm hb_pm hc_pm hprod
            hp_le hq_le hr_le hzero)
        · push Not at hzero
          have hp1 := hp.resolve_left hzero.1; have hq1 := hq.resolve_left hzero.2.1
          have hr1 := hr.resolve_left hzero.2.2
          rcases ha_pm with ha1 | ha1 <;> rcases hb_pm with hb1 | hb1 <;>
            rcases hc_pm with hc1 | hc1 <;> simp only [ha1, hb1, hc1] at hprod <;> norm_num at hprod
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨ha1, hb1, hc1⟩), hp1, hq1, hr1⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨ha1, hb1, hc1⟩), hp1, hq1, hr1⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨ha1, hb1, hc1⟩, hp1, hq1, hr1⟩))
          · exact Or.inl ⟨ha1, hb1, hc1, hp1, hq1, hr1⟩
      · exfalso
        refine th3_1_refute hT hedge hpd (T ![0, 0, 1, 2]) (T ![0, 1, 1, 2]) (T ![0, 1, 2, 2]) ?_
        rcases ha_pm with ha1 | ha1 <;> rcases hb_pm with hb1 | hb1 <;>
          rcases hc_pm with hc1 | hc1 <;> simp only [ha1, hb1, hc1] at hprod <;>
          first | (exfalso; apply hprod; norm_num; done) | (norm_num [ha1, hb1, hc1]; linarith)
  · intro hdisj
    refine isPosDef_of_pow4_le_homogForm zero_lt_one fun x ↦ ?_
    have hge := homogForm_th3_1_ge hT.isSymmetric hedge hdisj x
    rw [Fin.sum_univ_three]
    simpa [diag_eq_apply_const T, hT.diag_eq_one] using hge

/-- Corollary `\label{cor1}`: positive semidefiniteness criterion for `T ∈ \mathcal{E}_{4,3}`
with zero diagonal `T (fun _ ↦ i) = 0`. -/
theorem cor1 {T : CubicTensor 4 3 ℝ} (hT : InSetE T) (hdiag : ∀ i : Fin 3, T (fun _ ↦ i) = 0) :
    T.IsPosSemidef ↔
      (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0) ∧
      ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
        (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
          ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∨
        (((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1) ∨
          (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
          (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1)) ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
        (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
          (T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
          T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
          T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧
          (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1))) := by
  constructor
  · intro hpsd
    have hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 0 := fun i j _ ↦
      (lem2_6 hT.isSymmetric hpsd (hdiag i)).1
    let T₁ : CubicTensor 4 3 ℝ := T + (identity 4 3 : CubicTensor 4 3 ℝ)
    have hT₁_diag : ∀ i : Fin 3, T₁ (fun _ ↦ i) = 1 := fun i ↦ by simp [T₁, hdiag i]
    have hT₁_mem : ∀ idx : Fin 4 → Fin 3, T₁ idx = -1 ∨ T₁ idx = 0 ∨ T₁ idx = 1 := fun idx ↦ by
      by_cases hc : ∀ a : Fin 4, idx a = idx 0
      · rw [show idx = fun _ ↦ idx 0 from funext hc, hT₁_diag]; exact Or.inr (Or.inr rfl)
      · obtain ⟨a, ha⟩ := not_forall.mp hc
        rw [show T₁ idx = T idx from add_identity_apply_of_ne ha]; exact hT.entry_mem idx
    have hT₁ : InHatSetE T₁ := (inHatSetE_iff T₁).mpr
      ⟨(inSetE_iff T₁).mpr ⟨isSymmetric_add hT.isSymmetric (isDiagonal_identity 4 3).isSymmetric,
        hT₁_mem⟩, hT₁_diag⟩
    have hT₁_pd : T₁.IsPosDef := isPosDef_of_pow4_le_homogForm zero_lt_one fun x ↦ by
      have hform : T₁.homogForm x = T.homogForm x + (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) := by
        simp [T₁, homogForm_add, identity_def, homogForm_diagonal (by decide : 0 < 4),
          Fin.sum_univ_three]
      rw [Fin.sum_univ_three]
      linarith [hpsd x]
    have h1 := (th3_1 hT₁ fun i j hij ↦ by
      rw [show T₁ ![i, i, i, j] = T ![i, i, i, j] from
        add_identity_apply_of_ne (j := 0) (k := 3) hij]; exact hedge i j hij).mp hT₁_pd
    have rne : ∀ {a b c d : Fin 3} (j k : Fin 4), ![a, b, c, d] j ≠ ![a, b, c, d] k →
        T₁ ![a, b, c, d] = T ![a, b, c, d] := fun _ _ h ↦ add_identity_apply_of_ne h
    refine ⟨hedge, ?_⟩
    rcases h1 with h | ⟨h0, h1', h2, h3⟩ | h | ⟨i, j, k, hij, hjk, hik, ha, hb, hc, hp, hq, hr⟩
    · rw [rne 0 2 (by decide), rne 0 1 (by decide), rne 0 1 (by decide), rne 0 2 (by decide),
        rne 0 2 (by decide), rne 0 2 (by decide)] at h
      exact Or.inl h
    · refine Or.inr (Or.inl ⟨by rwa [← rne 0 2 (by decide)], by rwa [← rne 0 1 (by decide)],
        by rwa [← rne 0 1 (by decide)], fun i j hij ↦ by simpa [rne 0 2 hij] using h3 i j hij⟩)
    · rw [rne 0 2 (by decide), rne 0 1 (by decide), rne 0 1 (by decide), rne 0 2 (by decide),
        rne 0 2 (by decide), rne 0 2 (by decide)] at h
      exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, k, hij, hjk, hik, by rwa [← rne 0 2 hij],
        by rwa [← rne 0 1 hij], by rwa [← rne 0 1 hij], by rwa [← rne 0 2 hij],
        by rwa [← rne 0 2 hik], by rwa [← rne 0 2 hjk]⟩))
  · rintro ⟨hedge, hdisj⟩ x
    have hge := homogForm_th3_1_ge hT.isSymmetric hedge hdisj x
    simpa [diag_eq_apply_const T, hdiag] using hge

/-! ### Shared normalization helpers for `th3_3` and `th3_5` -/

private def stdForm (e01 e10 e02 e20 e12 e21 a b c x₀ x₁ x₂ : ℝ) : ℝ :=
  x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
    4 * e01 * x₀ ^ 3 * x₁ + 4 * e02 * x₀ ^ 3 * x₂ +
    4 * e10 * x₀ * x₁ ^ 3 + 4 * e12 * x₁ ^ 3 * x₂ +
    4 * e20 * x₀ * x₂ ^ 3 + 4 * e21 * x₁ * x₂ ^ 3 +
    6 * x₀ ^ 2 * x₁ ^ 2 + 6 * x₀ ^ 2 * x₂ ^ 2 + 6 * x₁ ^ 2 * x₂ ^ 2 +
    12 * a * x₀ ^ 2 * x₁ * x₂ + 12 * b * x₀ * x₁ ^ 2 * x₂ + 12 * c * x₀ * x₁ * x₂ ^ 2

private lemma rsf4 (T : CubicTensor 4 3 ℝ) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (a b c d : Fin 3) :
    ((T.reindex σ).signFlip s) ![a, b, c, d] =
      T ![σ a, σ b, σ c, σ d] * (s a * s b * s c * s d) := by
  rw [signFlip_four_apply, reindex_four_apply]

private lemma homogForm_rsf_eq {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (hs : IsSignVec s)
    (e01 e10 e02 e20 e12 e21 : ℝ)
    (h01 : T ![σ 0, σ 0, σ 0, σ 1] * (s 0 ^ 3 * s 1) = e01)
    (h10 : T ![σ 0, σ 1, σ 1, σ 1] * (s 0 * s 1 ^ 3) = e10)
    (h02 : T ![σ 0, σ 0, σ 0, σ 2] * (s 0 ^ 3 * s 2) = e02)
    (h20 : T ![σ 0, σ 2, σ 2, σ 2] * (s 0 * s 2 ^ 3) = e20)
    (h12 : T ![σ 1, σ 1, σ 1, σ 2] * (s 1 ^ 3 * s 2) = e12)
    (h21 : T ![σ 1, σ 2, σ 2, σ 2] * (s 1 * s 2 ^ 3) = e21)
    (hp : T ![σ 0, σ 0, σ 1, σ 1] = 1) (hq : T ![σ 0, σ 0, σ 2, σ 2] = 1)
    (hr : T ![σ 1, σ 1, σ 2, σ 2] = 1) (x₀ x₁ x₂ : ℝ) :
    ((T.reindex σ).signFlip s).homogForm ![x₀, x₁, x₂] =
      stdForm e01 e10 e02 e20 e12 e21
        (((T.reindex σ).signFlip s) ![0, 0, 1, 2])
        (((T.reindex σ).signFlip s) ![0, 1, 1, 2])
        (((T.reindex σ).signFlip s) ![0, 1, 2, 2]) x₀ x₁ x₂ := by
  have hU := hT.reindex_signFlip σ hs
  rw [homogForm_three_eval hU.isSymmetric,
    diag_eq_apply_const ((T.reindex σ).signFlip s) 0,
    diag_eq_apply_const ((T.reindex σ).signFlip s) 1,
    diag_eq_apply_const ((T.reindex σ).signFlip s) 2,
    hU.diag_eq_one 0, hU.diag_eq_one 1, hU.diag_eq_one 2,
    rsf4 T σ s 0 0 0 1, rsf4 T σ s 0 1 1 1, rsf4 T σ s 0 0 0 2, rsf4 T σ s 0 2 2 2,
    rsf4 T σ s 1 1 1 2, rsf4 T σ s 1 2 2 2, rsf4 T σ s 0 0 1 1, rsf4 T σ s 0 0 2 2,
    rsf4 T σ s 1 1 2 2, hp, hq, hr]
  have hsq := hs.sq_eq_one
  have p3 : ∀ a b : ℝ, a * a * a * b = a ^ 3 * b := fun _ _ ↦ by ring
  have p13 : ∀ a b : ℝ, a * b * b * b = a * b ^ 3 := fun _ _ ↦ by ring
  have p22 : ∀ a b : ℝ, 1 * (a * a * b * b) = a ^ 2 * b ^ 2 := fun _ _ ↦ by ring
  rw [p3, h01, p13, h10, p3, h02, p13, h20, p3, h12, p13, h21,
    p22, hsq 0, hsq 1, p22, hsq 0, hsq 2, p22, hsq 1, hsq 2]
  simp only [stdForm]; ring

private lemma exists_neg_th3_3_allNeg {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (hform : ∀ x₀ x₁ x₂ : ℝ, U.homogForm ![x₀, x₁, x₂] =
      stdForm (-1) (-1) (-1) (-1) (-1) (-1)
        (U ![0, 0, 1, 2]) (U ![0, 1, 1, 2]) (U ![0, 1, 2, 2]) x₀ x₁ x₂) :
    ∃ x : Fin 3 → ℝ, U.homogForm x < 0 := by
  obtain ⟨_, ha_le⟩ := entry_bounds_of_inHatSetE hU ![0, 0, 1, 2]
  obtain ⟨_, hb_le⟩ := entry_bounds_of_inHatSetE hU ![0, 1, 1, 2]
  rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc
  · exact ⟨![1, 1, 2], by rw [hform, hc]; simp only [stdForm]; linarith⟩
  · by_cases hab : U ![0, 0, 1, 2] ≤ 0 ∧ U ![0, 1, 1, 2] ≤ 0
    · exact ⟨![1, 1, 2], by rw [hform, hc]; simp only [stdForm]; linarith [hab.1, hab.2]⟩
    · rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
        rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb <;>
        try exact absurd ⟨by linarith, by linarith⟩ hab
      · exact ⟨![-1, 2, 2], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![-1, 4, 3], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![2, -1, 2], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![4, -1, 3], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![2, 2, -1], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
  · by_cases hsum : U ![0, 0, 1, 2] + U ![0, 1, 1, 2] ≤ 0
    · exact ⟨![4, 4, 1], by rw [hform, hc]; simp only [stdForm]; linarith⟩
    · by_cases ha1 : U ![0, 0, 1, 2] = 1
      · exact ⟨![2, -1, 2], by rw [hform, ha1, hc]; simp only [stdForm]; linarith⟩
      · have hb1 : U ![0, 1, 1, 2] = 1 := by
          rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
            rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb <;> simp_all
        exact ⟨![-1, 2, 2], by rw [hform, hb1, hc]; simp only [stdForm]; linarith⟩

private lemma th3_3_all_one_of_pos_edges {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (hU_psd : U.IsPosSemidef)
    (hform : ∀ x₀ x₁ x₂ : ℝ, U.homogForm ![x₀, x₁, x₂] =
      stdForm 1 1 1 1 1 1
        (U ![0, 0, 1, 2]) (U ![0, 1, 1, 2]) (U ![0, 1, 2, 2]) x₀ x₁ x₂) :
    U ![0, 0, 1, 2] = 1 ∧ U ![0, 1, 1, 2] = 1 ∧ U ![0, 1, 2, 2] = 1 := by
  have min3 : ∀ u v w : ℝ, (u ≤ v ∧ u ≤ w) ∨ (v ≤ u ∧ v ≤ w) ∨ (w ≤ u ∧ w ≤ v) := fun u v w ↦ by
    rcases le_total u v with _ | _ <;> rcases le_total u w with _ | _ <;>
      rcases le_total v w with _ | _ <;> first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  by_contra hne
  have ha_le := (entry_bounds_of_inHatSetE hU ![0, 0, 1, 2]).2
  have hb_le := (entry_bounds_of_inHatSetE hU ![0, 1, 1, 2]).2
  have hc_le := (entry_bounds_of_inHatSetE hU ![0, 1, 2, 2]).2
  rcases min3 (U ![0, 0, 1, 2]) (U ![0, 1, 1, 2]) (U ![0, 1, 2, 2]) with
    ⟨hab, hac⟩ | ⟨hba, hbc⟩ | ⟨hca, hcb⟩
  · have ha0 : U ![0, 0, 1, 2] ≤ 0 := by
      rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
        [linarith; linarith; exact absurd ⟨ha, by linarith, by linarith⟩ hne]
    have hneg := hU_psd ![-3, 1, 1]; rw [hform] at hneg; simp only [stdForm] at hneg; linarith
  · have hb0 : U ![0, 1, 1, 2] ≤ 0 := by
      rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb <;>
        [linarith; linarith; exact absurd ⟨by linarith, hb, by linarith⟩ hne]
    have hneg := hU_psd ![1, -3, 1]; rw [hform] at hneg; simp only [stdForm] at hneg; linarith
  · have hc0 : U ![0, 1, 2, 2] ≤ 0 := by
      rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc <;>
        [linarith; linarith; exact absurd ⟨by linarith, by linarith, hc⟩ hne]
    have hneg := hU_psd ![1, 1, -3]; rw [hform] at hneg; simp only [stdForm] at hneg; linarith

/-! ### Theorem `th3_3`: all edge products `+1` -/

private lemma th3_3_stdForm {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (h0111 : T ![0, 1, 1, 1] = T ![0, 0, 0, 1]) (h0222 : T ![0, 2, 2, 2] = T ![0, 0, 0, 2])
    (h1222 : T ![1, 2, 2, 2] = T ![1, 1, 1, 2])
    (ha_sq : T ![0, 0, 0, 1] ^ 2 = 1) (hc_sq : T ![0, 0, 0, 2] ^ 2 = 1)
    (hp : T ![0, 0, 1, 1] = 1) (hq : T ![0, 0, 2, 2] = 1) (hr : T ![1, 1, 2, 2] = 1)
    {ε : ℝ} (hε : ε = -1 ∨ ε = 1)
    (hσ : T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2] = ε)
    {s : Fin 3 → ℝ} (hs : IsSignVec s) (hs0 : s 0 = ε)
    (hs1 : s 1 = T ![0, 0, 0, 1]) (hs2 : s 2 = T ![0, 0, 0, 2]) (x₀ x₁ x₂ : ℝ) :
    ((T.reindex (Equiv.refl _)).signFlip s).homogForm ![x₀, x₁, x₂] =
      stdForm ε ε ε ε ε ε
        (((T.reindex (Equiv.refl _)).signFlip s) ![0, 0, 1, 2])
        (((T.reindex (Equiv.refl _)).signFlip s) ![0, 1, 1, 2])
        (((T.reindex (Equiv.refl _)).signFlip s) ![0, 1, 2, 2]) x₀ x₁ x₂ := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine homogForm_rsf_eq hT (Equiv.refl _) s hs ε ε ε ε ε ε ?_ ?_ ?_ ?_ ?_ ?_ hp hq hr x₀ x₁ x₂
  · simp [hs0, hs1]; linear_combination ε * T ![0, 0, 0, 1] ^ 2 * hε_sq + ε * ha_sq
  · simp [hs0, hs1, h0111]; linear_combination ε * (T ![0, 0, 0, 1] ^ 2 + 1) * ha_sq
  · simp [hs0, hs2]; linear_combination ε * T ![0, 0, 0, 2] ^ 2 * hε_sq + ε * hc_sq
  · simp [hs0, hs2, h0222]; linear_combination ε * (T ![0, 0, 0, 2] ^ 2 + 1) * hc_sq
  · simp [hs1, hs2]; linear_combination T ![0, 0, 0, 1] ^ 2 * hσ + ε * ha_sq
  · simp [hs1, hs2, h1222]; linear_combination T ![0, 0, 0, 2] ^ 2 * hσ + ε * hc_sq

private lemma th3_3_perm_concl {T : CubicTensor 4 3 ℝ} (hsym : T.IsSymmetric)
    (h0111 : T ![0, 1, 1, 1] = T ![0, 0, 0, 1]) (h0222 : T ![0, 2, 2, 2] = T ![0, 0, 0, 2])
    (h1222 : T ![1, 2, 2, 2] = T ![1, 1, 1, 2])
    (hsym_edge : ∀ i j : Fin 3, i ≠ j → T ![j, j, j, i] = T ![i, i, i, j])
    (hpair : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (hσ : T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2] = 1)
    (ha_t : T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2] = 1)
    (hb_t : T ![0, 1, 1, 2] * T ![0, 0, 0, 1] * T ![1, 1, 1, 2] = 1)
    (hc_t : T ![0, 1, 2, 2] * T ![0, 0, 0, 2] * T ![1, 1, 1, 2] = 1) :
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      T ![i, i, i, j] * T ![j, j, j, k] * T ![i, k, k, k] = 1 ∧
      T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
      T ![i, i, j, j] = 1 := by
  have h100 := hsym_edge 0 1 (by decide); have h200 := hsym_edge 0 2 (by decide)
  have h211 := hsym_edge 1 2 (by decide)
  have f0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have f1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have f2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  intro i j k hij hjk hik
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals dsimp only; simp only [f0, f1, f2]
  · exact ⟨by rw [h0222]; exact hσ, ha_t, hpair 0 1 (by decide)⟩
  · exact ⟨by rw [h211, h0111]; linear_combination hσ,
      by rw [symm_iijk hsym 0 1 2, mul_right_comm]; exact ha_t, hpair 0 2 (by decide)⟩
  · exact ⟨by rw [h100, h1222]; linear_combination hσ,
      by rw [symm_ijjk hsym 0 1 2, h100]; exact hb_t, hpair 1 0 (by decide)⟩
  · exact ⟨by rw [h200, symm_ijjj hsym 1 0]; linear_combination hσ,
      by rw [symm_iijk hsym 1 0 2, symm_ijjk hsym 0 1 2, h100, mul_right_comm]; exact hb_t,
      hpair 1 2 (by decide)⟩
  · exact ⟨by rw [h200, symm_ijjj hsym 2 1]; linear_combination hσ,
      by rw [symm_ijkk hsym 0 1 2, h200, h211]; exact hc_t, hpair 2 0 (by decide)⟩
  · exact ⟨by rw [h211, h100, symm_ijjj hsym 2 0]; linear_combination hσ,
      by rw [symm_iijk hsym 2 0 1, symm_ijkk hsym 0 1 2, h200, h211, mul_right_comm]; exact hc_t,
      hpair 2 1 (by decide)⟩

/-- Theorem `\label{th3.3}`: positive semidefiniteness criterion for
`T ∈ \widehat{\mathcal{E}}_{4,3}` when `T ![i, i, i, j] * T ![i, j, j, j] = 1` for all
`i ≠ j`. -/
theorem th3_3 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] * T ![i, j, j, j] = 1) :
    T.IsPosSemidef ↔
      ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        T ![i, i, i, j] * T ![j, j, j, k] * T ![i, k, k, k] = 1 ∧
        T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
        T ![i, i, j, j] = 1 := by
  have heq : ∀ i j : Fin 3, i ≠ j →
      T ![i, j, j, j] = T ![i, i, i, j] ∧ (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) :=
    fun i j hij ↦ let ⟨h1, h2⟩ := eq_of_mul_eq_one_inHatSetE hT (hedge i j hij); ⟨h1.symm, h2⟩
  have hsym_edge : ∀ i j : Fin 3, i ≠ j → T ![j, j, j, i] = T ![i, i, i, j] := fun i j hij ↦ by
    rw [← symm_ijjj hT.isSymmetric i j]; exact (heq i j hij).1
  obtain ⟨h0111, hs01⟩ := heq 0 1 (by decide)
  obtain ⟨h0222, hs02⟩ := heq 0 2 (by decide)
  obtain ⟨h1222, hs12⟩ := heq 1 2 (by decide)
  have ha_sq : T ![0, 0, 0, 1] ^ 2 = 1 := by rcases hs01 with h | h <;> norm_num [h]
  have hc_sq : T ![0, 0, 0, 2] ^ 2 = 1 := by rcases hs02 with h | h <;> norm_num [h]
  constructor
  · intro hpsd
    have hpair : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1 := fun i j hij ↦
      (eq2 hT hpsd).resolve_left fun h ↦ by
        rcases (heq i j hij).2 with e | e <;> linarith [h.2.1]
    have hp := hpair 0 1 (by decide); have hq := hpair 0 2 (by decide)
    have hr := hpair 1 2 (by decide)
    let σ := T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2]
    have hσ : σ = -1 ∨ σ = 1 := by
      rcases hs01 with h1 | h1 <;> rcases hs12 with h2 | h2 <;> rcases hs02 with h3 | h3 <;>
        simp [σ, h1, h2, h3]
    rcases hσ with hσ_neg | hσ_pos
    · exfalso
      let s : Fin 3 → ℝ := ![-1, T ![0, 0, 0, 1], T ![0, 0, 0, 2]]
      have hs := isSignVec_vec3 (Or.inl rfl) hs01 hs02
      obtain ⟨x, hx⟩ := exists_neg_th3_3_allNeg (hT.reindex_signFlip (Equiv.refl _) hs)
        (th3_3_stdForm hT h0111 h0222 h1222 ha_sq hc_sq hp hq hr (Or.inl rfl) hσ_neg hs
          rfl rfl rfl)
      exact not_isPosSemidef_of_signFlip_reindex (Equiv.refl _) s hx hpsd
    · let s : Fin 3 → ℝ := ![1, T ![0, 0, 0, 1], T ![0, 0, 0, 2]]
      have hs := isSignVec_vec3 (Or.inr rfl) hs01 hs02
      obtain ⟨ha1, hb1, hc1⟩ := th3_3_all_one_of_pos_edges (hT.reindex_signFlip (Equiv.refl _) hs)
        ((isPosSemidef_signFlip_iff_of_isSignVec _ hs).mpr
          ((isPosSemidef_reindex_iff T (Equiv.refl _)).mpr hpsd))
        (th3_3_stdForm hT h0111 h0222 h1222 ha_sq hc_sq hp hq hr (Or.inr rfl) hσ_pos hs
          rfl rfl rfl)
      rw [rsf4] at ha1 hb1 hc1
      change T ![0, 0, 1, 2] * (1 * 1 * T ![0, 0, 0, 1] * T ![0, 0, 0, 2]) = 1 at ha1
      change T ![0, 1, 1, 2] * (1 * T ![0, 0, 0, 1] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2]) = 1 at hb1
      change T ![0, 1, 2, 2] * (1 * T ![0, 0, 0, 1] * T ![0, 0, 0, 2] * T ![0, 0, 0, 2]) = 1 at hc1
      have hts : T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2] = 1 ∧
          T ![0, 1, 1, 2] * T ![0, 0, 0, 1] * T ![1, 1, 1, 2] = 1 ∧
          T ![0, 1, 2, 2] * T ![0, 0, 0, 2] * T ![1, 1, 1, 2] = 1 := by
        rcases hs01 with h1 | h1 <;> rcases hs12 with h2 | h2 <;> rcases hs02 with h3 | h3 <;>
          simp only [σ, h1, h2, h3] at hσ_pos ha1 hb1 hc1 ⊢ <;>
          first | (norm_num at hσ_pos; done) | exact ⟨by linarith, by linarith, by linarith⟩
      exact th3_3_perm_concl hT.isSymmetric h0111 h0222 h1222 hsym_edge hpair hσ_pos
        hts.1 hts.2.1 hts.2.2
  · intro hrhs x
    obtain ⟨hprod, ha0, hp⟩ := hrhs 0 1 2 (by decide) (by decide) (by decide)
    have hq := (hrhs 0 2 1 (by decide) (by decide) (by decide)).2.2
    have hr := (hrhs 1 2 0 (by decide) (by decide) (by decide)).2.2
    have hb1 := (hrhs 1 0 2 (by decide) (by decide) (by decide)).2.1
    have hc1 := (hrhs 2 0 1 (by decide) (by decide) (by decide)).2.1
    have hsym := hT.isSymmetric
    have hs_prod : T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2] = 1 := by
      rwa [h0222] at hprod
    rw [symm_ijjk hsym, hsym_edge 0 1 (by decide)] at hb1
    rw [symm_ijkk hsym, hsym_edge 0 2 (by decide), hsym_edge 1 2 (by decide)] at hc1
    have hvals : T ![0, 1, 1, 2] = T ![0, 0, 0, 2] ∧ T ![0, 1, 2, 2] = T ![0, 0, 0, 1] ∧
        T ![0, 0, 1, 2] = T ![0, 0, 0, 1] * T ![0, 0, 0, 2] ∧
        T ![1, 1, 1, 2] = T ![0, 0, 0, 1] * T ![0, 0, 0, 2] := by
      rcases hs01 with h1 | h1 <;> rcases hs12 with h2 | h2 <;> rcases hs02 with h3 | h3 <;>
        simp only [h1, h2, h3] at hs_prod ha0 hb1 hc1 ⊢ <;>
        first
        | (norm_num at hs_prod; done)
        | exact ⟨by linarith, by linarith, by linarith, by norm_num⟩
    have hform : T.homogForm x = (x 0 + T ![0, 0, 0, 1] * x 1 + T ![0, 0, 0, 2] * x 2) ^ 4 := by
      rw [homogForm_three_eq T x, homogForm_three_eval hsym,
        diag_eq_apply_const T 0, diag_eq_apply_const T 1, diag_eq_apply_const T 2,
        hT.diag_eq_one 0, hT.diag_eq_one 1, hT.diag_eq_one 2,
        hp, hq, hr, h0111, h0222, h1222, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
      rcases hs01 with h1 | h1 <;> rcases hs02 with h3 | h3 <;> simp only [h1, h3] <;> ring
    rw [hform]; exact (by decide : Even 4).pow_nonneg _

/-! ### Theorem `th3_5`: two negative and one positive edge product -/

private lemma exists_neg_th3_5_case_i {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (hform : ∀ x₀ x₁ x₂ : ℝ, U.homogForm ![x₀, x₁, x₂] =
      stdForm (-1) 1 1 1 1 (-1)
        (U ![0, 0, 1, 2]) (U ![0, 1, 1, 2]) (U ![0, 1, 2, 2]) x₀ x₁ x₂)
    (hnot : ¬ (U ![0, 0, 1, 2] = -1 ∧ (U ![0, 1, 1, 2] = 0 ∨ U ![0, 1, 1, 2] = 1) ∧
      U ![0, 1, 2, 2] = -1)) :
    ∃ x : Fin 3 → ℝ, U.homogForm x < 0 := by
  obtain ⟨_, ha_le⟩ := entry_bounds_of_inHatSetE hU ![0, 0, 1, 2]
  obtain ⟨_, hc_le⟩ := entry_bounds_of_inHatSetE hU ![0, 1, 2, 2]
  rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb
  · exact ⟨![1, -4, 1], by rw [hform, hb]; simp only [stdForm]; linarith⟩
  · by_cases hsum : 0 ≤ U ![0, 0, 1, 2] + U ![0, 1, 2, 2]
    · exact ⟨![1, -4, 1], by rw [hform, hb]; simp only [stdForm]; linarith⟩
    · rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
        rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc <;> try (exfalso; linarith)
      · exact absurd ⟨ha, Or.inl hb, hc⟩ hnot
      · exact ⟨![-5, 1, 3], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![3, 1, -5], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
  · rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc
    · rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha
      · exact absurd ⟨ha, Or.inr hb, hc⟩ hnot
      · exact ⟨![3, 1, -5], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![2, 1, -1], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
    · by_cases ha1 : U ![0, 0, 1, 2] = 1
      · exact ⟨![2, 1, -1], by rw [hform, ha1, hb, hc]; simp only [stdForm]; norm_num⟩
      · have ha0 : U ![0, 0, 1, 2] ≤ 0 := by
          rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
            [linarith; linarith; exact absurd ha ha1]
        exact ⟨![-1, 1, 2], by rw [hform, hb, hc]; simp only [stdForm]; linarith⟩
    · exact ⟨![-1, 1, 2], by rw [hform, hb, hc]; simp only [stdForm]; linarith⟩

private lemma exists_neg_th3_5_case_ii {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (hform : ∀ x₀ x₁ x₂ : ℝ, U.homogForm ![x₀, x₁, x₂] =
      stdForm 1 (-1) 1 1 1 (-1)
        (U ![0, 0, 1, 2]) (U ![0, 1, 1, 2]) (U ![0, 1, 2, 2]) x₀ x₁ x₂) :
    ∃ x : Fin 3 → ℝ, U.homogForm x < 0 := by
  by_cases h1 : 3 * U ![0, 0, 1, 2] - U ![0, 1, 1, 2] - 3 * U ![0, 1, 2, 2] ≤ 0
  · exact ⟨![-3, 1, 3], by rw [hform]; simp only [stdForm]; linarith⟩
  · by_cases h2 : 1 ≤ U ![0, 0, 1, 2] - U ![0, 1, 2, 2] ∧ 0 ≤ U ![0, 1, 1, 2]
    · exact ⟨![3, 1, -3], by rw [hform]; simp only [stdForm]; linarith [h2.1, h2.2]⟩
    · rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
        rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb <;>
        rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc <;>
        simp only [ha, hb, hc] at h1 h2 <;>
        try (first | (exfalso; apply h1; norm_num; done) |
          (exfalso; apply h2; constructor <;> norm_num; done))
      · exact ⟨![1, 1, 1], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![3, 5, 5], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![-6, 1, 3], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![3, 1, -3], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![5, -5, 3], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩
      · exact ⟨![1, -1, 1], by rw [hform, ha, hb, hc]; simp only [stdForm]; norm_num⟩

/-- Theorem `\label{th3.5}`: positive semidefiniteness criterion for
`T ∈ \widehat{\mathcal{E}}_{4,3}` when `-(T ![i, i, i, j] * T ![i, j, j, j]) = 1`,
`-(T ![j, j, j, k] * T ![j, k, k, k]) = 1`, and `T ![i, i, i, k] * T ![i, k, k, k] = 1`. -/
theorem th3_5 {T : CubicTensor 4 3 ℝ} (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hT : InHatSetE T)
    (hedge : -(T ![i, i, i, j] * T ![i, j, j, j]) = 1 ∧
      -(T ![j, j, j, k] * T ![j, k, k, k]) = 1 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 1) :
    T.IsPosSemidef ↔
      T ![i, i, j, k] * T ![j, k, k, k] = 1 ∧
      T ![i, j, k, k] * T ![i, i, i, j] = 1 ∧
      T ![i, i, i, k] * T ![j, k, k, k] * T ![i, i, i, j] = 1 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      (T ![i, j, j, k] * T ![i, i, i, k] = 0 ∨ T ![i, j, j, k] * T ![i, i, i, k] = 1) := by
  let σ := permFin3 i j k hij hjk hik
  obtain ⟨h10, hs_ij⟩ := eq_neg_of_neg_mul_eq_one_inHatSetE hT hedge.1
  obtain ⟨hjk_neg, hs_jk_l⟩ := eq_neg_of_neg_mul_eq_one_inHatSetE hT hedge.2.1
  obtain ⟨hik_eq, hs_ik⟩ := eq_of_mul_eq_one_inHatSetE hT hedge.2.2
  have hs_jk : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1 := by
    rcases hs_jk_l with h | h <;> rw [h] at hjk_neg <;>
      [exact Or.inr (by linarith); exact Or.inl (by linarith)]
  have ha_sq : T ![i, i, i, j] ^ 2 = 1 := by rcases hs_ij with h | h <;> norm_num [h]
  have hb_sq : T ![j, k, k, k] ^ 2 = 1 := by rcases hs_jk with h | h <;> norm_num [h]
  have hc_sq : T ![i, i, i, k] ^ 2 = 1 := by rcases hs_ik with h | h <;> norm_num [h]
  have hjjjk : T ![j, j, j, k] = -T ![j, k, k, k] := by linarith
  have hσ0 : σ 0 = i := rfl; have hσ1 : σ 1 = j := rfl; have hσ2 : σ 2 = k := rfl
  constructor
  · intro hpsd
    have hpij : T ![i, i, j, j] = 1 :=
      (eq2 hT hpsd).resolve_left fun h ↦ by rcases hs_ij with e | e <;> linarith [h.2.1]
    have hpjk : T ![j, j, k, k] = 1 :=
      (eq2 hT hpsd).resolve_left fun h ↦ by rcases hs_jk_l with e | e <;> linarith [h.2.1]
    have hpik : T ![i, i, k, k] = 1 :=
      (eq2 hT hpsd).resolve_left fun h ↦ by rcases hs_ik with e | e <;> linarith [h.2.1]
    obtain ⟨hp01, hp12, hp02⟩ :=
      (diagPairs_perm_iff hT.isSymmetric hij hjk hik).mp ⟨hpij, hpjk, hpik⟩
    have hprod_pm : T ![i, i, i, k] * T ![j, k, k, k] * T ![i, i, i, j] = -1 ∨
        T ![i, i, i, k] * T ![j, k, k, k] * T ![i, i, i, j] = 1 := by
      rcases hs_ik with h1 | h1 <;> rcases hs_jk with h2 | h2 <;> rcases hs_ij with h3 | h3 <;>
        simp [h1, h2, h3]
    rcases hprod_pm with hP_neg | hP_pos
    · exfalso
      let s : Fin 3 → ℝ := ![1, T ![i, i, i, j], T ![i, i, i, k]]
      have hs : IsSignVec s := isSignVec_vec3 (Or.inr rfl) hs_ij hs_ik
      obtain ⟨x, hx⟩ := exists_neg_th3_5_case_ii (hT.reindex_signFlip σ hs)
        (homogForm_rsf_eq hT σ s hs 1 (-1) 1 1 1 (-1)
          (by simp [σ, s]; linear_combination ha_sq)
          (by simp [σ, s, h10]; linear_combination (T ![i, i, i, j] ^ 2 + 1) * ha_sq)
          (by simp [σ, s]; linear_combination hc_sq)
          (by simp [σ, s, ← hik_eq]; linear_combination (T ![i, i, i, k] ^ 2 + 1) * hc_sq)
          (by simp [σ, s, hjjjk]; linear_combination -T ![i, i, i, j] ^ 2 * hP_neg + ha_sq)
          (by simp [σ, s]; linear_combination T ![i, i, i, k] ^ 2 * hP_neg - hc_sq)
          hpij hpik hpjk)
      exact not_isPosSemidef_of_signFlip_reindex σ s hx hpsd
    · let s : Fin 3 → ℝ := ![1, -T ![i, i, i, j], T ![i, i, i, k]]
      have hs : IsSignVec s :=
        isSignVec_vec3 (Or.inr rfl) (by rcases hs_ij with h | h <;> simp [h]) hs_ik
      have hU_form := homogForm_rsf_eq hT σ s hs (-1) 1 1 1 1 (-1)
        (by simp [σ, s]; linear_combination ha_sq)
        (by simp [σ, s, h10]; linear_combination (T ![i, i, i, j] ^ 2 + 1) * ha_sq)
        (by simp [σ, s]; linear_combination hc_sq)
        (by simp [σ, s, ← hik_eq]; linear_combination (T ![i, i, i, k] ^ 2 + 1) * hc_sq)
        (by simp [σ, s, hjjjk]; linear_combination T ![i, i, i, j] ^ 2 * hP_pos + ha_sq)
        (by simp [σ, s]; linear_combination T ![i, i, i, k] ^ 2 * hP_pos + hc_sq)
        hpij hpik hpjk
      have hkeep : ((T.reindex σ).signFlip s) ![0, 0, 1, 2] = -1 ∧
          (((T.reindex σ).signFlip s) ![0, 1, 1, 2] = 0 ∨
            ((T.reindex σ).signFlip s) ![0, 1, 1, 2] = 1) ∧
          ((T.reindex σ).signFlip s) ![0, 1, 2, 2] = -1 := by
        by_contra hnot
        obtain ⟨x, hx⟩ := exists_neg_th3_5_case_i (hT.reindex_signFlip σ hs) hU_form hnot
        exact not_isPosSemidef_of_signFlip_reindex σ s hx hpsd
      have hb_eq : T ![j, k, k, k] = T ![i, i, i, j] * T ![i, i, i, k] := by
        linear_combination -T ![j, k, k, k] * hP_pos + T ![i, i, i, j] * T ![i, i, i, k] * hb_sq
      have hs0 : s 0 = 1 := rfl; have hs1 : s 1 = -T ![i, i, i, j] := rfl
      have hs2 : s 2 = T ![i, i, i, k] := rfl
      have h_a : T ![i, i, j, k] * T ![j, k, k, k] = 1 := by
        have ha := hkeep.1; rw [rsf4, hσ0, hσ1, hσ2, hs0, hs1, hs2] at ha
        linear_combination -ha + T ![i, i, j, k] * hb_eq
      have h_c : T ![i, j, k, k] * T ![i, i, i, j] = 1 := by
        have hc := hkeep.2.2; rw [rsf4, hσ0, hσ1, hσ2, hs0, hs1, hs2] at hc
        linear_combination -hc - T ![i, j, k, k] * T ![i, i, i, j] * hc_sq
      have h_b : T ![i, j, j, k] * T ![i, i, i, k] = 0 ∨
          T ![i, j, j, k] * T ![i, i, i, k] = 1 := by
        have hb := hkeep.2.1; rw [rsf4, hσ0, hσ1, hσ2, hs0, hs1, hs2] at hb
        rcases hb with hb0 | hb1
        · exact Or.inl (by linear_combination hb0 - T ![i, j, j, k] * T ![i, i, i, k] * ha_sq)
        · exact Or.inr (by linear_combination hb1 - T ![i, j, j, k] * T ![i, i, i, k] * ha_sq)
      exact ⟨h_a, h_c, hP_pos, hp01, hp12, hp02, h_b⟩
  · rintro ⟨h_a, h_c, h_P, hp01, hp12, hp02, h_b⟩
    let T₀ := T.reindex σ
    suffices hT₀ : T₀.IsPosSemidef from (isPosSemidef_reindex_iff T σ).mp hT₀
    have r : ∀ a b c d : Fin 3, T₀ ![a, b, c, d] = T ![σ a, σ b, σ c, σ d] :=
      reindex_four_apply T σ
    have hpair₀ : T₀ ![0, 0, 1, 1] = 1 ∧ T₀ ![1, 1, 2, 2] = 1 ∧ T₀ ![0, 0, 2, 2] = 1 := by
      rw [r, r, r]; exact (diagPairs_perm_iff hT.isSymmetric hij hjk hik).mpr ⟨hp01, hp12, hp02⟩
    have hT₀_in : InHatSetE T₀ := hT.reindex σ
    let s₁ := T ![i, i, i, j]; let s₂ := T ![i, i, i, k]; let s₃ := T ![j, k, k, k]
    have hvals : s₃ = s₂ * s₁ ∧ T₀ ![0, 0, 1, 2] = s₂ * s₁ ∧ T₀ ![0, 1, 2, 2] = s₁ ∧
        (T₀ ![0, 1, 1, 2] = 0 ∨ T₀ ![0, 1, 1, 2] = s₂) := by
      rw [r, r, r, hσ0, hσ1, hσ2]
      rcases hs_ij with h1 | h1 <;> rcases hs_ik with h2 | h2 <;> rcases hs_jk with h3 | h3 <;>
        simp only [s₁, s₂, s₃, h1, h2, h3] at h_P h_a h_c h_b ⊢ <;>
        first
        | (norm_num at h_P; done)
        | exact ⟨by norm_num, by linarith, by linarith, by
            rcases h_b with hb' | hb' <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]⟩
    intro x
    let A := x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + 2 * s₂ * x 0 * x 2 +
      2 * (s₂ * s₁) * x 1 * x 2 + 2 * s₁ * x 0 * x 1
    have hform : T₀.homogForm x = stdForm s₁ (-s₁) s₂ s₂ (-(s₂ * s₁)) (s₂ * s₁)
        (s₂ * s₁) (T₀ ![0, 1, 1, 2]) s₁ (x 0) (x 1) (x 2) := by
      rw [homogForm_three_eq T₀ x, homogForm_three_eval hT₀_in.isSymmetric,
        diag_eq_apply_const T₀ 0, diag_eq_apply_const T₀ 1, diag_eq_apply_const T₀ 2,
        hT₀_in.diag_eq_one 0, hT₀_in.diag_eq_one 1, hT₀_in.diag_eq_one 2,
        hpair₀.1, hpair₀.2.2, hpair₀.2.1, r 0 0 0 1, r 0 1 1 1, r 0 0 0 2, r 0 2 2 2,
        r 1 1 1 2, r 1 2 2 2, hvals.2.1, hvals.2.2.1, hσ0, hσ1, hσ2,
        h10, hjjjk, ← hik_eq, show T ![j, k, k, k] = s₂ * s₁ from hvals.1]
      simp only [stdForm, s₁, s₂]; ring
    rw [hform]
    rcases hvals.2.2.2 with hb_zero | hb_eq
    · rw [hb_zero, show stdForm s₁ (-s₁) s₂ s₂ (-(s₂ * s₁)) (s₂ * s₁) (s₂ * s₁) 0 s₁
          (x 0) (x 1) (x 2) = A ^ 2 + 2 * (x 0 * x 1 - s₂ * x 1 * x 2) ^ 2 +
          2 * (x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2) by
        rcases hs_ij with h1 | h1 <;> rcases hs_ik with h2 | h2 <;>
          simp only [stdForm, A, s₁, s₂, h1, h2] <;> ring]
      positivity
    · rw [hb_eq, show stdForm s₁ (-s₁) s₂ s₂ (-(s₂ * s₁)) (s₂ * s₁) (s₂ * s₁) s₂ s₁
          (x 0) (x 1) (x 2) = A ^ 2 + 4 * (x 0 * x 1 + s₂ * x 1 * x 2) ^ 2 by
        rcases hs_ij with h1 | h1 <;> rcases hs_ik with h2 | h2 <;>
          simp only [stdForm, A, s₁, s₂, h1, h2] <;> ring]
      positivity

end Papers.arxiv_2503_03127
