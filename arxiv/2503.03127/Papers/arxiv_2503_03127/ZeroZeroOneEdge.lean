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
# Positive Semidefiniteness for `(0, 0, 1)`-Edge Signatures in `\widehat{\mathcal{E}}_{4,3}`

Formalization of Theorem `\label{th3.13}` from Li Ye and Yisheng Song (`arXiv:2503.03127`),
characterizing positive semidefiniteness of 4th-order 3-dimensional symmetric `{-1, 0, 1}`
unit-diagonal tensors with edge products `t_{iiij} t_{ijjj} = t_{iiik} t_{ikkk} = 0` and
`t_{jjjk} t_{jkkk} = 1`.

## Main declarations

* `Papers.arxiv_2503_03127.th3_13`: exact positive semidefiniteness equivalence (`th3.13`).

## Source correspondence

* `main.tex`:
  - `\label{th3.13}` -> `th3_13` (normalized sufficiency via explicit sum-of-squares
    decompositions and necessity across the nine normalized edge-sign cases `(i)`–`(ix)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private normalization, symmetry, and evaluation helpers -/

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
  · rw [symm_swap23 hT 0 0 1 2, symm_swap23 hT 0 2 1 2, symm_swap12 hT 0 1 2 2,
      symm_swap12 hT 0 1 2 1, symm_swap23 hT 0 1 1 2]; tauto
  · rw [symm_swap12 hT 1 0 1 2, symm_swap01 hT 0 1 1 2,
      symm_swap01 hT 0 1 0 2, symm_swap12 hT 0 0 1 2, symm_swap01 hT 0 1 2 2]; tauto
  · rw [symm_swap23 hT 1 1 0 2, symm_swap12 hT 1 0 1 2, symm_swap01 hT 0 1 1 2,
      symm_swap23 hT 1 2 0 2, symm_swap12 hT 1 0 2 2, symm_swap01 hT 0 1 2 2,
      symm_swap12 hT 1 0 2 0, symm_swap01 hT 0 1 2 0, symm_swap23 hT 0 1 0 2,
      symm_swap12 hT 0 0 1 2]; tauto
  · rw [symm_swap12 hT 2 0 2 1, symm_swap01 hT 0 2 2 1, symm_swap23 hT 0 2 1 2,
      symm_swap12 hT 0 1 2 2, symm_swap01 hT 0 2 0 1, symm_swap12 hT 0 0 2 1,
      symm_swap23 hT 0 0 1 2, symm_swap01 hT 0 2 1 1, symm_swap12 hT 0 1 2 1,
      symm_swap23 hT 0 1 1 2]; tauto
  · rw [symm_swap23 hT 2 2 0 1, symm_swap12 hT 2 0 2 1, symm_swap01 hT 0 2 2 1,
      symm_swap23 hT 0 2 1 2, symm_swap12 hT 0 1 2 2,
      symm_swap23 hT 2 1 0 1, symm_swap12 hT 2 0 1 1, symm_swap01 hT 0 2 1 1,
      symm_swap12 hT 0 1 2 1, symm_swap23 hT 0 1 1 2,
      symm_swap12 hT 2 0 1 0, symm_swap01 hT 0 2 1 0, symm_swap23 hT 0 2 0 1,
      symm_swap12 hT 0 0 2 1, symm_swap23 hT 0 0 1 2]; tauto

private lemma pairDiag_one_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ↔
      (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  rcases fin3_distinct_cases hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [symm_iijj hT 1 0, symm_iijj hT 2 0, symm_iijj hT 2 1] <;>
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by tauto, by tauto, by tauto⟩,
      fun ⟨a, b, c⟩ ↦ ⟨by tauto, by tauto, by tauto⟩⟩

private lemma mul_eq_one_mem {a b : ℝ} (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) (hmul : a * b = 1) : a = b ∧ (a = -1 ∨ a = 1) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    norm_num at hmul <;> norm_num

private lemma mul_eq_zero_mem {a b : ℝ} (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) (hmul : a * b = 0) :
    (a = 0 ∧ b = 0) ∨ ((a = -1 ∨ a = 1) ∧ b = 0) ∨ (a = 0 ∧ (b = -1 ∨ b = 1)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    norm_num at hmul <;> norm_num

private lemma eq2_zero_or_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    (i j : Fin 3) : T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1 := by
  rcases eq2 hT hpsd with ⟨h, _, _⟩ | h <;> [exact Or.inl h; exact Or.inr h]

private lemma eq2_one_of_ne_zero {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    (i j : Fin 3) (hne : T ![i, i, i, j] ≠ 0 ∨ T ![i, j, j, j] ≠ 0) :
    T ![i, i, j, j] = 1 := by
  rcases eq2 hT hpsd with ⟨_, h1, h2⟩ | h
  · rcases hne with hne1 | hne2 <;> contradiction
  · exact h

private lemma homogForm_inHatSetE_eq {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1) (x : Fin 3 → ℝ) :
    U.homogForm x =
      x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 +
      4 * U ![0, 0, 0, 1] * x 0 ^ 3 * x 1 + 4 * U ![0, 0, 0, 2] * x 0 ^ 3 * x 2 +
      4 * U ![0, 1, 1, 1] * x 0 * x 1 ^ 3 + 4 * U ![1, 1, 1, 2] * x 1 ^ 3 * x 2 +
      4 * U ![0, 2, 2, 2] * x 0 * x 2 ^ 3 + 4 * U ![1, 1, 1, 2] * x 1 * x 2 ^ 3 +
      6 * U ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 6 * U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
      6 * U ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2 +
      12 * U ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 +
      12 * U ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
      12 * U ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by
  obtain ⟨hs_eq, _⟩ :=
    mul_eq_one_mem (hU.entry_mem ![1, 1, 1, 2]) (hU.entry_mem ![1, 2, 2, 2]) h12
  rw [homogForm_three_eq, homogForm_three_eval hU.isSymmetric,
    diag_eq_apply_const U 0, hU.diag_eq_one 0,
    diag_eq_apply_const U 1, hU.diag_eq_one 1,
    diag_eq_apply_const U 2, hU.diag_eq_one 2, ← hs_eq]
  ring

private lemma homogForm_eval_norm {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W)
    {u01 u10 u02 u20 : ℝ} (h01 : W ![0, 0, 0, 1] = u01) (h10 : W ![0, 1, 1, 1] = u10)
    (h02 : W ![0, 0, 0, 2] = u02) (h20 : W ![0, 2, 2, 2] = u20)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) (hc : W ![1, 1, 2, 2] = 1)
    (x₀ x₁ x₂ : ℝ) :
    W.homogForm ![x₀, x₁, x₂] =
      x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + 4 * u01 * x₀ ^ 3 * x₁ + 4 * u02 * x₀ ^ 3 * x₂ +
      4 * u10 * x₀ * x₁ ^ 3 + 4 * x₁ ^ 3 * x₂ + 4 * u20 * x₀ * x₂ ^ 3 + 4 * x₁ * x₂ ^ 3 +
      6 * W ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 + 6 * W ![0, 0, 2, 2] * x₀ ^ 2 * x₂ ^ 2 +
      6 * x₁ ^ 2 * x₂ ^ 2 + 12 * W ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ +
      12 * W ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ + 12 * W ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2 := by
  rw [homogForm_inHatSetE_eq hW (by simp [h12, h21]), h01, h10, h02, h20, h12, hc]; simp

/-! ### Normalized sufficiency (`←`) lemmas -/

private lemma suff_norm_a1 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h01 : U ![0, 0, 0, 1] = 0) (h10 : U ![0, 1, 1, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = 0) (h20 : U ![0, 2, 2, 2] = 0)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hp : U ![0, 0, 1, 2] = 0) (hq : U ![0, 1, 1, 2] = 0) (hr : U ![0, 1, 2, 2] = 0)
    (hc : U ![1, 1, 2, 2] = 1) (ha : U ![0, 0, 1, 1] = 0 ∨ U ![0, 0, 1, 1] = 1)
    (hb : U ![0, 0, 2, 2] = 0 ∨ U ![0, 0, 2, 2] = 1) : U.IsPosSemidef := by
  obtain ⟨_, hs⟩ := mul_eq_one_mem (hU.entry_mem ![1, 1, 1, 2]) (hU.entry_mem ![1, 2, 2, 2]) h12
  have ha0 : 0 ≤ U ![0, 0, 1, 1] := by rcases ha with h | h <;> norm_num [h]
  have hb0 : 0 ≤ U ![0, 0, 2, 2] := by rcases hb with h | h <;> norm_num [h]
  intro x
  refine (by positivity : 0 ≤ x 0 ^ 4 + (x 1 + U ![1, 1, 1, 2] * x 2) ^ 4 +
    6 * U ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 6 * U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2).trans_eq ?_
  rw [homogForm_inHatSetE_eq hU h12, h01, h10, h02, h20, hp, hq, hr, hc]
  rcases hs with h | h <;> rw [h] <;> ring

private lemma suff_norm_a2_main {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h01 : U ![0, 0, 0, 1] = 0) (h10 : U ![0, 1, 1, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = 0) (h20 : U ![0, 2, 2, 2] = 0)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hp : U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1)
    (hq : U ![0, 1, 1, 2] = 0) (hr : U ![0, 1, 2, 2] = 0)
    (ha : U ![0, 0, 1, 1] = 1) (hc : U ![1, 1, 2, 2] = 1) (hb : U ![0, 0, 2, 2] = 1) :
    U.IsPosSemidef := by
  obtain ⟨_, hs⟩ := mul_eq_one_mem (hU.entry_mem ![1, 1, 1, 2]) (hU.entry_mem ![1, 2, 2, 2]) h12
  intro x
  refine (by positivity : 0 ≤ x 0 ^ 4 + (x 1 + U ![1, 1, 1, 2] * x 2) ^ 4 +
    6 * (x 0 * x 1 + U ![0, 0, 1, 2] * x 0 * x 2) ^ 2).trans_eq ?_
  rw [homogForm_inHatSetE_eq hU h12, h01, h10, h02, h20, hq, hr, ha, hc, hb]
  rcases hs with h | h <;> rcases hp with hp' | hp' <;> rw [h, hp'] <;> ring

private lemma suff_norm_a2_neg {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h01 : U ![0, 0, 0, 1] = 0) (h10 : U ![0, 1, 1, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = 0) (h20 : U ![0, 2, 2, 2] = 0)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hps : U ![0, 0, 1, 2] * U ![1, 1, 1, 2] = -1)
    (hq : U ![0, 1, 1, 2] = 0) (hr : U ![0, 1, 2, 2] = 0) (hc : U ![1, 1, 2, 2] = 1)
    (ha : U ![0, 0, 1, 1] = 0 ∨ U ![0, 0, 1, 1] = 1)
    (hb : U ![0, 0, 2, 2] = 0 ∨ U ![0, 0, 2, 2] = 1)
    (hsum : 1 ≤ U ![0, 0, 1, 1] + U ![0, 0, 2, 2]) : U.IsPosSemidef := by
  obtain ⟨_, hs⟩ := mul_eq_one_mem (hU.entry_mem ![1, 1, 1, 2]) (hU.entry_mem ![1, 2, 2, 2]) h12
  have hp : U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1 := by
    rcases hs with h | h <;> rw [h] at hps <;>
      [exact Or.inr (by linarith); exact Or.inl (by linarith)]
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
  · linarith
  · intro x
    refine (by positivity : 0 ≤
      (-x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * U ![1, 1, 1, 2] * x 1 * x 2) ^ 2 +
      2 * (x 0 * x 1 + 2 * U ![0, 0, 1, 2] * x 0 * x 2) ^ 2).trans_eq ?_
    rw [homogForm_inHatSetE_eq hU h12, h01, h10, h02, h20, hq, hr, hc, ha0, hb1]
    rcases hs with h | h <;> rw [h] at hps ⊢ <;>
      [rw [show U ![0, 0, 1, 2] = 1 by linarith];
       rw [show U ![0, 0, 1, 2] = -1 by linarith]] <;> ring
  · intro x
    refine (by positivity : 0 ≤
      (-x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * U ![1, 1, 1, 2] * x 1 * x 2) ^ 2 +
      2 * (x 0 * x 2 + 2 * U ![0, 0, 1, 2] * x 0 * x 1) ^ 2).trans_eq ?_
    rw [homogForm_inHatSetE_eq hU h12, h01, h10, h02, h20, hq, hr, hc, ha1, hb0]
    rcases hs with h | h <;> rw [h] at hps ⊢ <;>
      [rw [show U ![0, 0, 1, 2] = 1 by linarith];
       rw [show U ![0, 0, 1, 2] = -1 by linarith]] <;> ring
  · exact suff_norm_a2_main hU h01 h10 h02 h20 h12 hp hq hr ha1 hc hb1

private lemma suff_norm_b {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (hp : U ![0, 0, 1, 2] = 0) (hq : U ![0, 1, 1, 2] = 0) (hr : U ![0, 1, 2, 2] = 0)
    (h10 : U ![0, 1, 1, 1] = 0) (h20 : U ![0, 2, 2, 2] = 0) (h02 : U ![0, 0, 0, 2] = 0)
    (h01 : U ![0, 0, 0, 1] = -1 ∨ U ![0, 0, 0, 1] = 1)
    (ha : U ![0, 0, 1, 1] = 1) (hc : U ![1, 1, 2, 2] = 1)
    (hb : U ![0, 0, 2, 2] = 0 ∨ U ![0, 0, 2, 2] = 1) : U.IsPosSemidef := by
  obtain ⟨_, hs⟩ := mul_eq_one_mem (hU.entry_mem ![1, 1, 1, 2]) (hU.entry_mem ![1, 2, 2, 2]) h12
  have hb0 : 0 ≤ U ![0, 0, 2, 2] := by rcases hb with h | h <;> norm_num [h]
  intro x
  refine (by positivity : 0 ≤ (x 0 ^ 2 + 2 * U ![0, 0, 0, 1] * x 0 * x 1) ^ 2 +
    (x 1 + U ![1, 1, 1, 2] * x 2) ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 +
    6 * U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2).trans_eq ?_
  rw [homogForm_inHatSetE_eq hU h12, h10, h20, h02, hp, hq, hr, ha, hc]
  rcases h01 with h1 | h1 <;> rcases hs with h2 | h2 <;> rw [h1, h2] <;> ring

private lemma suff_norm_c {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (h10 : U ![0, 1, 1, 1] = 0) (h20 : U ![0, 2, 2, 2] = 0)
    (hq : U ![0, 1, 1, 2] = 0) (hr : U ![0, 1, 2, 2] = 0)
    (hpab : U ![0, 0, 1, 2] * U ![0, 0, 0, 1] * U ![0, 0, 0, 2] = 1)
    (ha : U ![0, 0, 1, 1] = 1) (hc : U ![1, 1, 2, 2] = 1) (hb : U ![0, 0, 2, 2] = 1) :
    U.IsPosSemidef := by
  obtain ⟨_, hs⟩ := mul_eq_one_mem (hU.entry_mem ![1, 1, 1, 2]) (hU.entry_mem ![1, 2, 2, 2]) h12
  have ha01 : U ![0, 0, 0, 1] = -1 ∨ U ![0, 0, 0, 1] = 1 :=
    hU.inSetE.eq_neg_one_or_one_of_ne_zero fun h ↦ by simp [h] at hpab
  have hb02 : U ![0, 0, 0, 2] = -1 ∨ U ![0, 0, 0, 2] = 1 :=
    hU.inSetE.eq_neg_one_or_one_of_ne_zero fun h ↦ by simp [h] at hpab
  have hp12 : U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1 :=
    hU.inSetE.eq_neg_one_or_one_of_ne_zero fun h ↦ by simp [h] at hpab
  intro x
  refine (by positivity : 0 ≤
    (x 0 ^ 2 + 2 * U ![0, 0, 0, 1] * x 0 * x 1 + 2 * U ![0, 0, 0, 2] * x 0 * x 2) ^ 2 +
    (x 1 + U ![1, 1, 1, 2] * x 2) ^ 4 +
    2 * (U ![0, 0, 0, 1] * x 0 * x 1 + U ![0, 0, 0, 2] * x 0 * x 2) ^ 2).trans_eq ?_
  rw [homogForm_inHatSetE_eq hU h12, h10, h20, hq, hr, ha, hc, hb]
  rcases ha01 with h1 | h1 <;> rcases hb02 with h2 | h2 <;>
    rcases hp12 with h3 | h3 <;> rcases hs with h4 | h4 <;>
    rw [h1, h2, h3] at hpab <;> norm_num at hpab <;> (rw [h1, h2, h3, h4]; ring)

private lemma suff_norm_d {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 1)
    (h01 : U ![0, 0, 0, 1] = 0) (h02 : U ![0, 0, 0, 2] = 0)
    (h10r : U ![0, 1, 1, 1] * U ![0, 1, 2, 2] = 1)
    (h20q : U ![0, 2, 2, 2] * U ![0, 1, 1, 2] = 1)
    (hpcd : U ![0, 1, 1, 1] * U ![0, 2, 2, 2] * U ![0, 0, 1, 2] = 1)
    (hsr : U ![0, 2, 2, 2] * U ![1, 1, 1, 2] * U ![0, 1, 2, 2] = 1)
    (ha : U ![0, 0, 1, 1] = 1) (hc : U ![1, 1, 2, 2] = 1) (hb : U ![0, 0, 2, 2] = 1) :
    U.IsPosSemidef := by
  obtain ⟨hcr, hc1⟩ :=
    mul_eq_one_mem (hU.entry_mem ![0, 1, 1, 1]) (hU.entry_mem ![0, 1, 2, 2]) h10r
  obtain ⟨hdq, hd1⟩ :=
    mul_eq_one_mem (hU.entry_mem ![0, 2, 2, 2]) (hU.entry_mem ![0, 1, 1, 2]) h20q
  have hp_val : U ![0, 0, 1, 2] = U ![0, 1, 1, 1] * U ![0, 2, 2, 2] := by
    rcases hc1 with hc' | hc' <;> rcases hd1 with hd' | hd' <;>
      simp only [hc', hd'] at hpcd ⊢ <;> linarith
  have hs_val : U ![1, 1, 1, 2] = U ![0, 1, 1, 1] * U ![0, 2, 2, 2] := by
    rw [← hcr] at hsr
    rcases hc1 with hc' | hc' <;> rcases hd1 with hd' | hd' <;>
      simp only [hc', hd'] at hsr ⊢ <;> linarith
  intro x
  refine (by positivity : 0 ≤ x 0 ^ 4 + (x 1 ^ 2 + x 2 ^ 2 +
    2 * U ![0, 1, 1, 1] * x 0 * x 1 + 2 * U ![0, 2, 2, 2] * x 0 * x 2 +
    2 * (U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) * x 1 * x 2) ^ 2 +
    2 * (x 0 * x 1 + (U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) * x 0 * x 2) ^ 2).trans_eq ?_
  rw [homogForm_inHatSetE_eq hU h12, h01, h02, ha, hc, hb, ← hcr, ← hdq, hp_val, hs_val]
  rcases hc1 with hc' | hc' <;> rcases hd1 with hd' | hd' <;> rw [hc', hd'] <;> ring

/-! ### Normalized necessity (`→`) lemmas for cases `(i)`–`(ix)` -/

private lemma nec_i {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 0) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) :
    (W ![0, 0, 1, 2] = 0 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0 ∧
      W ![1, 1, 2, 2] = 1 ∧ (W ![0, 0, 1, 1] = 0 ∨ W ![0, 0, 1, 1] = 1) ∧
      (W ![0, 0, 2, 2] = 0 ∨ W ![0, 0, 2, 2] = 1)) ∨
    (W ![0, 0, 1, 2] = 1 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0 ∧
      W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧ W ![0, 0, 2, 2] = 1) ∨
    (W ![0, 0, 1, 2] = -1 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0 ∧
      W ![1, 1, 2, 2] = 1 ∧ (W ![0, 0, 1, 1] = 0 ∨ W ![0, 0, 1, 1] = 1) ∧
      (W ![0, 0, 2, 2] = 0 ∨ W ![0, 0, 2, 2] = 1) ∧
      1 ≤ W ![0, 0, 1, 1] + W ![0, 0, 2, 2]) := by
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have ha := eq2_zero_or_one hW hpsd 0 1
  have hb := eq2_zero_or_one hW hpsd 0 2
  have ha_le : W ![0, 0, 1, 1] ≤ 1 := by rcases ha with h | h <;> norm_num [h]
  have hb_le : W ![0, 0, 2, 2] ≤ 1 := by rcases hb with h | h <;> norm_num [h]
  have hp_mem := hW.entry_mem ![0, 0, 1, 2]
  have hp_ge : -1 ≤ W ![0, 0, 1, 2] := by rcases hp_mem with h | h | h <;> norm_num [h]
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, 6, -3]; have w2 := hpsd ![1, -3, 6]; have w3 := hpsd ![1, -6, 3]
  have w4 := hpsd ![1, 1, -1]; have w5 := hpsd ![5, 1, 3]
  rw [hev] at w1 w2 w3 w4 w5; norm_num at w1 w2 w3 w4 w5
  rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals first
    | (exfalso; linarith)
    | (rcases hp_mem with hp | hp | hp
       · right; right; refine ⟨hp, hq, hr, hc, ha, hb, ?_⟩
         rcases ha with ha' | ha' <;> rcases hb with hb' | hb' <;>
           rw [ha', hb'] at w5 ⊢ <;> linarith
       · left; exact ⟨hp, hq, hr, hc, ha, hb⟩
       · right; left; refine ⟨hp, hq, hr, ?_, hc, ?_⟩
         · exact ha.resolve_left fun ha' ↦ by rw [hp, hq, hr, ha'] at w4; linarith
         · exact hb.resolve_left fun hb' ↦ by rw [hp, hq, hr, hb'] at w4; linarith)

private lemma nec_ii {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) :
    W ![0, 0, 1, 2] = 0 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0 ∧
      W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧
      (W ![0, 0, 2, 2] = 0 ∨ W ![0, 0, 2, 2] = 1) := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inl (by simp [h01]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_zero_or_one hW hpsd 0 2
  have hb_le : W ![0, 0, 2, 2] ≤ 1 := by rcases hb with h | h <;> norm_num [h]
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, 8, -3]; have w2 := hpsd ![1, 5, -3]; have w3 := hpsd ![-6, 3, 1]
  have w4 := hpsd ![1, -1, 1]; have w5 := hpsd ![1, 1, 1]; have w6 := hpsd ![1, -4, 2]
  rw [hev, ha] at w1 w2 w3 w4 w5 w6; norm_num at w1 w2 w3 w4 w5 w6
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals (try exact ⟨hp, hq, hr, ha, hc, hb⟩)
  all_goals (simp only [hp, hq, hr] at w1 w2 w3 w4 w5 w6; linarith)

private lemma nec_iii {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 0) (h10 : W ![0, 1, 1, 1] = 1)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 0)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) : False := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inr (by simp [h10]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_zero_or_one hW hpsd 0 2
  have hb_le : W ![0, 0, 2, 2] ≤ 1 := by rcases hb with h | h <;> norm_num [h]
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, -4, 1]; have w2 := hpsd ![1, 2, -3]; have w3 := hpsd ![1, 4, -3]
  have w4 := hpsd ![1, -2, 3]; have w5 := hpsd ![-1, 1, 1]
  rw [hev, ha] at w1 w2 w3 w4 w5; norm_num at w1 w2 w3 w4 w5
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals simp only [hp, hq, hr] at w1 w2 w3 w4 w5; linarith

private lemma nec_iv {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = 1) (h20 : W ![0, 2, 2, 2] = 0)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) :
    W ![0, 0, 1, 2] = 1 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0 ∧
      W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧ W ![0, 0, 2, 2] = 1 := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inl (by simp [h01]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_one_of_ne_zero hW hpsd 0 2 (Or.inl (by simp [h02]))
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![-5, 2, 1]; have w2 := hpsd ![-5, 1, 2]; have w3 := hpsd ![1, -3, 1]
  have w4 := hpsd ![1, 1, -3]; have w5 := hpsd ![1, 2, -1]; have w6 := hpsd ![3, 1, -2]
  have w7 := hpsd ![3, -2, 1]
  rw [hev, ha, hb] at w1 w2 w3 w4 w5 w6 w7; norm_num at w1 w2 w3 w4 w5 w6 w7
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals (try exact ⟨hp, hq, hr, ha, hc, hb⟩)
  all_goals (simp only [hp, hq, hr] at w1 w2 w3 w4 w5 w6 w7; linarith)

private lemma nec_v {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = -1) (h20 : W ![0, 2, 2, 2] = 0)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) :
    W ![0, 0, 1, 2] = -1 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0 ∧
      W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧ W ![0, 0, 2, 2] = 1 := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inl (by simp [h01]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_one_of_ne_zero hW hpsd 0 2 (Or.inl (by simp [h02]))
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, -2, 3]; have w2 := hpsd ![1, 1, -1]; have w3 := hpsd ![1, -1, 1]
  have w4 := hpsd ![-1, 1, 1]; have w5 := hpsd ![1, 3, -3]; have w6 := hpsd ![4, -2, 1]
  have w7 := hpsd ![1, -3, 2]; have w8 := hpsd ![1, 1, 1]
  rw [hev, ha, hb] at w1 w2 w3 w4 w5 w6 w7 w8; norm_num at w1 w2 w3 w4 w5 w6 w7 w8
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals (try exact ⟨hp, hq, hr, ha, hc, hb⟩)
  all_goals (simp only [hp, hq, hr] at w1 w2 w3 w4 w5 w6 w7 w8; linarith)

private lemma nec_vi {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 0) (h10 : W ![0, 1, 1, 1] = 1)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 1)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) :
    W ![0, 0, 1, 2] = 1 ∧ W ![0, 1, 1, 2] = 1 ∧ W ![0, 1, 2, 2] = 1 ∧
      W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧ W ![0, 0, 2, 2] = 1 := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inr (by simp [h10]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_one_of_ne_zero hW hpsd 0 2 (Or.inr (by simp [h20]))
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, -3, 1]; have w2 := hpsd ![1, 1, -2]; have w3 := hpsd ![1, -5, 2]
  have w4 := hpsd ![-1, 1, 1]
  rw [hev, ha, hb] at w1 w2 w3 w4; norm_num at w1 w2 w3 w4
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals (try exact ⟨hp, hq, hr, ha, hc, hb⟩)
  all_goals (simp only [hp, hq, hr] at w1 w2 w3 w4; linarith)

private lemma nec_vii {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 0) (h10 : W ![0, 1, 1, 1] = 1)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = -1)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) : False := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inr (by simp [h10]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_one_of_ne_zero hW hpsd 0 2 (Or.inr (by simp [h20]))
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, -2, 2]; have w2 := hpsd ![1, -4, 4]; have w3 := hpsd ![1, 7, -7]
  rw [hev, ha, hb] at w1 w2 w3; norm_num at w1 w2 w3
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals simp only [hp, hq, hr] at w1 w2 w3; linarith

private lemma nec_viii {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = 1)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) : False := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inl (by simp [h01]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_one_of_ne_zero hW hpsd 0 2 (Or.inr (by simp [h20]))
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, 3, -5]; have w2 := hpsd ![-1, 1, 1]; have w3 := hpsd ![1, -4, 2]
  rw [hev, ha, hb] at w1 w2 w3; norm_num at w1 w2 w3
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals simp only [hp, hq, hr] at w1 w2 w3; linarith

private lemma nec_ix {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = -1)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) : False := by
  have ha := eq2_one_of_ne_zero hW hpsd 0 1 (Or.inl (by simp [h01]))
  have hc := eq2_one_of_ne_zero hW hpsd 1 2 (Or.inl (by simp [h12]))
  have hb := eq2_one_of_ne_zero hW hpsd 0 2 (Or.inr (by simp [h20]))
  have hev := homogForm_eval_norm hW h01 h10 h02 h20 h12 h21 hc
  have w1 := hpsd ![1, -6, 6]; have w2 := hpsd ![1, 4, -4]
  rw [hev, ha, hb] at w1 w2; norm_num at w1 w2
  rcases hW.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hW.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hW.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals simp only [hp, hq, hr] at w1 w2; linarith

private lemma nec_iv_v {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = -1 ∨ W ![0, 0, 0, 2] = 1) (h20 : W ![0, 2, 2, 2] = 0)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) :
    W ![0, 0, 1, 2] * W ![0, 0, 0, 2] = 1 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0 ∧
      W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧ W ![0, 0, 2, 2] = 1 := by
  rcases h02 with h | h
  · obtain ⟨hp, hq, hr, ha, hc, hb⟩ := nec_v hW hpsd h01 h10 h h20 h12 h21
    exact ⟨by rw [hp, h]; norm_num, hq, hr, ha, hc, hb⟩
  · obtain ⟨hp, hq, hr, ha, hc, hb⟩ := nec_iv hW hpsd h01 h10 h h20 h12 h21
    exact ⟨by rw [hp, h]; norm_num, hq, hr, ha, hc, hb⟩

private lemma nec_vi_vii {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 0) (h10 : W ![0, 1, 1, 1] = 1)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = -1 ∨ W ![0, 2, 2, 2] = 1)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) :
    W ![0, 2, 2, 2] = 1 ∧ W ![0, 0, 1, 2] = 1 ∧ W ![0, 1, 1, 2] = 1 ∧ W ![0, 1, 2, 2] = 1 ∧
      W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧ W ![0, 0, 2, 2] = 1 := by
  rcases h20 with h | h
  · exact absurd (nec_vii hW hpsd h01 h10 h02 h h12 h21) False.elim
  · exact ⟨h, nec_vi hW hpsd h01 h10 h02 h h12 h21⟩

private lemma nec_viii_ix {W : CubicTensor 4 3 ℝ} (hW : InHatSetE W) (hpsd : W.IsPosSemidef)
    (h01 : W ![0, 0, 0, 1] = 1) (h10 : W ![0, 1, 1, 1] = 0)
    (h02 : W ![0, 0, 0, 2] = 0) (h20 : W ![0, 2, 2, 2] = -1 ∨ W ![0, 2, 2, 2] = 1)
    (h12 : W ![1, 1, 1, 2] = 1) (h21 : W ![1, 2, 2, 2] = 1) : False := by
  rcases h20 with h | h
  · exact nec_ix hW hpsd h01 h10 h02 h h12 h21
  · exact nec_viii hW hpsd h01 h10 h02 h h12 h21

/-! ### Sign-normalization helper and ordered necessity glue -/

private noncomputable def normT (T : CubicTensor 4 3 ℝ) (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s₁ : ℝ) : CubicTensor 4 3 ℝ :=
  (T.reindex (permFin3 i j k hij hjk hik)).signFlip ![1, s₁, s₁ * T ![j, j, j, k]]

private lemma normT_spec {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (he12 : T ![j, j, j, k] * T ![j, k, k, k] = 1) {s₁ : ℝ} (hs1 : s₁ = -1 ∨ s₁ = 1) :
    let W := normT T i j k hij hjk hik s₁
    InHatSetE W ∧ W.IsPosSemidef ∧
    W ![0, 0, 0, 1] = T ![i, i, i, j] * s₁ ∧
    W ![0, 1, 1, 1] = T ![i, j, j, j] * s₁ ∧
    W ![0, 0, 0, 2] = T ![i, i, i, k] * (s₁ * T ![j, j, j, k]) ∧
    W ![0, 2, 2, 2] = T ![i, k, k, k] * (s₁ * T ![j, j, j, k]) ∧
    W ![1, 1, 1, 2] = 1 ∧ W ![1, 2, 2, 2] = 1 ∧
    W ![0, 0, 1, 1] = T ![i, i, j, j] ∧ W ![0, 0, 2, 2] = T ![i, i, k, k] ∧
    W ![1, 1, 2, 2] = T ![j, j, k, k] ∧
    W ![0, 0, 1, 2] = T ![i, i, j, k] * T ![j, j, j, k] ∧
    W ![0, 1, 1, 2] = T ![i, j, j, k] * (s₁ * T ![j, j, j, k]) ∧
    W ![0, 1, 2, 2] = T ![i, j, k, k] * s₁ := by
  obtain ⟨hjk_eq, hjk_s⟩ :=
    mul_eq_one_mem (hT.entry_mem ![j, j, j, k]) (hT.entry_mem ![j, k, k, k]) he12
  let σ := permFin3 i j k hij hjk hik
  have hsv : IsSignVec ![1, s₁, s₁ * T ![j, j, j, k]] := isSignVec_vec3 (Or.inr rfl) hs1
    (by rcases hs1 with h1 | h1 <;> rcases hjk_s with h2 | h2 <;> simp [h1, h2])
  refine ⟨hT.reindex_signFlip σ hsv,
    (isPosSemidef_signFlip_iff_of_isSignVec _ hsv).mpr
      ((CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd), ?_⟩
  have s0 : (![1, s₁, s₁ * T ![j, j, j, k]] : Fin 3 → ℝ) 0 = 1 := rfl
  have s1' : (![1, s₁, s₁ * T ![j, j, j, k]] : Fin 3 → ℝ) 1 = s₁ := rfl
  have s2 : (![1, s₁, s₁ * T ![j, j, j, k]] : Fin 3 → ℝ) 2 = s₁ * T ![j, j, j, k] := rfl
  simp only [normT, signFlip_four_apply, reindex_four_apply, s0, s1', s2,
    permFin3_zero, permFin3_one, permFin3_two, ← hjk_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rcases hs1 with h1 | h1 <;> rcases hjk_s with h2 | h2 <;> simp only [h1, h2] <;> ring)

private lemma nec_ordered {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (he12 : T ![j, j, j, k] * T ![j, k, k, k] = 1)
    (hord : (T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧
        T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0) ∨
      ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ T ![i, j, j, j] = 0 ∧
        T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0) ∨
      (T ![i, i, i, j] = 0 ∧ (T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
        T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0) ∨
      ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ T ![i, j, j, j] = 0 ∧
        (T ![i, i, i, k] = -1 ∨ T ![i, i, i, k] = 1) ∧ T ![i, k, k, k] = 0) ∨
      (T ![i, i, i, j] = 0 ∧ (T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧
        T ![i, i, i, k] = 0 ∧ (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1)) ∨
      ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ T ![i, j, j, j] = 0 ∧
        T ![i, i, i, k] = 0 ∧ (T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1))) :
    (T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧
     T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0 ∧ (
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
       T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
       (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
      ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
       T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
       T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
      (T ![i, i, j, k] * T ![j, j, j, k] = -1 ∧
       T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ T ![j, j, k, k] = 1 ∧
       (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
       (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
       1 ≤ T ![i, i, j, j] + T ![i, i, k, k]))) ∨
    (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
     T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![i, i, i, k] = 0 ∧
     (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
     T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧
     (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
    (T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
     T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
     T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
     T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
    (T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧
     T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧
     T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
     T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
     T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
     T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
     T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  obtain ⟨_, hs⟩ := mul_eq_one_mem (hT.entry_mem ![j, j, j, k]) (hT.entry_mem ![j, k, k, k]) he12
  have hjk_ne : T ![j, j, j, k] ≠ 0 := fun h ↦ by simp [h] at he12
  have hp_off := (offDiag_zero_iff_reindex hT.isSymmetric hij hjk hik).mp
  have hp_diag := (pairDiag_one_iff_reindex hT.isSymmetric hij hjk hik).mp
  rcases hord with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨hW, hWpsd, w01, w10, w02, w20, w12, w21, wa, wb, wc, wp, wq, wr⟩ :=
      normT_spec hT hpsd hij hjk hik he12 (Or.inr rfl)
    have hw := nec_i hW hWpsd (by rw [w01, h1, zero_mul]) (by rw [w10, h2, zero_mul])
      (by rw [w02, h3, zero_mul]) (by rw [w20, h4, zero_mul]) w12 w21
    rw [wa, wb, wc, wp, wq, wr] at hw
    refine Or.inl ⟨h1, h2, h3, h4, ?_⟩
    rcases hw with ⟨hp0, hq0, hr0, hcc, ha01, hb01⟩ |
      ⟨hp1, hq0, hr0, ha1, hcc, hb1⟩ | ⟨hp1, hq0, hr0, hcc, ha01, hb01, hsum⟩
    · obtain ⟨td0, td1, td2⟩ := hp_off ⟨by simpa [hjk_ne] using hp0,
        by simpa [hjk_ne] using hq0, by simpa using hr0⟩
      exact Or.inl ⟨td0, td1, td2, hcc, ha01, hb01⟩
    · have hp' : T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1 := by
        rcases hs with h | h <;> rw [h] at hp1 <;>
          [exact Or.inl (by linarith); exact Or.inr (by linarith)]
      obtain ⟨td0, td1, td2⟩ := hp_diag ⟨ha1, hcc, hb1⟩
      exact Or.inr (Or.inl ⟨hp', by simpa [hjk_ne] using hq0, by simpa using hr0, td0, td1, td2⟩)
    · exact Or.inr (Or.inr ⟨hp1, by simpa [hjk_ne] using hq0, by simpa using hr0,
        hcc, ha01, hb01, hsum⟩)
  · obtain ⟨hW, hWpsd, w01, w10, w02, w20, w12, w21, wa, wb, wc, wp, wq, wr⟩ :=
      normT_spec hT hpsd hij hjk hik he12 h1
    have hw := nec_ii hW hWpsd (by rw [w01]; rcases h1 with h | h <;> norm_num [h])
      (by rw [w10, h2, zero_mul]) (by rw [w02, h3, zero_mul]) (by rw [w20, h4, zero_mul]) w12 w21
    rw [wa, wb, wc, wp, wq, wr] at hw
    obtain ⟨hp0, hq0, hr0, ha1, hcc, hb01⟩ := hw
    have hne : T ![i, i, i, j] ≠ 0 := by rcases h1 with h | h <;> simp [h]
    obtain ⟨td0, td1, td2⟩ := hp_off ⟨by simpa [hjk_ne] using hp0,
      by simpa [hne, hjk_ne] using hq0, by simpa [hne] using hr0⟩
    exact Or.inr (Or.inl ⟨td0, td1, td2, h2, h4, h3, h1, ha1, hcc, hb01⟩)
  · obtain ⟨hW, hWpsd, w01, w10, w02, w20, w12, w21, _⟩ :=
      normT_spec hT hpsd hij hjk hik he12 h2
    exact absurd (nec_iii hW hWpsd (by rw [w01, h1, zero_mul])
      (by rw [w10]; rcases h2 with h | h <;> norm_num [h])
      (by rw [w02, h3, zero_mul]) (by rw [w20, h4, zero_mul]) w12 w21) False.elim
  · obtain ⟨hW, hWpsd, w01, w10, w02, w20, w12, w21, wa, wb, wc, wp, wq, wr⟩ :=
      normT_spec hT hpsd hij hjk hik he12 h1
    have hres := nec_iv_v hW hWpsd (by rw [w01]; rcases h1 with h | h <;> norm_num [h])
      (by rw [w10, h2, zero_mul])
      (by rw [w02]; rcases h1 with a' | a' <;> rcases h3 with b' | b' <;>
        rcases hs with c' | c' <;> norm_num [a', b', c'])
      (by rw [w20, h4, zero_mul]) w12 w21
    rw [wp, w02, wq, wr, wa, wc, wb] at hres
    obtain ⟨hprod, hq0, hr0, ha1, hcc, hb1⟩ := hres
    have hne : T ![i, i, i, j] ≠ 0 := by rcases h1 with h | h <;> simp [h]
    have hp_eq : T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 := by
      rcases h1 with a' | a' <;> rcases hs with c' | c' <;>
        simp only [a', c'] at hprod ⊢ <;> linarith
    obtain ⟨td0, td1, td2⟩ := hp_diag ⟨ha1, hcc, hb1⟩
    exact Or.inr (Or.inr (Or.inl ⟨h2, h4, by simpa [hne, hjk_ne] using hq0,
      by simpa [hne] using hr0, hp_eq, td0, td1, td2⟩))
  · obtain ⟨hW, hWpsd, w01, w10, w02, w20, w12, w21, wa, wb, wc, wp, wq, wr⟩ :=
      normT_spec hT hpsd hij hjk hik he12 h2
    have hres := nec_vi_vii hW hWpsd (by rw [w01, h1, zero_mul])
      (by rw [w10]; rcases h2 with h | h <;> norm_num [h]) (by rw [w02, h3, zero_mul])
      (by rw [w20]; rcases h2 with c' | c' <;> rcases h4 with d' | d' <;>
        rcases hs with s' | s' <;> norm_num [c', d', s'])
      w12 w21
    rw [w20, wp, wq, wr, wa, wc, wb] at hres
    obtain ⟨hw20, hp1, hq1, hr1, ha1, hcc, hb1⟩ := hres
    obtain ⟨td0, td1, td2⟩ := hp_diag ⟨ha1, hcc, hb1⟩
    refine Or.inr (Or.inr (Or.inr ⟨h1, h3, ?_, ?_, ?_, ?_, ?_, td0, td1, td2⟩)) <;>
      rcases h2 with c' | c' <;> rcases h4 with d' | d' <;> rcases hs with s' | s' <;>
      simp only [c', d', s'] at hw20 hp1 hq1 hr1 ⊢ <;> linarith
  · obtain ⟨hW, hWpsd, w01, w10, w02, w20, w12, w21, _⟩ :=
      normT_spec hT hpsd hij hjk hik he12 h1
    exact absurd (nec_viii_ix hW hWpsd
      (by rw [w01]; rcases h1 with h | h <;> norm_num [h])
      (by rw [w10, h2, zero_mul]) (by rw [w02, h3, zero_mul])
      (by rw [w20]; rcases h1 with a' | a' <;> rcases h4 with d' | d' <;>
        rcases hs with c' | c' <;> norm_num [a', d', c'])
      w12 w21) False.elim

/-! ### Main theorem (`th3.13`) -/

/-- For a 4th-order 3-dimensional symmetric `{-1, 0, 1}` unit-diagonal tensor having two edges
with `t_{iiij} t_{ijjj} = t_{iiik} t_{ikkk} = 0` and one edge with `t_{jjjk} t_{jkkk} = 1`,
positive semidefiniteness holds if and only if one of the four structural conditions holds. -/
theorem th3_13 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
      T ![j, j, j, k] * T ![j, k, k, k] = 1) :
    T.IsPosSemidef ↔
      ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = 1 ∧ (
        (T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧
         T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0 ∧ (
          (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
           T ![j, j, k, k] = 1 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
           (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1))
          ∨ (T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
            T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
            T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1
          ∨ (T ![i, i, j, k] * T ![j, j, j, k] = -1 ∧
            T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ T ![j, j, k, k] = 1 ∧
            (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
            (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
            1 ≤ T ![i, i, j, j] + T ![i, i, k, k])))
        ∨ (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
          T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![i, i, i, k] = 0 ∧
          (T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧
          (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1))
        ∨ (T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
          T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
          T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)
        ∨ (T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧
          T ![i, j, j, j] * T ![i, j, k, k] = 1 ∧
          T ![i, k, k, k] * T ![i, j, j, k] = 1 ∧
          T ![i, j, j, j] * T ![i, k, k, k] * T ![i, i, j, k] = 1 ∧
          T ![i, k, k, k] * T ![j, j, j, k] * T ![i, j, k, k] = 1 ∧
          T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1 ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) := by
  constructor
  · intro hpsd
    rcases hedge with ⟨i, j, k, hij, hjk, hik, he01, he02, he12⟩
    have hc1 := mul_eq_zero_mem
      (hT.entry_mem ![i, i, i, j]) (hT.entry_mem ![i, j, j, j]) he01
    have hc2 := mul_eq_zero_mem
      (hT.entry_mem ![i, i, i, k]) (hT.entry_mem ![i, k, k, k]) he02
    have he21 : T ![k, k, k, j] * T ![k, j, j, j] = 1 := by
      rw [← symm_ijjj hT.isSymmetric j k, symm_ijjj hT.isSymmetric k j, mul_comm]; exact he12
    rcases hc1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hc2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01, he02, he12,
        nec_ordered hT hpsd hij hjk hik he12 (Or.inl ⟨h1a, h1b, h2a, h2b⟩)⟩
    · exact ⟨i, k, j, hik, hjk.symm, hij, he02, he01, he21,
        nec_ordered hT hpsd hik hjk.symm hij he21 (Or.inr (Or.inl ⟨h2a, h2b, h1a, h1b⟩))⟩
    · exact ⟨i, k, j, hik, hjk.symm, hij, he02, he01, he21,
        nec_ordered hT hpsd hik hjk.symm hij he21
          (Or.inr (Or.inr (Or.inl ⟨h2a, h2b, h1a, h1b⟩)))⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01, he02, he12,
        nec_ordered hT hpsd hij hjk hik he12 (Or.inr (Or.inl ⟨h1a, h1b, h2a, h2b⟩))⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01, he02, he12,
        nec_ordered hT hpsd hij hjk hik he12
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1a, h1b, h2a, h2b⟩))))⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01, he02, he12,
        nec_ordered hT hpsd hij hjk hik he12
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1a, h1b, h2a, h2b⟩)))))⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01, he02, he12,
        nec_ordered hT hpsd hij hjk hik he12 (Or.inr (Or.inr (Or.inl ⟨h1a, h1b, h2a, h2b⟩)))⟩
    · exact ⟨i, k, j, hik, hjk.symm, hij, he02, he01, he21,
        nec_ordered hT hpsd hik hjk.symm hij he21
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2a, h2b, h1a, h1b⟩)))))⟩
    · exact ⟨i, j, k, hij, hjk, hik, he01, he02, he12,
        nec_ordered hT hpsd hij hjk hik he12
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1a, h1b, h2a, h2b⟩)))))⟩
  · rintro ⟨i, j, k, hij, hjk, hik, _he01, _he02, he12, hcond⟩
    let σ := permFin3 i j k hij hjk hik
    have hU : InHatSetE (T.reindex σ) := hT.reindex σ
    have hr4 : ∀ a b c d : Fin 3, (T.reindex σ) ![a, b, c, d] = T ![σ a, σ b, σ c, σ d] :=
      reindex_four_apply T σ
    have hU12 : (T.reindex σ) ![1, 1, 1, 2] * (T.reindex σ) ![1, 2, 2, 2] = 1 := by
      simp only [hr4, σ, permFin3_one, permFin3_two]; exact he12
    have hdiag := (pairDiag_one_iff_reindex hT.isSymmetric hij hjk hik).mpr
    have hoff := (offDiag_zero_iff_reindex hT.isSymmetric hij hjk hik).mpr
    refine (CubicTensor.isPosSemidef_reindex_iff T σ).mp ?_
    rcases hcond with ⟨h1, h2, h3, h4, ha_sub⟩ | hb | hc | hd
    · rcases ha_sub with ⟨hp0, hq0, hr0, hcc, ha01, hb01⟩ |
        ⟨hp1, hq0, hr0, hd0, hd1, hd2⟩ | ⟨hps, hq0, hr0, hcc, ha01, hb01, hsum⟩
      · obtain ⟨up, uq, ur⟩ := hoff ⟨hp0, hq0, hr0⟩
        exact suff_norm_a1 hU (by rw [hr4]; exact h1) (by rw [hr4]; exact h2)
          (by rw [hr4]; exact h3) (by rw [hr4]; exact h4) hU12 (by rw [hr4]; exact up)
          (by rw [hr4]; exact uq) (by rw [hr4]; exact ur) (by rw [hr4]; exact hcc)
          (by rw [hr4]; exact ha01) (by rw [hr4]; exact hb01)
      · obtain ⟨ua, uc, ub⟩ := hdiag ⟨hd0, hd1, hd2⟩
        exact suff_norm_a2_main hU (by rw [hr4]; exact h1) (by rw [hr4]; exact h2)
          (by rw [hr4]; exact h3) (by rw [hr4]; exact h4) hU12 (by rw [hr4]; exact hp1)
          (by rw [hr4]; exact hq0) (by rw [hr4]; exact hr0) (by rw [hr4]; exact ua)
          (by rw [hr4]; exact uc) (by rw [hr4]; exact ub)
      · exact suff_norm_a2_neg hU (by rw [hr4]; exact h1) (by rw [hr4]; exact h2)
          (by rw [hr4]; exact h3) (by rw [hr4]; exact h4) hU12
          (by simp only [hr4]; exact hps) (by rw [hr4]; exact hq0) (by rw [hr4]; exact hr0)
          (by rw [hr4]; exact hcc) (by rw [hr4]; exact ha01) (by rw [hr4]; exact hb01)
          (by simp only [hr4]; exact hsum)
    · rcases hb with ⟨hp0, hq0, hr0, h10, h20, h02, h01, ha1, hcc, hb01⟩
      obtain ⟨up, uq, ur⟩ := hoff ⟨hp0, hq0, hr0⟩
      exact suff_norm_b hU hU12 (by rw [hr4]; exact up) (by rw [hr4]; exact uq)
        (by rw [hr4]; exact ur) (by rw [hr4]; exact h10) (by rw [hr4]; exact h20)
        (by rw [hr4]; exact h02) (by rw [hr4]; exact h01) (by rw [hr4]; exact ha1)
        (by rw [hr4]; exact hcc) (by rw [hr4]; exact hb01)
    · rcases hc with ⟨h10, h20, hq0, hr0, hpab, hd0, hd1, hd2⟩
      obtain ⟨ua, uc, ub⟩ := hdiag ⟨hd0, hd1, hd2⟩
      exact suff_norm_c hU hU12 (by rw [hr4]; exact h10) (by rw [hr4]; exact h20)
        (by rw [hr4]; exact hq0) (by rw [hr4]; exact hr0) (by simp only [hr4]; exact hpab)
        (by rw [hr4]; exact ua) (by rw [hr4]; exact uc) (by rw [hr4]; exact ub)
    · rcases hd with ⟨h01, h02, h10r, h20q, hpcd, hsr, _, hd0, hd1, hd2⟩
      obtain ⟨ua, uc, ub⟩ := hdiag ⟨hd0, hd1, hd2⟩
      exact suff_norm_d hU hU12 (by rw [hr4]; exact h01) (by rw [hr4]; exact h02)
        (by simp only [hr4]; exact h10r) (by simp only [hr4]; exact h20q)
        (by simp only [hr4]; exact hpcd) (by simp only [hr4]; exact hsr)
        (by rw [hr4]; exact ua) (by rw [hr4]; exact uc) (by rw [hr4]; exact ub)

end Papers.arxiv_2503_03127
