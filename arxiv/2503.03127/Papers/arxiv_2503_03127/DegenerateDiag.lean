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
public import Papers.arxiv_2503_03127.ZeroPlusEdges

/-!
# Degenerate Two-Zero-Diagonal Symmetric Tensors (`cor5`) and Erratum 3

Formalization of Corollary `\label{cor5}` from Li Ye and Yisheng Song (`arXiv:2503.03127`,
`main.tex` lines 2644--2671), characterizing positive semidefiniteness for symmetric
`{-1, 0, 1}` tensors `T ∈ \mathcal{E}_{4,3}` having two zero diagonal entries (`t_{iiii} =
t_{jjjj} = 0`) and one unit diagonal entry (`t_{kkkk} = 1`), together with the counterexample
refuting the literal clause `(a_4)` condition.

## Main declarations

* `Papers.arxiv_2503_03127.cor5`: positive-semidefiniteness iff criterion.
* `Papers.arxiv_2503_03127.erratum3Counterexample`,
  `Papers.arxiv_2503_03127.erratum3Counterexample_inSetE`,
  `Papers.arxiv_2503_03127.erratum3Counterexample_diag`,
  `Papers.arxiv_2503_03127.erratum3Counterexample_isPosSemidef`: explicit PSD tensor with
  diagonal `(0, 0, 1)` and `t_{0122} = -1`, `t_{0022} = t_{1122} = 1`, `t_{0011} = 0`.
* `Papers.arxiv_2503_03127.cor5_literal_counterexample`,
  `Papers.arxiv_2503_03127.cor5_literal_not_iff`: formal refutations of the literal clause
  `(a_4)` in `\label{cor5}`.

## Source correspondence

* `main.tex` (`arXiv:2503.03127`, lines 2644--2671):
  - `\label{cor5}` -> `cor5`

## Formalization Notes

In `\label{cor5}`(a$_4$) (`main.tex`, line 2652), the condition
`Two of {t_{iijk}, t_{ijjk}, t_{ijkk}} are 0, the other one is 1 or -1, and t_{iijj} = t_{iikk} = 1
and t_{jjkk} ∈ {0, 1} with |t_{iijk}| = 1` omits valid PSD tensors whose unique nonzero mixed
entry is `t_{ijkk} = ±1` and `t_{iijj} = 0`, as witnessed by `erratum3Counterexample`. Quantifying
`(a_4)` over distinct indices `(a, b, c) : Fin 3` restores the iff characterization in `cor5`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private symmetry, normalization, and augmentation helpers -/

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

private lemma offDiag_one_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, k] = 1 ∧ T ![i, j, j, k] = 1 ∧ T ![i, j, k, k] = 1) ↔
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) := by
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

private lemma offDiag_two_neg_one_pos_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ((T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = 1) ∨
      (T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = 1 ∧ T ![i, j, k, k] = -1) ∨
      (T ![i, i, j, k] = 1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = -1)) ↔
    ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1)) := by
  have m01 : T ![1, 0, 0, 2] = T ![0, 0, 1, 2] :=
    perm_four hT ![0, 0, 1, 2] ![1, 0, 0, 2] (Equiv.swap 0 2)
      (funext fun x ↦ by fin_cases x <;> rfl)
  have m21 : T ![2, 1, 1, 0] = T ![0, 1, 1, 2] :=
    perm_four hT ![0, 1, 1, 2] ![2, 1, 1, 0] (Equiv.swap 0 3)
      (funext fun x ↦ by fin_cases x <;> rfl)
  rcases fin3_distinct_cases hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · tauto
  · rw [symm_iijk hT 0 1 2, symm_ikjj hT 0 1 2, ← symm_ikjj hT 0 2 1]; tauto
  · rw [symm_ijjk hT 0 1 2, m01, symm_swap01 hT 0 1 2 2]; tauto
  · rw [symm_swap23 hT 1 1 0 2, symm_ijjk hT 0 1 2, symm_swap23 hT 1 2 0 2,
      symm_swap12 hT 1 0 2 2, symm_swap01 hT 0 1 2 2, ← symm_ijkk hT 1 2 0]; tauto
  · rw [symm_ijkk hT 0 1 2, symm_swap01 hT 0 2 0 1, symm_swap12 hT 0 0 2 1, symm_iijk hT 0 1 2,
      symm_swap01 hT 0 2 1 1, symm_ikjj hT 0 1 2]; tauto
  · rw [symm_swap23 hT 2 2 0 1, symm_ijkk hT 0 1 2, m21, ← symm_ijkk hT 2 1 0,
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

private lemma zero_or_one_nonneg {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases ha with rfl | rfl <;> norm_num

private lemma diag_nonneg_of_two_zero_one {T : CubicTensor 4 3 ℝ}
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 0) (hk : T ![k, k, k, k] = 1) :
    ∀ a : Fin 3, 0 ≤ T ![a, a, a, a] := by
  intro a
  rcases fin3_distinct_cases hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> linarith

private lemma all_edges_zero_of_two_zero {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0)
    (h20 : T ![i, k, k, k] = 0) (h21 : T ![j, k, k, k] = 0) :
    ∀ u v : Fin 3, u ≠ v → T ![u, u, u, v] = 0 := by
  have e10 : T ![j, j, j, i] = 0 := by rw [← symm_ijjj hT]; exact h10
  have e20 : T ![k, k, k, i] = 0 := by rw [← symm_ijjj hT]; exact h20
  have e21 : T ![k, k, k, j] = 0 := by rw [← symm_ijjj hT]; exact h21
  intro u v huv
  rcases fin3_distinct_cases hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | assumption

private def addDiag01 (U : CubicTensor 4 3 ℝ) : CubicTensor 4 3 ℝ := fun idx ↦
  if (∀ a : Fin 4, idx a = 0) ∨ (∀ a : Fin 4, idx a = 1) then U idx + 1 else U idx

private lemma addDiag01_isSymmetric {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    (addDiag01 U).IsSymmetric := by
  intro π idx
  have h0 : (∀ a : Fin 4, idx (π a) = 0) ↔ ∀ a : Fin 4, idx a = 0 :=
    ⟨fun h a ↦ by simpa using h (π.symm a), fun h a ↦ h (π a)⟩
  have h1 : (∀ a : Fin 4, idx (π a) = 1) ↔ ∀ a : Fin 4, idx a = 1 :=
    ⟨fun h a ↦ by simpa using h (π.symm a), fun h a ↦ h (π a)⟩
  simp only [addDiag01, Function.comp_apply, h0, h1, hU π idx]

private lemma addDiag01_apply_ne {U : CubicTensor 4 3 ℝ} {idx : Fin 4 → Fin 3}
    (h0 : ¬ ∀ a : Fin 4, idx a = 0) (h1 : ¬ ∀ a : Fin 4, idx a = 1) :
    addDiag01 U idx = U idx := by
  simp [addDiag01, h0, h1]

private lemma addDiag01_inHatSetE {U : CubicTensor 4 3 ℝ} (hU : InSetE U)
    (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 0) (h2 : U ![2, 2, 2, 2] = 1) :
    InHatSetE (addDiag01 U) := by
  refine ⟨⟨addDiag01_isSymmetric hU.isSymmetric, fun idx ↦ ?_⟩, fun i ↦ ?_⟩
  · by_cases c0 : ∀ a : Fin 4, idx a = 0
    · have hid : idx = ![0, 0, 0, 0] := funext fun a ↦ by fin_cases a <;> exact c0 _
      have ha : addDiag01 U idx = U idx + 1 := by
        dsimp [addDiag01]; split_ifs with h
        · rfl
        · exact absurd (Or.inl c0) h
      rw [ha, hid, h0, zero_add]; exact Or.inr (Or.inr rfl)
    · by_cases c1 : ∀ a : Fin 4, idx a = 1
      · have hid : idx = ![1, 1, 1, 1] := funext fun a ↦ by fin_cases a <;> exact c1 _
        have ha : addDiag01 U idx = U idx + 1 := by
          dsimp [addDiag01]; split_ifs with h
          · rfl
          · exact absurd (Or.inr c1) h
        rw [ha, hid, h1, zero_add]; exact Or.inr (Or.inr rfl)
      · rw [addDiag01_apply_ne c0 c1]; exact hU.entry_mem idx
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have h0a : addDiag01 U (fun _ ↦ 0) = U (fun _ ↦ 0) + 1 := by simp [addDiag01]
      rw [h0a, ← diag_eq_apply_const U 0, h0, zero_add]
    · have h1a : addDiag01 U (fun _ ↦ 1) = U (fun _ ↦ 1) + 1 := by simp [addDiag01]
      rw [h1a, ← diag_eq_apply_const U 1, h1, zero_add]
    · rw [addDiag01_apply_ne (fun h ↦ absurd (h 0) (by decide))
        (fun h ↦ absurd (h 0) (by decide)), ← diag_eq_apply_const U 2, h2]

private lemma addDiag01_homogForm {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 0) (x : Fin 3 → ℝ) :
    (addDiag01 U).homogForm x = U.homogForm x + x 0 ^ 4 + x 1 ^ 4 := by
  have hsym := addDiag01_isSymmetric hU
  rw [homogForm_three_eq (addDiag01 U) x, homogForm_three_eval hsym,
    homogForm_three_eq U x, homogForm_three_eval hU]
  have f0 : (∀ a : Fin 4, (![0, 0, 0, 0] : Fin 4 → Fin 3) a = 0) := fun a ↦ by
    fin_cases a <;> rfl
  have f1 : (∀ a : Fin 4, (![1, 1, 1, 1] : Fin 4 → Fin 3) a = 1) := fun a ↦ by
    fin_cases a <;> rfl
  have d0 : addDiag01 U ![0, 0, 0, 0] = 1 := by
    dsimp [addDiag01]; split_ifs with h
    · rw [h0, zero_add]
    · exact absurd (Or.inl f0) h
  have d1 : addDiag01 U ![1, 1, 1, 1] = 1 := by
    dsimp [addDiag01]; split_ifs with h
    · rw [h1, zero_add]
    · exact absurd (Or.inr f1) h
  have d2 : addDiag01 U ![2, 2, 2, 2] = U ![2, 2, 2, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 0) (fun h ↦ by simpa using h 0)
  have e01 : addDiag01 U ![0, 0, 0, 1] = U ![0, 0, 0, 1] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 3) (fun h ↦ by simpa using h 0)
  have e02 : addDiag01 U ![0, 0, 0, 2] = U ![0, 0, 0, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 3) (fun h ↦ by simpa using h 0)
  have e10 : addDiag01 U ![0, 1, 1, 1] = U ![0, 1, 1, 1] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 1) (fun h ↦ by simpa using h 0)
  have e12 : addDiag01 U ![1, 1, 1, 2] = U ![1, 1, 1, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 0) (fun h ↦ by simpa using h 3)
  have e20 : addDiag01 U ![0, 2, 2, 2] = U ![0, 2, 2, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 1) (fun h ↦ by simpa using h 0)
  have e21 : addDiag01 U ![1, 2, 2, 2] = U ![1, 2, 2, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 0) (fun h ↦ by simpa using h 1)
  have p01 : addDiag01 U ![0, 0, 1, 1] = U ![0, 0, 1, 1] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 2) (fun h ↦ by simpa using h 0)
  have p02 : addDiag01 U ![0, 0, 2, 2] = U ![0, 0, 2, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 2) (fun h ↦ by simpa using h 0)
  have p12 : addDiag01 U ![1, 1, 2, 2] = U ![1, 1, 2, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 0) (fun h ↦ by simpa using h 2)
  have m0 : addDiag01 U ![0, 0, 1, 2] = U ![0, 0, 1, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 2) (fun h ↦ by simpa using h 0)
  have m1 : addDiag01 U ![0, 1, 1, 2] = U ![0, 1, 1, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 1) (fun h ↦ by simpa using h 0)
  have m2 : addDiag01 U ![0, 1, 2, 2] = U ![0, 1, 2, 2] :=
    addDiag01_apply_ne (fun h ↦ by simpa using h 1) (fun h ↦ by simpa using h 0)
  rw [d0, d1, d2, e01, e02, e10, e12, e20, e21, p01, p02, p12, m0, m1, m2, h0, h1]
  ring

private lemma addDiag01_isPosDef {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (hpsd : U.IsPosSemidef) (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 0)
    (h2 : U ![2, 2, 2, 2] = 1) : (addDiag01 U).IsPosDef := by
  intro x hx
  rw [addDiag01_homogForm hU h0 h1]
  by_cases hx0 : x 0 = 0
  · by_cases hx1 : x 1 = 0
    · have hx2 : x 2 ≠ 0 := fun e ↦ hx (funext fun k ↦ by fin_cases k <;> assumption)
      have hU2 : U.homogForm x = x 2 ^ 4 := by
        rw [homogForm_three_eq U x, homogForm_three_eval hU, hx0, hx1, h2]; ring
      rw [hU2, hx0, hx1]; positivity
    · have h04 : 0 ≤ x 0 ^ 4 := by positivity
      have h14 : 0 < x 1 ^ 4 := by positivity
      linarith [hpsd x]
  · have h04 : 0 < x 0 ^ 4 := by positivity
    have h14 : 0 ≤ x 1 ^ 4 := by positivity
    linarith [hpsd x]

private lemma cor5_reindexed_form {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 0) (h2 : U ![2, 2, 2, 2] = 1)
    (e01 : U ![0, 0, 0, 1] = 0) (e02 : U ![0, 0, 0, 2] = 0)
    (e10 : U ![0, 1, 1, 1] = 0) (e12 : U ![1, 1, 1, 2] = 0) (x : Fin 3 → ℝ) :
    U.homogForm x = x 2 ^ 4 + 4 * U ![0, 2, 2, 2] * x 0 * x 2 ^ 3 +
      4 * U ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
      6 * (U ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        U ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) +
      12 * (U ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + U ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        U ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
  rw [homogForm_three_eq U x, homogForm_three_eval hU, h0, h1, h2, e01, e02, e10, e12]
  ring

private lemma addDiag01_homogForm_zero_edge {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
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

private lemma cor5_suff_a {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 0) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0)
    (h20 : T ![i, k, k, k] = 0) (h21 : T ![j, k, k, k] = 0)
    (ha : (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
        T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
        (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
        (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
      (((T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = 1) ∨
        (T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = 1 ∧ T ![i, j, k, k] = -1) ∨
        (T ![i, i, j, k] = 1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = -1)) ∧
        T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
      (∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        (T ![a, a, b, c] = -1 ∨ T ![a, a, b, c] = 1) ∧
        T ![a, b, b, c] = 0 ∧ T ![a, b, c, c] = 0 ∧
        T ![a, a, b, b] = 1 ∧ T ![a, a, c, c] = 1 ∧
        (T ![b, b, c, c] = 0 ∨ T ![b, b, c, c] = 1))) : T.IsPosSemidef := by
  have hs := hT.isSymmetric
  have hd := diag_nonneg_of_two_zero_one hij hjk hik hi hj hk
  have he := all_edges_zero_of_two_zero hs hij hjk hik h01 h02 h10 h12 h20 h21
  have hdiag_nn : ∀ x : Fin 3 → ℝ, 0 ≤ T ![0, 0, 0, 0] * x 0 ^ 4 +
      T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 := fun x ↦ by
    have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; positivity
  rcases ha with ⟨m0, m1, m2, d0, d1, d2⟩ | ⟨m0, m1, m2, d0, d1, d2⟩ |
      ⟨hm, d0, d1, d2⟩ | ⟨a, b, c, hab, hbc, hac, ma, mb, mc, pab, pac, pbc⟩
  · intro x
    obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mp ⟨d0, d1, d2⟩
    rw [← addDiag01_homogForm_zero_edge hs he x, p0, p1, p2, m0, m1, m2]
    linarith [hdiag_nn x, sq_nonneg (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)]
  · intro x
    have h01' : 0 ≤ T ![0, 0, 1, 1] := by
      rcases fin3_distinct_cases hij hjk hik with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        first | exact zero_or_one_nonneg d0 | exact zero_or_one_nonneg d1 |
          exact zero_or_one_nonneg d2 | (rw [symm_iijj hs]; exact zero_or_one_nonneg d0) |
          (rw [symm_iijj hs]; exact zero_or_one_nonneg d1) |
          (rw [symm_iijj hs]; exact zero_or_one_nonneg d2)
    have h02' : 0 ≤ T ![0, 0, 2, 2] := by
      rcases fin3_distinct_cases hij hjk hik with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        first | exact zero_or_one_nonneg d0 | exact zero_or_one_nonneg d1 |
          exact zero_or_one_nonneg d2 | (rw [symm_iijj hs]; exact zero_or_one_nonneg d0) |
          (rw [symm_iijj hs]; exact zero_or_one_nonneg d1) |
          (rw [symm_iijj hs]; exact zero_or_one_nonneg d2)
    have h12' : 0 ≤ T ![1, 1, 2, 2] := by
      rcases fin3_distinct_cases hij hjk hik with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        first | exact zero_or_one_nonneg d0 | exact zero_or_one_nonneg d1 |
          exact zero_or_one_nonneg d2 | (rw [symm_iijj hs]; exact zero_or_one_nonneg d0) |
          (rw [symm_iijj hs]; exact zero_or_one_nonneg d1) |
          (rw [symm_iijj hs]; exact zero_or_one_nonneg d2)
    rw [← addDiag01_homogForm_zero_edge hs he x, m0, m1, m2]
    linarith [hdiag_nn x, show 0 ≤ 6 * (T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 +
      T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 + T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) by positivity]
  · intro x
    obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mp ⟨d0, d1, d2⟩
    obtain hm' := (offDiag_two_neg_one_pos_iff_reindex hs hij hjk hik).mp hm
    rw [← addDiag01_homogForm_zero_edge hs he x, p0, p1, p2]
    rcases hm' with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
      rw [e0, e1, e2]
    · linarith [hdiag_nn x, sq_nonneg (x 0 * x 1 + x 0 * x 2 - x 1 * x 2)]
    · linarith [hdiag_nn x, sq_nonneg (x 0 * x 1 - x 0 * x 2 + x 1 * x 2)]
    · linarith [hdiag_nn x, sq_nonneg (-x 0 * x 1 + x 0 * x 2 + x 1 * x 2)]
  · let σ := permFin3 a b c hab hbc hac
    refine (CubicTensor.isPosSemidef_reindex_iff T σ).mp fun x ↦ ?_
    have hU := hs.reindex σ
    have r4 := reindex_four_apply T σ
    have heU : ∀ u v : Fin 3, u ≠ v → (T.reindex σ) ![u, u, u, v] = 0 := fun u v huv ↦ by
      rw [r4]; exact he (σ u) (σ v) (σ.injective.ne huv)
    rw [← addDiag01_homogForm_zero_edge hU heU x]
    rw [r4, r4, r4, r4, r4, r4, r4, r4, r4, permFin3_zero, permFin3_one, permFin3_two,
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

private lemma cor5_suff_b {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 0) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0)
    (h21 : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) (h20 : T ![i, k, k, k] = 0)
    (hb : (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
        (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
      ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
        T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) :
    T.IsPosSemidef := by
  have hs := hT.isSymmetric
  let σ := permFin3 i j k hij hjk hik
  refine (CubicTensor.isPosSemidef_reindex_iff T σ).mp fun x ↦ ?_
  have hU := hs.reindex σ
  have r4 := reindex_four_apply T σ
  rw [cor5_reindexed_form hU (by rw [r4]; exact hi) (by rw [r4]; exact hj) (by rw [r4]; exact hk)
    (by rw [r4]; exact h01) (by rw [r4]; exact h02) (by rw [r4]; exact h10)
    (by rw [r4]; exact h12), r4, r4, r4, r4, r4, r4, r4, r4,
    permFin3_zero, permFin3_one, permFin3_two, h20]
  have hsqb := sq_eq_one_of_or h21
  rcases hb with ⟨m0, m1, m2, p12, p02, p01⟩ | ⟨m0, m2, m1, p0, p1, p2⟩
  · obtain ⟨z0, z1, z2⟩ := (offDiag_zero_iff_reindex hs hij hjk hik).mpr ⟨m0, m1, m2⟩
    have hp01 := zero_or_one_nonneg p01
    have hp02 := zero_or_one_nonneg p02
    rw [z0, z1, z2, p12]
    have heq : x 2 ^ 4 + 4 * 0 * x 0 * x 2 ^ 3 + 4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
        6 * (T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 +
          1 * x 1 ^ 2 * x 2 ^ 2) + 12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
          0 * x 0 * x 1 * x 2 ^ 2) =
        (x 2 ^ 2 + 2 * T ![j, k, k, k] * x 1 * x 2) ^ 2 + 2 * x 1 ^ 2 * x 2 ^ 2 +
          6 * T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + 6 * T ![i, i, k, k] * x 0 ^ 2 * x 2 ^ 2 -
          4 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 - 1) := by ring
    rw [heq, hsqb, sub_self, mul_zero, sub_zero]; positivity
  · obtain ⟨d0, d1, d2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mpr ⟨p0, p1, p2⟩
    have hsqm := sq_eq_one_of_or m0
    rw [d0, d1, d2, m1, m2]
    have heq : x 2 ^ 4 + 4 * 0 * x 0 * x 2 ^ 3 + 4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
        6 * (1 * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 + 1 * x 1 ^ 2 * x 2 ^ 2) +
        12 * (T ![i, i, j, k] * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
          0 * x 0 * x 1 * x 2 ^ 2) =
        (x 2 ^ 2 + 2 * T ![j, k, k, k] * x 1 * x 2) ^ 2 + 2 * x 1 ^ 2 * x 2 ^ 2 +
          6 * x 0 ^ 2 * (x 1 + T ![i, i, j, k] * x 2) ^ 2 -
          4 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 - 1) -
          6 * x 0 ^ 2 * x 2 ^ 2 * (T ![i, i, j, k] ^ 2 - 1) := by ring
    rw [heq, hsqb, hsqm]; norm_num; positivity

private lemma cor5_suff_c {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : T ![i, i, i, i] = 0) (hj : T ![j, j, j, j] = 0) (hk : T ![k, k, k, k] = 1)
    (h01 : T ![i, i, i, j] = 0) (h02 : T ![i, i, i, k] = 0)
    (h10 : T ![i, j, j, j] = 0) (h12 : T ![j, j, j, k] = 0)
    (h20 : T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1)
    (h21 : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1)
    (hprod : T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1)
    (p02 : T ![i, i, k, k] = 1) (p12 : T ![j, j, k, k] = 1)
    (m0 : T ![i, i, j, k] = 0) (m1 : T ![i, j, j, k] = 0)
    (p01 : T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) : T.IsPosSemidef := by
  let σ := permFin3 i j k hij hjk hik
  refine (CubicTensor.isPosSemidef_reindex_iff T σ).mp fun x ↦ ?_
  have hU := hT.isSymmetric.reindex σ
  have r4 := reindex_four_apply T σ
  rw [cor5_reindexed_form hU (by rw [r4]; exact hi) (by rw [r4]; exact hj) (by rw [r4]; exact hk)
    (by rw [r4]; exact h01) (by rw [r4]; exact h02) (by rw [r4]; exact h10)
    (by rw [r4]; exact h12), r4, r4, r4, r4, r4, r4, r4, r4,
    permFin3_zero, permFin3_one, permFin3_two, p02, p12, m0, m1]
  have hsqa := sq_eq_one_of_or h20; have hsqb := sq_eq_one_of_or h21
  have hm2 : T ![i, j, k, k] = T ![i, k, k, k] * T ![j, k, k, k] := by
    linear_combination T ![i, k, k, k] * T ![j, k, k, k] * hprod -
      T ![i, j, k, k] * T ![j, k, k, k] ^ 2 * hsqa - T ![i, j, k, k] * hsqb
  have hp01 := zero_or_one_nonneg p01
  rw [hm2]
  have heq : x 2 ^ 4 + 4 * T ![i, k, k, k] * x 0 * x 2 ^ 3 +
      4 * T ![j, k, k, k] * x 1 * x 2 ^ 3 +
      6 * (T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 + 1 * x 0 ^ 2 * x 2 ^ 2 +
        1 * x 1 ^ 2 * x 2 ^ 2) + 12 * (0 * x 0 ^ 2 * x 1 * x 2 + 0 * x 0 * x 1 ^ 2 * x 2 +
        T ![i, k, k, k] * T ![j, k, k, k] * x 0 * x 1 * x 2 ^ 2) =
      (x 2 ^ 2 + 2 * T ![i, k, k, k] * x 0 * x 2 + 2 * T ![j, k, k, k] * x 1 * x 2) ^ 2 +
        2 * (x 0 * x 2 + T ![i, k, k, k] * T ![j, k, k, k] * x 1 * x 2) ^ 2 +
        6 * T ![i, i, j, j] * x 0 ^ 2 * x 1 ^ 2 -
        4 * x 0 ^ 2 * x 2 ^ 2 * (T ![i, k, k, k] ^ 2 - 1) -
        2 * x 1 ^ 2 * x 2 ^ 2 * (T ![j, k, k, k] ^ 2 * T ![i, k, k, k] ^ 2 +
          2 * T ![j, k, k, k] ^ 2 - 3) := by ring
  rw [heq, hsqa, hsqb]; norm_num; positivity

private lemma addDiag01_reindex_swap01 (U : CubicTensor 4 3 ℝ) :
    addDiag01 (U.reindex (Equiv.swap (0 : Fin 3) 1)) =
      (addDiag01 U).reindex (Equiv.swap (0 : Fin 3) 1) := by
  funext idx
  simp only [addDiag01, CubicTensor.reindex_apply, Function.comp_apply]
  have sw0 : ∀ y : Fin 3, Equiv.swap (0 : Fin 3) 1 y = 0 ↔ y = 1 := fun y ↦ by
    fin_cases y <;> decide
  have sw1 : ∀ y : Fin 3, Equiv.swap (0 : Fin 3) 1 y = 1 ↔ y = 0 := fun y ↦ by
    fin_cases y <;> decide
  have h0 : (∀ a : Fin 4, Equiv.swap (0 : Fin 3) 1 (idx a) = 0) ↔ ∀ a : Fin 4, idx a = 1 :=
    forall_congr' fun a ↦ sw0 (idx a)
  have h1 : (∀ a : Fin 4, Equiv.swap (0 : Fin 3) 1 (idx a) = 1) ↔ ∀ a : Fin 4, idx a = 0 :=
    forall_congr' fun a ↦ sw1 (idx a)
  simp only [h0, h1, or_comm]

private lemma th3_10Condition_reindex {W : CubicTensor 4 3 ℝ} (hW : W.IsSymmetric)
    (τ : Equiv.Perm (Fin 3)) (hc : Th3_10Condition W) : Th3_10Condition (W.reindex τ) := by
  rcases hc with ⟨i', j', k', hij', hjk', hik', hm01, hm12, hm02, hs12, hs02, hs01, ha', hsub⟩
  have hr : ∀ a b c d : Fin 3,
      (W.reindex τ) ![τ.symm a, τ.symm b, τ.symm c, τ.symm d] = W ![a, b, c, d] :=
    fun a b c d ↦ by simp only [reindex_four_apply, Equiv.apply_symm_apply]
  have hoff :
      ((W.reindex τ) ![0, 0, 1, 2] = 0 ∧ (W.reindex τ) ![0, 1, 1, 2] = 0 ∧
        (W.reindex τ) ![0, 1, 2, 2] = 0) ↔
      (W ![0, 0, 1, 2] = 0 ∧ W ![0, 1, 1, 2] = 0 ∧ W ![0, 1, 2, 2] = 0) := by
    simp only [reindex_four_apply]
    exact offDiag_zero_iff_reindex hW (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (τ.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have hpair :
      ((W.reindex τ) ![0, 0, 1, 1] = 1 ∧ (W.reindex τ) ![1, 1, 2, 2] = 1 ∧
        (W.reindex τ) ![0, 0, 2, 2] = 1) ↔
      (W ![0, 0, 1, 1] = 1 ∧ W ![1, 1, 2, 2] = 1 ∧ W ![0, 0, 2, 2] = 1) := by
    simp only [reindex_four_apply]
    exact pairDiag_one_iff_reindex hW (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (τ.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  refine ⟨τ.symm i', τ.symm j', τ.symm k', τ.symm.injective.ne hij',
    τ.symm.injective.ne hjk', τ.symm.injective.ne hik', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hr] using hm01
  · simpa only [hr] using hm12
  · simpa only [hr] using hm02
  · simpa only [hr] using hs12
  · simpa only [hr] using hs02
  · simpa only [hr] using hs01
  · simpa only [hr] using ha'
  · rcases hsub with ⟨z0, z1, z2, p1, p2, p3⟩ | ⟨c0, c1, d0, d1, d2⟩ |
        ⟨c0, c1, c2, d0, d1, d2⟩ | ⟨c0, c1, c2, d0, d1, d2⟩
    · exact Or.inl ⟨(hoff.mpr ⟨z0, z1, z2⟩).1, (hoff.mpr ⟨z0, z1, z2⟩).2.1,
        (hoff.mpr ⟨z0, z1, z2⟩).2.2, by simpa only [hr] using p1, by simpa only [hr] using p2,
        by simpa only [hr] using p3⟩
    · exact Or.inr (Or.inl ⟨by simpa only [hr] using c0, by simpa only [hr] using c1,
        (hpair.mpr ⟨d0, d1, d2⟩).1, (hpair.mpr ⟨d0, d1, d2⟩).2.1,
        (hpair.mpr ⟨d0, d1, d2⟩).2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simpa only [hr] using c0, by simpa only [hr] using c1,
        by simpa only [hr] using c2, (hpair.mpr ⟨d0, d1, d2⟩).1, (hpair.mpr ⟨d0, d1, d2⟩).2.1,
        (hpair.mpr ⟨d0, d1, d2⟩).2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simpa only [hr] using c0, by simpa only [hr] using c1,
        by simpa only [hr] using c2, (hpair.mpr ⟨d0, d1, d2⟩).1, (hpair.mpr ⟨d0, d1, d2⟩).2.1,
        (hpair.mpr ⟨d0, d1, d2⟩).2.2⟩))

private lemma cor5_nec_one_edge {U : CubicTensor 4 3 ℝ} (hU : InSetE U) (hpsd : U.IsPosSemidef)
    (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 0) (h2 : U ![2, 2, 2, 2] = 1)
    (e01 : U ![0, 0, 0, 1] = 0) (e02 : U ![0, 0, 0, 2] = 0)
    (e10 : U ![0, 1, 1, 1] = 0) (e12 : U ![1, 1, 1, 2] = 0)
    (e20 : U ![0, 2, 2, 2] = 0) (e21 : U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1)
    (hc10 : Th3_10Condition (addDiag01 U)) :
    (U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 0 ∧
      U ![1, 1, 2, 2] = 1 ∧ (U ![0, 0, 2, 2] = 0 ∨ U ![0, 0, 2, 2] = 1) ∧
      (U ![0, 0, 1, 1] = 0 ∨ U ![0, 0, 1, 1] = 1)) ∨
    ((U ![0, 0, 1, 2] = -1 ∨ U ![0, 0, 1, 2] = 1) ∧
      U ![0, 1, 2, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧
      U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1) := by
  have hs := hU.isSymmetric
  have rne : ∀ {a b c d : Fin 3} (u v : Fin 4), ![a, b, c, d] u ≠ ![a, b, c, d] v →
      addDiag01 U ![a, b, c, d] = U ![a, b, c, d] := fun u v huv ↦
    addDiag01_apply_ne (fun h ↦ huv (by rw [h u, h v])) (fun h ↦ huv (by rw [h u, h v]))
  have r12 : U ![2, 2, 2, 1] = U ![1, 2, 2, 2] := (symm_ijjj hs 1 2).symm
  have r02 : U ![2, 2, 2, 0] = U ![0, 2, 2, 2] := (symm_ijjj hs 0 2).symm
  have r01 : U ![1, 1, 1, 0] = U ![0, 1, 1, 1] := (symm_ijjj hs 0 1).symm
  rcases hc10 with ⟨i', j', k', hij', hjk', hik', _, _, _, _, _, _, ha', hc'⟩
  have hij_eq : i' = 2 ∧ j' = 1 ∧ k' = 0 := by
    have ha'' : U ![i', i', i', j'] = -1 ∨ U ![i', i', i', j'] = 1 := by
      rwa [rne 0 3 hij'] at ha'
    rcases fin3_distinct_cases hij' hjk' hik' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | exact ⟨rfl, rfl, rfl⟩ |
        (exfalso; rcases ha'' with ha'' | ha'' <;>
          simp only [e01, e02, e10, e12, r01, r02, e20] at ha'' <;> norm_num at ha'')
  rcases hij_eq with ⟨rfl, rfl, rfl⟩
  have hm0_eq : U ![2, 2, 1, 0] = U ![0, 1, 2, 2] := by
    rw [symm_ijkk hs, symm_swap01 hs 0 1 2 2]
  have hm1_eq : U ![2, 1, 1, 0] = U ![0, 1, 1, 2] :=
    perm_four hs ![0, 1, 1, 2] ![2, 1, 1, 0] (Equiv.swap 0 3)
      (funext fun a ↦ by fin_cases a <;> rfl)
  have hm2_eq : U ![2, 1, 0, 0] = U ![0, 0, 1, 2] :=
    perm_four hs ![0, 0, 1, 2] ![2, 1, 0, 0] (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2)
      (funext fun a ↦ by fin_cases a <;> rfl)
  have hp01_eq : U ![2, 2, 1, 1] = U ![1, 1, 2, 2] := symm_iijj hs 1 2
  have hp02_eq : U ![2, 2, 0, 0] = U ![0, 0, 2, 2] := symm_iijj hs 0 2
  have hp12_eq : U ![1, 1, 0, 0] = U ![0, 0, 1, 1] := symm_iijj hs 0 1
  rcases hc' with ⟨z0, z1, z2, p12, p02, p01⟩ | ⟨hm2, hprod, d0, d1, d2⟩ |
      ⟨hm2, hm0, hm1, d0, d1, d2⟩ | ⟨hm0, hm2, hm1, d0, d1, d2⟩
  · rw [rne 0 2 (by decide)] at z0
    rw [rne 0 1 (by decide)] at z1 z2
    rw [rne 0 2 (by decide), hp01_eq] at p12
    rw [rne 0 2 (by decide), hp02_eq] at p02
    rw [rne 0 2 (by decide), hp12_eq] at p01
    exact Or.inl ⟨z0, z1, z2, p12, p02, p01⟩
  · exfalso
    rw [rne 0 1 (by decide), hm2_eq] at hm2
    rw [rne 0 2 (by decide), rne 0 1 (by decide), rne 0 3 (by decide),
      hm0_eq, hm1_eq, r12] at hprod
    rw [rne 0 2 (by decide)] at d0 d1 d2
    have hneg : U.homogForm ![-U ![0, 1, 2, 2], 1, U ![1, 2, 2, 2]] = -1 := by
      rw [cor5_reindexed_form hs h0 h1 h2 e01 e02 e10 e12, e20, d0, d2, d1, hm2]
      have hsq0 : U ![0, 1, 2, 2] ^ 2 = 1 :=
        hU.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hprod
      have hsq1 : U ![0, 1, 1, 2] ^ 2 = 1 :=
        hU.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hprod
      rcases e21 with b | b <;> rcases sq_eq_one_iff.mp hsq0 with m0 | m0 <;>
        rcases sq_eq_one_iff.mp hsq1 with m1 | m1
      all_goals
        simp only [b, m0, m1] at hprod ⊢
        first | (norm_num at hprod; done) | norm_num
    exact not_isPosSemidef_of_homogForm_neg (by rw [hneg]; norm_num) hpsd
  · rw [rne 0 1 (by decide), hm2_eq] at hm2
    rw [rne 0 2 (by decide), hm0_eq] at hm0
    rw [rne 0 1 (by decide), hm1_eq] at hm1
    rw [rne 0 2 (by decide)] at d0 d1 d2
    exact Or.inr ⟨hm2, hm0, hm1, d0, d1, d2⟩
  · exfalso
    rw [rne 0 2 (by decide), hm0_eq] at hm0
    rw [rne 0 1 (by decide), hm2_eq] at hm2
    rw [rne 0 1 (by decide), hm1_eq] at hm1
    rw [rne 0 2 (by decide)] at d0 d1 d2
    have hneg : U.homogForm ![U ![1, 2, 2, 2] * U ![0, 1, 1, 2], 2, -U ![1, 2, 2, 2]] = -1 := by
      rw [cor5_reindexed_form hs h0 h1 h2 e01 e02 e10 e12, e20, d0, d2, d1, hm0, hm2]
      rcases e21 with b | b <;> rcases hm1 with m1 | m1 <;> simp only [b, m1] <;> norm_num
    exact not_isPosSemidef_of_homogForm_neg (by rw [hneg]; norm_num) hpsd

/-- Corollary `\label{cor5}`: positive-semidefiniteness characterization for
`T ∈ \mathcal{E}_{4,3}` having two zero diagonal entries (`t_{iiii} = t_{jjjj} = 0`) and one
unit diagonal entry (`t_{kkkk} = 1`). Clause `(a_4)` is quantified over distinct indices
`(a, b, c) : Fin 3`. -/
theorem cor5 {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    (hdiag : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 0 ∧ T ![k, k, k, k] = 1) :
    T.IsPosSemidef ↔
      ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 0 ∧ T ![k, k, k, k] = 1 ∧
        T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧
        T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
        ((T ![i, k, k, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
          ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
            T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
           (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
            (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
            (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
            (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
           (((T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = 1) ∨
             (T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = 1 ∧ T ![i, j, k, k] = -1) ∨
             (T ![i, i, j, k] = 1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = -1)) ∧
            T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
           (∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
             (T ![a, a, b, c] = -1 ∨ T ![a, a, b, c] = 1) ∧
             T ![a, b, b, c] = 0 ∧ T ![a, b, c, c] = 0 ∧
             T ![a, a, b, b] = 1 ∧ T ![a, a, c, c] = 1 ∧
             (T ![b, b, c, c] = 0 ∨ T ![b, b, c, c] = 1)))) ∨
         ((T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, k, k, k] = 0 ∧
          ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
            T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
            (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
           ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
            T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
            T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
         ((T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧
          (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧
          T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧
          T ![i, i, k, k] = 1 ∧ T ![j, j, k, k] = 1 ∧
          T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1))) := by
  have hs := hT.isSymmetric
  constructor
  · intro hpsd
    rcases hdiag with ⟨i, j, k, hij, hjk, hik, hi, hj, hk⟩
    have di : T (fun _ ↦ i) = 0 := by rw [← diag_eq_apply_const T i]; exact hi
    have dj : T (fun _ ↦ j) = 0 := by rw [← diag_eq_apply_const T j]; exact hj
    obtain ⟨h01, _⟩ := eq_zero_and_zero_or_one_of_diag_eq_zero hT hpsd di
    obtain ⟨h02, _⟩ := eq_zero_and_zero_or_one_of_diag_eq_zero hT hpsd di
    obtain ⟨h10', _⟩ := eq_zero_and_zero_or_one_of_diag_eq_zero hT hpsd dj
    obtain ⟨h12, _⟩ := eq_zero_and_zero_or_one_of_diag_eq_zero hT hpsd dj
    have h10 : T ![i, j, j, j] = 0 := by rw [symm_ijjj hs]; exact h10'
    let σ := permFin3 i j k hij hjk hik
    let U := T.reindex σ
    have hU : InSetE U := hT.reindex σ
    have hUpsd : U.IsPosSemidef := (CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd
    have r4 : ∀ a b c d : Fin 3, U ![a, b, c, d] = T ![σ a, σ b, σ c, σ d] :=
      reindex_four_apply T σ
    have hu0 : U ![0, 0, 0, 0] = 0 := by
      rw [r4, permFin3_zero]; exact hi
    have hu1 : U ![1, 1, 1, 1] = 0 := by
      rw [r4, permFin3_one]; exact hj
    have hu2 : U ![2, 2, 2, 2] = 1 := by
      rw [r4, permFin3_two]; exact hk
    have ue01 : U ![0, 0, 0, 1] = 0 := by
      rw [r4, permFin3_zero, permFin3_one]; exact h01
    have ue02 : U ![0, 0, 0, 2] = 0 := by
      rw [r4, permFin3_zero, permFin3_two]; exact h02
    have ue10 : U ![0, 1, 1, 1] = 0 := by
      rw [r4, permFin3_zero, permFin3_one]; exact h10
    have ue12 : U ![1, 1, 1, 2] = 0 := by
      rw [r4, permFin3_one, permFin3_two]; exact h12
    have ue10' : U ![1, 1, 1, 0] = 0 := (symm_ijjj hU.isSymmetric 0 1).symm.trans ue10
    have ue20' : U ![2, 0, 0, 0] = 0 := (symm_ijjj hU.isSymmetric 2 0).trans ue02
    have ue21' : U ![2, 1, 1, 1] = 0 := (symm_ijjj hU.isSymmetric 2 1).trans ue12
    have hU₁ : InHatSetE (addDiag01 U) := addDiag01_inHatSetE hU hu0 hu1 hu2
    have hU₁pd : (addDiag01 U).IsPosDef := addDiag01_isPosDef hU.isSymmetric hUpsd hu0 hu1 hu2
    have rne : ∀ {a b c d : Fin 3} (u v : Fin 4), ![a, b, c, d] u ≠ ![a, b, c, d] v →
        addDiag01 U ![a, b, c, d] = U ![a, b, c, d] := fun u v huv ↦
      addDiag01_apply_ne (fun h ↦ huv (by rw [h u, h v])) (fun h ↦ huv (by rw [h u, h v]))
    have hedge : ∀ a b : Fin 3, a ≠ b →
        addDiag01 U ![a, a, a, b] * addDiag01 U ![a, b, b, b] = 0 := by
      intro a b hab
      rw [rne 0 3 hab, rne 0 3 hab]
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | simp [ue01, ue02, ue10, ue12, ue10', ue20', ue21']
    rcases (cor2 hU₁ hedge).mp hU₁pd with hc1 | hc8 | hc9 | hc10
    · rcases hc1 with ⟨hedge0, hd1⟩
      have h20 : T ![i, k, k, k] = 0 := by
        have := hedge0 2 0 (by decide)
        rw [rne 0 3 (by decide), r4, permFin3_two, permFin3_zero, ← symm_ijjj hs] at this
        exact this
      have h21 : T ![j, k, k, k] = 0 := by
        have := hedge0 2 1 (by decide)
        rw [rne 0 3 (by decide), r4, permFin3_two, permFin3_one, ← symm_ijjj hs] at this
        exact this
      have s0 : σ 0 = i := rfl
      have s1 : σ 1 = j := rfl
      have s2 : σ 2 = k := rfl
      refine ⟨i, j, k, hij, hjk, hik, hi, hj, hk, h01, h02, h10, h12, Or.inl ⟨h20, h21, ?_⟩⟩
      rcases hd1 with ⟨m0, m1, m2, p0, p2, p1⟩ | ⟨m0, m1, m2, hp⟩ |
          ⟨hm, p0, p2, p1⟩ | ⟨a, b, c, hab, hbc, hac, ma, mb, mc, pab, pac, pbc⟩
      · rw [rne 0 2 (by decide)] at m0 p0 p2 p1
        rw [rne 0 1 (by decide)] at m1 m2
        simp only [r4, s0, s1, s2] at m0 m1 m2 p0 p2 p1
        obtain ⟨n0, n1, n2⟩ := (offDiag_one_iff_reindex hs hij hjk hik).mp ⟨m0, m1, m2⟩
        exact Or.inl ⟨n0, n1, n2, p0, p1, p2⟩
      · rw [rne 0 2 (by decide)] at m0
        rw [rne 0 1 (by decide)] at m1 m2
        simp only [r4, s0, s1, s2] at m0 m1 m2
        obtain ⟨n0, n1, n2⟩ := (offDiag_zero_iff_reindex hs hij hjk hik).mp ⟨m0, m1, m2⟩
        have hp' : ∀ u v : Fin 3, u ≠ v →
            T ![σ u, σ u, σ v, σ v] = 0 ∨ T ![σ u, σ u, σ v, σ v] = 1 := fun u v huv ↦ by
          have h := hp u v huv
          rwa [rne 0 2 huv, r4] at h
        exact Or.inr (Or.inl ⟨n0, n1, n2,
          by simpa only [s0, s1] using hp' 0 1 (by decide),
          by simpa only [s1, s2] using hp' 1 2 (by decide),
          by simpa only [s0, s2] using hp' 0 2 (by decide)⟩)
      · have hm0' : addDiag01 U ![0, 0, 1, 2] = U ![0, 0, 1, 2] := rne 0 2 (by decide)
        have hm1' : addDiag01 U ![0, 1, 1, 2] = U ![0, 1, 1, 2] := rne 0 1 (by decide)
        have hm2' : addDiag01 U ![0, 1, 2, 2] = U ![0, 1, 2, 2] := rne 0 2 (by decide)
        rw [rne 0 2 (by decide)] at p0 p2 p1
        simp only [hm0', hm1', hm2', r4, s0, s1, s2] at hm
        simp only [r4, s0, s1, s2] at p0 p2 p1
        have hm' : (T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = 1) ∨
            (T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = 1 ∧ T ![i, j, k, k] = -1) ∨
            (T ![i, i, j, k] = 1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = -1) := by
          rcases hm with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        exact Or.inr (Or.inr (Or.inl ⟨hm', p0, p1, p2⟩))
      · rw [rne 0 2 hab] at ma pab
        rw [rne 0 1 hab] at mb mc
        rw [rne 0 2 hac] at pac
        rw [rne 0 2 hbc] at pbc
        simp only [r4] at ma mb mc pab pac pbc
        exact Or.inr (Or.inr (Or.inr ⟨σ a, σ b, σ c, σ.injective.ne hab, σ.injective.ne hbc,
          σ.injective.ne hac, ma, mb, mc, pab, pac, pbc⟩))
    · exfalso
      have h01' := hc8.1 0 1 (by decide)
      rw [rne 0 3 (by decide), rne 0 3 (by decide), ue01, ue10, add_zero] at h01'
      exact h01'.2 rfl
    · have hnz_edge : ∀ {u v : Fin 3}, u ≠ v →
          (addDiag01 U ![u, u, u, v] = -1 ∨ addDiag01 U ![u, u, u, v] = 1) →
          u = 2 ∧ ((v = 0 ∧ U ![0, 2, 2, 2] ≠ 0) ∨ (v = 1 ∧ U ![1, 2, 2, 2] ≠ 0)) := by
        intro u v huv hpm
        rw [rne 0 3 huv] at hpm
        have hne0 : U ![u, u, u, v] ≠ 0 := by rcases hpm with h | h <;> norm_num [h]
        rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;>
          rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | exact absurd ue01 hne0 | exact absurd ue02 hne0 |
            exact absurd ue10' hne0 | exact absurd ue12 hne0 |
            exact ⟨rfl, Or.inl ⟨rfl, fun e ↦ hne0 ((symm_ijjj hU.isSymmetric 0 2).symm.trans e)⟩⟩ |
            exact ⟨rfl, Or.inr ⟨rfl, fun e ↦ hne0 ((symm_ijjj hU.isSymmetric 1 2).symm.trans e)⟩⟩
      have hsym₁ := addDiag01_isSymmetric hU.isSymmetric
      rcases hc9 with ⟨i', j', k', hij', hjk', hik', _, _, _, _, _, _, hcases⟩
      have hj' : j' = 2 := by
        rcases hcases with ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩
        · obtain ⟨rfl, _⟩ := hnz_edge hij' ha'
          obtain ⟨rfl, _⟩ := hnz_edge hjk'.symm (by rw [← symm_ijjj hsym₁]; exact hb')
          exact absurd rfl hik'
        · obtain ⟨rfl, _⟩ := hnz_edge hij' ha'
          obtain ⟨rfl, _⟩ := hnz_edge hjk' hb'
          exact absurd rfl hij'
        · obtain ⟨rfl, _⟩ := hnz_edge hij'.symm (by rw [← symm_ijjj hsym₁]; exact ha')
          rfl
      subst hj'
      have hu20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1 := by
        rcases hU.entry_mem ![0, 2, 2, 2] with h | h | h
        · exact Or.inl h
        · exfalso
          rcases hcases with ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩
          · obtain ⟨h2i, _⟩ := hnz_edge hij' ha'; exact hij' h2i
          · obtain ⟨h2i, _⟩ := hnz_edge hij' ha'; exact hij' h2i
          · obtain ⟨_, ⟨rfl, h0'⟩ | ⟨rfl, _⟩⟩ :=
              hnz_edge hij'.symm (by rw [← symm_ijjj hsym₁]; exact ha')
            · exact h0' h
            · obtain ⟨_, ⟨rfl, h0''⟩ | ⟨rfl, _⟩⟩ := hnz_edge hjk' hb'
              · exact h0'' h
              · exact hik' rfl
        · exact Or.inr h
      have hu21 : U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1 := by
        rcases hU.entry_mem ![1, 2, 2, 2] with h | h | h
        · exact Or.inl h
        · exfalso
          rcases hcases with ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩
          · obtain ⟨h2i, _⟩ := hnz_edge hij' ha'; exact hij' h2i
          · obtain ⟨h2i, _⟩ := hnz_edge hij' ha'; exact hij' h2i
          · obtain ⟨_, ⟨rfl, _⟩ | ⟨rfl, h1'⟩⟩ :=
              hnz_edge hij'.symm (by rw [← symm_ijjj hsym₁]; exact ha')
            · obtain ⟨_, ⟨rfl, _⟩ | ⟨rfl, h1''⟩⟩ := hnz_edge hjk' hb'
              · exact hik' rfl
              · exact h1'' h
            · exact h1' h
        · exact Or.inr h
      have hik_pair : (i' = 0 ∧ k' = 1) ∨ (i' = 1 ∧ k' = 0) := by
        rcases (by omega : i' = 0 ∨ i' = 1 ∨ i' = 2) with rfl | rfl | rfl <;>
          rcases (by omega : k' = 0 ∨ k' = 1 ∨ k' = 2) with rfl | rfl | rfl <;>
          first | exact absurd rfl hij' | exact absurd rfl hjk' | exact absurd rfl hik' |
            exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      have hbr3 : ∀ {a' b' : Fin 3} (ha'b' : a' ≠ b') (ha2 : a' ≠ 2) (hb2 : b' ≠ 2),
          (addDiag01 U ![a', 2, 2, 2] = -1 ∨ addDiag01 U ![a', 2, 2, 2] = 1) →
          (addDiag01 U ![2, 2, 2, b'] = -1 ∨ addDiag01 U ![2, 2, 2, b'] = 1) →
          addDiag01 U ![a', 2, 2, 2] * addDiag01 U ![2, 2, 2, b'] *
            addDiag01 U ![a', 2, 2, b'] = 1 →
          ((addDiag01 U ![a', 2, 2, 2] * addDiag01 U ![a', 2, b', b'] = 1 ∧
            addDiag01 U ![2, 2, 2, b'] * addDiag01 U ![a', a', 2, b'] = 1 ∧
            addDiag01 U ![0, 0, 1, 1] = 1 ∧ addDiag01 U ![1, 1, 2, 2] = 1 ∧
            addDiag01 U ![0, 0, 2, 2] = 1) ∨
           (addDiag01 U ![a', a', 2, b'] = 0 ∧ addDiag01 U ![a', 2, b', b'] = 0 ∧
            (addDiag01 U ![a', a', b', b'] = 0 ∨ addDiag01 U ![a', a', b', b'] = 1) ∧
            addDiag01 U ![a', a', 2, 2] = 1 ∧ addDiag01 U ![2, 2, b', b'] = 1)) →
          U ![0, 2, 2, 2] * U ![1, 2, 2, 2] * U ![0, 1, 2, 2] = 1 ∧
            U ![0, 0, 2, 2] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧
            U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧
            (U ![0, 0, 1, 1] = 0 ∨ U ![0, 0, 1, 1] = 1) := by
        intro a' b' hab ha2 hb2 hc1 hc2 hprod hsub
        rw [rne 0 3 ha2] at hc1 hprod
        rw [rne 0 3 hb2.symm] at hc2 hprod
        rw [rne 0 1 ha2] at hprod
        have e2b : U ![2, 2, 2, b'] = U ![b', 2, 2, 2] := (symm_ijjj hU.isSymmetric b' 2).symm
        rcases hsub with ⟨hm1, hm0, d0, d1, d2⟩ | ⟨hm0, hm1, d0, d1, d2⟩
        · exfalso
          rw [rne 0 1 ha2, rne 0 1 ha2] at hm1
          rw [rne 0 3 hb2.symm, rne 0 2 ha2] at hm0
          rw [rne 0 2 (by decide)] at d0
          rw [rne 0 2 (by decide)] at d1
          rw [rne 0 2 (by decide)] at d2
          have e0 : U ![0, 2, 2, 2] * U ![1, 2, 2, 2] * U ![0, 1, 2, 2] = 1 := by
            rcases (by omega : a' = 0 ∨ a' = 1 ∨ a' = 2) with rfl | rfl | rfl <;>
              rcases (by omega : b' = 0 ∨ b' = 1 ∨ b' = 2) with rfl | rfl | rfl <;>
              first | exact absurd rfl hab | exact absurd rfl ha2 | exact absurd rfl hb2 |
                (rw [e2b, ← symm_ikjj hU.isSymmetric 0 2 1] at hprod; exact hprod) |
                (rw [e2b, ← symm_ikjj hU.isSymmetric 1 2 0, symm_swap01 hU.isSymmetric 0 1 2 2,
                  mul_comm (U ![1, 2, 2, 2]) (U ![0, 2, 2, 2])] at hprod; exact hprod)
          have hvals : U ![0, 1, 2, 2] = U ![0, 2, 2, 2] * U ![1, 2, 2, 2] ∧
              U ![0, 1, 1, 2] = U ![0, 2, 2, 2] ∧ U ![0, 0, 1, 2] = U ![1, 2, 2, 2] := by
            have ha_sq := sq_eq_one_of_or hu20; have hb_sq := sq_eq_one_of_or hu21
            have em2 : U ![0, 1, 2, 2] = U ![0, 2, 2, 2] * U ![1, 2, 2, 2] := by
              linear_combination U ![0, 2, 2, 2] * U ![1, 2, 2, 2] * e0 -
                U ![0, 1, 2, 2] * U ![1, 2, 2, 2] ^ 2 * ha_sq - U ![0, 1, 2, 2] * hb_sq
            refine ⟨em2, ?_⟩
            rcases (by omega : a' = 0 ∨ a' = 1 ∨ a' = 2) with rfl | rfl | rfl <;>
              rcases (by omega : b' = 0 ∨ b' = 1 ∨ b' = 2) with rfl | rfl | rfl <;>
              first | exact absurd rfl hab | exact absurd rfl ha2 | exact absurd rfl hb2 |
                (rw [e2b] at hm0
                 rw [symm_ikjj hU.isSymmetric 0 1 2] at hm1
                 rw [symm_iijk hU.isSymmetric 0 1 2] at hm0
                 exact ⟨by linear_combination U ![0, 2, 2, 2] * hm1 - U ![0, 1, 1, 2] * ha_sq,
                   by linear_combination U ![1, 2, 2, 2] * hm0 - U ![0, 0, 1, 2] * hb_sq⟩) |
                (rw [e2b] at hm0
                 rw [symm_swap23 hU.isSymmetric 1 1 0 2, symm_ijjk hU.isSymmetric 0 1 2] at hm0
                 rw [symm_ikjj hU.isSymmetric 1 0 2, symm_swap01 hU.isSymmetric 0 1 0 2,
                   symm_swap12 hU.isSymmetric 0 0 1 2] at hm1
                 exact ⟨by linear_combination U ![0, 2, 2, 2] * hm0 - U ![0, 1, 1, 2] * ha_sq,
                   by linear_combination U ![1, 2, 2, 2] * hm1 - U ![0, 0, 1, 2] * hb_sq⟩)
          have hneg : U.homogForm ![-3 * U ![0, 2, 2, 2], -3 * U ![1, 2, 2, 2], 2] = -122 := by
            rw [cor5_reindexed_form hU.isSymmetric hu0 hu1 hu2 ue01 ue02 ue10 ue12,
              d0, d2, d1, hvals.1, hvals.2.1, hvals.2.2]
            rcases hu20 with a | a <;> rcases hu21 with b | b <;> simp only [a, b] <;> norm_num
          exact not_isPosSemidef_of_homogForm_neg (by rw [hneg]; norm_num) hUpsd
        · rw [rne 0 2 ha2] at hm0
          rw [rne 0 1 ha2] at hm1
          rw [rne 0 2 hab] at d0
          rw [rne 0 2 ha2] at d1
          rw [rne 0 2 hb2.symm] at d2
          rcases (by omega : a' = 0 ∨ a' = 1 ∨ a' = 2) with rfl | rfl | rfl <;>
            rcases (by omega : b' = 0 ∨ b' = 1 ∨ b' = 2) with rfl | rfl | rfl <;>
            first | exact absurd rfl hab | exact absurd rfl ha2 | exact absurd rfl hb2 |
              (rw [e2b, ← symm_ikjj hU.isSymmetric 0 2 1] at hprod
               rw [symm_iijk hU.isSymmetric 0 1 2] at hm0
               rw [symm_ikjj hU.isSymmetric 0 1 2] at hm1
               rw [symm_iijj hU.isSymmetric 1 2] at d2
               exact ⟨hprod, d1, d2, hm0, hm1, d0⟩) |
              (rw [e2b, ← symm_ikjj hU.isSymmetric 1 2 0, symm_swap01 hU.isSymmetric 0 1 2 2,
                 mul_comm (U ![1, 2, 2, 2]) (U ![0, 2, 2, 2])] at hprod
               rw [symm_swap23 hU.isSymmetric 1 1 0 2, symm_ijjk hU.isSymmetric 0 1 2] at hm0
               rw [symm_ikjj hU.isSymmetric 1 0 2, symm_swap01 hU.isSymmetric 0 1 0 2,
                 symm_swap12 hU.isSymmetric 0 0 1 2] at hm1
               rw [symm_iijj hU.isSymmetric 0 1] at d0
               rw [symm_iijj hU.isSymmetric 0 2] at d2
               exact ⟨hprod, d2, d1, hm1, hm0, d0⟩)
      have s0 : σ 0 = i := rfl
      have s1 : σ 1 = j := rfl
      have s2 : σ 2 = k := rfl
      have hu20' : T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1 := by
        rw [← s0, ← s2, ← r4]; exact hu20
      have hu21' : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1 := by
        rw [← s1, ← s2, ← r4]; exact hu21
      rcases hik_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcases with ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨hc1, hc2, hprod, hsub⟩
        · exfalso; rw [rne 0 3 (by decide), ue02] at ha'; rcases ha' with h | h <;> norm_num at h
        · exfalso; rw [rne 0 3 (by decide), ue02] at ha'; rcases ha' with h | h <;> norm_num at h
        · obtain ⟨hp, d02, d12, m0, m1, d01⟩ :=
            hbr3 (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) hc1 hc2 hprod hsub
          simp only [r4, s0, s1, s2] at hp d02 d12 m0 m1 d01
          exact ⟨i, j, k, hij, hjk, hik, hi, hj, hk, h01, h02, h10, h12,
            Or.inr (Or.inr ⟨hu20', hu21', hp, d02, d12, m0, m1, d01⟩)⟩
      · rcases hcases with ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨hc1, hc2, hprod, hsub⟩
        · exfalso; rw [rne 0 3 (by decide), ue12] at ha'; rcases ha' with h | h <;> norm_num at h
        · exfalso; rw [rne 0 3 (by decide), ue12] at ha'; rcases ha' with h | h <;> norm_num at h
        · obtain ⟨hp, d02, d12, m0, m1, d01⟩ :=
            hbr3 (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hc1 hc2 hprod hsub
          simp only [r4, s0, s1, s2] at hp d02 d12 m0 m1 d01
          exact ⟨i, j, k, hij, hjk, hik, hi, hj, hk, h01, h02, h10, h12,
            Or.inr (Or.inr ⟨hu20', hu21', hp, d02, d12, m0, m1, d01⟩)⟩
    · have hc10_orig : Th3_10Condition (addDiag01 U) := hc10
      obtain ⟨i', j', k', hij', hjk', hik', _, _, _, _, hs02, _, ha', _⟩ := hc10
      have ha'' : U ![i', i', i', j'] = -1 ∨ U ![i', i', i', j'] = 1 := by
        rwa [rne 0 3 hij'] at ha'
      have hs02' : U ![i', i', i', k'] + U ![i', k', k', k'] = 0 := by
        rwa [rne 0 3 hik', rne 0 3 hik'] at hs02
      have hne0 : U ![i', i', i', j'] ≠ 0 := by rcases ha'' with h | h <;> norm_num [h]
      have s0 : σ 0 = i := rfl
      have s1 : σ 1 = j := rfl
      have s2 : σ 2 = k := rfl
      rcases fin3_distinct_cases hij' hjk' hik' with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact absurd ue01 hne0
      · exact absurd ue02 hne0
      · exact absurd ue10' hne0
      · exact absurd ue12 hne0
      · have hu20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1 := by
          rw [← symm_ijjj hU.isSymmetric 0 2] at ha''; exact ha''
        have hu21 : U ![1, 2, 2, 2] = 0 := by
          rw [← symm_ijjj hU.isSymmetric 1 2, symm_ijjj hU.isSymmetric 2 1, ue12, add_zero]
            at hs02'
          exact hs02'
        let τ := Equiv.swap (0 : Fin 3) 1
        have rV : ∀ a b c d : Fin 3, (U.reindex τ) ![a, b, c, d] = U ![τ a, τ b, τ c, τ d] :=
          reindex_four_apply U τ
        have hστ : ∀ u : Fin 3, σ (τ u) = permFin3 j i k hij.symm hik hjk u := fun u ↦ by
          fin_cases u <;> rfl
        have hV_T : ∀ a b c d : Fin 3, (U.reindex τ) ![a, b, c, d] =
            T ![permFin3 j i k hij.symm hik hjk a, permFin3 j i k hij.symm hik hjk b,
              permFin3 j i k hij.symm hik hjk c, permFin3 j i k hij.symm hik hjk d] := by
          intro a b c d
          rw [rV, r4, hστ a, hστ b, hστ c, hστ d]
        have hc10V : Th3_10Condition (addDiag01 (U.reindex τ)) := by
          rw [addDiag01_reindex_swap01]
          exact th3_10Condition_reindex (addDiag01_isSymmetric hU.isSymmetric) τ hc10_orig
        have hv20 : (U.reindex τ) ![0, 2, 2, 2] = 0 := by rw [rV]; exact hu21
        have hv21 : (U.reindex τ) ![1, 2, 2, 2] = -1 ∨ (U.reindex τ) ![1, 2, 2, 2] = 1 := by
          rw [rV]; exact hu20
        have h10'' : T ![j, i, i, i] = 0 := by rw [symm_ijjj hs]; exact h01
        have hV_spec := cor5_nec_one_edge (hU.reindex τ)
          ((CubicTensor.isPosSemidef_reindex_iff U τ).mpr hUpsd)
          (by rw [hV_T, permFin3_zero]; exact hj)
          (by rw [hV_T, permFin3_one]; exact hi)
          (by rw [hV_T, permFin3_two]; exact hk)
          (by rw [hV_T, permFin3_zero, permFin3_one]; exact h10')
          (by rw [hV_T, permFin3_zero, permFin3_two]; exact h12)
          (by rw [hV_T, permFin3_zero, permFin3_one]; exact h10'')
          (by rw [hV_T, permFin3_one, permFin3_two]; exact h02) hv20 hv21 hc10V
        have h20 : T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1 := by
          rw [← s0, ← s2, ← r4]; exact hu20
        have h21 : T ![j, k, k, k] = 0 := by
          rw [← s1, ← s2, ← r4]; exact hu21
        refine ⟨j, i, k, hij.symm, hik, hjk, hj, hi, hk, h10', h12, h10'', h02,
          Or.inr (Or.inl ⟨h20, h21, ?_⟩)⟩
        rcases hV_spec with ⟨m0, m1, m2, p12, p02, p01⟩ | ⟨m0, m2, m1, d01, d12, d02⟩
        · simp only [hV_T, permFin3_zero, permFin3_one, permFin3_two] at m0 m1 m2 p12 p02 p01
          obtain ⟨z0, z1, z2⟩ := (offDiag_zero_iff_reindex hs hij.symm hik hjk).mp ⟨m0, m1, m2⟩
          exact Or.inl ⟨z0, z1, z2, p12, p02, p01⟩
        · simp only [hV_T, permFin3_zero, permFin3_one, permFin3_two] at m0 m2 m1 d01 d12 d02
          obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij.symm hik hjk).mp ⟨d01, d12, d02⟩
          exact Or.inr ⟨m0, m2, m1, p0, p1, p2⟩
      · have hu21 : U ![1, 2, 2, 2] = -1 ∨ U ![1, 2, 2, 2] = 1 := by
          rw [← symm_ijjj hU.isSymmetric 1 2] at ha''; exact ha''
        have hu20 : U ![0, 2, 2, 2] = 0 := by
          rw [← symm_ijjj hU.isSymmetric 0 2, symm_ijjj hU.isSymmetric 2 0, ue02, add_zero]
            at hs02'
          exact hs02'
        have hU_spec := cor5_nec_one_edge hU hUpsd hu0 hu1 hu2 ue01 ue02 ue10 ue12 hu20 hu21
          hc10_orig
        have h21 : T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1 := by
          rw [← s1, ← s2, ← r4]; exact hu21
        have h20 : T ![i, k, k, k] = 0 := by
          rw [← s0, ← s2, ← r4]; exact hu20
        refine ⟨i, j, k, hij, hjk, hik, hi, hj, hk, h01, h02, h10, h12,
          Or.inr (Or.inl ⟨h21, h20, ?_⟩)⟩
        rcases hU_spec with ⟨m0, m1, m2, p12, p02, p01⟩ | ⟨m0, m2, m1, d01, d12, d02⟩
        · simp only [r4, s0, s1, s2] at m0 m1 m2 p12 p02 p01
          obtain ⟨z0, z1, z2⟩ := (offDiag_zero_iff_reindex hs hij hjk hik).mp ⟨m0, m1, m2⟩
          exact Or.inl ⟨z0, z1, z2, p12, p02, p01⟩
        · simp only [r4, s0, s1, s2] at m0 m2 m1 d01 d12 d02
          obtain ⟨p0, p1, p2⟩ := (pairDiag_one_iff_reindex hs hij hjk hik).mp ⟨d01, d12, d02⟩
          exact Or.inr ⟨m0, m2, m1, p0, p1, p2⟩
  · rintro ⟨i, j, k, hij, hjk, hik, hi, hj, hk, h01, h02, h10, h12,
        ⟨h20, h21, ha⟩ | ⟨h21, h20, hb⟩ | ⟨h20, h21, hprod, p02, p12, m0, m1, p01⟩⟩
    · exact cor5_suff_a hT hij hjk hik hi hj hk h01 h02 h10 h12 h20 h21 ha
    · exact cor5_suff_b hT hij hjk hik hi hj hk h01 h02 h10 h12 h21 h20 hb
    · exact cor5_suff_c hT hij hjk hik hi hj hk h01 h02 h10 h12 h20 h21 hprod p02 p12 m0 m1 p01

/-! ### Erratum 3 counterexample and refutations of the literal clause `(a_4)` -/

/-- Symmetric 4th-order 3-dimensional tensor in `\mathcal{E}_{4,3}` with diagonal `(0, 0, 1)`,
all `1`-`3` edge entries zero, `t_{0011} = 0`, `t_{0022} = t_{1122} = 1`, `t_{0012} =
t_{0112} = 0`, and `t_{0122} = -1`. Its quartic form is `x₂⁴ + 6 (x₀ x₂ - x₁ x₂)² ≥ 0`,
refuting the literal fixed-index clause `(a_4)` of `\label{cor5}`. -/
def erratum3Counterexample : CubicTensor 4 3 ℝ := fun idx ↦
  let c0 := countModeIdx idx 0; let c1 := countModeIdx idx 1; let c2 := countModeIdx idx 2
  if c2 = 4 then 1
  else if (c0 = 2 ∧ c2 = 2) ∨ (c1 = 2 ∧ c2 = 2) then 1
  else if c0 = 1 ∧ c1 = 1 ∧ c2 = 2 then -1
  else 0

private lemma erratum3Counterexample_count (idx : Fin 4 → Fin 3) (a : Fin 3) :
    countModeIdx idx a = (if idx 0 = a then 1 else 0) + (if idx 1 = a then 1 else 0) +
      (if idx 2 = a then 1 else 0) + (if idx 3 = a then 1 else 0) := by
  rw [countModeIdx_def, Fin.sum_univ_four]

/-- `erratum3Counterexample` lies in `\mathcal{E}_{4,3}`. -/
theorem erratum3Counterexample_inSetE : InSetE erratum3Counterexample := by
  rw [inSetE_iff]
  refine ⟨fun _ _ ↦ by simp only [erratum3Counterexample, countModeIdx_comp_perm], fun idx ↦ ?_⟩
  simp only [erratum3Counterexample]; split_ifs <;> simp

/-- `erratum3Counterexample` has diagonal `(0, 0, 1)`. -/
theorem erratum3Counterexample_diag :
    erratum3Counterexample ![0, 0, 0, 0] = 0 ∧ erratum3Counterexample ![1, 1, 1, 1] = 0 ∧
      erratum3Counterexample ![2, 2, 2, 2] = 1 := by
  simp [erratum3Counterexample, erratum3Counterexample_count]

/-- Evaluating the quartic form of `erratum3Counterexample` gives
`x₂⁴ + 6 (x₀ x₂ - x₁ x₂)²`. -/
theorem erratum3Counterexample_homogForm (x : Fin 3 → ℝ) :
    erratum3Counterexample.homogForm x = x 2 ^ 4 + 6 * (x 0 * x 2 - x 1 * x 2) ^ 2 := by
  rw [homogForm_three_eq, homogForm_three_eval erratum3Counterexample_inSetE.isSymmetric]
  simp only [erratum3Counterexample, erratum3Counterexample_count]; norm_num; ring

/-- `erratum3Counterexample` is positive semidefinite. -/
theorem erratum3Counterexample_isPosSemidef : erratum3Counterexample.IsPosSemidef := fun x ↦ by
  rw [erratum3Counterexample_homogForm]; positivity

/-- `erratum3Counterexample` satisfies the hypotheses of `\label{cor5}`, is positive semidefinite,
and yet fails the literal fixed-`(i, j, k)` condition of `\label{cor5}` (even without the
additional constraint `|t_{iijk}| = 1`). -/
theorem cor5_literal_counterexample :
    InSetE erratum3Counterexample ∧
      ((0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2 ∧
        erratum3Counterexample ![0, 0, 0, 0] = 0 ∧ erratum3Counterexample ![1, 1, 1, 1] = 0 ∧
        erratum3Counterexample ![2, 2, 2, 2] = 1) ∧
      erratum3Counterexample.IsPosSemidef ∧
      ¬ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        erratum3Counterexample ![i, i, i, i] = 0 ∧ erratum3Counterexample ![j, j, j, j] = 0 ∧
        erratum3Counterexample ![k, k, k, k] = 1 ∧ erratum3Counterexample ![i, i, i, j] = 0 ∧
        erratum3Counterexample ![i, i, i, k] = 0 ∧ erratum3Counterexample ![i, j, j, j] = 0 ∧
        erratum3Counterexample ![j, j, j, k] = 0 ∧
        ((erratum3Counterexample ![i, k, k, k] = 0 ∧ erratum3Counterexample ![j, k, k, k] = 0 ∧
          ((erratum3Counterexample ![0, 0, 1, 2] = 1 ∧ erratum3Counterexample ![0, 1, 1, 2] = 1 ∧
            erratum3Counterexample ![0, 1, 2, 2] = 1 ∧ erratum3Counterexample ![i, i, j, j] = 1 ∧
            erratum3Counterexample ![j, j, k, k] = 1 ∧ erratum3Counterexample ![i, i, k, k] = 1) ∨
           (erratum3Counterexample ![0, 0, 1, 2] = 0 ∧ erratum3Counterexample ![0, 1, 1, 2] = 0 ∧
            erratum3Counterexample ![0, 1, 2, 2] = 0 ∧
            (erratum3Counterexample ![i, i, j, j] = 0 ∨
              erratum3Counterexample ![i, i, j, j] = 1) ∧
            (erratum3Counterexample ![j, j, k, k] = 0 ∨
              erratum3Counterexample ![j, j, k, k] = 1) ∧
            (erratum3Counterexample ![i, i, k, k] = 0 ∨
              erratum3Counterexample ![i, i, k, k] = 1)) ∨
           (((erratum3Counterexample ![i, i, j, k] = -1 ∧
               erratum3Counterexample ![i, j, j, k] = -1 ∧
               erratum3Counterexample ![i, j, k, k] = 1) ∨
              (erratum3Counterexample ![i, i, j, k] = -1 ∧
               erratum3Counterexample ![i, j, j, k] = 1 ∧
               erratum3Counterexample ![i, j, k, k] = -1) ∨
              (erratum3Counterexample ![i, i, j, k] = 1 ∧
               erratum3Counterexample ![i, j, j, k] = -1 ∧
               erratum3Counterexample ![i, j, k, k] = -1)) ∧
            erratum3Counterexample ![i, i, j, j] = 1 ∧ erratum3Counterexample ![j, j, k, k] = 1 ∧
            erratum3Counterexample ![i, i, k, k] = 1) ∨
           ((((erratum3Counterexample ![i, i, j, k] = -1 ∨
                erratum3Counterexample ![i, i, j, k] = 1) ∧
                erratum3Counterexample ![i, j, j, k] = 0 ∧
                erratum3Counterexample ![i, j, k, k] = 0) ∨
              (erratum3Counterexample ![i, i, j, k] = 0 ∧
                (erratum3Counterexample ![i, j, j, k] = -1 ∨
                  erratum3Counterexample ![i, j, j, k] = 1) ∧
                erratum3Counterexample ![i, j, k, k] = 0) ∨
              (erratum3Counterexample ![i, i, j, k] = 0 ∧
                erratum3Counterexample ![i, j, j, k] = 0 ∧
                (erratum3Counterexample ![i, j, k, k] = -1 ∨
                  erratum3Counterexample ![i, j, k, k] = 1))) ∧
            erratum3Counterexample ![i, i, j, j] = 1 ∧ erratum3Counterexample ![i, i, k, k] = 1 ∧
            (erratum3Counterexample ![j, j, k, k] = 0 ∨
              erratum3Counterexample ![j, j, k, k] = 1)))) ∨
         ((erratum3Counterexample ![j, k, k, k] = -1 ∨
            erratum3Counterexample ![j, k, k, k] = 1) ∧
          erratum3Counterexample ![i, k, k, k] = 0) ∨
         ((erratum3Counterexample ![i, k, k, k] = -1 ∨
            erratum3Counterexample ![i, k, k, k] = 1) ∧
          (erratum3Counterexample ![j, k, k, k] = -1 ∨
            erratum3Counterexample ![j, k, k, k] = 1))) := by
  refine ⟨erratum3Counterexample_inSetE,
    ⟨by decide, by decide, by decide, erratum3Counterexample_diag⟩,
    erratum3Counterexample_isPosSemidef, ?_⟩
  rintro ⟨i, j, k, hij, hjk, hik, hi, hj, hk, -, -, -, -, hrest⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik |
      (rw [erratum3Counterexample_diag.2.1] at hk; norm_num at hk) |
      (rw [erratum3Counterexample_diag.1] at hk; norm_num at hk) |
      (simp [erratum3Counterexample, erratum3Counterexample_count] at hrest)

/-- The literal fixed-`(i, j, k)` formulation of `\label{cor5}` with clause `(a_4)` as printed
fails over `\mathcal{E}_{4,3}`: `erratum3Counterexample` is positive semidefinite yet violates
every disjunct of the literal right-hand side. -/
theorem cor5_literal_not_iff :
    ¬ ∀ (T : CubicTensor 4 3 ℝ), InSetE T →
      (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 0 ∧ T ![k, k, k, k] = 1) →
      (T.IsPosSemidef ↔
        ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
          T ![i, i, i, i] = 0 ∧ T ![j, j, j, j] = 0 ∧ T ![k, k, k, k] = 1 ∧
          T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] = 0 ∧
          ((T ![i, k, k, k] = 0 ∧ T ![j, k, k, k] = 0 ∧
            ((T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
              T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
             (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
              (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
              (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧
              (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
             (((T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = 1) ∨
               (T ![i, i, j, k] = -1 ∧ T ![i, j, j, k] = 1 ∧ T ![i, j, k, k] = -1) ∨
               (T ![i, i, j, k] = 1 ∧ T ![i, j, j, k] = -1 ∧ T ![i, j, k, k] = -1)) ∧
              T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
             ((((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
                  T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ∨
                (T ![i, i, j, k] = 0 ∧
                  (T ![i, j, j, k] = -1 ∨ T ![i, j, j, k] = 1) ∧
                  T ![i, j, k, k] = 0) ∨
                (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
                  (T ![i, j, k, k] = -1 ∨ T ![i, j, k, k] = 1))) ∧
              T ![i, i, j, j] = 1 ∧ T ![i, i, k, k] = 1 ∧
              (T ![j, j, k, k] = 0 ∨ T ![j, j, k, k] = 1) ∧ |T ![i, i, j, k]| = 1))) ∨
           ((T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧ T ![i, k, k, k] = 0 ∧
            ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
              T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1) ∧
              (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)) ∨
             ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧
              T ![i, j, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
              T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
           ((T ![i, k, k, k] = -1 ∨ T ![i, k, k, k] = 1) ∧
            (T ![j, k, k, k] = -1 ∨ T ![j, k, k, k] = 1) ∧
            T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧
            T ![i, i, k, k] = 1 ∧ T ![j, j, k, k] = 1 ∧
            T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
            (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1)))) := by
  intro hall
  obtain ⟨hE, ⟨hij, hjk, hik, hd0, hd1, hd2⟩, hpsd, hnot⟩ := cor5_literal_counterexample
  have hiff := hall erratum3Counterexample hE ⟨0, 1, 2, hij, hjk, hik, hd0, hd1, hd2⟩
  rcases hiff.mp hpsd with ⟨i, j, k, hij', hjk', hik', hi, hj, hk, h1, h2, h3, h4, hrest⟩
  refine hnot ⟨i, j, k, hij', hjk', hik', hi, hj, hk, h1, h2, h3, h4, ?_⟩
  rcases hrest with ⟨h20, h21, ha1 | ha2 | ha3 | ⟨ha4, p1, p2, p3, _⟩⟩ | ⟨hb1, hb2, _⟩ |
      ⟨hc1, hc2, _⟩
  · exact Or.inl ⟨h20, h21, Or.inl ha1⟩
  · exact Or.inl ⟨h20, h21, Or.inr (Or.inl ha2)⟩
  · exact Or.inl ⟨h20, h21, Or.inr (Or.inr (Or.inl ha3))⟩
  · exact Or.inl ⟨h20, h21, Or.inr (Or.inr (Or.inr ⟨ha4, p1, p2, p3⟩))⟩
  · exact Or.inr (Or.inl ⟨hb1, hb2⟩)
  · exact Or.inr (Or.inr ⟨hc1, hc2⟩)

end Papers.arxiv_2503_03127
