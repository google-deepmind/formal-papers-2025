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
# Augmentation and Reindexing Helpers for Corollary `\label{cor4}`

Reindexing equivalences for off-diagonal and pair-diagonal entries of symmetric `4 × 3` tensors,
the single-zero-diagonal augmentation `addDiag0` lifting diagonal `(0, 1, 1)` tensors into
`\widehat{\mathcal{E}}_{4,3}`, and expanded quartic form helpers for Corollary `\label{cor4}`
(`arXiv:2503.03127`, `main.tex`, lines 2546--2641).

## Main declarations

* `Papers.arxiv_2503_03127.offDiag_zero_iff_reindex4`,
  `Papers.arxiv_2503_03127.offDiag_one_iff_reindex4`,
  `Papers.arxiv_2503_03127.offDiag_two_neg_one_pos_iff_reindex4`,
  `Papers.arxiv_2503_03127.pairDiag_one_iff_reindex4`: symmetry-invariant entry equivalences.
* `Papers.arxiv_2503_03127.addDiag0`, `Papers.arxiv_2503_03127.addDiag0_inHatSetE`,
  `Papers.arxiv_2503_03127.addDiag0_isPosSemidef`,
  `Papers.arxiv_2503_03127.addDiag0_isPosDef_iff`: diagonal `(0, 1, 1)` augmentation.
* `Papers.arxiv_2503_03127.cor4_reindexed_form`: expanded quartic form on normalized `(0, 1, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Symmetry and entry-bound helpers -/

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

/-- Reindexing invariance of `(t_{iijk}, t_{ijjk}, t_{ijkk}) = (0, 0, 0)`. -/
theorem offDiag_zero_iff_reindex4 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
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

/-- Reindexing invariance of `(t_{iijk}, t_{ijjk}, t_{ijkk}) = (1, 1, 1)`. -/
theorem offDiag_one_iff_reindex4 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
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

/-- Reindexing invariance of `(t_{iijk}, t_{ijjk}, t_{ijkk})` having two `-1`s and one `1`. -/
theorem offDiag_two_neg_one_pos_iff_reindex4 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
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

/-- Reindexing invariance of `(t_{iijj}, t_{jjkk}, t_{iikk}) = (1, 1, 1)`. -/
theorem pairDiag_one_iff_reindex4 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ↔
      (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  have s10 := symm_iijj hT 0 1; have s20 := symm_iijj hT 0 2; have s21 := symm_iijj hT 1 2
  rcases fin3_distinct_cases hij hjk hik with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all <;> tauto

/-! ### Single-zero-diagonal augmentation (`addDiag0`) and form expansion -/

/-- Augmentation adding `+1` to the `(0, 0, 0, 0)` diagonal entry of a `4 × 3` tensor. -/
def addDiag0 (U : CubicTensor 4 3 ℝ) : CubicTensor 4 3 ℝ := fun idx ↦
  if ∀ a : Fin 4, idx a = 0 then U idx + 1 else U idx

/-- Definitional formula for `addDiag0`. -/
theorem addDiag0_def (U : CubicTensor 4 3 ℝ) (idx : Fin 4 → Fin 3) :
    addDiag0 U idx = if ∀ a : Fin 4, idx a = 0 then U idx + 1 else U idx := rfl

/-- Symmetry preservation of `addDiag0`. -/
theorem addDiag0_isSymmetric {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric) :
    (addDiag0 U).IsSymmetric := by
  intro π idx
  have h0 : (∀ a : Fin 4, idx (π a) = 0) ↔ ∀ a : Fin 4, idx a = 0 :=
    ⟨fun h a ↦ by simpa using h (π.symm a), fun h a ↦ h (π a)⟩
  simp only [addDiag0, Function.comp_apply, h0, hU π idx]

/-- Off-`(0,0,0,0)` entries are unchanged by `addDiag0`. -/
theorem addDiag0_apply_ne {U : CubicTensor 4 3 ℝ} {idx : Fin 4 → Fin 3}
    (h0 : ¬ ∀ a : Fin 4, idx a = 0) : addDiag0 U idx = U idx := by
  simp [addDiag0, h0]

/-- `addDiag0` commutes with reindexing permutations fixing `0`. -/
theorem addDiag0_reindex_of_zero (U : CubicTensor 4 3 ℝ) {σ : Equiv.Perm (Fin 3)} (hσ : σ 0 = 0) :
    addDiag0 (U.reindex σ) = (addDiag0 U).reindex σ := by
  ext idx
  have h0 : (∀ a : Fin 4, idx a = 0) ↔ ∀ a : Fin 4, σ (idx a) = 0 :=
    forall_congr' fun a ↦
      ⟨fun h ↦ by rw [h, hσ], fun h ↦ σ.injective (by rw [h, hσ])⟩
  simp only [addDiag0_def, CubicTensor.reindex_apply, Function.comp_apply, h0]

/-- `addDiag0 U` lies in `\widehat{\mathcal{E}}_{4,3}` when `U ∈ \mathcal{E}_{4,3}` has diagonal
`(0, 1, 1)`. -/
theorem addDiag0_inHatSetE {U : CubicTensor 4 3 ℝ} (hU : InSetE U)
    (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 1) (h2 : U ![2, 2, 2, 2] = 1) :
    InHatSetE (addDiag0 U) := by
  refine ⟨⟨addDiag0_isSymmetric hU.isSymmetric, fun idx ↦ ?_⟩, fun i ↦ ?_⟩
  · by_cases c0 : ∀ a : Fin 4, idx a = 0
    · have hid : idx = ![0, 0, 0, 0] := funext fun a ↦ by fin_cases a <;> exact c0 _
      have ha : addDiag0 U idx = U idx + 1 := by
        dsimp [addDiag0]; split_ifs with h
        · rfl
        · exact absurd c0 h
      rw [ha, hid, h0, zero_add]; exact Or.inr (Or.inr rfl)
    · rw [addDiag0_apply_ne c0]; exact hU.entry_mem idx
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have h0a : addDiag0 U (fun _ ↦ 0) = U (fun _ ↦ 0) + 1 := by simp [addDiag0]
      rw [h0a, ← diag_eq_apply_const U 0, h0, zero_add]
    · rw [addDiag0_apply_ne (fun h ↦ absurd (h 0) (by decide)),
        ← diag_eq_apply_const U 1, h1]
    · rw [addDiag0_apply_ne (fun h ↦ absurd (h 0) (by decide)),
        ← diag_eq_apply_const U 2, h2]

/-- Quartic form identity `(addDiag0 U).homogForm x = U.homogForm x + x 0 ^ 4`. -/
theorem addDiag0_homogForm {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (h0 : U ![0, 0, 0, 0] = 0) (x : Fin 3 → ℝ) :
    (addDiag0 U).homogForm x = U.homogForm x + x 0 ^ 4 := by
  have hsym := addDiag0_isSymmetric hU
  rw [homogForm_three_eq (addDiag0 U) x, homogForm_three_eval hsym,
    homogForm_three_eq U x, homogForm_three_eval hU]
  have f0 : (∀ a : Fin 4, (![0, 0, 0, 0] : Fin 4 → Fin 3) a = 0) := fun a ↦ by
    fin_cases a <;> rfl
  have d0 : addDiag0 U ![0, 0, 0, 0] = 1 := by
    dsimp [addDiag0]; split_ifs with h
    · rw [h0, zero_add]
    · exact absurd f0 h
  have d1 : addDiag0 U ![1, 1, 1, 1] = U ![1, 1, 1, 1] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 0)
  have d2 : addDiag0 U ![2, 2, 2, 2] = U ![2, 2, 2, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 0)
  have e01 : addDiag0 U ![0, 0, 0, 1] = U ![0, 0, 0, 1] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 3)
  have e02 : addDiag0 U ![0, 0, 0, 2] = U ![0, 0, 0, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 3)
  have e10 : addDiag0 U ![0, 1, 1, 1] = U ![0, 1, 1, 1] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 1)
  have e12 : addDiag0 U ![1, 1, 1, 2] = U ![1, 1, 1, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 0)
  have e20 : addDiag0 U ![0, 2, 2, 2] = U ![0, 2, 2, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 1)
  have e21 : addDiag0 U ![1, 2, 2, 2] = U ![1, 2, 2, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 0)
  have p01 : addDiag0 U ![0, 0, 1, 1] = U ![0, 0, 1, 1] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 2)
  have p02 : addDiag0 U ![0, 0, 2, 2] = U ![0, 0, 2, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 2)
  have p12 : addDiag0 U ![1, 1, 2, 2] = U ![1, 1, 2, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 0)
  have m0 : addDiag0 U ![0, 0, 1, 2] = U ![0, 0, 1, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 2)
  have m1 : addDiag0 U ![0, 1, 1, 2] = U ![0, 1, 1, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 1)
  have m2 : addDiag0 U ![0, 1, 2, 2] = U ![0, 1, 2, 2] :=
    addDiag0_apply_ne (fun h ↦ by simpa using h 1)
  rw [d0, d1, d2, e01, e02, e10, e12, e20, e21, p01, p02, p12, m0, m1, m2, h0]
  ring

/-- `addDiag0 U` is positive semidefinite whenever `U` is positive semidefinite. -/
theorem addDiag0_isPosSemidef {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (hpsd : U.IsPosSemidef) (h0 : U ![0, 0, 0, 0] = 0) : (addDiag0 U).IsPosSemidef := fun x ↦ by
  rw [addDiag0_homogForm hU h0]; linarith [hpsd x, show (0 : ℝ) ≤ x 0 ^ 4 by positivity]

/-- `addDiag0 U` is positive definite iff `U ![1, 1, 1, 2] * U ![1, 2, 2, 2] ∈ {0, -1}`
when `U ∈ \mathcal{E}_{4,3}` is positive semidefinite with diagonal `(0, 1, 1)`. -/
theorem addDiag0_isPosDef_iff {U : CubicTensor 4 3 ℝ} (hU : InSetE U)
    (hpsd : U.IsPosSemidef) (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 1)
    (h2 : U ![2, 2, 2, 2] = 1) :
    (addDiag0 U).IsPosDef ↔
      U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = 0 ∨ U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1 := by
  have hsub_in : InHatSetE (U.subtensor₂ 1 2) := by
    refine ⟨hU.subtensor₂ 1 2, fun a ↦ ?_⟩
    rw [subtensor₂_apply]
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · exact (congrArg U (funext fun u ↦ by fin_cases u <;> rfl)).trans h1
    · exact (congrArg U (funext fun u ↦ by fin_cases u <;> rfl)).trans h2
  have s00 : (U.subtensor₂ 1 2) ![0, 0, 0, 0] = 1 := by
    rw [diag_eq_apply_const (U.subtensor₂ 1 2) 0]; exact hsub_in.2 0
  have s11 : (U.subtensor₂ 1 2) ![1, 1, 1, 1] = 1 := by
    rw [diag_eq_apply_const (U.subtensor₂ 1 2) 1]; exact hsub_in.2 1
  have s01 : (U.subtensor₂ 1 2) ![0, 0, 1, 1] = U ![1, 1, 2, 2] :=
    congrArg U (funext fun k ↦ by fin_cases k <;> rfl)
  have s001 : (U.subtensor₂ 1 2) ![0, 0, 0, 1] = U ![1, 1, 1, 2] :=
    congrArg U (funext fun k ↦ by fin_cases k <;> rfl)
  have s011 : (U.subtensor₂ 1 2) ![0, 1, 1, 1] = U ![1, 2, 2, 2] :=
    congrArg U (funext fun k ↦ by fin_cases k <;> rfl)
  constructor
  · intro hpd
    have hsub_eq : (addDiag0 U).subtensor₂ 1 2 = U.subtensor₂ 1 2 := by
      ext idx
      rw [subtensor₂_apply, subtensor₂_apply]
      exact addDiag0_apply_ne fun ha ↦ by
        have h0' := ha 0
        rcases (by omega : idx 0 = 0 ∨ idx 0 = 1) with h | h <;> simp [h] at h0'
    have hsub_pd : (U.subtensor₂ 1 2).IsPosDef := by
      rw [← hsub_eq]; exact hpd.subtensor₂ (by decide : (1 : Fin 3) ≠ 2)
    rcases (lem2_3_pd hsub_in).mp hsub_pd with ⟨_, h3, h4⟩ | ⟨_, hmul⟩
    · rw [s001] at h3; rw [s011] at h4; exact Or.inl (by rw [h3, zero_mul])
    · simpa only [s001, s011] using hmul
  · intro h12
    have hsub_psd : (U.subtensor₂ 1 2).IsPosSemidef := hpsd.subtensor₂ 1 2
    have hsub_pd : (U.subtensor₂ 1 2).IsPosDef := by
      rw [lem2_3_pd hsub_in]
      rcases (lem2_3_psd hsub_in).mp hsub_psd with hp | hp
      · exact Or.inl hp
      · exact Or.inr ⟨hp, by simpa only [s001, s011] using h12⟩
    intro x hx
    rw [addDiag0_homogForm hU.isSymmetric h0]
    by_cases hx0 : x 0 = 0
    · have hy_ne : (![x 1, x 2] : Fin 2 → ℝ) ≠ 0 := fun e ↦
        hx (funext fun k ↦ by fin_cases k <;> [exact hx0; exact congrFun e 0; exact congrFun e 1])
      have hform : U.homogForm x = (U.subtensor₂ 1 2).homogForm ![x 1, x 2] := by
        rw [homogForm_three_eq U x, homogForm_three_eval hU.isSymmetric,
          eq_4_2homo hsub_in.isSymmetric, s00, s11, s01, s001, s011, hx0, h1, h2]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hform, hx0]; simpa using hsub_pd ![x 1, x 2] hy_ne
    · have h04 : 0 < x 0 ^ 4 := by positivity
      linarith [hpsd x]

/-- Expanded quartic form for a symmetric `4 × 3` tensor with diagonal `(0, 1, 1)` and
`U ![0, 0, 0, 1] = U ![0, 0, 0, 2] = 0`. -/
theorem cor4_reindexed_form {U : CubicTensor 4 3 ℝ} (hU : U.IsSymmetric)
    (h0 : U ![0, 0, 0, 0] = 0) (h1 : U ![1, 1, 1, 1] = 1) (h2 : U ![2, 2, 2, 2] = 1)
    (e01 : U ![0, 0, 0, 1] = 0) (e02 : U ![0, 0, 0, 2] = 0) (x : Fin 3 → ℝ) :
    U.homogForm x = x 1 ^ 4 + x 2 ^ 4 + 4 * U ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
      4 * U ![0, 2, 2, 2] * x 0 * x 2 ^ 3 + 4 * U ![1, 1, 1, 2] * x 1 ^ 3 * x 2 +
      4 * U ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
      6 * (U ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        U ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) +
      12 * (U ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + U ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        U ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) := by
  rw [homogForm_three_eq U x, homogForm_three_eval hU, h0, h1, h2, e01, e02]
  ring

end Papers.arxiv_2503_03127
