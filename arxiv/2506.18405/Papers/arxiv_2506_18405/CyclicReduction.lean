module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "$(\ell,δ)$-Diversity: Linkage-Robustness via a Composition Theorem", arXiv:2506.18405 (v2),
   https://arxiv.org/abs/2506.18405. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18405.Defs
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# Binary Support-Intersection Reduction and Extremal Cyclic Vectors

This module formalizes the binary characteristic-vector representation of equivalence-class
supports, the coordinatewise reduction from anchored sensitive-attribute binary vectors in
`S → ZMod 2` to `(0,1)`-matrices over `Fin (Fintype.card S - 1)`, double-counting column bounds,
and the extremal cyclic `(0,1)`-vector construction for `arXiv:2506.18405v2`.

## Main declarations

* `Papers.«arxiv-2506.18405».charVec`, `Papers.«arxiv-2506.18405».postLinkageCharVec`:
  characteristic vectors $\iota_j, \iota_{[t]} \in \{0,1\}^{\mathcal{S}}$
  (`postLinkageCharVec_eq_prod`, `hammingNorm_charVec`, `hammingNorm_postLinkageCharVec`,
  `le_hammingNorm_charVec_of_isLDiverse`).
* `Papers.«arxiv-2506.18405».exists_hammingNorm_eq_of_binaryMatrix`,
  `Papers.«arxiv-2506.18405».exists_binaryMatrix_le_of_hammingNorm_ge`: reduction between
  `s₀`-anchored binary vectors in `S → ZMod 2` and `(0,1)`-matrices of row weight `l - 1`.
* `Papers.«arxiv-2506.18405».card_allOnes_ge_of_row_hammingNorm`,
  `Papers.«arxiv-2506.18405».mul_le_of_forall_col_exists_zero`: double-counting bounds on
  all-ones columns of fixed-row-weight `(0,1)`-matrices.
* `Papers.«arxiv-2506.18405».cyclicWorstCaseVec`: cyclic `(0,1)`-vectors $\mathbf{x}_j$ achieving
  the worst-case column intersection (`hammingNorm_cyclicWorstCaseVec`,
  `card_allOnes_cyclicWorstCaseVec_of_le`, `card_allOnes_cyclicWorstCaseVec_of_gt`).

## Source correspondence

* `worst-case.tex` (`sec:worst-case`, `eq:l-div-worst-reduce`, `lem:l-div-worst` matrix counting
  step, `eq:x`, and `prop:l-div-worst` submatrix counting step) in `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators

private lemma zmod2_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by revert x; decide

private lemma prod_zmod2_ne_zero_iff {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    (∏ i : ι, f i) ≠ 0 ↔ ∀ i : ι, f i = 1 := by
  rw [zmod2_ne_zero_iff]
  refine ⟨fun hp i ↦ ?_, fun hall ↦ Finset.prod_eq_one fun i _ ↦ hall i⟩
  by_contra hnot
  have h0 : f i = 0 := not_not.mp (mt zmod2_ne_zero_iff.mp hnot)
  exact absurd (Finset.prod_eq_zero (Finset.mem_univ i) h0) (by rw [hp]; decide)

/-! ### Characteristic binary vectors and Hamming weight -/

/-- Characteristic binary vector $\iota_j \in \{0,1\}^{\mathcal{S}}$ of the equivalence class of
`q` in `Dbar`, equal to `1` at `s` iff `s` occurs with positive count. -/
def charVec {Q S : Type*} [Fintype Q] [DecidableEq Q] (Dbar : AnonymizedDataset Q S) (q : Q) :
    S → ZMod 2 := fun s ↦ if 0 < Dbar.count (Dbar.classes.part q) s then 1 else 0

lemma charVec_def {Q S : Type*} [Fintype Q] [DecidableEq Q] (Dbar : AnonymizedDataset Q S)
    (q : Q) : charVec Dbar q = fun s ↦ if 0 < Dbar.count (Dbar.classes.part q) s then 1 else 0 := by
  rfl

lemma charVec_apply {Q S : Type*} [Fintype Q] [DecidableEq Q] (Dbar : AnonymizedDataset Q S)
    (q : Q) (s : S) :
    charVec Dbar q s = if 0 < Dbar.count (Dbar.classes.part q) s then 1 else 0 := by rfl

@[simp] lemma charVec_eq_one_iff {Q S : Type*} [Fintype Q] [DecidableEq Q]
    (Dbar : AnonymizedDataset Q S) (q : Q) (s : S) :
    charVec Dbar q s = 1 ↔ 0 < Dbar.count (Dbar.classes.part q) s := by
  rw [charVec_apply]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

@[simp] lemma charVec_eq_zero_iff {Q S : Type*} [Fintype Q] [DecidableEq Q]
    (Dbar : AnonymizedDataset Q S) (q : Q) (s : S) :
    charVec Dbar q s = 0 ↔ Dbar.count (Dbar.classes.part q) s = 0 := by
  rw [charVec_apply]; split_ifs with h
  · exact iff_of_false (by decide) (Nat.ne_of_gt h)
  · exact iff_of_true rfl (Nat.eq_zero_of_not_pos h)

lemma charVec_ne_zero_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] (Dbar : AnonymizedDataset Q S)
    (q : Q) (s : S) : charVec Dbar q s ≠ 0 ↔ 0 < Dbar.count (Dbar.classes.part q) s := by
  rw [zmod2_ne_zero_iff, charVec_eq_one_iff]

/-- Post-linkage characteristic binary vector $\iota_{[t]} \in \{0,1\}^{\mathcal{S}}$ at `q`,
equal to `1` at `s` iff every `charVec (Dbar j) q s` equals `1`. -/
def postLinkageCharVec {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) : S → ZMod 2 :=
  fun s ↦ if ∀ j : Fin t, charVec (Dbar j) q s = 1 then 1 else 0

lemma postLinkageCharVec_def {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    postLinkageCharVec Dbar q = fun s ↦ if ∀ j : Fin t, charVec (Dbar j) q s = 1 then 1 else 0 := by
  rfl

lemma postLinkageCharVec_apply {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    postLinkageCharVec Dbar q s =
      if ∀ j : Fin t, charVec (Dbar j) q s = 1 then 1 else 0 := by rfl

@[simp] lemma postLinkageCharVec_eq_one_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    postLinkageCharVec Dbar q s = 1 ↔ 0 < postLinkageCount Dbar q s := by
  rw [postLinkageCharVec_apply, postLinkageCount_pos_iff]; simp only [charVec_eq_one_iff]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

@[simp] lemma postLinkageCharVec_eq_zero_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    postLinkageCharVec Dbar q s = 0 ↔ postLinkageCount Dbar q s = 0 := by
  rw [← not_iff_not, ← Ne, zmod2_ne_zero_iff, postLinkageCharVec_eq_one_iff, Nat.pos_iff_ne_zero]

lemma postLinkageCharVec_ne_zero_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    postLinkageCharVec Dbar q s ≠ 0 ↔ 0 < postLinkageCount Dbar q s := by
  rw [zmod2_ne_zero_iff, postLinkageCharVec_eq_one_iff]

/-- Coordinatewise product representation $\iota_{[t], s} = \prod_{j=1}^t \iota_{j, s}$. -/
theorem postLinkageCharVec_eq_prod {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    postLinkageCharVec Dbar q s = ∏ j : Fin t, charVec (Dbar j) q s := by
  rw [postLinkageCharVec_apply]; split_ifs with h
  · exact (Finset.prod_eq_one fun j _ ↦ h j).symm
  · push Not at h; obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (not_not.mp (mt zmod2_ne_zero_iff.mp hj))).symm

/-- Hamming weight of `charVec Dbar q` equals the distinct sensitive-attribute count at `q`. -/
@[simp] theorem hammingNorm_charVec {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (Dbar : AnonymizedDataset Q S) (q : Q) :
    hammingNorm (charVec Dbar q) = distinctSensCount (Dbar.count (Dbar.classes.part q)) := by
  rw [hammingNorm, distinctSensCount_def]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, charVec_ne_zero_iff,
    mem_distinctSensAttrs_iff]

/-- Hamming weight of `postLinkageCharVec Dbar q` equals `postLinkageAttrCount Dbar q`. -/
@[simp] theorem hammingNorm_postLinkageCharVec {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    {t : ℕ} [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    hammingNorm (postLinkageCharVec Dbar q) = postLinkageAttrCount Dbar q := by
  rw [hammingNorm, postLinkageAttrCount_def, distinctSensCount_def]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, postLinkageCharVec_ne_zero_iff,
    mem_distinctSensAttrs_iff]

/-- Post-linkage distinct sensitive-attribute count at `q` written as the Hamming weight of the
coordinatewise product of `charVec (Dbar j) q`. -/
theorem postLinkageAttrCount_eq_hammingNorm_prod {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {t : ℕ} [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    postLinkageAttrCount Dbar q = hammingNorm (fun s ↦ ∏ j : Fin t, charVec (Dbar j) q s) := by
  rw [← hammingNorm_postLinkageCharVec]; congr 1; ext s; exact postLinkageCharVec_eq_prod Dbar q s

/-- In an $\ell$-diverse anonymized dataset, any occupied class at `q` has $\ell \le w(\iota_j)$. -/
theorem le_hammingNorm_charVec_of_isLDiverse {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    {Dbar : AnonymizedDataset Q S} {l : ℕ} (hdiv : Dbar.IsLDiverse l) (q : Q)
    (hpos : 0 < ∑ s : S, Dbar.count (Dbar.classes.part q) s) :
    l ≤ hammingNorm (charVec Dbar q) := by
  rw [hammingNorm_charVec]; rw [AnonymizedDataset.isLDiverse_def] at hdiv
  exact hdiv.2.2 (Dbar.classes.part q) (Dbar.classes.part_mem.mpr (Finset.mem_univ q)) hpos

/-! ### Coordinate reduction to `(0,1)`-matrices and double-counting bounds -/

private noncomputable def complEquiv {S : Type*} [Fintype S] [DecidableEq S] (s₀ : S) :
    Fin (Fintype.card S - 1) ≃ {s : S // s ∈ (Finset.univ : Finset S).erase s₀} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ])).symm

private noncomputable def complEmb {S : Type*} [Fintype S] [DecidableEq S] (s₀ : S) :
    Fin (Fintype.card S - 1) ↪ S :=
  (complEquiv s₀).toEmbedding.trans (Function.Embedding.subtype _)

private lemma complEmb_ne {S : Type*} [Fintype S] [DecidableEq S] (s₀ : S)
    (b : Fin (Fintype.card S - 1)) : complEmb s₀ b ≠ s₀ :=
  (Finset.mem_erase.mp (complEquiv s₀ b).2).1

private lemma exists_complEmb_eq {S : Type*} [Fintype S] [DecidableEq S] {s₀ s : S}
    (hne : s ≠ s₀) : ∃ b : Fin (Fintype.card S - 1), complEmb s₀ b = s :=
  ⟨(complEquiv s₀).symm ⟨s, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩⟩,
    congrArg Subtype.val ((complEquiv s₀).apply_symm_apply _)⟩

/-- Existence of a `t × L` binary matrix whose rows all have Hamming weight `w` whenever `w ≤ L`. -/
theorem exists_binaryMatrix_row_hammingNorm (t : ℕ) {L w : ℕ} (hw : w ≤ L) :
    ∃ M : Fin t → Fin L → ZMod 2, ∀ j : Fin t, hammingNorm (M j) = w := by
  obtain ⟨E₀, -, hE₀⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin L))) (n := w) (by simp [hw])
  refine ⟨fun _ b ↦ if b ∈ E₀ then 1 else 0, fun _ ↦ ?_⟩
  rw [hammingNorm, ← hE₀]; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Extending each row of a `t × (|S| - 1)` binary matrix `M` of row Hamming weight `l - 1` by
setting `1` at `s₀` produces `s₀`-anchored binary vectors `ι : Fin t → S → ZMod 2` of exact
Hamming weight `l` whose coordinatewise product has Hamming weight `1` plus the number of
all-ones columns of `M`. -/
theorem exists_hammingNorm_eq_of_binaryMatrix {S : Type*} [Fintype S] {t l : ℕ}
    (hl₁ : 1 ≤ l) (s₀ : S) (M : Fin t → Fin (Fintype.card S - 1) → ZMod 2)
    (hM : ∀ j : Fin t, hammingNorm (M j) = l - 1) :
    ∃ ι : Fin t → S → ZMod 2, (∀ j : Fin t, ι j s₀ = 1) ∧
      (∀ j : Fin t, hammingNorm (ι j) = l) ∧
      hammingNorm (fun s ↦ ∏ j : Fin t, ι j s) =
        1 + (Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).card := by
  classical
  let emb := complEmb s₀
  let A : Fin t → Finset S := fun j ↦ insert s₀ ((Finset.univ.filter fun b ↦ M j b ≠ 0).map emb)
  have hs₀_not : ∀ u : Finset (Fin (Fintype.card S - 1)), s₀ ∉ u.map emb := fun u ↦ by
    simp only [Finset.mem_map, not_exists, not_and]; exact fun b _ ↦ complEmb_ne s₀ b
  let ι : Fin t → S → ZMod 2 := fun j s ↦ if s ∈ A j then 1 else 0
  have hι_one : ∀ j s, ι j s = 1 ↔ s ∈ A j := fun j s ↦ by
    simp only [ι]; split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h
  refine ⟨ι, fun j ↦ (hι_one j s₀).mpr (Finset.mem_insert_self _ _), fun j ↦ ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun s ↦ ι j s ≠ 0) = A j := by
      ext s; simp [zmod2_ne_zero_iff, hι_one]
    rw [hammingNorm, hfilt]; dsimp only [A]
    rw [Finset.card_insert_of_notMem (hs₀_not _), Finset.card_map]
    have hw := hM j; rw [hammingNorm] at hw; omega
  · have hfilt : (Finset.univ.filter fun s : S ↦ (∏ j : Fin t, ι j s) ≠ 0) =
        insert s₀ ((Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).map emb) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, prod_zmod2_ne_zero_iff, hι_one, A,
        Finset.mem_insert, Finset.mem_map]
      simp only [zmod2_ne_zero_iff]
      refine ⟨fun hs ↦ ?_, ?_⟩
      · by_cases hss₀ : s = s₀
        · exact Or.inl hss₀
        · obtain ⟨b₀, hb₀⟩ := exists_complEmb_eq hss₀
          refine Or.inr ⟨b₀, fun j ↦ ?_, hb₀⟩
          rcases hs j with h | ⟨b, hb, hbs⟩
          · exact False.elim (hss₀ h)
          · rwa [← emb.injective (hbs.trans hb₀.symm)]
      · rintro (rfl | ⟨b, hb, rfl⟩) j
        · exact Or.inl rfl
        · exact Or.inr ⟨b, hb j, rfl⟩
    rw [hammingNorm, hfilt, Finset.card_insert_of_notMem (hs₀_not _), Finset.card_map, Nat.add_comm]

/-- Pruning each `s₀`-anchored binary vector `ι j` of Hamming weight at least `l` on `S \ {s₀}`
yields a `t × (|S| - 1)` binary matrix `M` of exact row Hamming weight `l - 1` whose all-ones
column count plus `1` is at most the Hamming weight of `fun s ↦ ∏ j, ι j s`. -/
theorem exists_binaryMatrix_le_of_hammingNorm_ge {S : Type*} [Fintype S] {t l : ℕ}
    (hl₁ : 1 ≤ l) (s₀ : S) (ι : Fin t → S → ZMod 2)
    (hι₀ : ∀ j : Fin t, ι j s₀ = 1) (hι : ∀ j : Fin t, l ≤ hammingNorm (ι j)) :
    ∃ M : Fin t → Fin (Fintype.card S - 1) → ZMod 2,
      (∀ j : Fin t, hammingNorm (M j) = l - 1) ∧
      1 + (Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).card ≤
        hammingNorm (fun s ↦ ∏ j : Fin t, ι j s) := by
  classical
  let B : Fin t → Finset S := fun j ↦ Finset.univ.filter fun s ↦ ι j s ≠ 0
  have hs₀B : ∀ j : Fin t, s₀ ∈ B j := fun j ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, zmod2_ne_zero_iff.mpr (hι₀ j)⟩
  have hexistsE : ∀ j : Fin t, ∃ E ⊆ (B j).erase s₀, E.card = l - 1 := fun j ↦ by
    have hle : l ≤ (B j).card := hι j
    exact Finset.exists_subset_card_eq (by rw [Finset.card_erase_of_mem (hs₀B j)]; omega)
  choose E hEsub hEcard using hexistsE
  let emb := complEmb s₀
  let M : Fin t → Fin (Fintype.card S - 1) → ZMod 2 := fun j b ↦ if emb b ∈ E j then 1 else 0
  have hMone : ∀ j b, M j b = 1 ↔ emb b ∈ E j := fun j b ↦ by
    simp only [M]; split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h
  refine ⟨M, fun j ↦ ?_, ?_⟩
  · rw [hammingNorm, show (Finset.univ.filter fun b ↦ M j b ≠ 0) =
      (Finset.univ.filter fun b ↦ emb b ∈ E j) by simp [zmod2_ne_zero_iff, hMone]]
    have hmap : (Finset.univ.filter fun b ↦ emb b ∈ E j).map emb = E j := by
      ext s; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨_, hb, rfl⟩; exact hb, fun hsE ↦ ?_⟩
      obtain ⟨b, hb⟩ := exists_complEmb_eq (Finset.mem_erase.mp (hEsub j hsE)).1
      exact ⟨b, hb.symm ▸ hsE, hb⟩
    simpa [Finset.card_map, hEcard j] using congrArg Finset.card hmap
  · have hnot : s₀ ∉ (Finset.univ.filter fun b ↦ ∀ j, M j b = 1).map emb := by
      simp only [Finset.mem_map, not_exists, not_and]; exact fun b _ ↦ complEmb_ne s₀ b
    have hsub : insert s₀ ((Finset.univ.filter fun b ↦ ∀ j, M j b = 1).map emb) ⊆
        Finset.univ.filter (fun s : S ↦ (∏ j : Fin t, ι j s) ≠ 0) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, prod_zmod2_ne_zero_iff]
      rcases Finset.mem_insert.mp hs with rfl | h
      · exact hι₀
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h; intro j
        have hbB : emb b ∈ B j :=
          Finset.erase_subset s₀ (B j) (hEsub j ((hMone j b).mp ((Finset.mem_filter.mp hb).2 j)))
        exact zmod2_ne_zero_iff.mp (Finset.mem_filter.mp hbB).2
    rw [hammingNorm]
    simpa [Finset.card_insert_of_notMem hnot, Finset.card_map, Nat.add_comm] using
      Finset.card_le_card hsub

/-- Minimum value of `1` plus the all-ones column count across all `t × L` matrices over `ZMod 2`
whose rows each have Hamming weight `l - 1`. -/
noncomputable def minBinaryLinkageWeight (t L l : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ M : Fin t → Fin L → ZMod 2, (∀ j : Fin t, hammingNorm (M j) = l - 1) ∧
    v = 1 + (Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).card}

lemma minBinaryLinkageWeight_def (t L l : ℕ) :
    minBinaryLinkageWeight t L l =
      sInf {v : ℕ | ∃ M : Fin t → Fin L → ZMod 2, (∀ j : Fin t, hammingNorm (M j) = l - 1) ∧
        v = 1 + (Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).card} := by rfl

/-- When `1 ≤ l ≤ L + 1`, `minBinaryLinkageWeight t L l` is attained by a `t × L` binary matrix of
row Hamming weight `l - 1`. -/
theorem isLeast_minBinaryLinkageWeight (t : ℕ) {L l : ℕ} (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) :
    IsLeast {v : ℕ | ∃ M : Fin t → Fin L → ZMod 2, (∀ j : Fin t, hammingNorm (M j) = l - 1) ∧
      v = 1 + (Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).card}
      (minBinaryLinkageWeight t L l) := by
  obtain ⟨M₀, hM₀⟩ := exists_binaryMatrix_row_hammingNorm t (L := L) (w := l - 1) (by omega)
  rw [minBinaryLinkageWeight_def]
  exact ⟨Nat.sInf_mem ⟨_, M₀, hM₀, rfl⟩, fun _ hx ↦ Nat.sInf_le hx⟩

/-- Minimum product Hamming weight over `s₀`-anchored binary vectors in `S → ZMod 2` coincides
under threshold weight `l ≤ hammingNorm (ι j)` and exact weight `hammingNorm (ι j) = l`, and
equals `minBinaryLinkageWeight t (Fintype.card S - 1) l`. -/
theorem sInf_hammingNorm_prod_eq_minBinaryLinkageWeight {S : Type*} [Fintype S] (t : ℕ) {l : ℕ}
    (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (s₀ : S) :
    sInf {w : ℕ | ∃ ι : Fin t → S → ZMod 2, (∀ j : Fin t, ι j s₀ = 1) ∧
      (∀ j : Fin t, l ≤ hammingNorm (ι j)) ∧ w = hammingNorm (fun s ↦ ∏ j : Fin t, ι j s)} =
      minBinaryLinkageWeight t (Fintype.card S - 1) l ∧
    sInf {w : ℕ | ∃ ι : Fin t → S → ZMod 2, (∀ j : Fin t, ι j s₀ = 1) ∧
      (∀ j : Fin t, hammingNorm (ι j) = l) ∧ w = hammingNorm (fun s ↦ ∏ j : Fin t, ι j s)} =
      minBinaryLinkageWeight t (Fintype.card S - 1) l := by
  have hleast := isLeast_minBinaryLinkageWeight t hl₁ (L := Fintype.card S - 1) (by omega)
  obtain ⟨M, hM, hv_eq⟩ := hleast.1
  obtain ⟨ι₀, hι₀_one, hι₀_eq, hι₀_prod⟩ := exists_hammingNorm_eq_of_binaryMatrix hl₁ s₀ M hM
  have hmem_eq : minBinaryLinkageWeight t (Fintype.card S - 1) l ∈
      {w : ℕ | ∃ ι : Fin t → S → ZMod 2, (∀ j, ι j s₀ = 1) ∧ (∀ j, hammingNorm (ι j) = l) ∧
        w = hammingNorm (fun s ↦ ∏ j, ι j s)} := ⟨ι₀, hι₀_one, hι₀_eq, hv_eq.trans hι₀_prod.symm⟩
  have hmem_ge : minBinaryLinkageWeight t (Fintype.card S - 1) l ∈
      {w : ℕ | ∃ ι : Fin t → S → ZMod 2, (∀ j, ι j s₀ = 1) ∧ (∀ j, l ≤ hammingNorm (ι j)) ∧
        w = hammingNorm (fun s ↦ ∏ j, ι j s)} :=
    ⟨ι₀, hι₀_one, fun j ↦ (hι₀_eq j).ge, hv_eq.trans hι₀_prod.symm⟩
  have hlb : ∀ w, (∃ ι : Fin t → S → ZMod 2, (∀ j, ι j s₀ = 1) ∧ (∀ j, l ≤ hammingNorm (ι j)) ∧
      w = hammingNorm (fun s ↦ ∏ j, ι j s)) →
      minBinaryLinkageWeight t (Fintype.card S - 1) l ≤ w := by
    rintro _ ⟨ι, hι₁, hι₂, rfl⟩
    obtain ⟨M', hM', hle'⟩ := exists_binaryMatrix_le_of_hammingNorm_ge hl₁ s₀ ι hι₁ hι₂
    exact (hleast.2 ⟨M', hM', rfl⟩).trans hle'
  refine ⟨le_antisymm (Nat.sInf_le hmem_ge) (hlb _ (Nat.sInf_mem ⟨_, hmem_ge⟩)),
    le_antisymm (Nat.sInf_le hmem_eq) ?_⟩
  obtain ⟨ι, hι₁, hι₂, hEq⟩ := Nat.sInf_mem ⟨_, hmem_eq⟩
  exact hlb _ ⟨ι, hι₁, fun j ↦ (hι₂ j).ge, hEq⟩

/-- Double-counting lower bound on all-ones columns: in any `t × L` matrix over `ZMod 2` whose
rows each have Hamming weight `l - 1` (with `1 ≤ l ≤ L + 1`), at least `L - (L + 1 - l) * t`
columns consist entirely of ones. -/
theorem card_allOnes_ge_of_row_hammingNorm {t L l : ℕ} (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1)
    (M : Fin t → Fin L → ZMod 2) (hM : ∀ j : Fin t, hammingNorm (M j) = l - 1) :
    L - (L + 1 - l) * t ≤ (Finset.univ.filter fun b : Fin L ↦ ∀ j : Fin t, M j b = 1).card := by
  let onesCols := Finset.univ.filter fun b : Fin L ↦ ∀ j : Fin t, M j b = 1
  let zeroCols := Finset.univ.filter fun b : Fin L ↦ ¬ (∀ j : Fin t, M j b = 1)
  have hcompl : onesCols.card + zeroCols.card = L := by
    simpa [onesCols, zeroCols, Finset.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
        (fun b : Fin L ↦ ∀ j : Fin t, M j b = 1)
  have hrow_zeros : ∀ j : Fin t,
      (∑ b ∈ zeroCols, if M j b = 0 then (1 : ℕ) else 0) = L + 1 - l := fun j ↦ by
    have hall : (Finset.univ.filter fun b : Fin L ↦ ¬ M j b ≠ 0) =
        zeroCols.filter fun b : Fin L ↦ M j b = 0 := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, zeroCols]
      exact ⟨fun hb0 ↦ ⟨fun hall ↦ absurd (hall j) (by rw [hb0]; decide), hb0⟩, And.right⟩
    rw [Finset.sum_boole, Nat.cast_id, ← hall]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
      (fun b : Fin L ↦ M j b ≠ 0)
    rw [Finset.card_fin] at hpart; have hw := hM j; rw [hammingNorm] at hw; omega
  have hcol_zeros : ∀ b ∈ zeroCols, 1 ≤ ∑ j : Fin t, if M j b = 0 then (1 : ℕ) else 0 :=
    fun b hb ↦ by
      have hnot := (Finset.mem_filter.mp hb).2; push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
      rw [Finset.sum_boole, Nat.cast_id, Finset.one_le_card]
      exact ⟨j₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j₀, not_not.mp (mt zmod2_ne_zero_iff.mp hj₀)⟩⟩
  have hzero_le : zeroCols.card ≤ (L + 1 - l) * t := by
    calc zeroCols.card = ∑ x ∈ zeroCols, (1 : ℕ) := by simp
      _ ≤ ∑ b ∈ zeroCols, ∑ j : Fin t, if M j b = 0 then (1 : ℕ) else 0 :=
          Finset.sum_le_sum hcol_zeros
      _ = ∑ j : Fin t, ∑ b ∈ zeroCols, if M j b = 0 then (1 : ℕ) else 0 := Finset.sum_comm
      _ = (L + 1 - l) * t := by
          simp only [hrow_zeros, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
  change L - (L + 1 - l) * t ≤ onesCols.card; omega

/-- Double-counting obstruction to zero all-ones columns: if a `t × L` matrix over `ZMod 2` has
row Hamming weight `l - 1` and every column contains at least one `0`, then
`(l - 1) * t ≤ L * (t - 1)`. -/
theorem mul_le_of_forall_col_exists_zero {t L l : ℕ}
    (M : Fin t → Fin L → ZMod 2) (hM : ∀ j : Fin t, hammingNorm (M j) = l - 1)
    (hnoOne : (Finset.univ.filter fun b : Fin L ↦ ∀ j : Fin t, M j b = 1).card = 0) :
    (l - 1) * t ≤ L * (t - 1) := by
  have hrow : ∀ j : Fin t, (∑ b : Fin L, if M j b = 1 then (1 : ℕ) else 0) = l - 1 := fun j ↦ by
    rw [Finset.sum_boole, Nat.cast_id]; simpa only [hammingNorm, zmod2_ne_zero_iff] using hM j
  have hcol : ∀ b : Fin L, (∑ j : Fin t, if M j b = 1 then (1 : ℕ) else 0) ≤ t - 1 := fun b ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
    have hnot : ¬ (∀ j : Fin t, M j b = 1) := fun hall ↦ by
      have : 0 < (Finset.univ.filter fun b' : Fin L ↦ ∀ j : Fin t, M j b' = 1).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hall⟩⟩
      omega
    push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
    have hle := Finset.card_le_card (s := Finset.univ.filter fun j : Fin t ↦ M j b = 1)
      (t := (Finset.univ : Finset (Fin t)).erase j₀) fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hj₀ (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
    rwa [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin] at hle
  have hsum_rows :
      (∑ j : Fin t, ∑ b : Fin L, if M j b = 1 then (1 : ℕ) else 0) = (l - 1) * t := by
    simp only [hrow, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
  rw [← hsum_rows, Finset.sum_comm]
  exact (Finset.sum_le_sum fun b _ ↦ hcol b).trans (by simp)

/-! ### Extremal cyclic binary family and column-intersection counts -/

/-- Cyclic `(0,1)`-vector $\mathbf{x}_j \in \{0,1\}^L$ for dataset index `j : Fin t`, whose `k`-th
coordinate equals `1` iff some `r` in `[j * (L / t) + 1, j * (L / t) + l - 1]` satisfies
`cyclicMod1 r L = k + 1`. -/
def cyclicWorstCaseVec (t L l : ℕ) (j : Fin t) : Fin L → ZMod 2 := fun k ↦
  if ∃ r ∈ Finset.Ico (j.1 * (L / t) + 1) (j.1 * (L / t) + l), cyclicMod1 r L = k.1 + 1
  then 1 else 0

lemma cyclicWorstCaseVec_def (t L l : ℕ) (j : Fin t) :
    cyclicWorstCaseVec t L l j = fun k ↦
      if ∃ r ∈ Finset.Ico (j.1 * (L / t) + 1) (j.1 * (L / t) + l), cyclicMod1 r L = k.1 + 1
      then 1 else 0 := by rfl

lemma cyclicWorstCaseVec_apply (t L l : ℕ) (j : Fin t) (k : Fin L) :
    cyclicWorstCaseVec t L l j k =
      if ∃ r ∈ Finset.Ico (j.1 * (L / t) + 1) (j.1 * (L / t) + l), cyclicMod1 r L = k.1 + 1
      then 1 else 0 := by rfl

/-- Entry `k` of `cyclicWorstCaseVec t L l j` equals `1` iff there exists `r` in the guarded range
`j * (L / t) + 1 ≤ r` and `r + 1 ≤ j * (L / t) + l` with `cyclicMod1 r L = k + 1`. -/
@[simp] theorem cyclicWorstCaseVec_eq_one_iff (t L l : ℕ) (j : Fin t) (k : Fin L) :
    cyclicWorstCaseVec t L l j k = 1 ↔
      ∃ r : ℕ, j.1 * (L / t) + 1 ≤ r ∧ r + 1 ≤ j.1 * (L / t) + l ∧
        cyclicMod1 r L = k.1 + 1 := by
  rw [cyclicWorstCaseVec_apply]; split_ifs with h
  · obtain ⟨r, hr, hmod⟩ := h; rw [Finset.mem_Ico] at hr
    exact iff_of_true rfl ⟨r, hr.1, by omega, hmod⟩
  · exact iff_of_false (by decide) fun ⟨r, hr₁, hr₂, hmod⟩ ↦
      h ⟨r, Finset.mem_Ico.mpr ⟨hr₁, by omega⟩, hmod⟩

@[simp] lemma cyclicWorstCaseVec_eq_zero_iff (t L l : ℕ) (j : Fin t) (k : Fin L) :
    cyclicWorstCaseVec t L l j k = 0 ↔
      ¬ ∃ r : ℕ, j.1 * (L / t) + 1 ≤ r ∧ r + 1 ≤ j.1 * (L / t) + l ∧
        cyclicMod1 r L = k.1 + 1 := by
  rw [← not_iff_not, ← Ne, zmod2_ne_zero_iff, cyclicWorstCaseVec_eq_one_iff, not_not]

lemma cyclicWorstCaseVec_ne_zero_iff (t L l : ℕ) (j : Fin t) (k : Fin L) :
    cyclicWorstCaseVec t L l j k ≠ 0 ↔ cyclicWorstCaseVec t L l j k = 1 := zmod2_ne_zero_iff

private lemma div_pos_of_pos_of_dvd {t L : ℕ} (hL : 0 < L) (hdvd : t ∣ L) : 0 < L / t :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have := Nat.div_mul_cancel hdvd; rw [h0, Nat.zero_mul] at this; omega

private lemma add_mod_sub_mod {a i L : ℕ} (ha : a < L) (hi : i < L) :
    ((a + i) % L + L - a) % L = i := by
  rw [show (a + i) % L + L - a = (a + i) % L + (L - a) by omega, Nat.mod_add_mod,
    show a + i + (L - a) = i + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma add_sub_mod_mod {a k L : ℕ} (ha : a < L) (hk : k < L) :
    (a + (k + L - a) % L) % L = k := by
  rw [Nat.add_mod_mod, show a + (k + L - a) = k + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hk]

private lemma cyclicWorstCaseVec_eq_one_iff_mod {t L l : ℕ} (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (j : Fin t) (k : Fin L) :
    cyclicWorstCaseVec t L l j k = 1 ↔ (k.1 + L - j.1 * (L / t)) % L < l - 1 := by
  have hd_pos : 0 < L / t := div_pos_of_pos_of_dvd (Nat.zero_lt_of_lt k.2) hdvd
  have hL_eq : t * (L / t) = L := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
  have haj_lt : j.1 * (L / t) < L := (Nat.mul_lt_mul_of_pos_right j.2 hd_pos).trans_eq hL_eq
  rw [cyclicWorstCaseVec_eq_one_iff]
  refine ⟨fun ⟨r, hr₁, hr₂, hmod⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [cyclicMod1_def] at hmod
    have hrmod : k.1 = (j.1 * (L / t) + ((r - 1) - j.1 * (L / t))) % L := by
      rw [show j.1 * (L / t) + ((r - 1) - j.1 * (L / t)) = r - 1 by omega]; omega
    rw [hrmod, add_mod_sub_mod haj_lt (by omega)]; omega
  · refine ⟨j.1 * (L / t) + (k.1 + L - j.1 * (L / t)) % L + 1, by omega, by omega, ?_⟩
    rw [cyclicMod1_def, Nat.add_sub_cancel, add_sub_mod_mod haj_lt k.2]

/-- Each cyclic vector `cyclicWorstCaseVec t L l j` has Hamming weight `l - 1` whenever `t ∣ L`
and `1 ≤ l ≤ L + 1`. -/
theorem hammingNorm_cyclicWorstCaseVec {t L l : ℕ} (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (j : Fin t) :
    hammingNorm (cyclicWorstCaseVec t L l j) = l - 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain rfl : l = 1 := by omega
    simp [hammingNorm]
  · have hd_pos : 0 < L / t := div_pos_of_pos_of_dvd hL hdvd
    have haj_lt : j.1 * (L / t) < L := (Nat.mul_lt_mul_of_pos_right j.2 hd_pos).trans_eq
      (by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd])
    rw [hammingNorm, ← Finset.card_fin (l - 1)]
    apply Finset.card_bij (fun (k : Fin L) hk ↦
      (⟨(k.1 + L - j.1 * (L / t)) % L, by
        have hk' := (Finset.mem_filter.mp hk).2
        rwa [cyclicWorstCaseVec_ne_zero_iff, cyclicWorstCaseVec_eq_one_iff_mod hdvd hl₁ hlL]
          at hk'⟩ : Fin (l - 1)))
    · exact fun _ _ ↦ Finset.mem_univ _
    · intro k₁ _ k₂ _ heq
      have hval := congrArg Fin.val heq; dsimp only at hval; ext
      rw [← add_sub_mod_mod haj_lt k₁.2, hval, add_sub_mod_mod haj_lt k₂.2]
    · intro m _
      let k : Fin L := ⟨(j.1 * (L / t) + m.1) % L, Nat.mod_lt _ hL⟩
      have hk_mod : (k.1 + L - j.1 * (L / t)) % L = m.1 := add_mod_sub_mod haj_lt (by omega)
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, Fin.ext hk_mod⟩
      rw [cyclicWorstCaseVec_ne_zero_iff, cyclicWorstCaseVec_eq_one_iff_mod hdvd hl₁ hlL, hk_mod]
      exact m.2

private lemma forall_cyclicWorstCaseVec_eq_one_iff {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (k : Fin L) :
    (∀ j : Fin t, cyclicWorstCaseVec t L l j k = 1) ↔
      (L / t) * (t - 1) + k.1 % (L / t) < l - 1 := by
  set d := L / t
  have hd_mul : d * t = L := Nat.div_mul_cancel hdvd
  have hd_pos : 0 < d := div_pos_of_pos_of_dvd (Nat.zero_lt_of_lt k.2) hdvd
  set q : ℕ := k.1 / d; set r : ℕ := k.1 % d
  have hqr : d * q + r = k.1 := Nat.div_add_mod k.1 d
  have hr_lt : r < d := Nat.mod_lt k.1 hd_pos
  have hq_lt : q < t := by
    by_contra hge; have := hd_mul ▸ Nat.mul_le_mul_left d (Nat.le_of_not_lt hge); omega
  have hrem_lt : ∀ s < t, s * d + r < L := fun s hs ↦ by
    calc s * d + r < (s + 1) * d := by ring_nf; omega
      _ ≤ t * d := Nat.mul_le_mul_right d hs
      _ = L := by rw [Nat.mul_comm, hd_mul]
  have hshift : ∀ j : Fin t,
      (k.1 + L - j.1 * d) % L = (if j.1 ≤ q then q - j.1 else q + t - j.1) * d + r := fun j ↦ by
    by_cases hjq : j.1 ≤ q <;> simp only [hjq, ↓reduceIte]
    · have hdec : k.1 + L - j.1 * d = ((q - j.1) * d + r) + L := by
        have := Nat.mul_comm d q; have := Nat.sub_mul q j.1 d
        have := Nat.mul_le_mul_right d hjq; omega
      rw [hdec, Nat.add_mod_right, Nat.mod_eq_of_lt (hrem_lt _ (by omega))]
    · have hdec : k.1 + L - j.1 * d = (q + t - j.1) * d + r := by
        have := Nat.mul_comm d q; have := Nat.mul_comm t d
        have : (q + t - j.1) * d = q * d + t * d - j.1 * d := by rw [Nat.sub_mul, Nat.add_mul]
        have := Nat.mul_le_mul_right d (le_of_lt j.2); omega
      rw [hdec, Nat.mod_eq_of_lt (hrem_lt _ (by omega))]
  refine ⟨fun h ↦ ?_, fun hmax j ↦ ?_⟩
  · by_cases hq1 : q + 1 < t
    · have hj₀ := (cyclicWorstCaseVec_eq_one_iff_mod hdvd hl₁ hlL ⟨q + 1, hq1⟩ k).mp
        (h ⟨q + 1, hq1⟩)
      rw [hshift] at hj₀; simp only [show ¬ q + 1 ≤ q by omega, ↓reduceIte] at hj₀
      rwa [show q + t - (q + 1) = t - 1 by omega, Nat.mul_comm] at hj₀
    · have hj₀ := (cyclicWorstCaseVec_eq_one_iff_mod hdvd hl₁ hlL ⟨0, by omega⟩ k).mp
        (h ⟨0, by omega⟩)
      rw [hshift] at hj₀; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hj₀
      rwa [show q = t - 1 by omega, Nat.mul_comm] at hj₀
  · rw [cyclicWorstCaseVec_eq_one_iff_mod hdvd hl₁ hlL, hshift j]
    have hs_le : (if j.1 ≤ q then q - j.1 else q + t - j.1) ≤ t - 1 := by split_ifs <;> omega
    have hmul : (if j.1 ≤ q then q - j.1 else q + t - j.1) * d ≤ d * (t - 1) :=
      (Nat.mul_le_mul_right d hs_le).trans_eq (Nat.mul_comm _ d)
    omega

/-- Below or at the threshold `l ≤ (L / t) * (t - 1) + 1`, the cyclic family has zero all-ones
columns. -/
theorem card_allOnes_cyclicWorstCaseVec_of_le {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (hle : l ≤ (L / t) * (t - 1) + 1) :
    (Finset.univ.filter fun k : Fin L ↦
      ∀ j : Fin t, cyclicWorstCaseVec t L l j k = 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro k hk
  have := (forall_cyclicWorstCaseVec_eq_one_iff ht hdvd hl₁ hlL k).mp (Finset.mem_filter.mp hk).2
  omega

/-- Above the threshold `(L / t) * (t - 1) + 1 < l`, the cyclic family has `L - (L + 1 - l) * t`
all-ones columns (`L + 1 - l` parenthesizes $L - \ell + 1$ in `ℕ` without truncation at
$\ell = L + 1$). -/
theorem card_allOnes_cyclicWorstCaseVec_of_gt {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (hgt : (L / t) * (t - 1) + 1 < l) :
    (Finset.univ.filter fun k : Fin L ↦ ∀ j : Fin t, cyclicWorstCaseVec t L l j k = 1).card =
      L - (L + 1 - l) * t := by
  set d := L / t
  have hd_mul : d * t = L := Nat.div_mul_cancel hdvd
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, d] at hgt; omega
  have hd_pos : 0 < d := div_pos_of_pos_of_dvd hL hdvd
  let δ : ℕ := (l - 1) - d * (t - 1)
  have hdt : d * (t - 1) + d = L := by
    calc d * (t - 1) + d = d * (t - 1 + 1) := by ring
      _ = L := by rw [show t - 1 + 1 = t by omega, hd_mul]
  have hδ_le : δ ≤ d := by omega
  have hcard : (Finset.univ.filter fun k : Fin L ↦
      ∀ j : Fin t, cyclicWorstCaseVec t L l j k = 1).card = t * δ := by
    trans (Finset.univ : Finset (Fin t × Fin δ)).card
    · apply Finset.card_bij (fun (k : Fin L) hk ↦
        ((⟨k.1 / d, by
            by_contra hge; have := hd_mul ▸ Nat.mul_le_mul_left d (Nat.le_of_not_lt hge)
            have := Nat.div_add_mod k.1 d; omega⟩ : Fin t),
         (⟨k.1 % d, by
            have h1 := (forall_cyclicWorstCaseVec_eq_one_iff ht hdvd hl₁ hlL k).mp
              (Finset.mem_filter.mp hk).2
            change d * (t - 1) + k.1 % d < l - 1 at h1; omega⟩ : Fin δ)))
      · exact fun _ _ ↦ Finset.mem_univ _
      · intro k₁ _ k₂ _ heq
        have hq := congrArg (fun p : Fin t × Fin δ ↦ p.1.1) heq
        have hr := congrArg (fun p : Fin t × Fin δ ↦ p.2.1) heq
        dsimp only at hq hr; ext
        rw [← Nat.div_add_mod k₁.1 d, ← Nat.div_add_mod k₂.1 d, hq, hr]
      · rintro ⟨q, r⟩ _
        have hr_d : r.1 < d := lt_of_lt_of_le r.2 hδ_le
        let k : Fin L := ⟨d * q.1 + r.1, by
          calc d * q.1 + r.1 < d * (q.1 + 1) := by ring_nf; omega
            _ ≤ L := hd_mul ▸ Nat.mul_le_mul_left d q.2⟩
        have hdiv_k : k.1 / d = q.1 := by
          dsimp only [k]
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt hr_d, Nat.zero_add]
        have hmod_k : k.1 % d = r.1 := by
          dsimp only [k]; rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_d]
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩,
          Prod.ext (Fin.ext hdiv_k) (Fin.ext hmod_k)⟩
        rw [forall_cyclicWorstCaseVec_eq_one_iff ht hdvd hl₁ hlL]
        change d * (t - 1) + k.1 % d < l - 1; rw [hmod_k]; have := r.2; omega
    · simp
  rw [hcard, show L + 1 - l = d - δ by omega, Nat.sub_mul, hd_mul, Nat.mul_comm δ t]
  have := (Nat.mul_le_mul_left t hδ_le).trans_eq (by rw [Nat.mul_comm, hd_mul]); omega

/-- Above `(L / t) * (t - 1) + 1 < l` when `2 ≤ t` and `t ∣ L` (`1 ≤ l ≤ L + 1`), every `t × L`
binary matrix of row weight `l - 1` has an all-ones column, so `1 < minBinaryLinkageWeight t L l`.
-/
theorem one_lt_minBinaryLinkageWeight_of_gt {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (hgt : (L / t) * (t - 1) + 1 < l) :
    1 < minBinaryLinkageWeight t L l := by
  obtain ⟨M, hM, hv⟩ := (isLeast_minBinaryLinkageWeight t hl₁ hlL).1
  by_contra hle1
  have hcnt := mul_le_of_forall_col_exists_zero M hM (by omega)
  have hd_mul := Nat.div_mul_cancel hdvd
  have hcontra : L * (t - 1) < (l - 1) * t := by
    calc L * (t - 1) = (L / t) * t * (t - 1) := by rw [hd_mul]
      _ = (L / t) * (t - 1) * t := Nat.mul_right_comm _ _ _
      _ < (l - 1) * t := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- At or below `l ≤ (L / t) * (t - 1) + 1` when `2 ≤ t` and `t ∣ L`, the cyclic binary family
achieves `minBinaryLinkageWeight t L l = 1`. -/
theorem minBinaryLinkageWeight_eq_one_of_le {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (hle : l ≤ (L / t) * (t - 1) + 1) :
    minBinaryLinkageWeight t L l = 1 := by
  have hleast := isLeast_minBinaryLinkageWeight t hl₁ hlL
  obtain ⟨_, _, hv⟩ := hleast.1
  have hle1 : minBinaryLinkageWeight t L l ≤ 1 := by
    simpa [card_allOnes_cyclicWorstCaseVec_of_le ht hdvd hl₁ hlL hle] using
      hleast.2 ⟨cyclicWorstCaseVec t L l, hammingNorm_cyclicWorstCaseVec hdvd hl₁ hlL, rfl⟩
  omega

/-- Above `(L / t) * (t - 1) + 1 < l` when `2 ≤ t` and `t ∣ L`, double counting and the cyclic
binary family yield `minBinaryLinkageWeight t L l = L + 1 - (L + 1 - l) * t`. -/
theorem minBinaryLinkageWeight_eq_of_gt {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L)
    (hl₁ : 1 ≤ l) (hlL : l ≤ L + 1) (hgt : (L / t) * (t - 1) + 1 < l) :
    minBinaryLinkageWeight t L l = L + 1 - (L + 1 - l) * t := by
  have hleast := isLeast_minBinaryLinkageWeight t hl₁ hlL
  obtain ⟨M, hM, hv⟩ := hleast.1
  have hd_mul := Nat.div_mul_cancel hdvd
  have hprod_le : (L + 1 - l) * t ≤ L := by
    have : L / t * (t - 1) + L / t = L := by
      rw [← Nat.mul_succ, show (t - 1).succ = t by omega, hd_mul]
    exact (Nat.mul_le_mul_right t (by omega)).trans_eq hd_mul
  have hge := card_allOnes_ge_of_row_hammingNorm hl₁ hlL M hM
  have hle := hleast.2 ⟨cyclicWorstCaseVec t L l, hammingNorm_cyclicWorstCaseVec hdvd hl₁ hlL, rfl⟩
  rw [card_allOnes_cyclicWorstCaseVec_of_gt ht hdvd hl₁ hlL hgt] at hle
  omega

end Papers.arxiv_2506_18405
