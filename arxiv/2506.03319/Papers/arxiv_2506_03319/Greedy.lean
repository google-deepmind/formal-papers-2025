module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Daniel W. Cranston, "A
   Linear Kernel for Independent Set Reconfiguration in Planar Graphs", arXiv:2506.03319 (v2),
   https://arxiv.org/abs/2506.03319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03319.Defs

import Mathlib.Data.Finset.Card

/-!
# Greedy, Weakly Greedy, Clean Independent Sets, and Important Key Vertices

This module defines greedy, weakly greedy, $3$-clean, $(2,2)$-clean, weakly clean, and clean
independent sets together with key-vertex importance predicates used throughout Section 3 of
Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for Independent Set Reconfiguration in
Planar Graphs* (`arXiv:2506.03319v2`).

## Main definitions

- `IsGreedy`, `IsWeaklyGreedyWith`: greedy and weakly greedy independent sets.
- `IsThreeClean`, `IsTwoTwoClean`, `IsWeaklyClean`, `IsClean`: clean independent set predicates.
- `IsImportantIn`, `IsImportantForIn`: important key vertices relative to a vertex subset `S`.

## Main results

- `IsGreedy.symm`, `IsGreedy.of_replace`, `IsGreedy.exists_tokenJumpReachableWithin`,
  `IsWeaklyGreedyWith.tokenJumpReachableWithin_of_activation`, `IsThreeClean.mono_right`,
  `IsTwoTwoClean.mono_right`, `IsClean.mono_right`, `IsImportantForIn.isImportantIn`.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`):
- Section 3.1 (`sec:planar`): `IsGreedy`, `IsWeaklyGreedyWith`, symmetry of `IsGreedy`.
- Section 3.3 (`sec:clean`): `IsThreeClean`, `IsTwoTwoClean`, `IsWeaklyClean`, `IsClean`.
- Section 3.4–3.5 (`sec:combining`, `sec:weaklyclean`): `IsImportantIn`, `IsImportantForIn`.
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

section GreedyAndClean

variable {V : Type*}

/-- An independent set `I` is *$I_s$-greedy* in `G` if there exist enumerations `a, b : Fin k ↪ V`
of `I_s` and of a `k`-subset of `I` (where `k = I_s.card`) aligning any shared elements at the same
index (`a i = b j → i = j`) such that every intermediate hybrid `{b i | i < t} ∪ {a i | t ≤ i}`
(`t ≤ k`) is an independent set in `G`. -/
def IsGreedy (G : SimpleGraph V) (I_s I : Finset V) : Prop :=
  G.IsIndepSet (I_s : Set V) ∧ G.IsIndepSet (I : Set V) ∧
    ∃ (a b : Fin I_s.card ↪ V),
      (∀ i, a i ∈ I_s) ∧ (∀ i, b i ∈ I) ∧ (∀ i j, a i = b j → i = j) ∧
      ∀ t : ℕ, t ≤ I_s.card →
        G.IsIndepSet
          ({v : V | (∃ i : Fin I_s.card, i.val < t ∧ b i = v) ∨
                    (∃ i : Fin I_s.card, t ≤ i.val ∧ a i = v)})

/-- Explicit unfolding of `IsGreedy`. -/
theorem isGreedy_def (G : SimpleGraph V) (I_s I : Finset V) :
    IsGreedy G I_s I =
      (G.IsIndepSet (I_s : Set V) ∧ G.IsIndepSet (I : Set V) ∧
        ∃ (a b : Fin I_s.card ↪ V),
          (∀ i, a i ∈ I_s) ∧ (∀ i, b i ∈ I) ∧ (∀ i j, a i = b j → i = j) ∧
          ∀ t : ℕ, t ≤ I_s.card →
            G.IsIndepSet
              ({v : V | (∃ i : Fin I_s.card, i.val < t ∧ b i = v) ∨
                        (∃ i : Fin I_s.card, t ≤ i.val ∧ a i = v)})) := by rfl

/-- Characterization of `IsGreedy`. -/
@[grind =]
theorem isGreedy_iff {G : SimpleGraph V} {I_s I : Finset V} :
    IsGreedy G I_s I ↔
      G.IsIndepSet (I_s : Set V) ∧ G.IsIndepSet (I : Set V) ∧
        ∃ (a b : Fin I_s.card ↪ V),
          (∀ i, a i ∈ I_s) ∧ (∀ i, b i ∈ I) ∧ (∀ i j, a i = b j → i = j) ∧
          ∀ t : ℕ, t ≤ I_s.card →
            G.IsIndepSet
              ({v : V | (∃ i : Fin I_s.card, i.val < t ∧ b i = v) ∨
                        (∃ i : Fin I_s.card, t ≤ i.val ∧ a i = v)}) := by rfl

/-- Reflexivity of `IsGreedy` on any independent set. -/
theorem IsGreedy.refl {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    IsGreedy G I I := by
  classical
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let f : Fin I.card ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ I))
  refine ⟨hI, hI, f, f, fun i ↦ (e i).2, fun i ↦ (e i).2, fun i j h ↦ f.injective h,
    fun t _ ↦ hI.mono ?_⟩
  intro v hv
  rcases hv with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> exact (e i).2

/-- Adding vertices to an independent set preserves `IsGreedy`. -/
theorem IsGreedy.mono_right {G : SimpleGraph V} {I_s I I' : Finset V}
    (h : IsGreedy G I_s I) (hsub : I ⊆ I') (hI' : G.IsIndepSet (I' : Set V)) :
    IsGreedy G I_s I' := by
  rcases h with ⟨hIs, _, a, b, ha, hb, halign, hind⟩
  exact ⟨hIs, hI', a, b, ha, fun i ↦ hsub (hb i), halign, hind⟩

/-- Every subset of an independent set `I` makes `I` greedy for it. -/
theorem IsGreedy.of_subset {G : SimpleGraph V} {I_s I : Finset V}
    (hsub : I_s ⊆ I) (hI : G.IsIndepSet (I : Set V)) : IsGreedy G I_s I :=
  (IsGreedy.refl (hI.mono (Finset.coe_subset.mpr hsub))).mono_right hsub hI

/-- Being greedy is symmetric for independent sets of equal cardinality. -/
theorem IsGreedy.symm {G : SimpleGraph V} {I₁ I₂ : Finset V}
    (hcard : I₁.card = I₂.card) (h : IsGreedy G I₁ I₂) : IsGreedy G I₂ I₁ := by
  rcases h with ⟨hI₁, hI₂, a, b, ha, hb, halign, hind⟩
  let e : Fin I₂.card ≃ Fin I₁.card := finCongr hcard.symm
  refine ⟨hI₂, hI₁, (e.toEmbedding.trans Fin.revPerm.toEmbedding).trans b,
    (e.toEmbedding.trans Fin.revPerm.toEmbedding).trans a,
    fun i ↦ hb _, fun i ↦ ha _, fun i j heq ↦ ?_, fun t ht ↦ ?_⟩
  · have hrev : (e j).rev = (e i).rev := halign (e j).rev (e i).rev heq.symm
    exact e.injective (Fin.revPerm.injective hrev.symm)
  · have hle : I₁.card - t ≤ I₁.card := Nat.sub_le _ _
    refine (hind (I₁.card - t) hle).mono ?_
    intro v hv
    simp only [Set.mem_ofPred_eq, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Fin.revPerm_apply] at hv ⊢
    rcases hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · right
      refine ⟨(e i).rev, ?_, rfl⟩
      simp only [Fin.val_rev, finCongr_apply, Fin.val_cast, e]
      omega
    · left
      refine ⟨(e i).rev, ?_, rfl⟩
      simp only [Fin.val_rev, finCongr_apply, Fin.val_cast, e]
      omega

/-- Inductive step constructor for `IsGreedy`: if replacing `v ∈ I_s \ I` by `w ∈ I \ I_s` yields
an independent set `I_next` for which `I` is greedy, then `I` is `I_s`-greedy. -/
theorem IsGreedy.of_replace [DecidableEq V] {G : SimpleGraph V} {I_s I : Finset V} {v w : V}
    (hIs : G.IsIndepSet (I_s : Set V)) (hv : v ∈ I_s) (hvI : v ∉ I)
    (hw : w ∈ I) (hwIs : w ∉ I_s)
    (hnext : IsGreedy G (insert w (I_s.erase v)) I) :
    IsGreedy G I_s I := by
  classical
  rcases hnext with ⟨hI1, hI, a₁, b₁, ha₁, hb₁, halign₁, hind₁⟩
  have hcard : (insert w (I_s.erase v)).card = I_s.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hwIs (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hv]
    have hpos : 0 < I_s.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have ha₁_eq : Finset.univ.image a₁ = insert w (I_s.erase v) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact ha₁ i
    · rw [Finset.card_image_of_injective _ a₁.injective, Finset.card_fin]
  have hw_mem_img : w ∈ Finset.univ.image a₁ := by
    rw [ha₁_eq]
    exact Finset.mem_insert_self w _
  rcases Finset.mem_image.mp hw_mem_img with ⟨iw, _, hiw⟩
  let k := I_s.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨v, hv⟩
  let b₂ : Fin (insert w (I_s.erase v)).card → V :=
    fun i ↦ if i = iw then w else b₁ i
  have hb₂_inj : Function.Injective b₂ := by
    intro i j hij
    by_cases hi : i = iw <;> by_cases hj : j = iw
    · exact hi.trans hj.symm
    · simp only [b₂, hi, hj, ↓reduceIte] at hij
      have := halign₁ iw j (hiw.trans hij)
      exact absurd this.symm hj
    · simp only [b₂, hi, hj, ↓reduceIte] at hij
      have := halign₁ iw i (hiw.trans hij.symm)
      exact absurd this.symm hi
    · simp only [b₂, hi, hj, ↓reduceIte] at hij
      exact b₁.injective hij
  let π : Fin k ≃ Fin (insert w (I_s.erase v)).card :=
    { toFun := fun i ↦
        if h0 : i.val = 0 then iw
        else if hlt : i.val ≤ iw.val then ⟨i.val - 1, by omega⟩
        else ⟨i.val, by omega⟩
      invFun := fun j ↦
        if h : j = iw then ⟨0, hk_pos⟩
        else if hlt : j.val < iw.val then ⟨j.val + 1, by omega⟩
        else ⟨j.val, by omega⟩
      left_inv := fun i ↦ by
        ext
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases hlt : i.val ≤ iw.val
          · have hne : (⟨i.val - 1, by omega⟩ : Fin (insert w (I_s.erase v)).card) ≠ iw := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            have hlt' : i.val - 1 < iw.val := by omega
            simp [h0, hlt, hne, hlt']
            omega
          · have hne : (⟨i.val, by omega⟩ : Fin (insert w (I_s.erase v)).card) ≠ iw := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            have hlt' : ¬ i.val < iw.val := by omega
            simp [h0, hlt, hne, hlt']
      right_inv := fun j ↦ by
        ext
        by_cases h : j = iw
        · subst h; simp
        · by_cases hlt : j.val < iw.val
          · have hle : j.val + 1 ≤ iw.val := by omega
            simp [h, hlt, hle]
          · have h0 : j.val ≠ 0 := by
              intro h0; exact h (Fin.ext (by omega))
            have hle : ¬ j.val ≤ iw.val := by
              intro hle; exact h (Fin.ext (by omega))
            simp [h, hlt, h0, hle] }
  let a' : Fin k → V := fun i ↦ if i.val = 0 then v else a₁ (π i)
  let b' : Fin k → V := fun i ↦ b₂ (π i)
  have ha'_mem : ∀ i, a' i ∈ I_s := by
    intro i
    by_cases h0 : i.val = 0
    · simp [a', h0, hv]
    · simp only [a', h0, ↓reduceIte]
      have hne : π i ≠ iw := by
        intro heq
        have := congrArg π.symm heq
        rw [Equiv.symm_apply_apply] at this
        have hval : i.val = 0 := by
          rw [this]; simp [π]
        exact h0 hval
      have hmem := ha₁ (π i)
      rcases Finset.mem_insert.mp hmem with hweq | herase
      · exact absurd (a₁.injective (hweq.trans hiw.symm)) hne
      · exact Finset.mem_of_mem_erase herase
  have ha'_inj : Function.Injective a' := by
    intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [a', hi, hj, ↓reduceIte] at hij
      rcases Finset.mem_insert.mp (ha₁ (π j)) with hweq | herase
      · exact absurd ((hij.trans hweq) ▸ hw) hvI
      · exact False.elim ((Finset.mem_erase.mp herase).1 hij.symm)
    · simp only [a', hi, hj, ↓reduceIte] at hij
      rcases Finset.mem_insert.mp (ha₁ (π i)) with hweq | herase
      · exact absurd ((hij.symm.trans hweq) ▸ hw) hvI
      · exact False.elim ((Finset.mem_erase.mp herase).1 hij)
    · simp only [a', hi, hj, ↓reduceIte] at hij
      exact π.injective (a₁.injective hij)
  have hb'_mem : ∀ i, b' i ∈ I := by
    intro i
    dsimp [b', b₂]
    split_ifs
    · exact hw
    · exact hb₁ (π i)
  have hb'_inj : Function.Injective b' := hb₂_inj.comp π.injective
  have halign' : ∀ i j, a' i = b' j → i = j := by
    intro i j hij
    by_cases hi : i.val = 0
    · simp only [a', hi, ↓reduceIte] at hij
      exact absurd (hij ▸ hb'_mem j) hvI
    · simp only [a', hi, ↓reduceIte] at hij
      have hπne : π i ≠ iw := by
        intro heq
        have := congrArg π.symm heq
        rw [Equiv.symm_apply_apply] at this
        have hval : i.val = 0 := by rw [this]; simp [π]
        exact hi hval
      dsimp [b', b₂] at hij
      split_ifs at hij with hjw
      · exact absurd (a₁.injective (hij.trans hiw.symm)) hπne
      · exact π.injective (halign₁ (π i) (π j) hij)
  refine ⟨hIs, hI, ⟨a', ha'_inj⟩, ⟨b', hb'_inj⟩, ha'_mem, hb'_mem, halign', fun t ht ↦ ?_⟩
  rcases t with _ | t
  · refine hIs.mono ?_
    intro x hx
    rcases hx with ⟨i, hi, _⟩ | ⟨i, _, rfl⟩
    · omega
    · exact ha'_mem i
  · by_cases htiw : t ≤ iw.val
    · refine (hind₁ t (by omega)).mono ?_
      intro x hx
      simp only [Set.mem_ofPred_eq, Function.Embedding.coeFn_mk] at hx ⊢
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · by_cases hi0 : i.val = 0
        · right
          refine ⟨iw, htiw, ?_⟩
          have hπi : π i = iw := by simp [π, hi0]
          simp [b', b₂, hπi, hiw]
        · left
          have hle : i.val ≤ iw.val := by omega
          have hπi : π i = ⟨i.val - 1, by omega⟩ := by simp [π, hi0, hle]
          have hne : π i ≠ iw := by
            rw [hπi]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          refine ⟨π i, by rw [hπi]; dsimp; omega, ?_⟩
          simp [b', b₂, hne]
      · right
        have hi0 : i.val ≠ 0 := by omega
        by_cases hle : i.val ≤ iw.val
        · have hπi : π i = ⟨i.val - 1, by omega⟩ := by simp [π, hi0, hle]
          refine ⟨π i, by rw [hπi]; dsimp; omega, ?_⟩
          simp [a', hi0]
        · have hπi : π i = ⟨i.val, by omega⟩ := by simp [π, hi0, hle]
          refine ⟨π i, by rw [hπi]; dsimp; omega, ?_⟩
          simp [a', hi0]
    · intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq, Function.Embedding.coeFn_mk] at hx hy
      have h_mem_or_w : ∀ z,
          ((∃ i : Fin k, i.val < t + 1 ∧ b' i = z) ∨ (∃ i : Fin k, t + 1 ≤ i.val ∧ a' i = z)) →
          z = w ∨
            ((∃ j : Fin (insert w (I_s.erase v)).card, j.val < t + 1 ∧ b₁ j = z) ∨
             (∃ j : Fin (insert w (I_s.erase v)).card, t + 1 ≤ j.val ∧ a₁ j = z)) := by
        intro z hz
        rcases hz with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · by_cases hi0 : i.val = 0
          · left
            have hπi : π i = iw := by simp [π, hi0]
            simp [b', b₂, hπi]
          · right; left
            have hπne : π i ≠ iw := by
              intro heq; have := congrArg π.symm heq; rw [Equiv.symm_apply_apply] at this
              have : i.val = 0 := by rw [this]; simp [π]
              exact hi0 this
            refine ⟨π i, ?_, by simp [b', b₂, hπne]⟩
            by_cases hle : i.val ≤ iw.val
            · have hπi : π i = ⟨i.val - 1, by omega⟩ := by simp [π, hi0, hle]
              rw [hπi]; dsimp; omega
            · have hπi : π i = ⟨i.val, by omega⟩ := by simp [π, hi0, hle]
              rw [hπi]; dsimp; omega
        · right; right
          have hi0 : i.val ≠ 0 := by omega
          have hle : ¬ i.val ≤ iw.val := by omega
          have hπi : π i = ⟨i.val, by omega⟩ := by simp [π, hi0, hle]
          refine ⟨π i, by rw [hπi]; dsimp; omega, by simp [a', hi0]⟩
      have hw_not_adj : ∀ z,
          ((∃ j : Fin (insert w (I_s.erase v)).card, j.val < t + 1 ∧ b₁ j = z) ∨
           (∃ j : Fin (insert w (I_s.erase v)).card, t + 1 ≤ j.val ∧ a₁ j = z)) →
          ¬ G.Adj w z := by
        intro z hz hadj
        rcases hz with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
        · exact hI hw (hb₁ j) (G.ne_of_adj hadj) hadj
        · exact hI1 (Finset.mem_insert_self w _) (ha₁ j) (G.ne_of_adj hadj) hadj
      rcases h_mem_or_w x hx with rfl | hx'
      · rcases h_mem_or_w y hy with rfl | hy'
        · exact G.loopless.irrefl _
        · exact hw_not_adj y hy'
      · rcases h_mem_or_w y hy with rfl | hy'
        · exact fun hadj ↦ hw_not_adj x hx' hadj.symm
        · exact hind₁ (t + 1) (by omega) hx' hy' hxy

/-- Any `I_s`-greedy independent set `I` admits a token-jumping sequence from `I_s` to some
`I_s.card`-element subset of `I` staying within `I_s ∪ I`. -/
theorem IsGreedy.exists_tokenJumpReachableWithin {G : SimpleGraph V} {I_s I : Finset V}
    (h : IsGreedy G I_s I) :
    ∃ I' : Finset V, I' ⊆ I ∧ I'.card = I_s.card ∧
      TokenJumpReachableWithin G ((I_s : Set V) ∪ (I : Set V)) I_s I' := by
  classical
  rcases h with ⟨_, _, a, b, ha, hb, halign, hind⟩
  let k := I_s.card
  let S : ℕ → Finset V := fun t ↦
    (Finset.univ.filter (fun i : Fin k ↦ i.val < t)).image b ∪
    (Finset.univ.filter (fun i : Fin k ↦ t ≤ i.val)).image a
  have hS_coe : ∀ t, (S t : Set V) =
      {v : V | (∃ i : Fin k, i.val < t ∧ b i = v) ∨
               (∃ i : Fin k, t ≤ i.val ∧ a i = v)} := by
    intro t; ext v
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rfl
  have hS_indep : ∀ t ≤ k, G.IsIndepSet (S t : Set V) := by
    intro t ht; rw [hS_coe t]; exact hind t ht
  have hS_sub : ∀ t, (S t : Set V) ⊆ (I_s : Set V) ∪ (I : Set V) := by
    intro t v hv
    rw [hS_coe t] at hv
    rcases hv with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact Or.inr (hb i)
    · exact Or.inl (ha i)
  have hS0 : S 0 = I_s := by
    have hsub : S 0 ⊆ I_s := by
      intro v hv
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv
      rcases hv with ⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩
      · omega
      · exact ha i
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have himg : Finset.univ.image a ⊆ S 0 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, rfl⟩)
    calc I_s.card = (Finset.univ : Finset (Fin k)).card := by simp [k]
      _ = (Finset.univ.image a).card := (Finset.card_image_of_injective _ a.injective).symm
      _ ≤ (S 0).card := Finset.card_le_card himg
  have hSk_sub : S k ⊆ I := by
    intro v hv
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    rcases hv with ⟨i, _, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hb i
    · omega
  have hSk_card : (S k).card = k := by
    have heq : S k = Finset.univ.image b := by
      ext v
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨i, _, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨i, rfl⟩
        · exact absurd hi (Nat.not_le.mpr i.isLt)
      · rintro ⟨i, rfl⟩
        exact Or.inl ⟨i, i.isLt, rfl⟩
    rw [heq, Finset.card_image_of_injective _ b.injective, Finset.card_fin]
  have hstep : ∀ t, t ≤ k →
      TokenJumpReachableWithin G ((I_s : Set V) ∪ (I : Set V)) (S 0) (S t) := by
    intro t
    induction t with
    | zero => intro _; exact TokenJumpReachableWithin.refl
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      let idx : Fin k := ⟨t, ht⟩
      by_cases hab : a idx = b idx
      · have heq : S (t + 1) = S t := by
          ext v
          simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · by_cases hit : i.val = t
              · right; refine ⟨idx, le_rfl, ?_⟩
                rw [hab]; congr 1; exact Fin.ext hit.symm
              · left; exact ⟨i, by omega, rfl⟩
            · right; exact ⟨i, by omega, rfl⟩
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · left; exact ⟨i, by omega, rfl⟩
            · by_cases hit : i.val = t
              · left; refine ⟨idx, Nat.lt_succ_self t, ?_⟩
                rw [← hab]; congr 1; exact Fin.ext hit.symm
              · right; exact ⟨i, by omega, rfl⟩
        rwa [heq]
      · have ha_mem : a idx ∈ S t :=
          Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
        have hb_notMem : b idx ∉ S t := by
          intro hmem
          simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem
          rcases hmem with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
          · have : i = idx := b.injective heq
            have : i.val = t := congrArg Fin.val this
            omega
          · have : i = idx := halign i idx heq
            exact hab (this ▸ heq)
        have hS_eq : S (t + 1) = insert (b idx) ((S t).erase (a idx)) := by
          ext v
          simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · by_cases hit : i.val = t
              · left; congr 1; exact Fin.ext hit
              · right
                refine ⟨fun heq ↦ ?_, Or.inl ⟨i, by omega, rfl⟩⟩
                have : idx = i := halign idx i heq.symm
                have : i.val = t := congrArg Fin.val this.symm
                omega
            · right
              refine ⟨fun heq ↦ ?_, Or.inr ⟨i, by omega, rfl⟩⟩
              have : i = idx := a.injective heq
              have : i.val = t := congrArg Fin.val this
              omega
          · rintro (rfl | ⟨hne, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩)
            · exact Or.inl ⟨idx, Nat.lt_succ_self t, rfl⟩
            · exact Or.inl ⟨i, by omega, rfl⟩
            · refine Or.inr ⟨i, ?_, rfl⟩
              have hne' : i.val ≠ t := fun h ↦ hne (congrArg a (Fin.ext h))
              omega
        have hadj : TokenJumpAdj G (S t) (S (t + 1)) := by
          rw [hS_eq]
          exact TokenJumpAdj.of_insert_erase (hS_indep t (Nat.le_of_succ_le ht))
            (hS_eq ▸ hS_indep (t + 1) ht) ha_mem hb_notMem
        exact hprev.trans (TokenJumpReachableWithin.single hadj (hS_sub t) (hS_sub (t + 1)))
  refine ⟨S k, hSk_sub, hSk_card, ?_⟩
  have hres := hstep k le_rfl
  rwa [hS0] at hres

/-- An independent set `I` is *weakly $I_s$-greedy* with $I_s$-activation pair `(j₁, j₂)` and
$I$-activation pair `(i₁, i₂)` if replacing `{j₁, j₂}` by `{i₁, i₂}` in `I_s` yields an independent
set `I'` such that `I` is `I'`-greedy. -/
def IsWeaklyGreedyWith [DecidableEq V] (G : SimpleGraph V) (I_s I : Finset V)
    (j₁ j₂ i₁ i₂ : V) : Prop :=
  G.IsIndepSet (I_s : Set V) ∧ G.IsIndepSet (I : Set V) ∧ Disjoint I_s I ∧
    j₁ ∈ I_s ∧ j₂ ∈ I_s ∧ j₁ ≠ j₂ ∧ i₁ ∈ I ∧ i₂ ∈ I ∧ i₁ ≠ i₂ ∧
    IsGreedy G ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) I

/-- Explicit unfolding of `IsWeaklyGreedyWith`. -/
theorem isWeaklyGreedyWith_def [DecidableEq V] (G : SimpleGraph V) (I_s I : Finset V)
    (j₁ j₂ i₁ i₂ : V) :
    IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ =
      (G.IsIndepSet (I_s : Set V) ∧ G.IsIndepSet (I : Set V) ∧ Disjoint I_s I ∧
        j₁ ∈ I_s ∧ j₂ ∈ I_s ∧ j₁ ≠ j₂ ∧ i₁ ∈ I ∧ i₂ ∈ I ∧ i₁ ≠ i₂ ∧
        IsGreedy G ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) I) := by rfl

/-- Characterization of `IsWeaklyGreedyWith`. -/
@[grind =]
theorem isWeaklyGreedyWith_iff [DecidableEq V] {G : SimpleGraph V} {I_s I : Finset V}
    {j₁ j₂ i₁ i₂ : V} :
    IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ↔
      G.IsIndepSet (I_s : Set V) ∧ G.IsIndepSet (I : Set V) ∧ Disjoint I_s I ∧
        j₁ ∈ I_s ∧ j₂ ∈ I_s ∧ j₁ ≠ j₂ ∧ i₁ ∈ I ∧ i₂ ∈ I ∧ i₁ ≠ i₂ ∧
        IsGreedy G ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) I := by rfl

/-- Adding vertices to `I` (while keeping it independent and disjoint from `I_s`) preserves
`IsWeaklyGreedyWith`. -/
theorem IsWeaklyGreedyWith.mono_right [DecidableEq V] {G : SimpleGraph V} {I_s I I' : Finset V}
    {j₁ j₂ i₁ i₂ : V} (h : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hsub : I ⊆ I') (hI' : G.IsIndepSet (I' : Set V)) (hdisj : Disjoint I_s I') :
    IsWeaklyGreedyWith G I_s I' j₁ j₂ i₁ i₂ := by
  rcases h with ⟨hIs, _, _, hj₁, hj₂, hjne, hi₁, hi₂, hine, hgr⟩
  exact ⟨hIs, hI', hdisj, hj₁, hj₂, hjne, hsub hi₁, hsub hi₂, hine, hgr.mono_right hsub hI'⟩

/-- If `I` is weakly `I_s`-greedy with activation pairs `(j₁, j₂)` and `(i₁, i₂)` and we can
reconfigure `I_s` into `(I_s \ {j₁, j₂}) ∪ {i₁, i₂}` within `S` (where `I_s ∪ I ⊆ S`), then we can
reconfigure `I_s` into **every** `I_s.card`-element subset `J ⊆ I` within `S`. -/
theorem IsWeaklyGreedyWith.tokenJumpReachableWithin_of_activation [DecidableEq V]
    {G : SimpleGraph V} {I_s I : Finset V} {S : Set V} {j₁ j₂ i₁ i₂ : V}
    (h : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hsub : (I_s : Set V) ∪ (I : Set V) ⊆ S)
    (hact : TokenJumpReachableWithin G S I_s ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}))
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachableWithin G S I_s J := by
  rcases h with ⟨_, hI, hdisj, hj₁, hj₂, hjne, hi₁, hi₂, hine, hgr⟩
  obtain ⟨I', hI'sub, hI'card, hreach1⟩ := hgr.exists_tokenJumpReachableWithin
  have hcard_act : ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}).card = I_s.card := by
    have hdisj' : Disjoint ((I_s.erase j₁).erase j₂) {i₁, i₂} := by
      rw [Finset.disjoint_right]
      intro v hv hmem
      have hvI : v ∈ I := by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hi₁
        · rw [Finset.mem_singleton.mp hv']; exact hi₂
      have hvIs : v ∈ I_s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
      exact Finset.disjoint_left.mp hdisj hvIs hvI
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_pair hine,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjne.symm, hj₂⟩),
      Finset.card_erase_of_mem hj₁]
    have h2 : 2 ≤ I_s.card := Finset.one_lt_card.mpr ⟨j₁, hj₁, j₂, hj₂, hjne⟩
    omega
  have hS1 : (((I_s.erase j₁).erase j₂ ∪ {i₁, i₂} : Finset V) : Set V) ∪ (I : Set V) ⊆ S := by
    intro v hv
    refine hsub ?_
    rcases hv with hv1 | hv2
    · rw [Finset.mem_coe, Finset.mem_union] at hv1
      rcases hv1 with hmem | hpair
      · exact Or.inl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
      · rcases Finset.mem_insert.mp hpair with rfl | hpair'
        · exact Or.inr hi₁
        · rw [Finset.mem_singleton.mp hpair']; exact Or.inr hi₂
    · exact Or.inr hv2
  have hreach2 : TokenJumpReachableWithin G (I : Set V) I' J :=
    tokenJumpReachableWithin_of_subset_isIndepSet hI (Finset.coe_subset.mpr hI'sub)
      (Finset.coe_subset.mpr hJI) (by omega)
  exact (hact.trans (hreach1.mono_set hS1)).trans
    (hreach2.mono_set (Set.subset_union_right.trans hsub))

section CleanDefs

variable [Fintype V] [DecidableEq V]

/-- An independent set `I ⊆ C_2` is *$3$-clean for $I_s$* if it is weakly $I_s$-greedy with
activation pair `(i₁, i₂)` in some $2$-class `C_Y` containing a third distinct vertex `i₃ ∈ I`. -/
def IsThreeClean (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧
    ∃ Y ∈ twoClassKeys G X, ∃ j₁ j₂ i₁ i₂ i₃ : V,
      IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
      i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧ i₃ ∈ projClass G X Y ∧
      i₃ ∈ I ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂

/-- Explicit unfolding of `IsThreeClean`. -/
theorem isThreeClean_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) :
    IsThreeClean G X I_s I =
      (G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧
        ∃ Y ∈ twoClassKeys G X, ∃ j₁ j₂ i₁ i₂ i₃ : V,
          IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
          i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧ i₃ ∈ projClass G X Y ∧
          i₃ ∈ I ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂) := by rfl

/-- Characterization of `IsThreeClean`. -/
@[grind =]
theorem isThreeClean_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s I : Finset V} :
    IsThreeClean G X I_s I ↔
      G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧
        ∃ Y ∈ twoClassKeys G X, ∃ j₁ j₂ i₁ i₂ i₃ : V,
          IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
          i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧ i₃ ∈ projClass G X Y ∧
          i₃ ∈ I ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by rfl

/-- An independent set `I ⊆ C_2` is *$(2,2)$-clean for $I_s$* if some vertex `x` is a key vertex
for two distinct $2$-classes `C_Y` and `C_{Y'}` each containing at least two vertices of `I`, and
`I` is weakly $I_s$-greedy with $I$-activation pair `(i₁, i₂)` in `C_Y`. -/
def IsTwoTwoClean (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧
    ∃ Y ∈ twoClassKeys G X, ∃ Y' ∈ twoClassKeys G X, Y ≠ Y' ∧ (∃ x, x ∈ Y ∧ x ∈ Y') ∧
      ∃ j₁ j₂ i₁ i₂ i₃ i₄ : V,
        IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
        i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧
        i₃ ∈ projClass G X Y' ∧ i₄ ∈ projClass G X Y' ∧
        i₃ ∈ I ∧ i₄ ∈ I ∧ i₃ ≠ i₄

/-- Explicit unfolding of `IsTwoTwoClean`. -/
theorem isTwoTwoClean_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) :
    IsTwoTwoClean G X I_s I =
      (G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧
        ∃ Y ∈ twoClassKeys G X, ∃ Y' ∈ twoClassKeys G X, Y ≠ Y' ∧ (∃ x, x ∈ Y ∧ x ∈ Y') ∧
          ∃ j₁ j₂ i₁ i₂ i₃ i₄ : V,
            IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
            i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧
            i₃ ∈ projClass G X Y' ∧ i₄ ∈ projClass G X Y' ∧
            i₃ ∈ I ∧ i₄ ∈ I ∧ i₃ ≠ i₄) := by rfl

/-- Characterization of `IsTwoTwoClean`. -/
@[grind =]
theorem isTwoTwoClean_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s I : Finset V} :
    IsTwoTwoClean G X I_s I ↔
      G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧
        ∃ Y ∈ twoClassKeys G X, ∃ Y' ∈ twoClassKeys G X, Y ≠ Y' ∧ (∃ x, x ∈ Y ∧ x ∈ Y') ∧
          ∃ j₁ j₂ i₁ i₂ i₃ i₄ : V,
            IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
            i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧
            i₃ ∈ projClass G X Y' ∧ i₄ ∈ projClass G X Y' ∧
            i₃ ∈ I ∧ i₄ ∈ I ∧ i₃ ≠ i₄ := by rfl

/-- An independent set `I` is *weakly clean for $I_s$* if it is either $3$-clean or $(2,2)$-clean
for $I_s$. -/
def IsWeaklyClean (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) : Prop :=
  IsThreeClean G X I_s I ∨ IsTwoTwoClean G X I_s I

/-- Explicit unfolding of `IsWeaklyClean`. -/
theorem isWeaklyClean_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) :
    IsWeaklyClean G X I_s I = (IsThreeClean G X I_s I ∨ IsTwoTwoClean G X I_s I) := by rfl

/-- Characterization of `IsWeaklyClean`. -/
@[simp, grind =]
theorem isWeaklyClean_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s I : Finset V} :
    IsWeaklyClean G X I_s I ↔ IsThreeClean G X I_s I ∨ IsTwoTwoClean G X I_s I := by rfl

/-- An independent set `I ⊆ C_2` is *clean for $I_s$* if it is $I_s$-greedy or weakly clean for
$I_s$. -/
def IsClean (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) : Prop :=
  (G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧ IsGreedy G I_s I) ∨ IsWeaklyClean G X I_s I

/-- Explicit unfolding of `IsClean`. -/
theorem isClean_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s I : Finset V) :
    IsClean G X I_s I =
      ((G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧ IsGreedy G I_s I) ∨
        IsWeaklyClean G X I_s I) := by rfl

/-- Characterization of `IsClean`. -/
@[simp, grind =]
theorem isClean_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s I : Finset V} :
    IsClean G X I_s I ↔
      (G.IsIndepSet (I : Set V) ∧ I ⊆ classC2 G X ∧ IsGreedy G I_s I) ∨
        IsWeaklyClean G X I_s I := by rfl

/-- Monotonicity of `IsThreeClean` under enlarging `I` within `C_2`. -/
theorem IsThreeClean.mono_right {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s I I' : Finset V}
    (h : IsThreeClean G X I_s I) (hsub : I ⊆ I') (hI' : G.IsIndepSet (I' : Set V))
    (hC2 : I' ⊆ classC2 G X) (hIsX : I_s ⊆ X) : IsThreeClean G X I_s I' := by
  rcases h with ⟨_, _, Y, hY, j₁, j₂, i₁, i₂, i₃, hwg, hi₁, hi₂, hi₃, hi₃I, hne1, hne2⟩
  have hdisj : Disjoint I_s I' := by
    rw [Finset.disjoint_left]
    intro v hvIs hvI'
    exact (mem_classC2_iff.mp (hC2 hvI')).1 (hIsX hvIs)
  exact ⟨hI', hC2, Y, hY, j₁, j₂, i₁, i₂, i₃, hwg.mono_right hsub hI' hdisj,
    hi₁, hi₂, hi₃, hsub hi₃I, hne1, hne2⟩

/-- Monotonicity of `IsTwoTwoClean` under enlarging `I` within `C_2`. -/
theorem IsTwoTwoClean.mono_right {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s I I' : Finset V}
    (h : IsTwoTwoClean G X I_s I) (hsub : I ⊆ I') (hI' : G.IsIndepSet (I' : Set V))
    (hC2 : I' ⊆ classC2 G X) (hIsX : I_s ⊆ X) : IsTwoTwoClean G X I_s I' := by
  rcases h with ⟨_, _, Y, hY, Y', hY', hneY, hx, j₁, j₂, i₁, i₂, i₃, i₄,
    hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, hne34⟩
  have hdisj : Disjoint I_s I' := by
    rw [Finset.disjoint_left]
    intro v hvIs hvI'
    exact (mem_classC2_iff.mp (hC2 hvI')).1 (hIsX hvIs)
  exact ⟨hI', hC2, Y, hY, Y', hY', hneY, hx, j₁, j₂, i₁, i₂, i₃, i₄,
    hwg.mono_right hsub hI' hdisj, hi₁, hi₂, hi₃, hi₄, hsub hi₃I, hsub hi₄I, hne34⟩

/-- Monotonicity of `IsClean` under enlarging `I` within `C_2`. -/
theorem IsClean.mono_right {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s I I' : Finset V}
    (h : IsClean G X I_s I) (hsub : I ⊆ I') (hI' : G.IsIndepSet (I' : Set V))
    (hC2 : I' ⊆ classC2 G X) (hIsX : I_s ⊆ X) : IsClean G X I_s I' := by
  rcases h with ⟨_, _, hgr⟩ | (h3 | h22)
  · exact Or.inl ⟨hI', hC2, hgr.mono_right hsub hI'⟩
  · exact Or.inr (Or.inl (h3.mono_right hsub hI' hC2 hIsX))
  · exact Or.inr (Or.inr (h22.mono_right hsub hI' hC2 hIsX))

end CleanDefs

section Importance

variable [Fintype V] [DecidableEq V]

/-- A key vertex `x ∈ X` is *important in `S`* if it belongs to a $2$-class having at least `7`
vertices in `S`, or to two distinct $2$-classes each having at least `5` vertices in `S`. -/
def IsImportantIn (G : SimpleGraph V) [DecidableRel G.Adj] (X S : Finset V) (x : V) : Prop :=
  x ∈ X ∧
    ((∃ Y ∈ twoClassKeys G X, x ∈ Y ∧ 7 ≤ (projClass G X Y ∩ S).card) ∨
     (∃ Y₁ ∈ twoClassKeys G X, ∃ Y₂ ∈ twoClassKeys G X, Y₁ ≠ Y₂ ∧ x ∈ Y₁ ∧ x ∈ Y₂ ∧
        5 ≤ (projClass G X Y₁ ∩ S).card ∧ 5 ≤ (projClass G X Y₂ ∩ S).card))

/-- Explicit unfolding of `IsImportantIn`. -/
theorem isImportantIn_def (G : SimpleGraph V) [DecidableRel G.Adj] (X S : Finset V) (x : V) :
    IsImportantIn G X S x =
      (x ∈ X ∧
        ((∃ Y ∈ twoClassKeys G X, x ∈ Y ∧ 7 ≤ (projClass G X Y ∩ S).card) ∨
         (∃ Y₁ ∈ twoClassKeys G X, ∃ Y₂ ∈ twoClassKeys G X, Y₁ ≠ Y₂ ∧ x ∈ Y₁ ∧ x ∈ Y₂ ∧
            5 ≤ (projClass G X Y₁ ∩ S).card ∧ 5 ≤ (projClass G X Y₂ ∩ S).card))) := by rfl

/-- Characterization of `IsImportantIn`. -/
@[grind =]
theorem isImportantIn_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V} {x : V} :
    IsImportantIn G X S x ↔
      x ∈ X ∧
        ((∃ Y ∈ twoClassKeys G X, x ∈ Y ∧ 7 ≤ (projClass G X Y ∩ S).card) ∨
         (∃ Y₁ ∈ twoClassKeys G X, ∃ Y₂ ∈ twoClassKeys G X, Y₁ ≠ Y₂ ∧ x ∈ Y₁ ∧ x ∈ Y₂ ∧
            5 ≤ (projClass G X Y₁ ∩ S).card ∧ 5 ≤ (projClass G X Y₂ ∩ S).card)) := by rfl

/-- A vertex `x ∈ I_s` is *$I_s$-important in `S`* if it belongs to an $I_s$-locked $2$-class
(`Y ⊆ I_s`) having at least `7` vertices in `S`, or to two distinct $I_s$-locked $2$-classes each
having at least `5` vertices in `S`. -/
def IsImportantForIn (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s S : Finset V)
    (x : V) : Prop :=
  x ∈ I_s ∧
    ((∃ Y ∈ twoClassKeys G X, Y ⊆ I_s ∧ x ∈ Y ∧ 7 ≤ (projClass G X Y ∩ S).card) ∨
     (∃ Y₁ ∈ twoClassKeys G X, ∃ Y₂ ∈ twoClassKeys G X,
        Y₁ ≠ Y₂ ∧ Y₁ ⊆ I_s ∧ Y₂ ⊆ I_s ∧ x ∈ Y₁ ∧ x ∈ Y₂ ∧
        5 ≤ (projClass G X Y₁ ∩ S).card ∧ 5 ≤ (projClass G X Y₂ ∩ S).card))

/-- Explicit unfolding of `IsImportantForIn`. -/
theorem isImportantForIn_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s S : Finset V)
    (x : V) :
    IsImportantForIn G X I_s S x =
      (x ∈ I_s ∧
        ((∃ Y ∈ twoClassKeys G X, Y ⊆ I_s ∧ x ∈ Y ∧ 7 ≤ (projClass G X Y ∩ S).card) ∨
         (∃ Y₁ ∈ twoClassKeys G X, ∃ Y₂ ∈ twoClassKeys G X,
            Y₁ ≠ Y₂ ∧ Y₁ ⊆ I_s ∧ Y₂ ⊆ I_s ∧ x ∈ Y₁ ∧ x ∈ Y₂ ∧
            5 ≤ (projClass G X Y₁ ∩ S).card ∧ 5 ≤ (projClass G X Y₂ ∩ S).card))) := by rfl

/-- Characterization of `IsImportantForIn`. -/
@[grind =]
theorem isImportantForIn_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s S : Finset V}
    {x : V} :
    IsImportantForIn G X I_s S x ↔
      x ∈ I_s ∧
        ((∃ Y ∈ twoClassKeys G X, Y ⊆ I_s ∧ x ∈ Y ∧ 7 ≤ (projClass G X Y ∩ S).card) ∨
         (∃ Y₁ ∈ twoClassKeys G X, ∃ Y₂ ∈ twoClassKeys G X,
            Y₁ ≠ Y₂ ∧ Y₁ ⊆ I_s ∧ Y₂ ⊆ I_s ∧ x ∈ Y₁ ∧ x ∈ Y₂ ∧
            5 ≤ (projClass G X Y₁ ∩ S).card ∧ 5 ≤ (projClass G X Y₂ ∩ S).card)) := by rfl

/-- Every $I_s$-important vertex in `S` is important in `S` (when `I_s ⊆ X`). -/
theorem IsImportantForIn.isImportantIn {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s S : Finset V} {x : V} (hIsX : I_s ⊆ X) (h : IsImportantForIn G X I_s S x) :
    IsImportantIn G X S x := by
  rcases h with ⟨hx, ⟨Y, hY, _, hxY, h7⟩ | ⟨Y₁, hY₁, Y₂, hY₂, hne, _, _, hx1, hx2, h51, h52⟩⟩
  · exact ⟨hIsX hx, Or.inl ⟨Y, hY, hxY, h7⟩⟩
  · exact ⟨hIsX hx, Or.inr ⟨Y₁, hY₁, Y₂, hY₂, hne, hx1, hx2, h51, h52⟩⟩

end Importance

end GreedyAndClean

end Papers.arxiv_2506_03319
