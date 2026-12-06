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

public import Papers.arxiv_2506_03319.PlanarUnlockTwoTwo

import Mathlib.Data.Finset.Card

/-!
# Base Unlocking Lemmas and Induced-Subgraph Lifting Engine

This module completes Lemmas `\label{lem:locked_classes2}`, `\label{lem:locked_classes3}`, and
`\label{lem:reduc-equiv}` of Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for
Independent Set Reconfiguration in Planar Graphs* (`arXiv:2506.03319v2`), proving both the base
statements in `G` and the induced-subgraph lifting theorems for `G.induce (S' : Set V)` (including
the literal "moreover" clause of Lemma `\label{lem:locked_classes2}` and the sharp repaired
"moreover" clauses of Lemmas `\label{lem:locked_classes3}` and `\label{lem:reduc-equiv}`).

## Main declarations

- `lem_locked_classes2_base`, `lem_locked_classes3_base`, `lem_reduc_equiv_base`: base statements
  of Lemmas `\label{lem:locked_classes2}`, `\label{lem:locked_classes3}`, and
  `\label{lem:reduc-equiv}` in `G`.
- `lem_reduc_equiv_in_induce`, `reach_within_or_first_exit`: induced-subgraph lifting engine for
  `G.induce (S' : Set V)`.
- `lem_locked_classes2`: full statement of Lemma `\label{lem:locked_classes2}` including its
  literal "moreover" clause.
- `lem_reduc_equiv_moreover_repaired`, `lem_locked_classes3_moreover_repaired`: sharp repaired
  "moreover" clauses of Lemmas `\label{lem:reduc-equiv}` and `\label{lem:locked_classes3}` under
  the Reduction Rule 1 invariant.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`):
- Section 3.4 (`sec:combining`, L1070--1084): `lem_reduc_equiv_base`,
  `lem_reduc_equiv_moreover_repaired`.
- Section 3.5 (`sec:weaklyclean`, L1219--1691): `lem_locked_classes2_base`, `lem_locked_classes2`,
  `lem_locked_classes3_base`, `lem_locked_classes3_moreover_repaired`.
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 1. Base Statements of Lemmas `lem:locked_classes2`, `lem:locked_classes3`,
  `lem:reduc-equiv` -/

section BaseStatements

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma `\label{lem:locked_classes2}` (base statement)**: in a planar graph `G`, if `I` is
weakly clean for `I_s ⊆ X` and some $2$-class of size at least `7` can be unlocked from `I_s`,
then `I_s` reconfigures into every `|I_s|`-element subset `J ⊆ I`. -/
theorem lem_locked_classes2_base {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hclean : IsWeaklyClean G X I_s I)
    (hcan : ∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachable G I_s J := by
  rcases isWeaklyClean_iff.mp hclean with h3 | h22
  · rcases h3.isLocked_or_reachable hIsX with
      ⟨Y_C, hYC, hlock, j₁, j₂, i₁, i₂, i₃, _, hwg, hi₁, hi₂, hi₃, hi₃I, h31, h32⟩ | hr
    · exact unlock_seven_base hG hIsX hIs
        (Or.inl ⟨Y_C, hYC, isLocked_iff.mp hlock, j₁, j₂, i₁, i₂, i₃, hwg,
          hi₁, hi₂, hi₃, hi₃I, h31, h32⟩) hcan hJI hJcard
    · exact (hr J hJI hJcard).tokenJumpReachable
  · rcases h22.isLocked_or_reachable hIsX with
      ⟨Y_C, hYC, Y_C', hYC', hne, hlock, hlock', x, j₁, _, i₁, i₂, i₃, i₄,
        hYC_eq, hYC'_eq, _, hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, h34⟩ | hr
    · exact unlock_seven_base hG hIsX hIs
        (Or.inr ⟨Y_C, hYC, Y_C', hYC', hne, isLocked_iff.mp hlock, isLocked_iff.mp hlock',
          ⟨x, hYC_eq ▸ by simp, hYC'_eq ▸ by simp⟩, x, j₁, i₁, i₂, i₃, i₄, hwg,
          hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, h34⟩) hcan hJI hJcard
    · exact (hr J hJI hJcard).tokenJumpReachable

/-- **Lemma `\label{lem:locked_classes3}` (base statement)**: in a planar graph `G`, if `I` is
weakly clean for `I_s ⊆ X` and some $2$-class of size at least `5` sharing a key vertex with
another $2$-class of size at least `5` can be unlocked from `I_s`, then `I_s` reconfigures into
every `|I_s|`-element subset `J ⊆ I`. -/
theorem lem_locked_classes3_base {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hclean : IsWeaklyClean G X I_s I)
    (hcan : ∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
      (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
      CanUnlock G I_s Y)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachable G I_s J := by
  rcases isWeaklyClean_iff.mp hclean with h3 | h22
  · rcases h3.isLocked_or_reachable hIsX with
      ⟨Y_C, hYC, hlock, j₁, j₂, i₁, i₂, i₃, _, hwg, hi₁, hi₂, hi₃, hi₃I, h31, h32⟩ | hr
    · exact (hwg.tokenJumpReachableWithin_of_activation (Set.subset_univ _)
        (tokenJumpReachableWithin_univ.mpr (unlock_pair_five_activate_threeClean hG hIsX hIs
          hYC (isLocked_iff.mp hlock) hwg hi₁ hi₂ hi₃ hi₃I h31 h32 hcan))
        hJI hJcard).tokenJumpReachable
    · exact (hr J hJI hJcard).tokenJumpReachable
  · rcases h22.isLocked_or_reachable hIsX with
      ⟨Y_C, hYC, Y_C', hYC', hne, hlock, hlock', x, j₁, _, i₁, i₂, i₃, i₄,
        hYC_eq, hYC'_eq, _, hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, h34⟩ | hr
    · exact (hwg.tokenJumpReachableWithin_of_activation (Set.subset_univ _)
        (tokenJumpReachableWithin_univ.mpr
          (unlock_pair_five_activate_twoTwoClean (x_sh := x) hG hIsX hIs
            hYC hYC' hne (by rw [hYC_eq]; simp) (by rw [hYC'_eq]; simp) (isLocked_iff.mp hlock)
            (isLocked_iff.mp hlock') hwg hi₁ hi₂ hi₃ hi₄ hi₃I hi₄I h34 hcan))
        hJI hJcard).tokenJumpReachable
    · exact (hr J hJI hJcard).tokenJumpReachable

/-- **Lemma `\label{lem:reduc-equiv}` (base statement)**: combines `lem_locked_classes2_base` and
`lem_locked_classes3_base`. -/
theorem lem_reduc_equiv_base {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hclean : IsWeaklyClean G X I_s I)
    (hcan :
      (∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y) ∨
      (∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
        (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
        CanUnlock G I_s Y))
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachable G I_s J :=
  hcan.elim (fun h7 ↦ lem_locked_classes2_base hG hIsX hIs hclean h7 hJI hJcard)
    (fun h5 ↦ lem_locked_classes3_base hG hIsX hIs hclean h5 hJI hJcard)

end BaseStatements

/-! ### 2. Induced-Subgraph Lifting Engine and "Moreover" Clauses -/

section InducedSubgraphLifting

variable {V : Type*} [DecidableEq V]

private def toSub (S' T : Finset V) : Finset (S' : Set V) :=
  Finset.univ.filter (fun v : (S' : Set V) ↦ v.1 ∈ T)

private lemma mem_toSub_iff {S' T : Finset V} {v : (S' : Set V)} :
    v ∈ toSub S' T ↔ v.1 ∈ T := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private lemma map_val_toSub {S' T : Finset V} (hT : T ⊆ S') :
    (toSub S' T).map (Function.Embedding.subtype _) = T := by
  ext x; simp only [Finset.mem_map, mem_toSub_iff, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hxT, heq⟩ ↦ heq ▸ hxT, fun hxT ↦ ⟨x, hT hxT, hxT, rfl⟩⟩

private lemma card_toSub {S' T : Finset V} (hT : T ⊆ S') : (toSub S' T).card = T.card := by
  conv_rhs => rw [← map_val_toSub hT]
  exact (Finset.card_map _).symm

private lemma toSub_injective {S' A B : Finset V} (hA : A ⊆ S') (hB : B ⊆ S')
    (h : toSub S' A = toSub S' B) : A = B := by
  rw [← map_val_toSub hA, ← map_val_toSub hB, h]

private lemma isIndepSet_toSub_iff {G : SimpleGraph V} {S' T : Finset V} (hT : T ⊆ S') :
    (G.induce (S' : Set V)).IsIndepSet (toSub S' T : Set (S' : Set V)) ↔
      G.IsIndepSet (T : Set V) := by
  refine ⟨fun h u hu v hv huv hadj ↦ h (mem_toSub_iff.mpr hu : (⟨u, hT hu⟩ : (S' : Set V)) ∈ _)
      (mem_toSub_iff.mpr hv : (⟨v, hT hv⟩ : (S' : Set V)) ∈ _)
      (fun e ↦ huv (congrArg Subtype.val e)) hadj,
    fun h u hu v hv huv hadj ↦ h (mem_toSub_iff.mp hu) (mem_toSub_iff.mp hv)
      (fun e ↦ huv (Subtype.ext e)) hadj⟩

private lemma tokenJumpReachable_toSub_iff {G : SimpleGraph V} {S' A B : Finset V}
    (hA : A ⊆ S') (hB : B ⊆ S') :
    TokenJumpReachable (G.induce (S' : Set V)) (toSub S' A) (toSub S' B) ↔
      TokenJumpReachableWithin G (S' : Set V) A B := by
  set G' := G.induce (S' : Set V)
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · suffices ∀ P Q : Finset (S' : Set V), TokenJumpReachable G' P Q →
        TokenJumpReachableWithin G (S' : Set V)
          (P.map (Function.Embedding.subtype _)) (Q.map (Function.Embedding.subtype _)) by
      have h := this (toSub S' A) (toSub S' B) hr
      rwa [map_val_toSub hA, map_val_toSub hB] at h
    intro P Q hr'
    rw [tokenJumpReachable_iff] at hr'
    induction hr' with
    | refl => exact .refl
    | @tail X_p Y_p _ hadj ih =>
      obtain ⟨hXi, hYi, u, hu, v, hv, hYeq⟩ := tokenJumpAdj_iff_insert_erase.mp hadj
      let emb := Function.Embedding.subtype (· ∈ (S' : Set V))
      have hsub_S : ∀ M : Finset (S' : Set V), ((M.map emb : Finset V) : Set V) ⊆ (S' : Set V) :=
        fun M _ hx ↦ by obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx; exact z.2
      have hmap_ind : ∀ M : Finset (S' : Set V), G'.IsIndepSet (M : Set (S' : Set V)) →
          G.IsIndepSet ((M.map emb : Finset V) : Set V) := fun M hMi a ha b hb hab hadj' ↦ by
        obtain ⟨za, hza, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨zb, hzb, rfl⟩ := Finset.mem_map.mp hb
        exact hMi hza hzb (fun e ↦ hab (congrArg Subtype.val e)) hadj'
      have hmap_eq : Y_p.map emb = insert v.1 ((X_p.map emb).erase u.1) := by
        rw [hYeq]; ext x
        simp only [emb, Finset.mem_map, Finset.mem_insert, Finset.mem_erase,
          Function.Embedding.coe_subtype, Subtype.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hwS, rfl | ⟨hwu, hwX⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨fun e ↦ hwu (Subtype.ext e), w, hwS, hwX, rfl⟩
        · rintro (rfl | ⟨hxu, w, hwS, hwX, rfl⟩)
          · exact ⟨v.1, v.2, Or.inl rfl, rfl⟩
          · exact ⟨w, hwS, Or.inr ⟨fun e ↦ hxu (congrArg Subtype.val e), hwX⟩, rfl⟩
      have hadj_G : TokenJumpAdj G (X_p.map emb) (Y_p.map emb) := by
        rw [hmap_eq]
        exact TokenJumpAdj.of_insert_erase (hmap_ind X_p hXi) (hmap_eq ▸ hmap_ind Y_p hYi)
          (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
          (fun hm ↦ by obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hm; exact hv (Subtype.ext heq ▸ hz))
      exact ih.trans (.single hadj_G (hsub_S X_p) (hsub_S Y_p))
  · rw [tokenJumpReachableWithin_iff] at hr
    suffices ∀ P Q : Finset V, P ⊆ S' →
        Relation.ReflTransGen (fun X Y ↦ TokenJumpAdj G X Y ∧
          (X : Set V) ⊆ (S' : Set V) ∧ (Y : Set V) ⊆ (S' : Set V)) P Q →
        TokenJumpReachable G' (toSub S' P) (toSub S' Q) from this A B hA hr
    intro P Q _ hgen
    induction hgen with
    | refl => exact .refl
    | @tail X_p Y_p _ hstep ih =>
      have hXp : X_p ⊆ S' := Finset.coe_subset.mp hstep.2.1
      have hYp : Y_p ⊆ S' := Finset.coe_subset.mp hstep.2.2
      obtain ⟨hXi, hYi, u, hu, v, hv, hYeq⟩ := tokenJumpAdj_iff_insert_erase.mp hstep.1
      have huS : u ∈ S' := hXp hu
      have hvS : v ∈ S' := hYp (hYeq ▸ mem_insert_self _ _)
      have hto_eq : toSub S' Y_p = insert ⟨v, hvS⟩ ((toSub S' X_p).erase ⟨u, huS⟩) := by
        ext z
        simp only [mem_toSub_iff, hYeq, Finset.mem_insert, Finset.mem_erase, ne_eq, Subtype.ext_iff]
      have hadj' : TokenJumpAdj G' (toSub S' X_p) (toSub S' Y_p) := by
        rw [hto_eq]
        exact TokenJumpAdj.of_insert_erase ((isIndepSet_toSub_iff hXp).mpr hXi)
          (hto_eq ▸ (isIndepSet_toSub_iff hYp).mpr hYi) (mem_toSub_iff.mpr hu)
          (fun hm ↦ hv (mem_toSub_iff.mp hm))
      exact ih.trans (.single hadj')

omit [DecidableEq V] in
private lemma isTopologicallyPlanar_induce {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (S' : Set V) : (G.induce S').IsTopologicallyPlanar :=
  hG.induce S'

private lemma xNbr_induce_eq {G : SimpleGraph V} [DecidableRel G.Adj] {X S' : Finset V}
    (v : (S' : Set V)) :
    xNbr (G.induce (S' : Set V)) (toSub S' X) v = toSub S' (xNbr G X v.1) := by
  ext u; simp only [mem_xNbr_iff, mem_toSub_iff]; rfl

private lemma isGreedy_toSub {G : SimpleGraph V}
    {S' A B : Finset V} (hA : A ⊆ S') (hB : B ⊆ S') (h : IsGreedy G A B) :
    IsGreedy (G.induce (S' : Set V)) (toSub S' A) (toSub S' B) := by
  obtain ⟨hAi, hBi, a, b, ha, hb, hdisj_ab, hind⟩ := isGreedy_iff.mp h
  rw [isGreedy_iff]
  have hcardA := card_toSub hA
  let eFin : Fin (toSub S' A).card ≃ Fin A.card := finCongr hcardA
  let a' : Fin (toSub S' A).card ↪ (S' : Set V) :=
    { toFun := fun i ↦ ⟨a (eFin i), hA (ha (eFin i))⟩
      inj' := fun i j hij ↦ eFin.injective (a.injective (congrArg Subtype.val hij)) }
  let b' : Fin (toSub S' A).card ↪ (S' : Set V) :=
    { toFun := fun i ↦ ⟨b (eFin i), hB (hb (eFin i))⟩
      inj' := fun i j hij ↦ eFin.injective (b.injective (congrArg Subtype.val hij)) }
  refine ⟨(isIndepSet_toSub_iff hA).mpr hAi, (isIndepSet_toSub_iff hB).mpr hBi,
    a', b', fun i ↦ mem_toSub_iff.mpr (ha (eFin i)), fun i ↦ mem_toSub_iff.mpr (hb (eFin i)),
    fun i j hij ↦ eFin.injective (hdisj_ab (eFin i) (eFin j) (congrArg Subtype.val hij)),
    fun t ht u hu v hv huv hadj ↦ ?_⟩
  have hmem : ∀ w : (S' : Set V),
      ((∃ i : Fin (toSub S' A).card, i.val < t ∧ b' i = w) ∨
        (∃ i : Fin (toSub S' A).card, t ≤ i.val ∧ a' i = w)) →
      (∃ i : Fin A.card, i.val < t ∧ b i = w.1) ∨
        (∃ i : Fin A.card, t ≤ i.val ∧ a i = w.1) := by
    rintro w (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨eFin i, hi, rfl⟩
    · exact Or.inr ⟨eFin i, hi, rfl⟩
  exact hind t (by omega) (hmem u hu) (hmem v hv) (fun e ↦ huv (Subtype.ext e)) hadj

variable [Fintype V]

private lemma mem_projClass_induce_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y S' : Finset V} (hXS : X ⊆ S') (hYX : Y ⊆ X) (v : (S' : Set V)) :
    v ∈ projClass (G.induce (S' : Set V)) (toSub S' X) (toSub S' Y) ↔ v.1 ∈ projClass G X Y := by
  rw [mem_projClass_iff, mem_projClass_iff, mem_toSub_iff, xNbr_induce_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, toSub_injective ((xNbr_subset G X v.1).trans hXS) (hYX.trans hXS) h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2 ▸ rfl⟩⟩

private lemma card_projClass_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y S' : Finset V} (hXS : X ⊆ S') (hYX : Y ⊆ X) :
    (projClass (G.induce (S' : Set V)) (toSub S' X) (toSub S' Y)).card =
      (projClass G X Y ∩ S').card := by
  have heq : projClass (G.induce (S' : Set V)) (toSub S' X) (toSub S' Y) =
      toSub S' (projClass G X Y ∩ S') := by
    ext v; rw [mem_projClass_induce_iff hXS hYX, mem_toSub_iff, mem_inter]
    exact ⟨fun h ↦ ⟨h, v.2⟩, fun h ↦ h.1⟩
  rw [heq, card_toSub inter_subset_right]

private lemma isWeaklyClean_toSub {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I S' : Finset V} (hXS : X ⊆ S') (hIsX : I_s ⊆ X) (hIS : I ⊆ S')
    (h : IsWeaklyClean G X I_s I) :
    IsWeaklyClean (G.induce (S' : Set V)) (toSub S' X) (toSub S' I_s) (toSub S' I) := by
  have hIsS : I_s ⊆ S' := hIsX.trans hXS
  have hC2_sub : ∀ (w : V) (hwI : w ∈ I), w ∈ classC2 G X →
      (⟨w, hIS hwI⟩ : (S' : Set V)) ∈ classC2 (G.induce (S' : Set V)) (toSub S' X) := by
    intro w _ hwC2
    obtain ⟨hwX, hc2⟩ := mem_classC2_iff.mp hwC2
    rw [mem_classC2_iff, mem_toSub_iff, xNbr_induce_eq,
      card_toSub ((xNbr_subset G X w).trans hXS)]
    exact ⟨hwX, hc2⟩
  have hwg_lift : ∀ {j₁ j₂ i₁ i₂ : V} (hj₁S : j₁ ∈ S') (hj₂S : j₂ ∈ S')
      (hi₁S : i₁ ∈ S') (hi₂S : i₂ ∈ S'),
      IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ →
      IsWeaklyGreedyWith (G.induce (S' : Set V)) (toSub S' I_s) (toSub S' I)
        ⟨j₁, hj₁S⟩ ⟨j₂, hj₂S⟩ ⟨i₁, hi₁S⟩ ⟨i₂, hi₂S⟩ := by
    intro j₁ j₂ i₁ i₂ hj₁S hj₂S hi₁S hi₂S hwg
    obtain ⟨hIs_i, hI_i, hdisj, hj₁, hj₂, hjne, hi₁, hi₂, hine, hgr⟩ :=
      isWeaklyGreedyWith_iff.mp hwg
    rw [isWeaklyGreedyWith_iff]
    have hact_eq : ((toSub S' I_s).erase ⟨j₁, hj₁S⟩).erase ⟨j₂, hj₂S⟩ ∪ {⟨i₁, hi₁S⟩, ⟨i₂, hi₂S⟩} =
        toSub S' ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) := by
      ext z; simp only [mem_union, mem_erase, mem_insert, mem_singleton, mem_toSub_iff,
        ne_eq, Subtype.ext_iff]
    refine ⟨(isIndepSet_toSub_iff hIsS).mpr hIs_i, (isIndepSet_toSub_iff hIS).mpr hI_i,
      disjoint_left.mpr (fun z h1 h2 ↦ disjoint_left.mp hdisj (mem_toSub_iff.mp h1)
        (mem_toSub_iff.mp h2)),
      mem_toSub_iff.mpr hj₁, mem_toSub_iff.mpr hj₂, fun e ↦ hjne (congrArg Subtype.val e),
      mem_toSub_iff.mpr hi₁, mem_toSub_iff.mpr hi₂, fun e ↦ hine (congrArg Subtype.val e), ?_⟩
    rw [hact_eq]
    exact isGreedy_toSub (union_subset (((erase_subset _ _).trans (erase_subset _ _)).trans hIsS)
      (pair_sub hi₁S hi₂S)) hIS hgr
  rcases isWeaklyClean_iff.mp h with h3 | h22
  · obtain ⟨hIi, hIC2, Y, hY, j₁, j₂, i₁, i₂, i₃, hwg, hi₁, hi₂, hi₃, hi₃I, h31, h32⟩ :=
      isThreeClean_iff.mp h3
    obtain ⟨_, _, _, hj₁Is, hj₂Is, _, hi₁I, hi₂I, _, _⟩ := isWeaklyGreedyWith_iff.mp hwg
    have hYX := (mem_twoClassKeys_iff.mp hY).1
    have hY' : toSub S' Y ∈ twoClassKeys (G.induce (S' : Set V)) (toSub S' X) :=
      mem_twoClassKeys_iff.mpr ⟨fun z hz ↦ mem_toSub_iff.mpr (hYX (mem_toSub_iff.mp hz)),
        by rw [card_toSub (hYX.trans hXS), (mem_twoClassKeys_iff.mp hY).2.1],
        ⟨i₁, hIS hi₁I⟩, (mem_projClass_induce_iff hXS hYX _).mpr hi₁⟩
    exact isWeaklyClean_iff.mpr <| Or.inl <| isThreeClean_iff.mpr
      ⟨(isIndepSet_toSub_iff hIS).mpr hIi,
       fun z hz ↦ hC2_sub z.1 (mem_toSub_iff.mp hz) (hIC2 (mem_toSub_iff.mp hz)),
       toSub S' Y, hY', ⟨j₁, hIsS hj₁Is⟩, ⟨j₂, hIsS hj₂Is⟩, ⟨i₁, hIS hi₁I⟩, ⟨i₂, hIS hi₂I⟩,
       ⟨i₃, hIS hi₃I⟩, hwg_lift (hIsS hj₁Is) (hIsS hj₂Is) (hIS hi₁I) (hIS hi₂I) hwg,
       (mem_projClass_induce_iff hXS hYX _).mpr hi₁,
       (mem_projClass_induce_iff hXS hYX _).mpr hi₂,
       (mem_projClass_induce_iff hXS hYX _).mpr hi₃,
       mem_toSub_iff.mpr hi₃I, fun e ↦ h31 (congrArg Subtype.val e),
       fun e ↦ h32 (congrArg Subtype.val e)⟩
  · obtain ⟨hIi, hIC2, Y, hY, Y', hY', hneY, ⟨x, hxY, hxY'⟩, j₁, j₂, i₁, i₂, i₃, i₄,
        hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, h34⟩ := isTwoTwoClean_iff.mp h22
    obtain ⟨_, _, _, hj₁Is, hj₂Is, _, hi₁I, hi₂I, _, _⟩ := isWeaklyGreedyWith_iff.mp hwg
    have hYX := (mem_twoClassKeys_iff.mp hY).1
    have hY'X := (mem_twoClassKeys_iff.mp hY').1
    have hY_ind : toSub S' Y ∈ twoClassKeys (G.induce (S' : Set V)) (toSub S' X) :=
      mem_twoClassKeys_iff.mpr ⟨fun z hz ↦ mem_toSub_iff.mpr (hYX (mem_toSub_iff.mp hz)),
        by rw [card_toSub (hYX.trans hXS), (mem_twoClassKeys_iff.mp hY).2.1],
        ⟨i₁, hIS hi₁I⟩, (mem_projClass_induce_iff hXS hYX _).mpr hi₁⟩
    have hY'_ind : toSub S' Y' ∈ twoClassKeys (G.induce (S' : Set V)) (toSub S' X) :=
      mem_twoClassKeys_iff.mpr ⟨fun z hz ↦ mem_toSub_iff.mpr (hY'X (mem_toSub_iff.mp hz)),
        by rw [card_toSub (hY'X.trans hXS), (mem_twoClassKeys_iff.mp hY').2.1],
        ⟨i₃, hIS hi₃I⟩, (mem_projClass_induce_iff hXS hY'X _).mpr hi₃⟩
    exact isWeaklyClean_iff.mpr <| Or.inr <| isTwoTwoClean_iff.mpr
      ⟨(isIndepSet_toSub_iff hIS).mpr hIi,
       fun z hz ↦ hC2_sub z.1 (mem_toSub_iff.mp hz) (hIC2 (mem_toSub_iff.mp hz)),
       toSub S' Y, hY_ind, toSub S' Y', hY'_ind,
       fun e ↦ hneY (toSub_injective (hYX.trans hXS) (hY'X.trans hXS) e),
       ⟨⟨x, hXS (hYX hxY)⟩, mem_toSub_iff.mpr hxY, mem_toSub_iff.mpr hxY'⟩,
       ⟨j₁, hIsS hj₁Is⟩, ⟨j₂, hIsS hj₂Is⟩, ⟨i₁, hIS hi₁I⟩, ⟨i₂, hIS hi₂I⟩,
       ⟨i₃, hIS hi₃I⟩, ⟨i₄, hIS hi₄I⟩,
       hwg_lift (hIsS hj₁Is) (hIsS hj₂Is) (hIS hi₁I) (hIS hi₂I) hwg,
       (mem_projClass_induce_iff hXS hYX _).mpr hi₁,
       (mem_projClass_induce_iff hXS hYX _).mpr hi₂,
       (mem_projClass_induce_iff hXS hY'X _).mpr hi₃,
       (mem_projClass_induce_iff hXS hY'X _).mpr hi₄,
       mem_toSub_iff.mpr hi₃I, mem_toSub_iff.mpr hi₄I, fun e ↦ h34 (congrArg Subtype.val e)⟩

/-- Core induced-subgraph unlocking theorem: if `X ⊆ S'`, `I ⊆ S'`, `I` is weakly clean for
`I_s ⊆ X` in `G`, and within `S'` we can reach an independent set `J_unl` from `I_s` unlocking
either a $2$-class with `≥ 7` vertices in `S'` or a $2$-class with `≥ 5` vertices in `S'` sharing
a key vertex with another $2$-class with `≥ 5` vertices in `S'`, then `I_s` reconfigures within
`S'` to every `|I_s|`-element subset `J ⊆ I`. -/
theorem lem_reduc_equiv_in_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I S' : Finset V}
    (hXS : X ⊆ S') (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hIS : I ⊆ S') (hclean : IsWeaklyClean G X I_s I)
    (hcanS : ∃ J_unl : Finset V, TokenJumpReachableWithin G (S' : Set V) I_s J_unl ∧
      J_unl ⊆ S' ∧
      ((∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y ∩ S').card ∧ IsUnlocked J_unl Y) ∨
       (∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y ∩ S').card ∧
         (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y' ∩ S').card ∧
           (Y ∩ Y').Nonempty) ∧ IsUnlocked J_unl Y)))
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachableWithin G (S' : Set V) I_s J := by
  classical
  have hIsS : I_s ⊆ S' := hIsX.trans hXS
  have hJS : J ⊆ S' := hJI.trans hIS
  rw [← tokenJumpReachable_toSub_iff hIsS hJS]
  obtain ⟨J_unl, hreach_u, hJuS, hor⟩ := hcanS
  have hreach_sub : TokenJumpReachable (G.induce (S' : Set V)) (toSub S' I_s) (toSub S' J_unl) :=
    (tokenJumpReachable_toSub_iff hIsS hJuS).mpr hreach_u
  have hunl_toSub : ∀ {Y : Finset V}, Y ⊆ X → IsUnlocked J_unl Y →
      IsUnlocked (toSub S' J_unl) (toSub S' Y) := fun {Y} hYX hu ↦ by
    rw [isUnlocked_iff] at hu ⊢
    have heq : toSub S' J_unl ∩ toSub S' Y = toSub S' (J_unl ∩ Y) := by
      ext z; simp only [mem_inter, mem_toSub_iff]
    rw [heq, card_toSub (inter_subset_left.trans hJuS)]; exact hu
  have hkey_toSub : ∀ {Y : Finset V}, Y ∈ twoClassKeys G X →
      1 ≤ (projClass G X Y ∩ S').card →
      toSub S' Y ∈ twoClassKeys (G.induce (S' : Set V)) (toSub S' X) := fun {Y} hY hpos ↦ by
    have hYX := (mem_twoClassKeys_iff.mp hY).1
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (projClass G X Y ∩ S').card by omega)
    exact mem_twoClassKeys_iff.mpr
      ⟨fun z hz ↦ mem_toSub_iff.mpr (hYX (mem_toSub_iff.mp hz)),
       by rw [card_toSub (hYX.trans hXS), (mem_twoClassKeys_iff.mp hY).2.1],
       ⟨w, (mem_inter.mp hw).2⟩, (mem_projClass_induce_iff hXS hYX _).mpr (mem_inter.mp hw).1⟩
  refine lem_reduc_equiv_base (isTopologicallyPlanar_induce hG (S' : Set V))
    (fun z hz ↦ mem_toSub_iff.mpr (hIsX (mem_toSub_iff.mp hz)))
    ((isIndepSet_toSub_iff hIsS).mpr hIs)
    (isWeaklyClean_toSub hXS hIsX hIS hclean) ?_
    (fun z hz ↦ mem_toSub_iff.mpr (hJI (mem_toSub_iff.mp hz)))
    (by rw [card_toSub hJS, card_toSub hIsS, hJcard])
  rcases hor with ⟨Y, hY, h7, hu⟩ | ⟨Y, hY, h5, ⟨Y', hY', hne, h5', ⟨x, hx⟩⟩, hu⟩
  · have hYX := (mem_twoClassKeys_iff.mp hY).1
    exact Or.inl ⟨toSub S' Y, hkey_toSub hY (by omega),
      by rwa [card_projClass_induce hXS hYX],
      canUnlock_iff.mpr ⟨toSub S' J_unl, hreach_sub, hunl_toSub hYX hu⟩⟩
  · have hYX := (mem_twoClassKeys_iff.mp hY).1
    have hY'X := (mem_twoClassKeys_iff.mp hY').1
    exact Or.inr ⟨toSub S' Y, hkey_toSub hY (by omega),
      by rwa [card_projClass_induce hXS hYX],
      ⟨toSub S' Y', hkey_toSub hY' (by omega),
        fun e ↦ hne (toSub_injective (hY'X.trans hXS) (hYX.trans hXS) e),
        by rwa [card_projClass_induce hXS hY'X],
        ⟨⟨x, hXS (hYX (mem_inter.mp hx).1)⟩,
          mem_inter.mpr ⟨mem_toSub_iff.mpr (mem_inter.mp hx).1,
            mem_toSub_iff.mpr (mem_inter.mp hx).2⟩⟩⟩,
      canUnlock_iff.mpr ⟨toSub S' J_unl, hreach_sub, hunl_toSub hYX hu⟩⟩

omit [Fintype V] in
/-- Prefix-stopping helper: any token-jump sequence from `I_s ⊆ S'` to `J_end` in `G` either stays
entirely inside `S'` or reaches a last inside-`S'` state `J_t ⊆ S'` whose next move jumps onto a
deleted vertex `w ∉ S'` (making `J_t.erase u ∪ {w}` independent in `G`). -/
theorem reach_within_or_first_exit {G : SimpleGraph V} {S' I_s J_end : Finset V}
    (hIsS : I_s ⊆ S') (hreach : TokenJumpReachable G I_s J_end) :
    (TokenJumpReachableWithin G (S' : Set V) I_s J_end ∧ J_end ⊆ S') ∨
    (∃ J_t : Finset V, ∃ u ∈ J_t, ∃ w : V, w ∉ S' ∧
      TokenJumpReachableWithin G (S' : Set V) I_s J_t ∧ J_t ⊆ S' ∧
      G.IsIndepSet ((insert w (J_t.erase u) : Finset V) : Set V)) := by
  rw [tokenJumpReachable_iff] at hreach
  induction hreach with
  | refl => exact Or.inl ⟨.refl, hIsS⟩
  | @tail A B _ hadj ih =>
    rcases ih with ⟨hrA, hAS⟩ | hexit
    · by_cases hBS : B ⊆ S'
      · exact Or.inl ⟨hrA.trans (.single hadj (coe_subset.mpr hAS) (coe_subset.mpr hBS)), hBS⟩
      · obtain ⟨w, hwB, hwS⟩ := not_subset.mp hBS
        obtain ⟨_, hBi, u, huA, v, _, hBeq⟩ := tokenJumpAdj_iff_insert_erase.mp hadj
        have hwv : w = v := by
          rcases mem_insert.mp (hBeq ▸ hwB) with rfl | hw'
          · rfl
          · exact (hwS (hAS (mem_of_mem_erase hw'))).elim
        subst hwv
        exact Or.inr ⟨A, u, huA, w, hwS, hrA, hAS, hBeq ▸ hBi⟩
    · exact Or.inr hexit

/-- If `insert w (J_t.erase u)` is independent in `G` and `w ∈ projClass G X Y`, then `J_t` unlocks
`Y` (`|J_t ∩ Y| ≤ 1`). -/
lemma isUnlocked_of_indep_insert_projClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y J_t : Finset V} {u w : V} (hw : w ∈ projClass G X Y)
    (hind : G.IsIndepSet ((insert w (J_t.erase u) : Finset V) : Set V)) :
    IsUnlocked J_t Y := by
  rw [isUnlocked_iff]
  have hsub : J_t ∩ Y ⊆ {u} := fun z hz ↦ by
    obtain ⟨hzJ, hzY⟩ := mem_inter.mp hz
    rw [mem_singleton]
    by_contra hzu
    have hadj := adj_of_mem_projClass hw hzY
    exact hind (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.mpr ⟨hzu, hzJ⟩)) hadj.ne hadj
  exact (card_le_card hsub).trans (by simp)

/-- If `y ∉ J_t` satisfies `IsImportantIn G X S' y`, then `J_t` unlocks in `S'` either a
`≥ 7`-class or a `≥ 5`-class sharing `y` with a second `≥ 5`-class. -/
lemma unlocked_in_S'_of_important_key {G : SimpleGraph V} [DecidableRel G.Adj]
    {X S' J_t : Finset V} {y : V} (hyJ : y ∉ J_t) (himp : IsImportantIn G X S' y) :
    (∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y ∩ S').card ∧ IsUnlocked J_t Y) ∨
    (∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y ∩ S').card ∧
      (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y' ∩ S').card ∧ (Y ∩ Y').Nonempty) ∧
      IsUnlocked J_t Y) := by
  have hunl : ∀ {Y : Finset V}, Y ∈ twoClassKeys G X → y ∈ Y → IsUnlocked J_t Y :=
    fun {Y} hY hyY ↦ (isUnlocked_iff_not_isLocked (mem_twoClassKeys_iff.mp hY).2.1).mpr
      fun hlock ↦ hyJ (isLocked_iff.mp hlock hyY)
  rcases (isImportantIn_iff.mp himp).2 with
    ⟨Y, hY, hyY, h7⟩ | ⟨Y₁, hY₁, Y₂, hY₂, hne, hy1, hy2, h51, h52⟩
  · exact Or.inl ⟨Y, hY, h7, hunl hY hyY⟩
  · exact Or.inr ⟨Y₁, hY₁, h51, ⟨Y₂, hY₂, hne.symm, h52, ⟨y, mem_inter.mpr ⟨hy1, hy2⟩⟩⟩,
      hunl hY₁ hy1⟩

private lemma seven_or_pair_five_of_important_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {X S' Y : Finset V} {x : V} (hxY : x ∈ Y)
    (himp : IsImportantIn G X S' x) :
    7 ≤ (projClass G X Y ∩ S').card ∨
      ∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y' ∩ S').card ∧ (Y ∩ Y').Nonempty := by
  rcases (isImportantIn_iff.mp himp).2 with
    ⟨Y₀, hY₀, hx0, h7⟩ | ⟨Y₁, hY₁, Y₂, hY₂, hne, hx1, hx2, h51, h52⟩
  · by_cases heq : Y₀ = Y
    · exact Or.inl (heq ▸ h7)
    · exact Or.inr ⟨Y₀, hY₀, heq, by omega, ⟨x, mem_inter.mpr ⟨hxY, hx0⟩⟩⟩
  · by_cases h1 : Y₁ = Y
    · exact Or.inr ⟨Y₂, hY₂, fun e ↦ hne (h1.trans e.symm), h52, ⟨x, mem_inter.mpr ⟨hxY, hx2⟩⟩⟩
    · exact Or.inr ⟨Y₁, hY₁, h1, h51, ⟨x, mem_inter.mpr ⟨hxY, hx1⟩⟩⟩

/-- **Lemma `\label{lem:locked_classes2}` (full statement including the literal "moreover"
clause)**: in a planar graph `G`, if `I` is weakly clean for `I_s ⊆ X`, some $2$-class of size at
least `7` can be unlocked from `I_s`, and `S'` is formed from `V` by deleting vertices outside `I`
in $2$-classes of size at least `7` while preserving every important vertex, then `I_s` reconfigures
within `S'` to every `|I_s|`-element subset `J ⊆ I`. -/
theorem lem_locked_classes2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I S' : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hclean : IsWeaklyClean G X I_s I)
    (hcan : ∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y)
    (hdel : ∀ v, v ∉ S' → ∃ Y ∈ twoClassKeys G X,
      7 ≤ (projClass G X Y).card ∧ v ∈ projClass G X Y ∧ v ∉ I)
    (himp : ∀ x, IsImportantIn G X Finset.univ x → IsImportantIn G X S' x)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachableWithin G (S' : Set V) I_s J := by
  have hXS : X ⊆ S' := fun x hx ↦ by_contra fun hxS ↦ by
    obtain ⟨Y, _, _, hxY, _⟩ := hdel x hxS; exact (mem_projClass_iff.mp hxY).1 hx
  have hIS : I ⊆ S' := fun u hu ↦ by_contra fun huS ↦ by
    obtain ⟨_, _, _, _, huI⟩ := hdel u huS; exact huI hu
  obtain ⟨Y_D, hYD, hD7, hcD⟩ := hcan
  obtain ⟨J_end, hreach_end, hunl_D⟩ := canUnlock_iff.mp hcD
  refine lem_reduc_equiv_in_induce hG hXS hIsX hIs hIS hclean ?_ hJI hJcard
  have hfrom_7 : ∀ (J_t Y₀ : Finset V), TokenJumpReachableWithin G (S' : Set V) I_s J_t →
      J_t ⊆ S' → Y₀ ∈ twoClassKeys G X → 7 ≤ (projClass G X Y₀).card → IsUnlocked J_t Y₀ →
      ∃ J_u, TokenJumpReachableWithin G (S' : Set V) I_s J_u ∧ J_u ⊆ S' ∧
        ((∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y ∩ S').card ∧ IsUnlocked J_u Y) ∨
         (∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y ∩ S').card ∧
           (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y' ∩ S').card ∧
             (Y ∩ Y').Nonempty) ∧ IsUnlocked J_u Y)) := by
    intro J_t Y₀ hr hJtS hY₀ h7₀ hu₀
    have hnot : ¬ Y₀ ⊆ J_t :=
      isLocked_iff.not.mp ((isUnlocked_iff_not_isLocked (mem_twoClassKeys_iff.mp hY₀).2.1).mp hu₀)
    obtain ⟨y, hyY₀, hyJt⟩ := not_subset.mp hnot
    have himp_y : IsImportantIn G X Finset.univ y := isImportantIn_iff.mpr
      ⟨(mem_twoClassKeys_iff.mp hY₀).1 hyY₀, Or.inl ⟨Y₀, hY₀, hyY₀, by simpa using h7₀⟩⟩
    exact ⟨J_t, hr, hJtS, unlocked_in_S'_of_important_key hyJt (himp y himp_y)⟩
  rcases reach_within_or_first_exit (hIsX.trans hXS) hreach_end with
    ⟨hr_end, hJeS⟩ | ⟨J_t, _, _, w, hwS, hr_t, hJtS, hind_w⟩
  · exact hfrom_7 J_end Y_D hr_end hJeS hYD hD7 hunl_D
  · obtain ⟨Y₀, hY₀, h7₀, hwY₀, _⟩ := hdel w hwS
    exact hfrom_7 J_t Y₀ hr_t hJtS hY₀ h7₀ (isUnlocked_of_indep_insert_projClass hwY₀ hind_w)

/-- **Sharp Repaired "Moreover" Clause of Lemma `\label{lem:reduc-equiv}`**: if `S'` is formed from
`V` by deleting vertices outside `I` in $2$-classes of size at least `5` incident to an important
key vertex, preserving every important vertex, and reducing a $2$-class below size `5` only when
**both** of its key vertices are important (Reduction Rule 1), then `I_s` reconfigures within `S'`
to every `|I_s|`-element subset `J ⊆ I`. -/
theorem lem_reduc_equiv_moreover_repaired {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I S' : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hclean : IsWeaklyClean G X I_s I)
    (hcan :
      (∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y) ∨
      (∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
        (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
        CanUnlock G I_s Y))
    (hdel : ∀ v, v ∉ S' → ∃ Y ∈ twoClassKeys G X,
      5 ≤ (projClass G X Y).card ∧ (∃ x ∈ Y, IsImportantIn G X Finset.univ x) ∧
      v ∈ projClass G X Y ∧ v ∉ I)
    (himp : ∀ x, IsImportantIn G X Finset.univ x → IsImportantIn G X S' x)
    (hrule1 : ∀ Y ∈ twoClassKeys G X, (projClass G X Y ∩ S').card < 5 →
      projClass G X Y ⊆ S' ∨ ∀ y ∈ Y, IsImportantIn G X Finset.univ y)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachableWithin G (S' : Set V) I_s J := by
  have hXS : X ⊆ S' := fun x hx ↦ by_contra fun hxS ↦ by
    obtain ⟨Y, _, _, _, hxY, _⟩ := hdel x hxS; exact (mem_projClass_iff.mp hxY).1 hx
  have hIS : I ⊆ S' := fun u hu ↦ by_contra fun huS ↦ by
    obtain ⟨_, _, _, _, _, huI⟩ := hdel u huS; exact huI hu
  refine lem_reduc_equiv_in_induce hG hXS hIsX hIs hIS hclean ?_ hJI hJcard
  have hfrom_unlock : ∀ (J_t Y₀ : Finset V),
      TokenJumpReachableWithin G (S' : Set V) I_s J_t → J_t ⊆ S' →
      Y₀ ∈ twoClassKeys G X → 5 ≤ (projClass G X Y₀).card →
      (∃ x ∈ Y₀, IsImportantIn G X Finset.univ x) → IsUnlocked J_t Y₀ →
      ∃ J_u, TokenJumpReachableWithin G (S' : Set V) I_s J_u ∧ J_u ⊆ S' ∧
        ((∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y ∩ S').card ∧ IsUnlocked J_u Y) ∨
         (∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y ∩ S').card ∧
           (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y' ∩ S').card ∧
             (Y ∩ Y').Nonempty) ∧ IsUnlocked J_u Y)) := by
    intro J_t Y₀ hr hJtS hY₀ h5₀ ⟨x₀, hx₀Y₀, hx₀imp⟩ hu₀
    by_cases hlt5 : (projClass G X Y₀ ∩ S').card < 5
    · have hnot_sub : ¬ projClass G X Y₀ ⊆ S' := fun hsub ↦ by
        rw [inter_eq_left.mpr hsub] at hlt5; omega
      have hall := (hrule1 Y₀ hY₀ hlt5).resolve_left hnot_sub
      have hnot_lock : ¬ Y₀ ⊆ J_t :=
        isLocked_iff.not.mp ((isUnlocked_iff_not_isLocked (mem_twoClassKeys_iff.mp hY₀).2.1).mp hu₀)
      obtain ⟨y, hyY₀, hyJt⟩ := not_subset.mp hnot_lock
      exact ⟨J_t, hr, hJtS, unlocked_in_S'_of_important_key hyJt (himp y (hall y hyY₀))⟩
    · rcases seven_or_pair_five_of_important_mem hx₀Y₀ (himp x₀ hx₀imp) with h7 | hp
      · exact ⟨J_t, hr, hJtS, Or.inl ⟨Y₀, hY₀, h7, hu₀⟩⟩
      · exact ⟨J_t, hr, hJtS, Or.inr ⟨Y₀, hY₀, by omega, hp, hu₀⟩⟩
  have hex_can : ∃ Y_D ∈ twoClassKeys G X, 5 ≤ (projClass G X Y_D).card ∧
      (∃ x ∈ Y_D, IsImportantIn G X Finset.univ x) ∧ CanUnlock G I_s Y_D := by
    rcases hcan with ⟨Y_D, hYD, h7, hc⟩ | ⟨Y_D, hYD, h5, ⟨Y', hY', hne, h5', ⟨x, hx⟩⟩, hc⟩
    · obtain ⟨x, hx⟩ := card_pos.mp (by rw [(mem_twoClassKeys_iff.mp hYD).2.1]; omega)
      exact ⟨Y_D, hYD, by omega, ⟨x, hx, isImportantIn_iff.mpr
        ⟨(mem_twoClassKeys_iff.mp hYD).1 hx, Or.inl ⟨Y_D, hYD, hx, by simpa using h7⟩⟩⟩, hc⟩
    · obtain ⟨hxD, hx'⟩ := mem_inter.mp hx
      exact ⟨Y_D, hYD, h5, ⟨x, hxD, isImportantIn_iff.mpr
        ⟨(mem_twoClassKeys_iff.mp hYD).1 hxD, Or.inr ⟨Y_D, hYD, Y', hY', hne.symm, hxD, hx',
          by simpa using h5, by simpa using h5'⟩⟩⟩, hc⟩
  obtain ⟨Y_D, hYD, h5D, himpD, hcD⟩ := hex_can
  obtain ⟨J_end, hreach_end, hunl_D⟩ := canUnlock_iff.mp hcD
  rcases reach_within_or_first_exit (hIsX.trans hXS) hreach_end with
    ⟨hr_end, hJeS⟩ | ⟨J_t, _, _, w, hwS, hr_t, hJtS, hind_w⟩
  · exact hfrom_unlock J_end Y_D hr_end hJeS hYD h5D himpD hunl_D
  · obtain ⟨Y₀, hY₀, h5₀, himp₀, hwY₀, _⟩ := hdel w hwS
    exact hfrom_unlock J_t Y₀ hr_t hJtS hY₀ h5₀ himp₀
      (isUnlocked_of_indep_insert_projClass hwY₀ hind_w)

/-- **Sharp Repaired "Moreover" Clause of Lemma `\label{lem:locked_classes3}`**: specialization of
`lem_reduc_equiv_moreover_repaired` when a $2$-class of size at least `5` sharing a key vertex with
another $2$-class of size at least `5` can be unlocked from `I_s`. -/
theorem lem_locked_classes3_moreover_repaired {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I S' : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hclean : IsWeaklyClean G X I_s I)
    (hcan : ∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
      (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
      CanUnlock G I_s Y)
    (hdel : ∀ v, v ∉ S' → ∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
      (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
      v ∈ projClass G X Y ∧ v ∉ I)
    (himp : ∀ x, IsImportantIn G X Finset.univ x → IsImportantIn G X S' x)
    (hrule1 : ∀ Y ∈ twoClassKeys G X, (projClass G X Y ∩ S').card < 5 →
      projClass G X Y ⊆ S' ∨ ∀ y ∈ Y, IsImportantIn G X Finset.univ y)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachableWithin G (S' : Set V) I_s J :=
  lem_reduc_equiv_moreover_repaired hG hIsX hIs hclean (Or.inr hcan)
    (fun v hv ↦ by
      obtain ⟨Y, hY, h5, ⟨Y', hY', hne, h5', ⟨x, hx⟩⟩, hvY, hvI⟩ := hdel v hv
      obtain ⟨hxY, hxY'⟩ := mem_inter.mp hx
      exact ⟨Y, hY, h5, ⟨x, hxY, isImportantIn_iff.mpr
        ⟨(mem_twoClassKeys_iff.mp hY).1 hxY,
         Or.inr ⟨Y, hY, Y', hY', hne.symm, hxY, hxY', by simpa using h5, by simpa using h5'⟩⟩⟩,
        hvY, hvI⟩)
    himp hrule1 hJI hJcard

end InducedSubgraphLifting

end Papers.arxiv_2506_03319
