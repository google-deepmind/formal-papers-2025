module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter Spreen, "Domains, Information
   Frames, Rough Sets: An Equivalence of Categories", arXiv:2502.20991 (v2),
   https://arxiv.org/abs/2502.20991v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20991.ApproximableMaps
public import Mathlib.CategoryTheory.Equivalence

/-!
# Equivalence of the Categories of Domains and Information Frames

This module formalizes the second half of Section 4 (`\label{sect-appmap}`, lines 597--778) of
Dieter Spreen, *Domains, Information Frames, Rough Sets: An Equivalence of Categories*
(`arXiv:2502.20991v2`), under standard Lean axioms.

## Main declarations

- `unitBasisMap`, `counitBasisMap`, `lem_IF_1`, `lem_IF_2`, `lem_IF_3`, `lem_IF_4`: mutually
  inverse approximable mappings between `A` and `frameOfDomain (GlobalState A) B hB` for an
  arbitrary domain basis `B` of `GlobalState A`, instantiated at
  `domainBasis (GlobalState A)` via `etaApp` and `etaInv`.
- `lem_etanat_1`, `lem_etanat_2`, `etaNatIso`, `pn_etaiso`: natural isomorphism
  `\eta : \ID_{\INF} \cong \FFF \circ \DDD`.
- `lem_stdir`, `spMap`, `spMap_scottContinuous`, `lem_domst`, `stMap`, `stMap_scottContinuous`,
  `lem_invstsp`, `domainFrameOrderIso`, `lem_tau_1`, `lem_tau_2`, `tauNatIso`, `pn_tauiso`:
  order isomorphism `D ≃o GlobalState (frameOfDomain D B hB)` and natural isomorphism
  `\tau : \ID_{\DOM} \cong \DDD \circ \FFF` (`\label{lem-stdir}`--`\label{pn-tauiso}`).
- `thm_eqIFDOM`, `equiv_DOM_sINF`, `equiv_DOMBot_INFT`, `equiv_DOMBot_sINFT`, `equiv_aDOM_aINF`,
  `equiv_aDOM_asINF`, `equiv_aDOMBot_aINFT`, `equiv_aDOMBot_asINFT`, `cor_eqIFDOM`: the
  equivalence `DOM ≌ INF` and its seven restricted equivalences.

## Source correspondence

- `dom-ifr-rough-rev.tex`: Section `\label{sect-appmap}` (lines 597--778):
  Lemmas `\label{lem-IF}`,
  Propositions `\label{pn-etaiso}`,
  Theorem `\label{thm-eqIFDOM}`, Corollary `\label{cor-eqIFDOM}`.

## Formalization Notes

None affecting mathematical truth; in `dom-ifr-rough-rev.tex:734`,
`\DDD(\FFF(f))(x)` denotes `\DDD(\FFF(f))(\st_\DD(x))`, as reflected in `lem_tau_1` and
`mem_mapStateOfAppMap_stMap_iff`.
-/

public section

universe u

namespace Papers.arxiv_2502_20991

open CategoryTheory Set

/-! ### Unit and Counit Approximable Mappings -/

private theorem frameOfDomain_con_le' {D : Type u} [Preorder D] {B : Set D}
    {hB : Order.IsDomainBasis B} {i : B} {XF : Finset B}
    (hXF : XF ∈ (frameOfDomain D B hB).con i) {c : B} (hc : c ∈ XF) : c.1 ≤ i.1 := by
  rcases hXF with rfl | hXF
  · rw [Finset.mem_singleton.mp hc]
  · exact (hXF c hc).le_of_preorder

private theorem mem_iff_exists_basis_wayBelow {A : InfoFrame.{u}}
    {B : Set (GlobalState A)} (hB : Order.IsDomainBasis B)
    {y : GlobalState A} {a : A.carrier} :
    a ∈ y ↔ ∃ v ∈ B, Order.WayBelow v y ∧ a ∈ v := by
  obtain ⟨hne, hdir, hlub⟩ := hB y
  have hy : y = GlobalState.directedUnion (B ∩ {v : GlobalState A | Order.WayBelow v y})
      hne hdir :=
    hlub.unique (GlobalState.isLUB_directedUnion _ hne hdir)
  constructor
  · intro ha
    rw [hy, GlobalState.mem_directedUnion_iff] at ha
    obtain ⟨v, ⟨hvB, hvy⟩, hav⟩ := ha
    exact ⟨v, hvB, hvy, hav⟩
  · rintro ⟨v, hvB, hvy, hav⟩
    rw [hy, GlobalState.mem_directedUnion_iff]
    exact ⟨v, ⟨hvB, hvy⟩, hav⟩

/-- Approximable mapping `S_A : A → frameOfDomain (GlobalState A) B hB` for an arbitrary domain
basis `B` of `GlobalState A`, given by `X S_i u ↔ u ≪ [X]_i`. -/
def unitBasisMap (A : InfoFrame.{u}) (B : Set (GlobalState A)) (hB : Order.IsDomainBasis B) :
    ApproximableMap A (frameOfDomain (GlobalState A) B hB) where
  rel i X u := ∃ hX : X ∈ A.con i, Order.WayBelow u.1 (GlobalState.canonicalState A i X hX)
  rel_con h := h.1
  entails_right := by
    rintro i X k Y b ⟨hX, hkX⟩ hXY ⟨_, hbk | ⟨c, hcY, hbc⟩⟩
    · exact ⟨hX, hbk.trans hkX⟩
    · exact ⟨hX, hbc.trans (hXY c hcY).2⟩
  subset_left := by
    rintro i X X' b hX' hsub ⟨hX, hbX⟩
    refine ⟨hX', hbX.mono le_rfl fun a ha ↦ ?_⟩
    exact A.weakening hX hX' hsub ha
  entails_left := by
    rintro i X X' b hX hX' hXX' ⟨_, hbX'⟩
    refine ⟨hX, hbX'.mono le_rfl fun a ha ↦ ?_⟩
    exact A.cut hX hXX' ha
  acc_left := by
    rintro i j X b hij ⟨hX, hbX⟩
    have hXj : X ∈ A.con j := A.con_transfer hij hX
    refine ⟨hXj, hbX.mono le_rfl fun a ha ↦ ?_⟩
    exact A.entails_transfer hij hX ha
  interp := by
    classical
    intro i X F hX hXF
    have hF_wb :
        ∀ u ∈ F.image Subtype.val, Order.WayBelow u (GlobalState.canonicalState A i X hX) := by
      intro u hu
      obtain ⟨b, hbF, rfl⟩ := Finset.mem_image.mp hu
      exact (hXF b hbF).2
    obtain ⟨w, hwB, hFw, hwX⟩ := hB.exists_between_finset hF_wb
    have : Order.IsContinuousPreorder (GlobalState A) := hB.isContinuousPreorder
    obtain ⟨w', hww', hw'X⟩ := hwX.exists_between
    obtain ⟨k, V, hV, hkX, hVX, hw'V⟩ := GlobalState.pn_app.mp hw'X
    let wB : B := ⟨w, hwB⟩
    have hwV : Order.WayBelow wB.1 (GlobalState.canonicalState A k V hV) :=
      hww'.mono le_rfl hw'V
    exact ⟨k, wB, V, hV, {wB}, Or.inl rfl, hkX, hVX, ⟨hV, hwV⟩,
      fun d hd ↦ Finset.mem_singleton.mp hd ▸ ⟨hV, hwV⟩,
      fun b hb ↦ ⟨Or.inl rfl, Or.inl (hFw b.1 (Finset.mem_image_of_mem _ hb))⟩⟩

theorem unitBasisMap_rel_def (A : InfoFrame.{u}) (B : Set (GlobalState A))
    (hB : Order.IsDomainBasis B) (i : A.carrier) (X : Finset A.carrier) (u : B) :
    (unitBasisMap A B hB).rel i X u =
      (∃ hX : X ∈ A.con i, Order.WayBelow u.1 (GlobalState.canonicalState A i X hX)) := by
  unfold unitBasisMap; rfl

@[simp, grind =]
theorem unitBasisMap_rel_iff {A : InfoFrame.{u}} {B : Set (GlobalState A)}
    {hB : Order.IsDomainBasis B} {i : A.carrier} {X : Finset A.carrier} {u : B} :
    (unitBasisMap A B hB).rel i X u ↔
      ∃ hX : X ∈ A.con i, Order.WayBelow u.1 (GlobalState.canonicalState A i X hX) := by
  rw [unitBasisMap_rel_def]

theorem unitBasisMap_rel_of_con {A : InfoFrame.{u}} {B : Set (GlobalState A)}
    {hB : Order.IsDomainBasis B} {i : A.carrier} {X : Finset A.carrier} (hX : X ∈ A.con i)
    {u : B} :
    (unitBasisMap A B hB).rel i X u ↔
      Order.WayBelow u.1 (GlobalState.canonicalState A i X hX) := by
  rw [unitBasisMap_rel_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hX, h⟩⟩

/-- Approximable mapping `T_A : frameOfDomain (GlobalState A) B hB → A` for an arbitrary domain
basis `B` of `GlobalState A`, given by `XF T_u a ↔ ∃ v ∈ B, XF ⊨_u v ∧ a ∈ v`. -/
def counitBasisMap (A : InfoFrame.{u}) (B : Set (GlobalState A)) (hB : Order.IsDomainBasis B) :
    ApproximableMap (frameOfDomain (GlobalState A) B hB) A where
  rel u XF a := XF ∈ (frameOfDomain (GlobalState A) B hB).con u ∧
    ∃ v : B, (Order.WayBelow v.1 u.1 ∨ ∃ w ∈ XF, Order.WayBelow v.1 w.1) ∧ a ∈ v.1
  rel_con h := h.1
  entails_right := by
    classical
    rintro u XF e U a ⟨hXF, he⟩ hXU hUa
    have hmem_wb : ∀ k ∈ insert e U, ∃ v : B, Order.WayBelow v.1 u.1 ∧ k ∈ v.1 := fun k hk ↦ by
      obtain ⟨v, hvu | ⟨w, hwXF, hvw⟩, hkv⟩ := Finset.mem_insert.mp hk |>.elim
        (fun h ↦ h ▸ he) (fun h ↦ (hXU k h).2)
      · exact ⟨v, hvu, hkv⟩
      · exact ⟨v, hvw.mono le_rfl (frameOfDomain_con_le' hXF hwXF), hkv⟩
    choose v_k hv_u hv_mem using fun k (hk : k ∈ insert e U) ↦ hmem_wb k hk
    let M : Finset (GlobalState A) := (insert e U).attach.image fun k ↦ (v_k k.1 k.2).1
    obtain ⟨w, hwB, hMw, hwu⟩ := hB.exists_between_finset (M := M) fun m hm ↦ by
      obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hm; exact hv_u k hk
    have hsub_w : ∀ k ∈ insert e U, k ∈ w := fun k hk ↦
      (hMw _ (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩)).le_of_preorder
        (hv_mem k hk)
    exact ⟨hXF, ⟨⟨w, hwB⟩, Or.inl hwu, w.isGlobalState.2.1 e (hsub_w e (Finset.mem_insert_self e U))
      U (fun k hk ↦ hsub_w k (Finset.mem_insert_of_mem hk)) a (A.entails_con hUa) hUa⟩⟩
  subset_left := by
    rintro u XF XF' a hXF' hsub ⟨_, v, hv, hav⟩
    exact ⟨hXF', v, hv.elim Or.inl fun ⟨w, hw, hvw⟩ ↦ Or.inr ⟨w, hsub hw, hvw⟩, hav⟩
  entails_left := by
    rintro u XF XF' a hXF _ hXX' ⟨_, v, hvu | ⟨w, hwXF', hvw⟩, hav⟩
    · exact ⟨hXF, v, Or.inl hvu, hav⟩
    · obtain ⟨_, hwu | ⟨b, hbXF, hwb⟩⟩ := hXX' w hwXF'
      · exact ⟨hXF, v, Or.inl (hvw.trans hwu), hav⟩
      · exact ⟨hXF, v, Or.inr ⟨b, hbXF, hvw.trans hwb⟩, hav⟩
  acc_left := by
    rintro u₁ u₂ XF a hij ⟨hXF, v, hv, hav⟩
    have hXF' := (frameOfDomain (GlobalState A) B hB).con_transfer hij hXF
    rcases hij with hij_eq | hij_wb
    · obtain rfl := Finset.singleton_injective hij_eq
      exact ⟨hXF', v, hv, hav⟩
    · have hu₁u₂ : Order.WayBelow u₁.1 u₂.1 := hij_wb u₁ (Finset.mem_singleton_self u₁)
      exact ⟨hXF', v, hv.elim (fun h ↦ Or.inl (h.trans hu₁u₂)) Or.inr, hav⟩
  interp := by
    classical
    intro u XF F hXF hF
    have hF_wb : ∀ a ∈ F, ∃ v : B, Order.WayBelow v.1 u.1 ∧ a ∈ v.1 := fun a ha ↦ by
      obtain ⟨_, v, hvu | ⟨w, hwXF, hvw⟩, hav⟩ := hF a ha
      · exact ⟨v, hvu, hav⟩
      · exact ⟨v, hvw.mono le_rfl (frameOfDomain_con_le' hXF hwXF), hav⟩
    choose v_a hva_u hva_mem using fun a (ha : a ∈ F) ↦ hF_wb a ha
    let M : Finset (GlobalState A) := F.attach.image fun a ↦ (v_a a.1 a.2).1
    obtain ⟨y, hyB, hMy, hyu⟩ := hB.exists_between_finset (M := M) fun m hm ↦ by
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hm; exact hva_u a ha
    have hFy : (F : Set A.carrier) ⊆ y := fun a ha ↦
      (hMy _ (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)).le_of_preorder
        (hva_mem a ha)
    obtain ⟨e, hey, V, hVy, hVcon, hVF⟩ :=
      pn_stsing.mp ⟨y.isGlobalState.1, y.isGlobalState.2.2⟩ F hFy
    let c : B := ⟨y, hyB⟩
    have hcy_rel : ∀ d ∈ y, ∃ v : B, (Order.WayBelow v.1 c.1 ∨
        ∃ w ∈ ({c} : Finset B), Order.WayBelow v.1 w.1) ∧ d ∈ v.1 := fun d hd ↦ by
      obtain ⟨v, hvB, hvy, hdv⟩ := (mem_iff_exists_basis_wayBelow hB).mp hd
      exact ⟨⟨v, hvB⟩, Or.inl hvy, hdv⟩
    exact ⟨c, e, {c}, Or.inl rfl, V, hVcon, ⟨hXF, Or.inl hyu⟩,
      fun d hd ↦ Finset.mem_singleton.mp hd ▸ ⟨hXF, Or.inl hyu⟩,
      ⟨Or.inl rfl, hcy_rel e hey⟩, fun d hd ↦ ⟨Or.inl rfl, hcy_rel d (hVy hd)⟩, hVF⟩

theorem counitBasisMap_rel_def (A : InfoFrame.{u}) (B : Set (GlobalState A))
    (hB : Order.IsDomainBasis B) (u : B) (XF : Finset B) (a : A.carrier) :
    (counitBasisMap A B hB).rel u XF a = (XF ∈ (frameOfDomain (GlobalState A) B hB).con u ∧
      ∃ v : B, (Order.WayBelow v.1 u.1 ∨ ∃ w ∈ XF, Order.WayBelow v.1 w.1) ∧ a ∈ v.1) := by
  unfold counitBasisMap; rfl

@[simp, grind =]
theorem counitBasisMap_rel_iff {A : InfoFrame.{u}} {B : Set (GlobalState A)}
    {hB : Order.IsDomainBasis B} {u : B} {XF : Finset B} {a : A.carrier} :
    (counitBasisMap A B hB).rel u XF a ↔ XF ∈ (frameOfDomain (GlobalState A) B hB).con u ∧
      ∃ v : B, (Order.WayBelow v.1 u.1 ∨ ∃ w ∈ XF, Order.WayBelow v.1 w.1) ∧ a ∈ v.1 := by
  rw [counitBasisMap_rel_def]

/-- Direct verification of `\label{dn-am-6}` for `unitBasisMap`: `\emptyset S^A_t [\emptyset]_t`
whenever `t` is a truth element of `A`. -/
theorem unitBasisMap_truth_canonicalState {A : InfoFrame.{u}} (B : Set (GlobalState A))
    (hB : Order.IsDomainBasis B) {t : A.carrier} (ht : A.IsTruthElement t) :
    ∃ hmem : GlobalState.canonicalState A t ∅ (A.empty_mem_con t) ∈ B,
      (unitBasisMap A B hB).rel t ∅
        ⟨GlobalState.canonicalState A t ∅ (A.empty_mem_con t), hmem⟩ := by
  have hbot : IsBot (GlobalState.canonicalState A t ∅ (A.empty_mem_con t)) := thm_infdom_T ht
  have hcomp : IsCompactElement (GlobalState.canonicalState A t ∅ (A.empty_mem_con t)) :=
    lem_preordprop_4 hbot
  have hmem : GlobalState.canonicalState A t ∅ (A.empty_mem_con t) ∈ B :=
    hB.subset_compact hcomp
  exact ⟨hmem, (unitBasisMap_rel_of_con (A.empty_mem_con t)).mpr
    (Order.wayBelow_self_iff_isCompactElement.mpr hcomp)⟩

/-- Lemma `lem-IF-1`: `unitBasisMap` respects truth elements. -/
theorem lem_IF_1 (A : InfoFrame.{u}) (B : Set (GlobalState A)) (hB : Order.IsDomainBasis B) :
    (unitBasisMap A B hB).RespectsTruthElements := by
  intro t ht t' ht'
  obtain ⟨hmem, hrel⟩ := unitBasisMap_truth_canonicalState B hB ht
  have hwb_t' : Order.WayBelow t'.1 (GlobalState.canonicalState A t ∅ (A.empty_mem_con t)) := by
    have h := (ht' ⟨GlobalState.canonicalState A t ∅ (A.empty_mem_con t), hmem⟩).2
    rcases h with h | ⟨b, hb, _⟩
    · exact h
    · exact False.elim (Finset.notMem_empty _ hb)
  exact (unitBasisMap_rel_of_con (A.empty_mem_con t)).mpr hwb_t'

/-- Lemma `lem-IF-2`: `counitBasisMap` respects truth elements. -/
theorem lem_IF_2 (A : InfoFrame.{u}) (B : Set (GlobalState A)) (hB : Order.IsDomainBasis B) :
    (counitBasisMap A B hB).RespectsTruthElements :=
  (counitBasisMap A B hB).respectsTruthElements_of_truth

/-- Lemma `lem-IF-3`: `S_A ∘ T_A = \Id_A` for any domain basis `B` of `GlobalState A`. -/
theorem lem_IF_3 (A : InfoFrame.{u}) (B : Set (GlobalState A)) (hB : Order.IsDomainBasis B) :
    (unitBasisMap A B hB).comp (counitBasisMap A B hB) = ApproximableMap.id A := by
  apply ApproximableMap.ext_rel
  intro i X a
  rw [ApproximableMap.comp_rel_iff, ApproximableMap.id_rel_iff]
  constructor
  · rintro ⟨u, XF, _, hSu, hSXF, hTa⟩
    obtain ⟨hX, huX⟩ := unitBasisMap_rel_iff.mp hSu
    obtain ⟨_, v, hvu | ⟨w, hwXF, hvw⟩, hav⟩ := counitBasisMap_rel_iff.mp hTa
    · exact huX.le_of_preorder (hvu.le_of_preorder hav)
    · obtain ⟨_, hwX⟩ := unitBasisMap_rel_iff.mp (hSXF w hwXF)
      exact hwX.le_of_preorder (hvw.le_of_preorder hav)
  · intro hXa
    have hX : X ∈ A.con i := A.entails_con hXa
    obtain ⟨v, hvB, hvX, hav⟩ :=
      (mem_iff_exists_basis_wayBelow hB).mp ((GlobalState.mem_canonicalState_iff hX).mpr hXa)
    obtain ⟨u, huB, hvu, huX⟩ := hB.exists_between_finset (M := {v}) fun _ hm ↦
      Finset.mem_singleton.mp hm ▸ hvX
    let uB : B := ⟨u, huB⟩
    refine ⟨uB, {uB}, Or.inl rfl, (unitBasisMap_rel_of_con hX).mpr huX,
      fun d hd ↦ Finset.mem_singleton.mp hd ▸ (unitBasisMap_rel_of_con hX).mpr huX,
      counitBasisMap_rel_iff.mpr ⟨Or.inl rfl, ⟨v, hvB⟩,
        Or.inl (hvu _ (Finset.mem_singleton_self v)), hav⟩⟩

/-- Lemma `lem-IF-4`: `T_A ∘ S_A = \Id_{F_B(D(A))}` for any domain basis `B` of
`GlobalState A`. -/
theorem lem_IF_4 (A : InfoFrame.{u}) (B : Set (GlobalState A)) (hB : Order.IsDomainBasis B) :
    (counitBasisMap A B hB).comp (unitBasisMap A B hB) =
      ApproximableMap.id (frameOfDomain (GlobalState A) B hB) := by
  apply ApproximableMap.ext_rel
  intro u XF v
  rw [ApproximableMap.comp_rel_iff, ApproximableMap.id_rel_iff]
  rw [@frameOfDomain_entails_iff (GlobalState A) _ B hB u XF v]
  constructor
  · rintro ⟨i, V, hV, hTi, hTV, hSv⟩
    obtain ⟨hXF, w_i, hwi, hiw⟩ := counitBasisMap_rel_iff.mp hTi
    have hiu : i ∈ u.1 := by
      rcases hwi with hwu | ⟨w'_i, hw'XF, hww'⟩
      · exact hwu.le_of_preorder hiw
      · exact (hww'.le_of_preorder.trans (frameOfDomain_con_le' hXF hw'XF)) hiw
    have hVu : (V : Set A.carrier) ⊆ u.1 := by
      intro d hd
      obtain ⟨_, w_d, hwd, hdw⟩ := counitBasisMap_rel_iff.mp (hTV d hd)
      rcases hwd with hwu | ⟨w'_d, hw'XF, hww'⟩
      · exact hwu.le_of_preorder hdw
      · exact (hww'.le_of_preorder.trans (frameOfDomain_con_le' hXF hw'XF)) hdw
    have hV_le : GlobalState.canonicalState A i V hV ≤ u.1 := fun a ha ↦
      u.1.isGlobalState.2.1 i hiu V hVu a hV ha
    have hvV : Order.WayBelow v.1 (GlobalState.canonicalState A i V hV) :=
      (unitBasisMap_rel_of_con hV).mp hSv
    exact ⟨hXF, Or.inl (hvV.mono le_rfl hV_le)⟩
  · rintro ⟨hXF, hvu⟩
    have hz : ∃ z : GlobalState A, Order.WayBelow v.1 z ∧
        ∀ d ∈ z, (counitBasisMap A B hB).rel u XF d := by
      rcases hvu with hvu | ⟨w, hwXF, hvw⟩
      · refine ⟨u.1, hvu, fun d hd ↦ ?_⟩
        obtain ⟨b, hbB, hbu, hdb⟩ := (mem_iff_exists_basis_wayBelow hB).mp hd
        exact counitBasisMap_rel_iff.mpr ⟨hXF, ⟨b, hbB⟩, Or.inl hbu, hdb⟩
      · refine ⟨w.1, hvw, fun d hd ↦ ?_⟩
        obtain ⟨b, hbB, hbw, hdb⟩ := (mem_iff_exists_basis_wayBelow hB).mp hd
        exact counitBasisMap_rel_iff.mpr ⟨hXF, ⟨b, hbB⟩, Or.inr ⟨w, hwXF, hbw⟩, hdb⟩
    obtain ⟨z, hvz, hz_rel⟩ := hz
    have : Order.IsContinuousPreorder (GlobalState A) := hB.isContinuousPreorder
    obtain ⟨y, hvy, hyz⟩ := hvz.exists_between
    obtain ⟨i, V, hV, hiz, hVz, hyV⟩ := GlobalState.pn_app.mp hyz
    exact ⟨i, V, hV, hz_rel i hiz, fun d hd ↦ hz_rel d (hVz hd),
      (unitBasisMap_rel_of_con hV).mpr (hvy.mono le_rfl hyV)⟩

/-- Unit morphism `\eta_A : A ⟶ FFF_inf(DDD(A))` in `INF`. -/
noncomputable def etaApp (A : INF.{u}) : A ⟶ FFF_inf.obj (DDD.obj A) :=
  unitBasisMap A.obj (domainBasis (GlobalState A.obj))
    (@isDomainBasis_domainBasis (GlobalState A.obj) _ (DDD.obj A).property)

/-- Counit/inverse morphism `\eta_A⁻¹ : FFF_inf(DDD(A)) ⟶ A` in `INF`. -/
noncomputable def etaInv (A : INF.{u}) : FFF_inf.obj (DDD.obj A) ⟶ A :=
  counitBasisMap A.obj (domainBasis (GlobalState A.obj))
    (@isDomainBasis_domainBasis (GlobalState A.obj) _ (DDD.obj A).property)

theorem etaApp_def (A : INF.{u}) :
    etaApp A = unitBasisMap A.obj (domainBasis (GlobalState A.obj))
      (@isDomainBasis_domainBasis (GlobalState A.obj) _ (DDD.obj A).property) := by
  unfold etaApp; rfl

theorem etaInv_def (A : INF.{u}) :
    etaInv A = counitBasisMap A.obj (domainBasis (GlobalState A.obj))
      (@isDomainBasis_domainBasis (GlobalState A.obj) _ (DDD.obj A).property) := by
  unfold etaInv; rfl

@[simp, grind =]
theorem etaApp_rel_iff {A : INF.{u}} {i : A.obj.carrier} {X : Finset A.obj.carrier}
    {u : domainBasis (GlobalState A.obj)} :
    (etaApp A).rel i X u ↔
      ∃ hX : X ∈ A.obj.con i, Order.WayBelow u.1 (GlobalState.canonicalState A.obj i X hX) := by
  rw [etaApp_def, unitBasisMap_rel_iff]

@[simp, grind =]
theorem etaInv_rel_iff {A : INF.{u}} {u : domainBasis (GlobalState A.obj)}
    {XF : Finset (domainBasis (GlobalState A.obj))} {a : A.obj.carrier} :
    (etaInv A).rel u XF a ↔ XF ∈ (FFF_obj (DDD.obj A)).con u ∧
      ∃ v : domainBasis (GlobalState A.obj),
        (Order.WayBelow v.1 u.1 ∨ ∃ w ∈ XF, Order.WayBelow v.1 w.1) ∧ a ∈ v.1 := by
  rw [etaInv_def]; exact counitBasisMap_rel_iff

theorem etaApp_comp_etaInv (A : INF.{u}) : etaApp A ≫ etaInv A = 𝟙 A :=
  lem_IF_3 A.obj _ _

theorem etaInv_comp_etaApp (A : INF.{u}) : etaInv A ≫ etaApp A = 𝟙 (FFF_inf.obj (DDD.obj A)) :=
  lem_IF_4 A.obj _ _

/-! ### Naturality of `\eta` -/

/-- Lemma `lem-etanat-1`: characterization of `\FFF(\DDD(H))` for arbitrary domain bases
`B` and `B'` of `GlobalState A.obj` and `GlobalState A'.obj`. -/
theorem lem_etanat_1 {A A' : INF.{u}} (H : A ⟶ A')
    {B : Set (GlobalState A.obj)} {B' : Set (GlobalState A'.obj)}
    (hB : Order.IsDomainBasis B) (hB' : Order.IsDomainBasis B')
    {u : B} {XF : Finset B} (hXF : XF ∈ (frameOfDomain (GlobalState A.obj) B hB).con u)
    {v : B'} :
    (appMapOfScottContinuous hB hB' (DDD.map H).hom.hom).rel u XF v ↔
      ∃ w : B, (w = u ∨ w ∈ XF) ∧
        ∃ j : A.obj.carrier, ∃ Z : Finset A.obj.carrier,
        ∃ k : A'.obj.carrier, ∃ V : Finset A'.obj.carrier,
          j ∈ w.1 ∧ (Z : Set A.obj.carrier) ⊆ w.1 ∧ Z ∈ A.obj.con j ∧ V ∈ A'.obj.con k ∧
            H.rel j Z k ∧ (∀ d ∈ V, H.rel j Z d) ∧
            A'.obj.entailsSet k V (v.1 : Set A'.obj.carrier) := by
  classical
  change (appMapOfScottContinuous hB hB' ⟨mapStateOfAppMap H, lem_apmapst H⟩).rel u XF v ↔ _
  rw [appMapOfScottContinuous_rel_iff]
  constructor
  · rintro ⟨_, hrel⟩
    obtain ⟨w, hwu, hvw⟩ : ∃ w : B, (w = u ∨ w ∈ XF) ∧
        Order.WayBelow v.1 (mapStateOfAppMap H w.1) :=
      hrel.elim (fun h ↦ ⟨u, Or.inl rfl, h⟩) fun ⟨w, hwXF, h⟩ ↦ ⟨w, Or.inr hwXF, h⟩
    obtain ⟨k, V, hV, hk, hVk, hVv⟩ := GlobalState.pn_app.mp hvw
    have hmem : ∀ a ∈ insert k V, ∃ i ∈ w.1, ∃ U : Finset A.obj.carrier,
        (U : Set A.obj.carrier) ⊆ w.1 ∧ U ∈ A.obj.con i ∧ H.rel i U a := fun a ha ↦
      Finset.mem_insert.mp ha |>.elim (fun h ↦ h ▸ mem_mapStateOfAppMap_iff.mp hk)
        fun h ↦ mem_mapStateOfAppMap_iff.mp (hVk h)
    choose idx hidx U hUw hUcon hUa using fun a (ha : a ∈ insert k V) ↦ hmem a ha
    let K : Finset A.obj.carrier := (insert k V).attach.image fun a ↦ idx a.1 a.2
    let Uall : Finset A.obj.carrier := (insert k V).attach.biUnion fun a ↦ U a.1 a.2
    have hKUw : ((K ∪ Uall : Finset A.obj.carrier) : Set A.obj.carrier) ⊆ w.1 := fun z hz ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzK | hzU
      · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hzK; exact hidx a ha
      · obtain ⟨⟨a, ha⟩, _, hza⟩ := Finset.mem_biUnion.mp hzU; exact hUw a ha hza
    obtain ⟨j, hjw, Z, hZw, hZcon, hZKU⟩ :=
      pn_stsing.mp ⟨w.1.isGlobalState.1, w.1.isGlobalState.2.2⟩ (K ∪ Uall) hKUw
    have hHZ : ∀ a ∈ insert k V, H.rel j Z a := fun a ha ↦ lem_amstrong3 H hZcon (hUcon a ha)
      (hZKU _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)))
      (fun z hz ↦ hZKU z (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, hz⟩))) (hUa a ha)
    exact ⟨w, hwu, j, Z, k, V, hjw, hZw, hZcon, hV,
      hHZ k (Finset.mem_insert_self k V), fun d hd ↦ hHZ d (Finset.mem_insert_of_mem hd), hVv⟩
  · rintro ⟨w, hwu, j, Z, k, V, hjw, hZw, hZcon, hV, hHk, hHV, hVv⟩
    have hvw : Order.WayBelow v.1 (mapStateOfAppMap H w.1) := GlobalState.pn_app.mpr
      ⟨k, V, hV, mem_mapStateOfAppMap_iff.mpr ⟨j, hjw, Z, hZw, hZcon, hHk⟩,
        fun d hd ↦ mem_mapStateOfAppMap_iff.mpr ⟨j, hjw, Z, hZw, hZcon, hHV d hd⟩, hVv⟩
    exact ⟨hXF, hwu.elim (fun h ↦ h ▸ Or.inl hvw) fun h ↦ Or.inr ⟨w, h, hvw⟩⟩

private theorem unitBasisMap_comp_appMapOfScottContinuous {A A' : INF.{u}} (H : A ⟶ A')
    {B : Set (GlobalState A.obj)} {B' : Set (GlobalState A'.obj)}
    (hB : Order.IsDomainBasis B) (hB' : Order.IsDomainBasis B') :
    (unitBasisMap A.obj B hB).comp (appMapOfScottContinuous hB hB' (DDD.map H).hom.hom) =
      H.comp (unitBasisMap A'.obj B' hB') := by
  classical
  apply ApproximableMap.ext_rel
  intro i X v
  simp only [ApproximableMap.comp_rel_iff]
  constructor
  · rintro ⟨u, XF, hXF, hSu, hSXF, hFv⟩
    obtain ⟨hX, huX⟩ := unitBasisMap_rel_iff.mp hSu
    obtain ⟨w, hwu, j, Z, k, V, hjw, hZw, hZcon, hV, hHk, hHV, hVv⟩ :=
      (lem_etanat_1 H hB hB' hXF).mp hFv
    have hwX : w.1 ≤ GlobalState.canonicalState A.obj i X hX :=
      hwu.elim (fun h ↦ h ▸ huX.le_of_preorder) fun h ↦
        (unitBasisMap_rel_iff.mp (hSXF w h)).2.le_of_preorder
    have hHF : H.relFin i X (insert k V) := fun d hd ↦ Finset.mem_insert.mp hd |>.elim
      (fun h ↦ h ▸ lem_amstrong3 H hX hZcon (hwX hjw) (fun z hz ↦ hwX (hZw hz)) hHk)
      (fun h ↦ lem_amstrong3 H hX hZcon (hwX hjw) (fun z hz ↦ hwX (hZw hz)) (hHV d h))
    obtain ⟨e, Y, hY, hHe, hHY, hYsub⟩ := (pn_amint H).2 hX hHF
    have hvY : Order.WayBelow v.1 (GlobalState.canonicalState A'.obj e Y hY) :=
      (canonicalState_wayBelow_of_subset hV (hYsub k (Finset.mem_insert_self k V))
        (fun d hd ↦ hYsub d (Finset.mem_insert_of_mem hd))).mono hVv le_rfl
    exact ⟨e, Y, hY, hHe, hHY, (unitBasisMap_rel_of_con hY).mpr hvY⟩
  · rintro ⟨k, V, hV, hHk, hHV, hSv⟩
    have hX : X ∈ A.obj.con i := H.rel_con hHk
    have hVv : A'.obj.entailsSet k V (v.1 : Set A'.obj.carrier) :=
      ((unitBasisMap_rel_of_con hV).mp hSv).le_of_preorder
    have hHF : H.relFin i X (insert k V) := fun d hd ↦
      Finset.mem_insert.mp hd |>.elim (fun h ↦ h ▸ hHk) (hHV d)
    obtain ⟨c, U, hU, hXc, hXU, hUF⟩ := (pn_amint H).1 hX hHF
    have hX_cU : ∀ b ∈ insert c U, A.obj.entails i X b := fun b hb ↦
      Finset.mem_insert.mp hb |>.elim (fun h ↦ h ▸ hXc) (hXU b)
    obtain ⟨j, Z, hZ, hXj, hXZ, hZcU⟩ := A.obj.interpolation hX hX_cU
    have hZX : Order.WayBelow (GlobalState.canonicalState A.obj j Z hZ)
        (GlobalState.canonicalState A.obj i X hX) :=
      canonicalState_wayBelow_of_subset hZ hXj hXZ
    choose y_a hyB hyZ ha_mem using fun a (ha : a ∈ insert c U) ↦
      (mem_iff_exists_basis_wayBelow hB).mp
        ((GlobalState.mem_canonicalState_iff hZ).mpr (hZcU a ha))
    let M : Finset (GlobalState A.obj) := (insert c U).attach.image fun a ↦ y_a a.1 a.2
    obtain ⟨w, hwB, hMw, hwZ⟩ := hB.exists_between_finset (M := M) fun m hm ↦ by
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hm; exact hyZ a ha
    have hsub_w : ∀ a ∈ insert c U, a ∈ w := fun a ha ↦
      (hMw _ (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)).le_of_preorder
        (ha_mem a ha)
    let wB : B := ⟨w, hwB⟩
    have hwX : Order.WayBelow wB.1 (GlobalState.canonicalState A.obj i X hX) := hwZ.trans hZX
    have hF_rel : (appMapOfScottContinuous hB hB' (DDD.map H).hom.hom).rel wB {wB} v :=
      (lem_etanat_1 H hB hB' (Or.inl rfl)).mpr
        ⟨wB, Or.inl rfl, c, U, k, V, hsub_w c (Finset.mem_insert_self c U),
          fun z hz ↦ hsub_w z (Finset.mem_insert_of_mem hz), hU, hV,
          hUF k (Finset.mem_insert_self k V), fun d hd ↦ hUF d (Finset.mem_insert_of_mem hd), hVv⟩
    exact ⟨wB, {wB}, Or.inl rfl, (unitBasisMap_rel_of_con hX).mpr hwX,
      fun d hd ↦ Finset.mem_singleton.mp hd ▸ (unitBasisMap_rel_of_con hX).mpr hwX, hF_rel⟩

/-- Lemma `lem-etanat-2`: naturality of `\eta` on `INF` morphisms. -/
theorem lem_etanat_2 {A B : INF.{u}} (H : A ⟶ B) :
    (etaApp A).comp (FFF_inf.map (DDD.map H)) = H.comp (etaApp B) :=
  unitBasisMap_comp_appMapOfScottContinuous H _ _

/-- Proposition `pn-etaiso`: `\eta : \ID_{\INF} \cong \FFF \circ \DDD` is a natural
isomorphism. -/
noncomputable def etaNatIso : 𝟭 INF.{u} ≅ DDD ⋙ FFF_inf :=
  NatIso.ofComponents
    (fun A ↦ InfoFrameCat.isoMk (etaApp A) (etaInv A)
      (etaApp_comp_etaInv A) (etaInv_comp_etaApp A))
    fun H ↦ (lem_etanat_2 H).symm

/-- Proposition `pn-etaiso` (existence formulation). -/
theorem pn_etaiso : Nonempty (𝟭 INF.{u} ≅ DDD ⋙ FFF_inf) :=
  ⟨etaNatIso⟩

/-! ### Order Isomorphism `D ≃o |F(D)|` and Naturality of `\tau`
(`\label{lem-stdir}`--`\label{pn-tauiso}`) -/

/-- Lemma `lem-stdir`: for every global state `x` of `frameOfDomain D B hB`, the image of `x`
in `D` is a nonempty directed subset. -/
theorem lem_stdir {D : Type u} [Preorder D] {B : Set D} {hB : Order.IsDomainBasis B}
    (x : GlobalState (frameOfDomain D B hB)) :
    IsDirectedSubset (Subtype.val '' ((x : Set (frameOfDomain D B hB).carrier) : Set B)) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := x.nonempty
    exact ⟨a.1, a, ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    let a' : (frameOfDomain D B hB).carrier := a
    let b' : (frameOfDomain D B hB).carrier := b
    let F : Finset (frameOfDomain D B hB).carrier := {a', b'}
    obtain ⟨i, hix, hcon⟩ := x.isGlobalState.1 F (by
      intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
      · exact ha
      · rw [Finset.mem_singleton.mp hz']; exact hb)
    have hle : ∀ c ∈ F, c.1 ≤ i.1 := by
      intro c hc
      rcases hcon with h | h
      · rw [h] at hc; rw [Finset.mem_singleton.mp hc]
      · exact (h c hc).le_of_preorder
    exact ⟨i.1, ⟨i, hix, rfl⟩,
      hle a' (Finset.mem_insert_self a' {b'}),
      hle b' (Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))⟩

/-- The map `\sp_D : GlobalState (frameOfDomain D B hB) → D`, taking directed suprema. -/
noncomputable def spMap (D : Type u) [Preorder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B)
    (x : GlobalState (frameOfDomain D B hB)) : D :=
  Order.directedSup (Subtype.val '' ((x : Set (frameOfDomain D B hB).carrier) : Set B))
    (lem_stdir x).1 (lem_stdir x).2

theorem spMap_def (D : Type u) [Preorder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B)
    (x : GlobalState (frameOfDomain D B hB)) :
    spMap D B hB x =
      Order.directedSup (Subtype.val '' ((x : Set (frameOfDomain D B hB).carrier) : Set B))
        (lem_stdir x).1 (lem_stdir x).2 := by
  unfold spMap; rfl

theorem isLUB_spMap {D : Type u} [Preorder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B)
    (x : GlobalState (frameOfDomain D B hB)) :
    IsLUB (Subtype.val '' ((x : Set (frameOfDomain D B hB).carrier) : Set B)) (spMap D B hB x) := by
  rw [spMap_def]
  exact Order.isLUB_directedSup _ _

/-- Scott continuity of `\sp_D : GlobalState (frameOfDomain D B hB) → D`. -/
theorem spMap_scottContinuous (D : Type u) [Preorder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B) :
    ScottContinuous (spMap D B hB) := by
  intro S hSne hSdir u hSlub
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨x, hxS, rfl⟩
    refine (isLUB_spMap B hB x).2 ?_
    rintro _ ⟨a, hax, rfl⟩
    exact (isLUB_spMap B hB u).1 ⟨a, hSlub.1 hxS hax, rfl⟩
  · refine (isLUB_spMap B hB u).2 ?_
    rintro _ ⟨a, hau, rfl⟩
    have hu : u = GlobalState.directedUnion S hSne hSdir :=
      hSlub.unique (GlobalState.isLUB_directedUnion S hSne hSdir)
    have hau₀ : (a : (frameOfDomain D B hB).carrier) ∈ u := hau
    obtain ⟨x, hxS, hax⟩ := GlobalState.mem_directedUnion_iff.mp (hu ▸ hau₀)
    exact ((isLUB_spMap B hB x).1 ⟨a, hax, rfl⟩).trans (hb ⟨x, hxS, rfl⟩)

/-- Lemma `lem-domst`: for `x : D`, `{a : B | a.1 ≪ x}` is a global state of
`frameOfDomain D B hB`. -/
theorem lem_domst (D : Type u) [Preorder D] (B : Set D) (hB : Order.IsDomainBasis B) (x : D) :
    IsGlobalState (frameOfDomain D B hB) {a : B | Order.WayBelow a.1 x} := by
  classical
  refine ⟨fun F hF ↦ ?_, fun i hi X hX a _ ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hFx : ∀ y ∈ F.image Subtype.val, Order.WayBelow y x := by
      intro y hy
      obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp hy
      exact hF haF
    obtain ⟨i, hiB, hFi, hix⟩ := hB.exists_between_finset hFx
    exact ⟨⟨i, hiB⟩, hix, Or.inr fun a haF ↦ hFi a.1 (Finset.mem_image_of_mem _ haF)⟩
  · obtain ⟨_, hai | ⟨b, hbX, hab⟩⟩ := ha
    · exact hai.trans hi
    · exact hab.trans (hX hbX)
  · obtain ⟨i, hiB, hai, hix⟩ :=
      hB.exists_between_finset (M := {a.1}) fun y hy ↦ by
        rw [Finset.mem_singleton.mp hy]; exact ha
    let iB : B := ⟨i, hiB⟩
    refine ⟨iB, hix, {iB}, fun z hz ↦ ?_, Or.inl rfl,
      ⟨Or.inl rfl, Or.inl (hai a.1 (Finset.mem_singleton_self a.1))⟩⟩
    rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hz)]
    exact hix

/-- The map `\st_D : D → GlobalState (frameOfDomain D B hB)` sending `x` to `{a ∈ B | a ≪ x}`. -/
def stMap (D : Type u) [Preorder D] (B : Set D) (hB : Order.IsDomainBasis B) (x : D) :
    GlobalState (frameOfDomain D B hB) where
  carrier := {a : B | Order.WayBelow a.1 x}
  isGlobalState := lem_domst D B hB x

theorem stMap_def (D : Type u) [Preorder D] (B : Set D) (hB : Order.IsDomainBasis B) (x : D) :
    ((stMap D B hB x : Set (frameOfDomain D B hB).carrier) : Set B) =
      {a : B | Order.WayBelow a.1 x} := by
  unfold stMap; rfl

@[simp, grind =]
theorem mem_stMap_iff {D : Type u} [Preorder D] {B : Set D} {hB : Order.IsDomainBasis B}
    {x : D} {a : B} :
    a ∈ stMap D B hB x ↔ Order.WayBelow a.1 x := by
  change a ∈ ((stMap D B hB x : Set (frameOfDomain D B hB).carrier) : Set B) ↔ _
  rw [stMap_def]; rfl

/-- Scott continuity of `\st_D : D → GlobalState (frameOfDomain D B hB)`. -/
theorem stMap_scottContinuous (D : Type u) [Preorder D] (B : Set D) (hB : Order.IsDomainBasis B) :
    ScottContinuous (stMap D B hB) := by
  intro S hSne hSdir u hSlub
  refine ⟨?_, fun y hy a ha ↦ ?_⟩
  · rintro _ ⟨d, hdS, rfl⟩ a ha
    let a' : B := a
    change a' ∈ stMap D B hB u
    exact mem_stMap_iff.mpr ((mem_stMap_iff.mp ha).mono le_rfl (hSlub.1 hdS))
  · have : Order.IsContinuousPreorder D := hB.isContinuousPreorder
    let a' : B := a
    obtain ⟨c, hac, hcu⟩ := (mem_stMap_iff.mp ha).exists_between
    obtain ⟨d, hdS, hcd⟩ := (Order.wayBelow_iff.mp hcu) u hSne hSdir hSlub le_rfl
    exact hy ⟨d, hdS, rfl⟩ (mem_stMap_iff.mpr (hac.mono le_rfl hcd))

theorem spMap_stMap (D : Type u) [PartialOrder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B) (x : D) :
    spMap D B hB (stMap D B hB x) = x := by
  have himg : Subtype.val ''
      (((stMap D B hB x : GlobalState (frameOfDomain D B hB)) :
        Set (frameOfDomain D B hB).carrier) : Set B) =
      B ∩ {a : D | Order.WayBelow a x} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hbx, rfl⟩
      exact ⟨b.2, mem_stMap_iff.mp hbx⟩
    · rintro ⟨haB, hax⟩
      exact ⟨⟨a, haB⟩, mem_stMap_iff.mpr hax, rfl⟩
  have hlub := isLUB_spMap B hB (stMap D B hB x)
  rw [himg] at hlub
  exact hlub.unique (hB x).2.2

theorem stMap_spMap (D : Type u) [PartialOrder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B) (y : GlobalState (frameOfDomain D B hB)) :
    stMap D B hB (spMap D B hB y) = y := by
  apply SetLike.ext
  intro a
  let a' : B := a
  change a' ∈ stMap D B hB (spMap D B hB y) ↔ a' ∈ y
  rw [mem_stMap_iff]
  constructor
  · intro ha
    have : Order.IsContinuousPreorder D := hB.isContinuousPreorder
    obtain ⟨c, hac, hc_sp⟩ := ha.exists_between
    obtain ⟨_, ⟨b, hby, rfl⟩, hcb⟩ := (Order.wayBelow_iff.mp hc_sp) (spMap D B hB y)
      (lem_stdir y).1 (lem_stdir y).2 (isLUB_spMap B hB y) le_rfl
    have hab : Order.WayBelow a'.1 b.1 := hac.mono le_rfl hcb
    exact y.isGlobalState.2.1 b hby {b} (fun z hz ↦ by
        rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hz)]; exact hby)
      a' (Or.inl rfl) ⟨Or.inl rfl, Or.inl hab⟩
  · intro ha
    obtain ⟨i, hiy, X, hXy, hXcon, hXa⟩ := y.isGlobalState.2.2 a' ha
    obtain ⟨_, hai | ⟨b, hbX, hab⟩⟩ := hXa
    · exact hai.mono le_rfl ((isLUB_spMap B hB y).1 ⟨i, hiy, rfl⟩)
    · exact hab.mono le_rfl ((isLUB_spMap B hB y).1 ⟨b, hXy hbX, rfl⟩)

/-- Lemma `lem-invstsp`: `\sp_D` and `\st_D` are two-sided inverses. -/
theorem lem_invstsp (D : Type u) [PartialOrder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B) :
    (∀ x : D, spMap D B hB (stMap D B hB x) = x) ∧
      (∀ y : GlobalState (frameOfDomain D B hB), stMap D B hB (spMap D B hB y) = y) :=
  ⟨spMap_stMap D B hB, stMap_spMap D B hB⟩

/-- Order isomorphism `D ≃o GlobalState (frameOfDomain D B hB)` witnessed by `stMap` and
`spMap`. -/
noncomputable def domainFrameOrderIso (D : Type u) [PartialOrder D] [Order.IsDirectedComplete D]
    (B : Set D) (hB : Order.IsDomainBasis B) :
    D ≃o GlobalState (frameOfDomain D B hB) where
  toFun := stMap D B hB
  invFun := spMap D B hB
  left_inv := spMap_stMap D B hB
  right_inv := stMap_spMap D B hB
  map_rel_iff' := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ (stMap_scottContinuous D B hB).monotone h⟩
    calc x = spMap D B hB (stMap D B hB x) := (spMap_stMap D B hB x).symm
      _ ≤ spMap D B hB (stMap D B hB y) := (spMap_scottContinuous D B hB).monotone h
      _ = y := spMap_stMap D B hB y

/-- Explicit membership characterization of `\DDD(\FFF(f))(\st_D(x))`. -/
theorem mem_mapStateOfAppMap_stMap_iff {D D' : Type u} [Preorder D] [Preorder D']
    {B : Set D} {B' : Set D'} (hB : Order.IsDomainBasis B) (hB' : Order.IsDomainBasis B')
    (f : Order.ScottContinuousHom D D') (x : D) (a : B') :
    a ∈ mapStateOfAppMap (appMapOfScottContinuous hB hB' f) (stMap D B hB x) ↔
      ∃ i : B, Order.WayBelow i.1 x ∧ Order.WayBelow a.1 (f i.1) := by
  let a₀ : (frameOfDomain D' B' hB').carrier := a
  change a₀ ∈ mapStateOfAppMap (appMapOfScottContinuous hB hB' f) (stMap D B hB x) ↔ _
  rw [mem_mapStateOfAppMap_iff]
  constructor
  · rintro ⟨i, hi, X, hXsub, _, hrel⟩
    let i' : B := i
    obtain ⟨_, hafi | ⟨c, hcX, hafc⟩⟩ := appMapOfScottContinuous_rel_iff.mp hrel
    · exact ⟨i', mem_stMap_iff.mp hi, hafi⟩
    · exact ⟨c, mem_stMap_iff.mp (hXsub hcX), hafc⟩
  · rintro ⟨i, hix, hafi⟩
    exact ⟨i, mem_stMap_iff.mpr hix, {i}, (fun z hz ↦ by
        rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hz)]; exact mem_stMap_iff.mpr hix),
      Or.inl rfl, appMapOfScottContinuous_rel_iff.mpr ⟨Or.inl rfl, Or.inl hafi⟩⟩

/-- Lemma `lem-tau-1`: `\DDD(\FFF(f))(\st_D(x)) = \st_{D'}(f(x))` for arbitrary domain bases
`B` and `B'`. -/
theorem lem_tau_1 {D D' : Type u} [Preorder D] [Preorder D']
    {B : Set D} {B' : Set D'} (hB : Order.IsDomainBasis B) (hB' : Order.IsDomainBasis B')
    (f : Order.ScottContinuousHom D D') (x : D) :
    mapStateOfAppMap (appMapOfScottContinuous hB hB' f) (stMap D B hB x) =
      stMap D' B' hB' (f x) := by
  apply SetLike.ext
  intro a
  let a' : B' := a
  change a' ∈ mapStateOfAppMap (appMapOfScottContinuous hB hB' f) (stMap D B hB x) ↔
    a' ∈ stMap D' B' hB' (f x)
  rw [mem_mapStateOfAppMap_stMap_iff hB hB' f x a', mem_stMap_iff]
  constructor
  · rintro ⟨i, hix, hafi⟩
    exact hafi.mono le_rfl (f.monotone hix.le_of_preorder)
  · intro hafx
    have : Order.IsContinuousPreorder D' := hB'.isContinuousPreorder
    obtain ⟨y, hay, hyfx⟩ := hafx.exists_between
    obtain ⟨hne, hdir, hlub⟩ := hB x
    have hfimg := f.scottContinuous hne hdir hlub
    have hfdir : DirectedOn (· ≤ ·) (f '' (B ∩ {u : D | Order.WayBelow u x})) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, huw, hvw⟩ := hdir u hu v hv
      exact ⟨f w, ⟨w, hw, rfl⟩, f.monotone huw, f.monotone hvw⟩
    obtain ⟨_, ⟨i, ⟨hiB, hix⟩, rfl⟩, hyfi⟩ :=
      (Order.wayBelow_iff.mp hyfx) (f x) (hne.image f) hfdir hfimg le_rfl
    exact ⟨⟨i, hiB⟩, hix, hay.mono le_rfl hyfi⟩

/-- Unit morphism `\tau_D : D ⟶ DDD(FFF_inf(D))` in `DOM`. -/
noncomputable def tauApp (D : DOM.{u}) : D ⟶ DDD.obj (FFF_inf.obj D) :=
  Order.DomainCat.ofHom ⟨stMap D.obj (domainBasis D.obj)
    (@isDomainBasis_domainBasis D.obj _ D.property),
    stMap_scottContinuous D.obj (domainBasis D.obj)
      (@isDomainBasis_domainBasis D.obj _ D.property)⟩

/-- Counit/inverse morphism `\tau_D⁻¹ : DDD(FFF_inf(D)) ⟶ D` in `DOM`. -/
noncomputable def tauInv (D : DOM.{u}) : DDD.obj (FFF_inf.obj D) ⟶ D :=
  Order.DomainCat.ofHom ⟨spMap D.obj (domainBasis D.obj)
    (@isDomainBasis_domainBasis D.obj _ D.property),
    spMap_scottContinuous D.obj (domainBasis D.obj)
      (@isDomainBasis_domainBasis D.obj _ D.property)⟩

theorem tauApp_apply (D : DOM.{u}) (x : D.obj) :
    (tauApp D).hom x = stMap D.obj (domainBasis D.obj)
      (@isDomainBasis_domainBasis D.obj _ D.property) x := by
  unfold tauApp; rfl

theorem tauInv_apply (D : DOM.{u}) (y : (DDD.obj (FFF_inf.obj D)).obj) :
    (tauInv D).hom y = spMap D.obj (domainBasis D.obj)
      (@isDomainBasis_domainBasis D.obj _ D.property) y := by
  unfold tauInv; rfl

/-- Lemma `lem-tau-2`: naturality of `\tau` on `DOM` morphisms. -/
theorem lem_tau_2 {D D' : DOM.{u}} (f : D ⟶ D') :
    tauApp D ≫ DDD.map (FFF_inf.map f) = f ≫ tauApp D' := by
  apply Order.DomainCat.hom_ext
  intro x
  exact lem_tau_1 (@isDomainBasis_domainBasis D.obj _ D.property)
    (@isDomainBasis_domainBasis D'.obj _ D'.property) f.hom.hom x

/-- Proposition `pn-tauiso`: `\tau : \ID_{\DOM} \cong \DDD \circ \FFF` is a natural
isomorphism. -/
noncomputable def tauNatIso : 𝟭 DOM.{u} ≅ FFF_inf ⋙ DDD :=
  NatIso.ofComponents
    (fun D ↦ ⟨tauApp D, tauInv D,
      Order.DomainCat.hom_ext (spMap_stMap D.obj _ _),
      Order.DomainCat.hom_ext (stMap_spMap D.obj _ _)⟩)
    fun f ↦ (lem_tau_2 f).symm

/-- Proposition `pn-tauiso` (existence formulation). -/
theorem pn_tauiso : Nonempty (𝟭 DOM.{u} ≅ FFF_inf ⋙ DDD) :=
  ⟨tauNatIso⟩

/-! ### Equivalence of Categories -/

private theorem triangle_FFF_tau_eta (D : DOM.{u}) :
    FFF_inf.map (tauApp D) ≫ etaInv (FFF_inf.obj D) = 𝟙 (FFF_inf.obj D) := by
  apply InfoFrameCat.hom_ext
  intro i XF a
  change ((FFF_inf.map (tauApp D)).comp (etaInv (FFF_inf.obj D))).rel i XF a ↔
    (ApproximableMap.id (FFF_inf.obj D).obj).rel i XF a
  rw [ApproximableMap.comp_rel_iff, ApproximableMap.id_rel_iff]
  let i' : domainBasis D.obj := i
  let XF' : Finset (domainBasis D.obj) := XF
  let a' : domainBasis D.obj := a
  change _ ↔ (frameOfDomain D.obj (domainBasis D.obj)
    (@isDomainBasis_domainBasis D.obj _ D.property)).entails i' XF' a'
  rw [frameOfDomain_entails_iff]
  constructor
  · rintro ⟨u, UF, _, hFu, hFUF, hTa⟩
    obtain ⟨hXF, hu⟩ := appMapOfScottContinuous_rel_iff.mp hFu
    obtain ⟨_, v, hv, hav⟩ := etaInv_rel_iff.mp hTa
    have hvi : v.1 ≤ (tauApp D).hom i.1 ∨ ∃ c ∈ XF, v.1 ≤ (tauApp D).hom c.1 := by
      rcases hv with hvu | ⟨w, hwUF, hvw⟩
      · exact hu.elim (fun h ↦ Or.inl (hvu.le_of_preorder.trans h.le_of_preorder))
          fun ⟨c, hcX, h⟩ ↦ Or.inr ⟨c, hcX, hvu.le_of_preorder.trans h.le_of_preorder⟩
      · obtain ⟨_, hw⟩ := appMapOfScottContinuous_rel_iff.mp (hFUF w hwUF)
        exact hw.elim (fun h ↦ Or.inl (hvw.le_of_preorder.trans h.le_of_preorder))
          fun ⟨c, hcX, h⟩ ↦ Or.inr ⟨c, hcX, hvw.le_of_preorder.trans h.le_of_preorder⟩
    rw [tauApp_apply] at hvi
    refine ⟨hXF, hvi.elim (fun h ↦ Or.inl (mem_stMap_iff.mp (h hav)))
      fun ⟨c, hcX, h⟩ ↦ Or.inr ⟨c, hcX, mem_stMap_iff.mp (h hav)⟩⟩
  · rintro ⟨hXF, ha⟩
    have hz : ∃ z : D.obj, Order.WayBelow a.1 z ∧
        (z = i.1 ∨ ∃ c ∈ XF, z = c.1) := by
      rcases ha with hai | ⟨c, hcX, hac⟩
      · exact ⟨i.1, hai, Or.inl rfl⟩
      · exact ⟨c.1, hac, Or.inr ⟨c, hcX, rfl⟩⟩
    obtain ⟨z, haz, hzi⟩ := hz
    let hBD := @isDomainBasis_domainBasis D.obj _ D.property
    let hBst := @isDomainBasis_domainBasis (GlobalState (FFF_obj D)) _
      (DDD.obj (FFF_inf.obj D)).property
    have ha_st : a ∈ stMap D.obj (domainBasis D.obj) hBD z := mem_stMap_iff.mpr haz
    obtain ⟨v, hvB, hv_st, hav⟩ := (mem_iff_exists_basis_wayBelow hBst).mp ha_st
    obtain ⟨u, huB, hvu, hu_st⟩ := hBst.exists_between_finset (M := {v}) fun _ hm ↦
      Finset.mem_singleton.mp hm ▸ hv_st
    let uB : domainBasis (GlobalState (FFF_obj D)) := ⟨u, huB⟩
    have hFu : (FFF_inf.map (tauApp D)).rel i XF uB := by
      refine appMapOfScottContinuous_rel_iff.mpr ⟨hXF, ?_⟩
      rcases hzi with rfl | ⟨c, hcX, rfl⟩
      · exact Or.inl hu_st
      · exact Or.inr ⟨c, hcX, hu_st⟩
    have hTa : (etaInv (FFF_inf.obj D)).rel uB {uB} a :=
      etaInv_rel_iff.mpr ⟨Or.inl rfl, ⟨v, hvB⟩,
        Or.inl (hvu v (Finset.mem_singleton_self v)), hav⟩
    exact ⟨uB, {uB}, Or.inl rfl, hFu, fun d hd ↦ Finset.mem_singleton.mp hd ▸ hFu, hTa⟩

/-- Theorem `thm-eqIFDOM`: the categories `\DOM` and `\INF` are equivalent via `\FFF` and
`\DDD`. -/
noncomputable def thm_eqIFDOM : DOM.{u} ≌ INF.{u} where
  functor := FFF_inf
  inverse := DDD
  unitIso := tauNatIso
  counitIso := etaNatIso.symm
  functor_unitIso_comp := triangle_FFF_tau_eta

private noncomputable def domSubIso (P : ObjectProperty DOM.{u}) (D : P.FullSubcategory)
    (h : P (DDD.obj (FFF_inf.obj D.obj))) :
    D ≅ (⟨DDD.obj (FFF_inf.obj D.obj), h⟩ : P.FullSubcategory) :=
  ObjectProperty.isoMk P ⟨tauApp D.obj, tauInv D.obj,
    Order.DomainCat.hom_ext (spMap_stMap D.obj.obj _ _),
    Order.DomainCat.hom_ext (stMap_spMap D.obj.obj _ _)⟩

private noncomputable def etaSubIso (P : ObjectProperty INF.{u}) (A : P.FullSubcategory)
    (h : P (FFF_inf.obj (DDD.obj A.obj))) :
    (⟨FFF_inf.obj (DDD.obj A.obj), h⟩ : P.FullSubcategory) ≅ A :=
  fullSubcategoryIsoMk P (etaInv A.obj) (etaApp A.obj)
    (etaInv_comp_etaApp A.obj) (etaApp_comp_etaInv A.obj)

private noncomputable def etaTruthSubIso (P : ObjectProperty INFT.{u}) (A : P.FullSubcategory)
    (hT : ∃ t : (FFF_obj (DDD.obj A.obj.toINF)).carrier,
      (FFF_obj (DDD.obj A.obj.toINF)).IsTruthElement t)
    (h : P (TruthInfoFrameCat.of (FFF_obj (DDD.obj A.obj.toINF)) hT)) :
    (⟨TruthInfoFrameCat.of (FFF_obj (DDD.obj A.obj.toINF)) hT, h⟩ : P.FullSubcategory) ≅ A :=
  truthFullSubcategoryIsoMk P (etaInv A.obj.toINF) (etaApp A.obj.toINF)
    (etaInv_comp_etaApp A.obj.toINF) (etaApp_comp_etaInv A.obj.toINF)

/-- Corollary `cor-eqIFDOM` (1): equivalence `DOM ≌ sINF`. -/
noncomputable def equiv_DOM_sINF : DOM.{u} ≌ sINF.{u} where
  functor := FFF
  inverse := DDD_s
  unitIso := tauNatIso
  counitIso := NatIso.ofComponents (fun A ↦ etaSubIso _ A (FFF_strong (DDD_s.obj A)))
    fun H ↦ ObjectProperty.hom_ext _ (etaNatIso.symm.hom.naturality H.hom)
  functor_unitIso_comp D := ObjectProperty.hom_ext _ (triangle_FFF_tau_eta D)

/-- Corollary `cor-eqIFDOM` (2a): equivalence `DOMBot ≌ INFT`. -/
noncomputable def equiv_DOMBot_INFT : DOMBot.{u} ≌ INFT.{u} where
  functor := FFF_toINFT
  inverse := DDD_t
  unitIso := NatIso.ofComponents (fun D ↦ domSubIso _ D (DDD_truth (FFF_toINFT.obj D)))
    fun f ↦ ObjectProperty.hom_ext _ (lem_tau_2 f.hom).symm
  counitIso := NatIso.ofComponents
    (fun A ↦ TruthInfoFrameCat.isoMk (etaInv A.toINF) (etaApp A.toINF)
      (etaInv_comp_etaApp A.toINF) (etaApp_comp_etaInv A.toINF))
    fun H ↦ TruthInfoFrameCat.hom_ext
      (etaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H))
  functor_unitIso_comp D := TruthInfoFrameCat.hom_ext (triangle_FFF_tau_eta D.obj)

/-- Corollary `cor-eqIFDOM` (2b): equivalence `DOMBot ≌ sINFT`. -/
noncomputable def equiv_DOMBot_sINFT : DOMBot.{u} ≌ sINFT.{u} where
  functor := FFF_t
  inverse := DDD_st
  unitIso := NatIso.ofComponents (fun D ↦ domSubIso _ D (DDD_truth (FFF_t.obj D).obj))
    fun f ↦ ObjectProperty.hom_ext _ (lem_tau_2 f.hom).symm
  counitIso := NatIso.ofComponents
    (fun A ↦ etaTruthSubIso _ A (FFF_truth (DDD_st.obj A)) (FFF_strong (DDD_st.obj A).obj))
    fun H ↦ ObjectProperty.hom_ext _ (TruthInfoFrameCat.hom_ext
      (etaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H.hom)))
  functor_unitIso_comp D := ObjectProperty.hom_ext _
    (TruthInfoFrameCat.hom_ext (triangle_FFF_tau_eta D.obj))

/-- Corollary `cor-eqIFDOM` (3a): equivalence `aDOM ≌ aINF`. -/
noncomputable def equiv_aDOM_aINF : aDOM.{u} ≌ aINF.{u} where
  functor := algebraicInfoFrameProperty.lift (Order.algebraicDomainProperty.ι ⋙ FFF_inf)
    fun D ↦ (FFF_alg_strong D).1
  inverse := DDD_a
  unitIso := NatIso.ofComponents
    (fun D ↦ domSubIso _ D (DDD_alg ⟨FFF_inf.obj D.obj, (FFF_alg_strong D).1⟩))
    fun f ↦ ObjectProperty.hom_ext _ (lem_tau_2 f.hom).symm
  counitIso := NatIso.ofComponents (fun A ↦ etaSubIso _ A (FFF_alg_strong (DDD_a.obj A)).1)
    fun H ↦ ObjectProperty.hom_ext _ (etaNatIso.symm.hom.naturality H.hom)
  functor_unitIso_comp D := ObjectProperty.hom_ext _ (triangle_FFF_tau_eta D.obj)

/-- Corollary `cor-eqIFDOM` (3b): equivalence `aDOM ≌ asINF`. -/
noncomputable def equiv_aDOM_asINF : aDOM.{u} ≌ asINF.{u} where
  functor := FFF_a
  inverse := DDD_as
  unitIso := NatIso.ofComponents (fun D ↦ domSubIso _ D (thm_infdom_AL (FFF_a.obj D).property.1))
    fun f ↦ ObjectProperty.hom_ext _ (lem_tau_2 f.hom).symm
  counitIso := NatIso.ofComponents (fun A ↦ etaSubIso _ A (FFF_alg_strong (DDD_as.obj A)))
    fun H ↦ ObjectProperty.hom_ext _ (etaNatIso.symm.hom.naturality H.hom)
  functor_unitIso_comp D := ObjectProperty.hom_ext _ (triangle_FFF_tau_eta D.obj)

/-- Corollary `cor-eqIFDOM` (4a): equivalence `aDOMBot ≌ aINFT`. -/
noncomputable def equiv_aDOMBot_aINFT : aDOMBot.{u} ≌ aINFT.{u} where
  functor := algebraicTruthInfoFrameProperty.lift
    (({ obj := fun D ↦ ⟨D.obj, D.property.2⟩, map := fun f ↦ ObjectProperty.homMk f.hom,
        map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } :
        aDOMBot.{u} ⥤ DOMBot.{u}) ⋙ FFF_toINFT)
    fun D ↦ (FFF_alg_strong ⟨D.obj, D.property.1⟩).1
  inverse := DDD_at
  unitIso := NatIso.ofComponents
    (fun D ↦ domSubIso _ D
      (DDD_alg_truth ⟨FFF_toINFT.obj ⟨D.obj, D.property.2⟩,
        (FFF_alg_strong ⟨D.obj, D.property.1⟩).1⟩))
    fun f ↦ ObjectProperty.hom_ext _ (lem_tau_2 f.hom).symm
  counitIso := NatIso.ofComponents
    (fun A ↦ etaTruthSubIso _ A (FFF_truth ⟨(DDD_at.obj A).obj, (DDD_at.obj A).property.2⟩)
      (FFF_alg_strong ⟨(DDD_at.obj A).obj, (DDD_at.obj A).property.1⟩).1)
    fun H ↦ ObjectProperty.hom_ext _ (TruthInfoFrameCat.hom_ext
      (etaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H.hom)))
  functor_unitIso_comp D := ObjectProperty.hom_ext _
    (TruthInfoFrameCat.hom_ext (triangle_FFF_tau_eta D.obj))

/-- Corollary `cor-eqIFDOM` (4b): equivalence `aDOMBot ≌ asINFT`. -/
noncomputable def equiv_aDOMBot_asINFT : aDOMBot.{u} ≌ asINFT.{u} where
  functor := FFF_at
  inverse := DDD_ast
  unitIso := NatIso.ofComponents
    (fun D ↦ domSubIso _ D ⟨thm_infdom_AL (FFF_at.obj D).property.1,
      DDD_truth (FFF_at.obj D).obj⟩)
    fun f ↦ ObjectProperty.hom_ext _ (lem_tau_2 f.hom).symm
  counitIso := NatIso.ofComponents
    (fun A ↦ etaTruthSubIso _ A (FFF_truth ⟨(DDD_ast.obj A).obj, (DDD_ast.obj A).property.2⟩)
      (FFF_alg_strong ⟨(DDD_ast.obj A).obj, (DDD_ast.obj A).property.1⟩))
    fun H ↦ ObjectProperty.hom_ext _ (TruthInfoFrameCat.hom_ext
      (etaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H.hom)))
  functor_unitIso_comp D := ObjectProperty.hom_ext _
    (TruthInfoFrameCat.hom_ext (triangle_FFF_tau_eta D.obj))

/-- Corollary `cor-eqIFDOM`: summary of all seven restricted equivalences between subcategories
of `\DOM` and `\INF`. -/
theorem cor_eqIFDOM :
    Nonempty (DOM.{u} ≌ sINF.{u}) ∧
      Nonempty (DOMBot.{u} ≌ INFT.{u}) ∧
      Nonempty (DOMBot.{u} ≌ sINFT.{u}) ∧
      Nonempty (aDOM.{u} ≌ aINF.{u}) ∧
      Nonempty (aDOM.{u} ≌ asINF.{u}) ∧
      Nonempty (aDOMBot.{u} ≌ aINFT.{u}) ∧
      Nonempty (aDOMBot.{u} ≌ asINFT.{u}) :=
  ⟨⟨equiv_DOM_sINF⟩, ⟨equiv_DOMBot_INFT⟩, ⟨equiv_DOMBot_sINFT⟩,
    ⟨equiv_aDOM_aINF⟩, ⟨equiv_aDOM_asINF⟩, ⟨equiv_aDOMBot_aINFT⟩, ⟨equiv_aDOMBot_asINFT⟩⟩

end Papers.arxiv_2502_20991
