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

public import Papers.arxiv_2502_20991.InfoFrames

/-!
# Domain and Information Frame Object Correspondences

This module formalizes Theorems `\label{thm-infdom}` and `\label{thm-dominf}` of Section 3
(`dom-ifr-rough-rev.tex:396--437`) in Dieter Spreen, *Domains, Information Frames, Rough Sets:
An Equivalence of Categories* (`arXiv:2502.20991v2`), together with the Case 1 counterexample
and sharp repair for the pointedness assumption in `\label{thm-infdom-L}`.

## Main declarations

- `Papers.arxiv_2502_20991.thm_infdom_basis`, `GlobalState.instIsContinuousPreorder`,
  `thm_infdom_AL`, `thm_infdom_T`: `\label{thm-infdom}` basis, continuity, algebraicity, and
  pointedness results for `GlobalState A`.
- `Papers.arxiv_2502_20991.thm_infdom_unpointed_L`, `thm_infdom_L_pointed`,
  `discreteBoolFrame`, `disproof_thm_infdom_L`, `nonvacuity_thm_infdom_L_pointed`: sharp repairs
  (unpointed and pointed with truth element), genuine two-token counterexample for
  `\label{thm-infdom-L}`, and nontrivial pointed L-domain non-vacuity witness.
- `Papers.arxiv_2502_20991.frameOfDomain`, `thm_dominf`: strong information frame
  `frameOfDomain D B hB` and its algebraic and truth-element specializations.

## Source correspondence

- `dom-ifr-rough-rev.tex`: lines 396--437 (Theorems `\label{thm-infdom}` and `\label{thm-dominf}`).

## Formalization notes

In `dom-ifr-rough-rev.tex:195--197`, L-domains are defined as *pointed* domains whose bounded
pairs admit least upper bounds in principal ideals, whereas Theorem `\label{thm-infdom}` item (1)
(`dom-ifr-rough-rev.tex:399--400`) omits a truth-element hypothesis when claiming
$\mathcal{D}(\mathbb{A})$ is an L-domain for conservative $\mathbb{A}$. We prove a counterexample
(`disproof_thm_infdom_L`) on `discreteBoolFrame`, prove the unpointed Gierz-et-al. L-domain
property (`thm_infdom_unpointed_L`), and prove the pointed L-domain property under an explicit
truth-element assumption (`thm_infdom_L_pointed`, with witness `nonvacuity_thm_infdom_L_pointed`).
-/

public section

universe u

namespace Papers.arxiv_2502_20991

open Set

/-! ### Theorem `thm-infdom` and L-Domain Statement Discrepancy Resolution -/

section FrameToDomain

/-- A canonical basis element `[X]_i` is always way below `z` whenever `i ∈ z` and `X ⊆ z`. -/
theorem canonicalState_wayBelow_of_subset {A : InfoFrame.{u}} {z : GlobalState A}
    {i : A.carrier} {X : Finset A.carrier} (hX : X ∈ A.con i)
    (hi : i ∈ z) (hsub : (X : Set A.carrier) ⊆ z) :
    Order.WayBelow (GlobalState.canonicalState A i X hX) z :=
  GlobalState.pn_app.mpr ⟨i, X, hX, hi, hsub, fun _ ha ↦ ha⟩

/-- Theorem `thm-infdom` (basis & continuity): `GlobalState A` is a continuous domain with basis
`canonicalBasis A`. -/
theorem thm_infdom_basis (A : InfoFrame.{u}) :
    Order.IsDomainBasis (GlobalState.canonicalBasis A) := by
  rw [Order.isDomainBasis_iff_exists_directed_subset]
  intro z
  obtain ⟨hne, hdir, _, hlub⟩ := GlobalState.lem_canba_2 z
  refine ⟨GlobalState.canonicalStatesBelow z, ?_, hne, hdir, hlub⟩
  rintro u ⟨i, X, hX, hi, hsub, rfl⟩
  exact ⟨⟨i, X, hX, rfl⟩, canonicalState_wayBelow_of_subset hX hi hsub⟩

/-- Continuous preorder instance on `GlobalState A` from `thm_infdom_basis`. -/
instance GlobalState.instIsContinuousPreorder (A : InfoFrame.{u}) :
    Order.IsContinuousPreorder (GlobalState A) :=
  (thm_infdom_basis A).isContinuousPreorder

/-- Theorem `thm-infdom` item (2): if `A` is algebraic, then
`GlobalState A` is an algebraic domain. -/
theorem thm_infdom_AL {A : InfoFrame.{u}} (hAlg : A.IsAlgebraic) :
    Order.IsAlgebraicPreorder (GlobalState A) := by
  rw [Order.isAlgebraicPreorder_iff_exists_isCompactElement_between]
  intro x y hxy
  obtain ⟨i, V, hV, hiy, hsub, hVx⟩ := GlobalState.pn_app.mp hxy
  have hcomp : IsCompactElement (GlobalState.canonicalState A i V hV) := by
    rw [← Order.wayBelow_self_iff_isCompactElement, GlobalState.pn_app]
    exact ⟨i, V, hV, (hAlg hV).1, fun b hb ↦ (hAlg hV).2 b (Finset.mem_coe.mp hb), fun _ ha ↦ ha⟩
  refine ⟨GlobalState.canonicalState A i V hV, hcomp, hVx, fun a ha ↦ ?_⟩
  exact y.isGlobalState.2.1 i hiy V hsub a hV ha

/-- Theorem `thm-infdom` item (3): if `A` has a truth element `t`, then
`GlobalState A` is pointed with least element `[∅]_t`. -/
theorem thm_infdom_T {A : InfoFrame.{u}} {t : A.carrier} (ht : A.IsTruthElement t) :
    IsBot (GlobalState.canonicalState A t ∅ (A.empty_mem_con t)) :=
  fun x ↦ GlobalState.lem_point ht x

/-- Sharp repair of Theorem `thm-infdom` item (1) (`\label{thm-infdom-L}`, unpointed sense):
if `A` is conservative, then `GlobalState A` is an unpointed L-domain
(`Order.IsUnpointedLDomain`). -/
theorem thm_infdom_unpointed_L {A : InfoFrame.{u}} (hCons : A.IsConservative) :
    Order.IsUnpointedLDomain (GlobalState A) := by
  refine ⟨fun x y z hxz hyz ↦ ?_⟩
  let W : Set A.carrier := {a : A.carrier | ∃ k ∈ (z : Set A.carrier),
    ∃ X : Finset A.carrier, (X : Set A.carrier) ⊆ (x : Set A.carrier) ∪ (y : Set A.carrier) ∧
      X ∈ A.con k ∧ A.entails k X a}
  have hxW : (x : Set A.carrier) ⊆ W := by
    intro a ha
    obtain ⟨k, hkx, X, hXx, hXcon, hXa⟩ := x.isGlobalState.2.2 a ha
    exact ⟨k, hxz hkx, X, Subset.trans hXx Set.subset_union_left, hXcon, hXa⟩
  have hyW : (y : Set A.carrier) ⊆ W := by
    intro a ha
    obtain ⟨k, hky, X, hXy, hXcon, hXa⟩ := y.isGlobalState.2.2 a ha
    exact ⟨k, hyz hky, X, Subset.trans hXy Set.subset_union_right, hXcon, hXa⟩
  have hWz : W ⊆ (z : Set A.carrier) := by
    rintro a ⟨k, hkz, X, hXxy, hXcon, hXa⟩
    have hXz : (X : Set A.carrier) ⊆ z :=
      Subset.trans hXxy (Set.union_subset hxz hyz)
    exact z.isGlobalState.2.1 k hkz X hXz a hXcon hXa
  have hW_state : IsGlobalState A W := by
    refine ⟨fun F hFW ↦ ?_, fun i hiW Y hYW b hYcon hYb ↦ ?_, fun a haW ↦ ?_⟩
    · classical
      choose idx hidx X hXxy hXcon hXa using fun a (ha : a ∈ F) ↦ hFW ha
      let K : Finset A.carrier := F.attach.image fun a ↦ idx a.1 a.2
      let U : Finset A.carrier := F.attach.biUnion fun a ↦ X a.1 a.2
      have hKUz : ((K ∪ U : Finset A.carrier) : Set A.carrier) ⊆ z := by
        intro w hw
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hwK | hwU
        · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hwK
          exact hidx a ha
        · obtain ⟨⟨a, ha⟩, _, hwa⟩ := Finset.mem_biUnion.mp hwU
          exact Set.union_subset hxz hyz (hXxy a ha hwa)
      obtain ⟨k, hkz, hKUcon⟩ := z.isGlobalState.1 (K ∪ U) hKUz
      have hUcon : U ∈ A.con k := A.con_subset Finset.subset_union_right hKUcon
      have hUF : A.entailsFin k U F := fun a ha ↦ by
        have hkr : A.accRel (idx a ha) k := by
          rw [InfoFrame.accRel_iff]
          exact A.con_subset (Finset.singleton_subset_iff.mpr
            (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩))) hKUcon
        have hXa_k := A.entails_transfer hkr (hXcon a ha) (hXa a ha)
        have hXsub : X a ha ⊆ U :=
          Finset.subset_biUnion_of_mem (fun c : {d // d ∈ F} ↦ X c.1 c.2)
            (Finset.mem_attach F ⟨a, ha⟩)
        exact A.weakening (A.entails_con hXa_k) hUcon hXsub hXa_k
      obtain ⟨e, hek, hFe⟩ := A.local_interp_two hUcon hUF
      have hUxy : (U : Set A.carrier) ⊆ (x : Set A.carrier) ∪ (y : Set A.carrier) := by
        intro w hw
        obtain ⟨⟨a, ha⟩, _, hwa⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hw)
        exact hXxy a ha hwa
      exact ⟨e, ⟨k, hkz, U, hUxy, hUcon, hek⟩, hFe⟩
    · classical
      obtain ⟨k₀, hk₀z, X₀, hX₀xy, hX₀con, hk₀w⟩ := hiW
      choose idx hidx X hXxy hXcon hXc using fun c (hc : c ∈ Y) ↦ hYW hc
      let K : Finset A.carrier := insert k₀ (Y.attach.image fun c ↦ idx c.1 c.2)
      let U : Finset A.carrier := X₀ ∪ Y.attach.biUnion fun c ↦ X c.1 c.2
      let T : Finset A.carrier := K ∪ U ∪ insert i Y
      have hTz : (T : Set A.carrier) ⊆ z := by
        intro w hw
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hwKU | hwIY
        · rcases Finset.mem_union.mp hwKU with hwK | hwU
          · rcases Finset.mem_insert.mp hwK with rfl | hwK'
            · exact hk₀z
            · obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hwK'
              exact hidx c hc
          · rcases Finset.mem_union.mp hwU with hwX₀ | hwU'
            · exact Set.union_subset hxz hyz (hX₀xy hwX₀)
            · obtain ⟨⟨c, hc⟩, _, hwc⟩ := Finset.mem_biUnion.mp hwU'
              exact Set.union_subset hxz hyz (hXxy c hc hwc)
        · rcases Finset.mem_insert.mp hwIY with rfl | hwY
          · exact hWz ⟨k₀, hk₀z, X₀, hX₀xy, hX₀con, hk₀w⟩
          · exact hWz (hYW hwY)
      obtain ⟨k, hkz, hTcon⟩ := z.isGlobalState.1 T hTz
      have hUcon : U ∈ A.con k :=
        A.con_subset (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hTcon
      have hiR : A.accRel i k := by
        rw [InfoFrame.accRel_iff]
        exact A.con_subset (Finset.singleton_subset_iff.mpr
          (Finset.mem_union_right _ (Finset.mem_insert_self i Y))) hTcon
      have hUY : A.entailsFin k U Y := fun c hc ↦ by
        have hkr : A.accRel (idx c hc) k := by
          rw [InfoFrame.accRel_iff]
          exact A.con_subset (Finset.singleton_subset_iff.mpr
            (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩))))) hTcon
        have hXc_k := A.entails_transfer hkr (hXcon c hc) (hXc c hc)
        have hXc_sub : X c hc ⊆ U := Finset.Subset.trans
          (Finset.subset_biUnion_of_mem (fun d : {e // e ∈ Y} ↦ X d.1 d.2)
            (Finset.mem_attach Y ⟨c, hc⟩))
          Finset.subset_union_right
        exact A.weakening (A.entails_con hXc_k) hUcon hXc_sub hXc_k
      have hYb_k : A.entails k Y b := A.entails_transfer hiR hYcon hYb
      have hUb : A.entails k U b := A.cut hUcon hUY hYb_k
      have hUxy : (U : Set A.carrier) ⊆ (x : Set A.carrier) ∪ (y : Set A.carrier) := by
        intro w hw
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hwX₀ | hwU'
        · exact hX₀xy hwX₀
        · obtain ⟨⟨c, hc⟩, _, hwc⟩ := Finset.mem_biUnion.mp hwU'
          exact hXxy c hc hwc
      exact ⟨k, hkz, U, hUxy, hUcon, hUb⟩
    · obtain ⟨k, hkz, X, hXxy, hXcon, hXa⟩ := haW
      obtain ⟨e, Z, hZe, hXe, hXZ, hZa⟩ := A.interpolation hXcon (Y := {a}) (fun b hb ↦ by
        rw [Finset.mem_singleton.mp hb]; exact hXa)
      refine ⟨e, ⟨k, hkz, X, hXxy, hXcon, hXe⟩,
        Z, fun b hb ↦ ⟨k, hkz, X, hXxy, hXcon, hXZ b hb⟩,
        hZe, hZa a (Finset.mem_singleton_self a)⟩
  let u : GlobalState A := ⟨W, hW_state⟩
  refine ⟨u, hxW, hyW, hWz, fun w hwz hxw hyw a haW ↦ ?_⟩
  classical
  obtain ⟨k, hkz, X, hXxy, hXconk, hXa_k⟩ := haW
  have hXw : (X : Set A.carrier) ⊆ w := Subset.trans hXxy (Set.union_subset hxw hyw)
  obtain ⟨j, hjw, hXconj⟩ := w.isGlobalState.1 X hXw
  obtain ⟨m, hmz, hkjcon⟩ := z.isGlobalState.1 {k, j} (fun v hv ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvj
    · exact hkz
    · rw [Finset.mem_singleton.mp hvj]; exact hwz hjw)
  have hkm : A.accRel k m :=
    A.con_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k {j})) hkjcon
  have hjm : A.accRel j m :=
    A.con_subset (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))) hkjcon
  have hXa_m : A.entails m X a := A.entails_transfer hkm hXconk hXa_k
  have hXa_j : A.entails j X a := hCons hXconj hjm hXa_m
  exact w.isGlobalState.2.1 j hjw X hXw a hXconj hXa_j

/-- Sharp repair of Theorem `thm-infdom` item (1) (pointed sense): if `A` is conservative and
admits a truth element `t`, then `GlobalState A` is a pointed L-domain (`Order.IsLDomain`). -/
theorem thm_infdom_L_pointed {A : InfoFrame.{u}} (hCons : A.IsConservative) {t : A.carrier}
    (ht : A.IsTruthElement t) : Order.IsLDomain (GlobalState A) :=
  { toIsUnpointedLDomain := thm_infdom_unpointed_L hCons
    exists_bot := ⟨GlobalState.canonicalState A t ∅ (A.empty_mem_con t), thm_infdom_T ht⟩ }

/-- Two-token discrete conservative information frame on `Bool`, showing that `GlobalState A`
need not be pointed without a truth element (`\label{thm-infdom-L}` statement discrepancy
witness). -/
@[expose]
def discreteBoolFrame : InfoFrame.{0} where
  carrier := Bool
  con i := {X : Finset Bool | X = ∅ ∨ X = {i}}
  entails i X a := (X = ∅ ∨ X = {i}) ∧ a = i
  entails_con h := h.1
  self_con _ := Or.inr rfl
  con_subset hYX hX := by
    rcases hX with rfl | rfl
    · exact Or.inl (Finset.subset_empty.mp hYX)
    · rcases Finset.subset_singleton_iff.mp hYX with h | h
      · exact Or.inl h
      · exact Or.inr h
  soundness {i _ Y} _ hY := by
    classical
    by_cases hne : Y.Nonempty
    · right
      ext b
      constructor
      · intro hb
        exact Finset.mem_singleton.mpr (hY b hb).2
      · intro hb
        rw [Finset.mem_singleton.mp hb]
        obtain ⟨c, hc⟩ := hne
        have hci : c = i := (hY c hc).2
        subst hci
        exact hc
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  weakening _ hY _ hXa := ⟨hY, hXa.2⟩
  cut hX _ hYa := ⟨hX, hYa.2⟩
  con_transfer {i j X} hi hX := by
    have hij : i = j := by
      rcases hi with h | h
      · exact False.elim (Finset.singleton_ne_empty _ h)
      · exact Finset.singleton_injective h
    subst hij
    exact hX
  entails_transfer {i j X a} hi _ hXa := by
    have hij : i = j := by
      rcases hi with h | h
      · exact False.elim (Finset.singleton_ne_empty _ h)
      · exact Finset.singleton_injective h
    subst hij
    exact hXa
  interpolation {i X Y} hX hXY :=
    ⟨i, {i}, Or.inr rfl, ⟨hX, rfl⟩, fun b hb ↦ by
      rw [Finset.mem_singleton.mp hb]
      exact ⟨hX, rfl⟩, fun b hb ↦ ⟨Or.inr rfl, (hXY b hb).2⟩⟩

/-- `discreteBoolFrame` satisfies `IsConservative` (as well as `IsAlgebraic` and `IsStrong`). -/
theorem discreteBoolFrame_isConservative : discreteBoolFrame.IsConservative := by
  intro a i j X _ hR hXa
  have hij : i = j := by
    rcases hR with h | h
    · exact False.elim (Finset.singleton_ne_empty _ h)
    · exact Finset.singleton_injective h
  subst hij
  exact hXa

/-- Counterexample refuting the literal unpointed statement of Theorem `\label{thm-infdom}`(1)
under the pointed L-domain definition of Section 2 (`dom-ifr-rough-rev.tex:195--197, 399--400`):
`discreteBoolFrame` is conservative, yet `GlobalState discreteBoolFrame` has no least element and
is therefore not a pointed `Order.IsLDomain`. -/
theorem disproof_thm_infdom_L :
    discreteBoolFrame.IsConservative ∧ ¬ Order.IsLDomain (GlobalState discreteBoolFrame) := by
  refine ⟨discreteBoolFrame_isConservative, fun hL ↦ ?_⟩
  obtain ⟨botState, hbot⟩ := hL.exists_bot
  let sFalse := GlobalState.canonicalState discreteBoolFrame false ∅
    (discreteBoolFrame.empty_mem_con false)
  let sTrue := GlobalState.canonicalState discreteBoolFrame true ∅
    (discreteBoolFrame.empty_mem_con true)
  obtain ⟨b, hb⟩ := botState.nonempty
  have hbF : b ∈ sFalse := (GlobalState.le_iff_subset.mp (hbot sFalse)) hb
  have hbT : b ∈ sTrue := (GlobalState.le_iff_subset.mp (hbot sTrue)) hb
  have h1 : b = false := ((GlobalState.mem_canonicalState_iff _).mp hbF).2
  have h2 : b = true := ((GlobalState.mem_canonicalState_iff _).mp hbT).2
  exact Bool.false_ne_true (h1.symm.trans h2)

private def pointedBoolFrame : InfoFrame.{0} where
  carrier := Bool
  con _ := Set.univ
  entails _ X a := a = false ∨ true ∈ X
  entails_con _ := Set.mem_univ _
  self_con _ := Set.mem_univ _
  con_subset _ _ := Set.mem_univ _
  soundness _ _ := Set.mem_univ _
  weakening _ _ hsub hXa := hXa.imp_right fun ht ↦ hsub ht
  cut _ hXY hYa := by
    rcases hYa with rfl | htY
    · exact Or.inl rfl
    · rcases hXY true htY with h | htX
      · cases h
      · exact Or.inr htX
  con_transfer _ _ := Set.mem_univ _
  entails_transfer _ _ hXa := hXa
  interpolation {_ X _} _ hXY :=
    ⟨false, X, Set.mem_univ _, Or.inl rfl,
      fun b hb ↦ by cases b <;> [exact Or.inl rfl; exact Or.inr hb],
      fun b hb ↦ hXY b hb⟩

/-- Non-vacuity witness for `thm_infdom_L_pointed`: there exists a conservative information frame
`A : InfoFrame.{0}` with a truth element `t` such that `GlobalState A` is a nontrivial pointed
L-domain. -/
theorem nonvacuity_thm_infdom_L_pointed :
    ∃ (A : InfoFrame.{0}) (t : A.carrier),
      A.IsConservative ∧ A.IsTruthElement t ∧
        Nontrivial (GlobalState A) ∧ Order.IsLDomain (GlobalState A) := by
  have hCons : pointedBoolFrame.IsConservative := by
    intro _ _ _ _ _ _ hXa
    exact hXa
  have ht : pointedBoolFrame.IsTruthElement false := fun _ ↦ Or.inl rfl
  have hL : Order.IsLDomain (GlobalState pointedBoolFrame) := thm_infdom_L_pointed hCons ht
  let s₀ := GlobalState.canonicalState pointedBoolFrame false ∅ (Set.mem_univ _)
  let s₁ := GlobalState.canonicalState pointedBoolFrame false {true} (Set.mem_univ _)
  have hne : s₀ ≠ s₁ := by
    intro h
    have hmem : true ∈ s₁ :=
      (GlobalState.mem_canonicalState_iff _).mpr (Or.inr (Finset.mem_singleton_self true))
    rw [← h] at hmem
    rcases (GlobalState.mem_canonicalState_iff _).mp hmem with htf | hmem0
    · cases htf
    · exact Finset.notMem_empty true hmem0
  exact ⟨pointedBoolFrame, false, hCons, ht, { exists_pair_ne := ⟨s₀, s₁, hne⟩ }, hL⟩

end FrameToDomain

/-! ### Domain-to-Information-Frame Construction `F(D)` -/

section DomainToFrame

/-- Given a continuous domain `D` with basis `B`, the information frame `F_B(D)` has carrier `↥B`,
consistency `Con_i = {{i}} ∪ P_fin(⇊_B i)`, and entailment `X ⊨_i a ↔ ∃ b ∈ X ∪ {i}, a ≪ b`. -/
@[expose]
def frameOfDomain (D : Type u) [Preorder D]
    (B : Set D) (hB : Order.IsDomainBasis B) : InfoFrame.{u} where
  carrier := B
  con i := {XF : Finset B | XF = {i} ∨ ∀ b ∈ XF, Order.WayBelow b.1 i.1}
  entails i XF a :=
    (XF = {i} ∨ ∀ b ∈ XF, Order.WayBelow b.1 i.1) ∧
      (Order.WayBelow a.1 i.1 ∨ ∃ b ∈ XF, Order.WayBelow a.1 b.1)
  entails_con h := h.1
  self_con _ := Or.inl rfl
  con_subset hYX hX := by
    rcases hX with rfl | hX
    · rcases Finset.subset_singleton_iff.mp hYX with rfl | rfl
      · exact Or.inr fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)
      · exact Or.inl rfl
    · exact Or.inr fun b hb ↦ hX b (hYX hb)
  soundness {i X Y} hX hXY := by
    right
    intro b hb
    obtain ⟨_, hbi | ⟨c, hcX, hbc⟩⟩ := hXY b hb
    · exact hbi
    · rcases hX with rfl | hX
      · rw [Finset.mem_singleton.mp hcX] at hbc; exact hbc
      · exact hbc.trans (hX c hcX)
  weakening _ hY hsub hXa :=
    ⟨hY, hXa.2.elim Or.inl fun ⟨b, hbX, hab⟩ ↦ Or.inr ⟨b, hsub hbX, hab⟩⟩
  cut {i X Y a} hX hXY hYa := by
    refine ⟨hX, ?_⟩
    obtain ⟨_, hai | ⟨c, hcY, hac⟩⟩ := hYa
    · exact Or.inl hai
    · obtain ⟨_, hci | ⟨d, hdX, hcd⟩⟩ := hXY c hcY
      · exact Or.inl (hac.trans hci)
      · exact Or.inr ⟨d, hdX, hac.trans hcd⟩
  con_transfer {i j X} hij hX := by
    rcases hij with hij | hij
    · have : i = j := Finset.singleton_injective hij
      subst this; exact hX
    · have hij_wb : Order.WayBelow i.1 j.1 := hij i (Finset.mem_singleton_self i)
      rcases hX with rfl | hX
      · exact Or.inr fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact hij_wb
      · exact Or.inr fun b hb ↦ (hX b hb).trans hij_wb
  entails_transfer {i j X a} hij hX hXa := by
    rcases hij with hij | hij
    · have : i = j := Finset.singleton_injective hij
      subst this; exact hXa
    · have hij_wb : Order.WayBelow i.1 j.1 := hij i (Finset.mem_singleton_self i)
      refine ⟨Or.inr fun b hb ↦ ?_, ?_⟩
      · rcases hX with rfl | hX
        · rw [Finset.mem_singleton.mp hb]; exact hij_wb
        · exact (hX b hb).trans hij_wb
      · obtain ⟨_, hai | ⟨b, hbX, hab⟩⟩ := hXa
        · exact Or.inl (hai.trans hij_wb)
        · exact Or.inr ⟨b, hbX, hab⟩
  interpolation {i X Y} hX hXY := by
    classical
    have hYi : ∀ y ∈ Y.image Subtype.val, Order.WayBelow y i.1 := by
      intro y hy
      obtain ⟨b, hbY, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨_, hbi | ⟨c, hcX, hbc⟩⟩ := hXY b hbY
      · exact hbi
      · rcases hX with rfl | hX
        · rw [Finset.mem_singleton.mp hcX] at hbc; exact hbc
        · exact hbc.trans (hX c hcX)
    obtain ⟨e, heB, hYe, hei⟩ := hB.exists_between_finset hYi
    let e' : B := ⟨e, heB⟩
    refine ⟨e', {e'}, Or.inl rfl, ⟨hX, Or.inl hei⟩,
      fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact ⟨hX, Or.inl hei⟩,
      fun b hb ↦ ⟨Or.inl rfl, Or.inl (hYe b.1 (Finset.mem_image_of_mem _ hb))⟩⟩

@[simp]
theorem frameOfDomain_con_iff {D : Type u} [Preorder D] {B : Set D}
    (hB : Order.IsDomainBasis B) {i : B} {XF : Finset B} :
    XF ∈ (frameOfDomain D B hB).con i ↔ XF = {i} ∨ ∀ b ∈ XF, Order.WayBelow b.1 i.1 :=
  Iff.rfl

@[simp]
theorem frameOfDomain_entails_iff {D : Type u} [Preorder D] {B : Set D}
    (hB : Order.IsDomainBasis B) {i : B} {XF : Finset B} {a : B} :
    (frameOfDomain D B hB).entails i XF a ↔
      XF ∈ (frameOfDomain D B hB).con i ∧
        (Order.WayBelow a.1 i.1 ∨ ∃ b ∈ XF, Order.WayBelow a.1 b.1) :=
  Iff.rfl

/-- Theorem `thm-dominf`: `frameOfDomain D B hB` is a strong information frame, algebraic if `D`
is algebraic and all elements of `B` are compact, and has a truth element if `D` is pointed. -/
theorem thm_dominf (D : Type u) [PartialOrder D] (B : Set D) (hB : Order.IsDomainBasis B) :
    (frameOfDomain D B hB).IsStrong ∧
      ((∀ z ∈ B, IsCompactElement z) → (frameOfDomain D B hB).IsAlgebraic) ∧
      (∀ b : D, IsBot b → ∃ hb : b ∈ B, (frameOfDomain D B hB).IsTruthElement ⟨b, hb⟩) := by
  refine ⟨fun i X hX hne a ha ↦ ⟨Or.inl rfl, Or.inr ⟨i, Finset.mem_singleton_self i, ?_⟩⟩,
    fun hcomp i X hX ↦ ⟨⟨hX, Or.inl (Order.wayBelow_self_iff_isCompactElement.mpr
      (hcomp i.1 i.2))⟩, fun b hb ↦ ⟨hX, Or.inr ⟨b, hb,
        Order.wayBelow_self_iff_isCompactElement.mpr (hcomp b.1 b.2)⟩⟩⟩,
    fun b hb ↦ ?_⟩
  · rcases hX with rfl | hX
    · exact absurd rfl hne
    · exact hX a ha
  · have hb_comp : IsCompactElement b := lem_preordprop_4 hb
    have hbB : b ∈ B := hB.subset_compact hb_comp
    refine ⟨hbB, fun i ↦ ⟨(frameOfDomain D B hB).empty_mem_con i,
      Or.inl (hb_comp.wayBelow_of_le (hb i.1))⟩⟩

end DomainToFrame

end Papers.arxiv_2502_20991
