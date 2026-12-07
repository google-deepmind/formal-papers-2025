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

public import Papers.arxiv_2502_20991.Domains

/-!
# Information Frames and Global States

This module formalizes the first half of Section 3 of Dieter Spreen,
*Domains, Information Frames, Rough Sets: An Equivalence of Categories* (`arXiv:2502.20991v2`):
information frames, their entailment calculus, structural properties (conservative, algebraic,
strong, truth elements), global states, directed completeness, the canonical basis, and the
way-below characterization on global states.

## Main declarations

- `Papers.arxiv_2502_20991.InfoFrame`: information frames.
- `Papers.arxiv_2502_20991.InfoFrame.strong_cut`, `InfoFrame.local_interp_one`,
  `InfoFrame.local_interp_two`: stronger Cut and local interpolation.
- `Papers.arxiv_2502_20991.InfoFrame.IsConservative`, `InfoFrame.IsAlgebraic`,
  `InfoFrame.IsStrong`, `InfoFrame.IsTruthElement`: frame properties.
- `Papers.arxiv_2502_20991.IsGlobalState`, `GlobalState`, `pn_stsing`,
  `GlobalState.instIsDirectedComplete`, `GlobalState.canonicalState`, `GlobalState.lem_canba_1`,
  `GlobalState.lem_canba_2`, `GlobalState.pn_app`, `GlobalState.lem_point`: global states,
  directed completeness, canonical basis,
  way-below characterization, and least state.

## Source correspondence

- `dom-ifr-rough-rev.tex`: Section `\label{sect-info}` (lines 209--394):
  Definitions `\label{dn-infofr}`,
  Lemmas `\label{lem-strong6}`,
  Propositions `\label{pn-stsing}`, `\label{pn-app}`.

## Formalization Notes

None in this module; the L-domain discrepancy in `\label{thm-infdom}` is treated in
`Papers/arxiv_2502_20991/InfoDomCorresp.lean`.
-/

public section

universe u

namespace Papers.arxiv_2502_20991

open Set

/-! ### Information Frames and Entailment Calculus -/

/-- An *information frame* `(A, con, entails)`. -/
structure InfoFrame : Type (u + 1) where
  /-- The underlying type of tokens / nodes. -/
  carrier : Type u
  /-- For each node `i`, the collection of `i`-consistent finite subsets of `carrier`. -/
  con : carrier → Set (Finset carrier)
  /-- For each node `i`, the local entailment relation `⊢_i ⊆ con_i × carrier`. -/
  entails : carrier → Finset carrier → carrier → Prop
  /-- Entailment presupposes consistency of the premise set. -/
  entails_con : ∀ {i : carrier} {X : Finset carrier} {a : carrier}, entails i X a → X ∈ con i
  /-- Self-consistency. -/
  self_con : ∀ i : carrier, ({i} : Finset carrier) ∈ con i
  /-- Consistency preservation under subsets. -/
  con_subset : ∀ {i : carrier} {X Y : Finset carrier}, Y ⊆ X → X ∈ con i → Y ∈ con i
  /-- Soundness. -/
  soundness : ∀ {i : carrier} {X Y : Finset carrier},
    X ∈ con i → (∀ b ∈ Y, entails i X b) → Y ∈ con i
  /-- Weakening. -/
  weakening : ∀ {i : carrier} {X Y : Finset carrier} {a : carrier},
    X ∈ con i → Y ∈ con i → X ⊆ Y → entails i X a → entails i Y a
  /-- Cut. -/
  cut : ∀ {i : carrier} {X Y : Finset carrier} {a : carrier},
    X ∈ con i → (∀ b ∈ Y, entails i X b) → entails i Y a → entails i X a
  /-- Consistency transfer. -/
  con_transfer : ∀ {i j : carrier} {X : Finset carrier},
    ({i} : Finset carrier) ∈ con j → X ∈ con i → X ∈ con j
  /-- Entailment transfer. -/
  entails_transfer : ∀ {i j : carrier} {X : Finset carrier} {a : carrier},
    ({i} : Finset carrier) ∈ con j → X ∈ con i → entails i X a → entails j X a
  /-- Global interpolation. -/
  interpolation : ∀ {i : carrier} {X Y : Finset carrier},
    X ∈ con i → (∀ b ∈ Y, entails i X b) →
      ∃ e : carrier, ∃ Z ∈ con e,
        entails i X e ∧ (∀ b ∈ Z, entails i X b) ∧ (∀ b ∈ Y, entails e Z b)

namespace InfoFrame

section FrameCalculus

variable (A : InfoFrame.{u})

/-- Accessibility relation `i R j ↔ {i} ∈ con_j` on an information frame. -/
@[expose]
def accRel (i j : A.carrier) : Prop :=
  ({i} : Finset A.carrier) ∈ A.con j

theorem accRel_def (i j : A.carrier) :
    A.accRel i j = (({i} : Finset A.carrier) ∈ A.con j) :=
  rfl

@[simp, grind =]
theorem accRel_iff {i j : A.carrier} :
    A.accRel i j ↔ ({i} : Finset A.carrier) ∈ A.con j :=
  Iff.rfl

/-- Entailment of a finite set `Y` from `X` at node `i`: `∀ b ∈ Y, X ⊢_i b`. -/
@[expose]
def entailsFin (i : A.carrier) (X Y : Finset A.carrier) : Prop :=
  ∀ b ∈ Y, A.entails i X b

theorem entailsFin_def (i : A.carrier) (X Y : Finset A.carrier) :
    A.entailsFin i X Y = ∀ b ∈ Y, A.entails i X b :=
  rfl

@[simp, grind =]
theorem entailsFin_iff {i : A.carrier} {X Y : Finset A.carrier} :
    A.entailsFin i X Y ↔ ∀ b ∈ Y, A.entails i X b :=
  Iff.rfl

/-- Entailment of an arbitrary subset `S : Set A.carrier` from `X` at node `i`. -/
@[expose]
def entailsSet (i : A.carrier) (X : Finset A.carrier) (S : Set A.carrier) : Prop :=
  ∀ b ∈ S, A.entails i X b

theorem entailsSet_def (i : A.carrier) (X : Finset A.carrier) (S : Set A.carrier) :
    A.entailsSet i X S = ∀ b ∈ S, A.entails i X b :=
  rfl

@[simp, grind =]
theorem entailsSet_iff {i : A.carrier} {X : Finset A.carrier} {S : Set A.carrier} :
    A.entailsSet i X S ↔ ∀ b ∈ S, A.entails i X b :=
  Iff.rfl

/-- The empty finset is consistent at every node `i`. -/
@[simp]
theorem empty_mem_con (i : A.carrier) : (∅ : Finset A.carrier) ∈ A.con i :=
  A.con_subset (Finset.empty_subset {i}) (A.self_con i)

/-- Equation `\eqref{eq-entcon}`: `X ⊢_j i → i R j`. -/
theorem accRel_of_entails {i j : A.carrier} {X : Finset A.carrier}
    (h : A.entails j X i) : A.accRel i j := by
  have hX : X ∈ A.con j := A.entails_con h
  exact A.soundness hX fun b hb ↦ by
    rw [Finset.mem_singleton.mp hb]
    exact h

/-- Lemma `lem-strong6`: stronger Cut rule reversing Interpolation. -/
theorem strong_cut {a i j : A.carrier} {X Y : Finset A.carrier} (hX : X ∈ A.con i)
    (hXj : A.entails i X j) (hXY : A.entailsFin i X Y) (hYa : A.entails j Y a) :
    A.entails i X a := by
  have hjR : A.accRel j i := A.accRel_of_entails hXj
  have hYj : Y ∈ A.con j := A.entails_con hYa
  have hYa_i : A.entails i Y a := A.entails_transfer hjR hYj hYa
  exact A.cut hX hXY hYa_i

/-- Lemma `lem-locint-1`: local interpolation for `⊢_i`. -/
theorem local_interp_one {i : A.carrier} {X Y : Finset A.carrier} (hX : X ∈ A.con i)
    (hXY : A.entailsFin i X Y) :
    ∃ Z ∈ A.con i, A.entailsFin i X Z ∧ A.entailsFin i Z Y := by
  obtain ⟨e, Z, hZe, hXe, hXZ, hZY⟩ := A.interpolation hX hXY
  have heR : A.accRel e i := A.accRel_of_entails hXe
  exact ⟨Z, A.con_transfer heR hZe, hXZ, fun b hb ↦ A.entails_transfer heR hZe (hZY b hb)⟩

/-- Lemma `lem-locint-2`: local interpolation yielding consistency at a successor node `e`. -/
theorem local_interp_two {i : A.carrier} {X Y : Finset A.carrier} (hX : X ∈ A.con i)
    (hXY : A.entailsFin i X Y) :
    ∃ e : A.carrier, A.entails i X e ∧ Y ∈ A.con e := by
  obtain ⟨e, Z, hZe, hXe, _, hZY⟩ := A.interpolation hX hXY
  exact ⟨e, hXe, A.soundness hZe hZY⟩

/-- Condition `(C)`: `A` is *conservative*. -/
@[expose]
def IsConservative : Prop :=
  ∀ ⦃a i j : A.carrier⦄ ⦃X : Finset A.carrier⦄,
    X ∈ A.con i → A.accRel i j → A.entails j X a → A.entails i X a

theorem isConservative_def :
    A.IsConservative =
      (∀ ⦃a i j : A.carrier⦄ ⦃X : Finset A.carrier⦄,
        X ∈ A.con i → A.accRel i j → A.entails j X a → A.entails i X a) :=
  rfl

@[simp, grind =]
theorem isConservative_iff :
    A.IsConservative ↔
      ∀ ⦃a i j : A.carrier⦄ ⦃X : Finset A.carrier⦄,
        X ∈ A.con i → A.accRel i j → A.entails j X a → A.entails i X a :=
  Iff.rfl

/-- Condition `(AL)`: `A` is *algebraic*. -/
@[expose]
def IsAlgebraic : Prop :=
  ∀ ⦃i : A.carrier⦄ ⦃X : Finset A.carrier⦄,
    X ∈ A.con i → A.entails i X i ∧ A.entailsFin i X X

theorem isAlgebraic_def :
    A.IsAlgebraic =
      (∀ ⦃i : A.carrier⦄ ⦃X : Finset A.carrier⦄,
        X ∈ A.con i → A.entails i X i ∧ A.entailsFin i X X) :=
  rfl

@[simp, grind =]
theorem isAlgebraic_iff :
    A.IsAlgebraic ↔
      ∀ ⦃i : A.carrier⦄ ⦃X : Finset A.carrier⦄,
        X ∈ A.con i → A.entails i X i ∧ A.entailsFin i X X :=
  Iff.rfl

/-- Condition `(S)`: `A` is *strong*. -/
@[expose]
def IsStrong : Prop :=
  ∀ ⦃i : A.carrier⦄ ⦃X : Finset A.carrier⦄, X ∈ A.con i → X ≠ {i} → A.entailsFin i {i} X

theorem isStrong_def :
    A.IsStrong =
      (∀ ⦃i : A.carrier⦄ ⦃X : Finset A.carrier⦄, X ∈ A.con i → X ≠ {i} → A.entailsFin i {i} X) :=
  rfl

@[simp, grind =]
theorem isStrong_iff :
    A.IsStrong ↔
      ∀ ⦃i : A.carrier⦄ ⦃X : Finset A.carrier⦄, X ∈ A.con i → X ≠ {i} → A.entailsFin i {i} X :=
  Iff.rfl

/-- Condition `(T)`: `t` is a *truth element* of `A`. -/
@[expose]
def IsTruthElement (t : A.carrier) : Prop :=
  ∀ i : A.carrier, A.entails i ∅ t

theorem isTruthElement_def (t : A.carrier) :
    A.IsTruthElement t = ∀ i : A.carrier, A.entails i ∅ t :=
  rfl

@[simp, grind =]
theorem isTruthElement_iff {t : A.carrier} :
    A.IsTruthElement t ↔ ∀ i : A.carrier, A.entails i ∅ t :=
  Iff.rfl

/-- Any truth element `t` satisfies `t R j` for all `j`. -/
theorem accRel_of_isTruthElement {t : A.carrier} (ht : A.IsTruthElement t) (j : A.carrier) :
    A.accRel t j :=
  A.accRel_of_entails (ht j)

end FrameCalculus

end InfoFrame

/-! ### Global States, Directed Completeness, and Canonical Basis -/

/-- Predicate characterizing when `x : Set A.carrier` is a *(global) state* of `A`. -/
@[expose]
def IsGlobalState (A : InfoFrame.{u}) (x : Set A.carrier) : Prop :=
  (∀ F : Finset A.carrier, (F : Set A.carrier) ⊆ x → ∃ i ∈ x, F ∈ A.con i) ∧
  (∀ i ∈ x, ∀ X : Finset A.carrier, (X : Set A.carrier) ⊆ x →
    ∀ a : A.carrier, X ∈ A.con i → A.entails i X a → a ∈ x) ∧
  (∀ a ∈ x, ∃ i ∈ x, ∃ X : Finset A.carrier,
    (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ A.entails i X a)

theorem isGlobalState_def (A : InfoFrame.{u}) (x : Set A.carrier) :
    IsGlobalState A x =
      ((∀ F : Finset A.carrier, (F : Set A.carrier) ⊆ x → ∃ i ∈ x, F ∈ A.con i) ∧
       (∀ i ∈ x, ∀ X : Finset A.carrier, (X : Set A.carrier) ⊆ x →
         ∀ a : A.carrier, X ∈ A.con i → A.entails i X a → a ∈ x) ∧
       (∀ a ∈ x, ∃ i ∈ x, ∃ X : Finset A.carrier,
         (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ A.entails i X a)) :=
  rfl

@[simp, grind =]
theorem isGlobalState_iff {A : InfoFrame.{u}} {x : Set A.carrier} :
    IsGlobalState A x ↔
      (∀ F : Finset A.carrier, (F : Set A.carrier) ⊆ x → ∃ i ∈ x, F ∈ A.con i) ∧
      (∀ i ∈ x, ∀ X : Finset A.carrier, (X : Set A.carrier) ⊆ x →
        ∀ a : A.carrier, X ∈ A.con i → A.entails i X a → a ∈ x) ∧
      (∀ a ∈ x, ∃ i ∈ x, ∃ X : Finset A.carrier,
        (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ A.entails i X a) :=
  Iff.rfl

/-- Every global state of an information frame is nonempty. -/
theorem IsGlobalState.nonempty {A : InfoFrame.{u}} {x : Set A.carrier} (hx : IsGlobalState A x) :
    x.Nonempty := by
  obtain ⟨i, hi, _⟩ := hx.1 ∅ (by simp)
  exact ⟨i, hi⟩

/-- Proposition `pn-stsing`: Conditions (1) and (3) of `IsGlobalState` are equivalent to `(ST)`. -/
theorem pn_stsing {A : InfoFrame.{u}} {x : Set A.carrier} :
    ((∀ F : Finset A.carrier, (F : Set A.carrier) ⊆ x → ∃ i ∈ x, F ∈ A.con i) ∧
     (∀ a ∈ x, ∃ i ∈ x, ∃ X : Finset A.carrier,
       (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ A.entails i X a)) ↔
      (∀ F : Finset A.carrier, (F : Set A.carrier) ⊆ x →
        ∃ i ∈ x, ∃ X : Finset A.carrier,
          (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ A.entailsFin i X F) := by
  constructor
  · rintro ⟨h1, h3⟩ F hFx
    classical
    choose idx hidx X hXsub hXcon hXent using fun a (ha : a ∈ F) ↦ h3 a (hFx ha)
    let K : Finset A.carrier := F.attach.image fun a ↦ idx a.1 a.2
    let U : Finset A.carrier := F.attach.biUnion fun a ↦ X a.1 a.2
    have hKU : ((K ∪ U : Finset A.carrier) : Set A.carrier) ⊆ x := by
      intro z hz
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hz
      rcases hz with hzK | hzU
      · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hzK
        exact hidx a ha
      · obtain ⟨⟨a, ha⟩, _, hza⟩ := Finset.mem_biUnion.mp hzU
        exact hXsub a ha hza
    obtain ⟨i, hix, hKUcon⟩ := h1 (K ∪ U) hKU
    refine ⟨i, hix, U, ?_, A.con_subset Finset.subset_union_right hKUcon, fun b hb ↦ ?_⟩
    · intro z hz
      exact hKU (Finset.mem_coe.mpr (Finset.mem_union_right _ hz))
    · have hkmem : idx b hb ∈ K :=
        Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
      have hkr : A.accRel (idx b hb) i := by
        rw [InfoFrame.accRel_iff]
        exact A.con_subset
          (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hkmem)) hKUcon
      have hXb_ent : A.entails i (X b hb) b :=
        A.entails_transfer hkr (hXcon b hb) (hXent b hb)
      have hXb_sub : X b hb ⊆ U :=
        Finset.subset_biUnion_of_mem (fun a : {c // c ∈ F} ↦ X a.1 a.2)
          (Finset.mem_attach F ⟨b, hb⟩)
      exact A.weakening (A.entails_con hXb_ent)
        (A.con_subset Finset.subset_union_right hKUcon) hXb_sub hXb_ent
  · intro hST
    refine ⟨fun F hFx ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨i, hix, X, _, hXcon, hXent⟩ := hST F hFx
      exact ⟨i, hix, A.soundness hXcon hXent⟩
    · obtain ⟨i, hix, X, hXsub, hXcon, hXent⟩ := hST {a} (by simpa using ha)
      exact ⟨i, hix, X, hXsub, hXcon, hXent a (Finset.mem_singleton_self a)⟩

/-- The poset `|A|` of global states of an information frame `A`, ordered by set inclusion. -/
@[ext]
structure GlobalState (A : InfoFrame.{u}) : Type u where
  /-- The underlying set of tokens. -/
  carrier : Set A.carrier
  /-- Proof that `carrier` is a global state. -/
  isGlobalState : IsGlobalState A carrier

namespace GlobalState

instance instSetLike (A : InfoFrame.{u}) : SetLike (GlobalState A) A.carrier where
  coe := GlobalState.carrier
  coe_injective := fun _ _ h ↦ by cases ‹GlobalState A›; cases ‹GlobalState A›; cases h; rfl

instance instPartialOrder (A : InfoFrame.{u}) : PartialOrder (GlobalState A) :=
  PartialOrder.lift (fun x : GlobalState A ↦ (x : Set A.carrier)) SetLike.coe_injective

@[simp]
theorem mem_mk {A : InfoFrame.{u}} {s : Set A.carrier} (hs : IsGlobalState A s)
    {a : A.carrier} : a ∈ (⟨s, hs⟩ : GlobalState A) ↔ a ∈ s :=
  Iff.rfl

@[simp]
theorem le_iff_subset {A : InfoFrame.{u}} {x y : GlobalState A} :
    x ≤ y ↔ (x : Set A.carrier) ⊆ (y : Set A.carrier) :=
  Iff.rfl

/-- Every global state `x : GlobalState A` is nonempty as a set of tokens. -/
theorem nonempty {A : InfoFrame.{u}} (x : GlobalState A) : (x : Set A.carrier).Nonempty :=
  x.isGlobalState.nonempty

/-- Every finite subset of the union of a nonempty directed family of global states already lies
inside one member state of the family. -/
theorem finset_subset_directed_union {A : InfoFrame.{u}} {S : Set (GlobalState A)}
    (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S) (F : Finset A.carrier)
    (hF : (F : Set A.carrier) ⊆ ⋃ x ∈ S, (x : Set A.carrier)) :
    ∃ x ∈ S, (F : Set A.carrier) ⊆ (x : Set A.carrier) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x, hxS⟩ := hSne
    exact ⟨x, hxS, by simp⟩
  | @insert a F' _ ih =>
    have hF' : (F' : Set A.carrier) ⊆ ⋃ x ∈ S, (x : Set A.carrier) :=
      Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hF
    obtain ⟨x₁, hx₁S, hx₁F⟩ := ih hF'
    have ha : a ∈ ⋃ x ∈ S, (x : Set A.carrier) :=
      hF (Finset.mem_coe.mpr (Finset.mem_insert_self a F'))
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at ha
    obtain ⟨x₂, hx₂S, hax₂⟩ := ha
    obtain ⟨x, hxS, hx₁x, hx₂x⟩ := hSdir x₁ hx₁S x₂ hx₂S
    refine ⟨x, hxS, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzF'
    · exact hx₂x hax₂
    · exact hx₁x (hx₁F (Finset.mem_coe.mpr hzF'))

/-- Union of a nonempty directed family of global states, proved to be a global state. -/
@[expose]
def directedUnion {A : InfoFrame.{u}} (S : Set (GlobalState A))
    (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S) : GlobalState A where
  carrier := ⋃ x ∈ S, (x : Set A.carrier)
  isGlobalState := by
    classical
    refine ⟨fun F hF ↦ ?_, fun i hi X hX a hXcon hXa ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x, hxS, hFx⟩ := finset_subset_directed_union hSne hSdir F hF
      obtain ⟨i, hix, hFcon⟩ := x.isGlobalState.1 F hFx
      exact ⟨i, Set.mem_biUnion hxS hix, hFcon⟩
    · obtain ⟨x, hxS, hFx⟩ :=
        finset_subset_directed_union hSne hSdir (insert i X) (by
          intro z hz
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzX
          · exact hi
          · exact hX hzX)
      have hix : i ∈ (x : Set A.carrier) :=
        hFx (Finset.mem_coe.mpr (Finset.mem_insert_self i X))
      have hXx : (X : Set A.carrier) ⊆ x := fun z hz ↦
        hFx (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
      exact Set.mem_biUnion hxS (x.isGlobalState.2.1 i hix X hXx a hXcon hXa)
    · simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at ha
      obtain ⟨x, hxS, hax⟩ := ha
      obtain ⟨i, hix, X, hXx, hXcon, hXa⟩ := x.isGlobalState.2.2 a hax
      exact ⟨i, Set.mem_biUnion hxS hix, X,
        fun z hz ↦ Set.mem_biUnion hxS (hXx hz), hXcon, hXa⟩

@[simp]
theorem mem_directedUnion_iff {A : InfoFrame.{u}} {S : Set (GlobalState A)}
    {hSne : S.Nonempty} {hSdir : DirectedOn (· ≤ ·) S} {a : A.carrier} :
    a ∈ directedUnion S hSne hSdir ↔ ∃ x ∈ S, a ∈ x := by
  change a ∈ (⋃ x ∈ S, (x : Set A.carrier)) ↔ _
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

theorem coe_directedUnion {A : InfoFrame.{u}} (S : Set (GlobalState A))
    (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S) :
    ((directedUnion S hSne hSdir : GlobalState A) : Set A.carrier) =
      ⋃ x ∈ S, (x : Set A.carrier) :=
  rfl

theorem isLUB_directedUnion {A : InfoFrame.{u}} (S : Set (GlobalState A))
    (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S) :
    IsLUB S (directedUnion S hSne hSdir) := by
  refine ⟨fun x hxS a ha ↦ mem_directedUnion_iff.mpr ⟨x, hxS, ha⟩, fun b hb a ha ↦ ?_⟩
  obtain ⟨x, hxS, hax⟩ := mem_directedUnion_iff.mp ha
  exact hb hxS hax

/-- Lemma `lem-infosysdom`: `|A|` is directed-complete. -/
instance instIsDirectedComplete (A : InfoFrame.{u}) :
    Order.IsDirectedComplete (GlobalState A) where
  exists_isLUB S hSne hSdir := ⟨directedUnion S hSne hSdir, isLUB_directedUnion S hSne hSdir⟩

/-- Canonical global state `[X]_i = {a ∈ A | X ⊢_i a}` generated by `X ∈ con_i`. -/
@[expose]
def canonicalState (A : InfoFrame.{u}) (i : A.carrier) (X : Finset A.carrier)
    (hX : X ∈ A.con i) : GlobalState A where
  carrier := {a : A.carrier | A.entails i X a}
  isGlobalState := by
    refine ⟨fun F hF ↦ ?_, fun j hj Y hY a _ hYa ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨e, he, hFe⟩ := A.local_interp_two hX hF
      exact ⟨e, he, hFe⟩
    · exact A.strong_cut hX hj hY hYa
    · obtain ⟨e, Z, hZe, hXe, hXZ, hZa⟩ := A.interpolation hX (Y := {a}) (fun b hb ↦ by
        rw [Finset.mem_singleton.mp hb]; exact ha)
      exact ⟨e, hXe, Z, hXZ, hZe, hZa a (Finset.mem_singleton_self a)⟩

@[simp]
theorem mem_canonicalState_iff {A : InfoFrame.{u}} {i : A.carrier} {X : Finset A.carrier}
    (hX : X ∈ A.con i) {a : A.carrier} :
    a ∈ canonicalState A i X hX ↔ A.entails i X a :=
  Iff.rfl

/-- Lemma `lem-canba-1` stated explicitly on the set predicate `IsGlobalState`. -/
theorem lem_canba_1 (A : InfoFrame.{u}) (i : A.carrier) (X : Finset A.carrier)
    (hX : X ∈ A.con i) : IsGlobalState A {a : A.carrier | A.entails i X a} :=
  (canonicalState A i X hX).isGlobalState

/-- The canonical basis `\hat{Con}` of `|A|`. -/
@[expose]
def canonicalBasis (A : InfoFrame.{u}) : Set (GlobalState A) :=
  {u : GlobalState A | ∃ (i : A.carrier) (X : Finset A.carrier) (hX : X ∈ A.con i),
    u = canonicalState A i X hX}

theorem canonicalBasis_def (A : InfoFrame.{u}) :
    canonicalBasis A = {u : GlobalState A | ∃ (i : A.carrier) (X : Finset A.carrier)
      (hX : X ∈ A.con i), u = canonicalState A i X hX} :=
  rfl

@[simp, grind =]
theorem mem_canonicalBasis_iff {A : InfoFrame.{u}} {u : GlobalState A} :
    u ∈ canonicalBasis A ↔
      ∃ (i : A.carrier) (X : Finset A.carrier) (hX : X ∈ A.con i),
        u = canonicalState A i X hX :=
  Iff.rfl

/-- Subset of canonical states below a global state `z`: `{[X]_i | i ∈ z ∧ X ⊆ z}`. -/
@[expose]
def canonicalStatesBelow {A : InfoFrame.{u}} (z : GlobalState A) : Set (GlobalState A) :=
  {u : GlobalState A | ∃ (i : A.carrier) (X : Finset A.carrier) (hX : X ∈ A.con i),
    i ∈ z ∧ (X : Set A.carrier) ⊆ z ∧ u = canonicalState A i X hX}

/-- Lemma `lem-canba-2`: for every `z ∈ |A|`, `{[X]_i | {i} ∪ X ⊆ z}` is directed and `z` is its
union (and least upper bound). -/
theorem lem_canba_2 {A : InfoFrame.{u}} (z : GlobalState A) :
    (canonicalStatesBelow z).Nonempty ∧
      DirectedOn (· ≤ ·) (canonicalStatesBelow z) ∧
      (⋃ u ∈ canonicalStatesBelow z, (u : Set A.carrier)) = (z : Set A.carrier) ∧
      IsLUB (canonicalStatesBelow z) z := by
  classical
  have hne : (canonicalStatesBelow z).Nonempty := by
    obtain ⟨i, hiz⟩ := z.nonempty
    exact ⟨canonicalState A i ∅ (A.empty_mem_con i), i, ∅, A.empty_mem_con i, hiz, by simp, rfl⟩
  have hdir : DirectedOn (· ≤ ·) (canonicalStatesBelow z) := by
    rintro u₁ ⟨i₁, X₁, hX₁, hi₁z, hsub₁, rfl⟩ u₂ ⟨i₂, X₂, hX₂, hi₂z, hsub₂, rfl⟩
    let F : Finset A.carrier := insert i₁ X₁ ∪ insert i₂ X₂
    have hFz : (F : Set A.carrier) ⊆ z := by
      intro a ha
      simp only [F, Finset.coe_union, Finset.coe_insert, Set.mem_union,
        Set.mem_insert_iff, Finset.mem_coe] at ha
      rcases ha with (rfl | ha) | (rfl | ha)
      · exact hi₁z
      · exact hsub₁ ha
      · exact hi₂z
      · exact hsub₂ ha
    obtain ⟨k, hkz, V, hVz, hVcon, hVF⟩ :=
      pn_stsing.mp ⟨z.isGlobalState.1, z.isGlobalState.2.2⟩ F hFz
    refine ⟨canonicalState A k V hVcon, ⟨k, V, hVcon, hkz, hVz, rfl⟩, ?_, ?_⟩
    · intro a ha
      have hk1 : A.accRel i₁ k := A.accRel_of_entails
        (hVF i₁ (Finset.mem_union_left _ (Finset.mem_insert_self i₁ X₁)))
      have ha_k : A.entails k X₁ a := A.entails_transfer hk1 hX₁ ha
      exact A.cut hVcon
        (fun b hb ↦ hVF b (Finset.mem_union_left _ (Finset.mem_insert_of_mem hb))) ha_k
    · intro a ha
      have hk2 : A.accRel i₂ k := A.accRel_of_entails
        (hVF i₂ (Finset.mem_union_right _ (Finset.mem_insert_self i₂ X₂)))
      have ha_k : A.entails k X₂ a := A.entails_transfer hk2 hX₂ ha
      exact A.cut hVcon
        (fun b hb ↦ hVF b (Finset.mem_union_right _ (Finset.mem_insert_of_mem hb))) ha_k
  have hub : ∀ u ∈ canonicalStatesBelow z, u ≤ z := by
    rintro u ⟨i, X, hX, hiz, hsub, rfl⟩ a ha
    exact z.isGlobalState.2.1 i hiz X hsub a hX ha
  have hunion : (⋃ u ∈ canonicalStatesBelow z, (u : Set A.carrier)) = (z : Set A.carrier) := by
    ext a
    constructor
    · intro ha
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at ha
      obtain ⟨u, hu, hau⟩ := ha
      exact hub u hu hau
    · intro ha
      obtain ⟨i, hiz, X, hXz, hXcon, hXa⟩ := z.isGlobalState.2.2 a ha
      exact Set.mem_biUnion ⟨i, X, hXcon, hiz, hXz, rfl⟩ hXa
  refine ⟨hne, hdir, hunion, ⟨hub, fun b hb a ha ↦ ?_⟩⟩
  change a ∈ (z : Set A.carrier) at ha
  rw [← hunion] at ha
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at ha
  obtain ⟨u, hu, hau⟩ := ha
  exact hb hu hau

/-- Proposition `pn-app`: characterization of `Order.WayBelow` on `GlobalState A`. -/
theorem pn_app {A : InfoFrame.{u}} {x y : GlobalState A} :
    Order.WayBelow x y ↔
      ∃ (i : A.carrier) (V : Finset A.carrier), V ∈ A.con i ∧
        i ∈ y ∧ (V : Set A.carrier) ⊆ y ∧ A.entailsSet i V (x : Set A.carrier) := by
  constructor
  · intro hxy
    obtain ⟨hne, hdir, _, hlub⟩ := lem_canba_2 y
    obtain ⟨u, ⟨i, V, hV, hiy, hsub, rfl⟩, hxu⟩ := hxy y hne hdir hlub le_rfl
    exact ⟨i, V, hV, hiy, hsub, hxu⟩
  · rintro ⟨i, V, hV, hiy, hsub, hVx⟩ D u hDne hDdir hDlub hyu
    classical
    have heq : (u : Set A.carrier) = ⋃ d ∈ D, (d : Set A.carrier) := by
      have hu' := isLUB_directedUnion D hDne hDdir
      have heq_state : u = directedUnion D hDne hDdir := hDlub.unique hu'
      rw [heq_state, coe_directedUnion]
    have hsub_u : ((insert i V : Finset A.carrier) : Set A.carrier) ⊆
        ⋃ d ∈ D, (d : Set A.carrier) := by
      rw [← heq]
      intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzV
      · exact hyu hiy
      · exact hyu (hsub hzV)
    obtain ⟨d, hdD, hsub_d⟩ := finset_subset_directed_union hDne hDdir (insert i V) hsub_u
    refine ⟨d, hdD, fun a ha ↦ ?_⟩
    have hid : i ∈ (d : Set A.carrier) := hsub_d (Finset.mem_coe.mpr (Finset.mem_insert_self i V))
    have hVd : (V : Set A.carrier) ⊆ d := fun b hb ↦
      hsub_d (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
    exact d.isGlobalState.2.1 i hid V hVd a hV (hVx a ha)

/-- Lemma `lem-point`: if `t` is a truth element of `A`, then `[∅]_t ⊆ x` for all `x ∈ |A|`. -/
theorem lem_point {A : InfoFrame.{u}} {t : A.carrier} (ht : A.IsTruthElement t)
    (x : GlobalState A) : canonicalState A t ∅ (A.empty_mem_con t) ≤ x := by
  obtain ⟨i, hix⟩ := x.nonempty
  have htx : t ∈ (x : Set A.carrier) := x.isGlobalState.2.1 i hix ∅ (by simp) t
    (A.empty_mem_con i) (ht i)
  intro a ha
  exact x.isGlobalState.2.1 t htx ∅ (by simp) a (A.empty_mem_con t) ha

end GlobalState

end Papers.arxiv_2502_20991
