module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames
public import Papers.arxiv_2512_09381.Semantics
public import Papers.arxiv_2512_09381.CanonicalModel
public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Selective Filtration Stages and Atomic Steps for $\mathbf{MGrzB}$ (`arXiv:2512.09381`)

Stage data structures, invariant bundle `SFStage.Valid`, subformula-equivalence $\sim_S$,
definable $S$-types, vertical cluster transitions, and atomic extension steps (initial,
$\exists$-witness, horizontal and vertical $\Diamond$-witness, left commutativity `(LC)`, and
right commutativity `(RC)`) for the selective filtration construction of Section 4.

## Main declarations

- `simS`, `typeSet`, `boxDiaSet`, `IsVertEdge`, `VertCluster`: subformula-equivalence $\sim_S$,
  definable $S$-types, dual $\Diamond$-closure, and vertical cluster transitions.
- `SFStage`, `SFStage.R`, `SFStage.E`, `SFStage.toTwoFrame`, `SFStage.Le`, `SFStage.iUnion`,
  `SFStage.Valid`: selective filtration stages, closures, unions, and invariants.
- `sfInitStage`, `sfExStep`, `sfHorzDiaStep`, `sfVertDiaStep`, `sfLCommStep`, `sfRCommStep`,
  `SFStage.Valid.exStep`, `SFStage.Valid.horzDiaStep`, `SFStage.Valid.vertDiaStep`,
  `SFStage.Valid.lCommStep`, `SFStage.Valid.rCommStep`, `sfExStep_witness`, `sfDiaStep_witness`,
  `sfLCommStep_witness`, `sfRCommStep_witness`: atomic selective filtration steps, validity
  preservation, and witness guarantees.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`
(`arXiv:2512.09381v4`):

- Section 4 (`\label{sec4}`, lines 952–1317): subformula equivalence $\sim_S$, initial stage,
  $\exists$-step, horizontal/vertical $\Diamond$-steps, and alternating `(LC)`/`(RC)` steps.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

/-! ### Axiom Extraction Helpers, $\sim_S$, Definable Types, and Vertical Clusters -/

section HelpersAndSimS

/-- Extract `MKBAxioms ⊆ A` from `MGrzBAxioms ⊆ A`. -/
lemma hMKB_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : MKBAxioms ⊆ A :=
  Set.Subset.trans (by rw [MGrzBAxioms_def]; exact Set.subset_union_right) hA
/-- Extract `MKAxioms ⊆ A` from `MGrzBAxioms ⊆ A`. -/
lemma hMK_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : MKAxioms ⊆ A :=
  mkAxioms_subset_of_mkb (hMKB_of_mgrzb hA)
/-- Extract `S5AllAxioms ⊆ A` from `MGrzBAxioms ⊆ A`. -/
lemma hS5_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : S5AllAxioms ⊆ A :=
  s5AllAxioms_subset_of_mk (hMK_of_mgrzb hA)
/-- Extract `Derives A (axGrz 0)` from `MGrzBAxioms ⊆ A`. -/
lemma hGrz_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : Derives A (axGrz 0) :=
  .ax (hA (by rw [MGrzBAxioms_def]; exact Or.inl rfl))
/-- Extract `Derives A (axT 0)` from `MGrzBAxioms ⊆ A`. -/
lemma hT_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : Derives A (axT 0) :=
  Derives.axT_of_axGrz (hGrz_of_mgrzb hA)
/-- Extract `Derives A (ax4 0)` from `MGrzBAxioms ⊆ A`. -/
lemma h4_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : Derives A (ax4 0) :=
  Derives.ax4_of_axGrz (hGrz_of_mgrzb hA)
/-- Extract `Derives A (comL 0)` from `MGrzBAxioms ⊆ A`. -/
lemma hL_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : Derives A (comL 0) :=
  derives_comL_of_mk (hMK_of_mgrzb hA)
private lemma hR_of_mgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) : Derives A (comR 0) :=
  derives_comR_of_mkb (hMKB_of_mgrzb hA)
private lemma hCas_of_mplusgrzb {A : Set (Formula ℕ)} (hPlus : MPlusGrzBAxioms ⊆ A) :
    Derives A (casariFormula 0) := .ax (hPlus (by rw [MPlusGrzBAxioms_def]; exact Or.inl rfl))

private lemma neg_dia_mem_iff_box_notMem {A : Set (Formula ℕ)} (x : MaxConsistent A)
    (χ : Formula ℕ) : χ.neg.dia ∈ x.carrier ↔ Formula.box χ ∉ x.carrier := by
  rw [x.dia_mem_iff_neg_box_neg]
  exact not_congr
    ⟨fun h ↦ x.mem_of_localDerives (.mp (.thm (Derives.box_mono (.dne χ))) (.hyp h)),
     fun h ↦ x.mem_of_localDerives (.mp (.thm (Derives.box_mono (Derives.neg_neg_imp χ))) (.hyp h))⟩

private lemma neg_ex_mem_iff_all_notMem {A : Set (Formula ℕ)} (x : MaxConsistent A)
    (χ : Formula ℕ) : χ.neg.ex ∈ x.carrier ↔ Formula.all χ ∉ x.carrier := by
  rw [x.ex_mem_iff_neg_all_neg]
  exact not_congr
    ⟨fun h ↦ x.mem_of_localDerives (.mp (.thm (Derives.all_mono (.dne χ))) (.hyp h)),
     fun h ↦ x.mem_of_localDerives (.mp (.thm (Derives.all_mono (Derives.neg_neg_imp χ))) (.hyp h))⟩

private lemma box_mem_of_canonicalR {A : Set (Formula ℕ)} (h4 : Derives A (ax4 0))
    {x y : MaxConsistent A} (hxy : canonicalR A x y) {χ : Formula ℕ}
    (h : Formula.box χ ∈ x.carrier) : Formula.box χ ∈ y.carrier :=
  hxy (Formula.box χ) (x.mem_of_localDerives
    (.mp (.thm (Derives.box_imp_box_box_of_ax4 h4 χ)) (.hyp h)))

private lemma countable_exists_pair {α β γ : Type*} {s : Set α} {t : Set β}
    (hs : s.Countable) (ht : t.Countable) {P : α → β → Prop}
    (f : ∀ a b, P a b → γ) (hP : ∀ a b, P a b → a ∈ s ∧ b ∈ t) :
    {z : γ | ∃ (a : α) (b : β) (h : P a b), z = f a b h}.Countable := by
  have : Countable s := hs.to_subtype; have : Countable t := ht.to_subtype
  refine (Set.countable_range (fun p : {q : s × t // P q.1.1 q.2.1} ↦
    f p.1.1.1 p.1.2.1 p.2)).mono ?_
  rintro z ⟨a, b, h, rfl⟩; exact ⟨⟨(⟨a, (hP a b h).1⟩, ⟨b, (hP a b h).2⟩), h⟩, rfl⟩

/-- Subformula equivalence $\sim_S$ on maximal consistent sets. -/
def simS (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ∀ ψ ∈ S, ψ ∈ x.carrier ↔ ψ ∈ y.carrier
/-- Definitional expansion of `simS`. -/
lemma simS_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) :
    simS A S x y = ∀ ψ ∈ S, ψ ∈ x.carrier ↔ ψ ∈ y.carrier := rfl
/-- Reflexivity of `simS`. -/
theorem simS_refl (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x : MaxConsistent A) :
    simS A S x x := fun _ _ ↦ Iff.rfl
/-- Symmetry of `simS`. -/
theorem simS_symm {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {x y : MaxConsistent A}
    (h : simS A S x y) : simS A S y x := fun ψ hψ ↦ (h ψ hψ).symm

/-- The `S`-type set `{y | simS A S x y}` of a maximal consistent set `x`. -/
def typeSet (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x : MaxConsistent A) :
    Set (MaxConsistent A) := {y | simS A S x y}
/-- Definitional expansion of `typeSet`. -/
lemma typeSet_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x : MaxConsistent A) :
    typeSet A S x = {y | simS A S x y} := rfl
/-- Membership characterization of `typeSet`. -/
@[simp] theorem mem_typeSet_iff {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {x y : MaxConsistent A} : y ∈ typeSet A S x ↔ simS A S x y := Iff.rfl

/-- Every `typeSet A S x` is definable in the canonical model of `A`. -/
theorem isDefinable_typeSet (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (x : MaxConsistent A) : IsDefinable A (typeSet A S x) := by
  classical
  let lit : Formula ℕ → Formula ℕ := fun ψ ↦ if ψ ∈ x.carrier then ψ else ψ.neg
  refine ⟨Formula.conjList (S.toList.map lit), ?_⟩
  ext y; simp only [mem_typeSet_iff, simS, mem_canonicalTruthSet_iff,
    MaxConsistent.conjList_mem_iff, List.mem_map, Finset.mem_toList]
  constructor
  · rintro h χ ⟨ψ, hψS, rfl⟩; by_cases hψx : ψ ∈ x.carrier
    · simp only [lit, hψx, ↓reduceIte]; exact (h ψ hψS).mp hψx
    · simp only [lit, hψx, ↓reduceIte, MaxConsistent.neg_mem_iff]; exact mt (h ψ hψS).mpr hψx
  · intro h ψ hψS; have hlit := h (lit ψ) ⟨ψ, hψS, rfl⟩; by_cases hψx : ψ ∈ x.carrier
    · simp only [lit, hψx, ↓reduceIte] at hlit; exact ⟨fun _ ↦ hlit, fun _ ↦ hψx⟩
    · simp only [lit, hψx, ↓reduceIte, MaxConsistent.neg_mem_iff] at hlit
      exact ⟨fun hx ↦ False.elim (hψx hx), fun hy ↦ False.elim (hlit hy)⟩

private lemma passive_of_maxSet_neg {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {w : MaxConsistent A} {χ : Formula ℕ} (hχS : χ ∈ S)
    (hw : w ∈ maxSet A (canonicalTruthSet A χ.neg)) :
    ∃ V, IsDefinable A V ∧ w ∈ canonicalEImage A V ∧
      w ∈ maxSet A (canonicalEImage A V ∩ typeSet A S w) := by
  have hE := equivalence_canonicalE hS5
  refine ⟨Set.univ, isDefinable_univ A, ⟨w, trivial, hE.refl w⟩,
    mem_maxSet_of_subset hw ⟨⟨w, trivial, hE.refl w⟩, simS_refl A S w⟩ ?_⟩
  rintro y ⟨-, hySim⟩
  exact (y.neg_mem_iff χ).mpr (mt (hySim χ hχS).mpr ((w.neg_mem_iff χ).mp hw.1))

/-- Finite set of dual possibility formulas `χ.neg.dia` arising from `Formula.box χ ∈ S`. -/
def boxDiaSet (S : Finset (Formula ℕ)) : Finset (Formula ℕ) :=
  S.biUnion fun β ↦ match β with | Formula.box χ => {χ.neg.dia} | _ => ∅
/-- Definitional expansion of `boxDiaSet`. -/
lemma boxDiaSet_def (S : Finset (Formula ℕ)) :
    boxDiaSet S = S.biUnion fun β ↦ match β with | Formula.box χ => {χ.neg.dia} | _ => ∅ := rfl
/-- Membership characterization of `boxDiaSet`. -/
theorem mem_boxDiaSet_iff {S : Finset (Formula ℕ)} {γ : Formula ℕ} :
    γ ∈ boxDiaSet S ↔ ∃ χ : Formula ℕ, Formula.box χ ∈ S ∧ γ = χ.neg.dia := by
  rw [boxDiaSet_def, Finset.mem_biUnion]; constructor
  · rintro ⟨β, hβS, hγ⟩; cases β with
    | box χ => simp only [Finset.mem_singleton] at hγ; exact ⟨χ, hβS, hγ⟩
    | var _ | bot | imp _ _ | all _ => simp at hγ
  · rintro ⟨χ, hχS, rfl⟩; exact ⟨Formula.box χ, hχS, by simp⟩
/-- Dual possibility formula of any box subformula in `S` belongs to `boxDiaSet S`. -/
theorem neg_dia_mem_boxDiaSet {S : Finset (Formula ℕ)} {χ : Formula ℕ} (h : Formula.box χ ∈ S) :
    χ.neg.dia ∈ boxDiaSet S := mem_boxDiaSet_iff.mpr ⟨χ, h, rfl⟩
/-- `simS A S` implies `simS A (boxDiaSet S)`. -/
theorem simS_boxDiaSet_of_simS {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {x y : MaxConsistent A} (h : simS A S x y) : simS A (boxDiaSet S) x y := by
  intro γ hγ; obtain ⟨χ, hχS, rfl⟩ := mem_boxDiaSet_iff.mp hγ
  rw [neg_dia_mem_iff_box_notMem, neg_dia_mem_iff_box_notMem]
  exact not_congr (h (Formula.box χ) hχS)

/-- A vertical inter-cluster edge `(x, y)` recording the non-return property for `simS A S`. -/
def IsVertEdge (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ¬ canonicalE A x y ∧ canonicalQ A x y ∧
    ∀ t : MaxConsistent A, canonicalQ A y t → ¬ canonicalE A y t → ¬ simS A S t x
/-- Definitional expansion of `IsVertEdge`. -/
lemma isVertEdge_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) :
    IsVertEdge A S x y = (¬ canonicalE A x y ∧ canonicalQ A x y ∧
      ∀ t : MaxConsistent A, canonicalQ A y t → ¬ canonicalE A y t → ¬ simS A S t x) := rfl

/-- Cluster-level vertical transition relation induced by `IsVertEdge`. -/
def VertCluster (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ∃ x' y' : MaxConsistent A, canonicalE A x x' ∧ canonicalE A y y' ∧ IsVertEdge A S x' y'
/-- Definitional expansion of `VertCluster`. -/
lemma vertCluster_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) :
    VertCluster A S x y = (∃ x' y' : MaxConsistent A,
      canonicalE A x x' ∧ canonicalE A y y' ∧ IsVertEdge A S x' y') := rfl

private lemma vertCluster_Q {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y : MaxConsistent A} (h : VertCluster A S x y) :
    canonicalQ A x y := by
  have hS5 := hS5_of_mgrzb hA; obtain ⟨x', y', hxx', hyy', -, hx'y', -⟩ := h
  exact canonicalQ_comp_E hS5 (E_comp_canonicalQ hS5 (hL_of_mgrzb hA) hxx' hx'y')
    ((equivalence_canonicalE hS5).symm hyy')

/-- Reflexive-transitive chains of vertical cluster steps imply `canonicalQ`. -/
lemma reflTransGen_vertCluster_Q {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y : MaxConsistent A}
    (h : Relation.ReflTransGen (VertCluster A S) x y) : canonicalQ A x y := by
  induction h with
  | refl => exact canonicalQ_of_R (hS5_of_mgrzb hA) (canonicalR_refl (hT_of_mgrzb hA) x)
  | tail _ hbc ih =>
    exact canonicalQ_trans (hS5_of_mgrzb hA) (hL_of_mgrzb hA) (h4_of_mgrzb hA) ih
      (vertCluster_Q hA hbc)

private lemma transGen_vertCluster_of_E_left {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y z : MaxConsistent A} (hxy : canonicalE A x y)
    (hyz : Relation.TransGen (VertCluster A S) y z) : Relation.TransGen (VertCluster A S) x z := by
  obtain ⟨w, ⟨y', z', hyy', hzz', hv⟩, hwz⟩ := Relation.TransGen.head'_iff.mp hyz
  exact Relation.TransGen.head' ⟨y', z', (equivalence_canonicalE hS5).trans hxy hyy', hzz', hv⟩ hwz

/-- Transitive chains of vertical cluster steps absorb right `canonicalE` steps. -/
lemma transGen_vertCluster_of_E_right {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y z : MaxConsistent A}
    (hxy : Relation.TransGen (VertCluster A S) x y) (hyz : canonicalE A y z) :
    Relation.TransGen (VertCluster A S) x z := by
  have hE := equivalence_canonicalE hS5
  induction hxy with
  | single h =>
    obtain ⟨x', y', hxx', hyy', hv⟩ := h
    exact Relation.TransGen.single ⟨x', y', hxx', hE.trans (hE.symm hyz) hyy', hv⟩
  | tail h1 h2 _ =>
    obtain ⟨x', y', hxx', hyy', hv⟩ := h2
    exact Relation.TransGen.tail h1 ⟨x', y', hxx', hE.trans (hE.symm hyz) hyy', hv⟩

end HelpersAndSimS

/-! ### Selective Filtration Stages, Closures, Unions, and Stage Invariants -/

section Stages

/-- A selective filtration stage: selected points `pts` and direct generating edges `rgen`. -/
structure SFStage (A : Set (Formula ℕ)) : Type where
  /-- Selected canonical worlds present at this stage. -/
  pts : Set (MaxConsistent A)
  /-- Generating accessibility edges added up to this stage. -/
  rgen : MaxConsistent A → MaxConsistent A → Prop

namespace SFStage

/-- Reflexive-transitive closure of `st.rgen` restricted to `st.pts`. -/
def R {A : Set (Formula ℕ)} (st : SFStage A) (x y : MaxConsistent A) : Prop :=
  x ∈ st.pts ∧ y ∈ st.pts ∧ Relation.ReflTransGen st.rgen x y
/-- Definitional expansion of `SFStage.R`. -/
lemma R_def {A : Set (Formula ℕ)} (st : SFStage A) (x y : MaxConsistent A) :
    st.R x y = (x ∈ st.pts ∧ y ∈ st.pts ∧ Relation.ReflTransGen st.rgen x y) := rfl
/-- Reflexivity of `SFStage.R` on `st.pts`. -/
theorem R_refl {A : Set (Formula ℕ)} {st : SFStage A} {x : MaxConsistent A} (hx : x ∈ st.pts) :
    st.R x x := ⟨hx, hx, Relation.ReflTransGen.refl⟩
/-- Transitivity of `SFStage.R`. -/
theorem R_trans {A : Set (Formula ℕ)} {st : SFStage A} {x y z : MaxConsistent A}
    (hxy : st.R x y) (hyz : st.R y z) : st.R x z := ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩
/-- Single generating edge implies `SFStage.R`. -/
theorem R_of_rgen {A : Set (Formula ℕ)} {st : SFStage A} {x y : MaxConsistent A}
    (hx : x ∈ st.pts) (hy : y ∈ st.pts) (h : st.rgen x y) : st.R x y :=
  ⟨hx, hy, Relation.ReflTransGen.single h⟩

/-- Equivalence relation `canonicalE A` restricted to `st.pts`. -/
def E {A : Set (Formula ℕ)} (st : SFStage A) (x y : MaxConsistent A) : Prop :=
  x ∈ st.pts ∧ y ∈ st.pts ∧ canonicalE A x y
/-- Definitional expansion of `SFStage.E`. -/
lemma E_def {A : Set (Formula ℕ)} (st : SFStage A) (x y : MaxConsistent A) :
    st.E x y = (x ∈ st.pts ∧ y ∈ st.pts ∧ canonicalE A x y) := rfl

/-- The 2-frame induced by a selective filtration stage `st` on `{x // x ∈ st.pts}`. -/
def toTwoFrame {A : Set (Formula ℕ)} (st : SFStage A) (hS5 : S5AllAxioms ⊆ A) : TwoFrame.{0} where
  World := {x : MaxConsistent A // x ∈ st.pts}; R u v := st.R u.1 v.1
  E u v := canonicalE A u.1 v.1
  equiv_E := let hE := equivalence_canonicalE hS5; ⟨fun u ↦ hE.refl u.1, hE.symm, hE.trans⟩
/-- Definitional expansion of `SFStage.toTwoFrame`. -/
lemma toTwoFrame_def {A : Set (Formula ℕ)} (st : SFStage A) (hS5 : S5AllAxioms ⊆ A) :
    st.toTwoFrame hS5 =
      { World := {x : MaxConsistent A // x ∈ st.pts}, R := fun u v ↦ st.R u.1 v.1,
        E := fun u v ↦ canonicalE A u.1 v.1, equiv_E := (st.toTwoFrame hS5).equiv_E } := rfl
/-- Accessibility relation `R` on `st.toTwoFrame`. -/
@[simp] theorem toTwoFrame_R {A : Set (Formula ℕ)} (st : SFStage A) (hS5 : S5AllAxioms ⊆ A)
    (u v : (st.toTwoFrame hS5).World) : (st.toTwoFrame hS5).R u v ↔ st.R u.1 v.1 := Iff.rfl
/-- Equivalence relation `E` on `st.toTwoFrame`. -/
@[simp] theorem toTwoFrame_E {A : Set (Formula ℕ)} (st : SFStage A) (hS5 : S5AllAxioms ⊆ A)
    (u v : (st.toTwoFrame hS5).World) : (st.toTwoFrame hS5).E u v ↔ canonicalE A u.1 v.1 := Iff.rfl
/-- `st.toTwoFrame` is reflexive. -/
theorem toTwoFrame_isRefl {A : Set (Formula ℕ)} (st : SFStage A) (hS5 : S5AllAxioms ⊆ A) :
    (st.toTwoFrame hS5).toKripkeFrame.IsRefl := fun u ↦ R_refl u.2
/-- `st.toTwoFrame` is transitive. -/
theorem toTwoFrame_isTrans {A : Set (Formula ℕ)} (st : SFStage A) (hS5 : S5AllAxioms ⊆ A) :
    (st.toTwoFrame hS5).toKripkeFrame.IsTrans := fun _ _ _ h1 h2 ↦ R_trans h1 h2

/-- Stage inclusion order: `st₁ ≤ st₂` iff `pts` and `rgen` both grow monotonically. -/
def Le {A : Set (Formula ℕ)} (st₁ st₂ : SFStage A) : Prop :=
  st₁.pts ⊆ st₂.pts ∧ ∀ x y : MaxConsistent A, st₁.rgen x y → st₂.rgen x y
/-- Definitional expansion of `SFStage.Le`. -/
lemma le_def {A : Set (Formula ℕ)} (st₁ st₂ : SFStage A) :
    st₁.Le st₂ = (st₁.pts ⊆ st₂.pts ∧ ∀ x y : MaxConsistent A, st₁.rgen x y → st₂.rgen x y) := rfl
/-- Reflexivity of `SFStage.Le`. -/
theorem le_refl {A : Set (Formula ℕ)} (st : SFStage A) : st.Le st := ⟨Set.Subset.rfl, fun _ _ h ↦ h⟩
/-- Transitivity of `SFStage.Le`. -/
theorem le_trans {A : Set (Formula ℕ)} {st₁ st₂ st₃ : SFStage A} (h1 : st₁.Le st₂)
    (h2 : st₂.Le st₃) : st₁.Le st₃ := ⟨h1.1.trans h2.1, fun _ _ h ↦ h2.2 _ _ (h1.2 _ _ h)⟩

private lemma reflTransGen_mono {α : Type*} {r₁ r₂ : α → α → Prop}
    (hr : ∀ a b, r₁ a b → r₂ a b) {x y : α} (h : Relation.ReflTransGen r₁ x y) :
    Relation.ReflTransGen r₂ x y := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (hr _ _ hbc)

/-- Monotonicity of `SFStage.R` under `SFStage.Le`. -/
theorem Le.R_mono {A : Set (Formula ℕ)} {st₁ st₂ : SFStage A} (h : st₁.Le st₂)
    {x y : MaxConsistent A} (hR : st₁.R x y) : st₂.R x y :=
  ⟨h.1 hR.1, h.1 hR.2.1, reflTransGen_mono h.2 hR.2.2⟩
/-- Monotonicity of `SFStage.E` under `SFStage.Le`. -/
theorem Le.E_mono {A : Set (Formula ℕ)} {st₁ st₂ : SFStage A} (h : st₁.Le st₂)
    {x y : MaxConsistent A} (hE : st₁.E x y) : st₂.E x y := ⟨h.1 hE.1, h.1 hE.2.1, hE.2.2⟩

/-- Countable union `SFStage.iUnion f` of an `ℕ`-indexed sequence of stages. -/
def iUnion {A : Set (Formula ℕ)} (f : ℕ → SFStage A) : SFStage A where
  pts := ⋃ n : ℕ, (f n).pts; rgen x y := ∃ n : ℕ, (f n).rgen x y
/-- Definitional expansion of `SFStage.iUnion`. -/
lemma iUnion_def {A : Set (Formula ℕ)} (f : ℕ → SFStage A) :
    SFStage.iUnion f = ⟨⋃ n : ℕ, (f n).pts, fun x y ↦ ∃ n : ℕ, (f n).rgen x y⟩ := rfl
/-- Each stage `f n` embeds into `SFStage.iUnion f`. -/
theorem le_iUnion {A : Set (Formula ℕ)} (f : ℕ → SFStage A) (n : ℕ) :
    (f n).Le (SFStage.iUnion f) := ⟨Set.subset_iUnion (fun m ↦ (f m).pts) n, fun _ _ h ↦ ⟨n, h⟩⟩

/-- Order-monotonicity along an `ℕ`-chain of stages. -/
lemma le_of_mono_nat {A : Set (Formula ℕ)} {f : ℕ → SFStage A}
    (hmono : ∀ n : ℕ, (f n).Le (f (n + 1))) : ∀ {m n : ℕ}, m ≤ n → (f m).Le (f n) := by
  intro m n hmn; induction n with
  | zero => exact (Nat.eq_zero_of_le_zero hmn) ▸ le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hmono n)
    · exact le_refl _

/-- In a monotone sequence, `(iUnion f).R` coincides with the union of `(f n).R`. -/
theorem iUnion_R_iff {A : Set (Formula ℕ)} {f : ℕ → SFStage A}
    (hmono : ∀ n : ℕ, (f n).Le (f (n + 1)))
    (hmem : ∀ n x y, (f n).rgen x y → x ∈ (f n).pts ∧ y ∈ (f n).pts)
    {x y : MaxConsistent A} : (SFStage.iUnion f).R x y ↔ ∃ n : ℕ, (f n).R x y := by
  constructor
  · rintro ⟨hx, -, hrt⟩; induction hrt with
    | refl => obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; exact ⟨n, R_refl hxn⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n₁, hn₁⟩ := ih; obtain ⟨n₂, hn₂⟩ := hbc
      refine ⟨max n₁ n₂, R_trans ((le_of_mono_nat hmono (le_max_left n₁ n₂)).R_mono hn₁) ?_⟩
      have hle := le_of_mono_nat hmono (le_max_right n₁ n₂)
      exact R_of_rgen (hle.1 (hmem n₂ b c hn₂).1) (hle.1 (hmem n₂ b c hn₂).2) (hle.2 b c hn₂)
  · rintro ⟨n, hn⟩; exact (le_iUnion f n).R_mono hn

/-- Core invariants preserved by every step of the selective filtration construction. -/
structure Valid (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A) : Prop where
  /-- The selected point set is countable. -/
  pts_countable : st.pts.Countable
  /-- Every selected point is strongly maximal in some definable subset. -/
  pts_smax : ∀ x ∈ st.pts, ∃ U, IsDefinable A U ∧ x ∈ smaxSet A U
  /-- Every selected point is maximal in `E[V] ∩ typeSet A S x` for some definable `V`. -/
  pts_passive : ∀ x ∈ st.pts, ∃ V, IsDefinable A V ∧ x ∈ canonicalEImage A V ∧
    x ∈ maxSet A (canonicalEImage A V ∩ typeSet A S x)
  /-- Both endpoints of every generating edge lie in `st.pts`. -/
  rgen_mem : ∀ x y, st.rgen x y → x ∈ st.pts ∧ y ∈ st.pts
  /-- Every generating edge is a canonical `Q`-edge. -/
  rgen_Q : ∀ x y, st.rgen x y → canonicalQ A x y
  /-- Every generating edge preserves `Formula.box χ` forward for `Formula.box χ ∈ S`. -/
  rgen_box_forth : ∀ x y, st.rgen x y → ∀ χ : Formula ℕ,
    Formula.box χ ∈ S → Formula.box χ ∈ x.carrier → Formula.box χ ∈ y.carrier
  /-- Intra-cluster generating edges are canonical `R`-edges and break `simS` when proper. -/
  rgen_horz_spec : ∀ x y, st.rgen x y → canonicalE A x y →
    canonicalR A x y ∧ (x ≠ y → ¬ simS A S x y)
  /-- Every inter-cluster generating edge lies in the transitive closure of `VertCluster A S`. -/
  rgen_inter_vert : ∀ x y, st.rgen x y → ¬ canonicalE A x y →
    Relation.TransGen (VertCluster A S) x y

/-- Every valid stage has a countable world type. -/
theorem Valid.countable_world {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : SFStage A}
    (hst : st.Valid A S) (hS5 : S5AllAxioms ⊆ A) : Countable (st.toTwoFrame hS5).World :=
  hst.pts_countable.to_subtype

/-- In a valid stage, `st.R x y` implies `canonicalQ A x y`. -/
theorem Valid.R_Q {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) :
    canonicalQ A x y := by
  rcases hxy with ⟨-, -, hrt⟩; induction hrt with
  | refl => exact canonicalQ_of_R (hS5_of_mgrzb hA) (canonicalR_refl (hT_of_mgrzb hA) x)
  | tail _ hbc ih =>
    exact canonicalQ_trans (hS5_of_mgrzb hA) (hL_of_mgrzb hA) (h4_of_mgrzb hA) ih
      (hst.rgen_Q _ _ hbc)

/-- In a valid stage, `st.R` preserves `Formula.box χ` forward for `Formula.box χ ∈ S`. -/
theorem Valid.R_box_forth {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : SFStage A}
    (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) {χ : Formula ℕ}
    (hχS : Formula.box χ ∈ S) (hχx : Formula.box χ ∈ x.carrier) : Formula.box χ ∈ y.carrier := by
  rcases hxy with ⟨-, -, hrt⟩; induction hrt with
  | refl => exact hχx | tail _ hbc ih => exact hst.rgen_box_forth _ _ hbc χ hχS ih

private lemma valid_rt_canonicalR_and_E_of_Q {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} (hst : st.Valid A S) {x y : MaxConsistent A}
    (hx : x ∈ st.pts) (hrt : Relation.ReflTransGen st.rgen x y) (hyx : canonicalQ A y x) :
    canonicalR A x y ∧ canonicalE A x y := by
  have hS5 := hS5_of_mgrzb hA; have hL := hL_of_mgrzb hA
  have hGrz := hGrz_of_mgrzb hA; have h4 := h4_of_mgrzb hA; have hE := equivalence_canonicalE hS5
  obtain ⟨U, hU, hxU⟩ := hst.pts_smax x hx; induction hrt with
  | refl => exact ⟨canonicalR_refl (hT_of_mgrzb hA) x, hE.refl x⟩
  | @tail b c _ hbc ih =>
    have hbcQ := hst.rgen_Q b c hbc
    obtain ⟨hxbR, hxbE⟩ := ih (canonicalQ_trans hS5 hL h4 hbcQ hyx)
    have hxcE := canonicalE_of_canonicalQ_antisymm_of_mem_smaxSet hS5 hL hGrz hU hxU
      (canonicalQ_trans hS5 hL h4 (canonicalQ_of_R hS5 hxbR) hbcQ) hyx
    exact ⟨canonicalR_trans h4 hxbR (hst.rgen_horz_spec b c hbc (hE.trans (hE.symm hxbE) hxcE)).1,
      hxcE⟩

/-- Intra-cluster `st.R` implies canonical `canonicalR`. -/
theorem Valid.R_canonicalR_of_E {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} (hst : st.Valid A S) {x y : MaxConsistent A}
    (hxy : st.R x y) (hE : canonicalE A x y) : canonicalR A x y := by
  have hS5 := hS5_of_mgrzb hA
  exact (valid_rt_canonicalR_and_E_of_Q hA hst hxy.1 hxy.2.2 (canonicalQ_comp_E hS5
    (canonicalQ_of_R hS5 (canonicalR_refl (hT_of_mgrzb hA) y))
    ((equivalence_canonicalE hS5).symm hE))).1

/-- Dichotomy of `st.R`: intra-cluster `canonicalR ∧ canonicalE` or inter-cluster `canonicalQ`. -/
theorem Valid.R_dichotomy {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) :
    (canonicalR A x y ∧ canonicalE A x y) ∨ (canonicalQ A x y ∧ ¬ canonicalE A x y) := by
  by_cases hE : canonicalE A x y
  · exact Or.inl ⟨hst.R_canonicalR_of_E hA hxy hE, hE⟩
  · exact Or.inr ⟨hst.R_Q hA hxy, hE⟩

/-- Inter-cluster `st.R` lies in `Relation.TransGen (VertCluster A S)`. -/
theorem Valid.R_inter_vert {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y)
    (hnE : ¬ canonicalE A x y) : Relation.TransGen (VertCluster A S) x y := by
  have hS5 := hS5_of_mgrzb hA; have hE := equivalence_canonicalE hS5
  rcases hxy with ⟨-, -, hrt⟩; induction hrt with
  | refl => exact False.elim (hnE (hE.refl x))
  | @tail b c _ hbc ih =>
    by_cases hxbE : canonicalE A x b
    · exact transGen_vertCluster_of_E_left hS5 hxbE
        (hst.rgen_inter_vert b c hbc fun hbcE ↦ hnE (hE.trans hxbE hbcE))
    · have hxb_v := ih hxbE; by_cases hbcE : canonicalE A b c
      · exact transGen_vertCluster_of_E_right hS5 hxb_v hbcE
      · exact hxb_v.trans (hst.rgen_inter_vert b c hbc hbcE)

private lemma exists_rgen_ne_of_rt_ne {A : Set (Formula ℕ)}
    {r : MaxConsistent A → MaxConsistent A → Prop} {x y : MaxConsistent A}
    (hrt : Relation.ReflTransGen r x y) (hne : x ≠ y) :
    ∃ z : MaxConsistent A, r x z ∧ x ≠ z ∧ Relation.ReflTransGen r z y := by
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hne rfl)
  | @head a b hab hby ih =>
    by_cases heq : a = b
    · subst heq; exact ih hne
    · exact ⟨b, hab, heq, hby⟩

/-- Non-return property inside an `E`-cluster from a proper generating edge. -/
theorem Valid.not_simS_of_rgen_ne_of_R {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} (hst : st.Valid A S) {x z y : MaxConsistent A}
    (hxz : st.rgen x z) (hne : x ≠ z) (hzy : st.R z y) (hxyE : canonicalE A x y) :
    ¬ simS A S x y := by
  intro hsim; have hS5 := hS5_of_mgrzb hA; have hL := hL_of_mgrzb hA
  have hGrz := hGrz_of_mgrzb hA; have hE := equivalence_canonicalE hS5
  have hx : x ∈ st.pts := (hst.rgen_mem x z hxz).1
  obtain ⟨U, hU, hxU⟩ := hst.pts_smax x hx
  have hxzE := canonicalE_of_canonicalQ_antisymm_of_mem_smaxSet hS5 hL hGrz hU hxU
    (hst.rgen_Q x z hxz) (canonicalQ_comp_E hS5 (hst.R_Q hA hzy) (hE.symm hxyE))
  obtain ⟨hxzR, hnotSim⟩ := hst.rgen_horz_spec x z hxz hxzE
  have hzyR := hst.R_canonicalR_of_E hA hzy (hE.trans (hE.symm hxzE) hxyE)
  obtain ⟨V, hV, ⟨v, hvV, hvx⟩, hxMax⟩ := hst.pts_passive x hx
  exact hnotSim hne (not_exit_and_reenter_maxSet hGrz
    ((hV.canonicalEImage hS5).inter (isDefinable_typeSet A S x)) hxMax hxzR hzyR
    ⟨⟨v, hvV, hE.trans hvx hxyE⟩, hsim⟩).2

/-- Distinct intra-cluster `st.R`-related worlds cannot be `simS`-equivalent. -/
theorem Valid.not_simS_of_R_ne_of_E {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} (hst : st.Valid A S) {x y : MaxConsistent A}
    (hxy : st.R x y) (hne : x ≠ y) (hxyE : canonicalE A x y) : ¬ simS A S x y := by
  obtain ⟨z, hxz, hnez, hzy⟩ := exists_rgen_ne_of_rt_ne hxy.2.2 hne
  exact hst.not_simS_of_rgen_ne_of_R hA hxz hnez ⟨(hst.rgen_mem x z hxz).2, hxy.2.1, hzy⟩ hxyE

/-- `st.R` is antisymmetric on any valid stage. -/
theorem Valid.R_antisymm {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} (hst : st.Valid A S) {x y : MaxConsistent A}
    (hxy : st.R x y) (hyx : st.R y x) : x = y := by
  by_contra hne; obtain ⟨z, hxz, hnez, hzy⟩ := exists_rgen_ne_of_rt_ne hxy.2.2 hne
  exact hst.not_simS_of_rgen_ne_of_R hA hxz hnez
    (R_trans ⟨(hst.rgen_mem x z hxz).2, hxy.2.1, hzy⟩ hyx)
    ((equivalence_canonicalE (hS5_of_mgrzb hA)).refl x) (simS_refl A S x)

/-- `st.toTwoFrame` is antisymmetric on any valid stage. -/
theorem Valid.toTwoFrame_isAntisymm {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} (hst : st.Valid A S) :
    (st.toTwoFrame (hS5_of_mgrzb hA)).toKripkeFrame.IsAntisymm :=
  fun _ _ hxy hyx ↦ Subtype.ext (hst.R_antisymm hA hxy hyx)

/-- Under `MPlusGrzBAxioms ⊆ A`, every valid stage has clean `E`-clusters. -/
theorem Valid.hasCleanClusters_of_mplusgrzb {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    (hPlus : MPlusGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)} {st : SFStage A}
    (hst : st.Valid A S) : (st.toTwoFrame (hS5_of_mgrzb hA)).HasCleanClusters := by
  intro u v huvE huvR; obtain ⟨U, hU, hvU⟩ := hst.pts_smax v.1 v.2
  exact Subtype.ext (eq_of_canonicalE_of_canonicalR_of_smaxSet (hS5_of_mgrzb hA) (hL_of_mgrzb hA)
    (hGrz_of_mgrzb hA) (hCas_of_mplusgrzb hPlus) hU hvU huvE (hst.R_canonicalR_of_E hA huvR huvE))

/-- Directed countable unions preserve `SFStage.Valid`. -/
theorem Valid.iUnion {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {f : ℕ → SFStage A}
    (hf : ∀ n : ℕ, (f n).Valid A S) : (SFStage.iUnion f).Valid A S where
  pts_countable := Set.countable_iUnion fun n ↦ (hf n).pts_countable
  pts_smax := fun x hx ↦ by obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; exact (hf n).pts_smax x hxn
  pts_passive := fun x hx ↦ by
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; exact (hf n).pts_passive x hxn
  rgen_mem := fun x y ⟨n, hxy⟩ ↦
    ⟨Set.mem_iUnion.mpr ⟨n, ((hf n).rgen_mem x y hxy).1⟩,
     Set.mem_iUnion.mpr ⟨n, ((hf n).rgen_mem x y hxy).2⟩⟩
  rgen_Q := fun x y ⟨n, hxy⟩ ↦ (hf n).rgen_Q x y hxy
  rgen_box_forth := fun x y ⟨n, hxy⟩ ↦ (hf n).rgen_box_forth x y hxy
  rgen_horz_spec := fun x y ⟨n, hxy⟩ ↦ (hf n).rgen_horz_spec x y hxy
  rgen_inter_vert := fun x y ⟨n, hxy⟩ ↦ (hf n).rgen_inter_vert x y hxy

end SFStage
end Stages

/-! ### Atomic Steps: Initial, $\exists$, Horizontal/Vertical $\Diamond$, `(LC)`, `(RC)` -/

section AtomicSteps

/-- Existence of an initial strongly maximal point refuting `φ`. -/
lemma exists_initPoint {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {φ : Formula ℕ}
    (hφ : ¬ Derives A φ) : ∃ x : MaxConsistent A, x ∈ smaxSet A (canonicalTruthSet A φ.neg) := by
  obtain ⟨x₁, hx₁⟩ := exists_maxConsistent_not_mem hφ
  obtain ⟨x₀, hx₀, -⟩ := exists_canonicalQ_mem_smaxSet (hS5_of_mgrzb hA) (hL_of_mgrzb hA)
    (hGrz_of_mgrzb hA) (isDefinable_canonicalTruthSet A φ.neg) ((x₁.neg_mem_iff φ).mpr hx₁)
  exact ⟨x₀, hx₀⟩

/-- Initial strongly maximal refutation point $x_0 \in \mathrm{smax}\, v(\neg \varphi)$. -/
noncomputable def sfInitPoint (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : MaxConsistent A := (exists_initPoint hA hφ).choose
/-- Definitional expansion of `sfInitPoint`. -/
lemma sfInitPoint_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : sfInitPoint A hA φ hφ = (exists_initPoint hA hφ).choose := rfl
/-- `sfInitPoint` belongs to `smaxSet A (canonicalTruthSet A φ.neg)`. -/
theorem sfInitPoint_spec (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : sfInitPoint A hA φ hφ ∈ smaxSet A (canonicalTruthSet A φ.neg) := by
  rw [sfInitPoint_def]; exact (exists_initPoint hA hφ).choose_spec
/-- `φ` does not belong to `sfInitPoint`. -/
theorem not_mem_sfInitPoint (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : φ ∉ (sfInitPoint A hA φ hφ).carrier :=
  ((sfInitPoint A hA φ hφ).neg_mem_iff φ).mp (sfInitPoint_spec A hA φ hφ).1.1

/-- Stage 0 of the selective filtration: singleton `{sfInitPoint}` with no generating edges. -/
noncomputable def sfInitStage (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : SFStage A where pts := {sfInitPoint A hA φ hφ}; rgen _ _ := False
/-- Definitional expansion of `sfInitStage`. -/
lemma sfInitStage_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    sfInitStage A hA φ hφ = ⟨{sfInitPoint A hA φ hφ}, fun _ _ ↦ False⟩ := rfl
/-- `sfInitStage` is valid. -/
theorem sfInitStage_valid (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfInitStage A hA φ hφ).Valid A φ.subformulas where
  pts_countable := Set.countable_singleton _
  pts_smax := fun x hx ↦ by
    rw [sfInitStage_def] at hx; simp only [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨_, isDefinable_canonicalTruthSet A φ.neg, sfInitPoint_spec A hA φ hφ⟩
  pts_passive := fun x hx ↦ by
    rw [sfInitStage_def] at hx; simp only [Set.mem_singleton_iff] at hx; subst hx
    exact passive_of_maxSet_neg (hS5_of_mgrzb hA) (Formula.self_mem_subformulas φ)
      (sfInitPoint_spec A hA φ hφ).1
  rgen_mem := fun _ _ h ↦ False.elim h; rgen_Q := fun _ _ h ↦ False.elim h
  rgen_box_forth := fun _ _ h ↦ False.elim h; rgen_horz_spec := fun _ _ h ↦ False.elim h
  rgen_inter_vert := fun _ _ h ↦ False.elim h

/-- Condition for adding an $\exists$-witness for `Formula.all χ ∈ S` at `t ∈ st.pts`. -/
def ExStepCond (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A)
    (t : MaxConsistent A) (χ : Formula ℕ) : Prop :=
  t ∈ st.pts ∧ Formula.all χ ∈ S ∧ Formula.all χ ∉ t.carrier ∧ χ ∈ t.carrier ∧
    ∃ U, IsDefinable A U ∧ t ∈ smaxSet A U
/-- Definitional expansion of `ExStepCond`. -/
lemma exStepCond_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A)
    (t : MaxConsistent A) (χ : Formula ℕ) :
    ExStepCond A S st t χ = (t ∈ st.pts ∧ Formula.all χ ∈ S ∧ Formula.all χ ∉ t.carrier ∧
      χ ∈ t.carrier ∧ ∃ U, IsDefinable A U ∧ t ∈ smaxSet A U) := rfl

/-- Existence of an $\exists$-witness for `ExStepCond`. -/
lemma exists_exWitness_of_cond {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} {t : MaxConsistent A} {χ : Formula ℕ}
    (h : ExStepCond A S st t χ) :
    ∃ w : MaxConsistent A, canonicalE A w t ∧
      ∃ U, IsDefinable A U ∧ w ∈ smaxSet A (canonicalEImage A U ∩ canonicalTruthSet A χ.neg) := by
  obtain ⟨U, hU, htU⟩ := h.2.2.2.2
  obtain ⟨w, hw, hwt⟩ := exists_horzWitness (hS5_of_mgrzb hA) (hL_of_mgrzb hA) (hGrz_of_mgrzb hA)
    hU htU ((neg_ex_mem_iff_all_notMem t χ).mpr h.2.2.1)
  exact ⟨w, hwt, U, hU, hw⟩

/-- Chosen $\exists$-witness for `ExStepCond`. -/
noncomputable def exWitness {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} {t : MaxConsistent A} {χ : Formula ℕ}
    (h : ExStepCond A S st t χ) : MaxConsistent A := (exists_exWitness_of_cond hA h).choose

/-- The $\exists$-step: adjoins $\exists$-witnesses for all `Formula.all χ ∈ S` falsified at
`st.pts`. -/
noncomputable def sfExStep (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : SFStage A) : SFStage A where
  pts := st.pts ∪ {w | ∃ (t : MaxConsistent A) (χ : Formula ℕ) (h : ExStepCond A S st t χ),
    w = exWitness hA h}
  rgen := st.rgen
/-- Definitional expansion of `sfExStep`. -/
lemma sfExStep_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : SFStage A) : sfExStep A hA S st =
      ⟨st.pts ∪ {w | ∃ (t : MaxConsistent A) (χ : Formula ℕ) (h : ExStepCond A S st t χ),
        w = exWitness hA h}, st.rgen⟩ := rfl
/-- `sfExStep` extends `st`. -/
theorem sfExStep_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : SFStage A) : st.Le (sfExStep A hA S st) := ⟨Set.subset_union_left, fun _ _ h ↦ h⟩

private lemma valid_extend {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : SFStage A}
    (hst : st.Valid A S) {P : Set (MaxConsistent A)} {E : MaxConsistent A → MaxConsistent A → Prop}
    (hP_cnt : P.Countable)
    (hP_smax : ∀ x ∈ P, ∃ U, IsDefinable A U ∧ x ∈ smaxSet A U)
    (hP_pass : ∀ x ∈ P, ∃ V, IsDefinable A V ∧ x ∈ canonicalEImage A V ∧
      x ∈ maxSet A (canonicalEImage A V ∩ typeSet A S x))
    (hE_mem : ∀ x y, E x y → x ∈ st.pts ∪ P ∧ y ∈ st.pts ∪ P)
    (hE_Q : ∀ x y, E x y → canonicalQ A x y)
    (hE_box : ∀ x y, E x y → ∀ χ : Formula ℕ,
      Formula.box χ ∈ S → Formula.box χ ∈ x.carrier → Formula.box χ ∈ y.carrier)
    (hE_horz : ∀ x y, E x y → canonicalE A x y → canonicalR A x y ∧ (x ≠ y → ¬ simS A S x y))
    (hE_vert : ∀ x y, E x y → ¬ canonicalE A x y → Relation.TransGen (VertCluster A S) x y) :
    SFStage.Valid A S ⟨st.pts ∪ P, fun x y ↦ st.rgen x y ∨ E x y⟩ where
  pts_countable := hst.pts_countable.union hP_cnt
  pts_smax := fun x hx ↦ hx.elim (hst.pts_smax x) (hP_smax x)
  pts_passive := fun x hx ↦ hx.elim (hst.pts_passive x) (hP_pass x)
  rgen_mem := fun x y h ↦ h.elim (fun hab ↦ ⟨Or.inl (hst.rgen_mem x y hab).1,
    Or.inl (hst.rgen_mem x y hab).2⟩) (hE_mem x y)
  rgen_Q := fun x y h ↦ h.elim (hst.rgen_Q x y) (hE_Q x y)
  rgen_box_forth := fun x y h ↦ h.elim (hst.rgen_box_forth x y) (hE_box x y)
  rgen_horz_spec := fun x y h ↦ h.elim (hst.rgen_horz_spec x y) (hE_horz x y)
  rgen_inter_vert := fun x y h ↦ h.elim (hst.rgen_inter_vert x y) (hE_vert x y)

/-- `sfExStep` preserves `SFStage.Valid`. -/
theorem SFStage.Valid.exStep {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    (hS : Formula.IsSubformulaClosed S) {st : SFStage A} (hst : st.Valid A S) :
    (sfExStep A hA S st).Valid A S where
  pts_countable := hst.pts_countable.union
    (countable_exists_pair hst.pts_countable S.countable_toSet
      (fun _ _ h ↦ exWitness hA h) fun _ _ h ↦ ⟨h.1, hS.mem_of_all h.2.1⟩)
  pts_smax := fun _ hx ↦ hx.elim (hst.pts_smax _) fun hx ↦ by
    obtain ⟨_, _, h, rfl⟩ := hx
    obtain ⟨-, U, hU, hw⟩ := (exists_exWitness_of_cond hA h).choose_spec
    exact ⟨_, (hU.canonicalEImage (hS5_of_mgrzb hA)).inter (isDefinable_canonicalTruthSet A _), hw⟩
  pts_passive := fun _ hx ↦ hx.elim (hst.pts_passive _) fun hx ↦ by
    obtain ⟨_, χ, h, rfl⟩ := hx
    obtain ⟨-, U, hU, hw⟩ := (exists_exWitness_of_cond hA h).choose_spec
    refine ⟨U, hU, hw.1.1.1, mem_maxSet_of_subset hw.1 ⟨hw.1.1.1, simS_refl A S _⟩ ?_⟩
    rintro y ⟨hyU, hySim⟩; exact ⟨hyU, (y.neg_mem_iff χ).mpr (mt
      (hySim χ (hS.mem_of_all h.2.1)).mpr (((exWitness hA h).neg_mem_iff χ).mp hw.1.1.2))⟩
  rgen_mem := fun _ _ h ↦ ⟨Or.inl (hst.rgen_mem _ _ h).1, Or.inl (hst.rgen_mem _ _ h).2⟩
  rgen_Q := hst.rgen_Q
  rgen_box_forth := hst.rgen_box_forth
  rgen_horz_spec := hst.rgen_horz_spec
  rgen_inter_vert := hst.rgen_inter_vert

/-- Witness guarantee of `sfExStep`. -/
theorem sfExStep_witness {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} (hst : st.Valid A S) {t : MaxConsistent A} (ht : t ∈ st.pts) {χ : Formula ℕ}
    (hχS : Formula.all χ ∈ S) (hnot : Formula.all χ ∉ t.carrier) (hχt : χ ∈ t.carrier) :
    ∃ w ∈ (sfExStep A hA S st).pts, canonicalE A t w ∧ χ ∉ w.carrier := by
  have hcond : ExStepCond A S st t χ := ⟨ht, hχS, hnot, hχt, hst.pts_smax t ht⟩
  obtain ⟨hwt, U, -, hw⟩ := (exists_exWitness_of_cond hA hcond).choose_spec
  exact ⟨exWitness hA hcond, Or.inr ⟨t, χ, hcond, rfl⟩,
    (equivalence_canonicalE (hS5_of_mgrzb hA)).symm hwt,
    ((exWitness hA hcond).neg_mem_iff χ).mp hw.1.1.2⟩

/-- Horizontal $\Diamond$-witness predicate `(H)` for `y` and `Formula.box χ ∈ S`. -/
def HorzDiaWitness (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (χ : Formula ℕ) (u : MaxConsistent A) : Prop :=
  canonicalR A y u ∧ canonicalE A y u ∧
    u ∈ smaxSet A (vertTarget A (boxDiaSet S) y χ.neg) ∧ u ∈ maxSet A (canonicalTruthSet A χ.neg)
/-- Definitional expansion of `HorzDiaWitness`. -/
lemma horzDiaWitness_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (χ : Formula ℕ) (u : MaxConsistent A) :
    HorzDiaWitness A S y χ u = (canonicalR A y u ∧ canonicalE A y u ∧
      u ∈ smaxSet A (vertTarget A (boxDiaSet S) y χ.neg) ∧
      u ∈ maxSet A (canonicalTruthSet A χ.neg)) := rfl

/-- Condition for adding a horizontal $\Diamond$-witness for `Formula.box χ ∈ S` at `y`. -/
def HorzDiaCond (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A)
    (y : MaxConsistent A) (χ : Formula ℕ) : Prop :=
  y ∈ st.pts ∧ Formula.box χ ∈ S ∧ Formula.box χ ∉ y.carrier ∧ χ ∈ y.carrier ∧
    ∃ u : MaxConsistent A, HorzDiaWitness A S y χ u
/-- Definitional expansion of `HorzDiaCond`. -/
lemma horzDiaCond_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A)
    (y : MaxConsistent A) (χ : Formula ℕ) :
    HorzDiaCond A S st y χ = (y ∈ st.pts ∧ Formula.box χ ∈ S ∧ Formula.box χ ∉ y.carrier ∧
      χ ∈ y.carrier ∧ ∃ u : MaxConsistent A, HorzDiaWitness A S y χ u) := rfl

/-- Chosen horizontal $\Diamond$-witness for `HorzDiaCond`. -/
noncomputable def horzDiaPick {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {st : SFStage A} {y : MaxConsistent A} {χ : Formula ℕ} (h : HorzDiaCond A S st y χ) :
    MaxConsistent A := h.2.2.2.2.choose

/-- Horizontal $\Diamond$-step: adds intra-cluster $\Diamond$-witnesses and horizontal edges. -/
noncomputable def sfHorzDiaStep (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A) :
    SFStage A where
  pts := st.pts ∪ {u | ∃ (y : MaxConsistent A) (χ : Formula ℕ) (h : HorzDiaCond A S st y χ),
    u = horzDiaPick h}
  rgen a b := st.rgen a b ∨ ∃ (χ : Formula ℕ) (h : HorzDiaCond A S st a χ), b = horzDiaPick h
/-- Definitional expansion of `sfHorzDiaStep`. -/
lemma sfHorzDiaStep_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A) :
    sfHorzDiaStep A S st =
      ⟨st.pts ∪ {u | ∃ (y : MaxConsistent A) (χ : Formula ℕ) (h : HorzDiaCond A S st y χ),
          u = horzDiaPick h},
       fun a b ↦ st.rgen a b ∨ ∃ (χ : Formula ℕ) (h : HorzDiaCond A S st a χ),
          b = horzDiaPick h⟩ := rfl
/-- `sfHorzDiaStep` extends `st`. -/
theorem sfHorzDiaStep_le (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A) :
    st.Le (sfHorzDiaStep A S st) := ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

/-- `sfHorzDiaStep` preserves `SFStage.Valid`. -/
theorem SFStage.Valid.horzDiaStep {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} (hS : Formula.IsSubformulaClosed S) {st : SFStage A}
    (hst : st.Valid A S) : (sfHorzDiaStep A S st).Valid A S :=
  valid_extend hst
    (countable_exists_pair hst.pts_countable S.countable_toSet
      (fun _ _ h ↦ horzDiaPick h) fun _ _ h ↦ ⟨h.1, hS.mem_of_box h.2.1⟩)
    (fun _ hx ↦ by
      obtain ⟨y, _, h, rfl⟩ := hx
      exact ⟨_, isDefinable_vertTarget A (boxDiaSet S) y _, h.2.2.2.2.choose_spec.2.2.1⟩)
    (fun _ hx ↦ by
      obtain ⟨_, _, h, rfl⟩ := hx
      exact passive_of_maxSet_neg (hS5_of_mgrzb hA) (hS.mem_of_box h.2.1)
        h.2.2.2.2.choose_spec.2.2.2)
    (fun a _ h ↦ by obtain ⟨χ, h', rfl⟩ := h; exact ⟨Or.inl h'.1, Or.inr ⟨a, χ, h', rfl⟩⟩)
    (fun _ _ h ↦ by
      obtain ⟨_, h', rfl⟩ := h
      exact canonicalQ_of_R (hS5_of_mgrzb hA) h'.2.2.2.2.choose_spec.1)
    (fun _ _ h _ _ hγa ↦ by
      obtain ⟨_, h', rfl⟩ := h
      exact box_mem_of_canonicalR (h4_of_mgrzb hA) h'.2.2.2.2.choose_spec.1 hγa)
    (fun _ _ h _ ↦ by
      obtain ⟨χ, h', rfl⟩ := h
      exact ⟨h'.2.2.2.2.choose_spec.1, fun _ hsim ↦
        ((horzDiaPick h').neg_mem_iff χ).mp h'.2.2.2.2.choose_spec.2.2.2.1
          ((hsim χ (hS.mem_of_box h'.2.1)).mp h'.2.2.2.1)⟩)
    (fun _ _ h hnE ↦ by
      obtain ⟨_, h', rfl⟩ := h; exact False.elim (hnE h'.2.2.2.2.choose_spec.2.1))

/-- Vertical $\Diamond$-witness predicate `(V)` for `y` and `Formula.box χ ∈ S`. -/
def VertDiaWitness (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (χ : Formula ℕ) (z : MaxConsistent A) : Prop :=
  canonicalQ A y z ∧ ¬ canonicalE A y z ∧
    z ∈ smaxSet A (vertTarget A (boxDiaSet S) y χ.neg) ∧ z ∈ maxSet A (canonicalTruthSet A χ.neg)
/-- Definitional expansion of `VertDiaWitness`. -/
lemma vertDiaWitness_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (χ : Formula ℕ) (z : MaxConsistent A) :
    VertDiaWitness A S y χ z = (canonicalQ A y z ∧ ¬ canonicalE A y z ∧
      z ∈ smaxSet A (vertTarget A (boxDiaSet S) y χ.neg) ∧
      z ∈ maxSet A (canonicalTruthSet A χ.neg)) := rfl

/-- Condition for adding a vertical $\Diamond$-witness for `Formula.box χ ∈ S` at `y ∈ st.pts`. -/
def VertDiaCond (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A)
    (y : MaxConsistent A) (χ : Formula ℕ) : Prop :=
  y ∈ st.pts ∧ Formula.box χ ∈ S ∧ Formula.box χ ∉ y.carrier ∧ χ ∈ y.carrier ∧
    ¬ ∃ u : MaxConsistent A, HorzDiaWitness A S y χ u
/-- Definitional expansion of `VertDiaCond`. -/
lemma vertDiaCond_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : SFStage A)
    (y : MaxConsistent A) (χ : Formula ℕ) :
    VertDiaCond A S st y χ = (y ∈ st.pts ∧ Formula.box χ ∈ S ∧ Formula.box χ ∉ y.carrier ∧
      χ ∈ y.carrier ∧ ¬ ∃ u : MaxConsistent A, HorzDiaWitness A S y χ u) := rfl

/-- Existence of a vertical $\Diamond$-witness for `VertDiaCond`. -/
lemma exists_vertDiaWitness_of_cond {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} {y : MaxConsistent A} {χ : Formula ℕ}
    (h : VertDiaCond A S st y χ) : ∃ z : MaxConsistent A, VertDiaWitness A S y χ z := by
  have hS5 := hS5_of_mgrzb hA; have hE := equivalence_canonicalE hS5
  have hψnot : χ.neg ∉ y.carrier := fun hneg ↦ ((y.neg_mem_iff χ).mp hneg) h.2.2.2.1
  obtain ⟨z, hyzQ, -, hzSmax, hzMax, -, hIfE, -⟩ := exists_vertWitness hS5 (hL_of_mgrzb hA)
    (hGrz_of_mgrzb hA) (boxDiaSet S) y χ.neg (neg_dia_mem_boxDiaSet h.2.1)
    ((neg_dia_mem_iff_box_notMem y χ).mpr h.2.2.1) hψnot
  exact ⟨z, hyzQ, fun hyzE ↦ let ⟨u, huSmax, huMax, hyuR, huyE⟩ := hIfE hyzE
    h.2.2.2.2 ⟨u, hyuR, hE.symm huyE, huSmax, huMax⟩, hzSmax, hzMax⟩

/-- Chosen vertical $\Diamond$-witness for `VertDiaCond`. -/
noncomputable def vertDiaPick {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} {y : MaxConsistent A} {χ : Formula ℕ}
    (h : VertDiaCond A S st y χ) : MaxConsistent A := (exists_vertDiaWitness_of_cond hA h).choose

/-- Vertical $\Diamond$-step: adds inter-cluster $\Diamond$-witnesses and vertical edges. -/
noncomputable def sfVertDiaStep (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (st : SFStage A) : SFStage A where
  pts := st.pts ∪ {z | ∃ (y : MaxConsistent A) (χ : Formula ℕ) (h : VertDiaCond A S st y χ),
    z = vertDiaPick hA h}
  rgen a b := st.rgen a b ∨ ∃ (χ : Formula ℕ) (h : VertDiaCond A S st a χ), b = vertDiaPick hA h
/-- Definitional expansion of `sfVertDiaStep`. -/
lemma sfVertDiaStep_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : SFStage A) : sfVertDiaStep A hA S st =
      ⟨st.pts ∪ {z | ∃ (y : MaxConsistent A) (χ : Formula ℕ) (h : VertDiaCond A S st y χ),
          z = vertDiaPick hA h},
       fun a b ↦ st.rgen a b ∨ ∃ (χ : Formula ℕ) (h : VertDiaCond A S st a χ),
          b = vertDiaPick hA h⟩ := rfl
/-- `sfVertDiaStep` extends `st`. -/
theorem sfVertDiaStep_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : SFStage A) : st.Le (sfVertDiaStep A hA S st) :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

/-- `sfVertDiaStep` preserves `SFStage.Valid`. -/
theorem SFStage.Valid.vertDiaStep {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} (hS : Formula.IsSubformulaClosed S) {st : SFStage A}
    (hst : st.Valid A S) : (sfVertDiaStep A hA S st).Valid A S :=
  valid_extend hst
    (countable_exists_pair hst.pts_countable S.countable_toSet
      (fun _ _ h ↦ vertDiaPick hA h) fun _ _ h ↦ ⟨h.1, hS.mem_of_box h.2.1⟩)
    (fun _ hx ↦ by
      obtain ⟨y, _, h, rfl⟩ := hx
      exact ⟨_, isDefinable_vertTarget A (boxDiaSet S) y _,
        (exists_vertDiaWitness_of_cond hA h).choose_spec.2.2.1⟩)
    (fun _ hx ↦ by
      obtain ⟨_, _, h, rfl⟩ := hx
      exact passive_of_maxSet_neg (hS5_of_mgrzb hA) (hS.mem_of_box h.2.1)
        (exists_vertDiaWitness_of_cond hA h).choose_spec.2.2.2)
    (fun a _ h ↦ by obtain ⟨χ, h', rfl⟩ := h; exact ⟨Or.inl h'.1, Or.inr ⟨a, χ, h', rfl⟩⟩)
    (fun _ _ h ↦ by
      obtain ⟨_, h', rfl⟩ := h; exact (exists_vertDiaWitness_of_cond hA h').choose_spec.1)
    (fun a _ h γ hγS hγa ↦ by
      obtain ⟨_, h', rfl⟩ := h
      exact not_not.mp (mt (neg_dia_mem_iff_box_notMem (vertDiaPick hA h') γ).mpr
        ((exists_vertDiaWitness_of_cond hA h').choose_spec.2.2.1.1.1.2 γ.neg
          (neg_dia_mem_boxDiaSet hγS) (mt (neg_dia_mem_iff_box_notMem a γ).mp (not_not.mpr hγa)))))
    (fun _ _ h habE ↦ by
      obtain ⟨_, h', rfl⟩ := h
      exact False.elim ((exists_vertDiaWitness_of_cond hA h').choose_spec.2.1 habE))
    (fun a _ h _ ↦ by
      obtain ⟨χ, h', rfl⟩ := h; have hE := equivalence_canonicalE (hS5_of_mgrzb hA)
      obtain ⟨habQ, hab_nE, hzSmax, -⟩ := (exists_vertDiaWitness_of_cond hA h').choose_spec
      refine Relation.TransGen.single ⟨a, vertDiaPick hA h', hE.refl a, hE.refl _,
        hab_nE, habQ, fun t hzt hznE hsim ↦ hznE (hzSmax.2 t ?_ hzt)⟩
      have hsim' := simS_boxDiaSet_of_simS hsim
      exact ⟨(hsim' χ.neg.dia (neg_dia_mem_boxDiaSet h'.2.1)).mpr
        ((neg_dia_mem_iff_box_notMem a χ).mpr h'.2.2.1),
        fun α hαS hαa hαt ↦ hαa ((hsim' α.dia hαS).mp hαt)⟩)

/-- Combined horizontal/vertical $\Diamond$-witness guarantee. -/
theorem sfDiaStep_witness {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} {y : MaxConsistent A} (hy : y ∈ st.pts) {χ : Formula ℕ}
    (hχS : Formula.box χ ∈ S) (hnot : Formula.box χ ∉ y.carrier) (hχy : χ ∈ y.carrier) :
    let st' := sfVertDiaStep A hA S (sfHorzDiaStep A S st)
    ∃ w ∈ st'.pts, st'.R y w ∧ χ ∉ w.carrier := by
  intro st'; by_cases hH : ∃ u : MaxConsistent A, HorzDiaWitness A S y χ u
  · have hcond : HorzDiaCond A S st y χ := ⟨hy, hχS, hnot, hχy, hH⟩
    have hmem : horzDiaPick hcond ∈ (sfHorzDiaStep A S st).pts := Or.inr ⟨y, χ, hcond, rfl⟩
    have hle := sfVertDiaStep_le A hA S (sfHorzDiaStep A S st)
    exact ⟨horzDiaPick hcond, hle.1 hmem,
      hle.R_mono (SFStage.R_of_rgen (Or.inl hy) hmem (Or.inr ⟨χ, hcond, rfl⟩)),
      ((horzDiaPick hcond).neg_mem_iff χ).mp hcond.2.2.2.2.choose_spec.2.2.2.1⟩
  · have hy1 : y ∈ (sfHorzDiaStep A S st).pts := Or.inl hy
    have hcond : VertDiaCond A S (sfHorzDiaStep A S st) y χ := ⟨hy1, hχS, hnot, hχy, hH⟩
    have hmem : vertDiaPick hA hcond ∈ st'.pts := Or.inr ⟨y, χ, hcond, rfl⟩
    exact ⟨vertDiaPick hA hcond, hmem, SFStage.R_of_rgen (Or.inl hy1) hmem (Or.inr ⟨χ, hcond, rfl⟩),
      ((vertDiaPick hA hcond).neg_mem_iff χ).mp
        (exists_vertDiaWitness_of_cond hA hcond).choose_spec.2.2.2.1⟩

/-- Condition for adding a left-commutativity `(LC)` witness for `(t, w)` in `st`. -/
def LCommCond (A : Set (Formula ℕ)) (st : SFStage A) (t w : MaxConsistent A) : Prop :=
  t ∈ st.pts ∧ w ∈ st.pts ∧ ¬ canonicalE A t w ∧
    (∃ u ∈ st.pts, canonicalE A t u ∧ st.R u w) ∧
    canonicalQ A t w ∧ ∃ U, IsDefinable A U ∧ w ∈ smaxSet A U
/-- Definitional expansion of `LCommCond`. -/
lemma lCommCond_def (A : Set (Formula ℕ)) (st : SFStage A) (t w : MaxConsistent A) :
    LCommCond A st t w = (t ∈ st.pts ∧ w ∈ st.pts ∧ ¬ canonicalE A t w ∧
      (∃ u ∈ st.pts, canonicalE A t u ∧ st.R u w) ∧
      canonicalQ A t w ∧ ∃ U, IsDefinable A U ∧ w ∈ smaxSet A U) := rfl

/-- Existence of a left-commutativity witness for `LCommCond`. -/
lemma exists_lCommWitness_of_cond {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {st : SFStage A} {t w : MaxConsistent A} (h : LCommCond A st t w) :
    ∃ s : MaxConsistent A, canonicalR A t s ∧ canonicalE A s w ∧
      ∃ U, IsDefinable A U ∧ s ∈ smaxSet A (canonicalEImage A U) := by
  obtain ⟨U, hU, hwU⟩ := h.2.2.2.2.2
  obtain ⟨s, hs, hts, hsw⟩ := exists_lCommWitness (hS5_of_mgrzb hA) (hL_of_mgrzb hA)
    (hGrz_of_mgrzb hA) hU h.2.2.2.2.1 hwU
  exact ⟨s, hts, hsw, U, hU, hs⟩

/-- Chosen left-commutativity witness for `LCommCond`. -/
noncomputable def lCommPick {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {st : SFStage A} {t w : MaxConsistent A} (h : LCommCond A st t w) : MaxConsistent A :=
  (exists_lCommWitness_of_cond hA h).choose

/-- Left commutativity `(LC)` step: closes all inter-cluster `(LC)` instances in `st`. -/
noncomputable def sfLCommStep (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (st : SFStage A) :
    SFStage A where
  pts := st.pts ∪ {s | ∃ (t w : MaxConsistent A) (h : LCommCond A st t w), s = lCommPick hA h}
  rgen a b := st.rgen a b ∨ ∃ (w : MaxConsistent A) (h : LCommCond A st a w), b = lCommPick hA h
/-- Definitional expansion of `sfLCommStep`. -/
lemma sfLCommStep_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (st : SFStage A) :
    sfLCommStep A hA st =
      ⟨st.pts ∪ {s | ∃ (t w : MaxConsistent A) (h : LCommCond A st t w), s = lCommPick hA h},
       fun a b ↦ st.rgen a b ∨ ∃ (w : MaxConsistent A) (h : LCommCond A st a w),
          b = lCommPick hA h⟩ := rfl
/-- `sfLCommStep` extends `st`. -/
theorem sfLCommStep_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (st : SFStage A) :
    st.Le (sfLCommStep A hA st) := ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

/-- `sfLCommStep` preserves `SFStage.Valid`. -/
theorem SFStage.Valid.lCommStep {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} (hst : st.Valid A S) :
    (sfLCommStep A hA st).Valid A S :=
  valid_extend hst
    (countable_exists_pair hst.pts_countable hst.pts_countable
      (fun _ _ h ↦ lCommPick hA h) fun _ _ h ↦ ⟨h.1, h.2.1⟩)
    (fun _ hx ↦ by
      obtain ⟨_, _, h, rfl⟩ := hx
      obtain ⟨-, -, U, hU, hs⟩ := (exists_lCommWitness_of_cond hA h).choose_spec
      exact ⟨_, hU.canonicalEImage (hS5_of_mgrzb hA), hs⟩)
    (fun _ hx ↦ by
      obtain ⟨_, _, h, rfl⟩ := hx
      obtain ⟨-, -, U, hU, hs⟩ := (exists_lCommWitness_of_cond hA h).choose_spec
      exact ⟨U, hU, hs.1.1, mem_maxSet_of_subset hs.1 ⟨hs.1.1, simS_refl A S _⟩
        Set.inter_subset_left⟩)
    (fun a _ h ↦ by obtain ⟨w, h', rfl⟩ := h; exact ⟨Or.inl h'.1, Or.inr ⟨a, w, h', rfl⟩⟩)
    (fun _ _ h ↦ by
      obtain ⟨_, h', rfl⟩ := h
      exact canonicalQ_of_R (hS5_of_mgrzb hA) (exists_lCommWitness_of_cond hA h').choose_spec.1)
    (fun _ _ h _ _ hχa ↦ by
      obtain ⟨_, h', rfl⟩ := h
      exact box_mem_of_canonicalR (h4_of_mgrzb hA)
        (exists_lCommWitness_of_cond hA h').choose_spec.1 hχa)
    (fun _ _ h habE ↦ by
      obtain ⟨_, h', rfl⟩ := h
      exact False.elim (h'.2.2.1 ((equivalence_canonicalE (hS5_of_mgrzb hA)).trans habE
        (exists_lCommWitness_of_cond hA h').choose_spec.2.1)))
    (fun _ _ h _ ↦ by
      obtain ⟨_, h', rfl⟩ := h; have hS5 := hS5_of_mgrzb hA; have hE := equivalence_canonicalE hS5
      obtain ⟨u, -, hauE, huwR⟩ := h'.2.2.2.1
      have hswE := (exists_lCommWitness_of_cond hA h').choose_spec.2.1
      exact transGen_vertCluster_of_E_right hS5 (transGen_vertCluster_of_E_left hS5 hauE
        (hst.R_inter_vert hA huwR fun huwE ↦ h'.2.2.1 (hE.trans hauE huwE))) (hE.symm hswE))

/-- Witness guarantee of `sfLCommStep`. -/
theorem sfLCommStep_witness {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} (hst : st.Valid A S) {t u w : MaxConsistent A} (ht : t ∈ st.pts)
    (hu : u ∈ st.pts) (hw : w ∈ st.pts) (htu : canonicalE A t u) (huw : st.R u w) :
    ∃ s ∈ (sfLCommStep A hA st).pts, (sfLCommStep A hA st).R t s ∧ canonicalE A s w := by
  have hS5 := hS5_of_mgrzb hA; by_cases htw : canonicalE A t w
  · exact ⟨t, Or.inl ht, SFStage.R_refl (Or.inl ht), htw⟩
  · have hcond : LCommCond A st t w := ⟨ht, hw, htw, ⟨u, hu, htu, huw⟩,
      E_comp_canonicalQ hS5 (hL_of_mgrzb hA) htu (hst.R_Q hA huw), hst.pts_smax w hw⟩
    have hmem : lCommPick hA hcond ∈ (sfLCommStep A hA st).pts := Or.inr ⟨t, w, hcond, rfl⟩
    exact ⟨lCommPick hA hcond, hmem, SFStage.R_of_rgen (Or.inl ht) hmem (Or.inr ⟨w, hcond, rfl⟩),
      (exists_lCommWitness_of_cond hA hcond).choose_spec.2.1⟩

/-- Condition for adding a right-commutativity `(RC)` witness for `(t, u)` in `st`. -/
def RCommCond (A : Set (Formula ℕ)) (st : SFStage A) (t u : MaxConsistent A) : Prop :=
  t ∈ st.pts ∧ u ∈ st.pts ∧ ¬ canonicalE A t u ∧
    (∃ w ∈ st.pts, st.R t w ∧ canonicalE A w u) ∧
    canonicalQ A t u ∧ ∃ U, IsDefinable A U ∧ t ∈ smaxSet A U
/-- Definitional expansion of `RCommCond`. -/
lemma rCommCond_def (A : Set (Formula ℕ)) (st : SFStage A) (t u : MaxConsistent A) :
    RCommCond A st t u = (t ∈ st.pts ∧ u ∈ st.pts ∧ ¬ canonicalE A t u ∧
      (∃ w ∈ st.pts, st.R t w ∧ canonicalE A w u) ∧
      canonicalQ A t u ∧ ∃ U, IsDefinable A U ∧ t ∈ smaxSet A U) := rfl

/-- Existence of a right-commutativity witness for `RCommCond`. -/
lemma exists_rCommWitness_of_cond {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) {st : SFStage A} {t u : MaxConsistent A} (h : RCommCond A st t u) :
    ∃ s : MaxConsistent A, canonicalQ A s u ∧ canonicalE A s t ∧
      ∃ U, IsDefinable A U ∧
        s ∈ smaxSet A (canonicalEImage A U ∩ rCommTarget A (boxDiaSet S) u) := by
  obtain ⟨U, hU, htU⟩ := h.2.2.2.2.2
  obtain ⟨s, hs, hsu, hst⟩ := exists_rCommWitness (hS5_of_mgrzb hA) (hL_of_mgrzb hA)
    (hR_of_mgrzb hA) (hGrz_of_mgrzb hA) (boxDiaSet S) hU htU h.2.2.2.2.1
  exact ⟨s, hsu, hst, U, hU, hs⟩

/-- Chosen right-commutativity witness for `RCommCond`. -/
noncomputable def rCommPick {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) {st : SFStage A} {t u : MaxConsistent A} (h : RCommCond A st t u) :
    MaxConsistent A := (exists_rCommWitness_of_cond hA S h).choose

/-- Right commutativity `(RC)` step: closes all inter-cluster `(RC)` instances in `st`. -/
noncomputable def sfRCommStep (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (st : SFStage A) : SFStage A where
  pts := st.pts ∪ {s | ∃ (t u : MaxConsistent A) (h : RCommCond A st t u), s = rCommPick hA S h}
  rgen a b := st.rgen a b ∨ ∃ (t : MaxConsistent A) (h : RCommCond A st t b), a = rCommPick hA S h
/-- Definitional expansion of `sfRCommStep`. -/
lemma sfRCommStep_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : SFStage A) : sfRCommStep A hA S st =
      ⟨st.pts ∪ {s | ∃ (t u : MaxConsistent A) (h : RCommCond A st t u), s = rCommPick hA S h},
       fun a b ↦ st.rgen a b ∨ ∃ (t : MaxConsistent A) (h : RCommCond A st t b),
          a = rCommPick hA S h⟩ := rfl
/-- `sfRCommStep` extends `st`. -/
theorem sfRCommStep_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : SFStage A) : st.Le (sfRCommStep A hA S st) :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

/-- `sfRCommStep` preserves `SFStage.Valid`. -/
theorem SFStage.Valid.rCommStep {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : SFStage A} (hst : st.Valid A S) :
    (sfRCommStep A hA S st).Valid A S :=
  valid_extend hst
    (countable_exists_pair hst.pts_countable hst.pts_countable
      (fun _ _ h ↦ rCommPick hA S h) fun _ _ h ↦ ⟨h.1, h.2.1⟩)
    (fun _ hx ↦ by
      obtain ⟨_, u, h, rfl⟩ := hx
      obtain ⟨-, -, U, hU, hs⟩ := (exists_rCommWitness_of_cond hA S h).choose_spec
      exact ⟨_, (hU.canonicalEImage (hS5_of_mgrzb hA)).inter
        (isDefinable_rCommTarget A (boxDiaSet S) u), hs⟩)
    (fun _ hx ↦ by
      obtain ⟨_, _, h, rfl⟩ := hx
      obtain ⟨-, -, U, hU, hs⟩ := (exists_rCommWitness_of_cond hA S h).choose_spec
      refine ⟨U, hU, hs.1.1.1, mem_maxSet_of_subset hs.1 ⟨hs.1.1.1, simS_refl A S _⟩ ?_⟩
      rintro y ⟨hyU, hySim⟩; exact ⟨hyU, fun ψ hψS hψu ↦
        ((simS_boxDiaSet_of_simS hySim) ψ.dia hψS).mp (hs.1.1.2 ψ hψS hψu)⟩)
    (fun _ b h ↦ by obtain ⟨t, h', rfl⟩ := h; exact ⟨Or.inr ⟨t, b, h', rfl⟩, Or.inl h'.2.1⟩)
    (fun _ _ h ↦ by
      obtain ⟨_, h', rfl⟩ := h; exact (exists_rCommWitness_of_cond hA S h').choose_spec.1)
    (fun _ b h χ hχS hχa ↦ by
      obtain ⟨_, h', rfl⟩ := h
      obtain ⟨-, -, U, -, hs⟩ := (exists_rCommWitness_of_cond hA S h').choose_spec
      by_contra hnot; exact ((neg_dia_mem_iff_box_notMem (rCommPick hA S h') χ).mp
        (hs.1.1.2 χ.neg (neg_dia_mem_boxDiaSet hχS) ((neg_dia_mem_iff_box_notMem b χ).mpr hnot)))
        hχa)
    (fun _ _ h habE ↦ by
      obtain ⟨_, h', rfl⟩ := h; have hE := equivalence_canonicalE (hS5_of_mgrzb hA)
      exact False.elim (h'.2.2.1 (hE.trans
        (hE.symm (exists_rCommWitness_of_cond hA S h').choose_spec.2.1) habE)))
    (fun _ _ h _ ↦ by
      obtain ⟨_, h', rfl⟩ := h; have hS5 := hS5_of_mgrzb hA; have hE := equivalence_canonicalE hS5
      obtain ⟨w, -, htwR, hwbE⟩ := h'.2.2.2.1
      have hstE := (exists_rCommWitness_of_cond hA S h').choose_spec.2.1
      exact transGen_vertCluster_of_E_right hS5 (transGen_vertCluster_of_E_left hS5 hstE
        (hst.R_inter_vert hA htwR fun htwE ↦ h'.2.2.1 (hE.trans htwE hwbE))) hwbE)

/-- Witness guarantee of `sfRCommStep`. -/
theorem sfRCommStep_witness {A : Set (Formula ℕ)} (hA : MGrzBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : SFStage A} (hst : st.Valid A S) {t w u : MaxConsistent A} (ht : t ∈ st.pts)
    (hw : w ∈ st.pts) (hu : u ∈ st.pts) (htw : st.R t w) (hwu : canonicalE A w u) :
    ∃ s ∈ (sfRCommStep A hA S st).pts, canonicalE A t s ∧ (sfRCommStep A hA S st).R s u := by
  have hS5 := hS5_of_mgrzb hA; have hE := equivalence_canonicalE hS5
  by_cases htu : canonicalE A t u
  · exact ⟨u, Or.inl hu, htu, SFStage.R_refl (Or.inl hu)⟩
  · have hcond : RCommCond A st t u := ⟨ht, hu, htu, ⟨w, hw, htw, hwu⟩,
      canonicalQ_comp_E hS5 (hst.R_Q hA htw) hwu, hst.pts_smax t ht⟩
    have hmem : rCommPick hA S hcond ∈ (sfRCommStep A hA S st).pts := Or.inr ⟨t, u, hcond, rfl⟩
    exact ⟨rCommPick hA S hcond, hmem,
      hE.symm (exists_rCommWitness_of_cond hA S hcond).choose_spec.2.1,
      SFStage.R_of_rgen hmem (Or.inl hu) (Or.inr ⟨t, hcond, rfl⟩)⟩

end AtomicSteps

end Papers.arxiv_2512_09381
