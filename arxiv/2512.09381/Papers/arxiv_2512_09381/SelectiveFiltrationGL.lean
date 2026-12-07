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

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Relation

/-!
# Selective Filtration for $\mathbf{MGLB}$ (`arXiv:2512.09381`)

Selective filtration construction for any normal monadic modal logic extending $\mathbf{MGLB}$
(Section 5, proof of `\label{fmp}`). Given an axiom set `A` with `MGLBAxioms ⊆ A` and a
non-theorem `φ` (`¬ Derives A φ`), we select irreflexive strongly maximal canonical worlds
(`irreflSmaxSet`) via $\exists$-witnesses, vertical $\Diamond$-witnesses, and alternating
`(LC)`/`(RC)` steps, taking the strict transitive closure `Relation.TransGen` of generating edges.
The resulting countable 2-frame `sfGLFrame A hA φ hφ` is a clean-cluster $\mathbf{MGLB}$-frame
of depth at most $2^{|S|+1}$ refuting `φ` (where $S = \varphi.\mathrm{subformulas}$).

## Main declarations

- `simSGL`, `diaSubSet`, `typeSetGL`,
  `VertEdgeGL`, `VertClusterGL`: subformula equivalence $\sim_S$,
  dual $\Diamond$-subformulas, definable $S$-types, and vertical cluster transitions.
- `GLStage`, `GLStage.R`, `GLStage.toTwoFrame`,
  `GLStage.Le`, `GLStage.iUnion`, `GLStage.Valid`:
  strict transitive stage representation and stage invariants.
- `sfGLInitPoint`, `sfGLInitStage`, `sfGLExStep`,
  `sfGLVertStep`, `sfGLLCommStep`, `sfGLRCommStep`,
  `sfGLInnerStageOf`, `sfGLStage`, `sfGLLimitStage`,
  `sfGLFrame`, `sfGLVal`: atomic steps, inner/outer stages, limit
  frame $\widehat{\mathfrak{F}}$, and valuation $\widehat{v}$.
- `sfGLFrame_leftComm`, `sfGLFrame_rightComm`,
  `sfGLFrame_countable`, `sfGLFrame_truthLemma`,
  `sfGLFrame_not_validOnFrame`, `sfGLFrame_depthLe`,
  `sfGLFrame_isMGLBFrame_depthLe`: commutativity, countability, Truth Lemma,
  refutation of `φ`, bounded depth $2^{|S|+1}$, and $\mathbf{MGLB}$-frame property.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`:

- Section 5 (`\label{fmp}`, line 2102): selective filtration for $\mathbf{MGLB}$ using
  `irreflSmaxSet` (`sfGLFrame`, `sfGLFrame_isMGLBFrame_depthLe`, `sfGLFrame_truthLemma`,
  `sfGLFrame_countable`, `sfGLFrame_not_validOnFrame`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

/-! ### Subformula Equivalence, Modal Helpers, and Combinatorial Bounds -/

section SharedHelpers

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

private lemma dia_mem_of_canonicalR {A : Set (Formula ℕ)} (h4 : Derives A (ax4 0))
    {x y : MaxConsistent A} (hxy : canonicalR A x y) {δ : Formula ℕ}
    (h : δ ∈ y.carrier ∨ δ.dia ∈ y.carrier) : δ.dia ∈ x.carrier := by
  rcases h with hδ | hδdia
  · exact (canonicalR_iff_dia.mp hxy) δ hδ
  · exact x.mem_of_localDerives (.mp (.thm (Derives.dia_dia_imp_dia_of_ax4 h4 δ))
      (.hyp ((canonicalR_iff_dia.mp hxy) δ.dia hδdia)))

private lemma countable_exists_pair {α β γ : Type*} {s : Set α} {t : Set β}
    (hs : s.Countable) (ht : t.Countable) {P : α → β → Prop}
    (f : ∀ a b, P a b → γ) (hP : ∀ a b, P a b → a ∈ s ∧ b ∈ t) :
    {z : γ | ∃ (a : α) (b : β) (h : P a b), z = f a b h}.Countable := by
  have : Countable s := hs.to_subtype
  have : Countable t := ht.to_subtype
  let I := {p : s × t // P p.1.1 p.2.1}
  let g : I → γ := fun p ↦ f p.1.1.1 p.1.2.1 p.2
  refine (Set.countable_range g).mono ?_
  rintro z ⟨a, b, h, rfl⟩
  exact ⟨⟨(⟨a, (hP a b h).1⟩, ⟨b, (hP a b h).2⟩), h⟩, rfl⟩

/-- Subformula equivalence $\sim_S$ on maximal consistent sets: `x` and `y` agree on all
formulas in `S`. -/
def simSGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ∀ ψ ∈ S, ψ ∈ x.carrier ↔ ψ ∈ y.carrier

/-- Definitional expansion of `simSGL`. -/
lemma simSGL_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) :
    simSGL A S x y = ∀ ψ ∈ S, ψ ∈ x.carrier ↔ ψ ∈ y.carrier := rfl

/-- Unfolding characterization of `simSGL`. -/
theorem simSGL_iff {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {x y : MaxConsistent A} :
    simSGL A S x y ↔ ∀ ψ ∈ S, ψ ∈ x.carrier ↔ ψ ∈ y.carrier := Iff.rfl

private lemma simSGL_symm {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {x y : MaxConsistent A}
    (h : simSGL A S x y) : simSGL A S y x := fun ψ hψ ↦ (h ψ hψ).symm

private lemma card_le_pow_of_pairwise_not_simSGL {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {m : ℕ} {f : Fin m → MaxConsistent A}
    (h : ∀ i j : Fin m, i ≠ j → ¬ simSGL A S (f i) (f j)) : m ≤ 2 ^ S.card := by
  classical
  let g : Fin m → Finset (Formula ℕ) := fun i ↦ S.filter (fun ψ ↦ ψ ∈ (f i).carrier)
  have hmaps : Set.MapsTo g (Finset.univ : Finset (Fin m)) S.powerset := fun i _ ↦
    Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin m)) := by
    intro i _ j _ hEq
    by_contra hne
    refine h i j hne fun ψ hψS ↦ ?_
    have hmem : ψ ∈ g i ↔ ψ ∈ g j := by rw [hEq]
    simpa only [g, Finset.mem_filter, hψS, true_and] using hmem
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.card_powerset] using hcard

/-- Finite set of dual possibility formulas `χ.neg.dia` arising from `Formula.box χ ∈ S`. -/
def diaSubSet (S : Finset (Formula ℕ)) : Finset (Formula ℕ) :=
  S.biUnion fun β ↦ match β with | Formula.box χ => {χ.neg.dia} | _ => ∅

/-- Definitional expansion of `diaSubSet`. -/
lemma diaSubSet_def (S : Finset (Formula ℕ)) :
    diaSubSet S = S.biUnion fun β ↦ match β with | Formula.box χ => {χ.neg.dia} | _ => ∅ := rfl

/-- Membership characterization for `diaSubSet`. -/
theorem mem_diaSubSet_iff {S : Finset (Formula ℕ)} {γ : Formula ℕ} :
    γ ∈ diaSubSet S ↔ ∃ χ : Formula ℕ, Formula.box χ ∈ S ∧ γ = χ.neg.dia := by
  rw [diaSubSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨β, hβS, hγ⟩
    cases β with
    | box χ =>
      simp only [Finset.mem_singleton] at hγ
      exact ⟨χ, hβS, hγ⟩
    | var _ | bot | imp _ _ | all _ => simp at hγ
  · rintro ⟨χ, hχS, rfl⟩
    exact ⟨Formula.box χ, hχS, by simp⟩

/-- If `Formula.box χ ∈ S`, then `χ.neg.dia ∈ diaSubSet S`. -/
theorem neg_dia_mem_diaSubSet {S : Finset (Formula ℕ)} {χ : Formula ℕ} (h : Formula.box χ ∈ S) :
    χ.neg.dia ∈ diaSubSet S := mem_diaSubSet_iff.mpr ⟨χ, h, rfl⟩

private lemma simSGL_diaSubSet_of_simSGL {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {x y : MaxConsistent A} (h : simSGL A S x y) : simSGL A (diaSubSet S) x y := by
  intro γ hγ
  obtain ⟨χ, hχS, rfl⟩ := mem_diaSubSet_iff.mp hγ
  rw [neg_dia_mem_iff_box_notMem, neg_dia_mem_iff_box_notMem]
  exact not_congr (h (Formula.box χ) hχS)

/-- Definable `S`-type set `{y | simSGL A S x y}` of a canonical world `x`. -/
def typeSetGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x : MaxConsistent A) :
    Set (MaxConsistent A) := {y | simSGL A S x y}

/-- Definitional expansion of `typeSetGL`. -/
lemma typeSetGL_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x : MaxConsistent A) :
    typeSetGL A S x = {y | simSGL A S x y} := rfl

/-- Membership characterization for `typeSetGL`. -/
@[simp] theorem mem_typeSetGL_iff {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {x y : MaxConsistent A} : y ∈ typeSetGL A S x ↔ simSGL A S x y := Iff.rfl

/-- Every `typeSetGL A S x` is definable in the canonical model of `A`. -/
theorem isDefinable_typeSetGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (x : MaxConsistent A) : IsDefinable A (typeSetGL A S x) := by
  classical
  let lit : Formula ℕ → Formula ℕ := fun ψ ↦ if ψ ∈ x.carrier then ψ else ψ.neg
  refine ⟨Formula.conjList (S.toList.map lit), ?_⟩
  ext y
  simp only [mem_typeSetGL_iff, simSGL_iff, mem_canonicalTruthSet_iff,
    MaxConsistent.conjList_mem_iff, List.mem_map, Finset.mem_toList]
  constructor
  · intro h χ ⟨ψ, hψS, hEq⟩
    subst hEq
    by_cases hψx : ψ ∈ x.carrier
    · simp only [lit, hψx, ↓reduceIte]; exact (h ψ hψS).mp hψx
    · simp only [lit, hψx, ↓reduceIte, MaxConsistent.neg_mem_iff]; exact mt (h ψ hψS).mpr hψx
  · intro h ψ hψS
    have hlit := h (lit ψ) ⟨ψ, hψS, rfl⟩
    by_cases hψx : ψ ∈ x.carrier
    · simp only [lit, hψx, ↓reduceIte] at hlit; exact ⟨fun _ ↦ hlit, fun _ ↦ hψx⟩
    · simp only [lit, hψx, ↓reduceIte, MaxConsistent.neg_mem_iff] at hlit
      exact ⟨fun hx ↦ False.elim (hψx hx), fun hy ↦ False.elim (hlit hy)⟩

end SharedHelpers

/-! ### Selective Filtration for $\mathbf{MGLB}$ -/

section MGLBSelectiveFiltration

/-- `MKBAxioms` is contained in any extension `A` of `MGLBAxioms`. -/
lemma hMKB_of_mglb {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) : MKBAxioms ⊆ A :=
  Set.Subset.trans (by rw [MGLBAxioms_def]; exact Set.subset_union_right) hA

/-- `MKAxioms` is contained in any extension `A` of `MGLBAxioms`. -/
lemma hMK_of_mglb {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) : MKAxioms ⊆ A :=
  mkAxioms_subset_of_mkb (hMKB_of_mglb hA)

/-- `S5AllAxioms` is contained in any extension `A` of `MGLBAxioms`. -/
lemma hS5_of_mglb {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) : S5AllAxioms ⊆ A :=
  s5AllAxioms_subset_of_mk (hMK_of_mglb hA)

/-- The Gödel–Löb axiom `axGL 0` is derivable from any extension `A` of `MGLBAxioms`. -/
lemma hGL_of_mglb {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) : Derives A (axGL 0) :=
  .ax (hA (by rw [MGLBAxioms_def]; exact Or.inl rfl))

/-- The transitivity axiom `ax4 0` is derivable from any extension `A` of `MGLBAxioms`. -/
lemma h4_of_mglb {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) : Derives A (ax4 0) :=
  Derives.ax4_of_axGL (hGL_of_mglb hA)

/-- The left commutativity axiom `comL 0` is derivable from any extension `A` of `MGLBAxioms`. -/
lemma hL_of_mglb {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) : Derives A (comL 0) :=
  derives_comL_of_mk (hMK_of_mglb hA)

/-- The right commutativity axiom `comR 0` is derivable from any extension `A` of `MGLBAxioms`. -/
lemma hR_of_mglb {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) : Derives A (comR 0) :=
  derives_comR_of_mkb (hMKB_of_mglb hA)

/-- Vertical inter-cluster edge in $\mathbf{MGLB}$ recording strict `Q`-progression and the
non-return property for `simSGL A S`. -/
def VertEdgeGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  canonicalQ A x y ∧ ¬ canonicalE A x y ∧
    ∀ t : MaxConsistent A, canonicalQ A y t → ¬ canonicalE A y t → ¬ simSGL A S t x

/-- Definitional expansion of `VertEdgeGL`. -/
lemma vertEdgeGL_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) :
    VertEdgeGL A S x y = (canonicalQ A x y ∧ ¬ canonicalE A x y ∧
      ∀ t : MaxConsistent A, canonicalQ A y t → ¬ canonicalE A y t → ¬ simSGL A S t x) := rfl

/-- Cluster-level vertical transition relation for $\mathbf{MGLB}$. -/
def VertClusterGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ∃ x' y' : MaxConsistent A, canonicalE A x x' ∧ canonicalE A y y' ∧ VertEdgeGL A S x' y'

/-- Definitional expansion of `VertClusterGL`. -/
lemma vertClusterGL_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (x y : MaxConsistent A) :
    VertClusterGL A S x y = (∃ x' y' : MaxConsistent A,
      canonicalE A x x' ∧ canonicalE A y y' ∧ VertEdgeGL A S x' y') := rfl

private lemma vertClusterGL_Q {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y : MaxConsistent A} (h : VertClusterGL A S x y) :
    canonicalQ A x y := by
  have hS5 := hS5_of_mglb hA
  have hE := equivalence_canonicalE hS5
  obtain ⟨x', y', hxx', hyy', hx'y', -⟩ := h
  exact canonicalQ_comp_E hS5 (E_comp_canonicalQ hS5 (hL_of_mglb hA) hxx' hx'y') (hE.symm hyy')

private lemma transGen_vertClusterGL_Q {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y : MaxConsistent A}
    (h : Relation.TransGen (VertClusterGL A S) x y) : canonicalQ A x y := by
  induction h with
  | single h1 => exact vertClusterGL_Q hA h1
  | tail _ hbc ih =>
    exact canonicalQ_trans (hS5_of_mglb hA) (hL_of_mglb hA) (h4_of_mglb hA) ih
      (vertClusterGL_Q hA hbc)

private lemma vertClusterGL_of_E_left {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y z : MaxConsistent A} (hxy : canonicalE A x y)
    (hyz : VertClusterGL A S y z) : VertClusterGL A S x z :=
  let ⟨y', z', hyy', hzz', hv⟩ := hyz
  ⟨y', z', (equivalence_canonicalE hS5).trans hxy hyy', hzz', hv⟩

private lemma vertClusterGL_of_E_right {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y z : MaxConsistent A} (hxy : VertClusterGL A S x y)
    (hyz : canonicalE A y z) : VertClusterGL A S x z :=
  let ⟨x', y', hxx', hyy', hv⟩ := hxy
  ⟨x', y', hxx', (equivalence_canonicalE hS5).trans ((equivalence_canonicalE hS5).symm hyz) hyy',
    hv⟩

private lemma transGen_vertClusterGL_of_E_left {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y z : MaxConsistent A} (hxy : canonicalE A x y)
    (hyz : Relation.TransGen (VertClusterGL A S) y z) :
    Relation.TransGen (VertClusterGL A S) x z := by
  rcases Relation.TransGen.head'_iff.mp hyz with ⟨w, hyw, hwz⟩
  exact Relation.TransGen.head' (vertClusterGL_of_E_left hS5 hxy hyw) hwz

private lemma transGen_vertClusterGL_of_E_right {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y z : MaxConsistent A}
    (hxy : Relation.TransGen (VertClusterGL A S) x y) (hyz : canonicalE A y z) :
    Relation.TransGen (VertClusterGL A S) x z := by
  induction hxy with
  | single h => exact Relation.TransGen.single (vertClusterGL_of_E_right hS5 h hyz)
  | tail h1 h2 _ => exact Relation.TransGen.tail h1 (vertClusterGL_of_E_right hS5 h2 hyz)

/-- A stage in the selective filtration for $\mathbf{MGLB}$, where accessibility is given by the
strict transitive closure `Relation.TransGen rgen`. -/
structure GLStage (A : Set (Formula ℕ)) : Type where
  /-- Selected canonical worlds present at this stage. -/
  pts : Set (MaxConsistent A)
  /-- Direct generating edges added up to this stage. -/
  rgen : MaxConsistent A → MaxConsistent A → Prop

namespace GLStage

/-- Strict transitive accessibility relation of a `GLStage` restricted to `st.pts`. -/
def R {A : Set (Formula ℕ)} (st : GLStage A) (x y : MaxConsistent A) : Prop :=
  x ∈ st.pts ∧ y ∈ st.pts ∧ Relation.TransGen st.rgen x y

/-- Definitional expansion of `GLStage.R`. -/
lemma R_def {A : Set (Formula ℕ)} (st : GLStage A) (x y : MaxConsistent A) :
    st.R x y = (x ∈ st.pts ∧ y ∈ st.pts ∧ Relation.TransGen st.rgen x y) := rfl

/-- Transitivity of `GLStage.R`. -/
theorem R_trans {A : Set (Formula ℕ)} {st : GLStage A} {x y z : MaxConsistent A}
    (hxy : st.R x y) (hyz : st.R y z) : st.R x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

/-- Single-step inclusion of `st.rgen` into `st.R`. -/
theorem R_of_rgen {A : Set (Formula ℕ)} {st : GLStage A} {x y : MaxConsistent A}
    (hx : x ∈ st.pts) (hy : y ∈ st.pts) (h : st.rgen x y) : st.R x y :=
  ⟨hx, hy, Relation.TransGen.single h⟩

/-- The 2-frame induced by a `GLStage` on `{x // x ∈ st.pts}`. -/
def toTwoFrame {A : Set (Formula ℕ)} (st : GLStage A) (hS5 : S5AllAxioms ⊆ A) : TwoFrame.{0} where
  World := {x : MaxConsistent A // x ∈ st.pts}
  R u v := st.R u.1 v.1
  E u v := canonicalE A u.1 v.1
  equiv_E :=
    let hE := equivalence_canonicalE hS5
    ⟨fun u ↦ hE.refl u.1, fun h ↦ hE.symm h, fun h1 h2 ↦ hE.trans h1 h2⟩

/-- Definitional expansion of `GLStage.toTwoFrame`. -/
lemma toTwoFrame_def {A : Set (Formula ℕ)} (st : GLStage A) (hS5 : S5AllAxioms ⊆ A) :
    st.toTwoFrame hS5 =
      { World := {x : MaxConsistent A // x ∈ st.pts}
        R := fun u v ↦ st.R u.1 v.1
        E := fun u v ↦ canonicalE A u.1 v.1
        equiv_E := (st.toTwoFrame hS5).equiv_E } := rfl

/-- Accessibility `R` on `st.toTwoFrame hS5`. -/
@[simp] theorem toTwoFrame_R {A : Set (Formula ℕ)} (st : GLStage A) (hS5 : S5AllAxioms ⊆ A)
    (u v : (st.toTwoFrame hS5).World) : (st.toTwoFrame hS5).R u v ↔ st.R u.1 v.1 := Iff.rfl

/-- Equivalence `E` on `st.toTwoFrame hS5`. -/
@[simp] theorem toTwoFrame_E {A : Set (Formula ℕ)} (st : GLStage A) (hS5 : S5AllAxioms ⊆ A)
    (u v : (st.toTwoFrame hS5).World) : (st.toTwoFrame hS5).E u v ↔ canonicalE A u.1 v.1 := Iff.rfl

/-- `st.toTwoFrame hS5` is transitive. -/
theorem toTwoFrame_isTrans {A : Set (Formula ℕ)} (st : GLStage A) (hS5 : S5AllAxioms ⊆ A) :
    (st.toTwoFrame hS5).toKripkeFrame.IsTrans := fun _ _ _ h1 h2 ↦ R_trans h1 h2

/-- Stage inclusion order for `GLStage`: `st₁ ≤ st₂` iff `pts` and `rgen` grow monotonically. -/
def Le {A : Set (Formula ℕ)} (st₁ st₂ : GLStage A) : Prop :=
  st₁.pts ⊆ st₂.pts ∧ ∀ x y : MaxConsistent A, st₁.rgen x y → st₂.rgen x y

/-- Definitional expansion of `GLStage.Le`. -/
lemma le_def {A : Set (Formula ℕ)} (st₁ st₂ : GLStage A) :
    st₁.Le st₂ = (st₁.pts ⊆ st₂.pts ∧ ∀ x y : MaxConsistent A, st₁.rgen x y → st₂.rgen x y) := rfl

/-- Reflexivity of `GLStage.Le`. -/
theorem le_refl {A : Set (Formula ℕ)} (st : GLStage A) : st.Le st :=
  ⟨Set.Subset.rfl, fun _ _ h ↦ h⟩

/-- Transitivity of `GLStage.Le`. -/
theorem le_trans {A : Set (Formula ℕ)} {st₁ st₂ st₃ : GLStage A} (h1 : st₁.Le st₂)
    (h2 : st₂.Le st₃) : st₁.Le st₃ :=
  ⟨h1.1.trans h2.1, fun _ _ h ↦ h2.2 _ _ (h1.2 _ _ h)⟩

/-- Monotonicity of `GLStage.R` under `GLStage.Le`. -/
theorem Le.R_mono {A : Set (Formula ℕ)} {st₁ st₂ : GLStage A} (h : st₁.Le st₂)
    {x y : MaxConsistent A} (hR : st₁.R x y) : st₂.R x y :=
  ⟨h.1 hR.1, h.1 hR.2.1, Relation.TransGen.mono (fun _ _ hr ↦ h.2 _ _ hr) x y hR.2.2⟩

/-- Countable union `GLStage.iUnion f` of an `ℕ`-indexed sequence of `GLStage`s. -/
def iUnion {A : Set (Formula ℕ)} (f : ℕ → GLStage A) : GLStage A where
  pts := ⋃ n : ℕ, (f n).pts
  rgen x y := ∃ n : ℕ, (f n).rgen x y

/-- Definitional expansion of `GLStage.iUnion`. -/
lemma iUnion_def {A : Set (Formula ℕ)} (f : ℕ → GLStage A) :
    GLStage.iUnion f = ⟨⋃ n : ℕ, (f n).pts, fun x y ↦ ∃ n : ℕ, (f n).rgen x y⟩ := rfl

/-- Each stage `f n` embeds into `GLStage.iUnion f`. -/
theorem le_iUnion {A : Set (Formula ℕ)} (f : ℕ → GLStage A) (n : ℕ) :
    (f n).Le (GLStage.iUnion f) :=
  ⟨Set.subset_iUnion (fun m ↦ (f m).pts) n, fun _ _ h ↦ ⟨n, h⟩⟩

/-- Transitivity of `GLStage.Le` along any `ℕ`-indexed monotone sequence of stages. -/
lemma le_of_mono_nat {A : Set (Formula ℕ)} {f : ℕ → GLStage A}
    (hmono : ∀ n : ℕ, (f n).Le (f (n + 1))) : ∀ {m n : ℕ}, m ≤ n → (f m).Le (f n) := by
  intro m n hmn
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; exact le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hmono n)
    · exact le_refl _

/-- For a monotone sequence of `GLStage`s whose `rgen` stays in `pts`, `(iUnion f).R` is the union
of the stage relations `(f n).R`. -/
theorem iUnion_R_iff {A : Set (Formula ℕ)} {f : ℕ → GLStage A}
    (hmono : ∀ n : ℕ, (f n).Le (f (n + 1)))
    (hmem : ∀ n x y, (f n).rgen x y → x ∈ (f n).pts ∧ y ∈ (f n).pts)
    {x y : MaxConsistent A} : (GLStage.iUnion f).R x y ↔ ∃ n : ℕ, (f n).R x y := by
  constructor
  · rintro ⟨-, -, htg⟩
    induction htg with
    | single hbc =>
      obtain ⟨n, hn⟩ := hbc
      exact ⟨n, R_of_rgen (hmem n _ _ hn).1 (hmem n _ _ hn).2 hn⟩
    | tail _ hbc ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      obtain ⟨n₂, hn₂⟩ := hbc
      refine ⟨max n₁ n₂, R_trans ((le_of_mono_nat hmono (le_max_left n₁ n₂)).R_mono hn₁) ?_⟩
      have hle := le_of_mono_nat hmono (le_max_right n₁ n₂)
      exact R_of_rgen (hle.1 (hmem n₂ _ _ hn₂).1) (hle.1 (hmem n₂ _ _ hn₂).2) (hle.2 _ _ hn₂)
  · rintro ⟨n, hn⟩
    exact (le_iUnion f n).R_mono hn

/-- Stage invariants for the $\mathbf{MGLB}$ selective filtration with axiom set `A` and
subformula set `S`. -/
structure Valid (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : GLStage A) : Prop where
  /-- The selected point set is countable. -/
  pts_countable : st.pts.Countable
  /-- Every selected point lies in `irreflSmaxSet A U` for some definable `U`. -/
  pts_irreflSmax : ∀ x ∈ st.pts, ∃ U, IsDefinable A U ∧ x ∈ irreflSmaxSet A U
  /-- Both endpoints of every generating edge lie in `st.pts`. -/
  rgen_mem : ∀ x y, st.rgen x y → x ∈ st.pts ∧ y ∈ st.pts
  /-- Every generating edge is a canonical `Q`-edge. -/
  rgen_Q : ∀ x y, st.rgen x y → canonicalQ A x y
  /-- Every generating edge satisfies the backward $\Diamond$-transfer property on `diaSubSet S`. -/
  rgen_dia_back : ∀ x y, st.rgen x y → ∀ δ : Formula ℕ,
    δ.dia ∈ diaSubSet S → (δ ∈ y.carrier ∨ δ.dia ∈ y.carrier) → δ.dia ∈ x.carrier
  /-- Every generating edge lies in `Relation.TransGen (VertClusterGL A (diaSubSet S))`. -/
  rgen_vert : ∀ x y, st.rgen x y → Relation.TransGen (VertClusterGL A (diaSubSet S)) x y

/-- Every valid `GLStage` has countable world type. -/
theorem Valid.countable_world {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : GLStage A}
    (hst : st.Valid A S) (hS5 : S5AllAxioms ⊆ A) : Countable (st.toTwoFrame hS5).World :=
  hst.pts_countable.to_subtype

private lemma valid_transGen_Q {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : GLStage A} (hst : st.Valid A S) {x y : MaxConsistent A}
    (hrt : Relation.TransGen st.rgen x y) : canonicalQ A x y := by
  induction hrt with
  | single h => exact hst.rgen_Q _ _ h
  | tail _ hbc ih =>
    exact canonicalQ_trans (hS5_of_mglb hA) (hL_of_mglb hA) (h4_of_mglb hA) ih
      (hst.rgen_Q _ _ hbc)

/-- In any valid `GLStage`, `st.R x y` implies `canonicalQ A x y`. -/
theorem Valid.R_Q {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : GLStage A} (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) :
    canonicalQ A x y :=
  valid_transGen_Q hA hst hxy.2.2

private lemma valid_transGen_dia_back {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {st : GLStage A} (hst : st.Valid A S) {x y : MaxConsistent A}
    (hrt : Relation.TransGen st.rgen x y) {δ : Formula ℕ} (hδ : δ.dia ∈ diaSubSet S)
    (h : δ ∈ y.carrier ∨ δ.dia ∈ y.carrier) : δ.dia ∈ x.carrier := by
  induction hrt with
  | single h1 => exact hst.rgen_dia_back _ _ h1 δ hδ h
  | tail _ hbc ih => exact ih (Or.inr (hst.rgen_dia_back _ _ hbc δ hδ h))

/-- In any valid `GLStage`, `st.R x y` satisfies backward $\Diamond$-transfer on `diaSubSet S`. -/
theorem Valid.R_dia_back {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : GLStage A}
    (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) {δ : Formula ℕ}
    (hδ : δ.dia ∈ diaSubSet S) (h : δ ∈ y.carrier ∨ δ.dia ∈ y.carrier) : δ.dia ∈ x.carrier :=
  valid_transGen_dia_back hst hxy.2.2 hδ h

/-- In any valid `GLStage`, `st.R x y` preserves `Formula.box χ` forward for `Formula.box χ ∈ S`. -/
theorem Valid.R_box_forth {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : GLStage A}
    (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) {χ : Formula ℕ}
    (hχS : Formula.box χ ∈ S) (hχx : Formula.box χ ∈ x.carrier) :
    χ ∈ y.carrier ∧ Formula.box χ ∈ y.carrier := by
  have hnot_dia : χ.neg.dia ∉ x.carrier :=
    (neg_dia_mem_iff_box_notMem x χ).not.mpr (not_not.mpr hχx)
  have hmem : χ.neg.dia ∈ diaSubSet S := neg_dia_mem_diaSubSet hχS
  refine ⟨?_, ?_⟩
  · by_contra hχy
    exact hnot_dia (hst.R_dia_back hxy hmem (Or.inl ((y.neg_mem_iff χ).mpr hχy)))
  · by_contra hboxy
    exact hnot_dia (hst.R_dia_back hxy hmem (Or.inr ((neg_dia_mem_iff_box_notMem y χ).mpr hboxy)))

/-- In any valid `GLStage`, `st.R x y` implies `¬ canonicalE A x y` (clean clusters). -/
theorem Valid.not_E_of_R {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : GLStage A} (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) :
    ¬ canonicalE A x y := by
  intro hxyE
  obtain ⟨U, -, hxU⟩ := hst.pts_irreflSmax x hxy.1
  have hxxQ : canonicalQ A x x := canonicalQ_comp_E (hS5_of_mglb hA)
    (hst.R_Q hA hxy) ((equivalence_canonicalE (hS5_of_mglb hA)).symm hxyE)
  exact hxU.2 x hxU.1.1 hxxQ

/-- In any valid `GLStage`, `st.R` is irreflexive. -/
theorem Valid.R_irrefl {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : GLStage A} (hst : st.Valid A S) (x : MaxConsistent A) : ¬ st.R x x :=
  fun hxx ↦ hst.not_E_of_R hA hxx ((equivalence_canonicalE (hS5_of_mglb hA)).refl x)

private lemma valid_transGen_vert {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : GLStage A}
    (hst : st.Valid A S) {x y : MaxConsistent A} (hrt : Relation.TransGen st.rgen x y) :
    Relation.TransGen (VertClusterGL A (diaSubSet S)) x y := by
  induction hrt with
  | single h1 => exact hst.rgen_vert _ _ h1
  | tail _ hbc ih => exact ih.trans (hst.rgen_vert _ _ hbc)

/-- In any valid `GLStage`, `st.R x y` lifts to
`Relation.TransGen (VertClusterGL A (diaSubSet S)) x y`. -/
theorem Valid.R_vert {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {st : GLStage A}
    (hst : st.Valid A S) {x y : MaxConsistent A} (hxy : st.R x y) :
    Relation.TransGen (VertClusterGL A (diaSubSet S)) x y :=
  valid_transGen_vert hst hxy.2.2

/-- Countable unions preserve `GLStage.Valid`. -/
theorem Valid.iUnion {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)} {f : ℕ → GLStage A}
    (hf : ∀ n : ℕ, (f n).Valid A S) : (GLStage.iUnion f).Valid A S where
  pts_countable := Set.countable_iUnion fun n ↦ (hf n).pts_countable
  pts_irreflSmax := fun x hx ↦ by
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; exact (hf n).pts_irreflSmax x hxn
  rgen_mem := fun x y ⟨n, hxy⟩ ↦
    ⟨Set.mem_iUnion.mpr ⟨n, ((hf n).rgen_mem x y hxy).1⟩,
     Set.mem_iUnion.mpr ⟨n, ((hf n).rgen_mem x y hxy).2⟩⟩
  rgen_Q := fun x y ⟨n, hxy⟩ ↦ (hf n).rgen_Q x y hxy
  rgen_dia_back := fun x y ⟨n, hxy⟩ ↦ (hf n).rgen_dia_back x y hxy
  rgen_vert := fun x y ⟨n, hxy⟩ ↦ (hf n).rgen_vert x y hxy

end GLStage

/-- Existence of an irreflexive strongly maximal canonical world refuting `φ`. -/
lemma exists_glInitPoint {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {φ : Formula ℕ}
    (hφ : ¬ Derives A φ) :
    ∃ x : MaxConsistent A, x ∈ irreflSmaxSet A (canonicalTruthSet A φ.neg) := by
  obtain ⟨x₁, hx₁⟩ := exists_maxConsistent_not_mem hφ
  have hx₁_neg : x₁ ∈ canonicalTruthSet A φ.neg := (x₁.neg_mem_iff φ).mpr hx₁
  rcases exists_self_or_canonicalQ_mem_irreflSmaxSet (hS5_of_mglb hA) (hL_of_mglb hA)
      (hGL_of_mglb hA) (isDefinable_canonicalTruthSet A φ.neg) hx₁_neg with
    hx₁_smax | ⟨x₀, hx₀, -⟩
  · exact ⟨x₁, hx₁_smax⟩
  · exact ⟨x₀, hx₀⟩

/-- Initial irreflexive strongly maximal refutation point in `irreflSmaxSet A v(¬φ)`. -/
noncomputable def sfGLInitPoint (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : MaxConsistent A :=
  (exists_glInitPoint hA hφ).choose

/-- Definitional expansion of `sfGLInitPoint`. -/
lemma sfGLInitPoint_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : sfGLInitPoint A hA φ hφ = (exists_glInitPoint hA hφ).choose := rfl

/-- Specification of `sfGLInitPoint`. -/
theorem sfGLInitPoint_spec (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    sfGLInitPoint A hA φ hφ ∈ irreflSmaxSet A (canonicalTruthSet A φ.neg) :=
  (exists_glInitPoint hA hφ).choose_spec

/-- Stage 0 of the $\mathbf{MGLB}$ selective filtration. -/
noncomputable def sfGLInitStage (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : GLStage A where
  pts := {sfGLInitPoint A hA φ hφ}
  rgen _ _ := False

/-- Definitional expansion of `sfGLInitStage`. -/
lemma sfGLInitStage_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    sfGLInitStage A hA φ hφ = ⟨{sfGLInitPoint A hA φ hφ}, fun _ _ ↦ False⟩ := rfl

/-- `sfGLInitStage` satisfies `GLStage.Valid A φ.subformulas`. -/
theorem sfGLInitStage_valid (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfGLInitStage A hA φ hφ).Valid A φ.subformulas where
  pts_countable := Set.countable_singleton _
  pts_irreflSmax := by
    intro x hx
    rw [sfGLInitStage_def] at hx; simp only [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨canonicalTruthSet A φ.neg, isDefinable_canonicalTruthSet A φ.neg,
      sfGLInitPoint_spec A hA φ hφ⟩
  rgen_mem := fun _ _ h ↦ False.elim h
  rgen_Q := fun _ _ h ↦ False.elim h
  rgen_dia_back := fun _ _ h ↦ False.elim h
  rgen_vert := fun _ _ h ↦ False.elim h

/-- Condition for adding an $\exists$-witness in the $\mathbf{MGLB}$ selective filtration. -/
def GLExCond (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : GLStage A)
    (t : MaxConsistent A) (χ : Formula ℕ) : Prop :=
  t ∈ st.pts ∧ Formula.all χ ∈ S ∧ Formula.all χ ∉ t.carrier ∧ χ ∈ t.carrier ∧
    ∃ U, IsDefinable A U ∧ t ∈ irreflSmaxSet A U

/-- Definitional expansion of `GLExCond`. -/
lemma glExCond_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : GLStage A)
    (t : MaxConsistent A) (χ : Formula ℕ) :
    GLExCond A S st t χ = (t ∈ st.pts ∧ Formula.all χ ∈ S ∧ Formula.all χ ∉ t.carrier ∧
      χ ∈ t.carrier ∧ ∃ U, IsDefinable A U ∧ t ∈ irreflSmaxSet A U) := rfl

/-- Existence of an $\exists$-witness in `irreflSmaxSet` satisfying `GLExCond`. -/
lemma exists_glExWitness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : GLStage A} {t : MaxConsistent A} {χ : Formula ℕ}
    (h : GLExCond A S st t χ) :
    ∃ w : MaxConsistent A, canonicalE A w t ∧
      ∃ U, IsDefinable A U ∧
        w ∈ irreflSmaxSet A (canonicalEImage A U ∩ canonicalTruthSet A χ.neg) := by
  obtain ⟨U, hU, htU⟩ := h.2.2.2.2
  have hex : χ.neg.ex ∈ t.carrier := (neg_ex_mem_iff_all_notMem t χ).mpr h.2.2.1
  obtain ⟨w, hw, hwt⟩ := exists_horzWitness_gl (hS5_of_mglb hA) (hL_of_mglb hA) htU hex
  exact ⟨w, hwt, U, hU, hw⟩

/-- Chosen $\exists$-witness for `GLExCond`. -/
noncomputable def glExPick {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : GLStage A} {t : MaxConsistent A} {χ : Formula ℕ}
    (h : GLExCond A S st t χ) : MaxConsistent A :=
  (exists_glExWitness hA h).choose

/-- $\exists$-step for the $\mathbf{MGLB}$ selective filtration. -/
noncomputable def sfGLExStep (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : GLStage A where
  pts := st.pts ∪ {w | ∃ (t : MaxConsistent A) (χ : Formula ℕ) (h : GLExCond A S st t χ),
    w = glExPick hA h}
  rgen := st.rgen

/-- Definitional expansion of `sfGLExStep`. -/
lemma sfGLExStep_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : sfGLExStep A hA S st =
      ⟨st.pts ∪ {w | ∃ (t : MaxConsistent A) (χ : Formula ℕ) (h : GLExCond A S st t χ),
        w = glExPick hA h}, st.rgen⟩ := rfl

/-- `sfGLExStep` extends `st`. -/
theorem sfGLExStep_le (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : st.Le (sfGLExStep A hA S st) :=
  ⟨Set.subset_union_left, fun _ _ h ↦ h⟩

/-- `sfGLExStep` preserves `GLStage.Valid` when `S` is subformula-closed. -/
theorem GLStage.Valid.exStep {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    (hS : Formula.IsSubformulaClosed S) {st : GLStage A} (hst : st.Valid A S) :
    (sfGLExStep A hA S st).Valid A S where
  pts_countable := hst.pts_countable.union
    (countable_exists_pair hst.pts_countable S.countable_toSet
      (fun _ _ h ↦ glExPick hA h) fun _ _ h ↦ ⟨h.1, hS.mem_of_all h.2.1⟩)
  pts_irreflSmax := by
    rintro x (hx | ⟨t, χ, h, rfl⟩)
    · exact hst.pts_irreflSmax x hx
    · obtain ⟨-, U, hU, hw⟩ := (exists_glExWitness hA h).choose_spec
      exact ⟨_, (hU.canonicalEImage (hS5_of_mglb hA)).inter
        (isDefinable_canonicalTruthSet A χ.neg), hw⟩
  rgen_mem := fun x y hxy ↦
    ⟨Or.inl (hst.rgen_mem x y hxy).1, Or.inl (hst.rgen_mem x y hxy).2⟩
  rgen_Q := hst.rgen_Q
  rgen_dia_back := hst.rgen_dia_back
  rgen_vert := hst.rgen_vert

/-- Witness guarantee of `sfGLExStep`. -/
theorem sfGLExStep_witness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : GLStage A} (hst : st.Valid A S) {t : MaxConsistent A} (ht : t ∈ st.pts) {χ : Formula ℕ}
    (hχS : Formula.all χ ∈ S) (hnot : Formula.all χ ∉ t.carrier) (hχt : χ ∈ t.carrier) :
    ∃ w ∈ (sfGLExStep A hA S st).pts, canonicalE A t w ∧ χ ∉ w.carrier := by
  have hcond : GLExCond A S st t χ := ⟨ht, hχS, hnot, hχt, hst.pts_irreflSmax t ht⟩
  obtain ⟨hwt, _, -, hw⟩ := (exists_glExWitness hA hcond).choose_spec
  exact ⟨glExPick hA hcond, Or.inr ⟨t, χ, hcond, rfl⟩,
    (equivalence_canonicalE (hS5_of_mglb hA)).symm hwt,
    ((glExPick hA hcond).neg_mem_iff χ).mp hw.1.1.2⟩

/-- Condition for adding a vertical $\Diamond$-witness in the $\mathbf{MGLB}$ selective filtration.
Note that for irreflexive `GL` frames, `Formula.box χ ∉ y.carrier` always requires a strict
successor falsifying `χ`, even if `χ ∉ y.carrier`. -/
def GLVertCond (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : GLStage A)
    (y : MaxConsistent A) (χ : Formula ℕ) : Prop :=
  y ∈ st.pts ∧ Formula.box χ ∈ S ∧ Formula.box χ ∉ y.carrier

/-- Definitional expansion of `GLVertCond`. -/
lemma glVertCond_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (st : GLStage A)
    (y : MaxConsistent A) (χ : Formula ℕ) :
    GLVertCond A S st y χ = (y ∈ st.pts ∧ Formula.box χ ∈ S ∧ Formula.box χ ∉ y.carrier) := rfl

/-- Existence of a vertical $\Diamond$-witness in `irreflSmaxSet` satisfying `GLVertCond`. -/
lemma exists_glVertWitness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : GLStage A} {y : MaxConsistent A} {χ : Formula ℕ}
    (h : GLVertCond A S st y χ) :
    ∃ z : MaxConsistent A, canonicalQ A y z ∧ ¬ canonicalE A y z ∧
      z ∈ irreflSmaxSet A (vertTargetGL A (diaSubSet S) y χ.neg) ∧
      (∀ α : Formula ℕ, α.dia ∈ diaSubSet S → α.dia ∉ y.carrier →
        α ∉ z.carrier ∧ α.dia ∉ z.carrier) ∧
      (∀ t : MaxConsistent A, canonicalQ A z t → ¬ canonicalE A z t →
        ¬ simSGL A (diaSubSet S) t y) := by
  have hS5 := hS5_of_mglb hA
  have hψS : χ.neg.dia ∈ diaSubSet S := neg_dia_mem_diaSubSet h.2.1
  have hψdia : χ.neg.dia ∈ y.carrier := (neg_dia_mem_iff_box_notMem y χ).mpr h.2.2
  obtain ⟨z, hyzQ, -, hneE, hzSmax, -, hforbid, hnoRet⟩ :=
    exists_vertWitness_gl hS5 (hL_of_mglb hA) (hGL_of_mglb hA) (diaSubSet S) y χ.neg hψS hψdia
  exact ⟨z, hyzQ, hneE, hzSmax, hforbid, hnoRet⟩

/-- Chosen vertical $\Diamond$-witness for `GLVertCond`. -/
noncomputable def glVertPick {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : GLStage A} {y : MaxConsistent A} {χ : Formula ℕ}
    (h : GLVertCond A S st y χ) : MaxConsistent A :=
  (exists_glVertWitness hA h).choose

/-- Vertical $\Diamond$-step for the $\mathbf{MGLB}$ selective filtration (no horizontal step
is needed because `irreflSmaxSet` produces clean clusters). -/
noncomputable def sfGLVertStep (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : GLStage A where
  pts := st.pts ∪ {z | ∃ (y : MaxConsistent A) (χ : Formula ℕ) (h : GLVertCond A S st y χ),
    z = glVertPick hA h}
  rgen a b := st.rgen a b ∨ ∃ (χ : Formula ℕ) (h : GLVertCond A S st a χ), b = glVertPick hA h

/-- Definitional expansion of `sfGLVertStep`. -/
lemma sfGLVertStep_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : sfGLVertStep A hA S st =
      ⟨st.pts ∪ {z | ∃ (y : MaxConsistent A) (χ : Formula ℕ) (h : GLVertCond A S st y χ),
          z = glVertPick hA h},
       fun a b ↦ st.rgen a b ∨ ∃ (χ : Formula ℕ) (h : GLVertCond A S st a χ),
          b = glVertPick hA h⟩ := rfl

/-- `sfGLVertStep` extends `st`. -/
theorem sfGLVertStep_le (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : st.Le (sfGLVertStep A hA S st) :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

/-- `sfGLVertStep` preserves `GLStage.Valid` when `S` is subformula-closed. -/
theorem GLStage.Valid.vertStep {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} (hS : Formula.IsSubformulaClosed S) {st : GLStage A}
    (hst : st.Valid A S) : (sfGLVertStep A hA S st).Valid A S where
  pts_countable := hst.pts_countable.union
    (countable_exists_pair hst.pts_countable S.countable_toSet
      (fun _ _ h ↦ glVertPick hA h) fun _ _ h ↦ ⟨h.1, hS.mem_of_box h.2.1⟩)
  pts_irreflSmax := by
    rintro x (hx | ⟨y, χ, h, rfl⟩)
    · exact hst.pts_irreflSmax x hx
    · exact ⟨_, isDefinable_vertTargetGL A (diaSubSet S) y χ.neg,
        (exists_glVertWitness hA h).choose_spec.2.2.1⟩
  rgen_mem := by
    rintro a b (hab | ⟨χ, h, rfl⟩)
    · exact ⟨Or.inl (hst.rgen_mem a b hab).1, Or.inl (hst.rgen_mem a b hab).2⟩
    · exact ⟨Or.inl h.1, Or.inr ⟨a, χ, h, rfl⟩⟩
  rgen_Q := by
    rintro a b (hab | ⟨χ, h, rfl⟩)
    · exact hst.rgen_Q a b hab
    · exact (exists_glVertWitness hA h).choose_spec.1
  rgen_dia_back := by
    rintro a b (hab | ⟨χ, h, rfl⟩) δ hδS hδb
    · exact hst.rgen_dia_back a b hab δ hδS hδb
    · by_contra hδa
      have hforbid := (exists_glVertWitness hA h).choose_spec.2.2.2.1 δ hδS hδa
      exact hδb.elim hforbid.1 hforbid.2
  rgen_vert := by
    rintro a b (hab | ⟨χ, h, rfl⟩)
    · exact hst.rgen_vert a b hab
    · have hE := equivalence_canonicalE (hS5_of_mglb hA)
      obtain ⟨habQ, hab_nE, -, -, hnoRet⟩ := (exists_glVertWitness hA h).choose_spec
      exact Relation.TransGen.single ⟨a, glVertPick hA h, hE.refl a, hE.refl _,
        habQ, hab_nE, fun t hbt hbnE hsim ↦ hnoRet t hbt hbnE hsim⟩

/-- Witness guarantee of `sfGLVertStep`: every falsified `Formula.box χ ∈ S` at `y ∈ st.pts`
receives a strict `R`-successor falsifying `χ`. -/
theorem sfGLVertStep_witness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : GLStage A} {y : MaxConsistent A} (hy : y ∈ st.pts) {χ : Formula ℕ}
    (hχS : Formula.box χ ∈ S) (hnot : Formula.box χ ∉ y.carrier) :
    ∃ z ∈ (sfGLVertStep A hA S st).pts, (sfGLVertStep A hA S st).R y z ∧ χ ∉ z.carrier := by
  have hcond : GLVertCond A S st y χ := ⟨hy, hχS, hnot⟩
  have hspec := (exists_glVertWitness hA hcond).choose_spec
  have hz_mem : glVertPick hA hcond ∈ (sfGLVertStep A hA S st).pts := Or.inr ⟨y, χ, hcond, rfl⟩
  exact ⟨glVertPick hA hcond, hz_mem,
    GLStage.R_of_rgen (Or.inl hy) hz_mem (Or.inr ⟨χ, hcond, rfl⟩),
    ((glVertPick hA hcond).neg_mem_iff χ).mp hspec.2.2.1.1.1.1⟩

/-- Condition for adding a left-commutativity `(LC)` witness in the $\mathbf{MGLB}$ selective
filtration. -/
def GLLCommCond (A : Set (Formula ℕ)) (st : GLStage A) (t w : MaxConsistent A) : Prop :=
  t ∈ st.pts ∧ w ∈ st.pts ∧ (∃ u ∈ st.pts, canonicalE A t u ∧ st.R u w) ∧
    canonicalQ A t w ∧ ∃ U, IsDefinable A U ∧ w ∈ irreflSmaxSet A U

/-- Definitional expansion of `GLLCommCond`. -/
lemma glLCommCond_def (A : Set (Formula ℕ)) (st : GLStage A) (t w : MaxConsistent A) :
    GLLCommCond A st t w = (t ∈ st.pts ∧ w ∈ st.pts ∧
      (∃ u ∈ st.pts, canonicalE A t u ∧ st.R u w) ∧
      canonicalQ A t w ∧ ∃ U, IsDefinable A U ∧ w ∈ irreflSmaxSet A U) := rfl

/-- Existence of a left-commutativity `(LC)` witness satisfying `GLLCommCond`. -/
lemma exists_glLCommWitness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {st : GLStage A} {t w : MaxConsistent A} (h : GLLCommCond A st t w) :
    ∃ s : MaxConsistent A, canonicalR A t s ∧ canonicalE A s w ∧
      ∃ U, IsDefinable A U ∧ s ∈ irreflSmaxSet A (canonicalEImage A U) := by
  obtain ⟨U, hU, hwU⟩ := h.2.2.2.2
  obtain ⟨s, hs, hts, hsw⟩ := exists_lCommWitness_gl (hS5_of_mglb hA) (hL_of_mglb hA) h.2.2.2.1 hwU
  exact ⟨s, hts, hsw, U, hU, hs⟩

/-- Chosen left-commutativity witness for `GLLCommCond`. -/
noncomputable def glLCommPick {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {st : GLStage A} {t w : MaxConsistent A} (h : GLLCommCond A st t w) : MaxConsistent A :=
  (exists_glLCommWitness hA h).choose

/-- Left-commutativity `(LC)` step for the $\mathbf{MGLB}$ selective filtration. -/
noncomputable def sfGLLCommStep (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (st : GLStage A) :
    GLStage A where
  pts := st.pts ∪ {s | ∃ (t w : MaxConsistent A) (h : GLLCommCond A st t w), s = glLCommPick hA h}
  rgen a b := st.rgen a b ∨ ∃ (w : MaxConsistent A) (h : GLLCommCond A st a w), b = glLCommPick hA h

/-- Definitional expansion of `sfGLLCommStep`. -/
lemma sfGLLCommStep_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (st : GLStage A) :
    sfGLLCommStep A hA st =
      ⟨st.pts ∪ {s | ∃ (t w : MaxConsistent A) (h : GLLCommCond A st t w),
          s = glLCommPick hA h},
       fun a b ↦ st.rgen a b ∨ ∃ (w : MaxConsistent A) (h : GLLCommCond A st a w),
          b = glLCommPick hA h⟩ := rfl

/-- `sfGLLCommStep` extends `st`. -/
theorem sfGLLCommStep_le (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (st : GLStage A) :
    st.Le (sfGLLCommStep A hA st) :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

/-- `sfGLLCommStep` preserves `GLStage.Valid`. -/
theorem GLStage.Valid.lCommStep {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : GLStage A} (hst : st.Valid A S) :
    (sfGLLCommStep A hA st).Valid A S where
  pts_countable := hst.pts_countable.union
    (countable_exists_pair hst.pts_countable hst.pts_countable
      (fun _ _ h ↦ glLCommPick hA h) fun _ _ h ↦ ⟨h.1, h.2.1⟩)
  pts_irreflSmax := by
    rintro x (hx | ⟨t, w, h, rfl⟩)
    · exact hst.pts_irreflSmax x hx
    · obtain ⟨-, -, U, hU, hs⟩ := (exists_glLCommWitness hA h).choose_spec
      exact ⟨_, hU.canonicalEImage (hS5_of_mglb hA), hs⟩
  rgen_mem := by
    rintro a b (hab | ⟨w, h, rfl⟩)
    · exact ⟨Or.inl (hst.rgen_mem a b hab).1, Or.inl (hst.rgen_mem a b hab).2⟩
    · exact ⟨Or.inl h.1, Or.inr ⟨a, w, h, rfl⟩⟩
  rgen_Q := by
    rintro a b (hab | ⟨w, h, rfl⟩)
    · exact hst.rgen_Q a b hab
    · exact canonicalQ_of_R (hS5_of_mglb hA) (exists_glLCommWitness hA h).choose_spec.1
  rgen_dia_back := by
    rintro a b (hab | ⟨w, h, rfl⟩) δ hδS hδb
    · exact hst.rgen_dia_back a b hab δ hδS hδb
    · exact dia_mem_of_canonicalR (h4_of_mglb hA) (exists_glLCommWitness hA h).choose_spec.1 hδb
  rgen_vert := by
    rintro a b (hab | ⟨w, h, rfl⟩)
    · exact hst.rgen_vert a b hab
    · have hS5 := hS5_of_mglb hA; have hE := equivalence_canonicalE hS5
      obtain ⟨u, -, hauE, huwR⟩ := h.2.2.1
      have hswE := (exists_glLCommWitness hA h).choose_spec.2.1
      exact transGen_vertClusterGL_of_E_right hS5
        (transGen_vertClusterGL_of_E_left hS5 hauE (hst.R_vert huwR)) (hE.symm hswE)

/-- Witness guarantee of `sfGLLCommStep`: every `(LC)` configuration in `st` has a strict `R`
witness in `sfGLLCommStep A hA st`. -/
theorem sfGLLCommStep_witness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : GLStage A} (hst : st.Valid A S) {t u w : MaxConsistent A} (ht : t ∈ st.pts)
    (hu : u ∈ st.pts) (hw : w ∈ st.pts) (htu : canonicalE A t u) (huw : st.R u w) :
    ∃ s ∈ (sfGLLCommStep A hA st).pts, (sfGLLCommStep A hA st).R t s ∧ canonicalE A s w := by
  have htwQ : canonicalQ A t w :=
    E_comp_canonicalQ (hS5_of_mglb hA) (hL_of_mglb hA) htu (hst.R_Q hA huw)
  have hcond : GLLCommCond A st t w := ⟨ht, hw, ⟨u, hu, htu, huw⟩, htwQ, hst.pts_irreflSmax w hw⟩
  have hmem : glLCommPick hA hcond ∈ (sfGLLCommStep A hA st).pts := Or.inr ⟨t, w, hcond, rfl⟩
  exact ⟨glLCommPick hA hcond, hmem, GLStage.R_of_rgen (Or.inl ht) hmem (Or.inr ⟨w, hcond, rfl⟩),
    (exists_glLCommWitness hA hcond).choose_spec.2.1⟩

/-- Condition for adding a right-commutativity `(RC)` witness in the $\mathbf{MGLB}$ selective
filtration. -/
def GLRCommCond (A : Set (Formula ℕ)) (st : GLStage A) (t u : MaxConsistent A) : Prop :=
  t ∈ st.pts ∧ u ∈ st.pts ∧ (∃ w ∈ st.pts, st.R t w ∧ canonicalE A w u) ∧
    canonicalQ A t u ∧ ∃ U, IsDefinable A U ∧ t ∈ irreflSmaxSet A U

/-- Definitional expansion of `GLRCommCond`. -/
lemma glRCommCond_def (A : Set (Formula ℕ)) (st : GLStage A) (t u : MaxConsistent A) :
    GLRCommCond A st t u = (t ∈ st.pts ∧ u ∈ st.pts ∧
      (∃ w ∈ st.pts, st.R t w ∧ canonicalE A w u) ∧
      canonicalQ A t u ∧ ∃ U, IsDefinable A U ∧ t ∈ irreflSmaxSet A U) := rfl

/-- Existence of a right-commutativity `(RC)` witness satisfying `GLRCommCond`. -/
lemma exists_glRCommWitness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) {st : GLStage A} {t u : MaxConsistent A} (h : GLRCommCond A st t u) :
    ∃ s : MaxConsistent A, canonicalR A s u ∧ canonicalE A s t ∧
      ∃ U, IsDefinable A U ∧
        s ∈ irreflSmaxSet A (canonicalEImage A U ∩ rCommTargetGL A (diaSubSet S) u) := by
  obtain ⟨U, hU, htU⟩ := h.2.2.2.2
  obtain ⟨s, hs, hsu, hst⟩ := exists_rCommWitness_gl (hS5_of_mglb hA) (hL_of_mglb hA)
    (hR_of_mglb hA) (hGL_of_mglb hA) (diaSubSet S) htU h.2.2.2.1
  exact ⟨s, hsu, hst, U, hU, hs⟩

/-- Chosen right-commutativity witness for `GLRCommCond`. -/
noncomputable def glRCommPick {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) {st : GLStage A} {t u : MaxConsistent A} (h : GLRCommCond A st t u) :
    MaxConsistent A :=
  (exists_glRCommWitness hA S h).choose

/-- Right-commutativity `(RC)` step for the $\mathbf{MGLB}$ selective filtration. -/
noncomputable def sfGLRCommStep (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (st : GLStage A) : GLStage A where
  pts := st.pts ∪ {s | ∃ (t u : MaxConsistent A) (h : GLRCommCond A st t u), s = glRCommPick hA S h}
  rgen a b :=
    st.rgen a b ∨ ∃ (t : MaxConsistent A) (h : GLRCommCond A st t b), a = glRCommPick hA S h

/-- Definitional expansion of `sfGLRCommStep`. -/
lemma sfGLRCommStep_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : sfGLRCommStep A hA S st =
      ⟨st.pts ∪ {s | ∃ (t u : MaxConsistent A) (h : GLRCommCond A st t u),
          s = glRCommPick hA S h},
       fun a b ↦ st.rgen a b ∨ ∃ (t : MaxConsistent A) (h : GLRCommCond A st t b),
          a = glRCommPick hA S h⟩ := rfl

/-- `sfGLRCommStep` extends `st`. -/
theorem sfGLRCommStep_le (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (st : GLStage A) : st.Le (sfGLRCommStep A hA S st) :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

/-- `sfGLRCommStep` preserves `GLStage.Valid`. -/
theorem GLStage.Valid.rCommStep {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {st : GLStage A} (hst : st.Valid A S) :
    (sfGLRCommStep A hA S st).Valid A S where
  pts_countable := hst.pts_countable.union
    (countable_exists_pair hst.pts_countable hst.pts_countable
      (fun _ _ h ↦ glRCommPick hA S h) fun _ _ h ↦ ⟨h.1, h.2.1⟩)
  pts_irreflSmax := by
    rintro x (hx | ⟨t, u, h, rfl⟩)
    · exact hst.pts_irreflSmax x hx
    · obtain ⟨-, -, U, hU, hs⟩ := (exists_glRCommWitness hA S h).choose_spec
      exact ⟨_, (hU.canonicalEImage (hS5_of_mglb hA)).inter
        (isDefinable_rCommTargetGL A (diaSubSet S) u), hs⟩
  rgen_mem := by
    rintro a b (hab | ⟨t, h, rfl⟩)
    · exact ⟨Or.inl (hst.rgen_mem a b hab).1, Or.inl (hst.rgen_mem a b hab).2⟩
    · exact ⟨Or.inr ⟨t, b, h, rfl⟩, Or.inl h.2.1⟩
  rgen_Q := by
    rintro a b (hab | ⟨t, h, rfl⟩)
    · exact hst.rgen_Q a b hab
    · exact canonicalQ_of_R (hS5_of_mglb hA) (exists_glRCommWitness hA S h).choose_spec.1
  rgen_dia_back := by
    rintro a b (hab | ⟨t, h, rfl⟩) δ hδS hδb
    · exact hst.rgen_dia_back a b hab δ hδS hδb
    · exact dia_mem_of_canonicalR (h4_of_mglb hA) (exists_glRCommWitness hA S h).choose_spec.1 hδb
  rgen_vert := by
    rintro a b (hab | ⟨t, h, rfl⟩)
    · exact hst.rgen_vert a b hab
    · have hS5 := hS5_of_mglb hA
      obtain ⟨w, -, htwR, hwbE⟩ := h.2.2.1
      have hstE := (exists_glRCommWitness hA S h).choose_spec.2.1
      exact transGen_vertClusterGL_of_E_right hS5
        (transGen_vertClusterGL_of_E_left hS5 hstE (hst.R_vert htwR)) hwbE

/-- Witness guarantee of `sfGLRCommStep`: every `(RC)` configuration in `st` has a strict `R`
witness in `sfGLRCommStep A hA S st`. -/
theorem sfGLRCommStep_witness {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A) {S : Finset (Formula ℕ)}
    {st : GLStage A} (hst : st.Valid A S) {t w u : MaxConsistent A} (ht : t ∈ st.pts)
    (hw : w ∈ st.pts) (hu : u ∈ st.pts) (htw : st.R t w) (hwu : canonicalE A w u) :
    ∃ s ∈ (sfGLRCommStep A hA S st).pts, canonicalE A t s ∧ (sfGLRCommStep A hA S st).R s u := by
  have hS5 := hS5_of_mglb hA; have hE := equivalence_canonicalE hS5
  have htuQ : canonicalQ A t u := canonicalQ_comp_E hS5 (hst.R_Q hA htw) hwu
  have hcond : GLRCommCond A st t u := ⟨ht, hu, ⟨w, hw, htw, hwu⟩, htuQ, hst.pts_irreflSmax t ht⟩
  have hmem : glRCommPick hA S hcond ∈ (sfGLRCommStep A hA S st).pts := Or.inr ⟨t, u, hcond, rfl⟩
  exact ⟨glRCommPick hA S hcond, hmem,
    hE.symm (exists_glRCommWitness hA S hcond).choose_spec.2.1,
    GLStage.R_of_rgen hmem (Or.inl hu) (Or.inr ⟨t, hcond, rfl⟩)⟩

/-- Inner alternating `(LC)`/`(RC)` sequence starting from the $\exists$- and vertical
$\Diamond$-closure of `base` for $\mathbf{MGLB}$. -/
noncomputable def sfGLInnerStageOf (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (base : GLStage A) : ℕ → GLStage A
  | 0 => sfGLVertStep A hA S (sfGLExStep A hA S base)
  | j + 1 =>
    if j % 2 = 0 then sfGLLCommStep A hA (sfGLInnerStageOf A hA S base j)
    else sfGLRCommStep A hA S (sfGLInnerStageOf A hA S base j)

/-- Definitional expansion of `sfGLInnerStageOf` at `0`. -/
lemma sfGLInnerStageOf_zero (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (base : GLStage A) :
    sfGLInnerStageOf A hA S base 0 = sfGLVertStep A hA S (sfGLExStep A hA S base) := rfl

/-- Definitional expansion of `sfGLInnerStageOf` at `j + 1`. -/
lemma sfGLInnerStageOf_succ (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (base : GLStage A) (j : ℕ) :
    sfGLInnerStageOf A hA S base (j + 1) =
      if j % 2 = 0 then sfGLLCommStep A hA (sfGLInnerStageOf A hA S base j)
      else sfGLRCommStep A hA S (sfGLInnerStageOf A hA S base j) := rfl

private lemma sfGLInnerStageOf_step_le (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (base : GLStage A) (j : ℕ) :
    (sfGLInnerStageOf A hA S base j).Le (sfGLInnerStageOf A hA S base (j + 1)) := by
  rw [sfGLInnerStageOf_succ]
  split_ifs
  · exact sfGLLCommStep_le A hA _
  · exact sfGLRCommStep_le A hA S _

private lemma base_le_sfGLInnerStageOf_zero (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (base : GLStage A) :
    base.Le (sfGLInnerStageOf A hA S base 0) :=
  GLStage.le_trans (sfGLExStep_le A hA S base) (sfGLVertStep_le A hA S _)

private lemma sfGLInnerStageOf_valid (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} (hS : Formula.IsSubformulaClosed S) {base : GLStage A}
    (hbase : base.Valid A S) : ∀ j : ℕ, (sfGLInnerStageOf A hA S base j).Valid A S
  | 0 => (hbase.exStep hA hS).vertStep hA hS
  | j + 1 => by
    rw [sfGLInnerStageOf_succ]
    split_ifs
    · exact (sfGLInnerStageOf_valid A hA hS hbase j).lCommStep hA
    · exact (sfGLInnerStageOf_valid A hA hS hbase j).rCommStep hA

/-- Outer selective filtration stage `k` for $\mathbf{MGLB}$. -/
noncomputable def sfGLStage (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : ℕ → GLStage A
  | 0 => sfGLInitStage A hA φ hφ
  | k + 1 => GLStage.iUnion (sfGLInnerStageOf A hA φ.subformulas (sfGLStage A hA φ hφ k))

/-- Definitional expansion of `sfGLStage` at `0`. -/
lemma sfGLStage_zero (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : sfGLStage A hA φ hφ 0 = sfGLInitStage A hA φ hφ := rfl

/-- Definitional expansion of `sfGLStage` at `k + 1`. -/
lemma sfGLStage_succ (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) :
    sfGLStage A hA φ hφ (k + 1) =
      GLStage.iUnion (sfGLInnerStageOf A hA φ.subformulas (sfGLStage A hA φ hφ k)) := rfl

/-- Every outer `sfGLStage` embeds into the next. -/
theorem sfGLStage_step_le (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) : (sfGLStage A hA φ hφ k).Le (sfGLStage A hA φ hφ (k + 1)) :=
  GLStage.le_trans (base_le_sfGLInnerStageOf_zero A hA φ.subformulas _) (GLStage.le_iUnion _ 0)

/-- Every outer `sfGLStage` satisfies `GLStage.Valid`. -/
theorem sfGLStage_valid (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : ∀ k : ℕ, (sfGLStage A hA φ hφ k).Valid A φ.subformulas
  | 0 => sfGLInitStage_valid A hA φ hφ
  | k + 1 => GLStage.Valid.iUnion fun j ↦
      sfGLInnerStageOf_valid A hA (Formula.isSubformulaClosed_subformulas φ)
        (sfGLStage_valid A hA φ hφ k) j

/-- Limit `GLStage` for the $\mathbf{MGLB}$ selective filtration. -/
noncomputable def sfGLLimitStage (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : GLStage A :=
  GLStage.iUnion (sfGLStage A hA φ hφ)

/-- Definitional expansion of `sfGLLimitStage`. -/
lemma sfGLLimitStage_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : sfGLLimitStage A hA φ hφ = GLStage.iUnion (sfGLStage A hA φ hφ) := rfl

/-- The limit stage `sfGLLimitStage` satisfies `GLStage.Valid`. -/
theorem sfGLLimitStage_valid (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfGLLimitStage A hA φ hφ).Valid A φ.subformulas :=
  GLStage.Valid.iUnion (sfGLStage_valid A hA φ hφ)

/-- Countable 2-frame constructed by selective filtration for $\mathbf{MGLB}$ (`A ⊇ MGLBAxioms`,
`¬ Derives A φ`). -/
noncomputable def sfGLFrame (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : TwoFrame.{0} :=
  (sfGLLimitStage A hA φ hφ).toTwoFrame (hS5_of_mglb hA)

/-- Definitional expansion of `sfGLFrame`. -/
lemma sfGLFrame_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    sfGLFrame A hA φ hφ = (sfGLLimitStage A hA φ hφ).toTwoFrame (hS5_of_mglb hA) := rfl

/-- Valuation on `sfGLFrame A hA φ hφ` matching canonical membership on variables in
`φ.subformulas`. -/
def sfGLVal (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ) (hφ : ¬ Derives A φ)
    (p : ℕ) : Set (sfGLFrame A hA φ hφ).World :=
  {t | Formula.var p ∈ φ.subformulas ∧ Formula.var p ∈ t.1.carrier}

/-- Definitional expansion of `sfGLVal`. -/
lemma sfGLVal_def (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (p : ℕ) :
    sfGLVal A hA φ hφ p = {t | Formula.var p ∈ φ.subformulas ∧ Formula.var p ∈ t.1.carrier} := rfl

private lemma sfGLStage_leftComm (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) :
    ((sfGLStage A hA φ hφ k).toTwoFrame (hS5_of_mglb hA)).LeftComm := by
  cases k with
  | zero =>
    intro a b c hab hbc
    exact False.elim (by cases hbc.2.2 <;> exact ‹_›)
  | succ k =>
    intro t u w htu huw
    let f := sfGLInnerStageOf A hA φ.subformulas (sfGLStage A hA φ hφ k)
    have hmono := sfGLInnerStageOf_step_le A hA φ.subformulas (sfGLStage A hA φ hφ k)
    have hval := fun j ↦ sfGLInnerStageOf_valid A hA (Formula.isSubformulaClosed_subformulas φ)
      (sfGLStage_valid A hA φ hφ k) j
    obtain ⟨j₁, htj₁⟩ := Set.mem_iUnion.mp t.2
    obtain ⟨j₂, huwj₂⟩ := (GLStage.iUnion_R_iff hmono (fun j ↦ (hval j).rgen_mem)).mp huw
    let j₀ := max j₁ j₂
    let j := if j₀ % 2 = 0 then j₀ else j₀ + 1
    have hj_even : j % 2 = 0 := by dsimp [j]; split_ifs with h <;> omega
    have hle1 : (f j₁).Le (f j) := GLStage.le_of_mono_nat hmono
      (le_trans (le_max_left j₁ j₂) (by dsimp [j]; split_ifs <;> omega))
    have hle2 : (f j₂).Le (f j) := GLStage.le_of_mono_nat hmono
      (le_trans (le_max_right j₁ j₂) (by dsimp [j]; split_ifs <;> omega))
    have huwj : (f j).R u.1 w.1 := hle2.R_mono huwj₂
    obtain ⟨s, hs, hts, hsw⟩ :=
      sfGLLCommStep_witness hA (hval j) (hle1.1 htj₁) huwj.1 huwj.2.1 htu huwj
    have hstep : f (j + 1) = sfGLLCommStep A hA (f j) := by
      simp only [f, sfGLInnerStageOf_succ, hj_even, ↓reduceIte]
    have hle : (sfGLLCommStep A hA (f j)).Le (GLStage.iUnion f) :=
      hstep ▸ GLStage.le_iUnion f (j + 1)
    exact ⟨⟨s, hle.1 hs⟩, hle.R_mono hts, hsw⟩

private lemma sfGLStage_rightComm (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) :
    ((sfGLStage A hA φ hφ k).toTwoFrame (hS5_of_mglb hA)).RightComm := by
  cases k with
  | zero =>
    intro a b c hab hbc
    exact False.elim (by cases hab.2.2 <;> exact ‹_›)
  | succ k =>
    intro t w u htw hwu
    let f := sfGLInnerStageOf A hA φ.subformulas (sfGLStage A hA φ hφ k)
    have hmono := sfGLInnerStageOf_step_le A hA φ.subformulas (sfGLStage A hA φ hφ k)
    have hval := fun j ↦ sfGLInnerStageOf_valid A hA (Formula.isSubformulaClosed_subformulas φ)
      (sfGLStage_valid A hA φ hφ k) j
    obtain ⟨j₁, huj₁⟩ := Set.mem_iUnion.mp u.2
    obtain ⟨j₂, htwj₂⟩ := (GLStage.iUnion_R_iff hmono (fun j ↦ (hval j).rgen_mem)).mp htw
    let j₀ := max j₁ j₂
    let j := if j₀ % 2 = 0 then j₀ + 1 else j₀
    have hj_odd : j % 2 ≠ 0 := by dsimp [j]; split_ifs with h <;> omega
    have hle1 : (f j₁).Le (f j) := GLStage.le_of_mono_nat hmono
      (le_trans (le_max_left j₁ j₂) (by dsimp [j]; split_ifs <;> omega))
    have hle2 : (f j₂).Le (f j) := GLStage.le_of_mono_nat hmono
      (le_trans (le_max_right j₁ j₂) (by dsimp [j]; split_ifs <;> omega))
    have htwj : (f j).R t.1 w.1 := hle2.R_mono htwj₂
    obtain ⟨s, hs, hts, hsu⟩ :=
      sfGLRCommStep_witness hA (hval j) htwj.1 htwj.2.1 (hle1.1 huj₁) htwj hwu
    have hstep : f (j + 1) = sfGLRCommStep A hA φ.subformulas (f j) := by
      simp only [f, sfGLInnerStageOf_succ, hj_odd, ↓reduceIte]
    have hle : (sfGLRCommStep A hA φ.subformulas (f j)).Le (GLStage.iUnion f) :=
      hstep ▸ GLStage.le_iUnion f (j + 1)
    exact ⟨⟨s, hle.1 hs⟩, hts, hle.R_mono hsu⟩

/-- Left commutativity of `sfGLFrame A hA φ hφ`. -/
theorem sfGLFrame_leftComm (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfGLFrame A hA φ hφ).LeftComm := by
  intro t u w htu huw
  have hmono := sfGLStage_step_le A hA φ hφ
  have hval := sfGLStage_valid A hA φ hφ
  obtain ⟨k₁, htk₁⟩ := Set.mem_iUnion.mp t.2
  obtain ⟨k₂, huwk₂⟩ := (GLStage.iUnion_R_iff hmono (fun k ↦ (hval k).rgen_mem)).mp huw
  let k := max k₁ k₂
  have htk : t.1 ∈ (sfGLStage A hA φ hφ k).pts :=
    (GLStage.le_of_mono_nat hmono (le_max_left k₁ k₂)).1 htk₁
  have huwk : (sfGLStage A hA φ hφ k).R u.1 w.1 :=
    (GLStage.le_of_mono_nat hmono (le_max_right k₁ k₂)).R_mono huwk₂
  obtain ⟨s, hts, hsw⟩ := sfGLStage_leftComm A hA φ hφ k
    ⟨t.1, htk⟩ ⟨u.1, huwk.1⟩ ⟨w.1, huwk.2.1⟩ htu huwk
  have hle := GLStage.le_iUnion (sfGLStage A hA φ hφ) k
  exact ⟨⟨s.1, hle.1 s.2⟩, hle.R_mono hts, hsw⟩

/-- Right commutativity of `sfGLFrame A hA φ hφ`. -/
theorem sfGLFrame_rightComm (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfGLFrame A hA φ hφ).RightComm := by
  intro t w u htw hwu
  have hmono := sfGLStage_step_le A hA φ hφ
  have hval := sfGLStage_valid A hA φ hφ
  obtain ⟨k₁, huk₁⟩ := Set.mem_iUnion.mp u.2
  obtain ⟨k₂, htwk₂⟩ := (GLStage.iUnion_R_iff hmono (fun k ↦ (hval k).rgen_mem)).mp htw
  let k := max k₁ k₂
  have huk : u.1 ∈ (sfGLStage A hA φ hφ k).pts :=
    (GLStage.le_of_mono_nat hmono (le_max_left k₁ k₂)).1 huk₁
  have htwk : (sfGLStage A hA φ hφ k).R t.1 w.1 :=
    (GLStage.le_of_mono_nat hmono (le_max_right k₁ k₂)).R_mono htwk₂
  obtain ⟨s, hts, hsu⟩ := sfGLStage_rightComm A hA φ hφ k
    ⟨t.1, htwk.1⟩ ⟨w.1, htwk.2.1⟩ ⟨u.1, huk⟩ htwk hwu
  have hle := GLStage.le_iUnion (sfGLStage A hA φ hφ) k
  exact ⟨⟨s.1, hle.1 s.2⟩, hts, hle.R_mono hsu⟩

/-- Countability of `sfGLFrame A hA φ hφ`. -/
theorem sfGLFrame_countable (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : Countable (sfGLFrame A hA φ hφ).World :=
  (sfGLLimitStage_valid A hA φ hφ).countable_world (hS5_of_mglb hA)

/-- Truth Lemma for the $\mathbf{MGLB}$ selective filtration: for every `t` in `sfGLFrame` and
every `ψ ∈ φ.subformulas`, satisfaction under `sfGLVal` agrees with `ψ ∈ t.1.carrier`. -/
theorem sfGLFrame_truthLemma (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (t : (sfGLFrame A hA φ hφ).World) {ψ : Formula ℕ}
    (hψ : ψ ∈ φ.subformulas) :
    ψ.Satisfies (sfGLFrame A hA φ hφ) (sfGLVal A hA φ hφ) t ↔ ψ ∈ t.1.carrier := by
  have hS := Formula.isSubformulaClosed_subformulas φ
  induction ψ generalizing t with
  | var p =>
    simp only [Formula.satisfies_var, sfGLVal_def, Set.mem_ofPred_eq, hψ, true_and]
  | bot =>
    simp only [Formula.satisfies_bot, MaxConsistent.bot_mem_iff]
  | imp α β ihα ihβ =>
    simp only [Formula.satisfies_imp, MaxConsistent.imp_mem_iff]
    exact imp_congr (ihα t (hS.mem_left hψ)) (ihβ t (hS.mem_right hψ))
  | box χ ih =>
    simp only [Formula.satisfies_box]
    have hχS : χ ∈ φ.subformulas := hS.mem_of_box hψ
    constructor
    · intro hSat
      by_contra hnot
      obtain ⟨k, htk⟩ := Set.mem_iUnion.mp t.2
      have htk_ex : t.1 ∈ (sfGLExStep A hA φ.subformulas (sfGLStage A hA φ hφ k)).pts := Or.inl htk
      obtain ⟨z, hz0, htz0, hχz⟩ := sfGLVertStep_witness hA htk_ex hψ hnot
      have hle1 : (sfGLInnerStageOf A hA φ.subformulas (sfGLStage A hA φ hφ k) 0).Le
          (sfGLStage A hA φ hφ (k + 1)) := GLStage.le_iUnion _ 0
      have hle2 : (sfGLStage A hA φ hφ (k + 1)).Le (sfGLLimitStage A hA φ hφ) :=
        GLStage.le_iUnion _ (k + 1)
      have hle := GLStage.le_trans hle1 hle2
      exact hχz ((ih ⟨z, hle.1 hz0⟩ hχS).mp (hSat ⟨z, hle.1 hz0⟩ (hle.R_mono htz0)))
    · intro hbox u htu
      exact (ih u hχS).mpr
        ((sfGLLimitStage_valid A hA φ hφ).R_box_forth htu hψ hbox).1
  | all χ ih =>
    simp only [Formula.satisfies_all]
    have hχS : χ ∈ φ.subformulas := hS.mem_of_all hψ
    constructor
    · intro hSat
      by_contra hnot
      by_cases hχt : χ ∈ t.1.carrier
      · obtain ⟨k, htk⟩ := Set.mem_iUnion.mp t.2
        obtain ⟨w, hwEx, htwE, hχw⟩ :=
          sfGLExStep_witness hA (sfGLStage_valid A hA φ hφ k) htk hψ hnot hχt
        have hle0 : (sfGLExStep A hA φ.subformulas (sfGLStage A hA φ hφ k)).Le
            (sfGLInnerStageOf A hA φ.subformulas (sfGLStage A hA φ hφ k) 0) :=
          sfGLVertStep_le A hA φ.subformulas _
        have hle : (sfGLExStep A hA φ.subformulas (sfGLStage A hA φ hφ k)).Le
            (sfGLLimitStage A hA φ hφ) :=
          GLStage.le_trans hle0
            (GLStage.le_trans (GLStage.le_iUnion _ 0)
              (GLStage.le_iUnion (sfGLStage A hA φ hφ) (k + 1)))
        exact hχw ((ih ⟨w, hle.1 hwEx⟩ hχS).mp (hSat ⟨w, hle.1 hwEx⟩ htwE))
      · exact hχt ((ih t hχS).mp (hSat t ((equivalence_canonicalE (hS5_of_mglb hA)).refl t.1)))
    · intro hall u htu
      exact (ih u hχS).mpr (htu χ hall)

/-- `sfGLFrame A hA φ hφ` refutes `φ`. -/
theorem sfGLFrame_not_validOnFrame (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : ¬ φ.ValidOnFrame (sfGLFrame A hA φ hφ) := by
  intro hValid
  have hx0 : sfGLInitPoint A hA φ hφ ∈ (sfGLLimitStage A hA φ hφ).pts :=
    (GLStage.le_iUnion (sfGLStage A hA φ hφ) 0).1 (Set.mem_singleton _)
  have hSat := hValid (sfGLVal A hA φ hφ) ⟨sfGLInitPoint A hA φ hφ, hx0⟩
  have hnot := ((sfGLInitPoint A hA φ hφ).neg_mem_iff φ).mp (sfGLInitPoint_spec A hA φ hφ).1.1
  exact hnot ((sfGLFrame_truthLemma A hA φ hφ ⟨sfGLInitPoint A hA φ hφ, hx0⟩
    (Formula.self_mem_subformulas φ)).mp hSat)

private lemma vertClusterGL_chain_head_Q {A : Set (Formula ℕ)} (hA : MGLBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} {x y : MaxConsistent A}
    (h : Relation.TransGen (VertClusterGL A S) x y) :
    ∃ a b : MaxConsistent A, canonicalE A x a ∧ VertEdgeGL A S a b ∧
      (canonicalE A b y ∨ canonicalQ A b y) := by
  have hS5 := hS5_of_mglb hA; have hL := hL_of_mglb hA; have hE := equivalence_canonicalE hS5
  rcases Relation.TransGen.head'_iff.mp h with ⟨w, ⟨a, b, hxa, hwb, hve⟩, hrt⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrt with heq | htg2
  · exact ⟨a, b, hxa, hve, Or.inl (heq ▸ hE.symm hwb)⟩
  · exact ⟨a, b, hxa, hve,
      Or.inr (E_comp_canonicalQ hS5 hL (hE.symm hwb) (transGen_vertClusterGL_Q hA htg2))⟩

private lemma card_diaSubSet_le (S : Finset (Formula ℕ)) : (diaSubSet S).card ≤ S.card := by
  classical
  let f : Formula ℕ → Formula ℕ := fun β ↦ match β with | Formula.box χ => χ.neg.dia | _ => β
  have hsub : diaSubSet S ⊆ S.image f := by
    intro γ hγ
    obtain ⟨χ, hχS, rfl⟩ := mem_diaSubSet_iff.mp hγ
    exact Finset.mem_image.mpr ⟨Formula.box χ, hχS, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Depth bound `2 ^ (φ.subformulas.card + 1)` for `sfGLFrame A hA φ hφ`. -/
theorem sfGLFrame_depthLe (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    (sfGLFrame A hA φ hφ).DepthLe (2 ^ (φ.subformulas.card + 1)) := by
  intro L c hc
  by_contra hlt
  have hS5 := hS5_of_mglb hA; have hL := hL_of_mglb hA; have h4 := h4_of_mglb hA
  have hE := equivalence_canonicalE hS5
  have hval := sfGLLimitStage_valid A hA φ hφ
  have hT : (sfGLFrame A hA φ hφ).toKripkeFrame.IsTrans := GLStage.toTwoFrame_isTrans _ _
  let D := diaSubSet φ.subformulas
  have hstep : ∀ (i : ℕ) (hi : i + 1 < L),
      ∃ a b : MaxConsistent A, canonicalE A (c ⟨i, Nat.lt_of_succ_lt hi⟩).1 a ∧
        VertEdgeGL A D a b ∧ (canonicalE A b (c ⟨i + 1, hi⟩).1 ∨
          canonicalQ A b (c ⟨i + 1, hi⟩).1) :=
    fun i hi ↦ vertClusterGL_chain_head_Q hA (hval.R_vert (hc i hi).1)
  let a : Fin L → MaxConsistent A := fun i ↦
    if h : i.1 + 1 < L then (hstep i.1 h).choose else (c i).1
  have haE : ∀ i : Fin L, canonicalE A (c i).1 (a i) := fun i ↦ by
    dsimp [a]
    split_ifs with h
    · exact (hstep i.1 h).choose_spec.choose_spec.1
    · exact hE.refl _
  let q := 2 ^ D.card + 1
  have hD_le : 2 ^ D.card ≤ 2 ^ φ.subformulas.card :=
    Nat.pow_le_pow_right (by omega) (card_diaSubSet_le φ.subformulas)
  have hL_gt : 2 * 2 ^ D.card < L := by
    have hpow : 2 ^ (φ.subformulas.card + 1) = 2 * 2 ^ φ.subformulas.card := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have h2q : ∀ r : Fin q, 2 * r.1 < L := fun r ↦ by omega
  let ev : Fin q → MaxConsistent A := fun r ↦ a ⟨2 * r.1, h2q r⟩
  have hpair : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → ¬ simSGL A D (ev r₁) (ev r₂) := by
    have hlt_case : ∀ {r₁ r₂ : Fin q}, r₁ < r₂ → ¬ simSGL A D (ev r₁) (ev r₂) := by
      intro r₁ r₂ hr12 hsim
      let i := 2 * r₁.1; let j := 2 * r₂.1
      have hi1 : i + 1 < L := by
        have hr2_le : r₂.1 ≤ 2 ^ D.card := Nat.lt_succ_iff.mp r₂.2
        have hr1_lt : r₁.1 < r₂.1 := hr12
        omega
      have hij : (⟨i + 1, hi1⟩ : Fin L) < ⟨j, h2q r₂⟩ := by
        change i + 1 < j; omega
      have hspec := (hstep i hi1).choose_spec.choose_spec
      set b := (hstep i hi1).choose_spec.choose
      have ha_eq : ev r₁ = (hstep i hi1).choose := by
        simp only [ev, a, hi1, ↓reduceDIte, i]
      have h1j_Q : canonicalQ A (c ⟨i + 1, hi1⟩).1 (c ⟨j, h2q r₂⟩).1 :=
        hval.R_Q hA (hc.rel_of_lt hT hij)
      have hbj_Q : canonicalQ A b (ev r₂) := by
        have hbj_c : canonicalQ A b (c ⟨j, h2q r₂⟩).1 := by
          rcases hspec.2.2 with hEb | hQb
          · exact E_comp_canonicalQ hS5 hL hEb h1j_Q
          · exact canonicalQ_trans hS5 hL h4 hQb h1j_Q
        exact canonicalQ_comp_E hS5 hbj_c (haE ⟨j, h2q r₂⟩)
      have hbj_nE : ¬ canonicalE A b (ev r₂) := by
        intro hbjE
        rcases hspec.2.2 with hEb | hQb
        · have h1j_E : canonicalE A (c ⟨i + 1, hi1⟩).1 (c ⟨j, h2q r₂⟩).1 :=
            hE.trans (hE.symm hEb) (hE.trans hbjE (hE.symm (haE ⟨j, h2q r₂⟩)))
          exact hval.not_E_of_R hA (hc.rel_of_lt hT hij) h1j_E
        · have h1j_Q' : canonicalQ A (c ⟨j, h2q r₂⟩).1 (c ⟨i + 1, hi1⟩).1 :=
            E_comp_canonicalQ hS5 hL (hE.trans (haE ⟨j, h2q r₂⟩) (hE.symm hbjE)) hQb
          obtain ⟨U, -, h1U⟩ := hval.pts_irreflSmax (c ⟨i + 1, hi1⟩).1 (c ⟨i + 1, hi1⟩).2
          exact h1U.2 (c ⟨i + 1, hi1⟩).1 h1U.1.1
            (canonicalQ_trans hS5 hL h4 h1j_Q h1j_Q')
      exact hspec.2.1.2.2 (ev r₂) hbj_Q hbj_nE (ha_eq ▸ simSGL_symm hsim)
    intro r₁ r₂ hne
    rcases lt_trichotomy r₁ r₂ with hlt' | rfl | hgt'
    · exact hlt_case hlt'
    · exact False.elim (hne rfl)
    · exact fun hsim ↦ hlt_case hgt' (simSGL_symm hsim)
  have hle := card_le_pow_of_pairwise_not_simSGL hpair
  omega

/-- Combined $\mathbf{MGLB}$ selective filtration theorem: `sfGLFrame A hA φ hφ` is a countable
$\mathbf{MGLB}$-frame of depth at most $2^{|S|+1}$ refuting `φ`. -/
theorem sfGLFrame_isMGLBFrame_depthLe (A : Set (Formula ℕ)) (hA : MGLBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    (sfGLFrame A hA φ hφ).IsMGLBFrame ∧
      (sfGLFrame A hA φ hφ).DepthLe (2 ^ (φ.subformulas.card + 1)) := by
  have hDepth := sfGLFrame_depthLe A hA φ hφ
  have hT : (sfGLFrame A hA φ hφ).toKripkeFrame.IsTrans := GLStage.toTwoFrame_isTrans _ _
  have hI : (sfGLFrame A hA φ hφ).toKripkeFrame.IsIrrefl := fun x hxx ↦
    (sfGLLimitStage_valid A hA φ hφ).R_irrefl hA x.1 hxx
  exact ⟨⟨⟨sfGLFrame_leftComm A hA φ hφ, sfGLFrame_rightComm A hA φ hφ⟩,
      KripkeFrame.isGLFrame_of_trans_irrefl_depthLe ⟨hT, hI, hDepth⟩⟩, hDepth⟩

end MGLBSelectiveFiltration

end Papers.arxiv_2512_09381
