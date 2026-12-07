module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, "Fixed-Point Traps and
   Identity Emergence in Educational Feedback Systems", arXiv:2505.21038 (v1),
   https://arxiv.org/abs/2505.21038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21038.CollapseSystem
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Fixed-Point Traps, Creativity Blockage, and Sharpness Counterexample

Formalizes Sections 3 and 4 of Faruk Alpay, *Fixed-Point Traps and Identity Emergence in
Educational Feedback Systems* (`arXiv:2505.21038v1`), together with the sharp repaired hypotheses
for Theorem 3.1 / Corollary 3.1 / Theorem 4.1, concrete non-vacuity witnesses on `Type u` and
`Pointed.{u}`, and disproofs of the literally false claims in Sections 3 and 4.

## Main declarations

* `Papers.arxiv_2505_21038.ExhibitsPhiEmergence`: convergence of a coherent transfinite
  `φ`-chain (`TransfiniteChain`) to the carrier of an initial `φ`-algebra.
* `Papers.arxiv_2505_21038.ExamGradeCollapseSystem.no_simultaneous_fixedPoint`: when `entropy`
  is isomorphism-invariant, no object can simultaneously be a fixed point of `gen` (`φ`) and of
  `composite` (`F = E ∘ φ`).
* `Papers.arxiv_2505_21038.ExamGradeCollapseSystem.initial_gen_algebra_not_composite_fixedPoint`
  and `Papers.arxiv_2505_21038.ExamGradeCollapseSystem.phiEmergence_not_composite_fixedPoint`:
  repaired Theorem 4.1 (Categorical Blocking of Creativity), showing that any emergent initial
  `φ`-algebra `μ_φ` (reached by a convergent `TransfiniteChain`) is a fixed point of `φ` yet
  fails to be a fixed point of `F = E ∘ φ`.
* `Papers.arxiv_2505_21038.ExamGradeCollapseSystem.no_composite_initial_algebra_of_entropy_le`
  and `no_nontrivial_composite_initial_algebra_of_noninflationary`: the sharp repaired forms of
  Theorem 3.1 and Corollary 3.1 under isomorphism invariance of `entropy` and the
  non-inflationary bound `entropy (gen.obj X) ≤ entropy X`.
* `Papers.arxiv_2505_21038.setCollapseSystem` and
  `Papers.arxiv_2505_21038.setCollapseSystem_counterexample_to_unbounded_thm31`: a concrete
  exam-grade collapse system on `Type u` with isomorphism-invariant cardinality entropy whose
  composite functor `F = E ∘ φ` admits the nontrivial initial algebra `(PUnit, id)`.
* `Papers.arxiv_2505_21038.pointedCollapseSystem` and
  `Papers.arxiv_2505_21038.pointedCollapseSystem_witness`: a non-vacuous witness on `Pointed.{u}`
  jointly satisfying `IsIsoInvariant` and the non-inflationary entropy bound.

## Source correspondence

* Definition 4.1 (`arXiv:2505.21038v1`, Section 4): `ExhibitsPhiEmergence` (and
  `setGenFunctor_nonunique_fixedPoint` refuting the literal fixed-point uniqueness sentence).
* Theorem 4.1 (`arXiv:2505.21038v1`, Section 4): `no_simultaneous_fixedPoint`,
  `initial_gen_algebra_not_composite_fixedPoint`, `phiEmergence_not_composite_fixedPoint`, and
  `setCollapseSystem_counterexample_to_literal_thm41`.
* Theorem 3.1 and Corollary 3.1 (`arXiv:2505.21038v1`, Section 3):
  `no_composite_fixedPoint_of_entropy_le`, `no_composite_initial_algebra_of_entropy_le`,
  `no_nontrivial_composite_initial_algebra_of_noninflationary`,
  `no_nontrivial_composite_fixedPoint_of_noninflationary`, and
  `composite_transfiniteChain_trivial_of_noninflationary` (with literal claims refuted by
  `setCollapseSystem_counterexample_to_unbounded_thm31`,
  `no_nontrivial_initial_algebra_not_iff_no_nontrivial_fixedPoint`, and
  `setCollapseSystem_has_terminal_composite_algebra`).

In `arXiv:2505.21038v1`, Section 3 (Theorem 3.1 and Corollary 3.1), the proof deduces
`E(φ(μ)) ≇ μ` from `h(E(φ(μ))) < h(φ(μ))` without assuming isomorphism invariance of `h` or
the upper bound `h(φ(μ)) ≤ h(μ)`. See `README.md` (`## Refuted Key Results` and
`## Formalization Notes`) and `setCollapseSystem_counterexample_to_unbounded_thm31`.
-/

public section

universe w' w v u

open CategoryTheory

namespace Papers.arxiv_2505_21038

section ObstructionTheorems

variable {C : Type u} [Category.{v} C]

/-- An endofunctor `φ : C ⥤ C` exhibits `φ`-emergence of identity (Definition 4.1) if there
exists a coherent transfinite `φ`-chain `c : TransfiniteChain.{w} φ` converging at some ordinal
stage `stage` to the carrier `A.a` of an initial `φ`-algebra `(A, hA)`. -/
def ExhibitsPhiEmergence (φ : C ⥤ C) : Prop :=
  ∃ (c : TransfiniteChain.{w} φ) (stage : Ordinal.{w}) (A : Endofunctor.Algebra φ),
    c.ConvergesAt stage ∧ Nonempty (Limits.IsInitial A) ∧ Nonempty (c.chain.obj stage ≅ A.a)

@[simp]
theorem exhibitsPhiEmergence_iff {φ : C ⥤ C} :
    ExhibitsPhiEmergence.{w} φ ↔
      ∃ (c : TransfiniteChain.{w} φ) (stage : Ordinal.{w}) (A : Endofunctor.Algebra φ),
        c.ConvergesAt stage ∧ Nonempty (Limits.IsInitial A) ∧
          Nonempty (c.chain.obj stage ≅ A.a) :=
  by rfl

/-- If `φ` exhibits `φ`-emergence of identity, then `φ` admits an initial `φ`-algebra. -/
theorem ExhibitsPhiEmergence.exists_initial_algebra {φ : C ⥤ C}
    (hφ : ExhibitsPhiEmergence.{w} φ) :
    ∃ A : Endofunctor.Algebra φ, Nonempty (Limits.IsInitial A) := by
  rcases hφ with ⟨_, _, A, _, hA, _⟩
  exact ⟨A, hA⟩

/-- By Lambek's Lemma (or directly from convergence of the transfinite `φ`-chain), if `φ`
exhibits `φ`-emergence of identity, then `φ` admits a fixed-point object `X ≅ φ.obj X`. -/
theorem ExhibitsPhiEmergence.exists_fixedPoint {φ : C ⥤ C} (hφ : ExhibitsPhiEmergence.{w} φ) :
    ∃ X : C, IsEndofunctorFixedPoint φ X := by
  rcases hφ with ⟨_, _, A, _, ⟨hA⟩, _⟩
  exact ⟨A.a, lambek_fixedPoint hA⟩

/-- When `entropy` is isomorphism-invariant, no object `X : C` can simultaneously be a fixed
point of `gen` (`φ`) and a fixed point of `composite` (`F = E ∘ φ`). -/
theorem ExamGradeCollapseSystem.no_simultaneous_fixedPoint (sys : ExamGradeCollapseSystem.{w} C)
    (hh : IsIsoInvariant sys.entropy) (X : C)
    (hgen : IsEndofunctorFixedPoint sys.gen X)
    (hcomp : IsEndofunctorFixedPoint sys.composite X) : False := by
  rw [isEndofunctorFixedPoint_iff] at hgen hcomp
  rcases hgen with ⟨egen⟩
  rcases hcomp with ⟨ecomp⟩
  have heq : sys.entropy (sys.composite.obj X) = sys.entropy (sys.gen.obj X) :=
    (hh.eq_of_iso ecomp).symm.trans (hh.eq_of_iso egen)
  exact ne_of_lt (sys.entropy_lt_gen X) heq

/-- Under isomorphism-invariant entropy, any fixed point of `gen` (`φ`) fails to be a fixed point
of `composite` (`F = E ∘ φ`). -/
theorem ExamGradeCollapseSystem.not_composite_fixedPoint_of_gen_fixedPoint
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy) {X : C}
    (hgen : IsEndofunctorFixedPoint sys.gen X) :
    ¬ IsEndofunctorFixedPoint sys.composite X :=
  fun hcomp ↦ sys.no_simultaneous_fixedPoint hh X hgen hcomp

/-- Categorical Blocking of Creativity: when `entropy` is isomorphism-invariant, the carrier `A.a`
of any initial `gen`-algebra `(A, hA)` is a fixed point of `gen`, yet is categorically blocked
from being a fixed point of the composite collapse functor `composite = gen ⋙ collapse`. -/
theorem ExamGradeCollapseSystem.initial_gen_algebra_not_composite_fixedPoint
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    {A : Endofunctor.Algebra sys.gen} (hA : Limits.IsInitial A) :
    IsEndofunctorFixedPoint sys.gen A.a ∧ ¬ IsEndofunctorFixedPoint sys.composite A.a :=
  ⟨lambek_fixedPoint hA, sys.not_composite_fixedPoint_of_gen_fixedPoint hh (lambek_fixedPoint hA)⟩

/-- If a transfinite `gen`-chain `c` converges at `stage`, then under isomorphism-invariant
entropy the stabilized stage `c.chain.obj stage` is a fixed point of `gen` yet cannot be a
fixed point of `composite = gen ⋙ collapse`. -/
theorem ExamGradeCollapseSystem.transfiniteChain_converges_not_composite_fixedPoint
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    {c : TransfiniteChain.{w'} sys.gen} {stage : Ordinal.{w'}}
    (hc : c.ConvergesAt stage) :
    IsEndofunctorFixedPoint sys.gen (c.chain.obj stage) ∧
      ¬ IsEndofunctorFixedPoint sys.composite (c.chain.obj stage) := by
  rw [TransfiniteChain.convergesAt_iff] at hc
  exact ⟨hc, sys.not_composite_fixedPoint_of_gen_fixedPoint hh hc⟩

/-- Categorical Blocking of Creativity (transfinite `φ`-emergence form, Theorem 4.1): when
`entropy` is isomorphism-invariant and `gen` (`φ`) exhibits `φ`-emergence via a convergent
transfinite `gen`-chain `c` at `stage` isomorphic to an initial `gen`-algebra `A`, neither
`c.chain.obj stage` nor `A.a` can be a fixed point of `composite = gen ⋙ collapse`. -/
theorem ExamGradeCollapseSystem.phiEmergence_not_composite_fixedPoint
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    (hφ : ExhibitsPhiEmergence.{w'} sys.gen) :
    ∃ (c : TransfiniteChain.{w'} sys.gen) (stage : Ordinal.{w'})
      (A : Endofunctor.Algebra sys.gen),
      c.ConvergesAt stage ∧ Nonempty (Limits.IsInitial A) ∧
      Nonempty (c.chain.obj stage ≅ A.a) ∧
      IsEndofunctorFixedPoint sys.gen (c.chain.obj stage) ∧
      ¬ IsEndofunctorFixedPoint sys.composite (c.chain.obj stage) ∧
      ¬ IsEndofunctorFixedPoint sys.composite A.a := by
  rcases hφ with ⟨c, stage, A, hc, ⟨hA⟩, ⟨e⟩⟩
  have hfix : IsEndofunctorFixedPoint sys.gen (c.chain.obj stage) := by
    rwa [TransfiniteChain.convergesAt_iff] at hc
  exact ⟨c, stage, A, hc, ⟨hA⟩, ⟨e⟩, hfix,
    sys.not_composite_fixedPoint_of_gen_fixedPoint hh hfix,
    (sys.initial_gen_algebra_not_composite_fixedPoint hh hA).2⟩

/-- Under isomorphism-invariant entropy, the carrier of an initial `gen`-algebra cannot be
isomorphic to the carrier of an initial `composite`-algebra. -/
theorem ExamGradeCollapseSystem.no_composite_initial_iso_gen_initial
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    {A : Endofunctor.Algebra sys.gen} (hA : Limits.IsInitial A)
    {B : Endofunctor.Algebra sys.composite} (hB : Limits.IsInitial B) :
    IsEmpty (A.a ≅ B.a) := by
  refine ⟨fun e ↦ ?_⟩
  have hBfix : IsEndofunctorFixedPoint sys.composite B.a := lambek_fixedPoint hB
  have hAfix : IsEndofunctorFixedPoint sys.composite A.a := hBfix.of_iso e.symm
  exact (sys.initial_gen_algebra_not_composite_fixedPoint hh hA).2 hAfix

/-- Sharp fixed-point obstruction: under isomorphism-invariant entropy, no object `X` satisfying
`entropy (gen.obj X) ≤ entropy X` can be a fixed point of `composite = gen ⋙ collapse`. -/
theorem ExamGradeCollapseSystem.no_composite_fixedPoint_of_entropy_le
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy) {X : C}
    (hle : sys.entropy (sys.gen.obj X) ≤ sys.entropy X) :
    ¬ IsEndofunctorFixedPoint sys.composite X := by
  intro hcomp
  rw [isEndofunctorFixedPoint_iff] at hcomp
  rcases hcomp with ⟨ecomp⟩
  have hlt : sys.entropy (sys.composite.obj X) < sys.entropy X :=
    lt_of_lt_of_le (sys.entropy_lt_gen X) hle
  exact ne_of_lt hlt (hh.eq_of_iso ecomp).symm

/-- Sharp initial-algebra obstruction: under isomorphism-invariant entropy, `composite` admits no
initial algebra `(A, hA)` whose carrier satisfies `entropy (gen.obj A.a) ≤ entropy A.a`. -/
theorem ExamGradeCollapseSystem.no_composite_initial_algebra_of_entropy_le
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    {A : Endofunctor.Algebra sys.composite} (hA : Limits.IsInitial A)
    (hle : sys.entropy (sys.gen.obj A.a) ≤ sys.entropy A.a) : False :=
  sys.no_composite_fixedPoint_of_entropy_le hh hle (lambek_fixedPoint hA)

/-- Repaired nonexistence of nontrivial initial `composite`-algebras: when `entropy` is
isomorphism-invariant and `gen` does not increase entropy on objects non-isomorphic to the initial
object `Limits.initial C`, every initial `composite`-algebra has carrier isomorphic to
`Limits.initial C`. -/
theorem ExamGradeCollapseSystem.no_nontrivial_composite_initial_algebra_of_noninflationary
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    (hnoninf : ∀ X : C, IsEmpty (X ≅ @Limits.initial C _ sys.hasInitial) →
      sys.entropy (sys.gen.obj X) ≤ sys.entropy X)
    (A : Endofunctor.Algebra sys.composite) (hA : Limits.IsInitial A) :
    Nonempty (A.a ≅ @Limits.initial C _ sys.hasInitial) := by
  by_contra hnot
  have hempty : IsEmpty (A.a ≅ @Limits.initial C _ sys.hasInitial) := ⟨fun e ↦ hnot ⟨e⟩⟩
  exact sys.no_composite_initial_algebra_of_entropy_le hh hA (hnoninf A.a hempty)

/-- Repaired nonexistence of nontrivial `composite`-fixed points under non-inflationary `gen`. -/
theorem ExamGradeCollapseSystem.no_nontrivial_composite_fixedPoint_of_noninflationary
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    (hnoninf : ∀ X : C, IsEmpty (X ≅ @Limits.initial C _ sys.hasInitial) →
      sys.entropy (sys.gen.obj X) ≤ sys.entropy X)
    {X : C} (hfix : IsEndofunctorFixedPoint sys.composite X) :
    Nonempty (X ≅ @Limits.initial C _ sys.hasInitial) := by
  by_contra hnot
  have hempty : IsEmpty (X ≅ @Limits.initial C _ sys.hasInitial) := ⟨fun e ↦ hnot ⟨e⟩⟩
  exact sys.no_composite_fixedPoint_of_entropy_le hh (hnoninf X hempty) hfix

/-- Under isomorphism-invariant entropy and non-inflationary `gen`, any transfinite
`composite`-chain can converge only at a stage isomorphic to `Limits.initial C`. -/
theorem ExamGradeCollapseSystem.composite_transfiniteChain_trivial_of_noninflationary
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    (hnoninf : ∀ X : C, IsEmpty (X ≅ @Limits.initial C _ sys.hasInitial) →
      sys.entropy (sys.gen.obj X) ≤ sys.entropy X)
    {c : TransfiniteChain.{w'} sys.composite} {stage : Ordinal.{w'}}
    (hc : c.ConvergesAt stage) :
    Nonempty (c.chain.obj stage ≅ @Limits.initial C _ sys.hasInitial) := by
  rw [TransfiniteChain.convergesAt_iff] at hc
  exact sys.no_nontrivial_composite_fixedPoint_of_noninflationary hh hnoninf hc

/-- Every endofunctor `F` on a category with a terminal object admits a terminal `F`-algebra. -/
@[expose] noncomputable def terminalAlgebra (F : C ⥤ C) [Limits.HasTerminal C] :
    Endofunctor.Algebra F where
  a := Limits.terminal C
  str := Limits.terminal.from (F.obj (Limits.terminal C))

/-- The terminal object carries a terminal `F`-algebra in `Endofunctor.Algebra F`, refuting
Corollary 3.1's literal assertion that the category of `F`-algebras has no terminal object. -/
noncomputable def terminalAlgebraIsTerminal (F : C ⥤ C) [Limits.HasTerminal C] :
    Limits.IsTerminal (terminalAlgebra F) :=
  Limits.IsTerminal.ofUniqueHom
    (fun B ↦
      { f := Limits.terminal.from B.a
        h := Limits.terminal.hom_ext _ _ })
    (fun _ m ↦ by
      ext
      exact Limits.terminal.hom_ext _ _)

end ObstructionTheorems

section SetCounterexample

/-- Generative endofunctor `X ↦ X ⊕ Bool` on `Type u`, adjoining two distinct elements at each
step. -/
@[expose] def setGenFunctor : Type u ⥤ Type u where
  obj X := X ⊕ Bool
  map f := ↾Sum.map f id
  map_id _ := by
    ext x
    cases x <;> rfl
  map_comp _ _ := by
    ext x
    cases x <;> rfl

/-- Collapse endofunctor `Y ↦ PUnit` on `Type u`, collapsing every state to a single grade. -/
@[expose] def setCollapseFunctor : Type u ⥤ Type u where
  obj _ := PUnit
  map _ := ↾fun _ ↦ PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Natural transformation `ε_X : X ⊕ Bool ⟶ PUnit` from `setGenFunctor` to
`setGenFunctor ⋙ setCollapseFunctor`. -/
@[expose] def setCollapseNat : setGenFunctor.{u} ⟶ setGenFunctor.{u} ⋙ setCollapseFunctor.{u} where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

/-- Isomorphism-invariant ordinal complexity measure on `Type u` given by cardinality order. -/
noncomputable def setEntropy (X : Type u) : Ordinal.{u} :=
  (Cardinal.mk X).ord

/-- `setEntropy` assigns equal ordinals to isomorphic types. -/
theorem setEntropy_isIsoInvariant : IsIsoInvariant setEntropy.{u} := by
  rw [isIsoInvariant_iff]
  rintro X Y ⟨e⟩
  simp only [setEntropy]
  exact congrArg Cardinal.ord (Cardinal.mk_congr e.toEquiv)

/-- Every component of `setCollapseNat` is a fold morphism with respect to `setEntropy`. -/
theorem setCollapseNat_isFoldMorph (X : Type u) :
    IsFoldMorph setEntropy.{u} (setCollapseNat.{u}.app X) := by
  rw [isFoldMorph_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [epi_iff_surjective]
    intro y
    cases y
    exact ⟨Sum.inr true, rfl⟩
  · intro hiso
    rw [isIso_iff_bijective] at hiso
    have hinj : (Sum.inr true : X ⊕ Bool) = Sum.inr false := hiso.1 rfl
    cases hinj
  · dsimp [setEntropy, setCollapseFunctor, setGenFunctor]
    rw [Cardinal.ord_lt_ord, Cardinal.mk_punit]
    have htwo : (2 : Cardinal.{u}) ≤ Cardinal.mk (X ⊕ Bool) := by
      have hbool : Cardinal.mk (ULift.{u} Bool) = 2 := by simp
      rw [← hbool]
      exact Cardinal.mk_le_of_injective
        (f := fun b : ULift.{u} Bool ↦ (Sum.inr b.down : X ⊕ Bool))
        (fun a b hab ↦ by
          injection hab with h'
          exact ULift.ext h')
    exact lt_of_lt_of_le Cardinal.one_lt_two htwo

/-- Concrete Exam-Grade Collapse System on `Type u` with cardinality-ordinal entropy,
generative functor `X ↦ X ⊕ Bool`, and collapse functor `Y ↦ PUnit`. -/
@[expose] noncomputable def setCollapseSystem :
    ExamGradeCollapseSystem.{u, u, u + 1} (Type u) where
  hasInitial :=
    (Limits.IsInitial.ofUniqueHom
      (fun _ ↦ ↾fun x : PEmpty.{u + 1} ↦ x.elim)
      (fun _ _ ↦ by
        ext x
        exact x.elim)).hasInitial
  entropy := setEntropy.{u}
  gen := setGenFunctor.{u}
  collapse := setCollapseFunctor.{u}
  collapseNat := setCollapseNat.{u}
  component_fold := setCollapseNat_isFoldMorph.{u}

/-- The trivial-grade algebra `(PUnit, id)` for `setCollapseSystem.composite`. -/
@[expose] def setCompositeInitialAlg : Endofunctor.Algebra setCollapseSystem.{u}.composite where
  a := PUnit
  str := ↾fun _ ↦ PUnit.unit

/-- `(PUnit, id)` is an initial algebra for `setCollapseSystem.composite`. -/
noncomputable def setCompositeInitialAlgIsInitial :
    Limits.IsInitial setCompositeInitialAlg.{u} :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := ↾fun _ ↦ B.str PUnit.unit
        h := by
          ext x
          cases x
          rfl })
    (fun B m ↦ by
      ext x
      cases x
      have hm := congrArg (fun g : PUnit ⟶ B.a ↦ g PUnit.unit) m.h
      exact hm.symm)

/-- The carrier `PUnit` of `setCompositeInitialAlg` is not isomorphic to the initial object
`Limits.initial (Type u)`. -/
theorem setCompositeInitialAlg_nontrivial :
    IsEmpty
      (setCompositeInitialAlg.{u}.a ≅
        @Limits.initial (Type u) _ setCollapseSystem.{u}.hasInitial) :=
  ⟨fun e ↦ ((e ≪≫ Limits.Types.initialIso).hom PUnit.unit).elim⟩

/-- Counterexample showing that without the entropy bound `h(φ(X)) ≤ h(X)`, an EGCS with
isomorphism-invariant entropy can admit a nontrivial initial `F`-algebra (`F = E ∘ φ`). -/
theorem setCollapseSystem_counterexample_to_unbounded_thm31 :
    ∃ (sys : ExamGradeCollapseSystem.{u, u, u + 1} (Type u))
      (A : Endofunctor.Algebra sys.composite),
      IsIsoInvariant sys.entropy ∧
      Nonempty (Limits.IsInitial A) ∧
      IsEmpty (A.a ≅ @Limits.initial (Type u) _ sys.hasInitial) :=
  ⟨setCollapseSystem.{u}, setCompositeInitialAlg.{u},
    setEntropy_isIsoInvariant.{u}, ⟨setCompositeInitialAlgIsInitial.{u}⟩,
    setCompositeInitialAlg_nontrivial.{u}⟩

/-- `setCollapseSystem.composite` also admits a terminal algebra `(PUnit, id)`, refuting
Corollary 3.1's literal assertion that `Endofunctor.Algebra F` has no terminal object. -/
theorem setCollapseSystem_has_terminal_composite_algebra :
    ∃ A : Endofunctor.Algebra setCollapseSystem.{u}.composite, Nonempty (Limits.IsTerminal A) := by
  let _ : Limits.HasTerminal (Type u) :=
    (Limits.IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ PUnit.unit)
      (fun _ _ ↦ rfl)).hasTerminal
  exact ⟨terminalAlgebra setCollapseSystem.{u}.composite,
    ⟨terminalAlgebraIsTerminal setCollapseSystem.{u}.composite⟩⟩

/-- Refutation of Theorem 3.1's literal equivalence claim (`"admits no nontrivial initial algebra.
Equivalently, there is no object X ≇ 0 satisfying X ≅ F(X)"`): on `Type u`, the identity
endofunctor `𝟭 (Type u)` admits only trivial initial algebras (isomorphic to `PEmpty`), yet
`PUnit` is a nontrivial fixed point of `𝟭 (Type u)`. -/
theorem no_nontrivial_initial_algebra_not_iff_no_nontrivial_fixedPoint :
    ∃ (F : Type u ⥤ Type u) (hInit : Limits.HasInitial (Type u)),
      (∀ A : Endofunctor.Algebra F, Limits.IsInitial A →
        Nonempty (A.a ≅ @Limits.initial (Type u) _ hInit)) ∧
      ∃ X : Type u, IsEndofunctorFixedPoint F X ∧
        IsEmpty (X ≅ @Limits.initial (Type u) _ hInit) := by
  refine ⟨𝟭 (Type u), setCollapseSystem.{u}.hasInitial, ?_, PUnit,
    isEndofunctorFixedPoint_iff.mpr ⟨Iso.refl PUnit⟩, setCompositeInitialAlg_nontrivial.{u}⟩
  intro A hA
  let _ : Limits.HasInitial (Type u) := setCollapseSystem.{u}.hasInitial
  let initAlg : Endofunctor.Algebra (𝟭 (Type u)) :=
    { a := Limits.initial (Type u), str := 𝟙 _ }
  have hInitAlg : Limits.IsInitial initAlg :=
    Limits.IsInitial.ofUniqueHom
      (fun B ↦
        { f := Limits.initial.to B.a
          h := Limits.initial.hom_ext _ _ })
      (fun _ _ ↦ by ext)
  exact ⟨(Endofunctor.Algebra.forget (𝟭 (Type u))).mapIso
    (Limits.IsInitial.uniqueUpToIso hA hInitAlg)⟩

/-- Stage `α` of the transfinite chain for `setGenFunctor`, consisting of lifted pairs `(n, b)` with
`(n : Ordinal.{w}) < α`. -/
@[expose] def setGenStage (α : Ordinal.{w}) : Type u :=
  ULift.{u} { p : ℕ × Bool // (p.1 : Ordinal.{w}) < α }

/-- Ordinal-indexed diagram for `setGenFunctor`. -/
@[expose] def setGenChain : Ordinal.{w} ⥤ Type u where
  obj α := setGenStage.{w, u} α
  map f := ↾fun x ↦ ULift.up.{u} ⟨x.down.1, lt_of_lt_of_le x.down.2 (leOfHom f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical successor isomorphism `setGenChain.obj (Order.succ α) ≅ setGenChain.obj α ⊕ Bool`. -/
@[expose] def setGenSuccIso (α : Ordinal.{w}) :
    setGenChain.{w, u}.obj (Order.succ α) ≅ setGenFunctor.{u}.obj (setGenChain.{w, u}.obj α) where
  hom := ↾fun x ↦
    match x with
    | ULift.up ⟨(0, b), _⟩ => Sum.inr b
    | ULift.up ⟨(k + 1, b), hn⟩ =>
      Sum.inl (ULift.up.{u} ⟨(k, b), by
        rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Order.lt_succ_iff,
          Order.succ_le_iff] at hn
        exact hn⟩)
  inv := ↾fun y ↦
    match y with
    | Sum.inl x =>
      ULift.up.{u} ⟨(x.down.1.1 + 1, x.down.1.2), by
        rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Order.lt_succ_iff,
          Order.succ_le_iff]
        exact x.down.2⟩
    | Sum.inr b => ULift.up.{u} ⟨(0, b), Order.lt_succ_of_le (bot_le : 0 ≤ α)⟩
  hom_inv_id := by
    ext x
    rcases x with ⟨⟨⟨n, b⟩, hn⟩⟩
    cases n <;> rfl
  inv_hom_id := by
    ext y
    rcases y with ⟨⟨⟨n, b⟩, hn⟩⟩ | b <;> rfl

/-- Coherent transfinite `setGenFunctor`-chain starting at `0` (`setGenStage 0`) and stabilizing at
`Ordinal.omega0` to `ULift (ℕ × Bool)`. -/
@[expose] noncomputable def setGenTransfiniteChain :
    TransfiniteChain.{w, u, u + 1} setGenFunctor.{u} where
  chain := setGenChain.{w, u}
  init :=
    Limits.IsInitial.ofUniqueHom
      (fun _ ↦ ↾fun x ↦ absurd x.down.2 not_lt_bot)
      (fun _ _ ↦ by
        ext x
        exact absurd x.down.2 not_lt_bot)
  succIso := setGenSuccIso.{w, u}
  limitColimit o ho :=
    { desc := fun s ↦ ↾fun x ↦
        s.ι.app ⟨Order.succ (x.down.1.1 : Ordinal.{w}), ho.succ_lt x.down.2⟩
          (ULift.up.{u} ⟨x.down.1, Order.lt_succ_of_le (le_refl (x.down.1.1 : Ordinal.{w}))⟩)
      fac := fun s j ↦ by
        ext x
        let j' : { α : Ordinal.{w} // α < o } :=
          ⟨Order.succ (x.down.1.1 : Ordinal.{w}), ho.succ_lt (x.down.2.trans j.2)⟩
        have hle : j' ≤ j := Order.succ_le_of_lt x.down.2
        exact (congrArg
          (fun g : _ ⟶ s.pt ↦ g (ULift.up.{u}
            ⟨x.down.1, Order.lt_succ_of_le (le_refl (x.down.1.1 : Ordinal.{w}))⟩))
          (s.w (homOfLE hle))).symm
      uniq := fun s m hm ↦ by
        ext x
        exact congrArg
          (fun g : _ ⟶ s.pt ↦ g (ULift.up.{u}
            ⟨x.down.1, Order.lt_succ_of_le (le_refl (x.down.1.1 : Ordinal.{w}))⟩))
          (hm ⟨Order.succ (x.down.1.1 : Ordinal.{w}), ho.succ_lt x.down.2⟩) }
  succ_map_coh α := by
    ext x
    rcases x with ⟨⟨⟨n, b⟩, hn⟩⟩
    cases n <;> dsimp [setGenChain, setGenSuccIso, setGenFunctor] <;> rfl
  limit_succ_coh o ho α hα := by
    ext x
    rcases x with ⟨⟨⟨n, b⟩, hn⟩⟩
    cases n <;> dsimp [setGenChain, setGenSuccIso, setGenFunctor] <;> rfl

/-- Isomorphism between stage `Order.succ Ordinal.omega0` and `Ordinal.omega0` in `setGenChain`. -/
@[expose] def setGenOmegaSuccIso :
    setGenChain.{w, u}.obj (Order.succ Ordinal.omega0) ≅
      setGenChain.{w, u}.obj Ordinal.omega0 where
  hom := ↾fun x ↦ ULift.up.{u} ⟨x.down.1, (Ordinal.lt_omega0).mpr ⟨x.down.1.1, rfl⟩⟩
  inv := setGenChain.{w, u}.map (homOfLE (Order.le_succ Ordinal.omega0))
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The `Ordinal.omega0` stage of `setGenTransfiniteChain`, equipped with its canonical
`setGenFunctor`-algebra structure. -/
@[expose] noncomputable def setGenInitialAlg : Endofunctor.Algebra setGenFunctor.{u} where
  a := setGenTransfiniteChain.{w, u}.chain.obj Ordinal.omega0
  str := (setGenSuccIso.{w, u} Ordinal.omega0).inv ≫ setGenOmegaSuccIso.{w, u}.hom

private def setGenAlgRec {B : Endofunctor.Algebra setGenFunctor.{u}} : ℕ → Bool → B.a
  | 0, b => B.str (Sum.inr b)
  | n + 1, b => B.str (Sum.inl (setGenAlgRec n b))

/-- The `Ordinal.omega0` stage `setGenInitialAlg` is an initial `setGenFunctor`-algebra. -/
noncomputable def setGenInitialAlgIsInitial :
    Limits.IsInitial setGenInitialAlg.{w, u} :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := ↾fun x ↦ setGenAlgRec (B := B) x.down.1.1 x.down.1.2
        h := by
          ext y
          rcases y with ⟨⟨⟨n, b⟩, hn⟩⟩ | b <;>
            dsimp [setGenInitialAlg, setGenOmegaSuccIso, setGenSuccIso, setGenFunctor] <;> rfl })
    (fun B m ↦ by
      have hRec : ∀ (n : ℕ) (b : Bool) (hn : (n : Ordinal.{w}) < Ordinal.omega0),
          m.f (ULift.up.{u} ⟨(n, b), hn⟩) = setGenAlgRec (B := B) n b := by
        intro n
        induction n with
        | zero =>
          intro b hn
          have hm := (congrArg (fun g : _ ⟶ B.a ↦ g (Sum.inr b)) m.h).symm
          dsimp [setGenInitialAlg, setGenOmegaSuccIso, setGenSuccIso, setGenFunctor] at hm
          exact hm
        | succ n ih =>
          intro b hn
          have hlt : (n : Ordinal.{w}) < Ordinal.omega0 := (Ordinal.lt_omega0).mpr ⟨n, rfl⟩
          have hm := (congrArg (fun g : _ ⟶ B.a ↦ g
            (Sum.inl (ULift.up.{u} ⟨(n, b), hlt⟩))) m.h).symm
          dsimp [setGenInitialAlg, setGenOmegaSuccIso, setGenSuccIso, setGenFunctor] at hm
          exact hm.trans (congrArg (fun z ↦ B.str (Sum.inl z)) (ih b hlt))
      ext x
      rcases x with ⟨⟨⟨n, b⟩, hn⟩⟩
      exact hRec n b hn)

/-- `setGenFunctor` (`X ↦ X ⊕ Bool`) exhibits `φ`-emergence of identity (Definition 4.1): its
coherent transfinite chain `setGenTransfiniteChain` converges at `Ordinal.omega0` to the initial
`setGenFunctor`-algebra `setGenInitialAlg`. -/
theorem setGenFunctor_exhibitsPhiEmergence :
    ExhibitsPhiEmergence.{w} setGenFunctor.{u} := by
  refine ⟨setGenTransfiniteChain.{w, u}, Ordinal.omega0, setGenInitialAlg.{w, u}, ?_,
    ⟨setGenInitialAlgIsInitial.{w, u}⟩, ⟨Iso.refl _⟩⟩
  rw [TransfiniteChain.convergesAt_iff, isEndofunctorFixedPoint_iff]
  exact ⟨setGenOmegaSuccIso.{w, u}.symm ≪≫ setGenSuccIso.{w, u} Ordinal.omega0⟩

/-- Counterexample refuting the literal statement of Theorem 4.1: `setCollapseSystem` is an EGCS
with isomorphism-invariant entropy, yet `setCollapseSystem.gen` (`setGenFunctor`) still exhibits
`φ`-emergence of identity (`ExhibitsPhiEmergence`). -/
theorem setCollapseSystem_counterexample_to_literal_thm41 :
    ¬ ∀ sys : ExamGradeCollapseSystem.{u, u, u + 1} (Type u),
      IsIsoInvariant sys.entropy → ¬ ExhibitsPhiEmergence.{w} sys.gen :=
  fun h ↦ h setCollapseSystem.{u} setEntropy_isIsoInvariant.{u}
    setGenFunctor_exhibitsPhiEmergence.{w, u}

/-- Concrete instantiation of the repaired Theorem 4.1 (`phiEmergence_not_composite_fixedPoint`)
on `setCollapseSystem`: `setGenInitialAlg.a` is a fixed point of `setCollapseSystem.gen` reached
by `setGenTransfiniteChain`, yet is not a fixed point of `setCollapseSystem.composite`. -/
theorem setCollapseSystem_gen_initial_not_composite_fixedPoint :
    IsEndofunctorFixedPoint setCollapseSystem.{u}.gen setGenInitialAlg.{w, u}.a ∧
      ¬ IsEndofunctorFixedPoint setCollapseSystem.{u}.composite setGenInitialAlg.{w, u}.a :=
  setCollapseSystem.{u}.initial_gen_algebra_not_composite_fixedPoint
    setEntropy_isIsoInvariant.{u} setGenInitialAlgIsInitial.{w, u}

/-- Refutation of Definition 4.1's literal fixed-point uniqueness claim ("In the absence of
collapse, `μ_φ` is the unique object with `φ(μ_φ) ≅ μ_φ`"): for `setGenFunctor`, `ULift (ℕ → Bool)`
is a fixed point of `setGenFunctor` not isomorphic to the initial algebra `setGenInitialAlg.a`. -/
theorem setGenFunctor_nonunique_fixedPoint :
    ∃ Y : Type u,
      IsEndofunctorFixedPoint setGenFunctor.{u} Y ∧
      IsEmpty (setGenInitialAlg.{w, u}.a ≅ Y) := by
  classical
  let seq : ℕ → (ℕ → Bool) := fun k n ↦ decide (n = k)
  have hSeqInj : Function.Injective seq := by
    intro a b hab
    have h := congrFun hab a
    dsimp [seq] at h
    exact decide_eq_true_iff.mp (h.symm.trans (decide_eq_true rfl))
  let toSum : (ℕ → Bool) → (ℕ → Bool) ⊕ Bool := fun f ↦
    if f = seq 0 then Sum.inr false
    else if f = seq 1 then Sum.inr true
    else if hk : ∃ k : ℕ, f = seq (k + 2) then Sum.inl (seq hk.choose)
    else Sum.inl f
  let ofSum : (ℕ → Bool) ⊕ Bool → (ℕ → Bool) := fun y ↦
    match y with
    | Sum.inr false => seq 0
    | Sum.inr true => seq 1
    | Sum.inl g => if hg : ∃ k : ℕ, g = seq k then seq (hg.choose + 2) else g
  let iso : ULift.{u} (ℕ → Bool) ≅ ULift.{u} (ℕ → Bool) ⊕ Bool :=
    { hom := ↾fun f ↦ Sum.map ULift.up.{u} id (toSum f.down)
      inv := ↾fun y ↦ ULift.up.{u} (ofSum (Sum.map ULift.down id y))
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro f
        apply ULift.ext
        change ofSum (Sum.map ULift.down id (Sum.map ULift.up.{u} id (toSum f.down))) = f.down
        have hmap : Sum.map ULift.down id (Sum.map ULift.up.{u} id (toSum f.down)) =
            toSum f.down := by
          cases toSum f.down <;> rfl
        rw [hmap]
        dsimp [toSum, ofSum]
        by_cases h0 : f.down = seq 0
        · simp [h0]
        · by_cases h1 : f.down = seq 1
          · have h10 : seq 1 ≠ seq 0 := fun h ↦ by cases hSeqInj h
            simp [h1, h10]
          · by_cases hk : ∃ k : ℕ, f.down = seq (k + 2)
            · have hk' : ∃ m : ℕ, seq hk.choose = seq m := ⟨hk.choose, rfl⟩
              have hcm : hk'.choose = hk.choose := (hSeqInj hk'.choose_spec).symm
              simp only [h0, ↓reduceIte, h1, hk, ↓reduceDIte, hk', hcm, ← hk.choose_spec]
            · have hneg : ¬ ∃ m : ℕ, f.down = seq m := by
                rintro ⟨_ | _ | k, hm⟩
                · exact h0 hm
                · exact h1 hm
                · exact hk ⟨k, hm⟩
              simp [h0, h1, hk, hneg]
      inv_hom_id := by
        ext y
        rcases y with g | b
        · dsimp [toSum, ofSum]
          by_cases hg : ∃ k : ℕ, g.down = seq k
          · have h0 : seq (hg.choose + 2) ≠ seq 0 := fun h ↦ by cases hSeqInj h
            have h1 : seq (hg.choose + 2) ≠ seq 1 := fun h ↦ by cases hSeqInj h
            have hk : ∃ k : ℕ, seq (hg.choose + 2) = seq (k + 2) := ⟨hg.choose, rfl⟩
            have hEq : hk.choose = hg.choose :=
              Nat.add_right_cancel (hSeqInj hk.choose_spec.symm)
            simp [hg, h0, h1, hk, hEq, hg.choose_spec.symm]
          · have h0 : g.down ≠ seq 0 := fun h ↦ hg ⟨0, h⟩
            have h1 : g.down ≠ seq 1 := fun h ↦ hg ⟨1, h⟩
            have hk : ¬ ∃ k : ℕ, g.down = seq (k + 2) := by
              rintro ⟨k, hk'⟩
              exact hg ⟨k + 2, hk'⟩
            simp [hg, h0, h1, hk]
        · cases b
          · simp [toSum, ofSum]
          · have h10 : seq 1 ≠ seq 0 := fun h ↦ by cases hSeqInj h
            simp [toSum, ofSum, h10] }
  refine ⟨ULift.{u} (ℕ → Bool), isEndofunctorFixedPoint_iff.mpr ⟨iso⟩, ⟨fun e ↦ ?_⟩⟩
  have hSurj : Function.Surjective (fun x : ℕ × Bool ↦
      (e.hom (ULift.up.{u} ⟨x, (Ordinal.lt_omega0).mpr ⟨x.1, rfl⟩⟩)).down) := by
    intro g
    obtain ⟨x, hx⟩ := e.toEquiv.surjective (ULift.up.{u} g)
    exact ⟨x.down.1, congrArg ULift.down hx⟩
  have hCard : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk (ℕ × Bool) := by
    have h1 := Cardinal.mk_le_of_surjective hSurj
    simpa using h1
  have hNat : Cardinal.mk (ℕ × Bool) = Cardinal.aleph0 := by simp
  have hCantor : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
    rw [← Cardinal.mk_nat]
    simpa [Cardinal.mk_nat, Cardinal.mk_bool] using Cardinal.cantor (Cardinal.mk ℕ)
  exact absurd (hCantor.trans_le (hCard.trans_eq hNat)) (lt_irrefl _)

end SetCounterexample

section NonIsoInvariantAndPointedWitnesses

/-- The zero pointed type `(PUnit, PUnit.unit)`. -/
@[expose] def pointedZero : Pointed.{u} :=
  Pointed.of PUnit.unit

/-- `pointedZero` is an initial object in `Pointed.{u}`. -/
noncomputable def pointedIsInitialZero : Limits.IsInitial pointedZero.{u} :=
  Limits.IsInitial.ofUniqueHom
    (fun Y ↦ ⟨fun _ ↦ Y.point, rfl⟩)
    (fun _ m ↦ by
      ext x
      cases x
      exact m.map_point)

/-- Counterexample showing that `IsIsoInvariant sys.entropy` cannot be omitted from
`no_simultaneous_fixedPoint` (Theorem 4.1): on `Pointed.{0}`, `(ℕ, 0)` and `(ℕ, 1)` are
isomorphic, yet an isomorphism-variant entropy allows `(ℕ, 0)` to be a simultaneous fixed point of
`gen` and `composite`. -/
theorem nonIsoInvariant_simultaneous_fixedPoint_counterexample :
    ∃ (sys : ExamGradeCollapseSystem.{0, 0, 1} Pointed.{0}) (X : Pointed.{0}),
      IsEndofunctorFixedPoint sys.gen X ∧ IsEndofunctorFixedPoint sys.composite X := by
  let x0 : Pointed.{0} := Pointed.of (0 : ℕ)
  let y0 : Pointed.{0} := Pointed.of (1 : ℕ)
  let hne : y0 ≠ x0 := fun h ↦
    Nat.one_ne_zero (eq_of_heq (Pointed.mk.inj h).2)
  let foldMap : x0 ⟶ y0 :=
    ⟨fun n ↦ if n ≤ 1 then 1 else if n = 2 then 0 else n - 1, rfl⟩
  let ent : Pointed.{0} → Ordinal.{0} :=
    @fun X ↦ @ite Ordinal.{0} (X = x0) (Classical.propDecidable _) 1 0
  let sys : ExamGradeCollapseSystem.{0, 0, 1} Pointed.{0} :=
    { hasInitial := pointedIsInitialZero.{0}.hasInitial
      entropy := ent
      gen := (Functor.const Pointed.{0}).obj x0
      collapse := (Functor.const Pointed.{0}).obj y0
      collapseNat := { app := fun _ ↦ foldMap, naturality := fun _ _ _ ↦ rfl }
      component_fold := fun _ ↦ by
        rw [isFoldMorph_iff]
        refine ⟨⟨fun {Z} g h hgh ↦ ?_⟩, fun hiso ↦ ?_, ?_⟩
        · ext n
          rcases n with _ | _ | k
          · exact congrArg (fun m : x0 ⟶ Z ↦ m.toFun 2) hgh
          · exact congrArg (fun m : x0 ⟶ Z ↦ m.toFun 0) hgh
          · exact congrArg (fun m : x0 ⟶ Z ↦ m.toFun (k + 3)) hgh
        · let _ : IsIso foldMap := hiso
          have h01 : foldMap.toFun 0 = foldMap.toFun 1 := rfl
          have hinj := congrArg (inv foldMap).toFun h01
          have h0 : (inv foldMap).toFun (foldMap.toFun 0) = 0 :=
            congrArg (fun m : x0 ⟶ x0 ↦ m.toFun 0) (asIso foldMap).hom_inv_id
          have h1 : (inv foldMap).toFun (foldMap.toFun 1) = 1 :=
            congrArg (fun m : x0 ⟶ x0 ↦ m.toFun 1) (asIso foldMap).hom_inv_id
          exact Nat.zero_ne_one (h0.symm.trans (hinj.trans h1))
        · dsimp [ent]
          simp [hne] }
  refine ⟨sys, x0, isEndofunctorFixedPoint_iff.mpr ⟨Iso.refl x0⟩,
    isEndofunctorFixedPoint_iff.mpr ⟨?_⟩⟩
  exact Pointed.Iso.mk (Equiv.swap 0 1) rfl

/-- Two-element pointed type `(ULift Bool, ULift.up false)` in `Pointed.{u}`. -/
@[expose] def pointedGenObj : Pointed.{u} :=
  Pointed.of (ULift.up false : ULift.{u} Bool)

/-- Constant generative functor on `Pointed.{u}` returning `pointedGenObj`. -/
@[expose] def pointedGenFunctor : Pointed.{u} ⥤ Pointed.{u} :=
  (Functor.const Pointed.{u}).obj pointedGenObj.{u}

/-- Constant collapse functor on `Pointed.{u}` returning the zero object `(PUnit, PUnit.unit)`. -/
@[expose] def pointedCollapseFunctor : Pointed.{u} ⥤ Pointed.{u} :=
  (Functor.const Pointed.{u}).obj pointedZero.{u}

/-- Natural transformation collapsing `(ULift Bool, false)` to `(PUnit, ())`. -/
@[expose] def pointedCollapseNat :
    pointedGenFunctor.{u} ⟶ pointedGenFunctor.{u} ⋙ pointedCollapseFunctor.{u} where
  app _ := ⟨fun _ ↦ PUnit.unit, rfl⟩
  naturality _ _ _ := rfl

/-- Isomorphism-invariant cardinality ordinal complexity measure on `Pointed.{u}`. -/
noncomputable def pointedEntropy (X : Pointed.{u}) : Ordinal.{u} :=
  (Cardinal.mk X).ord

/-- `pointedEntropy` is isomorphism-invariant on `Pointed.{u}`. -/
theorem pointedEntropy_isIsoInvariant : IsIsoInvariant pointedEntropy.{u} := by
  rw [isIsoInvariant_iff]
  rintro X Y ⟨e⟩
  simp only [pointedEntropy]
  have heq : Nonempty (X ≃ Y) :=
    ⟨{ toFun := e.hom.toFun
       invFun := e.inv.toFun
       left_inv := fun x ↦ congrArg (fun m : X ⟶ X ↦ m.toFun x) e.hom_inv_id
       right_inv := fun y ↦ congrArg (fun m : Y ⟶ Y ↦ m.toFun y) e.inv_hom_id }⟩
  exact congrArg Cardinal.ord (Cardinal.mk_congr heq.some)

/-- Every component of `pointedCollapseNat` is a fold morphism for `pointedEntropy`. -/
theorem pointedCollapseNat_isFoldMorph (X : Pointed.{u}) :
    IsFoldMorph pointedEntropy.{u} (pointedCollapseNat.{u}.app X) := by
  rw [isFoldMorph_iff]
  refine ⟨⟨fun {Z} g h hgh ↦ ?_⟩, fun hiso ↦ ?_, ?_⟩
  · ext u
    dsimp [pointedCollapseFunctor, pointedZero] at u
    cases u
    exact congrArg (fun m : pointedGenFunctor.obj X ⟶ Z ↦ m.toFun (ULift.up false)) hgh
  · have hft : (pointedCollapseNat.{u}.app X).toFun (ULift.up false) =
        (pointedCollapseNat.{u}.app X).toFun (ULift.up true) := rfl
    have hinv := congrArg (inv (pointedCollapseNat.{u}.app X)).toFun hft
    have h0 : (inv (pointedCollapseNat.{u}.app X)).toFun
        ((pointedCollapseNat.{u}.app X).toFun (ULift.up false)) = ULift.up false :=
      congrArg (fun m : pointedGenFunctor.obj X ⟶ pointedGenFunctor.obj X ↦
        m.toFun (ULift.up false)) (IsIso.hom_inv_id _)
    have h1 : (inv (pointedCollapseNat.{u}.app X)).toFun
        ((pointedCollapseNat.{u}.app X).toFun (ULift.up true)) = ULift.up true :=
      congrArg (fun m : pointedGenFunctor.obj X ⟶ pointedGenFunctor.obj X ↦
        m.toFun (ULift.up true)) (IsIso.hom_inv_id _)
    have hEq := h0.symm.trans (hinv.trans h1)
    cases hEq
  · dsimp [pointedEntropy, pointedCollapseFunctor, pointedGenFunctor, pointedGenObj, pointedZero]
    rw [Cardinal.ord_lt_ord, Cardinal.mk_punit]
    simp

/-- Concrete Exam-Grade Collapse System on `Pointed.{u}` (where the initial object `PUnit` is
non-strict), providing a non-degenerate joint witness for the non-inflationary obstruction
theorems. -/
@[expose] noncomputable def pointedCollapseSystem :
    ExamGradeCollapseSystem.{u, u, u + 1} Pointed.{u} where
  hasInitial := pointedIsInitialZero.{u}.hasInitial
  entropy := pointedEntropy.{u}
  gen := pointedGenFunctor.{u}
  collapse := pointedCollapseFunctor.{u}
  collapseNat := pointedCollapseNat.{u}
  component_fold := pointedCollapseNat_isFoldMorph.{u}

/-- `pointedCollapseSystem` satisfies the non-inflationary entropy hypothesis
`entropy (gen.obj X) ≤ entropy X` for all `X ≇ Limits.initial Pointed.{u}`. -/
theorem pointedCollapseSystem_noninflationary (X : Pointed.{u})
    (hX : IsEmpty (X ≅ @Limits.initial Pointed.{u} _ pointedCollapseSystem.{u}.hasInitial)) :
    pointedCollapseSystem.{u}.entropy (pointedCollapseSystem.{u}.gen.obj X) ≤
      pointedCollapseSystem.{u}.entropy X := by
  have hne : ∃ y : X, y ≠ X.point := by
    by_contra hall
    push Not at hall
    have e0 : X ≅ pointedZero.{u} :=
      Pointed.Iso.mk
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ X.point
          left_inv := fun x ↦ (hall x).symm
          right_inv := fun _ ↦ rfl }
        rfl
    have eInit : pointedZero.{u} ≅
        @Limits.initial Pointed.{u} _ pointedCollapseSystem.{u}.hasInitial :=
      Limits.IsInitial.uniqueUpToIso pointedIsInitialZero.{u}
        (@Limits.initialIsInitial Pointed.{u} _ pointedCollapseSystem.{u}.hasInitial)
    exact hX.false (e0 ≪≫ eInit)
  rcases hne with ⟨y, hy⟩
  dsimp [pointedCollapseSystem, pointedEntropy, pointedGenFunctor, pointedGenObj]
  rw [Cardinal.ord_le_ord]
  have hinj : Function.Injective (fun b : ULift.{u} Bool ↦ if b.down then y else X.point) := by
    intro a b hab
    cases a with
    | up a' =>
      cases b with
      | up b' =>
        cases a' <;> cases b' <;> simp_all
  simpa only [Cardinal.mk_uLift, Cardinal.mk_bool] using Cardinal.mk_le_of_injective hinj

/-- The two-element pointed type `pointedGenObj` is not isomorphic to the initial object of
`Pointed.{u}`. -/
theorem pointedGenObj_not_iso_initial :
    IsEmpty (pointedGenObj.{u} ≅
      @Limits.initial Pointed.{u} _ pointedCollapseSystem.{u}.hasInitial) := by
  refine ⟨fun e ↦ ?_⟩
  have eInit : @Limits.initial Pointed.{u} _ pointedCollapseSystem.{u}.hasInitial ≅
      pointedZero.{u} :=
    Limits.IsInitial.uniqueUpToIso
      (@Limits.initialIsInitial Pointed.{u} _ pointedCollapseSystem.{u}.hasInitial)
      pointedIsInitialZero.{u}
  let e' : pointedGenObj.{u} ≅ pointedZero.{u} := e ≪≫ eInit
  have h01 : e'.inv.toFun (e'.hom.toFun (ULift.up false)) =
      e'.inv.toFun (e'.hom.toFun (ULift.up true)) := by
    have hp : e'.hom.toFun (ULift.up false) = e'.hom.toFun (ULift.up true) := rfl
    rw [hp]
  have h0 : e'.inv.toFun (e'.hom.toFun (ULift.up false)) = ULift.up false :=
    congrArg (fun m : pointedGenObj.{u} ⟶ pointedGenObj.{u} ↦ m.toFun (ULift.up false))
      e'.hom_inv_id
  have h1 : e'.inv.toFun (e'.hom.toFun (ULift.up true)) = ULift.up true :=
    congrArg (fun m : pointedGenObj.{u} ⟶ pointedGenObj.{u} ↦ m.toFun (ULift.up true))
      e'.hom_inv_id
  have hEq : (ULift.up false : ULift.{u} Bool) = ULift.up true := h0.symm.trans (h01.trans h1)
  cases hEq

/-- The composite algebra on `pointedZero` for `pointedCollapseSystem.composite`. -/
@[expose] def pointedCompositeAlg :
    Endofunctor.Algebra pointedCollapseSystem.{u}.composite where
  a := pointedZero.{u}
  str := ⟨fun _ ↦ PUnit.unit, rfl⟩

/-- `pointedCompositeAlg` is an initial algebra for `pointedCollapseSystem.composite`. -/
noncomputable def pointedCompositeAlgIsInitial :
    Limits.IsInitial pointedCompositeAlg.{u} :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := ⟨fun _ ↦ B.a.point, rfl⟩
        h := by
          ext x
          dsimp [pointedCollapseSystem, pointedCollapseFunctor, pointedCompositeAlg,
            pointedZero] at x
          cases x
          exact B.str.map_point })
    (fun _ m ↦ by
      ext x
      cases x
      exact m.f.map_point)

/-- Non-vacuity witness for `no_nontrivial_composite_initial_algebra_of_noninflationary` and
`no_nontrivial_composite_fixedPoint_of_noninflationary`: `pointedCollapseSystem` jointly inhabits
`IsIsoInvariant sys.entropy`, the non-inflationary bound, a non-initial two-element object
`X ≇ initial`, and the initial composite algebra `pointedCompositeAlg`. -/
theorem pointedCollapseSystem_witness :
    ∃ (sys : ExamGradeCollapseSystem.{u, u, u + 1} Pointed.{u})
      (A : Endofunctor.Algebra sys.composite)
      (X : Pointed.{u}),
      IsIsoInvariant sys.entropy ∧
      (∀ Y : Pointed.{u}, IsEmpty (Y ≅ @Limits.initial Pointed.{u} _ sys.hasInitial) →
        sys.entropy (sys.gen.obj Y) ≤ sys.entropy Y) ∧
      IsEmpty (X ≅ @Limits.initial Pointed.{u} _ sys.hasInitial) ∧
      Nonempty (Limits.IsInitial A) ∧
      Nonempty (A.a ≅ @Limits.initial Pointed.{u} _ sys.hasInitial) :=
  ⟨pointedCollapseSystem.{u}, pointedCompositeAlg.{u}, pointedGenObj.{u},
    pointedEntropy_isIsoInvariant.{u}, pointedCollapseSystem_noninflationary.{u},
    pointedGenObj_not_iso_initial.{u}, ⟨pointedCompositeAlgIsInitial.{u}⟩,
    pointedCollapseSystem.{u}.no_nontrivial_composite_initial_algebra_of_noninflationary
      pointedEntropy_isIsoInvariant.{u} pointedCollapseSystem_noninflationary.{u}
      pointedCompositeAlg.{u} pointedCompositeAlgIsInitial.{u}⟩

end NonIsoInvariantAndPointedWitnesses

end Papers.arxiv_2505_21038
