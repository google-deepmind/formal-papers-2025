module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French, Rustam
   Galimullin, and Louwe B. Kuijer, "Modal Logic for Simulation, Refinement, and Mutual
   Ignorance", arXiv:2511.22390, https://arxiv.org/abs/2511.22390 (EPTCS 437, 2025, pp. 379-398,
   doi:10.4204/EPTCS.437.30). Original paper copyright (c) 2025 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_22390.Completeness

import Mathlib.Basic.Countable.Defs

/-!
# Worked Examples and Standing-Hypothesis Witnesses

This module formalizes the two worked Kripke model examples from Section 2 of the paper together
with consistency and nontrivial standing-hypothesis non-vacuity witnesses for the proof systems
and semantic counterexamples in Sections 3 and 4:

- **Section 2, Example 1 (Refinement, Simulation, and Submodels)**:
  Constructs the four single-agent models $M$, $M'$, $M''$, and $M'''$ over propositional atoms
  `Fin 4` and proves $M_0 \leftleftarrows M'_0$, $M_0 \leftleftarrows M''_0$,
  $M''_0 \rightrightarrows M_0$, $M_0 \leftrightarrows M'''_0$, $M'''_0 \leftleftarrows M''_0$,
  and the non-submodel witness showing that no injective graph homomorphism from $M''$ into $M$
  can map $0$ to $0$.
- **Section 2, Example 2 (Two-Agent Epistemic Uncertainty and Origin Copy)**:
  Proves that at state $2$ of `KripkeModel.twoAgentExampleModel`, both agents $a$ (`false`) and $b$
  (`true`) know $p$ (`PUnit.unit`) while neither knows that the other knows $p$; constructs the
  five-state S5 transitive-closure copy $M''$ (`KripkeModel.twoAgentOriginCopyModel`); and proves
  $M''_2 \leftrightarrows M^\circ_{\{p\}}$ and $M''_2 \leftleftarrows M_2$.
- **Sections 3–4 (Consistency and Standing-Hypothesis Non-Vacuity Witnesses)**:
  Proves consistency ($\not\vdash \bot$) for all five proof systems (`DerivesML`, `DerivesRML`,
  `DerivesOML`, `DerivesSML`, `DerivesROSML`) over arbitrary nonempty atom types `P` (and finite
  agent types `A` where applicable), and exhibits concrete derivability, consistency, and
  counterexample witnesses over `P = Bool` and `A = Bool` (`Nontrivial Bool`, `Countable Bool`,
  `Fintype Bool`).

## Main declarations

- **Section 2, Example 1**: `RefExM''State`, `RefExM'''State`, `KripkeModel.refinementExM`,
  `KripkeModel.refinementExM'`, `KripkeModel.refinementExM''`, `KripkeModel.refinementExM'''`,
  `refinementExM_refines_M'`, `refinementExM_refines_M''`, `refinementExM''_simulates_M`,
  `refinementExM_bisimilar_M'''`, `refinementExM'''_refines_M''`,
  `not_submodel_refinementExM''_M`.
- **Section 2, Example 2**: `twoAgentExampleModel_knows_p_and_uncertain`,
  `KripkeModel.twoAgentOriginCopyModel`, `twoAgentOriginCopyModel_bisimilar_originModel`,
  `twoAgentOriginCopyModel_refines_twoAgentExampleModel`.
- **Sections 3–4 consistency & witnesses**: `not_derivesML_bot`, `not_derivesRML_bot`,
  `not_derivesOML_bot`, `not_derivesSML_bot`, `not_derivesROSML_bot`,
  `exists_nontrivial_proofSystem_witnesses`.

## Source correspondence

Anchored to `SimTARK.tex` (`arXiv:2511.22390`):

- Section 2, TikZ 4-model diagram (lines 404–453): `RefExM''State`, `RefExM'''State`,
  `KripkeModel.refinementExM`, `KripkeModel.refinementExM'`, `KripkeModel.refinementExM''`,
  `KripkeModel.refinementExM'''`, `refinementExM_refines_M'`, `refinementExM_refines_M''`,
  `refinementExM''_simulates_M`, `refinementExM_bisimilar_M'''`, `refinementExM'''_refines_M''`,
  `not_submodel_refinementExM''_M`.
- Section 2, TikZ two-agent epistemic model (lines 455–495):
  `twoAgentExampleModel_knows_p_and_uncertain`, `KripkeModel.twoAgentOriginCopyModel`,
  `twoAgentOriginCopyModel_bisimilar_originModel`,
  `twoAgentOriginCopyModel_refines_twoAgentExampleModel`.
- Sections 3–4 standing-hypothesis witnesses (`propSIMform` item 4 and Section 4 proof systems):
  `not_derivesML_bot`, `not_derivesRML_bot`, `not_derivesOML_bot`, `not_derivesSML_bot`,
  `not_derivesROSML_bot`, `exists_nontrivial_proofSystem_witnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22390

universe u

section Section2Example1

/-- State space for the four-state branching refinement model $M''$ in Section 2, Example 1. -/
inductive RefExM''State : Type where
  /-- State $-1$ with valuation $\{1\}$ and no outgoing transitions. -/
  | neg1
  /-- Root state $0$ with valuation $\{0\}$ and transitions to $-1$ and $1$. -/
  | zero
  /-- State $1$ with valuation $\{1\}$ and transition to $2$. -/
  | pos1
  /-- State $2$ with valuation $\{2\}$ and no outgoing transitions. -/
  | pos2
  deriving DecidableEq

/-- State space for the seven-state two-branch bisimilar copy $M'''$ of $M$ in Section 2,
Example 1. -/
inductive RefExM'''State : Type where
  /-- State $-3$ with valuation $\{3\}$. -/
  | neg3
  /-- State $-2$ with valuation $\{2\}$. -/
  | neg2
  /-- State $-1$ with valuation $\{1\}$. -/
  | neg1
  /-- Root state $0$ with valuation $\{0\}$. -/
  | zero
  /-- State $1$ with valuation $\{1\}$. -/
  | pos1
  /-- State $2$ with valuation $\{2\}$. -/
  | pos2
  /-- State $3$ with valuation $\{3\}$. -/
  | pos3
  deriving DecidableEq

/-- The four-state linear model $M$ ($0 \to 1 \to 2 \to 3$) over atoms `Fin 4` and single agent
`PUnit` from Section 2, Example 1. -/
@[expose]
def KripkeModel.refinementExM : KripkeModel (Fin 4) PUnit where
  State := Fin 4
  nonempty := ⟨0⟩
  rel _ x := { y | (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) }
  val i := {i}

theorem KripkeModel.refinementExM_def :
    KripkeModel.refinementExM =
      ⟨Fin 4, ⟨0⟩, fun _ x ↦ { y | (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) },
        fun i ↦ {i}⟩ := rfl

@[simp, grind =]
theorem KripkeModel.refinementExM_rel (a : PUnit) (x y : Fin 4) :
    y ∈ KripkeModel.refinementExM.rel a x ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) := Iff.rfl

@[simp, grind =]
theorem KripkeModel.refinementExM_val (i : Fin 4) :
    KripkeModel.refinementExM.val i = {i} := rfl

/-- The three-state submodel $M'$ ($0 \to 1 \to 2$) of $M$ from Section 2, Example 1. -/
@[expose]
def KripkeModel.refinementExM' : KripkeModel (Fin 4) PUnit where
  State := Fin 3
  nonempty := ⟨0⟩
  rel _ x := { y | (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) }
  val i := {i.castSucc}

theorem KripkeModel.refinementExM'_def :
    KripkeModel.refinementExM' =
      ⟨Fin 3, ⟨0⟩, fun _ x ↦ { y | (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) },
        fun i ↦ {i.castSucc}⟩ := rfl

@[simp, grind =]
theorem KripkeModel.refinementExM'_rel (a : PUnit) (x y : Fin 3) :
    y ∈ KripkeModel.refinementExM'.rel a x ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := Iff.rfl

@[simp, grind =]
theorem KripkeModel.refinementExM'_val (i : Fin 3) :
    KripkeModel.refinementExM'.val i = {i.castSucc} := rfl

/-- The four-state branching refinement $M''$ ($0 \to -1$ and $0 \to 1 \to 2$) of $M$ from
Section 2, Example 1, which is not a submodel of $M$. -/
@[expose]
def KripkeModel.refinementExM'' : KripkeModel (Fin 4) PUnit where
  State := RefExM''State
  nonempty := ⟨.zero⟩
  rel _ x := { y | (x = .zero ∧ y = .neg1) ∨ (x = .zero ∧ y = .pos1) ∨ (x = .pos1 ∧ y = .pos2) }
  val
    | .zero => {0}
    | .neg1 => {1}
    | .pos1 => {1}
    | .pos2 => {2}

@[simp, grind =]
theorem KripkeModel.refinementExM''_rel (a : PUnit) (x y : RefExM''State) :
    y ∈ KripkeModel.refinementExM''.rel a x ↔
      (x = .zero ∧ y = .neg1) ∨ (x = .zero ∧ y = .pos1) ∨ (x = .pos1 ∧ y = .pos2) := Iff.rfl

/-- The seven-state two-branch bisimilar copy $M'''$ ($0 \to -1 \to -2 \to -3$ and
$0 \to 1 \to 2 \to 3$) of $M$ from Section 2, Example 1. -/
@[expose]
def KripkeModel.refinementExM''' : KripkeModel (Fin 4) PUnit where
  State := RefExM'''State
  nonempty := ⟨.zero⟩
  rel _ x := { y |
    (x = .zero ∧ y = .neg1) ∨ (x = .neg1 ∧ y = .neg2) ∨ (x = .neg2 ∧ y = .neg3) ∨
      (x = .zero ∧ y = .pos1) ∨ (x = .pos1 ∧ y = .pos2) ∨ (x = .pos2 ∧ y = .pos3) }
  val
    | .zero => {0}
    | .neg1 => {1}
    | .pos1 => {1}
    | .neg2 => {2}
    | .pos2 => {2}
    | .neg3 => {3}
    | .pos3 => {3}

@[simp, grind =]
theorem KripkeModel.refinementExM'''_rel (a : PUnit) (x y : RefExM'''State) :
    y ∈ KripkeModel.refinementExM'''.rel a x ↔
      (x = .zero ∧ y = .neg1) ∨ (x = .neg1 ∧ y = .neg2) ∨ (x = .neg2 ∧ y = .neg3) ∨
        (x = .zero ∧ y = .pos1) ∨ (x = .pos1 ∧ y = .pos2) ∨ (x = .pos2 ∧ y = .pos3) := Iff.rfl

private def refExM''Index : RefExM''State → Fin 4
  | .zero => 0
  | .neg1 => 1
  | .pos1 => 1
  | .pos2 => 2

private def refExM'''Index : RefExM'''State → Fin 4
  | .zero => 0
  | .neg1 | .pos1 => 1
  | .neg2 | .pos2 => 2
  | .neg3 | .pos3 => 3

/-- The three-state submodel $M'_0$ is a refinement of $M_0$. -/
theorem refinementExM_refines_M' :
    Refines KripkeModel.refinementExM (0 : Fin 4) KripkeModel.refinementExM' (0 : Fin 3) := by
  refine ⟨fun x y ↦ x = y.castSucc, ⟨⟨(0 : Fin 4), (0 : Fin 3), rfl⟩, ?_⟩, rfl⟩
  rintro (x : Fin 4) (y : Fin 3) rfl
  refine ⟨rfl, fun _ (t' : Fin 3) hrel ↦ ?_⟩
  rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(1 : Fin 4), Or.inl ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨(2 : Fin 4), Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩

/-- The four-state branching model $M''_0$ is a refinement of $M_0$. -/
theorem refinementExM_refines_M'' :
    Refines KripkeModel.refinementExM (0 : Fin 4) KripkeModel.refinementExM'' .zero := by
  refine ⟨fun x y ↦ x = refExM''Index y, ⟨⟨(0 : Fin 4), .zero, rfl⟩, ?_⟩, rfl⟩
  rintro _ (y : RefExM''State) rfl
  refine ⟨by cases y <;> rfl, fun _ (t' : RefExM''State) hrel ↦ ?_⟩
  cases y <;> rcases hrel with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first
    | (exfalso; revert h; decide)
    | (refine ⟨_, ?_, rfl⟩; simp [KripkeModel.refinementExM, refExM''Index]; rfl)

/-- By simulation-refinement duality, $M_0$ is a simulation of $M''_0$. -/
theorem refinementExM''_simulates_M :
    Simulates KripkeModel.refinementExM'' .zero KripkeModel.refinementExM (0 : Fin 4) :=
  simulates_iff_refines.mpr refinementExM_refines_M''

/-- The seven-state two-branch model $M'''_0$ is bisimilar to $M_0$. -/
theorem refinementExM_bisimilar_M''' :
    Bisimilar KripkeModel.refinementExM (0 : Fin 4) KripkeModel.refinementExM''' .zero := by
  refine ⟨fun x y ↦ x = refExM'''Index y,
    ⟨⟨⟨(0 : Fin 4), .zero, rfl⟩, ?_⟩, ⟨⟨(0 : Fin 4), .zero, rfl⟩, ?_⟩⟩, rfl⟩
  · rintro _ (y : RefExM'''State) rfl
    refine ⟨by cases y <;> rfl, fun _ (t : Fin 4) hrel ↦ ?_⟩
    cases y
    · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first
        | contradiction
        | (refine ⟨.neg3, ?_, rfl⟩; simp [KripkeModel.refinementExM''']; rfl)
    · rcases hrel with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first
        | contradiction
        | (refine ⟨.neg2, ?_, rfl⟩; simp [KripkeModel.refinementExM''']; rfl)
    · rcases hrel with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first
        | contradiction
        | exact ⟨.pos1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
    · rcases hrel with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first
        | contradiction
        | (refine ⟨.pos2, ?_, rfl⟩; simp [KripkeModel.refinementExM''']; rfl)
    · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first
        | contradiction
        | (refine ⟨.pos3, ?_, rfl⟩; simp [KripkeModel.refinementExM''']; rfl)
    · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
  · rintro _ (y : RefExM'''State) rfl
    refine ⟨by cases y <;> rfl, fun _ (t' : RefExM'''State) hrel ↦ ?_⟩
    cases y <;>
      rcases hrel with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first
        | (exfalso; revert h; decide)
        | (refine ⟨_, ?_, rfl⟩; simp [KripkeModel.refinementExM, refExM'''Index]; rfl)

/-- The four-state branching model $M''_0$ is a refinement of the bisimilar copy $M'''_0$ of
$M_0$. -/
theorem refinementExM'''_refines_M'' :
    Refines KripkeModel.refinementExM''' .zero KripkeModel.refinementExM'' .zero :=
  refinementExM_bisimilar_M'''.symm.refines.trans refinementExM_refines_M''

/-- $M''_0$ is not a submodel of $M_0$: there is no injective transition-preserving map from $M''$
into $M$ sending `.zero` to `0`, since `.zero` has two distinct successors in $M''$ whereas `0`
has only one successor in $M$. -/
theorem not_submodel_refinementExM''_M :
    ¬ ∃ f : RefExM''State → Fin 4, Function.Injective f ∧ f .zero = 0 ∧
      (∀ x y, y ∈ KripkeModel.refinementExM''.rel PUnit.unit x →
        f y ∈ KripkeModel.refinementExM.rel PUnit.unit (f x)) := by
  rintro ⟨f, hinj, hzero, hrel⟩
  have h1 : f .neg1 ∈ KripkeModel.refinementExM.rel PUnit.unit (0 : Fin 4) := by
    simpa [hzero] using hrel .zero .neg1 (Or.inl ⟨rfl, rfl⟩)
  have h2 : f .pos1 ∈ KripkeModel.refinementExM.rel PUnit.unit (0 : Fin 4) := by
    simpa [hzero] using hrel .zero .pos1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hf1 : f .neg1 = 1 := by
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | contradiction
  have hf2 : f .pos1 = 1 := by
    rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | contradiction
  exact absurd (hinj (hf1.trans hf2.symm)) (by decide)

end Section2Example1

section Section2Example2

/-- At state `(2 : Fin 5)` of `KripkeModel.twoAgentExampleModel`, both agents `false` ($a$) and
`true` ($b$) know the atom `PUnit.unit` ($p$), while neither knows that the other knows $p$. -/
theorem twoAgentExampleModel_knows_p_and_uncertain :
    Satisfies KripkeModel.twoAgentExampleModel (2 : Fin 5)
        (Formula.box false (Formula.atom PUnit.unit)) ∧
      Satisfies KripkeModel.twoAgentExampleModel (2 : Fin 5)
        (Formula.box true (Formula.atom PUnit.unit)) ∧
      ¬ Satisfies KripkeModel.twoAgentExampleModel (2 : Fin 5)
        (Formula.box false (Formula.box true (Formula.atom PUnit.unit))) ∧
      ¬ Satisfies KripkeModel.twoAgentExampleModel (2 : Fin 5)
        (Formula.box true (Formula.box false (Formula.atom PUnit.unit))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro (t : Fin 5) hrel
    change PUnit.unit ∈ (if t = 0 ∨ t = 4 then (∅ : Set PUnit.{1}) else {PUnit.unit})
    change (2 : Fin 5) = t ∨ ((2 : Fin 5) = 0 ∧ t = 1) ∨ ((2 : Fin 5) = 1 ∧ t = 0) ∨
      ((2 : Fin 5) = 2 ∧ t = 3) ∨ ((2 : Fin 5) = 3 ∧ t = 2) at hrel
    rcases hrel with rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;>
      first | contradiction | (simp only [Fin.reduceEq, or_self, ↓reduceIte]; rfl)
  · intro (t : Fin 5) hrel
    change PUnit.unit ∈ (if t = 0 ∨ t = 4 then (∅ : Set PUnit.{1}) else {PUnit.unit})
    change (2 : Fin 5) = t ∨ ((2 : Fin 5) = 1 ∧ t = 2) ∨ ((2 : Fin 5) = 2 ∧ t = 1) ∨
      ((2 : Fin 5) = 3 ∧ t = 4) ∨ ((2 : Fin 5) = 4 ∧ t = 3) at hrel
    rcases hrel with rfl | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | contradiction | (simp only [Fin.reduceEq, or_self, ↓reduceIte]; rfl)
  · intro h
    have hmem : PUnit.unit ∈ KripkeModel.twoAgentExampleModel.val (4 : Fin 5) :=
      h (3 : Fin 5) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        (4 : Fin 5) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    change PUnit.unit ∈ (if (4 : Fin 5) = 0 ∨ (4 : Fin 5) = 4
      then (∅ : Set PUnit.{1}) else {PUnit.unit}) at hmem
    simp only [Fin.reduceEq, or_true, ↓reduceIte] at hmem
    exact hmem
  · intro h
    have hmem : PUnit.unit ∈ KripkeModel.twoAgentExampleModel.val (0 : Fin 5) :=
      h (1 : Fin 5) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (0 : Fin 5) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    change PUnit.unit ∈ (if (0 : Fin 5) = 0 ∨ (0 : Fin 5) = 4
      then (∅ : Set PUnit.{1}) else {PUnit.unit}) at hmem
    simp only [Fin.reduceEq, true_or, ↓reduceIte] at hmem
    exact hmem

/-- The five-state S5 transitive-closure copy $M''$ of the two-agent epistemic example model from
Section 2, Example 2. -/
@[expose]
def KripkeModel.twoAgentOriginCopyModel : KripkeModel PUnit.{1} Bool where
  State := Fin 5
  nonempty := ⟨2⟩
  rel _ _ := Set.univ
  val x := if x = 0 ∨ x = 4 then ∅ else {PUnit.unit}

theorem KripkeModel.twoAgentOriginCopyModel_def :
    KripkeModel.twoAgentOriginCopyModel =
      ⟨Fin 5, ⟨2⟩, fun _ _ ↦ Set.univ, fun x ↦ if x = 0 ∨ x = 4 then ∅ else {PUnit.unit}⟩ := rfl

@[simp, grind =]
theorem KripkeModel.twoAgentOriginCopyModel_rel (a : Bool) (x y : Fin 5) :
    y ∈ KripkeModel.twoAgentOriginCopyModel.rel a x ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_univ y⟩

@[simp, grind =]
theorem KripkeModel.twoAgentOriginCopyModel_val (x : Fin 5) :
    KripkeModel.twoAgentOriginCopyModel.val x =
      if x = 0 ∨ x = 4 then ∅ else {PUnit.unit} := rfl

/-- The five-state S5 copy $M''_2$ is bisimilar to the mutual factual ignorance model
$M^\circ_{\{p\}}$. -/
theorem twoAgentOriginCopyModel_bisimilar_originModel :
    Bisimilar KripkeModel.twoAgentOriginCopyModel (2 : Fin 5)
      (KripkeModel.originModel PUnit.{1} Bool) ({PUnit.unit} : Set PUnit.{1}) := by
  let Z : Fin 5 → Set PUnit.{1} → Prop :=
    fun x v ↦ KripkeModel.twoAgentOriginCopyModel.val x = v
  have h2 : Z (2 : Fin 5) ({PUnit.unit} : Set PUnit.{1}) := by simp [Z]
  refine ⟨Z, ⟨⟨⟨(2 : Fin 5), ({PUnit.unit} : Set PUnit.{1}), h2⟩, ?_⟩,
    ⟨⟨(2 : Fin 5), ({PUnit.unit} : Set PUnit.{1}), h2⟩, ?_⟩⟩, h2⟩
  · rintro (x : Fin 5) (v : Set PUnit.{1}) rfl
    exact ⟨rfl, fun _ (y : Fin 5) _ ↦ ⟨KripkeModel.twoAgentOriginCopyModel.val y, trivial, rfl⟩⟩
  · rintro (x : Fin 5) (v : Set PUnit.{1}) rfl
    refine ⟨rfl, fun _ (v' : Set PUnit.{1}) _ ↦ ?_⟩
    classical
    by_cases hmem : PUnit.unit ∈ v'
    · refine ⟨(2 : Fin 5), trivial, ?_⟩; ext ⟨⟩; simp [hmem]
    · refine ⟨(0 : Fin 5), trivial, ?_⟩; ext ⟨⟩; simp [hmem]

/-- The two-agent epistemic example model $M_2$ is a refinement of the bisimilar copy $M''_2$ of
$M^\circ_{\{p\}}$. -/
theorem twoAgentOriginCopyModel_refines_twoAgentExampleModel :
    Refines KripkeModel.twoAgentOriginCopyModel (2 : Fin 5)
      KripkeModel.twoAgentExampleModel (2 : Fin 5) :=
  twoAgentOriginCopyModel_bisimilar_originModel.refines.trans
    (by simpa using originModel_refines KripkeModel.twoAgentExampleModel (2 : Fin 5))

end Section2Example2

section ConsistencyAndWitnesses

variable {P A : Type u}

/-- Consistency of **ML**: $\not\vdash_{\mathbf{ML}} \bot$. -/
theorem not_derivesML_bot [Nonempty P] : ¬ DerivesML (Formula.bot : Formula P A) := by
  intro h
  exact (satisfies_bot (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) PUnit.unit).mp
    (h.sound (KripkeModel.isolatedModel (∅ : Set P)) PUnit.unit)

/-- Consistency of **RML**: $\not\vdash_{\mathbf{RML}} \bot$. -/
theorem not_derivesRML_bot [Nonempty P] [Fintype A] : ¬ DerivesRML (Formula.bot : Formula P A) := by
  intro h
  exact (satisfies_bot (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) PUnit.unit).mp
    (h.sound (KripkeModel.isolatedModel (∅ : Set P)) PUnit.unit)

/-- Consistency of **OML**: $\not\vdash_{\mathbf{OML}} \bot$. -/
theorem not_derivesOML_bot [Nonempty P] : ¬ DerivesOML (Formula.bot : Formula P A) := by
  intro h
  exact (satisfies_bot (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) PUnit.unit).mp
    (h.sound (KripkeModel.isolatedModel (∅ : Set P)) PUnit.unit)

/-- Consistency of **SML**: $\not\vdash_{\mathbf{SML}} \bot$. -/
theorem not_derivesSML_bot [Nonempty P] [Fintype A] : ¬ DerivesSML (Formula.bot : Formula P A) := by
  intro h
  exact (satisfies_bot (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) PUnit.unit).mp
    (h.sound (KripkeModel.isolatedModel (∅ : Set P)) PUnit.unit)

/-- Consistency of **ROSML**: $\not\vdash_{\mathbf{ROSML}} \bot$. -/
theorem not_derivesROSML_bot [Nonempty P] [Fintype A] :
    ¬ DerivesROSML (Formula.bot : Formula P A) := by
  intro h
  exact (satisfies_bot (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) PUnit.unit).mp
    (h.sound (KripkeModel.isolatedModel (∅ : Set P)) PUnit.unit)

/-- Explicit nontrivial standing-hypothesis witnesses over `P = Bool` and `A = Bool`
(inhabiting `Nontrivial Bool`, `Countable Bool`, and `Fintype Bool`): non-trivial derivability and
consistency for all five proof systems (`DerivesML`, `DerivesRML`, `DerivesOML`, `DerivesSML`,
`DerivesROSML`), together with the finite 4-state $M^\circ$ refutation witness for the unrestricted
simulation McKinsey schema (`propSIMform`, item 4). -/
theorem exists_nontrivial_proofSystem_witnesses :
    (DerivesML (Formula.box false (Formula.top : Formula Bool Bool)) ∧
      ¬ DerivesML (Formula.bot : Formula Bool Bool)) ∧
    (DerivesRML ((Formula.atom true : Formula Bool Bool).rmlBox.imp (Formula.atom true)) ∧
      ¬ DerivesRML (Formula.bot : Formula Bool Bool)) ∧
    (DerivesOML ((Formula.dia false (Formula.atom true : Formula Bool Bool)).originBox) ∧
      ¬ DerivesOML (Formula.bot : Formula Bool Bool)) ∧
    (DerivesSML ((Formula.atom true : Formula Bool Bool).smlBox.imp (Formula.atom true)) ∧
      ¬ DerivesSML (Formula.bot : Formula Bool Bool)) ∧
    (DerivesROSML
      ((Formula.dia false (Formula.atom true : Formula Bool Bool).rmlDia).originBox) ∧
      ¬ DerivesROSML (Formula.bot : Formula Bool Bool)) ∧
    ¬ Satisfies (KripkeModel.originModel Bool Bool) (∅ : Set Bool)
      (((Formula.box false
          (Formula.dia false (Formula.top : Formula Bool Bool))).smlDia.smlBox).imp
        ((Formula.box false
          (Formula.dia false (Formula.top : Formula Bool Bool))).smlBox.smlDia)) := by
  have _ : Nontrivial Bool := inferInstance
  have _ : Countable Bool := inferInstance
  have _ : Nonempty (Fintype Bool) := ⟨inferInstance⟩
  refine ⟨⟨DerivesML.nec false DerivesML.top, not_derivesML_bot⟩,
    ⟨DerivesRML.complete (by simp) (valid_rml_T (Formula.atom true)), not_derivesRML_bot⟩,
    ⟨DerivesOML.complete (by simp) (fun _ _ h ↦ h ({true} : Set Bool) trivial rfl),
      not_derivesOML_bot⟩,
    ⟨DerivesSML.complete (by simp) (valid_sml_T (Formula.atom true)), not_derivesSML_bot⟩,
    ⟨DerivesROSML.complete (fun _ _ h ↦ h ({true} : Set Bool) trivial
      ((satisfies_rmlDia _ _ _).mpr ⟨KripkeModel.originModel Bool Bool, ({true} : Set Bool),
        Refines.refl _ _, rfl⟩)),
      not_derivesROSML_bot⟩,
    not_satisfies_sml_MK_box_dia_top false (KripkeModel.originModel Bool Bool) (∅ : Set Bool)⟩

end ConsistencyAndWitnesses

end Papers.arxiv_2511_22390
