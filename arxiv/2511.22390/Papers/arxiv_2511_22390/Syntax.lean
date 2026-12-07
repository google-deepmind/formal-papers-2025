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

public import Mathlib.Data.List.Basic

/-!
# Syntax for Simulation, Refinement, and Origin Modal Logic

This module defines the combined modal language $\mathcal{L}$ featuring epistemic box modalities
$\Box_a$, refinement quantifiers $[\leftleftarrows]$, simulation quantifiers $[\rightrightarrows]$,
and the origin modality $[\circ]$, together with its standard fragments, derived connectives,
modal depth, atomic substitution, and propositional tautologies.

## Main declarations

- **Formulas and derived connectives**: `Papers.arxiv_2511_22390.Formula`, `Formula.or`,
  `Formula.imp`, `Formula.iff`, `Formula.topOf`, `Formula.botOf`, `Formula.top`, `Formula.bot`,
  `Formula.dia`, `Formula.rmlDia`, `Formula.smlDia`, `Formula.conjList`, `Formula.disjList`,
  `Formula.cover`.
- **Language fragments**: `Formula.IsPropFormula`, `Formula.IsBasicModal`,
  `Formula.IsRmlFormula`, `Formula.IsSmlFormula`, `Formula.IsOmlFormula`, `Formula.IsNegFormula`,
  together with fragment inclusions and closure under derived connectives.
- **Modal depth**: `Formula.modalDepth`, evaluation lemmas on derived connectives, and the
  characterization `Formula.isPropFormula_of_isBasicModal_of_modalDepth_eq_zero`.
- **Atomic substitution**: `Formula.substAtom`, structural evaluation lemmas, and fragment
  preservation.
- **Propositional tautologies**: `Formula.propEval`, `Formula.IsPropTautology`, and propositional
  fragment equivalence `Formula.isPropTautology_iff_of_isPropFormula`.

## Source correspondence

Anchored to `SimTARK.tex` (arXiv:2511.22390):

- Section 2 ("Languages"): `Formula`, derived connectives including the cover operator
  `Formula.cover`, fragments `IsPropFormula`, `IsBasicModal`, `IsRmlFormula`, `IsSmlFormula`,
  `IsOmlFormula`, and modal depth `Formula.modalDepth`.
- Section 3 ("Simulation"): negative fragment `Formula.IsNegFormula`.
- Section 4.1 ("Modal Logic"): atomic substitution `Formula.substAtom` for rule **RE** and
  propositional tautologies `Formula.IsPropTautology` for axiom schema **Prop**.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22390

universe u

/-- Formulas of the combined language $\mathcal{L}$ over propositional atoms `P` and agents `A`,
including epistemic modalities $\Box_a$, refinement quantification $[\leftleftarrows]$, simulation
quantification $[\rightrightarrows]$, and the origin modality $[\circ]$. -/
inductive Formula (P : Type u) (A : Type u) : Type u where
  /-- Propositional variable $p \in P$. -/
  | atom : P → Formula P A
  /-- Classical negation $\neg \varphi$. -/
  | neg : Formula P A → Formula P A
  /-- Classical conjunction $\varphi \wedge \psi$. -/
  | and : Formula P A → Formula P A → Formula P A
  /-- Epistemic box modality $\Box_a \varphi$. -/
  | box : A → Formula P A → Formula P A
  /-- Universal refinement quantifier $[\leftleftarrows] \varphi$. -/
  | rmlBox : Formula P A → Formula P A
  /-- Universal simulation quantifier $[\rightrightarrows] \varphi$. -/
  | smlBox : Formula P A → Formula P A
  /-- Origin (mutual factual ignorance) modality $[\circ] \varphi$. -/
  | originBox : Formula P A → Formula P A
  deriving DecidableEq

namespace Formula

section Connectives

variable {P A : Type u}

/-- Classical disjunction $\varphi \vee \psi := \neg(\neg \varphi \wedge \neg \psi)$. -/
@[expose] def or (φ ψ : Formula P A) : Formula P A :=
  (φ.neg.and ψ.neg).neg

theorem or_def (φ ψ : Formula P A) : φ.or ψ = (φ.neg.and ψ.neg).neg := rfl

/-- Material implication $\varphi \to \psi := \neg \varphi \vee \psi$. -/
@[expose] def imp (φ ψ : Formula P A) : Formula P A :=
  φ.neg.or ψ

theorem imp_def (φ ψ : Formula P A) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \wedge (\psi \to \varphi)$. -/
@[expose] def iff (φ ψ : Formula P A) : Formula P A :=
  (φ.imp ψ).and (ψ.imp φ)

theorem iff_def (φ ψ : Formula P A) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Propositional truth $\top$ built from an explicit atom `p`. -/
@[expose] def topOf (p : P) : Formula P A :=
  (atom p).or (atom p).neg

theorem topOf_def (p : P) : (topOf p : Formula P A) = (atom p).or (atom p).neg := rfl

/-- Propositional falsity $\bot$ built from an explicit atom `p`. -/
@[expose] def botOf (p : P) : Formula P A :=
  (topOf p).neg

theorem botOf_def (p : P) : (botOf p : Formula P A) = (topOf p).neg := rfl

/-- Propositional truth $\top$ using an arbitrary atom from a nonempty atom type `P`. -/
@[expose] noncomputable def top [Nonempty P] : Formula P A :=
  topOf (Classical.arbitrary P)

theorem top_def [Nonempty P] : (top : Formula P A) = topOf (Classical.arbitrary P) := rfl

/-- Propositional falsity $\bot$ using an arbitrary atom from a nonempty atom type `P`. -/
@[expose] noncomputable def bot [Nonempty P] : Formula P A :=
  botOf (Classical.arbitrary P)

theorem bot_def [Nonempty P] : (bot : Formula P A) = botOf (Classical.arbitrary P) := rfl

/-- Epistemic diamond modality $\Diamond_a \varphi := \neg \Box_a \neg \varphi$. -/
@[expose] def dia (a : A) (φ : Formula P A) : Formula P A :=
  (box a φ.neg).neg

theorem dia_def (a : A) (φ : Formula P A) : dia a φ = (box a φ.neg).neg := rfl

/-- Existential refinement quantifier $\langle\leftleftarrows\rangle \varphi :=
\neg [\leftleftarrows] \neg \varphi$. -/
@[expose] def rmlDia (φ : Formula P A) : Formula P A :=
  (rmlBox φ.neg).neg

theorem rmlDia_def (φ : Formula P A) : φ.rmlDia = (rmlBox φ.neg).neg := rfl

/-- Existential simulation quantifier $\langle\rightrightarrows\rangle \varphi :=
\neg [\rightrightarrows] \neg \varphi$. -/
@[expose] def smlDia (φ : Formula P A) : Formula P A :=
  (smlBox φ.neg).neg

theorem smlDia_def (φ : Formula P A) : φ.smlDia = (smlBox φ.neg).neg := rfl

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ of a list of formulas. -/
@[expose] noncomputable def conjList [Nonempty P] : List (Formula P A) → Formula P A
  | [] => top
  | φ :: l => φ.and (conjList l)

theorem conjList_def [Nonempty P] (l : List (Formula P A)) :
    conjList l = match l with
      | [] => top
      | φ :: rest => φ.and (conjList rest) := by
  cases l <;> rfl

@[simp, grind =]
theorem conjList_nil [Nonempty P] : (conjList ([] : List (Formula P A))) = top := rfl

@[simp, grind =]
theorem conjList_cons [Nonempty P] (φ : Formula P A) (l : List (Formula P A)) :
    conjList (φ :: l) = φ.and (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$ of a list of formulas. -/
@[expose] noncomputable def disjList [Nonempty P] : List (Formula P A) → Formula P A
  | [] => bot
  | φ :: l => φ.or (disjList l)

theorem disjList_def [Nonempty P] (l : List (Formula P A)) :
    disjList l = match l with
      | [] => bot
      | φ :: rest => φ.or (disjList rest) := by
  cases l <;> rfl

@[simp, grind =]
theorem disjList_nil [Nonempty P] : (disjList ([] : List (Formula P A))) = bot := rfl

@[simp, grind =]
theorem disjList_cons [Nonempty P] (φ : Formula P A) (l : List (Formula P A)) :
    disjList (φ :: l) = φ.or (disjList l) := rfl

/-- The cover operator $\nabla_a \Phi := \bigwedge_{\varphi \in \Phi} \Diamond_a \varphi \wedge
\Box_a \bigvee_{\varphi \in \Phi} \varphi$ for an agent `a` and a finite list `Φ` of formulas. -/
@[expose] noncomputable def cover [Nonempty P] (a : A) (Φ : List (Formula P A)) : Formula P A :=
  (conjList (Φ.map (dia a))).and (box a (disjList Φ))

theorem cover_def [Nonempty P] (a : A) (Φ : List (Formula P A)) :
    cover a Φ = (conjList (Φ.map (dia a))).and (box a (disjList Φ)) := rfl

end Connectives

section Fragments

variable {P A : Type u}

/-- The propositional fragment $\mathcal{L}_0$: formulas built only from atoms, negation,
and conjunction. -/
@[expose] def IsPropFormula : Formula P A → Prop
  | .atom _ => True
  | .neg φ => φ.IsPropFormula
  | .and φ ψ => φ.IsPropFormula ∧ ψ.IsPropFormula
  | .box _ _ => False
  | .rmlBox _ => False
  | .smlBox _ => False
  | .originBox _ => False

theorem isPropFormula_def (φ : Formula P A) :
    φ.IsPropFormula = match φ with
      | .atom _ => True
      | .neg ψ => ψ.IsPropFormula
      | .and ψ χ => ψ.IsPropFormula ∧ χ.IsPropFormula
      | .box _ _ => False
      | .rmlBox _ => False
      | .smlBox _ => False
      | .originBox _ => False := by
  cases φ <;> rfl

@[simp]
theorem isPropFormula_atom (p : P) : (atom p : Formula P A).IsPropFormula := trivial

@[simp, grind =]
theorem isPropFormula_neg (φ : Formula P A) : φ.neg.IsPropFormula ↔ φ.IsPropFormula := Iff.rfl

@[simp, grind =]
theorem isPropFormula_and (φ ψ : Formula P A) :
    (φ.and ψ).IsPropFormula ↔ φ.IsPropFormula ∧ ψ.IsPropFormula := Iff.rfl

@[simp]
theorem isPropFormula_box (a : A) (φ : Formula P A) : ¬ (box a φ).IsPropFormula := not_false

@[simp]
theorem isPropFormula_rmlBox (φ : Formula P A) : ¬ φ.rmlBox.IsPropFormula := not_false

@[simp]
theorem isPropFormula_smlBox (φ : Formula P A) : ¬ φ.smlBox.IsPropFormula := not_false

@[simp]
theorem isPropFormula_originBox (φ : Formula P A) : ¬ φ.originBox.IsPropFormula := not_false

@[simp, grind =]
theorem isPropFormula_or (φ ψ : Formula P A) :
    (φ.or ψ).IsPropFormula ↔ φ.IsPropFormula ∧ ψ.IsPropFormula := Iff.rfl

@[simp, grind =]
theorem isPropFormula_imp (φ ψ : Formula P A) :
    (φ.imp ψ).IsPropFormula ↔ φ.IsPropFormula ∧ ψ.IsPropFormula := Iff.rfl

@[simp, grind =]
theorem isPropFormula_iff (φ ψ : Formula P A) :
    (φ.iff ψ).IsPropFormula ↔ φ.IsPropFormula ∧ ψ.IsPropFormula := by
  simp only [iff_def, isPropFormula_and, isPropFormula_imp]
  tauto

@[simp]
theorem isPropFormula_topOf (p : P) : (topOf p : Formula P A).IsPropFormula := by
  simp [topOf_def]

@[simp]
theorem isPropFormula_botOf (p : P) : (botOf p : Formula P A).IsPropFormula := by
  simp [botOf_def]

@[simp]
theorem isPropFormula_top [Nonempty P] : (top : Formula P A).IsPropFormula := by
  simp [top_def]

@[simp]
theorem isPropFormula_bot [Nonempty P] : (bot : Formula P A).IsPropFormula := by
  simp [bot_def]

@[simp, grind =]
theorem isPropFormula_conjList [Nonempty P] (l : List (Formula P A)) :
    (conjList l).IsPropFormula ↔ ∀ φ ∈ l, φ.IsPropFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isPropFormula_disjList [Nonempty P] (l : List (Formula P A)) :
    (disjList l).IsPropFormula ↔ ∀ φ ∈ l, φ.IsPropFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

/-- The basic modal fragment $\mathcal{L}^\Box$: formulas built from atoms, Booleans, and
epistemic box modalities $\Box_a$. -/
@[expose] def IsBasicModal : Formula P A → Prop
  | .atom _ => True
  | .neg φ => φ.IsBasicModal
  | .and φ ψ => φ.IsBasicModal ∧ ψ.IsBasicModal
  | .box _ φ => φ.IsBasicModal
  | .rmlBox _ => False
  | .smlBox _ => False
  | .originBox _ => False

theorem isBasicModal_def (φ : Formula P A) :
    φ.IsBasicModal = match φ with
      | .atom _ => True
      | .neg ψ => ψ.IsBasicModal
      | .and ψ χ => ψ.IsBasicModal ∧ χ.IsBasicModal
      | .box _ ψ => ψ.IsBasicModal
      | .rmlBox _ => False
      | .smlBox _ => False
      | .originBox _ => False := by
  cases φ <;> rfl

@[simp]
theorem isBasicModal_atom (p : P) : (atom p : Formula P A).IsBasicModal := trivial

@[simp, grind =]
theorem isBasicModal_neg (φ : Formula P A) : φ.neg.IsBasicModal ↔ φ.IsBasicModal := Iff.rfl

@[simp, grind =]
theorem isBasicModal_and (φ ψ : Formula P A) :
    (φ.and ψ).IsBasicModal ↔ φ.IsBasicModal ∧ ψ.IsBasicModal := Iff.rfl

@[simp, grind =]
theorem isBasicModal_box (a : A) (φ : Formula P A) : (box a φ).IsBasicModal ↔ φ.IsBasicModal :=
  Iff.rfl

@[simp]
theorem isBasicModal_rmlBox (φ : Formula P A) : ¬ φ.rmlBox.IsBasicModal := not_false

@[simp]
theorem isBasicModal_smlBox (φ : Formula P A) : ¬ φ.smlBox.IsBasicModal := not_false

@[simp]
theorem isBasicModal_originBox (φ : Formula P A) : ¬ φ.originBox.IsBasicModal := not_false

@[simp, grind =]
theorem isBasicModal_or (φ ψ : Formula P A) :
    (φ.or ψ).IsBasicModal ↔ φ.IsBasicModal ∧ ψ.IsBasicModal := Iff.rfl

@[simp, grind =]
theorem isBasicModal_imp (φ ψ : Formula P A) :
    (φ.imp ψ).IsBasicModal ↔ φ.IsBasicModal ∧ ψ.IsBasicModal := Iff.rfl

@[simp, grind =]
theorem isBasicModal_iff (φ ψ : Formula P A) :
    (φ.iff ψ).IsBasicModal ↔ φ.IsBasicModal ∧ ψ.IsBasicModal := by
  simp only [iff_def, isBasicModal_and, isBasicModal_imp]
  tauto

@[simp]
theorem isBasicModal_topOf (p : P) : (topOf p : Formula P A).IsBasicModal := by
  simp [topOf_def]

@[simp]
theorem isBasicModal_botOf (p : P) : (botOf p : Formula P A).IsBasicModal := by
  simp [botOf_def]

@[simp]
theorem isBasicModal_top [Nonempty P] : (top : Formula P A).IsBasicModal := by
  simp [top_def]

@[simp]
theorem isBasicModal_bot [Nonempty P] : (bot : Formula P A).IsBasicModal := by
  simp [bot_def]

@[simp, grind =]
theorem isBasicModal_dia (a : A) (φ : Formula P A) : (dia a φ).IsBasicModal ↔ φ.IsBasicModal :=
  Iff.rfl

@[simp, grind =]
theorem isBasicModal_conjList [Nonempty P] (l : List (Formula P A)) :
    (conjList l).IsBasicModal ↔ ∀ φ ∈ l, φ.IsBasicModal := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isBasicModal_disjList [Nonempty P] (l : List (Formula P A)) :
    (disjList l).IsBasicModal ↔ ∀ φ ∈ l, φ.IsBasicModal := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isBasicModal_cover [Nonempty P] (a : A) (Φ : List (Formula P A)) :
    (cover a Φ).IsBasicModal ↔ ∀ φ ∈ Φ, φ.IsBasicModal := by
  simp only [cover_def, isBasicModal_and, isBasicModal_conjList, isBasicModal_box,
    isBasicModal_disjList, List.mem_map]
  constructor
  · rintro ⟨_, h⟩ φ hφ
    exact h φ hφ
  · intro h
    refine ⟨?_, h⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

/-- The refinement modal logic fragment $\mathcal{L}^{\Box\leftleftarrows}$: formulas using
epistemic boxes $\Box_a$ and refinement quantifiers $[\leftleftarrows]$. -/
@[expose] def IsRmlFormula : Formula P A → Prop
  | .atom _ => True
  | .neg φ => φ.IsRmlFormula
  | .and φ ψ => φ.IsRmlFormula ∧ ψ.IsRmlFormula
  | .box _ φ => φ.IsRmlFormula
  | .rmlBox φ => φ.IsRmlFormula
  | .smlBox _ => False
  | .originBox _ => False

theorem isRmlFormula_def (φ : Formula P A) :
    φ.IsRmlFormula = match φ with
      | .atom _ => True
      | .neg ψ => ψ.IsRmlFormula
      | .and ψ χ => ψ.IsRmlFormula ∧ χ.IsRmlFormula
      | .box _ ψ => ψ.IsRmlFormula
      | .rmlBox ψ => ψ.IsRmlFormula
      | .smlBox _ => False
      | .originBox _ => False := by
  cases φ <;> rfl

@[simp]
theorem isRmlFormula_atom (p : P) : (atom p : Formula P A).IsRmlFormula := trivial

@[simp, grind =]
theorem isRmlFormula_neg (φ : Formula P A) : φ.neg.IsRmlFormula ↔ φ.IsRmlFormula := Iff.rfl

@[simp, grind =]
theorem isRmlFormula_and (φ ψ : Formula P A) :
    (φ.and ψ).IsRmlFormula ↔ φ.IsRmlFormula ∧ ψ.IsRmlFormula := Iff.rfl

@[simp, grind =]
theorem isRmlFormula_box (a : A) (φ : Formula P A) : (box a φ).IsRmlFormula ↔ φ.IsRmlFormula :=
  Iff.rfl

@[simp, grind =]
theorem isRmlFormula_rmlBox (φ : Formula P A) : φ.rmlBox.IsRmlFormula ↔ φ.IsRmlFormula := Iff.rfl

@[simp]
theorem isRmlFormula_smlBox (φ : Formula P A) : ¬ φ.smlBox.IsRmlFormula := not_false

@[simp]
theorem isRmlFormula_originBox (φ : Formula P A) : ¬ φ.originBox.IsRmlFormula := not_false

@[simp, grind =]
theorem isRmlFormula_or (φ ψ : Formula P A) :
    (φ.or ψ).IsRmlFormula ↔ φ.IsRmlFormula ∧ ψ.IsRmlFormula := Iff.rfl

@[simp, grind =]
theorem isRmlFormula_imp (φ ψ : Formula P A) :
    (φ.imp ψ).IsRmlFormula ↔ φ.IsRmlFormula ∧ ψ.IsRmlFormula := Iff.rfl

@[simp, grind =]
theorem isRmlFormula_iff (φ ψ : Formula P A) :
    (φ.iff ψ).IsRmlFormula ↔ φ.IsRmlFormula ∧ ψ.IsRmlFormula := by
  simp only [iff_def, isRmlFormula_and, isRmlFormula_imp]
  tauto

@[simp]
theorem isRmlFormula_topOf (p : P) : (topOf p : Formula P A).IsRmlFormula := by
  simp [topOf_def]

@[simp]
theorem isRmlFormula_botOf (p : P) : (botOf p : Formula P A).IsRmlFormula := by
  simp [botOf_def]

@[simp]
theorem isRmlFormula_top [Nonempty P] : (top : Formula P A).IsRmlFormula := by
  simp [top_def]

@[simp]
theorem isRmlFormula_bot [Nonempty P] : (bot : Formula P A).IsRmlFormula := by
  simp [bot_def]

@[simp, grind =]
theorem isRmlFormula_dia (a : A) (φ : Formula P A) : (dia a φ).IsRmlFormula ↔ φ.IsRmlFormula :=
  Iff.rfl

@[simp, grind =]
theorem isRmlFormula_rmlDia (φ : Formula P A) : φ.rmlDia.IsRmlFormula ↔ φ.IsRmlFormula := Iff.rfl

@[simp, grind =]
theorem isRmlFormula_conjList [Nonempty P] (l : List (Formula P A)) :
    (conjList l).IsRmlFormula ↔ ∀ φ ∈ l, φ.IsRmlFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isRmlFormula_disjList [Nonempty P] (l : List (Formula P A)) :
    (disjList l).IsRmlFormula ↔ ∀ φ ∈ l, φ.IsRmlFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isRmlFormula_cover [Nonempty P] (a : A) (Φ : List (Formula P A)) :
    (cover a Φ).IsRmlFormula ↔ ∀ φ ∈ Φ, φ.IsRmlFormula := by
  simp only [cover_def, isRmlFormula_and, isRmlFormula_conjList, isRmlFormula_box,
    isRmlFormula_disjList, List.mem_map]
  constructor
  · rintro ⟨_, h⟩ φ hφ
    exact h φ hφ
  · intro h
    refine ⟨?_, h⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

/-- The simulation modal logic fragment $\mathcal{L}^{\Box\rightrightarrows}$: formulas using
epistemic boxes $\Box_a$ and simulation quantifiers $[\rightrightarrows]$. -/
@[expose] def IsSmlFormula : Formula P A → Prop
  | .atom _ => True
  | .neg φ => φ.IsSmlFormula
  | .and φ ψ => φ.IsSmlFormula ∧ ψ.IsSmlFormula
  | .box _ φ => φ.IsSmlFormula
  | .rmlBox _ => False
  | .smlBox φ => φ.IsSmlFormula
  | .originBox _ => False

theorem isSmlFormula_def (φ : Formula P A) :
    φ.IsSmlFormula = match φ with
      | .atom _ => True
      | .neg ψ => ψ.IsSmlFormula
      | .and ψ χ => ψ.IsSmlFormula ∧ χ.IsSmlFormula
      | .box _ ψ => ψ.IsSmlFormula
      | .rmlBox _ => False
      | .smlBox ψ => ψ.IsSmlFormula
      | .originBox _ => False := by
  cases φ <;> rfl

@[simp]
theorem isSmlFormula_atom (p : P) : (atom p : Formula P A).IsSmlFormula := trivial

@[simp, grind =]
theorem isSmlFormula_neg (φ : Formula P A) : φ.neg.IsSmlFormula ↔ φ.IsSmlFormula := Iff.rfl

@[simp, grind =]
theorem isSmlFormula_and (φ ψ : Formula P A) :
    (φ.and ψ).IsSmlFormula ↔ φ.IsSmlFormula ∧ ψ.IsSmlFormula := Iff.rfl

@[simp, grind =]
theorem isSmlFormula_box (a : A) (φ : Formula P A) : (box a φ).IsSmlFormula ↔ φ.IsSmlFormula :=
  Iff.rfl

@[simp]
theorem isSmlFormula_rmlBox (φ : Formula P A) : ¬ φ.rmlBox.IsSmlFormula := not_false

@[simp, grind =]
theorem isSmlFormula_smlBox (φ : Formula P A) : φ.smlBox.IsSmlFormula ↔ φ.IsSmlFormula := Iff.rfl

@[simp]
theorem isSmlFormula_originBox (φ : Formula P A) : ¬ φ.originBox.IsSmlFormula := not_false

@[simp, grind =]
theorem isSmlFormula_or (φ ψ : Formula P A) :
    (φ.or ψ).IsSmlFormula ↔ φ.IsSmlFormula ∧ ψ.IsSmlFormula := Iff.rfl

@[simp, grind =]
theorem isSmlFormula_imp (φ ψ : Formula P A) :
    (φ.imp ψ).IsSmlFormula ↔ φ.IsSmlFormula ∧ ψ.IsSmlFormula := Iff.rfl

@[simp, grind =]
theorem isSmlFormula_iff (φ ψ : Formula P A) :
    (φ.iff ψ).IsSmlFormula ↔ φ.IsSmlFormula ∧ ψ.IsSmlFormula := by
  simp only [iff_def, isSmlFormula_and, isSmlFormula_imp]
  tauto

@[simp]
theorem isSmlFormula_topOf (p : P) : (topOf p : Formula P A).IsSmlFormula := by
  simp [topOf_def]

@[simp]
theorem isSmlFormula_botOf (p : P) : (botOf p : Formula P A).IsSmlFormula := by
  simp [botOf_def]

@[simp]
theorem isSmlFormula_top [Nonempty P] : (top : Formula P A).IsSmlFormula := by
  simp [top_def]

@[simp]
theorem isSmlFormula_bot [Nonempty P] : (bot : Formula P A).IsSmlFormula := by
  simp [bot_def]

@[simp, grind =]
theorem isSmlFormula_dia (a : A) (φ : Formula P A) : (dia a φ).IsSmlFormula ↔ φ.IsSmlFormula :=
  Iff.rfl

@[simp, grind =]
theorem isSmlFormula_smlDia (φ : Formula P A) : φ.smlDia.IsSmlFormula ↔ φ.IsSmlFormula := Iff.rfl

@[simp, grind =]
theorem isSmlFormula_conjList [Nonempty P] (l : List (Formula P A)) :
    (conjList l).IsSmlFormula ↔ ∀ φ ∈ l, φ.IsSmlFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isSmlFormula_disjList [Nonempty P] (l : List (Formula P A)) :
    (disjList l).IsSmlFormula ↔ ∀ φ ∈ l, φ.IsSmlFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isSmlFormula_cover [Nonempty P] (a : A) (Φ : List (Formula P A)) :
    (cover a Φ).IsSmlFormula ↔ ∀ φ ∈ Φ, φ.IsSmlFormula := by
  simp only [cover_def, isSmlFormula_and, isSmlFormula_conjList, isSmlFormula_box,
    isSmlFormula_disjList, List.mem_map]
  constructor
  · rintro ⟨_, h⟩ φ hφ
    exact h φ hφ
  · intro h
    refine ⟨?_, h⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

/-- The origin modal logic fragment $\mathcal{L}^{\Box\circ}$: formulas using epistemic boxes
$\Box_a$ and the origin modality $[\circ]$. -/
@[expose] def IsOmlFormula : Formula P A → Prop
  | .atom _ => True
  | .neg φ => φ.IsOmlFormula
  | .and φ ψ => φ.IsOmlFormula ∧ ψ.IsOmlFormula
  | .box _ φ => φ.IsOmlFormula
  | .rmlBox _ => False
  | .smlBox _ => False
  | .originBox φ => φ.IsOmlFormula

theorem isOmlFormula_def (φ : Formula P A) :
    φ.IsOmlFormula = match φ with
      | .atom _ => True
      | .neg ψ => ψ.IsOmlFormula
      | .and ψ χ => ψ.IsOmlFormula ∧ χ.IsOmlFormula
      | .box _ ψ => ψ.IsOmlFormula
      | .rmlBox _ => False
      | .smlBox _ => False
      | .originBox ψ => ψ.IsOmlFormula := by
  cases φ <;> rfl

@[simp]
theorem isOmlFormula_atom (p : P) : (atom p : Formula P A).IsOmlFormula := trivial

@[simp, grind =]
theorem isOmlFormula_neg (φ : Formula P A) : φ.neg.IsOmlFormula ↔ φ.IsOmlFormula := Iff.rfl

@[simp, grind =]
theorem isOmlFormula_and (φ ψ : Formula P A) :
    (φ.and ψ).IsOmlFormula ↔ φ.IsOmlFormula ∧ ψ.IsOmlFormula := Iff.rfl

@[simp, grind =]
theorem isOmlFormula_box (a : A) (φ : Formula P A) : (box a φ).IsOmlFormula ↔ φ.IsOmlFormula :=
  Iff.rfl

@[simp]
theorem isOmlFormula_rmlBox (φ : Formula P A) : ¬ φ.rmlBox.IsOmlFormula := not_false

@[simp]
theorem isOmlFormula_smlBox (φ : Formula P A) : ¬ φ.smlBox.IsOmlFormula := not_false

@[simp, grind =]
theorem isOmlFormula_originBox (φ : Formula P A) : φ.originBox.IsOmlFormula ↔ φ.IsOmlFormula :=
  Iff.rfl

@[simp, grind =]
theorem isOmlFormula_or (φ ψ : Formula P A) :
    (φ.or ψ).IsOmlFormula ↔ φ.IsOmlFormula ∧ ψ.IsOmlFormula := Iff.rfl

@[simp, grind =]
theorem isOmlFormula_imp (φ ψ : Formula P A) :
    (φ.imp ψ).IsOmlFormula ↔ φ.IsOmlFormula ∧ ψ.IsOmlFormula := Iff.rfl

@[simp, grind =]
theorem isOmlFormula_iff (φ ψ : Formula P A) :
    (φ.iff ψ).IsOmlFormula ↔ φ.IsOmlFormula ∧ ψ.IsOmlFormula := by
  simp only [iff_def, isOmlFormula_and, isOmlFormula_imp]
  tauto

@[simp]
theorem isOmlFormula_topOf (p : P) : (topOf p : Formula P A).IsOmlFormula := by
  simp [topOf_def]

@[simp]
theorem isOmlFormula_botOf (p : P) : (botOf p : Formula P A).IsOmlFormula := by
  simp [botOf_def]

@[simp]
theorem isOmlFormula_top [Nonempty P] : (top : Formula P A).IsOmlFormula := by
  simp [top_def]

@[simp]
theorem isOmlFormula_bot [Nonempty P] : (bot : Formula P A).IsOmlFormula := by
  simp [bot_def]

@[simp, grind =]
theorem isOmlFormula_dia (a : A) (φ : Formula P A) : (dia a φ).IsOmlFormula ↔ φ.IsOmlFormula :=
  Iff.rfl

@[simp, grind =]
theorem isOmlFormula_conjList [Nonempty P] (l : List (Formula P A)) :
    (conjList l).IsOmlFormula ↔ ∀ φ ∈ l, φ.IsOmlFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isOmlFormula_disjList [Nonempty P] (l : List (Formula P A)) :
    (disjList l).IsOmlFormula ↔ ∀ φ ∈ l, φ.IsOmlFormula := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem isOmlFormula_cover [Nonempty P] (a : A) (Φ : List (Formula P A)) :
    (cover a Φ).IsOmlFormula ↔ ∀ φ ∈ Φ, φ.IsOmlFormula := by
  simp only [cover_def, isOmlFormula_and, isOmlFormula_conjList, isOmlFormula_box,
    isOmlFormula_disjList, List.mem_map]
  constructor
  · rintro ⟨_, h⟩ φ hφ
    exact h φ hφ
  · intro h
    refine ⟨?_, h⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

/-- The negative (ignorance) fragment $\mathcal{L}^\Box_-$ generated by literals, disjunction,
conjunction, and epistemic diamonds $\Diamond_a$. -/
inductive IsNegFormula : Formula P A → Prop where
  /-- Positive literal $p$. -/
  | atom (p : P) : IsNegFormula (atom p)
  /-- Negative literal $\neg p$. -/
  | negAtom (p : P) : IsNegFormula (atom p).neg
  /-- Disjunction $\varphi \vee \psi$. -/
  | or {φ ψ : Formula P A} : IsNegFormula φ → IsNegFormula ψ → IsNegFormula (φ.or ψ)
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and {φ ψ : Formula P A} : IsNegFormula φ → IsNegFormula ψ → IsNegFormula (φ.and ψ)
  /-- Epistemic diamond $\Diamond_a \varphi$. -/
  | dia (a : A) {φ : Formula P A} : IsNegFormula φ → IsNegFormula (dia a φ)

/-- Every propositional formula belongs to the basic modal fragment $\mathcal{L}^\Box$. -/
theorem IsPropFormula.isBasicModal {φ : Formula P A} (h : φ.IsPropFormula) : φ.IsBasicModal := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | box _ _ _ => exact False.elim h
  | rmlBox _ _ => exact False.elim h
  | smlBox _ _ => exact False.elim h
  | originBox _ _ => exact False.elim h

/-- Every basic modal formula belongs to the refinement fragment
$\mathcal{L}^{\Box\leftleftarrows}$. -/
theorem IsBasicModal.isRmlFormula {φ : Formula P A} (h : φ.IsBasicModal) : φ.IsRmlFormula := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | box _ _ ih => exact ih h
  | rmlBox _ _ => exact False.elim h
  | smlBox _ _ => exact False.elim h
  | originBox _ _ => exact False.elim h

/-- Every basic modal formula belongs to the simulation fragment
$\mathcal{L}^{\Box\rightrightarrows}$. -/
theorem IsBasicModal.isSmlFormula {φ : Formula P A} (h : φ.IsBasicModal) : φ.IsSmlFormula := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | box _ _ ih => exact ih h
  | rmlBox _ _ => exact False.elim h
  | smlBox _ _ => exact False.elim h
  | originBox _ _ => exact False.elim h

/-- Every basic modal formula belongs to the origin fragment $\mathcal{L}^{\Box\circ}$. -/
theorem IsBasicModal.isOmlFormula {φ : Formula P A} (h : φ.IsBasicModal) : φ.IsOmlFormula := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | box _ _ ih => exact ih h
  | rmlBox _ _ => exact False.elim h
  | smlBox _ _ => exact False.elim h
  | originBox _ _ => exact False.elim h

/-- Every formula in the negative fragment $\mathcal{L}^\Box_-$ belongs to the basic modal
fragment $\mathcal{L}^\Box$. -/
theorem IsNegFormula.isBasicModal {φ : Formula P A} (h : φ.IsNegFormula) : φ.IsBasicModal := by
  induction h with
  | atom _ => simp
  | negAtom _ => simp
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | dia _ _ ih => exact ih

end Fragments

section ModalDepth

variable {P A : Type u}

/-- The epistemic modal depth ($\Box$-depth) $d(\varphi)$ of a formula, counting only nesting of
epistemic modalities $\Box_a$. -/
@[expose] def modalDepth : Formula P A → ℕ
  | .atom _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .box _ φ => φ.modalDepth + 1
  | .rmlBox φ => φ.modalDepth
  | .smlBox φ => φ.modalDepth
  | .originBox φ => φ.modalDepth

theorem modalDepth_def (φ : Formula P A) :
    φ.modalDepth = match φ with
      | .atom _ => 0
      | .neg ψ => ψ.modalDepth
      | .and ψ χ => max ψ.modalDepth χ.modalDepth
      | .box _ ψ => ψ.modalDepth + 1
      | .rmlBox ψ => ψ.modalDepth
      | .smlBox ψ => ψ.modalDepth
      | .originBox ψ => ψ.modalDepth := by
  cases φ <;> rfl

@[simp, grind =]
theorem modalDepth_atom (p : P) : (atom p : Formula P A).modalDepth = 0 := rfl

@[simp, grind =]
theorem modalDepth_neg (φ : Formula P A) : φ.neg.modalDepth = φ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_and (φ ψ : Formula P A) :
    (φ.and ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_box (a : A) (φ : Formula P A) :
    (box a φ).modalDepth = φ.modalDepth + 1 := rfl

@[simp, grind =]
theorem modalDepth_rmlBox (φ : Formula P A) : φ.rmlBox.modalDepth = φ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_smlBox (φ : Formula P A) : φ.smlBox.modalDepth = φ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_originBox (φ : Formula P A) : φ.originBox.modalDepth = φ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_or (φ ψ : Formula P A) :
    (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_imp (φ ψ : Formula P A) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_iff (φ ψ : Formula P A) :
    (φ.iff ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by
  simp only [iff_def, modalDepth_and, modalDepth_imp]
  omega

@[simp, grind =]
theorem modalDepth_topOf (p : P) : (topOf p : Formula P A).modalDepth = 0 := rfl

@[simp, grind =]
theorem modalDepth_botOf (p : P) : (botOf p : Formula P A).modalDepth = 0 := rfl

@[simp, grind =]
theorem modalDepth_top [Nonempty P] : (top : Formula P A).modalDepth = 0 := rfl

@[simp, grind =]
theorem modalDepth_bot [Nonempty P] : (bot : Formula P A).modalDepth = 0 := rfl

@[simp, grind =]
theorem modalDepth_dia (a : A) (φ : Formula P A) :
    (dia a φ).modalDepth = φ.modalDepth + 1 := rfl

@[simp, grind =]
theorem modalDepth_rmlDia (φ : Formula P A) : φ.rmlDia.modalDepth = φ.modalDepth := rfl

@[simp, grind =]
theorem modalDepth_smlDia (φ : Formula P A) : φ.smlDia.modalDepth = φ.modalDepth := rfl

/-- The modal depth of a finite conjunction is bounded by any common upper bound on its
conjuncts. -/
theorem modalDepth_conjList_le [Nonempty P] {l : List (Formula P A)} {n : ℕ}
    (h : ∀ φ ∈ l, φ.modalDepth ≤ n) : (conjList l).modalDepth ≤ n := by
  induction l with
  | nil => simp
  | cons φ rest ih =>
    simp only [conjList_cons, modalDepth_and, Nat.max_le]
    exact ⟨h φ (by simp), ih (fun ψ hψ ↦ h ψ (by simp [hψ]))⟩

/-- The modal depth of a finite disjunction is bounded by any common upper bound on its
disjuncts. -/
theorem modalDepth_disjList_le [Nonempty P] {l : List (Formula P A)} {n : ℕ}
    (h : ∀ φ ∈ l, φ.modalDepth ≤ n) : (disjList l).modalDepth ≤ n := by
  induction l with
  | nil => simp
  | cons φ rest ih =>
    simp only [disjList_cons, modalDepth_or, Nat.max_le]
    exact ⟨h φ (by simp), ih (fun ψ hψ ↦ h ψ (by simp [hψ]))⟩

/-- Every propositional formula has modal depth `0`. -/
theorem modalDepth_eq_zero_of_isPropFormula {φ : Formula P A} (h : φ.IsPropFormula) :
    φ.modalDepth = 0 := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]
  | box _ _ _ => exact False.elim h
  | rmlBox _ _ => exact False.elim h
  | smlBox _ _ => exact False.elim h
  | originBox _ _ => exact False.elim h

/-- A basic modal formula of modal depth `0` belongs to the propositional fragment
$\mathcal{L}_0$. -/
theorem isPropFormula_of_isBasicModal_of_modalDepth_eq_zero {φ : Formula P A}
    (hbm : φ.IsBasicModal) (hd : φ.modalDepth = 0) : φ.IsPropFormula := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih hbm hd
  | and _ _ ih₁ ih₂ =>
    simp only [modalDepth_and, Nat.max_eq_zero_iff] at hd
    exact ⟨ih₁ hbm.1 hd.1, ih₂ hbm.2 hd.2⟩
  | box _ _ _ => simp at hd
  | rmlBox _ _ => exact False.elim hbm
  | smlBox _ _ => exact False.elim hbm
  | originBox _ _ => exact False.elim hbm

end ModalDepth

section Substitution

variable {P A : Type u}

/-- Uniform substitution $\varphi[\chi / p]$ replacing every occurrence of atom `p` in $\varphi$
with $\chi$. Takes the target formula $\varphi$ first to support dot notation `φ.substAtom p χ`. -/
@[expose] noncomputable def substAtom : Formula P A → P → Formula P A → Formula P A
  | .atom q, p, χ => by
      classical
      exact if q = p then χ else .atom q
  | .neg φ, p, χ => (φ.substAtom p χ).neg
  | .and φ ψ, p, χ => (φ.substAtom p χ).and (ψ.substAtom p χ)
  | .box a φ, p, χ => .box a (φ.substAtom p χ)
  | .rmlBox φ, p, χ => (φ.substAtom p χ).rmlBox
  | .smlBox φ, p, χ => (φ.substAtom p χ).smlBox
  | .originBox φ, p, χ => (φ.substAtom p χ).originBox

theorem substAtom_def (φ : Formula P A) (p : P) (χ : Formula P A) :
    φ.substAtom p χ = match φ with
      | .atom q => by
          classical
          exact if q = p then χ else .atom q
      | .neg ψ => (ψ.substAtom p χ).neg
      | .and ψ θ => (ψ.substAtom p χ).and (θ.substAtom p χ)
      | .box a ψ => .box a (ψ.substAtom p χ)
      | .rmlBox ψ => (ψ.substAtom p χ).rmlBox
      | .smlBox ψ => (ψ.substAtom p χ).smlBox
      | .originBox ψ => (ψ.substAtom p χ).originBox := by
  cases φ <;> rfl

@[simp, grind =]
theorem substAtom_atom_self (p : P) (χ : Formula P A) :
    (atom p).substAtom p χ = χ := by
  simp [substAtom_def]

@[simp, grind =]
theorem substAtom_atom_of_ne {p q : P} (h : q ≠ p) (χ : Formula P A) :
    (atom q).substAtom p χ = atom q := by
  simp [substAtom_def, h]

@[simp, grind =]
theorem substAtom_neg (φ : Formula P A) (p : P) (χ : Formula P A) :
    φ.neg.substAtom p χ = (φ.substAtom p χ).neg := rfl

@[simp, grind =]
theorem substAtom_and (φ ψ : Formula P A) (p : P) (χ : Formula P A) :
    (φ.and ψ).substAtom p χ = (φ.substAtom p χ).and (ψ.substAtom p χ) := rfl

@[simp, grind =]
theorem substAtom_box (a : A) (φ : Formula P A) (p : P) (χ : Formula P A) :
    (box a φ).substAtom p χ = box a (φ.substAtom p χ) := rfl

@[simp, grind =]
theorem substAtom_rmlBox (φ : Formula P A) (p : P) (χ : Formula P A) :
    φ.rmlBox.substAtom p χ = (φ.substAtom p χ).rmlBox := rfl

@[simp, grind =]
theorem substAtom_smlBox (φ : Formula P A) (p : P) (χ : Formula P A) :
    φ.smlBox.substAtom p χ = (φ.substAtom p χ).smlBox := rfl

@[simp, grind =]
theorem substAtom_originBox (φ : Formula P A) (p : P) (χ : Formula P A) :
    φ.originBox.substAtom p χ = (φ.substAtom p χ).originBox := rfl

@[simp, grind =]
theorem substAtom_or (φ ψ : Formula P A) (p : P) (χ : Formula P A) :
    (φ.or ψ).substAtom p χ = (φ.substAtom p χ).or (ψ.substAtom p χ) := rfl

@[simp, grind =]
theorem substAtom_imp (φ ψ : Formula P A) (p : P) (χ : Formula P A) :
    (φ.imp ψ).substAtom p χ = (φ.substAtom p χ).imp (ψ.substAtom p χ) := rfl

@[simp, grind =]
theorem substAtom_iff (φ ψ : Formula P A) (p : P) (χ : Formula P A) :
    (φ.iff ψ).substAtom p χ = (φ.substAtom p χ).iff (ψ.substAtom p χ) := rfl

@[simp, grind =]
theorem substAtom_dia (a : A) (φ : Formula P A) (p : P) (χ : Formula P A) :
    (dia a φ).substAtom p χ = dia a (φ.substAtom p χ) := rfl

@[simp, grind =]
theorem substAtom_rmlDia (φ : Formula P A) (p : P) (χ : Formula P A) :
    φ.rmlDia.substAtom p χ = (φ.substAtom p χ).rmlDia := rfl

@[simp, grind =]
theorem substAtom_smlDia (φ : Formula P A) (p : P) (χ : Formula P A) :
    φ.smlDia.substAtom p χ = (φ.substAtom p χ).smlDia := rfl

/-- Atomic substitution preserves the propositional fragment $\mathcal{L}_0$. -/
theorem IsPropFormula.substAtom {p : P} {χ φ : Formula P A}
    (hφ : φ.IsPropFormula) (hχ : χ.IsPropFormula) : (φ.substAtom p χ).IsPropFormula := by
  induction φ with
  | atom q =>
    classical
    by_cases hq : q = p
    · subst hq; simpa
    · simp [hq]
  | neg _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | box _ _ _ => exact False.elim hφ
  | rmlBox _ _ => exact False.elim hφ
  | smlBox _ _ => exact False.elim hφ
  | originBox _ _ => exact False.elim hφ

/-- Atomic substitution preserves the basic modal fragment $\mathcal{L}^\Box$. -/
theorem IsBasicModal.substAtom {p : P} {χ φ : Formula P A}
    (hφ : φ.IsBasicModal) (hχ : χ.IsBasicModal) : (φ.substAtom p χ).IsBasicModal := by
  induction φ with
  | atom q =>
    classical
    by_cases hq : q = p
    · subst hq; simpa
    · simp [hq]
  | neg _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | box _ _ ih => exact ih hφ
  | rmlBox _ _ => exact False.elim hφ
  | smlBox _ _ => exact False.elim hφ
  | originBox _ _ => exact False.elim hφ

/-- Atomic substitution preserves the refinement fragment $\mathcal{L}^{\Box\leftleftarrows}$. -/
theorem IsRmlFormula.substAtom {p : P} {χ φ : Formula P A}
    (hφ : φ.IsRmlFormula) (hχ : χ.IsRmlFormula) : (φ.substAtom p χ).IsRmlFormula := by
  induction φ with
  | atom q =>
    classical
    by_cases hq : q = p
    · subst hq; simpa
    · simp [hq]
  | neg _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | box _ _ ih => exact ih hφ
  | rmlBox _ ih => exact ih hφ
  | smlBox _ _ => exact False.elim hφ
  | originBox _ _ => exact False.elim hφ

/-- Atomic substitution preserves the simulation fragment $\mathcal{L}^{\Box\rightrightarrows}$. -/
theorem IsSmlFormula.substAtom {p : P} {χ φ : Formula P A}
    (hφ : φ.IsSmlFormula) (hχ : χ.IsSmlFormula) : (φ.substAtom p χ).IsSmlFormula := by
  induction φ with
  | atom q =>
    classical
    by_cases hq : q = p
    · subst hq; simpa
    · simp [hq]
  | neg _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | box _ _ ih => exact ih hφ
  | rmlBox _ _ => exact False.elim hφ
  | smlBox _ ih => exact ih hφ
  | originBox _ _ => exact False.elim hφ

/-- Atomic substitution preserves the origin fragment $\mathcal{L}^{\Box\circ}$. -/
theorem IsOmlFormula.substAtom {p : P} {χ φ : Formula P A}
    (hφ : φ.IsOmlFormula) (hχ : χ.IsOmlFormula) : (φ.substAtom p χ).IsOmlFormula := by
  induction φ with
  | atom q =>
    classical
    by_cases hq : q = p
    · subst hq; simpa
    · simp [hq]
  | neg _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | box _ _ ih => exact ih hφ
  | rmlBox _ _ => exact False.elim hφ
  | smlBox _ _ => exact False.elim hφ
  | originBox _ ih => exact ih hφ

end Substitution

section Tautologies

variable {P A : Type u}

/-- Boolean evaluation of a formula treating all non-Boolean subformulas (atoms and modal
subformulas) as independent propositional atoms via `v`. -/
@[expose] def propEval (v : Formula P A → Bool) : Formula P A → Bool
  | .neg φ => !(φ.propEval v)
  | .and φ ψ => φ.propEval v && ψ.propEval v
  | φ => v φ

theorem propEval_def (v : Formula P A → Bool) (φ : Formula P A) :
    φ.propEval v = match φ with
      | .neg ψ => !(ψ.propEval v)
      | .and ψ χ => ψ.propEval v && χ.propEval v
      | ψ => v ψ := by
  cases φ <;> rfl

@[simp, grind =]
theorem propEval_atom (v : Formula P A → Bool) (p : P) :
    (atom p).propEval v = v (atom p) := rfl

@[simp, grind =]
theorem propEval_neg (v : Formula P A → Bool) (φ : Formula P A) :
    φ.neg.propEval v = !(φ.propEval v) := rfl

@[simp, grind =]
theorem propEval_and (v : Formula P A → Bool) (φ ψ : Formula P A) :
    (φ.and ψ).propEval v = (φ.propEval v && ψ.propEval v) := rfl

@[simp, grind =]
theorem propEval_box (v : Formula P A → Bool) (a : A) (φ : Formula P A) :
    (box a φ).propEval v = v (box a φ) := rfl

@[simp, grind =]
theorem propEval_rmlBox (v : Formula P A → Bool) (φ : Formula P A) :
    φ.rmlBox.propEval v = v φ.rmlBox := rfl

@[simp, grind =]
theorem propEval_smlBox (v : Formula P A → Bool) (φ : Formula P A) :
    φ.smlBox.propEval v = v φ.smlBox := rfl

@[simp, grind =]
theorem propEval_originBox (v : Formula P A → Bool) (φ : Formula P A) :
    φ.originBox.propEval v = v φ.originBox := rfl

@[simp, grind =]
theorem propEval_or (v : Formula P A → Bool) (φ ψ : Formula P A) :
    (φ.or ψ).propEval v = (φ.propEval v || ψ.propEval v) := by
  simp only [or_def, propEval_neg, propEval_and]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

@[simp, grind =]
theorem propEval_imp (v : Formula P A → Bool) (φ ψ : Formula P A) :
    (φ.imp ψ).propEval v = (!(φ.propEval v) || ψ.propEval v) := by
  simp only [imp_def, propEval_or, propEval_neg]

@[simp, grind =]
theorem propEval_iff (v : Formula P A → Bool) (φ ψ : Formula P A) :
    (φ.iff ψ).propEval v = (φ.propEval v == ψ.propEval v) := by
  simp only [iff_def, propEval_and, propEval_imp]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

@[simp, grind =]
theorem propEval_topOf (v : Formula P A → Bool) (p : P) :
    (topOf p : Formula P A).propEval v = true := by
  simp only [topOf_def, propEval_or, propEval_neg, propEval_atom]
  cases v (atom p) <;> rfl

@[simp, grind =]
theorem propEval_botOf (v : Formula P A → Bool) (p : P) :
    (botOf p : Formula P A).propEval v = false := by
  simp [botOf_def]

@[simp, grind =]
theorem propEval_top [Nonempty P] (v : Formula P A → Bool) :
    (top : Formula P A).propEval v = true := by
  simp [top_def]

@[simp, grind =]
theorem propEval_bot [Nonempty P] (v : Formula P A → Bool) :
    (bot : Formula P A).propEval v = false := by
  simp [bot_def]

@[simp, grind =]
theorem propEval_conjList [Nonempty P] (v : Formula P A → Bool) (l : List (Formula P A)) :
    (conjList l).propEval v = l.all (fun φ ↦ φ.propEval v) := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

@[simp, grind =]
theorem propEval_disjList [Nonempty P] (v : Formula P A → Bool) (l : List (Formula P A)) :
    (disjList l).propEval v = l.any (fun φ ↦ φ.propEval v) := by
  induction l with
  | nil => simp
  | cons φ rest ih => simp [ih]

/-- A formula is a substitution instance of a classical propositional tautology if it evaluates to
`true` under every Boolean assignment to its atomic and modal subformulas. -/
@[expose] def IsPropTautology (φ : Formula P A) : Prop :=
  ∀ v : Formula P A → Bool, φ.propEval v = true

theorem isPropTautology_def (φ : Formula P A) :
    φ.IsPropTautology = (∀ v : Formula P A → Bool, φ.propEval v = true) := rfl

/-- On propositional formulas, `propEval` depends only on the Boolean values assigned to atoms. -/
theorem propEval_eq_of_isPropFormula {φ : Formula P A} (hφ : φ.IsPropFormula)
    {v₁ v₂ : Formula P A → Bool} (hv : ∀ p : P, v₁ (.atom p) = v₂ (.atom p)) :
    φ.propEval v₁ = φ.propEval v₂ := by
  induction φ with
  | atom p => exact hv p
  | neg _ ih => simp [ih hφ]
  | and _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | box _ _ _ => exact False.elim hφ
  | rmlBox _ _ => exact False.elim hφ
  | smlBox _ _ => exact False.elim hφ
  | originBox _ _ => exact False.elim hφ

/-- A propositional formula is a tautology if and only if it evaluates to `true` under every
Boolean valuation on the atom type `P`. -/
theorem isPropTautology_iff_of_isPropFormula {φ : Formula P A} (hφ : φ.IsPropFormula) :
    φ.IsPropTautology ↔
      ∀ w : P → Bool, φ.propEval (fun ψ ↦ match ψ with | .atom p => w p | _ => false) = true := by
  constructor
  · intro h w
    exact h _
  · intro h v
    have heq := propEval_eq_of_isPropFormula hφ (v₁ := v)
      (v₂ := fun ψ ↦ match ψ with | .atom p => v (.atom p) | _ => false) (fun _ ↦ rfl)
    rw [heq]
    exact h (fun p ↦ v (.atom p))

end Tautologies

end Formula

end Papers.arxiv_2511_22390
