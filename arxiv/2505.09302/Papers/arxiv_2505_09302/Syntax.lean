module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Castiglioni, Rodolfo C.
   Ertola-Biraben, "Rough sets semantics for the three-valued extension of first-order Priest's
   da Costa logic", arXiv:2505.09302v2, https://arxiv.org/abs/2505.09302. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.PNat.Notation
public import Mathlib.Data.Fintype.EquivFin


/-!
# First-Order Syntax of $\mathbf{ID}_3$ and $\mathbf{I}\Box_3$

First-order syntax over positive-arity relation symbols `Rel : ℕ+ → Type*` (with
`[Nonempty (Σ n, Rel n)]`) and variable type `Var` (instantiated by `ℕ` in $\mathbf{ID}_3$ and
$\mathbf{I}\Box_3$, and by extended Henkin witness types in completeness proofs):

1. `Formula Rel Var`: formulas of $\mathbf{ID}_3$ built from `bot`, `rel n r args`, `and`, `or`,
   `neg`, `dualNeg` ($D$), `all`, and `ex`, together with derived `top`, `imp`
   ($\alpha \to \beta := \neg(\alpha \land \neg\beta) \land (D\alpha \lor \beta)$), and `biimp`,
   size, free variables `freeVars`, all variables `allVars`, capture-avoiding variable
   renaming/substitution `subst`, variable mapping `mapVars`, subformula occurrence replacement
   (for Proposition 1(iii)), and iterated modality strings (`iterDualNeg`, `iterNeg`).
2. `ModalFormula Rel Var`: formulas of $\mathbf{I}\Box_3$ replacing `dualNeg` with `box` ($\Box$),
   together with derived `top`, `imp`, `biimp`, `freeVars`, `allVars`, `subst`, and occurrence
   replacement.
3. Syntactic translations `Formula.toModal` ($()^t$, replacing $D$ by $\neg\Box$) and
   `ModalFormula.toFormula` ($()^s$, replacing $\Box$ by $\neg D$).

## Main declarations

- `Papers.arxiv_2505_09302.Formula`, `Formula.top`, `Formula.imp`, `Formula.biimp`,
  `Formula.freeVars`, `Formula.allVars`, `Formula.IsClosed`, `Formula.subst`, `Formula.mapVars`,
  `Formula.ReplaceSpec`.
- `Papers.arxiv_2505_09302.ModalFormula`, `ModalFormula.top`, `ModalFormula.imp`,
  `ModalFormula.biimp`, `ModalFormula.freeVars`, `ModalFormula.allVars`, `ModalFormula.subst`,
  `ModalFormula.ReplaceSpec`.
- `Papers.arxiv_2505_09302.Formula.toModal`, `Papers.arxiv_2505_09302.ModalFormula.toFormula`.

## Source correspondence

- `Rough_sets_semantics_for_a_three-valued_logic.tex`
  (`arXiv:2505.09302v2`):
  - Section 1 (lines 74–77): language of $\mathbf{ID}_3$ over denumerable variables `ℕ` and
    nonempty positive-arity relation letters `Rel : ℕ+ → Type*`.
  - Section 2 (lines 329–340): defined conditional `Formula.imp`, biconditional `Formula.biimp`, and
    subformula occurrence substitution `Formula.ReplaceSpec`.
  - Section 2.1 (lines 357–393): modal language `ModalFormula`, `ModalFormula.imp`,
    `ModalFormula.biimp`, and `ModalFormula.ReplaceSpec`.
  - Section 2.2 (lines 555–563): translations `Formula.toModal` and `ModalFormula.toFormula`.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

/-! ### Fresh variable selection over infinite decidable variable types -/

section FreshVar

/-- Choose a fresh variable not belonging to a finite set `s : Finset Var` whenever `Var` is
infinite. -/
@[expose]
noncomputable def freshVar {Var : Type v} [Infinite Var] (s : Finset Var) : Var :=
  (Infinite.exists_notMem_finset s).choose

/-- The variable returned by `freshVar s` does not belong to `s`. -/
theorem freshVar_notMem {Var : Type v} [Infinite Var] (s : Finset Var) :
    freshVar s ∉ s :=
  (Infinite.exists_notMem_finset s).choose_spec

/-- Variant of `Function.update` for variable environments or assignments, denoted `e^{u/x}` in the
paper (`Section 3.2`, line 689 and `Section 4`, line 774). -/
@[expose]
def varVariant {Var : Type*} {U : Type*} [DecidableEq Var] (e : Var → U) (x : Var) (u : U) :
    Var → U :=
  Function.update e x u

/-- Definitional formula for `varVariant`. -/
theorem varVariant_def {Var : Type*} {U : Type*} [DecidableEq Var] (e : Var → U) (x : Var)
    (u : U) : varVariant e x u = Function.update e x u :=
  rfl

/-- Evaluation of `varVariant e x u` at the updated variable `x`. -/
@[simp, grind =]
theorem varVariant_self {Var : Type*} {U : Type*} [DecidableEq Var] (e : Var → U) (x : Var)
    (u : U) : varVariant e x u x = u := by
  simp [varVariant]

/-- Evaluation of `varVariant e x u` at a distinct variable `y ≠ x`. -/
@[simp, grind =]
theorem varVariant_of_ne {Var : Type*} {U : Type*} [DecidableEq Var] (e : Var → U) {x y : Var}
    (u : U) (h : y ≠ x) : varVariant e x u y = e y := by
  simp [varVariant, h]

end FreshVar

/-! ### First-order syntax of `ID_3` -/

/-- First-order formulas of $\mathbf{ID}_3$ over positive-arity relation letters `Rel : ℕ+ → Type u`
and variable carrier `Var : Type v`, generated by `⊥`, atomic formulas `R(x₁,…,xₙ)`, `∧`, `∨`,
`¬`, `D`, `∀`, and `∃`. -/
inductive Formula (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v) where
  /-- Syntactic falsum constant `⊥`. -/
  | bot : Formula Rel Var
  /-- Positive-arity atomic relation formula `R(x₁, …, xₙ)`. -/
  | rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) : Formula Rel Var
  /-- Conjunction `α ∧ β`. -/
  | and (α β : Formula Rel Var) : Formula Rel Var
  /-- Disjunction `α ∨ β`. -/
  | or (α β : Formula Rel Var) : Formula Rel Var
  /-- Intuitionistic negation `¬α`. -/
  | neg (α : Formula Rel Var) : Formula Rel Var
  /-- Dual intuitionistic negation `Dα`. -/
  | dualNeg (α : Formula Rel Var) : Formula Rel Var
  /-- Universal quantification `∀ x α`. -/
  | all (x : Var) (α : Formula Rel Var) : Formula Rel Var
  /-- Existential quantification `∃ x α`. -/
  | ex (x : Var) (α : Formula Rel Var) : Formula Rel Var

namespace Formula

section Core
variable {Rel : ℕ+ → Type u} {Var : Type v}

instance instInhabited : Inhabited (Formula Rel Var) := ⟨.bot⟩

/-- Syntactic verum `⊤ := ¬⊥`. -/
@[expose] def top : Formula Rel Var := .neg .bot

/-- Definitional formula for `Formula.top`. -/
theorem top_def : (top : Formula Rel Var) = .neg .bot := rfl

/-- Defined intuitionistic conditional `α → β := ¬(α ∧ ¬β) ∧ (Dα ∨ β)` (Section 2, line 329). -/
@[expose] def imp (α β : Formula Rel Var) : Formula Rel Var :=
  .and (.neg (.and α (.neg β))) (.or (.dualNeg α) β)

/-- Definitional formula for `Formula.imp`. -/
theorem imp_def (α β : Formula Rel Var) :
    α.imp β = .and (.neg (.and α (.neg β))) (.or (.dualNeg α) β) :=
  rfl

/-- Defined biconditional `α ↔ β := (α → β) ∧ (β → α)` (Section 2, line 329). -/
@[expose] def biimp (α β : Formula Rel Var) : Formula Rel Var :=
  .and (α.imp β) (β.imp α)

/-- Definitional formula for `Formula.biimp`. -/
theorem biimp_def (α β : Formula Rel Var) :
    α.biimp β = .and (α.imp β) (β.imp α) :=
  rfl

/-- Structural size of a formula, invariant under variable renaming. -/
@[expose] def size : Formula Rel Var → ℕ
  | .bot => 1
  | .rel _ _ _ => 1
  | .and α β => α.size + β.size + 1
  | .or α β => α.size + β.size + 1
  | .neg α => α.size + 1
  | .dualNeg α => α.size + 1
  | .all _ α => α.size + 1
  | .ex _ α => α.size + 1

@[simp] theorem size_bot : (.bot : Formula Rel Var).size = 1 := rfl
@[simp] theorem size_rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (Formula.rel n r args).size = 1 := rfl
@[simp] theorem size_and (α β : Formula Rel Var) :
    (α.and β).size = α.size + β.size + 1 := rfl
@[simp] theorem size_or (α β : Formula Rel Var) :
    (α.or β).size = α.size + β.size + 1 := rfl
@[simp] theorem size_neg (α : Formula Rel Var) : α.neg.size = α.size + 1 := rfl
@[simp] theorem size_dualNeg (α : Formula Rel Var) : α.dualNeg.size = α.size + 1 := rfl
@[simp] theorem size_all (x : Var) (α : Formula Rel Var) :
    (Formula.all x α).size = α.size + 1 := rfl
@[simp] theorem size_ex (x : Var) (α : Formula Rel Var) :
    (Formula.ex x α).size = α.size + 1 := rfl

/-- Every formula has positive structural size. -/
theorem size_pos (φ : Formula Rel Var) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Map a function `f : Var → Var'` across all variable occurrences (free and bound). -/
@[expose] def mapVars {Var' : Type*} (f : Var → Var') : Formula Rel Var → Formula Rel Var'
  | .bot => .bot
  | .rel n r args => .rel n r (fun i ↦ f (args i))
  | .and α β => .and (α.mapVars f) (β.mapVars f)
  | .or α β => .or (α.mapVars f) (β.mapVars f)
  | .neg α => .neg (α.mapVars f)
  | .dualNeg α => .dualNeg (α.mapVars f)
  | .all x α => .all (f x) (α.mapVars f)
  | .ex x α => .ex (f x) (α.mapVars f)

@[simp] theorem mapVars_bot {Var' : Type*} (f : Var → Var') :
    (.bot : Formula Rel Var).mapVars f = .bot := rfl
@[simp] theorem mapVars_rel {Var' : Type*} (f : Var → Var') (n : ℕ+) (r : Rel n)
    (args : Fin n → Var) :
    (Formula.rel n r args).mapVars f = .rel n r (fun i ↦ f (args i)) := rfl
@[simp] theorem mapVars_and {Var' : Type*} (f : Var → Var') (α β : Formula Rel Var) :
    (α.and β).mapVars f = (α.mapVars f).and (β.mapVars f) := rfl
@[simp] theorem mapVars_or {Var' : Type*} (f : Var → Var') (α β : Formula Rel Var) :
    (α.or β).mapVars f = (α.mapVars f).or (β.mapVars f) := rfl
@[simp] theorem mapVars_neg {Var' : Type*} (f : Var → Var') (α : Formula Rel Var) :
    α.neg.mapVars f = (α.mapVars f).neg := rfl
@[simp] theorem mapVars_dualNeg {Var' : Type*} (f : Var → Var') (α : Formula Rel Var) :
    α.dualNeg.mapVars f = (α.mapVars f).dualNeg := rfl
@[simp] theorem mapVars_all {Var' : Type*} (f : Var → Var') (x : Var) (α : Formula Rel Var) :
    (Formula.all x α).mapVars f = .all (f x) (α.mapVars f) := rfl
@[simp] theorem mapVars_ex {Var' : Type*} (f : Var → Var') (x : Var) (α : Formula Rel Var) :
    (Formula.ex x α).mapVars f = .ex (f x) (α.mapVars f) := rfl

/-- `mapVars id` is the identity on formulas. -/
@[simp]
theorem mapVars_id (φ : Formula Rel Var) : φ.mapVars id = φ := by
  induction φ <;> simp [*]

/-- Functorial composition law for `Formula.mapVars`. -/
theorem mapVars_comp {Var' Var'' : Type*} (g : Var' → Var'') (f : Var → Var')
    (φ : Formula Rel Var) :
    (φ.mapVars f).mapVars g = φ.mapVars (g ∘ f) := by
  induction φ <;> simp [Function.comp_def, *]

/-- `Formula.mapVars` preserves structural size. -/
@[simp]
theorem size_mapVars {Var' : Type*} (f : Var → Var') (φ : Formula Rel Var) :
    (φ.mapVars f).size = φ.size := by
  induction φ <;> simp [size, *]

/-- Structural congruence of replacing some or all occurrences of `α` by `β` inside `δ`
(`δ^{β/α}` in Proposition 1(iii), line 338). -/
inductive ReplaceSpec (α β : Formula Rel Var) : Formula Rel Var → Formula Rel Var → Prop
  /-- Replace an occurrence of `α` at the root by `β`. -/
  | here : ReplaceSpec α β α β
  /-- Keep any formula unchanged. -/
  | refl (δ : Formula Rel Var) : ReplaceSpec α β δ δ
  /-- Descend into conjunction. -/
  | and {γ₁ γ₁' γ₂ γ₂' : Formula Rel Var} :
      ReplaceSpec α β γ₁ γ₁' → ReplaceSpec α β γ₂ γ₂' →
      ReplaceSpec α β (.and γ₁ γ₂) (.and γ₁' γ₂')
  /-- Descend into disjunction. -/
  | or {γ₁ γ₁' γ₂ γ₂' : Formula Rel Var} :
      ReplaceSpec α β γ₁ γ₁' → ReplaceSpec α β γ₂ γ₂' →
      ReplaceSpec α β (.or γ₁ γ₂) (.or γ₁' γ₂')
  /-- Descend into intuitionistic negation. -/
  | neg {γ γ' : Formula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.neg γ) (.neg γ')
  /-- Descend into dual intuitionistic negation. -/
  | dualNeg {γ γ' : Formula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.dualNeg γ) (.dualNeg γ')
  /-- Descend under universal quantification. -/
  | all (x : Var) {γ γ' : Formula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.all x γ) (.all x γ')
  /-- Descend under existential quantification. -/
  | ex (x : Var) {γ γ' : Formula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.ex x γ) (.ex x γ')

/-- Iterated dual negation `D^k φ` (for positive/negative modality chains, line 305). -/
@[expose] def iterDualNeg : ℕ → Formula Rel Var → Formula Rel Var
  | 0, φ => φ
  | k + 1, φ => .dualNeg (iterDualNeg k φ)

/-- Iterated intuitionistic negation `¬^k φ`. -/
@[expose] def iterNeg : ℕ → Formula Rel Var → Formula Rel Var
  | 0, φ => φ
  | k + 1, φ => .neg (iterNeg k φ)

@[simp] theorem iterDualNeg_zero (φ : Formula Rel Var) : iterDualNeg 0 φ = φ := rfl
@[simp] theorem iterDualNeg_succ (k : ℕ) (φ : Formula Rel Var) :
    iterDualNeg (k + 1) φ = .dualNeg (iterDualNeg k φ) := rfl

@[simp] theorem iterNeg_zero (φ : Formula Rel Var) : iterNeg 0 φ = φ := rfl
@[simp] theorem iterNeg_succ (k : ℕ) (φ : Formula Rel Var) :
    iterNeg (k + 1) φ = .neg (iterNeg k φ) := rfl

end Core

end Formula

/-- Elementary modality in $\mathbf{ID}_3$: intuitionistic negation `¬` or dual negation `D`
(for arbitrary modality strings `M` in `Section 2`, line 305). -/
inductive Modality : Type
  /-- Intuitionistic negation `¬`. -/
  | neg : Modality
  /-- Dual intuitionistic negation `D`. -/
  | dualNeg : Modality
  deriving DecidableEq, Repr

namespace Formula

section ModalityStrings
variable {Rel : ℕ+ → Type u} {Var : Type v}

/-- Apply a list `M : List Modality` of modalities from left to right to a formula `φ`. -/
@[expose] def applyModalities (M : List Modality) (φ : Formula Rel Var) : Formula Rel Var :=
  M.foldr (fun m ψ ↦ match m with | .neg => .neg ψ | .dualNeg => .dualNeg ψ) φ

@[simp] theorem applyModalities_nil (φ : Formula Rel Var) :
    applyModalities ([] : List Modality) φ = φ := rfl

@[simp] theorem applyModalities_cons_neg (M : List Modality) (φ : Formula Rel Var) :
    applyModalities (.neg :: M) φ = .neg (applyModalities M φ) := rfl

@[simp] theorem applyModalities_cons_dualNeg (M : List Modality) (φ : Formula Rel Var) :
    applyModalities (.dualNeg :: M) φ = .dualNeg (applyModalities M φ) := rfl

end ModalityStrings

section Vars
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]

/-- Finite set of all free variable occurrences in a formula. -/
@[expose] def freeVars : Formula Rel Var → Finset Var
  | .bot => ∅
  | .rel _ _ args => Finset.univ.image args
  | .and α β => α.freeVars ∪ β.freeVars
  | .or α β => α.freeVars ∪ β.freeVars
  | .neg α => α.freeVars
  | .dualNeg α => α.freeVars
  | .all x α => α.freeVars.erase x
  | .ex x α => α.freeVars.erase x

@[simp] theorem freeVars_bot : (.bot : Formula Rel Var).freeVars = ∅ := rfl
@[simp] theorem freeVars_rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (Formula.rel n r args).freeVars = Finset.univ.image args := rfl
@[simp] theorem freeVars_and (α β : Formula Rel Var) :
    (α.and β).freeVars = α.freeVars ∪ β.freeVars := rfl
@[simp] theorem freeVars_or (α β : Formula Rel Var) :
    (α.or β).freeVars = α.freeVars ∪ β.freeVars := rfl
@[simp] theorem freeVars_neg (α : Formula Rel Var) : α.neg.freeVars = α.freeVars := rfl
@[simp] theorem freeVars_dualNeg (α : Formula Rel Var) :
    α.dualNeg.freeVars = α.freeVars := rfl
@[simp] theorem freeVars_all (x : Var) (α : Formula Rel Var) :
    (Formula.all x α).freeVars = α.freeVars.erase x := rfl
@[simp] theorem freeVars_ex (x : Var) (α : Formula Rel Var) :
    (Formula.ex x α).freeVars = α.freeVars.erase x := rfl

/-- Free variables of `α.imp β` coincide with `α.freeVars ∪ β.freeVars`. -/
@[simp]
theorem freeVars_imp (α β : Formula Rel Var) :
    (α.imp β).freeVars = α.freeVars ∪ β.freeVars := by
  ext v
  simp [imp]

/-- A formula is closed (a sentence) if it has no free variables. -/
@[expose] def IsClosed (φ : Formula Rel Var) : Prop := φ.freeVars = ∅

/-- Finite set of all variables (free or bound) occurring in a formula. -/
@[expose] def allVars : Formula Rel Var → Finset Var
  | .bot => ∅
  | .rel _ _ args => Finset.univ.image args
  | .and α β => α.allVars ∪ β.allVars
  | .or α β => α.allVars ∪ β.allVars
  | .neg α => α.allVars
  | .dualNeg α => α.allVars
  | .all x α => insert x α.allVars
  | .ex x α => insert x α.allVars

@[simp] theorem allVars_bot : (.bot : Formula Rel Var).allVars = ∅ := rfl
@[simp] theorem allVars_rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (Formula.rel n r args).allVars = Finset.univ.image args := rfl
@[simp] theorem allVars_and (α β : Formula Rel Var) :
    (α.and β).allVars = α.allVars ∪ β.allVars := rfl
@[simp] theorem allVars_or (α β : Formula Rel Var) :
    (α.or β).allVars = α.allVars ∪ β.allVars := rfl
@[simp] theorem allVars_neg (α : Formula Rel Var) : α.neg.allVars = α.allVars := rfl
@[simp] theorem allVars_dualNeg (α : Formula Rel Var) :
    α.dualNeg.allVars = α.allVars := rfl
@[simp] theorem allVars_all (x : Var) (α : Formula Rel Var) :
    (Formula.all x α).allVars = insert x α.allVars := rfl
@[simp] theorem allVars_ex (x : Var) (α : Formula Rel Var) :
    (Formula.ex x α).allVars = insert x α.allVars := rfl

/-- Every free variable of a formula is in `allVars`. -/
theorem freeVars_subset_allVars (φ : Formula Rel Var) : φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | bot => exact Finset.Subset.refl _
  | rel _ _ _ => exact Finset.Subset.refl _
  | and _ _ h₁ h₂ => exact Finset.union_subset_union h₁ h₂
  | or _ _ h₁ h₂ => exact Finset.union_subset_union h₁ h₂
  | neg _ h => exact h
  | dualNeg _ h => exact h
  | all x _ h => exact (Finset.erase_subset x _).trans (h.trans (Finset.subset_insert _ _))
  | ex x _ h => exact (Finset.erase_subset x _).trans (h.trans (Finset.subset_insert _ _))

/-- Free variables of `φ.mapVars f` are bounded by `(φ.freeVars).image f`. -/
theorem freeVars_mapVars_subset {Var' : Type*} [DecidableEq Var'] (f : Var → Var')
    (φ : Formula Rel Var) :
    (φ.mapVars f).freeVars ⊆ φ.freeVars.image f := by
  induction φ with
  | bot => simp
  | rel _ _ _ => simp [Finset.image_image, Function.comp_def]
  | and _ _ h₁ h₂ =>
    simpa [Finset.image_union] using Finset.union_subset_union h₁ h₂
  | or _ _ h₁ h₂ =>
    simpa [Finset.image_union] using Finset.union_subset_union h₁ h₂
  | neg _ h => simpa using h
  | dualNeg _ h => simpa using h
  | all x α h =>
    intro v hv
    simp only [mapVars_all, freeVars_all, Finset.mem_erase, ne_eq] at hv
    have hv' := Finset.mem_image.mp (h hv.2)
    rcases hv' with ⟨u, hu, rfl⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨fun hux ↦ hv.1 (by subst hux; rfl), hu⟩,
      rfl⟩
  | ex x α h =>
    intro v hv
    simp only [mapVars_ex, freeVars_ex, Finset.mem_erase, ne_eq] at hv
    have hv' := Finset.mem_image.mp (h hv.2)
    rcases hv' with ⟨u, hu, rfl⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨fun hux ↦ hv.1 (by subst hux; rfl), hu⟩,
      rfl⟩

/-- If `f` and `g` agree on `φ.allVars`, then `φ.mapVars f = φ.mapVars g`. -/
theorem mapVars_congr_allVars {Var' : Type*} {f g : Var → Var'} {φ : Formula Rel Var}
    (h : ∀ v ∈ φ.allVars, f v = g v) : φ.mapVars f = φ.mapVars g := by
  induction φ with
  | bot => rfl
  | rel n r args =>
    simp only [mapVars_rel]
    congr 1
    funext i
    exact h _ (by simp)
  | and _ _ h₁ h₂ =>
    simp only [mapVars_and]
    rw [h₁ fun v hv ↦ h v (by simp [hv]), h₂ fun v hv ↦ h v (by simp [hv])]
  | or _ _ h₁ h₂ =>
    simp only [mapVars_or]
    rw [h₁ fun v hv ↦ h v (by simp [hv]), h₂ fun v hv ↦ h v (by simp [hv])]
  | neg _ h₁ =>
    simp only [mapVars_neg]
    rw [h₁ h]
  | dualNeg _ h₁ =>
    simp only [mapVars_dualNeg]
    rw [h₁ h]
  | all x _ h₁ =>
    simp only [mapVars_all]
    rw [h x (by simp), h₁ fun v hv ↦ h v (by simp [hv])]
  | ex x _ h₁ =>
    simp only [mapVars_ex]
    rw [h x (by simp), h₁ fun v hv ↦ h v (by simp [hv])]

/-- Capture-avoiding single-variable substitution `φ[y/x]`, renaming bound binders via `freshVar`
when necessary whenever `[Infinite Var]`. -/
@[expose] noncomputable def subst [Infinite Var] (x y : Var) : Formula Rel Var → Formula Rel Var
  | .bot => .bot
  | .rel n r args => .rel n r (fun i ↦ if args i = x then y else args i)
  | .and α β => .and (α.subst x y) (β.subst x y)
  | .or α β => .or (α.subst x y) (β.subst x y)
  | .neg α => .neg (α.subst x y)
  | .dualNeg α => .dualNeg (α.subst x y)
  | .all z α =>
    if z = x then .all z α
    else if z = y ∧ x ∈ α.freeVars then
      let w := freshVar ({x, y} ∪ α.allVars)
      .all w ((α.mapVars (varVariant id z w)).subst x y)
    else .all z (α.subst x y)
  | .ex z α =>
    if z = x then .ex z α
    else if z = y ∧ x ∈ α.freeVars then
      let w := freshVar ({x, y} ∪ α.allVars)
      .ex w ((α.mapVars (varVariant id z w)).subst x y)
    else .ex z (α.subst x y)
termination_by φ => φ.size
decreasing_by
  all_goals simp only [size, size_mapVars]; omega

/-- Substitution `φ.subst x y` preserves structural size. -/
@[simp]
theorem size_subst [Infinite Var] (x y : Var) (φ : Formula Rel Var) :
    (φ.subst x y).size = φ.size := by
  induction φ using subst.induct (Rel := Rel) x y with
  | case1 => simp [subst]
  | case2 => simp [subst, size]
  | case3 _ _ h₁ h₂ => simp [subst, size, h₁, h₂]
  | case4 _ _ h₁ h₂ => simp [subst, size, h₁, h₂]
  | case5 _ h => simp [subst, size, h]
  | case6 _ h => simp [subst, size, h]
  | case7 => simp [subst]
  | case8 z α hz hxy _ h =>
    rw [subst, ite_eq_right hz, ite_eq_left hxy, size, h, size_mapVars]
    rfl
  | case9 z α hz hxy h =>
    simp only [subst, hz, ↓reduceIte, hxy, size]
    rw [h]
  | case10 => simp [subst]
  | case11 z α hz hxy _ h =>
    rw [subst, ite_eq_right hz, ite_eq_left hxy, size, h, size_mapVars]
    rfl
  | case12 z α hz hxy h =>
    simp only [subst, hz, ↓reduceIte, hxy, size]
    rw [h]

@[simp] theorem subst_bot [Infinite Var] (x y : Var) :
    (.bot : Formula Rel Var).subst x y = .bot := by simp [subst]

@[simp] theorem subst_rel [Infinite Var] (x y : Var) (n : ℕ+) (r : Rel n)
    (args : Fin n → Var) :
    (Formula.rel n r args).subst x y = .rel n r (fun i ↦ if args i = x then y else args i) := by
  simp [subst]

@[simp] theorem subst_and [Infinite Var] (x y : Var) (α β : Formula Rel Var) :
    (α.and β).subst x y = (α.subst x y).and (β.subst x y) := by simp [subst]

@[simp] theorem subst_or [Infinite Var] (x y : Var) (α β : Formula Rel Var) :
    (α.or β).subst x y = (α.subst x y).or (β.subst x y) := by simp [subst]

@[simp] theorem subst_neg [Infinite Var] (x y : Var) (α : Formula Rel Var) :
    α.neg.subst x y = (α.subst x y).neg := by simp [subst]

@[simp] theorem subst_dualNeg [Infinite Var] (x y : Var) (α : Formula Rel Var) :
    α.dualNeg.subst x y = (α.subst x y).dualNeg := by simp [subst]

theorem subst_all [Infinite Var] (x y z : Var) (α : Formula Rel Var) :
    (Formula.all z α).subst x y =
      if z = x then .all z α
      else if z = y ∧ x ∈ α.freeVars then
        let w := freshVar ({x, y} ∪ α.allVars)
        .all w ((α.mapVars (varVariant id z w)).subst x y)
      else .all z (α.subst x y) := by
  rw [subst]

theorem subst_ex [Infinite Var] (x y z : Var) (α : Formula Rel Var) :
    (Formula.ex z α).subst x y =
      if z = x then .ex z α
      else if z = y ∧ x ∈ α.freeVars then
        let w := freshVar ({x, y} ∪ α.allVars)
        .ex w ((α.mapVars (varVariant id z w)).subst x y)
      else .ex z (α.subst x y) := by
  rw [subst]

/-- Substituting a variable for itself leaves any formula invariant up to identity if no capture
occurs, and specifically `subst x x φ = φ` holds unconditionally. -/
@[simp]
theorem subst_self [Infinite Var] (x : Var) (φ : Formula Rel Var) :
    φ.subst x x = φ := by
  induction φ with
  | bot => simp
  | rel n r args =>
    simp only [subst_rel]
    congr 1; funext i; split_ifs with h <;> simp [h]
  | and α β h₁ h₂ => simp [h₁, h₂]
  | or α β h₁ h₂ => simp [h₁, h₂]
  | neg α h => simp [h]
  | dualNeg α h => simp [h]
  | all z α h =>
    rw [subst]
    split_ifs with hzx hxy
    · rfl
    · exact absurd hxy.1 hzx
    · rw [h]
  | ex z α h =>
    rw [subst]
    split_ifs with hzx hxy
    · rfl
    · exact absurd hxy.1 hzx
    · rw [h]

/-- Upper bound on free variables after capture-avoiding substitution `φ.subst x y`. -/
theorem freeVars_subst_subset [Infinite Var] (x y : Var) (φ : Formula Rel Var) :
    (φ.subst x y).freeVars ⊆ insert y (φ.freeVars.erase x) := by
  induction φ using subst.induct (Rel := Rel) x y with
  | case1 => simp
  | case2 n r args =>
    intro v hv
    simp only [subst_rel, freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩
    split_ifs with hix
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hix, by simp⟩)
  | case3 α β h₁ h₂ =>
    intro v hv
    simp only [subst_and, freeVars_and, Finset.mem_union] at hv
    rcases hv with hv | hv
    · have hmem := h₁ hv
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars_and, Finset.mem_union] at hmem ⊢
      tauto
    · have hmem := h₂ hv
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars_and, Finset.mem_union] at hmem ⊢
      tauto
  | case4 α β h₁ h₂ =>
    intro v hv
    simp only [subst_or, freeVars_or, Finset.mem_union] at hv
    rcases hv with hv | hv
    · have hmem := h₁ hv
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars_or, Finset.mem_union] at hmem ⊢
      tauto
    · have hmem := h₂ hv
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars_or, Finset.mem_union] at hmem ⊢
      tauto
  | case5 α h => simpa using h
  | case6 α h => simpa using h
  | case7 =>
    intro v hv
    rw [subst] at hv
    simp only [↓reduceIte, freeVars_all, Finset.mem_erase] at hv
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv.1, Finset.mem_erase.mpr hv⟩)
  | case8 z α hz hxy _ h =>
    intro v hv
    rw [subst, ite_eq_right hz, ite_eq_left hxy] at hv
    simp only [freeVars_all, Finset.mem_erase] at hv
    have hw_mem : v ∈ insert y
        ((α.mapVars (varVariant id z (freshVar ({x, y} ∪ α.allVars)))).freeVars.erase x) :=
      h hv.2
    have hfv_map := freeVars_mapVars_subset (varVariant id z (freshVar ({x, y} ∪ α.allVars))) α
    have hv_ins : v = y ∨
        v ≠ x ∧ v ∈ (α.mapVars (varVariant id z (freshVar ({x, y} ∪ α.allVars)))).freeVars := by
      simpa [Finset.mem_insert, Finset.mem_erase] using hw_mem
    rcases hv_ins with rfl | ⟨hvx, hv_map⟩
    · exact Finset.mem_insert_self _ _
    · have hv_img := hfv_map hv_map
      rcases Finset.mem_image.mp hv_img with ⟨u, hu, rfl⟩
      by_cases huz : u = z
      · subst huz
        simp only [varVariant_self] at hv
        exact absurd rfl hv.1
      · simp only [varVariant_of_ne _ _ huz, id_eq] at hv hvx ⊢
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hvx, Finset.mem_erase.mpr ⟨huz, hu⟩⟩)
  | case9 z α hz hxy h =>
    intro v hv
    rw [subst] at hv
    simp only [hz, ↓reduceIte, hxy, freeVars_all, Finset.mem_erase, ne_eq] at hv
    have hw := h hv.2
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hw
    rcases hw with rfl | ⟨hvx, hvα⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hvx, Finset.mem_erase.mpr ⟨hv.1, hvα⟩⟩)
  | case10 =>
    intro v hv
    rw [subst] at hv
    simp only [↓reduceIte, freeVars_ex, Finset.mem_erase] at hv
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv.1, Finset.mem_erase.mpr hv⟩)
  | case11 z α hz hxy _ h =>
    intro v hv
    rw [subst, ite_eq_right hz, ite_eq_left hxy] at hv
    simp only [freeVars_ex, Finset.mem_erase] at hv
    have hw_mem : v ∈ insert y
        ((α.mapVars (varVariant id z (freshVar ({x, y} ∪ α.allVars)))).freeVars.erase x) :=
      h hv.2
    have hfv_map := freeVars_mapVars_subset (varVariant id z (freshVar ({x, y} ∪ α.allVars))) α
    have hv_ins : v = y ∨
        v ≠ x ∧ v ∈ (α.mapVars (varVariant id z (freshVar ({x, y} ∪ α.allVars)))).freeVars := by
      simpa [Finset.mem_insert, Finset.mem_erase] using hw_mem
    rcases hv_ins with rfl | ⟨hvx, hv_map⟩
    · exact Finset.mem_insert_self _ _
    · have hv_img := hfv_map hv_map
      rcases Finset.mem_image.mp hv_img with ⟨u, hu, rfl⟩
      by_cases huz : u = z
      · subst huz
        simp only [varVariant_self] at hv
        exact absurd rfl hv.1
      · simp only [varVariant_of_ne _ _ huz, id_eq] at hv hvx ⊢
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hvx, Finset.mem_erase.mpr ⟨huz, hu⟩⟩)
  | case12 z α hz hxy h =>
    intro v hv
    rw [subst] at hv
    simp only [hz, ↓reduceIte, hxy, freeVars_ex, Finset.mem_erase, ne_eq] at hv
    have hw := h hv.2
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hw
    rcases hw with rfl | ⟨hvx, hvα⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hvx, Finset.mem_erase.mpr ⟨hv.1, hvα⟩⟩)

/-- Substituting for a variable `x ∉ φ.freeVars` leaves `φ` completely unchanged. -/
theorem subst_eq_self_of_notMem_freeVars [Infinite Var] {x : Var} (y : Var)
    {φ : Formula Rel Var} (hx : x ∉ φ.freeVars) : φ.subst x y = φ := by
  induction φ with
  | bot => simp
  | rel n r args =>
    simp only [subst_rel]
    congr 1; funext i
    split_ifs with hix
    · exfalso; exact hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hix⟩)
    · rfl
  | and α β h₁ h₂ =>
    simp only [freeVars_and, Finset.mem_union, not_or] at hx
    simp [h₁ hx.1, h₂ hx.2]
  | or α β h₁ h₂ =>
    simp only [freeVars_or, Finset.mem_union, not_or] at hx
    simp [h₁ hx.1, h₂ hx.2]
  | neg α h => rw [subst_neg, h hx]
  | dualNeg α h => rw [subst_dualNeg, h hx]
  | all z α h =>
    rw [subst]
    split_ifs with hzx hzy
    · rfl
    · exfalso
      simp only [freeVars_all, Finset.mem_erase, not_and] at hx
      exact hx (Ne.symm hzx) hzy.2
    · simp only [freeVars_all, Finset.mem_erase, not_and] at hx
      exact congrArg (Formula.all z) (h (hx (Ne.symm hzx)))
  | ex z α h =>
    rw [subst]
    split_ifs with hzx hzy
    · rfl
    · exfalso
      simp only [freeVars_ex, Finset.mem_erase, not_and] at hx
      exact hx (Ne.symm hzx) hzy.2
    · simp only [freeVars_ex, Finset.mem_erase, not_and] at hx
      exact congrArg (Formula.ex z) (h (hx (Ne.symm hzx)))

end Vars

end Formula

/-! ### Modal first-order syntax of `I\Box_3` -/

/-- First-order formulas of the modal counterpart $\mathbf{I}\Box_3$, replacing $D$ with the
necessity modality $\Box$ (Section 2.1, line 360). -/
inductive ModalFormula (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v) where
  /-- Syntactic falsum constant `⊥`. -/
  | bot : ModalFormula Rel Var
  /-- Positive-arity atomic relation formula `R(x₁, …, xₙ)`. -/
  | rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) : ModalFormula Rel Var
  /-- Conjunction `α ∧ β`. -/
  | and (α β : ModalFormula Rel Var) : ModalFormula Rel Var
  /-- Disjunction `α ∨ β`. -/
  | or (α β : ModalFormula Rel Var) : ModalFormula Rel Var
  /-- Intuitionistic negation `¬α`. -/
  | neg (α : ModalFormula Rel Var) : ModalFormula Rel Var
  /-- Necessity modality `□α`. -/
  | box (α : ModalFormula Rel Var) : ModalFormula Rel Var
  /-- Universal quantification `∀ x α`. -/
  | all (x : Var) (α : ModalFormula Rel Var) : ModalFormula Rel Var
  /-- Existential quantification `∃ x α`. -/
  | ex (x : Var) (α : ModalFormula Rel Var) : ModalFormula Rel Var

namespace ModalFormula

section Core
variable {Rel : ℕ+ → Type u} {Var : Type v}

instance instInhabited : Inhabited (ModalFormula Rel Var) := ⟨.bot⟩

/-- Syntactic verum `⊤ := ¬⊥`. -/
@[expose] def top : ModalFormula Rel Var := .neg .bot

/-- Defined conditional `α → β := ¬(α ∧ ¬β) ∧ (¬□α ∨ β)` in $\mathbf{I}\Box_3$
(Section 2.1, line 392). -/
@[expose] def imp (α β : ModalFormula Rel Var) : ModalFormula Rel Var :=
  .and (.neg (.and α (.neg β))) (.or (.neg (.box α)) β)

/-- Definitional formula for `ModalFormula.imp`. -/
theorem imp_def (α β : ModalFormula Rel Var) :
    α.imp β = .and (.neg (.and α (.neg β))) (.or (.neg (.box α)) β) :=
  rfl

/-- Defined biconditional `α ↔ β := (α → β) ∧ (β → α)` in $\mathbf{I}\Box_3$
(Section 2.1, line 392). -/
@[expose] def biimp (α β : ModalFormula Rel Var) : ModalFormula Rel Var :=
  .and (α.imp β) (β.imp α)

/-- Structural size of a modal formula. -/
@[expose] def size : ModalFormula Rel Var → ℕ
  | .bot => 1
  | .rel _ _ _ => 1
  | .and α β => α.size + β.size + 1
  | .or α β => α.size + β.size + 1
  | .neg α => α.size + 1
  | .box α => α.size + 1
  | .all _ α => α.size + 1
  | .ex _ α => α.size + 1

/-- Map a function `f : Var → Var'` across all variable occurrences in a modal formula. -/
@[expose] def mapVars {Var' : Type*} (f : Var → Var') : ModalFormula Rel Var → ModalFormula Rel Var'
  | .bot => .bot
  | .rel n r args => .rel n r (fun i ↦ f (args i))
  | .and α β => .and (α.mapVars f) (β.mapVars f)
  | .or α β => .or (α.mapVars f) (β.mapVars f)
  | .neg α => .neg (α.mapVars f)
  | .box α => .box (α.mapVars f)
  | .all x α => .all (f x) (α.mapVars f)
  | .ex x α => .ex (f x) (α.mapVars f)

@[simp] theorem mapVars_bot {Var' : Type*} (f : Var → Var') :
    (.bot : ModalFormula Rel Var).mapVars f = .bot := rfl
@[simp] theorem mapVars_rel {Var' : Type*} (f : Var → Var') (n : ℕ+) (r : Rel n)
    (args : Fin n → Var) :
    (ModalFormula.rel n r args).mapVars f = .rel n r (fun i ↦ f (args i)) := rfl
@[simp] theorem mapVars_and {Var' : Type*} (f : Var → Var') (α β : ModalFormula Rel Var) :
    (α.and β).mapVars f = (α.mapVars f).and (β.mapVars f) := rfl
@[simp] theorem mapVars_or {Var' : Type*} (f : Var → Var') (α β : ModalFormula Rel Var) :
    (α.or β).mapVars f = (α.mapVars f).or (β.mapVars f) := rfl
@[simp] theorem mapVars_neg {Var' : Type*} (f : Var → Var') (α : ModalFormula Rel Var) :
    α.neg.mapVars f = (α.mapVars f).neg := rfl
@[simp] theorem mapVars_box {Var' : Type*} (f : Var → Var') (α : ModalFormula Rel Var) :
    α.box.mapVars f = (α.mapVars f).box := rfl
@[simp] theorem mapVars_all {Var' : Type*} (f : Var → Var') (x : Var)
    (α : ModalFormula Rel Var) :
    (ModalFormula.all x α).mapVars f = .all (f x) (α.mapVars f) := rfl
@[simp] theorem mapVars_ex {Var' : Type*} (f : Var → Var') (x : Var)
    (α : ModalFormula Rel Var) :
    (ModalFormula.ex x α).mapVars f = .ex (f x) (α.mapVars f) := rfl

/-- `ModalFormula.mapVars` preserves structural size. -/
@[simp]
theorem size_mapVars {Var' : Type*} (f : Var → Var') (φ : ModalFormula Rel Var) :
    (φ.mapVars f).size = φ.size := by
  induction φ <;> simp [size, *]

/-- Mapping with the identity function is the identity on modal formulas. -/
@[simp]
theorem mapVars_id (φ : ModalFormula Rel Var) : φ.mapVars id = φ := by
  induction φ <;> simp [*]

/-- Composition law for `ModalFormula.mapVars`. -/
theorem mapVars_comp {Var' Var'' : Type*} (g : Var' → Var'') (f : Var → Var')
    (φ : ModalFormula Rel Var) :
    (φ.mapVars f).mapVars g = φ.mapVars (g ∘ f) := by
  induction φ <;> simp [Function.comp_def, *]

/-- Structural congruence of replacing some or all occurrences of `α` by `β` inside `δ`
(`δ^β_α` in Proposition 2(iv), line 494). -/
inductive ReplaceSpec (α β : ModalFormula Rel Var) :
    ModalFormula Rel Var → ModalFormula Rel Var → Prop
  /-- Replace an occurrence of `α` at the root by `β`. -/
  | here : ReplaceSpec α β α β
  /-- Keep any formula unchanged. -/
  | refl (δ : ModalFormula Rel Var) : ReplaceSpec α β δ δ
  /-- Descend into conjunction. -/
  | and {γ₁ γ₁' γ₂ γ₂' : ModalFormula Rel Var} :
      ReplaceSpec α β γ₁ γ₁' → ReplaceSpec α β γ₂ γ₂' →
      ReplaceSpec α β (.and γ₁ γ₂) (.and γ₁' γ₂')
  /-- Descend into disjunction. -/
  | or {γ₁ γ₁' γ₂ γ₂' : ModalFormula Rel Var} :
      ReplaceSpec α β γ₁ γ₁' → ReplaceSpec α β γ₂ γ₂' →
      ReplaceSpec α β (.or γ₁ γ₂) (.or γ₁' γ₂')
  /-- Descend into intuitionistic negation. -/
  | neg {γ γ' : ModalFormula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.neg γ) (.neg γ')
  /-- Descend into necessity modality. -/
  | box {γ γ' : ModalFormula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.box γ) (.box γ')
  /-- Descend under universal quantification. -/
  | all (x : Var) {γ γ' : ModalFormula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.all x γ) (.all x γ')
  /-- Descend under existential quantification. -/
  | ex (x : Var) {γ γ' : ModalFormula Rel Var} :
      ReplaceSpec α β γ γ' → ReplaceSpec α β (.ex x γ) (.ex x γ')

end Core

section Vars
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]

/-- Finite set of free variables in a modal formula. -/
@[expose]
def freeVars : ModalFormula Rel Var → Finset Var
  | .bot => ∅
  | .rel _ _ args => Finset.univ.image args
  | .and α β => α.freeVars ∪ β.freeVars
  | .or α β => α.freeVars ∪ β.freeVars
  | .neg α => α.freeVars
  | .box α => α.freeVars
  | .all x α => α.freeVars.erase x
  | .ex x α => α.freeVars.erase x

@[simp] theorem freeVars_bot : (.bot : ModalFormula Rel Var).freeVars = ∅ := rfl
@[simp] theorem freeVars_rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (ModalFormula.rel n r args).freeVars = Finset.univ.image args := rfl
@[simp] theorem freeVars_and (α β : ModalFormula Rel Var) :
    (α.and β).freeVars = α.freeVars ∪ β.freeVars := rfl
@[simp] theorem freeVars_or (α β : ModalFormula Rel Var) :
    (α.or β).freeVars = α.freeVars ∪ β.freeVars := rfl
@[simp] theorem freeVars_neg (α : ModalFormula Rel Var) : α.neg.freeVars = α.freeVars := rfl
@[simp] theorem freeVars_box (α : ModalFormula Rel Var) : α.box.freeVars = α.freeVars := rfl
@[simp] theorem freeVars_all (x : Var) (α : ModalFormula Rel Var) :
    (ModalFormula.all x α).freeVars = α.freeVars.erase x := rfl
@[simp] theorem freeVars_ex (x : Var) (α : ModalFormula Rel Var) :
    (ModalFormula.ex x α).freeVars = α.freeVars.erase x := rfl

/-- Finite set of all variables (free or bound) occurring in a modal formula. -/
@[expose]
def allVars : ModalFormula Rel Var → Finset Var
  | .bot => ∅
  | .rel _ _ args => Finset.univ.image args
  | .and α β => α.allVars ∪ β.allVars
  | .or α β => α.allVars ∪ β.allVars
  | .neg α => α.allVars
  | .box α => α.allVars
  | .all x α => insert x α.allVars
  | .ex x α => insert x α.allVars

@[simp] theorem allVars_bot : (.bot : ModalFormula Rel Var).allVars = ∅ := rfl
@[simp] theorem allVars_rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (ModalFormula.rel n r args).allVars = Finset.univ.image args := rfl
@[simp] theorem allVars_and (α β : ModalFormula Rel Var) :
    (α.and β).allVars = α.allVars ∪ β.allVars := rfl
@[simp] theorem allVars_or (α β : ModalFormula Rel Var) :
    (α.or β).allVars = α.allVars ∪ β.allVars := rfl
@[simp] theorem allVars_neg (α : ModalFormula Rel Var) : α.neg.allVars = α.allVars := rfl
@[simp] theorem allVars_box (α : ModalFormula Rel Var) : α.box.allVars = α.allVars := rfl
@[simp] theorem allVars_all (x : Var) (α : ModalFormula Rel Var) :
    (ModalFormula.all x α).allVars = insert x α.allVars := rfl
@[simp] theorem allVars_ex (x : Var) (α : ModalFormula Rel Var) :
    (ModalFormula.ex x α).allVars = insert x α.allVars := rfl

/-- Every free variable of a modal formula occurs in `allVars`. -/
theorem freeVars_subset_allVars (φ : ModalFormula Rel Var) : φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | bot | rel => exact Finset.Subset.refl _
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ => exact Finset.union_subset_union h₁ h₂
  | neg _ h | box _ h => exact h
  | all x α h | ex x α h =>
    exact ((Finset.erase_subset x _).trans h).trans (Finset.subset_insert x α.allVars)

/-- Free variables of `φ.mapVars f` lie in the image of `φ.freeVars` under `f`. -/
theorem freeVars_mapVars_subset {Var' : Type*} [DecidableEq Var']
    (f : Var → Var') (φ : ModalFormula Rel Var) :
    (φ.mapVars f).freeVars ⊆ φ.freeVars.image f := by
  induction φ with
  | bot => simp
  | rel _ _ args =>
    intro v hv
    simp only [mapVars_rel, freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with ⟨i, rfl⟩
    exact ⟨args i, ⟨i, rfl⟩, rfl⟩
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ =>
    simp only [mapVars_and, mapVars_or, freeVars_and, freeVars_or, Finset.image_union]
    exact Finset.union_subset_union h₁ h₂
  | neg _ h | box _ h => exact h
  | all x _ h | ex x _ h =>
    intro v hv
    simp only [mapVars_all, mapVars_ex, freeVars_all, freeVars_ex, Finset.mem_erase, ne_eq] at hv
    rcases Finset.mem_image.mp (h hv.2) with ⟨u, hu, rfl⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨fun hux ↦ hv.1 (congrArg f hux), hu⟩, rfl⟩

/-- Two variable maps agreeing on `φ.allVars` yield identical `ModalFormula.mapVars`. -/
theorem mapVars_congr_allVars {Var' : Type*} {f g : Var → Var'} {φ : ModalFormula Rel Var}
    (h : ∀ v ∈ φ.allVars, f v = g v) :
    φ.mapVars f = φ.mapVars g := by
  induction φ with
  | bot => rfl
  | rel _ _ args =>
    simp only [mapVars_rel]; congr 1; funext i
    exact h (args i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  | and _ _ h₁ h₂ =>
    simp only [mapVars_and]
    exact congrArg₂ _ (h₁ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (h₂ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | or _ _ h₁ h₂ =>
    simp only [mapVars_or]
    exact congrArg₂ _ (h₁ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (h₂ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | neg _ ih => simp only [mapVars_neg]; exact congrArg _ (ih h)
  | box _ ih => simp only [mapVars_box]; exact congrArg _ (ih h)
  | all x _ ih =>
    simp only [mapVars_all]
    exact congrArg₂ _ (h x (Finset.mem_insert_self x _))
      (ih fun v hv ↦ h v (Finset.mem_insert_of_mem hv))
  | ex x _ ih =>
    simp only [mapVars_ex]
    exact congrArg₂ _ (h x (Finset.mem_insert_self x _))
      (ih fun v hv ↦ h v (Finset.mem_insert_of_mem hv))

/-- Capture-avoiding substitution `φ[y/x]` on modal formulas. -/
@[expose]
noncomputable def subst [Infinite Var] (x y : Var) :
    ModalFormula Rel Var → ModalFormula Rel Var
  | .bot => .bot
  | .rel n r args => .rel n r (fun i ↦ if args i = x then y else args i)
  | .and α β => .and (α.subst x y) (β.subst x y)
  | .or α β => .or (α.subst x y) (β.subst x y)
  | .neg α => .neg (α.subst x y)
  | .box α => .box (α.subst x y)
  | .all z α =>
    if z = x then .all z α
    else if z = y ∧ x ∈ α.freeVars then
      let w := freshVar ({x, y} ∪ α.allVars)
      .all w ((α.mapVars (varVariant id z w)).subst x y)
    else .all z (α.subst x y)
  | .ex z α =>
    if z = x then .ex z α
    else if z = y ∧ x ∈ α.freeVars then
      let w := freshVar ({x, y} ∪ α.allVars)
      .ex w ((α.mapVars (varVariant id z w)).subst x y)
    else .ex z (α.subst x y)
termination_by φ => φ.size
decreasing_by
  all_goals simp only [size, size_mapVars]; omega

@[simp] theorem subst_bot [Infinite Var] (x y : Var) :
    (.bot : ModalFormula Rel Var).subst x y = .bot := by simp [subst]
@[simp] theorem subst_rel [Infinite Var] (x y : Var) (n : ℕ+) (r : Rel n)
    (args : Fin n → Var) :
    (ModalFormula.rel n r args).subst x y =
      .rel n r (fun i ↦ if args i = x then y else args i) := by simp [subst]
@[simp] theorem subst_and [Infinite Var] (x y : Var) (α β : ModalFormula Rel Var) :
    (α.and β).subst x y = (α.subst x y).and (β.subst x y) := by simp [subst]
@[simp] theorem subst_or [Infinite Var] (x y : Var) (α β : ModalFormula Rel Var) :
    (α.or β).subst x y = (α.subst x y).or (β.subst x y) := by simp [subst]
@[simp] theorem subst_neg [Infinite Var] (x y : Var) (α : ModalFormula Rel Var) :
    α.neg.subst x y = (α.subst x y).neg := by simp [subst]
@[simp] theorem subst_box [Infinite Var] (x y : Var) (α : ModalFormula Rel Var) :
    α.box.subst x y = (α.subst x y).box := by simp [subst]

/-- `ModalFormula.subst` preserves structural size. -/
theorem size_subst [Infinite Var] (x y : Var) (φ : ModalFormula Rel Var) :
    (φ.subst x y).size = φ.size := by
  induction hsz : φ.size using Nat.strong_induction_on generalizing φ with
  | ind n ih =>
    subst n
    cases φ with
    | bot => simp [size]
    | rel => simp [size]
    | and α β =>
      have h₁ := ih α.size (by simp [size]; omega) α rfl
      have h₂ := ih β.size (by simp [size]; omega) β rfl
      simp [size, h₁, h₂]
    | or α β =>
      have h₁ := ih α.size (by simp [size]; omega) α rfl
      have h₂ := ih β.size (by simp [size]; omega) β rfl
      simp [size, h₁, h₂]
    | neg α =>
      have h₁ := ih α.size (by simp [size]) α rfl
      simp [size, h₁]
    | box α =>
      have h₁ := ih α.size (by simp [size]) α rfl
      simp [size, h₁]
    | all z α =>
      rw [subst]
      split_ifs with hzx hxy
      · rfl
      · dsimp only [size]
        congr 1
        exact (ih _ (by simp [size, size_mapVars]) _ rfl).trans (size_mapVars _ _)
      · have h₁ := ih α.size (by simp [size]) α rfl
        simp [size, h₁]
    | ex z α =>
      rw [subst]
      split_ifs with hzx hxy
      · rfl
      · dsimp only [size]
        congr 1
        exact (ih _ (by simp [size, size_mapVars]) _ rfl).trans (size_mapVars _ _)
      · have h₁ := ih α.size (by simp [size]) α rfl
        simp [size, h₁]

/-- Free variables of `φ.subst x y` are contained in `insert y (φ.freeVars.erase x)`. -/
theorem freeVars_subst_subset [Infinite Var] (x y : Var) (φ : ModalFormula Rel Var) :
    (φ.subst x y).freeVars ⊆ insert y (φ.freeVars.erase x) := by
  induction φ using subst.induct (Rel := Rel) x y with
  | case1 => simp
  | case2 n r args =>
    intro v hv
    simp only [subst_rel, freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩
    split_ifs with hix
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hix, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  | case3 _ _ h₁ h₂ | case4 _ _ h₁ h₂ =>
    intro v hv
    simp only [subst_and, subst_or, freeVars_and, freeVars_or, Finset.mem_union] at hv
    rcases hv with hv | hv
    · have hw := h₁ hv
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars_and, freeVars_or,
        Finset.mem_union] at hw ⊢
      rcases hw with rfl | ⟨hvx, hvα⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hvx, Or.inl hvα⟩
    · have hw := h₂ hv
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars_and, freeVars_or,
        Finset.mem_union] at hw ⊢
      rcases hw with rfl | ⟨hvx, hvβ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hvx, Or.inr hvβ⟩
  | case5 _ h | case6 _ h => simpa using h
  | case7 =>
    intro v hv
    simp only [subst, ↓reduceIte, freeVars_all, Finset.mem_erase, ne_eq] at hv
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv.1, Finset.mem_erase.mpr hv⟩)
  | case8 z α hz hxy _ h =>
    intro v hv
    rw [subst, ite_eq_right hz, ite_eq_left hxy] at hv
    simp only [freeVars_all, Finset.mem_erase, ne_eq] at hv
    have hw := h hv.2
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hw
    rcases hw with rfl | ⟨hvx, hvmap⟩
    · exact Finset.mem_insert_self _ _
    · have hm := freeVars_mapVars_subset (varVariant id z (freshVar ({x, y} ∪ α.allVars))) α hvmap
      rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
      by_cases huz : u = z
      · subst huz; simp [varVariant] at hv
      · rw [varVariant_of_ne _ _ huz] at hvx ⊢
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hvx, Finset.mem_erase.mpr ⟨huz, hu⟩⟩)
  | case9 z α hz hxy h =>
    intro v hv
    rw [subst, ite_eq_right hz, ite_eq_right hxy] at hv
    simp only [freeVars_all, Finset.mem_erase, ne_eq] at hv
    have hw := h hv.2
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hw
    rcases hw with rfl | ⟨hvx, hvα⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hvx, Finset.mem_erase.mpr ⟨hv.1, hvα⟩⟩)
  | case10 =>
    intro v hv
    simp only [subst, ↓reduceIte, freeVars_ex, Finset.mem_erase, ne_eq] at hv
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv.1, Finset.mem_erase.mpr hv⟩)
  | case11 z α hz hxy _ h =>
    intro v hv
    rw [subst, ite_eq_right hz, ite_eq_left hxy] at hv
    simp only [freeVars_ex, Finset.mem_erase, ne_eq] at hv
    have hw := h hv.2
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hw
    rcases hw with rfl | ⟨hvx, hvmap⟩
    · exact Finset.mem_insert_self _ _
    · have hm := freeVars_mapVars_subset (varVariant id z (freshVar ({x, y} ∪ α.allVars))) α hvmap
      rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
      by_cases huz : u = z
      · subst huz; simp [varVariant] at hv
      · rw [varVariant_of_ne _ _ huz] at hvx ⊢
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hvx, Finset.mem_erase.mpr ⟨huz, hu⟩⟩)
  | case12 z α hz hxy h =>
    intro v hv
    rw [subst, ite_eq_right hz, ite_eq_right hxy] at hv
    simp only [freeVars_ex, Finset.mem_erase, ne_eq] at hv
    have hw := h hv.2
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hw
    rcases hw with rfl | ⟨hvx, hvα⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hvx, Finset.mem_erase.mpr ⟨hv.1, hvα⟩⟩)

/-- Substituting for a variable `x ∉ φ.freeVars` leaves `φ` completely unchanged. -/
theorem subst_eq_self_of_notMem_freeVars [Infinite Var] {x : Var} (y : Var)
    {φ : ModalFormula Rel Var} (hx : x ∉ φ.freeVars) : φ.subst x y = φ := by
  induction φ with
  | bot => simp
  | rel n r args =>
    simp only [subst_rel]
    congr 1; funext i
    split_ifs with hix
    · exfalso; exact hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hix⟩)
    · rfl
  | and α β h₁ h₂ =>
    simp only [freeVars_and, Finset.mem_union, not_or] at hx
    simp [h₁ hx.1, h₂ hx.2]
  | or α β h₁ h₂ =>
    simp only [freeVars_or, Finset.mem_union, not_or] at hx
    simp [h₁ hx.1, h₂ hx.2]
  | neg α h => rw [subst_neg, h hx]
  | box α h => rw [subst_box, h hx]
  | all z α h =>
    rw [subst]
    split_ifs with hzx hzy
    · rfl
    · exfalso
      simp only [freeVars_all, Finset.mem_erase, not_and] at hx
      exact hx (Ne.symm hzx) hzy.2
    · simp only [freeVars_all, Finset.mem_erase, not_and] at hx
      exact congrArg (ModalFormula.all z) (h (hx (Ne.symm hzx)))
  | ex z α h =>
    rw [subst]
    split_ifs with hzx hzy
    · rfl
    · exfalso
      simp only [freeVars_ex, Finset.mem_erase, not_and] at hx
      exact hx (Ne.symm hzx) hzy.2
    · simp only [freeVars_ex, Finset.mem_erase, not_and] at hx
      exact congrArg (ModalFormula.ex z) (h (hx (Ne.symm hzx)))

end Vars

end ModalFormula

/-! ### Translations between `ID_3` and `I\Box_3` (Section 2.2) -/

section Translations
variable {Rel : ℕ+ → Type u} {Var : Type v}

/-- Translation `()^t : 𝔉_D → 𝔉_□` replacing every occurrence of `D` by `¬□`
(Section 2.2, line 561). -/
@[expose]
def Formula.toModal : Formula Rel Var → ModalFormula Rel Var
  | .bot => .bot
  | .rel n r args => .rel n r args
  | .and α β => .and α.toModal β.toModal
  | .or α β => .or α.toModal β.toModal
  | .neg α => .neg α.toModal
  | .dualNeg α => .neg (.box α.toModal)
  | .all x α => .all x α.toModal
  | .ex x α => .ex x α.toModal

/-- Translation `()^s : 𝔉_□ → 𝔉_D` replacing every occurrence of `□` by `¬D`
(Section 2.2, line 562). -/
@[expose]
def ModalFormula.toFormula : ModalFormula Rel Var → Formula Rel Var
  | .bot => .bot
  | .rel n r args => .rel n r args
  | .and α β => .and α.toFormula β.toFormula
  | .or α β => .or α.toFormula β.toFormula
  | .neg α => .neg α.toFormula
  | .box α => .neg (.dualNeg α.toFormula)
  | .all x α => .all x α.toFormula
  | .ex x α => .ex x α.toFormula

@[simp] theorem Formula.toModal_bot :
    (.bot : Formula Rel Var).toModal = .bot := rfl
@[simp] theorem Formula.toModal_rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (Formula.rel n r args).toModal = .rel n r args := rfl
@[simp] theorem Formula.toModal_and (α β : Formula Rel Var) :
    (α.and β).toModal = α.toModal.and β.toModal := rfl
@[simp] theorem Formula.toModal_or (α β : Formula Rel Var) :
    (α.or β).toModal = α.toModal.or β.toModal := rfl
@[simp] theorem Formula.toModal_neg (α : Formula Rel Var) :
    α.neg.toModal = α.toModal.neg := rfl
@[simp] theorem Formula.toModal_dualNeg (α : Formula Rel Var) :
    α.dualNeg.toModal = α.toModal.box.neg := rfl
@[simp] theorem Formula.toModal_all (x : Var) (α : Formula Rel Var) :
    (Formula.all x α).toModal = .all x α.toModal := rfl
@[simp] theorem Formula.toModal_ex (x : Var) (α : Formula Rel Var) :
    (Formula.ex x α).toModal = .ex x α.toModal := rfl

@[simp] theorem ModalFormula.toFormula_bot :
    (.bot : ModalFormula Rel Var).toFormula = .bot := rfl
@[simp] theorem ModalFormula.toFormula_rel (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (ModalFormula.rel n r args).toFormula = .rel n r args := rfl
@[simp] theorem ModalFormula.toFormula_and (α β : ModalFormula Rel Var) :
    (α.and β).toFormula = α.toFormula.and β.toFormula := rfl
@[simp] theorem ModalFormula.toFormula_or (α β : ModalFormula Rel Var) :
    (α.or β).toFormula = α.toFormula.or β.toFormula := rfl
@[simp] theorem ModalFormula.toFormula_neg (α : ModalFormula Rel Var) :
    α.neg.toFormula = α.toFormula.neg := rfl
@[simp] theorem ModalFormula.toFormula_box (α : ModalFormula Rel Var) :
    α.box.toFormula = α.toFormula.dualNeg.neg := rfl
@[simp] theorem ModalFormula.toFormula_all (x : Var) (α : ModalFormula Rel Var) :
    (ModalFormula.all x α).toFormula = .all x α.toFormula := rfl
@[simp] theorem ModalFormula.toFormula_ex (x : Var) (α : ModalFormula Rel Var) :
    (ModalFormula.ex x α).toFormula = .ex x α.toFormula := rfl

/-- `Formula.toModal` commutes with `mapVars`. -/
theorem Formula.toModal_mapVars {Var' : Type*} (f : Var → Var') (φ : Formula Rel Var) :
    (φ.mapVars f).toModal = φ.toModal.mapVars f := by
  induction φ <;> simp [*]

/-- `ModalFormula.toFormula` commutes with `mapVars`. -/
theorem ModalFormula.toFormula_mapVars {Var' : Type*} (f : Var → Var')
    (φ : ModalFormula Rel Var) :
    (φ.mapVars f).toFormula = φ.toFormula.mapVars f := by
  induction φ <;> simp [*]

section Vars
variable [DecidableEq Var]

/-- `Formula.toModal` preserves free variables. -/
@[simp]
theorem Formula.freeVars_toModal (φ : Formula Rel Var) :
    φ.toModal.freeVars = φ.freeVars := by
  induction φ <;> simp [*]

/-- `ModalFormula.toFormula` preserves free variables. -/
@[simp]
theorem ModalFormula.freeVars_toFormula (φ : ModalFormula Rel Var) :
    φ.toFormula.freeVars = φ.freeVars := by
  induction φ <;> simp [*]

/-- `Formula.toModal` preserves all variables. -/
@[simp]
theorem Formula.allVars_toModal (φ : Formula Rel Var) :
    φ.toModal.allVars = φ.allVars := by
  induction φ <;> simp [ModalFormula.allVars, *]

/-- `ModalFormula.toFormula` preserves all variables. -/
@[simp]
theorem ModalFormula.allVars_toFormula (φ : ModalFormula Rel Var) :
    φ.toFormula.allVars = φ.allVars := by
  induction φ <;> simp [ModalFormula.allVars, *]

/-- `Formula.toModal` commutes with capture-avoiding substitution `subst x y`. -/
theorem Formula.toModal_subst [Infinite Var] (x y : Var) (φ : Formula Rel Var) :
    (φ.subst x y).toModal = φ.toModal.subst x y := by
  induction φ using Formula.subst.induct (Rel := Rel) x y with
  | case1 => simp
  | case2 => simp
  | case3 _ _ h₁ h₂ => simp [h₁, h₂]
  | case4 _ _ h₁ h₂ => simp [h₁, h₂]
  | case5 _ h => simp [h]
  | case6 _ h => simp [h]
  | case7 => simp [Formula.subst, ModalFormula.subst]
  | case8 z α hz hxy _ h =>
    have hxy' : z = y ∧ x ∈ α.toModal.freeVars := by simpa using hxy
    rw [Formula.subst, ite_eq_right hz, ite_eq_left hxy, Formula.toModal_all, Formula.toModal_all]
    rw [ModalFormula.subst.eq_def]
    dsimp only
    rw [ite_eq_right hz, ite_eq_left hxy', Formula.allVars_toModal, h, Formula.toModal_mapVars]
  | case9 z α hz hxy h =>
    simp only [Formula.subst, ModalFormula.subst, hz, ↓reduceIte, Formula.freeVars_toModal,
      hxy, Formula.toModal_all]
    rw [h]
  | case10 => simp [Formula.subst, ModalFormula.subst]
  | case11 z α hz hxy _ h =>
    have hxy' : z = y ∧ x ∈ α.toModal.freeVars := by simpa using hxy
    rw [Formula.subst, ite_eq_right hz, ite_eq_left hxy, Formula.toModal_ex, Formula.toModal_ex]
    rw [ModalFormula.subst.eq_def]
    dsimp only
    rw [ite_eq_right hz, ite_eq_left hxy', Formula.allVars_toModal, h, Formula.toModal_mapVars]
  | case12 z α hz hxy h =>
    simp only [Formula.subst, ModalFormula.subst, hz, ↓reduceIte, Formula.freeVars_toModal,
      hxy, Formula.toModal_ex]
    rw [h]

/-- `ModalFormula.toFormula` commutes with capture-avoiding substitution `subst x y`. -/
theorem ModalFormula.toFormula_subst [Infinite Var] (x y : Var) (φ : ModalFormula Rel Var) :
    (φ.subst x y).toFormula = φ.toFormula.subst x y := by
  induction φ using ModalFormula.subst.induct (Rel := Rel) x y with
  | case1 => simp
  | case2 => simp
  | case3 _ _ h₁ h₂ => simp [h₁, h₂]
  | case4 _ _ h₁ h₂ => simp [h₁, h₂]
  | case5 _ h => simp [h]
  | case6 _ h => simp [h]
  | case7 => simp [ModalFormula.subst, Formula.subst]
  | case8 z α hz hxy _ h =>
    have hxy' : z = y ∧ x ∈ α.toFormula.freeVars := by simpa using hxy
    rw [ModalFormula.subst, ite_eq_right hz, ite_eq_left hxy,
      ModalFormula.toFormula_all, ModalFormula.toFormula_all]
    rw [Formula.subst.eq_def]
    dsimp only
    rw [ite_eq_right hz, ite_eq_left hxy', ModalFormula.allVars_toFormula, h,
      ModalFormula.toFormula_mapVars]
  | case9 z α hz hxy h =>
    simp only [ModalFormula.subst, Formula.subst, hz, ↓reduceIte,
      ModalFormula.freeVars_toFormula, hxy, ModalFormula.toFormula_all]
    rw [h]
  | case10 => simp [ModalFormula.subst, Formula.subst]
  | case11 z α hz hxy _ h =>
    have hxy' : z = y ∧ x ∈ α.toFormula.freeVars := by simpa using hxy
    rw [ModalFormula.subst, ite_eq_right hz, ite_eq_left hxy,
      ModalFormula.toFormula_ex, ModalFormula.toFormula_ex]
    rw [Formula.subst.eq_def]
    dsimp only
    rw [ite_eq_right hz, ite_eq_left hxy', ModalFormula.allVars_toFormula, h,
      ModalFormula.toFormula_mapVars]
  | case12 z α hz hxy h =>
    simp only [ModalFormula.subst, Formula.subst, hz, ↓reduceIte,
      ModalFormula.freeVars_toFormula, hxy, ModalFormula.toFormula_ex]
    rw [h]

end Vars

end Translations

end Papers.arxiv_2505_09302
