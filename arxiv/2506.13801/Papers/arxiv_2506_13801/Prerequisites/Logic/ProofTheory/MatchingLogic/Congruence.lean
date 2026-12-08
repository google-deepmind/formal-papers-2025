module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, Dafina Trufaş,
   "Matching logic -- a new axiomatization", arXiv:2506.13801 (v3),
   https://arxiv.org/abs/2506.13801v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13801.Prerequisites.Logic.ProofTheory.MatchingLogic.Syntax

/-!
# Contexts, Subpattern Replacement, Congruences, and Hilbert Proof Systems

Single-hole pattern contexts and application contexts, subpattern occurrence predicates, single- and
multi-occurrence pattern replacement relations, congruences on the pattern algebra with their
abstract replacement theorems, and abstract finitary Hilbert-style proof systems for first-order
applicative matching logic.

## Main declarations

- `MatchingLogic.PatternContext`: single-hole contexts over all pattern constructors, with hole
  plugging `fill` and context composition `comp`.
- `MatchingLogic.AppContext`: single-hole contexts built exclusively from binary application, with
  hole plugging `fill`, composition `comp`, variable-set decomposition, and coercion to
  `PatternContext`.
- `MatchingLogic.Pattern.IsSubpattern`, `MatchingLogic.Pattern.ReplacesOne`,
  `MatchingLogic.Pattern.ReplacesSome`: subpattern relation and single- or multi-occurrence
  simultaneous subpattern replacement.
- `MatchingLogic.IsPatternCongruence`: unary compatibility of a binary relation with all pattern
  connectives, together with context and multi-occurrence replacement theorems.
- `MatchingLogic.DeductionRule`, `MatchingLogic.HilbertCalculus`,
  `MatchingLogic.HilbertCalculus.Provable`, `MatchingLogic.HilbertCalculus.IsWeakerThan`,
  `MatchingLogic.HilbertCalculus.IsEquivCalculus`: abstract Hilbert calculi, provability from
  hypotheses, and deductive-strength comparison criteria, proved under standard Lean axioms.
-/

public section

universe u v

namespace MatchingLogic

section Contexts

variable {Sym : Type v} {V : Type u}

/-- Single-hole syntactic contexts over applicative matching logic patterns. -/
inductive PatternContext (Sym : Type v) (V : Type u) : Type (max u v)
  /-- The unique hole `□`. -/
  | hole : PatternContext Sym V
  /-- Negation context `¬ C`. -/
  | neg : PatternContext Sym V → PatternContext Sym V
  /-- Left implication context `C → ψ`. -/
  | impLeft : PatternContext Sym V → Pattern Sym V → PatternContext Sym V
  /-- Right implication context `φ → C`. -/
  | impRight : Pattern Sym V → PatternContext Sym V → PatternContext Sym V
  /-- Left conjunction context `C ∧ ψ`. -/
  | andLeft : PatternContext Sym V → Pattern Sym V → PatternContext Sym V
  /-- Right conjunction context `φ ∧ C`. -/
  | andRight : Pattern Sym V → PatternContext Sym V → PatternContext Sym V
  /-- Left disjunction context `C ∨ ψ`. -/
  | orLeft : PatternContext Sym V → Pattern Sym V → PatternContext Sym V
  /-- Right disjunction context `φ ∨ C`. -/
  | orRight : Pattern Sym V → PatternContext Sym V → PatternContext Sym V
  /-- Left application context `C · ψ`. -/
  | appLeft : PatternContext Sym V → Pattern Sym V → PatternContext Sym V
  /-- Right application context `φ · C`. -/
  | appRight : Pattern Sym V → PatternContext Sym V → PatternContext Sym V
  /-- Universal quantifier context `∀ x, C`. -/
  | all : V → PatternContext Sym V → PatternContext Sym V
  /-- Existential quantifier context `∃ x, C`. -/
  | ex : V → PatternContext Sym V → PatternContext Sym V

namespace PatternContext

/-- Plugging a pattern `φ` into the unique hole of a pattern context `C`. -/
def fill : PatternContext Sym V → Pattern Sym V → Pattern Sym V
  | .hole, φ => φ
  | .neg C, φ => .neg (C.fill φ)
  | .impLeft C ψ, φ => .imp (C.fill φ) ψ
  | .impRight χ C, φ => .imp χ (C.fill φ)
  | .andLeft C ψ, φ => .and (C.fill φ) ψ
  | .andRight χ C, φ => .and χ (C.fill φ)
  | .orLeft C ψ, φ => .or (C.fill φ) ψ
  | .orRight χ C, φ => .or χ (C.fill φ)
  | .appLeft C ψ, φ => .app (C.fill φ) ψ
  | .appRight χ C, φ => .app χ (C.fill φ)
  | .all x C, φ => .all x (C.fill φ)
  | .ex x C, φ => .ex x (C.fill φ)

@[simp, grind =]
theorem fill_hole (φ : Pattern Sym V) : (hole : PatternContext Sym V).fill φ = φ := by rfl

@[simp, grind =]
theorem fill_neg (C : PatternContext Sym V) (φ : Pattern Sym V) :
    (neg C).fill φ = .neg (C.fill φ) := by rfl

@[simp, grind =]
theorem fill_impLeft (C : PatternContext Sym V) (ψ φ : Pattern Sym V) :
    (impLeft C ψ).fill φ = .imp (C.fill φ) ψ := by rfl

@[simp, grind =]
theorem fill_impRight (χ : Pattern Sym V) (C : PatternContext Sym V) (φ : Pattern Sym V) :
    (impRight χ C).fill φ = .imp χ (C.fill φ) := by rfl

@[simp, grind =]
theorem fill_andLeft (C : PatternContext Sym V) (ψ φ : Pattern Sym V) :
    (andLeft C ψ).fill φ = .and (C.fill φ) ψ := by rfl

@[simp, grind =]
theorem fill_andRight (χ : Pattern Sym V) (C : PatternContext Sym V) (φ : Pattern Sym V) :
    (andRight χ C).fill φ = .and χ (C.fill φ) := by rfl

@[simp, grind =]
theorem fill_orLeft (C : PatternContext Sym V) (ψ φ : Pattern Sym V) :
    (orLeft C ψ).fill φ = .or (C.fill φ) ψ := by rfl

@[simp, grind =]
theorem fill_orRight (χ : Pattern Sym V) (C : PatternContext Sym V) (φ : Pattern Sym V) :
    (orRight χ C).fill φ = .or χ (C.fill φ) := by rfl

@[simp, grind =]
theorem fill_appLeft (C : PatternContext Sym V) (ψ φ : Pattern Sym V) :
    (appLeft C ψ).fill φ = .app (C.fill φ) ψ := by rfl

@[simp, grind =]
theorem fill_appRight (χ : Pattern Sym V) (C : PatternContext Sym V) (φ : Pattern Sym V) :
    (appRight χ C).fill φ = .app χ (C.fill φ) := by rfl

@[simp, grind =]
theorem fill_all (x : V) (C : PatternContext Sym V) (φ : Pattern Sym V) :
    (all x C).fill φ = .all x (C.fill φ) := by rfl

@[simp, grind =]
theorem fill_ex (x : V) (C : PatternContext Sym V) (φ : Pattern Sym V) :
    (ex x C).fill φ = .ex x (C.fill φ) := by rfl

/-- Composition `C₁.comp C₂` plugging `C₂` into the hole of `C₁`. -/
def comp : PatternContext Sym V → PatternContext Sym V → PatternContext Sym V
  | .hole, C₂ => C₂
  | .neg C₁, C₂ => .neg (C₁.comp C₂)
  | .impLeft C₁ ψ, C₂ => .impLeft (C₁.comp C₂) ψ
  | .impRight χ C₁, C₂ => .impRight χ (C₁.comp C₂)
  | .andLeft C₁ ψ, C₂ => .andLeft (C₁.comp C₂) ψ
  | .andRight χ C₁, C₂ => .andRight χ (C₁.comp C₂)
  | .orLeft C₁ ψ, C₂ => .orLeft (C₁.comp C₂) ψ
  | .orRight χ C₁, C₂ => .orRight χ (C₁.comp C₂)
  | .appLeft C₁ ψ, C₂ => .appLeft (C₁.comp C₂) ψ
  | .appRight χ C₁, C₂ => .appRight χ (C₁.comp C₂)
  | .all x C₁, C₂ => .all x (C₁.comp C₂)
  | .ex x C₁, C₂ => .ex x (C₁.comp C₂)

/-- Plugging `φ` into `C₁.comp C₂` equals plugging `C₂.fill φ` into `C₁`. -/
@[simp, grind =]
theorem fill_comp (C₁ C₂ : PatternContext Sym V) (φ : Pattern Sym V) :
    (C₁.comp C₂).fill φ = C₁.fill (C₂.fill φ) := by
  induction C₁ with
  | hole => rfl
  | neg _ ih => simp [comp, ih]
  | impLeft _ _ ih | impRight _ _ ih | andLeft _ _ ih | andRight _ _ ih
  | orLeft _ _ ih | orRight _ _ ih | appLeft _ _ ih | appRight _ _ ih
  | all _ _ ih | ex _ _ ih => simp [comp, ih]

end PatternContext

/-- Single-hole application contexts built exclusively from binary application. -/
inductive AppContext (Sym : Type v) (V : Type u) : Type (max u v)
  /-- The unique hole `□`. -/
  | hole : AppContext Sym V
  /-- Left application context `C · ψ`. -/
  | appLeft : AppContext Sym V → Pattern Sym V → AppContext Sym V
  /-- Right application context `φ · C`. -/
  | appRight : Pattern Sym V → AppContext Sym V → AppContext Sym V

namespace AppContext

/-- Plugging a pattern `φ` into the unique hole of an application context `C`. -/
def fill : AppContext Sym V → Pattern Sym V → Pattern Sym V
  | .hole, φ => φ
  | .appLeft C ψ, φ => .app (C.fill φ) ψ
  | .appRight χ C, φ => .app χ (C.fill φ)

@[simp, grind =]
theorem fill_hole (φ : Pattern Sym V) : (hole : AppContext Sym V).fill φ = φ := by rfl

@[simp, grind =]
theorem fill_appLeft (C : AppContext Sym V) (ψ φ : Pattern Sym V) :
    (appLeft C ψ).fill φ = .app (C.fill φ) ψ := by rfl

@[simp, grind =]
theorem fill_appRight (χ : Pattern Sym V) (C : AppContext Sym V) (φ : Pattern Sym V) :
    (appRight χ C).fill φ = .app χ (C.fill φ) := by rfl

/-- Composition of two application contexts. -/
def comp : AppContext Sym V → AppContext Sym V → AppContext Sym V
  | .hole, C₂ => C₂
  | .appLeft C₁ ψ, C₂ => .appLeft (C₁.comp C₂) ψ
  | .appRight χ C₁, C₂ => .appRight χ (C₁.comp C₂)

/-- Plugging `φ` into `C₁.comp C₂` equals plugging `C₂.fill φ` into `C₁`. -/
@[simp, grind =]
theorem fill_comp (C₁ C₂ : AppContext Sym V) (φ : Pattern Sym V) :
    (C₁.comp C₂).fill φ = C₁.fill (C₂.fill φ) := by
  induction C₁ with
  | hole => rfl
  | appLeft _ _ ih | appRight _ _ ih => simp [comp, ih]

/-- Inclusion of an application context into the full type of pattern contexts. -/
def toPatternContext : AppContext Sym V → PatternContext Sym V
  | .hole => .hole
  | .appLeft C ψ => .appLeft C.toPatternContext ψ
  | .appRight χ C => .appRight χ C.toPatternContext

/-- Plugging via `toPatternContext` agrees with `AppContext.fill`. -/
@[simp, grind =]
theorem fill_toPatternContext (C : AppContext Sym V) (φ : Pattern Sym V) :
    C.toPatternContext.fill φ = C.fill φ := by
  induction C with
  | hole => rfl
  | appLeft _ _ ih | appRight _ _ ih => simp [toPatternContext, ih]

/-- Free variables occurring in the side patterns of an application context. -/
def freeVars : AppContext Sym V → Set V
  | .hole => ∅
  | .appLeft C ψ => C.freeVars ∪ ψ.freeVars
  | .appRight χ C => χ.freeVars ∪ C.freeVars

/-- Bound variables occurring in the side patterns of an application context. -/
def boundVars : AppContext Sym V → Set V
  | .hole => ∅
  | .appLeft C ψ => C.boundVars ∪ ψ.boundVars
  | .appRight χ C => χ.boundVars ∪ C.boundVars

/-- Occurring variables in the side patterns of an application context. -/
def vars : AppContext Sym V → Set V
  | .hole => ∅
  | .appLeft C ψ => C.vars ∪ ψ.vars
  | .appRight χ C => χ.vars ∪ C.vars

@[simp, grind =]
theorem freeVars_hole : (hole : AppContext Sym V).freeVars = ∅ := by rfl

@[simp, grind =]
theorem freeVars_appLeft (C : AppContext Sym V) (ψ : Pattern Sym V) :
    (appLeft C ψ).freeVars = C.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_appRight (χ : Pattern Sym V) (C : AppContext Sym V) :
    (appRight χ C).freeVars = χ.freeVars ∪ C.freeVars := by rfl

/-- Because application contexts bind no variables,
`(C.fill φ).freeVars = C.freeVars ∪ φ.freeVars`. -/
@[simp, grind =]
theorem freeVars_fill (C : AppContext Sym V) (φ : Pattern Sym V) :
    (C.fill φ).freeVars = C.freeVars ∪ φ.freeVars := by
  induction C with
  | hole => simp
  | appLeft _ _ ih =>
      ext z
      simp [ih, or_right_comm, or_assoc]
  | appRight _ _ ih =>
      ext z
      simp [ih, or_assoc]

/-- Bound variables of `C.fill φ` decompose as `C.boundVars ∪ φ.boundVars`. -/
@[simp, grind =]
theorem boundVars_fill (C : AppContext Sym V) (φ : Pattern Sym V) :
    (C.fill φ).boundVars = C.boundVars ∪ φ.boundVars := by
  induction C with
  | hole => simp [boundVars]
  | appLeft _ _ ih =>
      ext z
      simp [boundVars, ih, or_right_comm, or_assoc]
  | appRight _ _ ih =>
      ext z
      simp [boundVars, ih, or_assoc]

/-- Occurring variables of `C.fill φ` decompose as `C.vars ∪ φ.vars`. -/
@[simp, grind =]
theorem vars_fill (C : AppContext Sym V) (φ : Pattern Sym V) :
    (C.fill φ).vars = C.vars ∪ φ.vars := by
  induction C with
  | hole => simp [vars]
  | appLeft _ _ ih =>
      ext z
      simp [vars, ih, or_right_comm, or_assoc]
  | appRight _ _ ih =>
      ext z
      simp [vars, ih, or_assoc]

end AppContext

namespace Pattern

/-- `φ.IsSubpattern χ` holds when `φ` occurs as a syntactic subpattern of `χ`. -/
inductive IsSubpattern (φ : Pattern Sym V) : Pattern Sym V → Prop
  | refl : IsSubpattern φ φ
  | neg {χ} : IsSubpattern φ χ → IsSubpattern φ (.neg χ)
  | imp_left {χ₁ χ₂} : IsSubpattern φ χ₁ → IsSubpattern φ (.imp χ₁ χ₂)
  | imp_right {χ₁ χ₂} : IsSubpattern φ χ₂ → IsSubpattern φ (.imp χ₁ χ₂)
  | and_left {χ₁ χ₂} : IsSubpattern φ χ₁ → IsSubpattern φ (.and χ₁ χ₂)
  | and_right {χ₁ χ₂} : IsSubpattern φ χ₂ → IsSubpattern φ (.and χ₁ χ₂)
  | or_left {χ₁ χ₂} : IsSubpattern φ χ₁ → IsSubpattern φ (.or χ₁ χ₂)
  | or_right {χ₁ χ₂} : IsSubpattern φ χ₂ → IsSubpattern φ (.or χ₁ χ₂)
  | app_left {χ₁ χ₂} : IsSubpattern φ χ₁ → IsSubpattern φ (.app χ₁ χ₂)
  | app_right {χ₁ χ₂} : IsSubpattern φ χ₂ → IsSubpattern φ (.app χ₁ χ₂)
  | all (x : V) {χ} : IsSubpattern φ χ → IsSubpattern φ (.all x χ)
  | ex (x : V) {χ} : IsSubpattern φ χ → IsSubpattern φ (.ex x χ)

/-- `ReplacesOne φ ψ χ θ` holds when `θ` is obtained from `χ` by replacing exactly one syntactic
occurrence of the subpattern `φ` in `χ` with `ψ`. -/
inductive ReplacesOne (φ ψ : Pattern Sym V) : Pattern Sym V → Pattern Sym V → Prop
  | here : ReplacesOne φ ψ φ ψ
  | neg {χ θ} : ReplacesOne φ ψ χ θ → ReplacesOne φ ψ (.neg χ) (.neg θ)
  | imp_left {χ₁ θ₁ χ₂} : ReplacesOne φ ψ χ₁ θ₁ → ReplacesOne φ ψ (.imp χ₁ χ₂) (.imp θ₁ χ₂)
  | imp_right {χ₁ χ₂ θ₂} : ReplacesOne φ ψ χ₂ θ₂ → ReplacesOne φ ψ (.imp χ₁ χ₂) (.imp χ₁ θ₂)
  | and_left {χ₁ θ₁ χ₂} : ReplacesOne φ ψ χ₁ θ₁ → ReplacesOne φ ψ (.and χ₁ χ₂) (.and θ₁ χ₂)
  | and_right {χ₁ χ₂ θ₂} : ReplacesOne φ ψ χ₂ θ₂ → ReplacesOne φ ψ (.and χ₁ χ₂) (.and χ₁ θ₂)
  | or_left {χ₁ θ₁ χ₂} : ReplacesOne φ ψ χ₁ θ₁ → ReplacesOne φ ψ (.or χ₁ χ₂) (.or θ₁ χ₂)
  | or_right {χ₁ χ₂ θ₂} : ReplacesOne φ ψ χ₂ θ₂ → ReplacesOne φ ψ (.or χ₁ χ₂) (.or χ₁ θ₂)
  | app_left {χ₁ θ₁ χ₂} : ReplacesOne φ ψ χ₁ θ₁ → ReplacesOne φ ψ (.app χ₁ χ₂) (.app θ₁ χ₂)
  | app_right {χ₁ χ₂ θ₂} : ReplacesOne φ ψ χ₂ θ₂ → ReplacesOne φ ψ (.app χ₁ χ₂) (.app χ₁ θ₂)
  | all (x : V) {χ θ} : ReplacesOne φ ψ χ θ → ReplacesOne φ ψ (.all x χ) (.all x θ)
  | ex (x : V) {χ θ} : ReplacesOne φ ψ χ θ → ReplacesOne φ ψ (.ex x χ) (.ex x θ)

/-- `ReplacesSome φ ψ χ θ` holds when `θ` is obtained from `χ` by simultaneously replacing one or
more non-overlapping occurrences of the subpattern `φ` in `χ` with `ψ`. -/
inductive ReplacesSome (φ ψ : Pattern Sym V) : Pattern Sym V → Pattern Sym V → Prop
  | here : ReplacesSome φ ψ φ ψ
  | neg {χ θ} : ReplacesSome φ ψ χ θ → ReplacesSome φ ψ (.neg χ) (.neg θ)
  | imp_left {χ₁ θ₁ χ₂} : ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ (.imp χ₁ χ₂) (.imp θ₁ χ₂)
  | imp_right {χ₁ χ₂ θ₂} : ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.imp χ₁ χ₂) (.imp χ₁ θ₂)
  | imp_both {χ₁ θ₁ χ₂ θ₂} :
      ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.imp χ₁ χ₂) (.imp θ₁ θ₂)
  | and_left {χ₁ θ₁ χ₂} : ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ (.and χ₁ χ₂) (.and θ₁ χ₂)
  | and_right {χ₁ χ₂ θ₂} : ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.and χ₁ χ₂) (.and χ₁ θ₂)
  | and_both {χ₁ θ₁ χ₂ θ₂} :
      ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.and χ₁ χ₂) (.and θ₁ θ₂)
  | or_left {χ₁ θ₁ χ₂} : ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ (.or χ₁ χ₂) (.or θ₁ χ₂)
  | or_right {χ₁ χ₂ θ₂} : ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.or χ₁ χ₂) (.or χ₁ θ₂)
  | or_both {χ₁ θ₁ χ₂ θ₂} :
      ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.or χ₁ χ₂) (.or θ₁ θ₂)
  | app_left {χ₁ θ₁ χ₂} : ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ (.app χ₁ χ₂) (.app θ₁ χ₂)
  | app_right {χ₁ χ₂ θ₂} : ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.app χ₁ χ₂) (.app χ₁ θ₂)
  | app_both {χ₁ θ₁ χ₂ θ₂} :
      ReplacesSome φ ψ χ₁ θ₁ → ReplacesSome φ ψ χ₂ θ₂ → ReplacesSome φ ψ (.app χ₁ χ₂) (.app θ₁ θ₂)
  | all (x : V) {χ θ} : ReplacesSome φ ψ χ θ → ReplacesSome φ ψ (.all x χ) (.all x θ)
  | ex (x : V) {χ θ} : ReplacesSome φ ψ χ θ → ReplacesSome φ ψ (.ex x χ) (.ex x θ)

/-- `φ` is a subpattern of `χ` if and only if `χ = C.fill φ` for some single-hole context `C`. -/
theorem isSubpattern_iff_exists_context {φ χ : Pattern Sym V} :
    φ.IsSubpattern χ ↔ ∃ C : PatternContext Sym V, C.fill φ = χ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.hole, rfl⟩
    | neg _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.neg C, rfl⟩
    | imp_left _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.impLeft C _, rfl⟩
    | imp_right _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.impRight _ C, rfl⟩
    | and_left _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.andLeft C _, rfl⟩
    | and_right _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.andRight _ C, rfl⟩
    | or_left _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.orLeft C _, rfl⟩
    | or_right _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.orRight _ C, rfl⟩
    | app_left _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.appLeft C _, rfl⟩
    | app_right _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.appRight _ C, rfl⟩
    | all x _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.all x C, rfl⟩
    | ex x _ ih => obtain ⟨C, rfl⟩ := ih; exact ⟨.ex x C, rfl⟩
  · rintro ⟨C, rfl⟩
    induction C with
    | hole => exact .refl
    | neg _ ih => exact .neg ih
    | impLeft _ _ ih => exact .imp_left ih
    | impRight _ _ ih => exact .imp_right ih
    | andLeft _ _ ih => exact .and_left ih
    | andRight _ _ ih => exact .and_right ih
    | orLeft _ _ ih => exact .or_left ih
    | orRight _ _ ih => exact .or_right ih
    | appLeft _ _ ih => exact .app_left ih
    | appRight _ _ ih => exact .app_right ih
    | all x _ ih => exact .all x ih
    | ex x _ ih => exact .ex x ih

/-- `ReplacesOne φ ψ χ θ` holds if and only if `χ = C.fill φ` and `θ = C.fill ψ` for a common
context `C`. -/
theorem replacesOne_iff_exists_context {φ ψ χ θ : Pattern Sym V} :
    ReplacesOne φ ψ χ θ ↔ ∃ C : PatternContext Sym V, C.fill φ = χ ∧ C.fill ψ = θ := by
  constructor
  · intro h
    induction h with
    | here => exact ⟨.hole, rfl, rfl⟩
    | neg _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.neg C, rfl, rfl⟩
    | imp_left _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.impLeft C _, rfl, rfl⟩
    | imp_right _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.impRight _ C, rfl, rfl⟩
    | and_left _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.andLeft C _, rfl, rfl⟩
    | and_right _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.andRight _ C, rfl, rfl⟩
    | or_left _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.orLeft C _, rfl, rfl⟩
    | or_right _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.orRight _ C, rfl, rfl⟩
    | app_left _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.appLeft C _, rfl, rfl⟩
    | app_right _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.appRight _ C, rfl, rfl⟩
    | all x _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.all x C, rfl, rfl⟩
    | ex x _ ih => obtain ⟨C, rfl, rfl⟩ := ih; exact ⟨.ex x C, rfl, rfl⟩
  · rintro ⟨C, rfl, rfl⟩
    induction C with
    | hole => exact .here
    | neg _ ih => exact .neg ih
    | impLeft _ _ ih => exact .imp_left ih
    | impRight _ _ ih => exact .imp_right ih
    | andLeft _ _ ih => exact .and_left ih
    | andRight _ _ ih => exact .and_right ih
    | orLeft _ _ ih => exact .or_left ih
    | orRight _ _ ih => exact .or_right ih
    | appLeft _ _ ih => exact .app_left ih
    | appRight _ _ ih => exact .app_right ih
    | all x _ ih => exact .all x ih
    | ex x _ ih => exact .ex x ih

/-- Replacing a single occurrence is a special case of replacing one or more occurrences. -/
theorem ReplacesOne.replacesSome {φ ψ χ θ : Pattern Sym V} (h : ReplacesOne φ ψ χ θ) :
    ReplacesSome φ ψ χ θ := by
  induction h with
  | here => exact .here
  | neg _ ih => exact .neg ih
  | imp_left _ ih => exact .imp_left ih
  | imp_right _ ih => exact .imp_right ih
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | app_left _ ih => exact .app_left ih
  | app_right _ ih => exact .app_right ih
  | all x _ ih => exact .all x ih
  | ex x _ ih => exact .ex x ih

/-- If `θ` is obtained from `χ` by replacing one or more occurrences of `φ` with `ψ`, then `φ` is a
subpattern of `χ`. -/
theorem ReplacesSome.isSubpattern {φ ψ χ θ : Pattern Sym V} (h : ReplacesSome φ ψ χ θ) :
    φ.IsSubpattern χ := by
  induction h with
  | here => exact .refl
  | neg _ ih => exact .neg ih
  | imp_left _ ih | imp_both _ _ ih _ => exact .imp_left ih
  | imp_right _ ih => exact .imp_right ih
  | and_left _ ih | and_both _ _ ih _ => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih | or_both _ _ ih _ => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | app_left _ ih | app_both _ _ ih _ => exact .app_left ih
  | app_right _ ih => exact .app_right ih
  | all x _ ih => exact .all x ih
  | ex x _ ih => exact .ex x ih

/-- Single-occurrence replacement implies `φ` is a subpattern of `χ`. -/
theorem ReplacesOne.isSubpattern {φ ψ χ θ : Pattern Sym V} (h : ReplacesOne φ ψ χ θ) :
    φ.IsSubpattern χ :=
  h.replacesSome.isSubpattern

end Pattern

/-- A binary relation `R` on `Pattern Sym V` is a pattern congruence if it is unary-compatible with
negation, implication, conjunction, disjunction, application, and universal/existential
quantification. -/
structure IsPatternCongruence (R : Pattern Sym V → Pattern Sym V → Prop) : Prop where
  /-- Compatibility with negation. -/
  neg : ∀ {φ ψ}, R φ ψ → R (.neg φ) (.neg ψ)
  /-- Left compatibility with implication. -/
  imp_left : ∀ {φ ψ χ}, R φ ψ → R (.imp φ χ) (.imp ψ χ)
  /-- Right compatibility with implication. -/
  imp_right : ∀ {φ ψ χ}, R φ ψ → R (.imp χ φ) (.imp χ ψ)
  /-- Left compatibility with conjunction. -/
  and_left : ∀ {φ ψ χ}, R φ ψ → R (.and φ χ) (.and ψ χ)
  /-- Right compatibility with conjunction. -/
  and_right : ∀ {φ ψ χ}, R φ ψ → R (.and χ φ) (.and χ ψ)
  /-- Left compatibility with disjunction. -/
  or_left : ∀ {φ ψ χ}, R φ ψ → R (.or φ χ) (.or ψ χ)
  /-- Right compatibility with disjunction. -/
  or_right : ∀ {φ ψ χ}, R φ ψ → R (.or χ φ) (.or χ ψ)
  /-- Left compatibility with application. -/
  app_left : ∀ {φ ψ χ}, R φ ψ → R (.app φ χ) (.app ψ χ)
  /-- Right compatibility with application. -/
  app_right : ∀ {φ ψ χ}, R φ ψ → R (.app χ φ) (.app χ ψ)
  /-- Compatibility with universal quantification. -/
  all : ∀ (x : V) {φ ψ}, R φ ψ → R (.all x φ) (.all x ψ)
  /-- Compatibility with existential quantification. -/
  ex : ∀ (x : V) {φ ψ}, R φ ψ → R (.ex x φ) (.ex x ψ)

namespace IsPatternCongruence

/-- Abstract replacement theorem for contexts: any pattern congruence is preserved by plugging into
any single-hole `PatternContext`. -/
theorem fill {R : Pattern Sym V → Pattern Sym V → Prop} (hR : IsPatternCongruence R)
    (C : PatternContext Sym V) {φ ψ : Pattern Sym V} (h : R φ ψ) :
    R (C.fill φ) (C.fill ψ) := by
  induction C with
  | hole => exact h
  | neg _ ih => exact hR.neg ih
  | impLeft _ _ ih => exact hR.imp_left ih
  | impRight _ _ ih => exact hR.imp_right ih
  | andLeft _ _ ih => exact hR.and_left ih
  | andRight _ _ ih => exact hR.and_right ih
  | orLeft _ _ ih => exact hR.or_left ih
  | orRight _ _ ih => exact hR.or_right ih
  | appLeft _ _ ih => exact hR.app_left ih
  | appRight _ _ ih => exact hR.app_right ih
  | all x _ ih => exact hR.all x ih
  | ex x _ ih => exact hR.ex x ih

/-- Single-occurrence replacement preserves any pattern congruence. -/
theorem replacesOne {R : Pattern Sym V → Pattern Sym V → Prop} (hR : IsPatternCongruence R)
    {φ ψ χ θ : Pattern Sym V} (hrep : Pattern.ReplacesOne φ ψ χ θ) (h : R φ ψ) :
    R χ θ := by
  obtain ⟨C, rfl, rfl⟩ := Pattern.replacesOne_iff_exists_context.mp hrep
  exact hR.fill C h

/-- Multi-occurrence replacement theorem: any transitive pattern congruence is preserved by
replacing one or more occurrences of `φ` in `χ` with `ψ`. -/
theorem replacesSome {R : Pattern Sym V → Pattern Sym V → Prop} (hR : IsPatternCongruence R)
    (htrans : ∀ {α β γ}, R α β → R β γ → R α γ) {φ ψ χ θ : Pattern Sym V}
    (hrep : Pattern.ReplacesSome φ ψ χ θ) (h : R φ ψ) : R χ θ := by
  induction hrep with
  | here => exact h
  | neg _ ih => exact hR.neg ih
  | imp_left _ ih => exact hR.imp_left ih
  | imp_right _ ih => exact hR.imp_right ih
  | imp_both _ _ ih₁ ih₂ => exact htrans (hR.imp_left ih₁) (hR.imp_right ih₂)
  | and_left _ ih => exact hR.and_left ih
  | and_right _ ih => exact hR.and_right ih
  | and_both _ _ ih₁ ih₂ => exact htrans (hR.and_left ih₁) (hR.and_right ih₂)
  | or_left _ ih => exact hR.or_left ih
  | or_right _ ih => exact hR.or_right ih
  | or_both _ _ ih₁ ih₂ => exact htrans (hR.or_left ih₁) (hR.or_right ih₂)
  | app_left _ ih => exact hR.app_left ih
  | app_right _ ih => exact hR.app_right ih
  | app_both _ _ ih₁ ih₂ => exact htrans (hR.app_left ih₁) (hR.app_right ih₂)
  | all x _ ih => exact hR.all x ih
  | ex x _ ih => exact hR.ex x ih

end IsPatternCongruence

end Contexts

section HilbertCalculi

variable {Sym : Type v} {V : Type u}

/-- An instance of a finitary Hilbert-style inference rule over patterns, consisting of a finite
list of premise patterns and a conclusion pattern. -/
@[ext]
structure DeductionRule (Sym : Type v) (V : Type u) : Type (max u v) where
  /-- Finite list of premise patterns. -/
  premises : List (Pattern Sym V)
  /-- Conclusion pattern inferred from the premises. -/
  conclusion : Pattern Sym V

/-- Closure of a pattern set `T` under a set `R` of finitary deduction-rule instances. -/
def IsClosedUnderRules (T : Set (Pattern Sym V)) (R : Set (DeductionRule Sym V)) : Prop :=
  ∀ r ∈ R, (∀ p ∈ r.premises, p ∈ T) → r.conclusion ∈ T

/-- An abstract Hilbert-style deductive calculus `(axioms, rules)` over `Pattern Sym V`. -/
@[ext]
structure HilbertCalculus (Sym : Type v) (V : Type u) : Type (max u v) where
  /-- Set of axiom instances of the calculus. -/
  axioms : Set (Pattern Sym V)
  /-- Set of deduction-rule instances of the calculus. -/
  rules : Set (DeductionRule Sym V)

namespace HilbertCalculus

/-- Provability `S.Provable Γ φ` (`Γ ⊢_S φ`) of a pattern `φ` from a set of hypothesis patterns `Γ`
in the Hilbert calculus `S`. -/
inductive Provable (S : HilbertCalculus Sym V) (Γ : Set (Pattern Sym V)) : Pattern Sym V → Prop
  /-- Hypothesis rule: every `φ ∈ Γ` is `Γ`-provable. -/
  | hyp {φ : Pattern Sym V} : φ ∈ Γ → S.Provable Γ φ
  /-- Axiom rule: every `φ ∈ S.axioms` is `Γ`-provable. -/
  | ax {φ : Pattern Sym V} : φ ∈ S.axioms → S.Provable Γ φ
  /-- Inference step: if `r ∈ S.rules` and all premises of `r` are `Γ`-provable, then `r.conclusion`
  is `Γ`-provable. -/
  | rule {r : DeductionRule Sym V} :
      r ∈ S.rules → (∀ p ∈ r.premises, S.Provable Γ p) → S.Provable Γ r.conclusion

/-- Monotonicity of provability in the hypothesis set `Γ`. -/
theorem Provable.mono {S : HilbertCalculus Sym V} {Γ Δ : Set (Pattern Sym V)} (hΓΔ : Γ ⊆ Δ)
    {φ : Pattern Sym V} (h : S.Provable Γ φ) : S.Provable Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hΓΔ hmem)
  | ax hax => exact .ax hax
  | rule hr _ ih => exact .rule hr ih

/-- Cut / transitivity of Hilbert provability: if `Δ ⊢_S φ` and every hypothesis in `Δ` is
`Γ`-provable, then `Γ ⊢_S φ`. -/
theorem Provable.cut {S : HilbertCalculus Sym V} {Γ Δ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (hΔ : S.Provable Δ φ) (hΓ : ∀ δ ∈ Δ, S.Provable Γ δ) : S.Provable Γ φ := by
  induction hΔ with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact .ax hax
  | rule hr _ ih => exact .rule hr ih

/-- For every hypothesis set `Γ`, the set `{φ | S.Provable Γ φ}` of `Γ`-theorems is closed under
`S.rules`. -/
theorem isClosedUnderRules_provable (S : HilbertCalculus Sym V) (Γ : Set (Pattern Sym V)) :
    IsClosedUnderRules {φ | S.Provable Γ φ} S.rules :=
  fun _ hr hprem ↦ .rule hr hprem

/-- Hilbert calculus `S₁` is weaker than (or equal in deductive strength to) `S₂`, written
`S₁ ≲ S₂`, if every `Γ`-theorem of `S₁` is a `Γ`-theorem of `S₂` for all hypothesis sets `Γ`. -/
def IsWeakerThan (S₁ S₂ : HilbertCalculus Sym V) : Prop :=
  ∀ (Γ : Set (Pattern Sym V)) (φ : Pattern Sym V), S₁.Provable Γ φ → S₂.Provable Γ φ

/-- Hilbert calculi `S₁` and `S₂` are deductively equivalent (`S₁ ∼ S₂`) if they have the same
`Γ`-theorems for all hypothesis sets `Γ`. -/
def IsEquivCalculus (S₁ S₂ : HilbertCalculus Sym V) : Prop :=
  ∀ (Γ : Set (Pattern Sym V)) (φ : Pattern Sym V), S₁.Provable Γ φ ↔ S₂.Provable Γ φ

theorem isWeakerThan_def (S₁ S₂ : HilbertCalculus Sym V) :
    S₁.IsWeakerThan S₂ = ∀ Γ φ, S₁.Provable Γ φ → S₂.Provable Γ φ := by rfl

theorem isEquivCalculus_def (S₁ S₂ : HilbertCalculus Sym V) :
    S₁.IsEquivCalculus S₂ = ∀ Γ φ, S₁.Provable Γ φ ↔ S₂.Provable Γ φ := by rfl

/-- Reflexivity of `IsWeakerThan`. -/
theorem IsWeakerThan.refl (S : HilbertCalculus Sym V) : S.IsWeakerThan S :=
  fun _ _ h ↦ h

/-- Transitivity of `IsWeakerThan`. -/
theorem IsWeakerThan.trans {S₁ S₂ S₃ : HilbertCalculus Sym V} (h₁₂ : S₁.IsWeakerThan S₂)
    (h₂₃ : S₂.IsWeakerThan S₃) : S₁.IsWeakerThan S₃ :=
  fun Γ φ h ↦ h₂₃ Γ φ (h₁₂ Γ φ h)

/-- Monotonicity with respect to axiom and rule inclusion. -/
theorem IsWeakerThan.of_subset {S₁ S₂ : HilbertCalculus Sym V} (hax : S₁.axioms ⊆ S₂.axioms)
    (hrules : S₁.rules ⊆ S₂.rules) : S₁.IsWeakerThan S₂ := by
  intro Γ φ h
  induction h with
  | hyp hmem => exact .hyp hmem
  | ax ha => exact .ax (hax ha)
  | rule hr _ ih => exact .rule (hrules hr) ih

/-- Criterion for `S₁.IsWeakerThan S₂`: if every axiom of `S₁` is `∅`-provable in `S₂` and for
every `Γ` the set `{φ | S₂.Provable Γ φ}` is closed under `S₁.rules`, then `S₁.IsWeakerThan S₂`. -/
theorem IsWeakerThan.of_axioms_and_rules {S₁ S₂ : HilbertCalculus Sym V}
    (hax : ∀ φ ∈ S₁.axioms, S₂.Provable ∅ φ)
    (hrules : ∀ Γ : Set (Pattern Sym V), IsClosedUnderRules {φ | S₂.Provable Γ φ} S₁.rules) :
    S₁.IsWeakerThan S₂ := by
  intro Γ φ h
  induction h with
  | hyp hmem => exact .hyp hmem
  | ax ha => exact (hax _ ha).mono (Set.empty_subset Γ)
  | rule hr _ ih => exact hrules Γ _ hr ih

/-- Two Hilbert calculi are deductively equivalent if and only if each is weaker than the other. -/
theorem isEquivCalculus_iff_isWeakerThan_and_isWeakerThan {S₁ S₂ : HilbertCalculus Sym V} :
    S₁.IsEquivCalculus S₂ ↔ S₁.IsWeakerThan S₂ ∧ S₂.IsWeakerThan S₁ := by
  constructor
  · intro h
    exact ⟨fun Γ φ hp ↦ (h Γ φ).mp hp, fun Γ φ hp ↦ (h Γ φ).mpr hp⟩
  · rintro ⟨h₁₂, h₂₁⟩ Γ φ
    exact ⟨h₁₂ Γ φ, h₂₁ Γ φ⟩

end HilbertCalculus

end HilbertCalculi

end MatchingLogic
