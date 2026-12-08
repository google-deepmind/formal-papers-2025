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

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Basic

/-!
# Syntax, Variable Sets, and Derived Connectives of Applicative Matching Logic

Universe-polymorphic syntax of first-order applicative matching logic over an arbitrary symbol
signature `Sym : Type v` and element-variable carrier `V : Type u`, together with syntactic size,
free, bound, and occurring element-variable sets, finiteness and fresh-variable lemmas, atomic and
quantifier-free predicates, sentences, and derived connectives (`iff`, `definedness`, `totality`,
`definedEq`, `memPat`, and `forallList`).

## Main declarations

- `MatchingLogic.Pattern`: patterns built from element variables, signature symbols, `⊥`, `¬`,
  `→`, `∧`, `∨`, binary application `·`, `∀`, and `∃`.
- `MatchingLogic.Pattern.freeVars`, `MatchingLogic.Pattern.boundVars`,
  `MatchingLogic.Pattern.vars`: free, bound, and occurring element-variable sets, finiteness
  theorems, and fresh-variable existence over `[Infinite V]`.
- `MatchingLogic.Pattern.IsAtomic`, `MatchingLogic.Pattern.IsQuantifierFree`,
  `MatchingLogic.Pattern.IsSentence`: syntactic classification predicates.
- `MatchingLogic.Pattern.iff`, `MatchingLogic.Pattern.definedness`,
  `MatchingLogic.Pattern.totality`, `MatchingLogic.Pattern.definedEq`,
  `MatchingLogic.Pattern.memPat`, `MatchingLogic.Pattern.forallList`: derived connectives and
  their variable-set characterizations, proved under standard Lean axioms.
-/

public section

universe u v

namespace MatchingLogic

/-- Patterns of first-order applicative matching logic over symbol signature `Sym` and element
variable carrier `V`. -/
inductive Pattern (Sym : Type v) (V : Type u) : Type (max u v)
  /-- Element variable pattern `x`. -/
  | var : V → Pattern Sym V
  /-- Constant/symbol pattern `σ ∈ Sym`. -/
  | sym : Sym → Pattern Sym V
  /-- Falsum pattern `⊥`. -/
  | bot : Pattern Sym V
  /-- Negation pattern `¬ φ`. -/
  | neg : Pattern Sym V → Pattern Sym V
  /-- Implication pattern `φ → ψ`. -/
  | imp : Pattern Sym V → Pattern Sym V → Pattern Sym V
  /-- Conjunction pattern `φ ∧ ψ`. -/
  | and : Pattern Sym V → Pattern Sym V → Pattern Sym V
  /-- Disjunction pattern `φ ∨ ψ`. -/
  | or : Pattern Sym V → Pattern Sym V → Pattern Sym V
  /-- Binary application pattern `φ · ψ`. -/
  | app : Pattern Sym V → Pattern Sym V → Pattern Sym V
  /-- Universal quantification pattern `∀ x, φ`. -/
  | all : V → Pattern Sym V → Pattern Sym V
  /-- Existential quantification pattern `∃ x, φ`. -/
  | ex : V → Pattern Sym V → Pattern Sym V

namespace Pattern

section BasicSyntax

variable {Sym : Type v} {V : Type u}

/-- Syntactic tree size (node count) of an applicative matching logic pattern. -/
def size : Pattern Sym V → ℕ
  | .var _ => 1
  | .sym _ => 1
  | .bot => 1
  | .neg φ => φ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .app φ ψ => φ.size + ψ.size + 1
  | .all _ φ => φ.size + 1
  | .ex _ φ => φ.size + 1

@[simp, grind =] theorem size_var (x : V) : (var x : Pattern Sym V).size = 1 := by rfl

@[simp, grind =] theorem size_sym (σ : Sym) : (sym σ : Pattern Sym V).size = 1 := by rfl

@[simp, grind =] theorem size_bot : (bot : Pattern Sym V).size = 1 := by rfl

@[simp, grind =] theorem size_neg (φ : Pattern Sym V) : φ.neg.size = φ.size + 1 := by rfl

@[simp, grind =]
theorem size_imp (φ ψ : Pattern Sym V) : (φ.imp ψ).size = φ.size + ψ.size + 1 := by rfl

@[simp, grind =]
theorem size_and (φ ψ : Pattern Sym V) : (φ.and ψ).size = φ.size + ψ.size + 1 := by rfl

@[simp, grind =]
theorem size_or (φ ψ : Pattern Sym V) : (φ.or ψ).size = φ.size + ψ.size + 1 := by rfl

@[simp, grind =]
theorem size_app (φ ψ : Pattern Sym V) : (φ.app ψ).size = φ.size + ψ.size + 1 := by rfl

@[simp, grind =]
theorem size_all (x : V) (φ : Pattern Sym V) : (all x φ).size = φ.size + 1 := by rfl

@[simp, grind =]
theorem size_ex (x : V) (φ : Pattern Sym V) : (ex x φ).size = φ.size + 1 := by rfl

/-- Every pattern has strictly positive syntactic size. -/
theorem size_pos (φ : Pattern Sym V) : 0 < φ.size := by
  cases φ <;> simp

/-- Set of element variables occurring free in a pattern. -/
def freeVars : Pattern Sym V → Set V
  | .var x => {x}
  | .sym _ => ∅
  | .bot => ∅
  | .neg φ => φ.freeVars
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .app φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ => φ.freeVars \ {x}
  | .ex x φ => φ.freeVars \ {x}

@[simp, grind =] theorem freeVars_var (x : V) : (var x : Pattern Sym V).freeVars = {x} := by rfl

@[simp, grind =] theorem freeVars_sym (σ : Sym) : (sym σ : Pattern Sym V).freeVars = ∅ := by rfl

@[simp, grind =] theorem freeVars_bot : (bot : Pattern Sym V).freeVars = ∅ := by rfl

@[simp, grind =] theorem freeVars_neg (φ : Pattern Sym V) : φ.neg.freeVars = φ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_imp (φ ψ : Pattern Sym V) : (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_and (φ ψ : Pattern Sym V) : (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_or (φ ψ : Pattern Sym V) : (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_app (φ ψ : Pattern Sym V) : (φ.app ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp, grind =]
theorem freeVars_all (x : V) (φ : Pattern Sym V) : (all x φ).freeVars = φ.freeVars \ {x} := by rfl

@[simp, grind =]
theorem freeVars_ex (x : V) (φ : Pattern Sym V) : (ex x φ).freeVars = φ.freeVars \ {x} := by rfl

/-- Set of element variables occurring as quantifier binders in a pattern. -/
def boundVars : Pattern Sym V → Set V
  | .var _ => ∅
  | .sym _ => ∅
  | .bot => ∅
  | .neg φ => φ.boundVars
  | .imp φ ψ => φ.boundVars ∪ ψ.boundVars
  | .and φ ψ => φ.boundVars ∪ ψ.boundVars
  | .or φ ψ => φ.boundVars ∪ ψ.boundVars
  | .app φ ψ => φ.boundVars ∪ ψ.boundVars
  | .all x φ => insert x φ.boundVars
  | .ex x φ => insert x φ.boundVars

@[simp, grind =] theorem boundVars_var (x : V) : (var x : Pattern Sym V).boundVars = ∅ := by rfl

@[simp, grind =] theorem boundVars_sym (σ : Sym) : (sym σ : Pattern Sym V).boundVars = ∅ := by rfl

@[simp, grind =] theorem boundVars_bot : (bot : Pattern Sym V).boundVars = ∅ := by rfl

@[simp, grind =]
theorem boundVars_neg (φ : Pattern Sym V) : φ.neg.boundVars = φ.boundVars := by rfl

@[simp, grind =]
theorem boundVars_imp (φ ψ : Pattern Sym V) :
    (φ.imp ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rfl

@[simp, grind =]
theorem boundVars_and (φ ψ : Pattern Sym V) :
    (φ.and ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rfl

@[simp, grind =]
theorem boundVars_or (φ ψ : Pattern Sym V) :
    (φ.or ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rfl

@[simp, grind =]
theorem boundVars_app (φ ψ : Pattern Sym V) :
    (φ.app ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by rfl

@[simp, grind =]
theorem boundVars_all (x : V) (φ : Pattern Sym V) :
    (all x φ).boundVars = insert x φ.boundVars := by rfl

@[simp, grind =]
theorem boundVars_ex (x : V) (φ : Pattern Sym V) :
    (ex x φ).boundVars = insert x φ.boundVars := by rfl

/-- Set of all element variables occurring (free or bound) in a pattern. -/
def vars : Pattern Sym V → Set V
  | .var x => {x}
  | .sym _ => ∅
  | .bot => ∅
  | .neg φ => φ.vars
  | .imp φ ψ => φ.vars ∪ ψ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .or φ ψ => φ.vars ∪ ψ.vars
  | .app φ ψ => φ.vars ∪ ψ.vars
  | .all x φ => insert x φ.vars
  | .ex x φ => insert x φ.vars

@[simp, grind =] theorem vars_var (x : V) : (var x : Pattern Sym V).vars = {x} := by rfl

@[simp, grind =] theorem vars_sym (σ : Sym) : (sym σ : Pattern Sym V).vars = ∅ := by rfl

@[simp, grind =] theorem vars_bot : (bot : Pattern Sym V).vars = ∅ := by rfl

@[simp, grind =] theorem vars_neg (φ : Pattern Sym V) : φ.neg.vars = φ.vars := by rfl

@[simp, grind =]
theorem vars_imp (φ ψ : Pattern Sym V) : (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp, grind =]
theorem vars_and (φ ψ : Pattern Sym V) : (φ.and ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp, grind =]
theorem vars_or (φ ψ : Pattern Sym V) : (φ.or ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp, grind =]
theorem vars_app (φ ψ : Pattern Sym V) : (φ.app ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp, grind =]
theorem vars_all (x : V) (φ : Pattern Sym V) : (all x φ).vars = insert x φ.vars := by rfl

@[simp, grind =]
theorem vars_ex (x : V) (φ : Pattern Sym V) : (ex x φ).vars = insert x φ.vars := by rfl

/-- The set of variables occurring in `φ` equals `φ.freeVars ∪ φ.boundVars`. -/
theorem vars_eq_freeVars_union_boundVars (φ : Pattern Sym V) :
    φ.vars = φ.freeVars ∪ φ.boundVars := by
  induction φ with
  | var _ | sym _ | bot => simp
  | neg _ ih => exact ih
  | imp _ _ ihφ ihψ | and _ _ ihφ ihψ | or _ _ ihφ ihψ | app _ _ ihφ ihψ =>
      ext z
      simp [ihφ, ihψ, or_left_comm, or_assoc]
  | all x _ ih | ex x _ ih =>
      ext z
      by_cases hzx : z = x <;> simp [ih, hzx]

/-- Every free variable of a pattern occurs in the pattern. -/
theorem freeVars_subset_vars (φ : Pattern Sym V) : φ.freeVars ⊆ φ.vars := by
  rw [vars_eq_freeVars_union_boundVars]
  exact Set.subset_union_left

/-- Every bound variable of a pattern occurs in the pattern. -/
theorem boundVars_subset_vars (φ : Pattern Sym V) : φ.boundVars ⊆ φ.vars := by
  rw [vars_eq_freeVars_union_boundVars]
  exact Set.subset_union_right

/-- If `x` does not occur in `φ`, then `x` does not occur free in `φ`. -/
theorem notMem_freeVars_of_notMem_vars {x : V} {φ : Pattern Sym V} (h : x ∉ φ.vars) :
    x ∉ φ.freeVars :=
  fun hx ↦ h (φ.freeVars_subset_vars hx)

/-- If `x` does not occur in `φ`, then `x` does not occur bound in `φ`. -/
theorem notMem_boundVars_of_notMem_vars {x : V} {φ : Pattern Sym V} (h : x ∉ φ.vars) :
    x ∉ φ.boundVars :=
  fun hx ↦ h (φ.boundVars_subset_vars hx)

/-- The set of element variables occurring in a pattern is finite. -/
theorem finite_vars (φ : Pattern Sym V) : φ.vars.Finite := by
  induction φ with
  | var _ => exact Set.finite_singleton _
  | sym _ | bot => exact Set.finite_empty
  | neg _ ih => exact ih
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      exact ih₁.union ih₂
  | all _ _ ih | ex _ _ ih => exact ih.insert _

/-- The set of free variables of a pattern is finite. -/
theorem finite_freeVars (φ : Pattern Sym V) : φ.freeVars.Finite :=
  φ.finite_vars.subset φ.freeVars_subset_vars

/-- The set of bound variables of a pattern is finite. -/
theorem finite_boundVars (φ : Pattern Sym V) : φ.boundVars.Finite :=
  φ.finite_vars.subset φ.boundVars_subset_vars

/-- Over an infinite variable supply, every finite variable set misses at least one variable. -/
theorem exists_fresh_var [Infinite V] (s : Set V) (hs : s.Finite) : ∃ z : V, z ∉ s := by
  by_contra h
  push Not at h
  have htop : s = Set.univ := Set.eq_univ_of_forall h
  rw [htop] at hs
  exact Set.infinite_univ hs

/-- Over an infinite variable supply, for any pattern `φ` and finite avoidance set `extra`, there
exists a fresh variable not occurring in `φ` and outside `extra`. -/
theorem exists_fresh_for_pattern [Infinite V] (φ : Pattern Sym V) (extra : Set V)
    (hextra : extra.Finite) : ∃ z : V, z ∉ φ.vars ∧ z ∉ extra := by
  obtain ⟨z, hz⟩ := exists_fresh_var (φ.vars ∪ extra) (φ.finite_vars.union hextra)
  exact ⟨z, fun h₁ ↦ hz (Or.inl h₁), fun h₂ ↦ hz (Or.inr h₂)⟩

/-- Predicate singling out atomic patterns (`var`, `sym`, or `bot`). -/
def IsAtomic : Pattern Sym V → Prop
  | .var _ | .sym _ | .bot => True
  | .neg _ | .imp _ _ | .and _ _ | .or _ _ | .app _ _ | .all _ _ | .ex _ _ => False

@[simp] theorem isAtomic_var (x : V) : (var x : Pattern Sym V).IsAtomic := by trivial

@[simp] theorem isAtomic_sym (σ : Sym) : (sym σ : Pattern Sym V).IsAtomic := by trivial

@[simp] theorem isAtomic_bot : (bot : Pattern Sym V).IsAtomic := by trivial

@[simp] theorem not_isAtomic_neg (φ : Pattern Sym V) : ¬ φ.neg.IsAtomic := by intro h; exact h

@[simp]
theorem not_isAtomic_imp (φ ψ : Pattern Sym V) : ¬ (φ.imp ψ).IsAtomic := by intro h; exact h

@[simp]
theorem not_isAtomic_and (φ ψ : Pattern Sym V) : ¬ (φ.and ψ).IsAtomic := by intro h; exact h

@[simp]
theorem not_isAtomic_or (φ ψ : Pattern Sym V) : ¬ (φ.or ψ).IsAtomic := by intro h; exact h

@[simp]
theorem not_isAtomic_app (φ ψ : Pattern Sym V) : ¬ (φ.app ψ).IsAtomic := by intro h; exact h

@[simp]
theorem not_isAtomic_all (x : V) (φ : Pattern Sym V) : ¬ (all x φ).IsAtomic := by intro h; exact h

@[simp]
theorem not_isAtomic_ex (x : V) (φ : Pattern Sym V) : ¬ (ex x φ).IsAtomic := by intro h; exact h

/-- An atomic pattern in which `x` occurs free is necessarily `.var x`. -/
theorem eq_var_of_isAtomic_of_mem_freeVars {φ : Pattern Sym V} {x : V} (hatom : φ.IsAtomic)
    (hx : x ∈ φ.freeVars) : φ = .var x := by
  cases φ <;> simp_all

/-- Predicate singling out quantifier-free patterns (containing no `∀` or `∃`). -/
def IsQuantifierFree : Pattern Sym V → Prop
  | .var _ | .sym _ | .bot => True
  | .neg φ => φ.IsQuantifierFree
  | .imp φ ψ | .and φ ψ | .or φ ψ | .app φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | .all _ _ | .ex _ _ => False

@[simp]
theorem isQuantifierFree_var (x : V) : (var x : Pattern Sym V).IsQuantifierFree := by trivial

@[simp]
theorem isQuantifierFree_sym (σ : Sym) : (sym σ : Pattern Sym V).IsQuantifierFree := by trivial

@[simp] theorem isQuantifierFree_bot : (bot : Pattern Sym V).IsQuantifierFree := by trivial

@[simp, grind =]
theorem isQuantifierFree_neg (φ : Pattern Sym V) :
    φ.neg.IsQuantifierFree ↔ φ.IsQuantifierFree := by rfl

@[simp, grind =]
theorem isQuantifierFree_imp (φ ψ : Pattern Sym V) :
    (φ.imp ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := by rfl

@[simp, grind =]
theorem isQuantifierFree_and (φ ψ : Pattern Sym V) :
    (φ.and ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := by rfl

@[simp, grind =]
theorem isQuantifierFree_or (φ ψ : Pattern Sym V) :
    (φ.or ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := by rfl

@[simp, grind =]
theorem isQuantifierFree_app (φ ψ : Pattern Sym V) :
    (φ.app ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := by rfl

@[simp]
theorem not_isQuantifierFree_all (x : V) (φ : Pattern Sym V) : ¬ (all x φ).IsQuantifierFree := by
  intro h; exact h

@[simp]
theorem not_isQuantifierFree_ex (x : V) (φ : Pattern Sym V) : ¬ (ex x φ).IsQuantifierFree := by
  intro h; exact h

/-- A pattern is quantifier-free if and only if its bound-variable set is empty. -/
theorem isQuantifierFree_iff_boundVars_eq_empty {φ : Pattern Sym V} :
    φ.IsQuantifierFree ↔ φ.boundVars = ∅ := by
  induction φ with
  | var _ | sym _ | bot => simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp [ih₁, ih₂]
  | all x _ _ | ex x _ _ =>
      simp only [not_isQuantifierFree_all, not_isQuantifierFree_ex, boundVars_all, boundVars_ex,
        false_iff]
      intro h
      exact Set.notMem_empty x (h ▸ Set.mem_insert x _)

/-- A pattern is a sentence (closed pattern) if it has no free element variables. -/
def IsSentence (φ : Pattern Sym V) : Prop :=
  φ.freeVars = ∅

theorem isSentence_def (φ : Pattern Sym V) : φ.IsSentence = (φ.freeVars = ∅) := by rfl

@[simp, grind =]
theorem isSentence_iff {φ : Pattern Sym V} : φ.IsSentence ↔ φ.freeVars = ∅ := by rfl

/-- Derived equivalence connective `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Pattern Sym V) : Pattern Sym V :=
  .and (.imp φ ψ) (.imp ψ φ)

theorem iff_def (φ ψ : Pattern Sym V) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := by rfl

@[simp, grind =]
theorem freeVars_iff (φ ψ : Pattern Sym V) : (φ.iff ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  ext z; simp [iff_def]

@[simp, grind =]
theorem boundVars_iff (φ ψ : Pattern Sym V) : (φ.iff ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by
  ext z; simp [iff_def]

@[simp, grind =]
theorem vars_iff (φ ψ : Pattern Sym V) : (φ.iff ψ).vars = φ.vars ∪ ψ.vars := by
  ext z; simp [iff_def]

/-- Definedness pattern `⌈φ⌉ := DEF · φ` with respect to a distinguished symbol `defSym : Sym`. -/
def definedness (defSym : Sym) (φ : Pattern Sym V) : Pattern Sym V :=
  .app (.sym defSym) φ

theorem definedness_def (defSym : Sym) (φ : Pattern Sym V) :
    definedness defSym φ = .app (.sym defSym) φ := by rfl

@[simp, grind =]
theorem freeVars_definedness (defSym : Sym) (φ : Pattern Sym V) :
    (definedness defSym φ).freeVars = φ.freeVars := by
  simp [definedness_def]

@[simp, grind =]
theorem boundVars_definedness (defSym : Sym) (φ : Pattern Sym V) :
    (definedness defSym φ).boundVars = φ.boundVars := by
  simp [definedness_def]

@[simp, grind =]
theorem vars_definedness (defSym : Sym) (φ : Pattern Sym V) :
    (definedness defSym φ).vars = φ.vars := by
  simp [definedness_def]

/-- Totality pattern `⌊φ⌋ := ¬ ⌈¬ φ⌉` with respect to `defSym : Sym`. -/
def totality (defSym : Sym) (φ : Pattern Sym V) : Pattern Sym V :=
  .neg (definedness defSym (.neg φ))

theorem totality_def (defSym : Sym) (φ : Pattern Sym V) :
    totality defSym φ = .neg (definedness defSym (.neg φ)) := by rfl

@[simp, grind =]
theorem freeVars_totality (defSym : Sym) (φ : Pattern Sym V) :
    (totality defSym φ).freeVars = φ.freeVars := by
  simp [totality_def]

@[simp, grind =]
theorem boundVars_totality (defSym : Sym) (φ : Pattern Sym V) :
    (totality defSym φ).boundVars = φ.boundVars := by
  simp [totality_def]

@[simp, grind =]
theorem vars_totality (defSym : Sym) (φ : Pattern Sym V) :
    (totality defSym φ).vars = φ.vars := by
  simp [totality_def]

/-- Defined equality pattern `(φ =_def ψ) := ⌊φ ↔ ψ⌋` with respect to `defSym : Sym`. -/
def definedEq (defSym : Sym) (φ ψ : Pattern Sym V) : Pattern Sym V :=
  totality defSym (φ.iff ψ)

theorem definedEq_def (defSym : Sym) (φ ψ : Pattern Sym V) :
    definedEq defSym φ ψ = totality defSym (φ.iff ψ) := by rfl

@[simp, grind =]
theorem freeVars_definedEq (defSym : Sym) (φ ψ : Pattern Sym V) :
    (definedEq defSym φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [definedEq_def]

@[simp, grind =]
theorem boundVars_definedEq (defSym : Sym) (φ ψ : Pattern Sym V) :
    (definedEq defSym φ ψ).boundVars = φ.boundVars ∪ ψ.boundVars := by
  simp [definedEq_def]

@[simp, grind =]
theorem vars_definedEq (defSym : Sym) (φ ψ : Pattern Sym V) :
    (definedEq defSym φ ψ).vars = φ.vars ∪ ψ.vars := by
  simp [definedEq_def]

/-- Derived membership pattern `(x ∈ φ) := ⌈x ∧ φ⌉` with respect to `defSym : Sym`. -/
def memPat (defSym : Sym) (x : V) (φ : Pattern Sym V) : Pattern Sym V :=
  definedness defSym (.and (.var x) φ)

theorem memPat_def (defSym : Sym) (x : V) (φ : Pattern Sym V) :
    memPat defSym x φ = definedness defSym (.and (.var x) φ) := by rfl

@[simp, grind =]
theorem freeVars_memPat (defSym : Sym) (x : V) (φ : Pattern Sym V) :
    (memPat defSym x φ).freeVars = insert x φ.freeVars := by
  simp [memPat_def, Set.singleton_union]

@[simp, grind =]
theorem boundVars_memPat (defSym : Sym) (x : V) (φ : Pattern Sym V) :
    (memPat defSym x φ).boundVars = φ.boundVars := by
  simp [memPat_def]

@[simp, grind =]
theorem vars_memPat (defSym : Sym) (x : V) (φ : Pattern Sym V) :
    (memPat defSym x φ).vars = insert x φ.vars := by
  simp [memPat_def, Set.singleton_union]

/-- Iterated universal quantification `∀ x₁ ... ∀ xₙ, φ` over a list of element variables. -/
def forallList : List V → Pattern Sym V → Pattern Sym V
  | [], φ => φ
  | x :: xs, φ => .all x (forallList xs φ)

@[simp, grind =]
theorem forallList_nil (φ : Pattern Sym V) : forallList [] φ = φ := by rfl

@[simp, grind =]
theorem forallList_cons (x : V) (xs : List V) (φ : Pattern Sym V) :
    forallList (x :: xs) φ = .all x (forallList xs φ) := by rfl

@[simp, grind =]
theorem freeVars_forallList (xs : List V) (φ : Pattern Sym V) :
    (forallList xs φ).freeVars = φ.freeVars \ {z | z ∈ xs} := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      ext z
      simp [ih]
      tauto

@[simp, grind =]
theorem boundVars_forallList (xs : List V) (φ : Pattern Sym V) :
    (forallList xs φ).boundVars = {z | z ∈ xs} ∪ φ.boundVars := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      ext z
      simp [ih, or_assoc]

end BasicSyntax

end Pattern

end MatchingLogic
