module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bártek, Ahmed Bhayat, Robin
   Coutelier, Márton Hajdu, Matthias Hetzenberger, Petra Hozzová, Laura Kovács, Jakob Rath,
   Michael Rawson, Giles Reger, Martin Suda, Johannes Schoisswohl, Andrei Voronkov, "The Vampire
   Diary", arXiv:2506.03030, https://arxiv.org/abs/2506.03030. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# New Capabilities: Arithmetic Reasoning, FOOL Boolean Sort, and Synthesis

This module formalizes the logical and arithmetic inference-rule properties presented in
Section 4 of *The Vampire Diary* (`arXiv:2506.03030`):

* Section 4.1 (`main.tex:476-498`): ALASCA linear arithmetic rewriting (`main.tex:480`),
  arithmetic subterm generalization (`main.tex:492`), and theory instantiation via SMT models
  (`main.tex:495-496`).
* Section 4.4 (`main.tex:531-545`): Many-sorted FOOL signature, terms with `if-then-else` and
  `let-in` expressions, first-class Boolean sort `o`, the two-element domain axiom
  `∀ x : o, x = 0 ∨ x = 1`, its dedicated Boolean-instantiation inference rule, and conservative
  extension (`main.tex:536-538`).
* Section 4.5 (`main.tex:546-552`): Relational input-output specification satisfaction,
  constructive answer-literal synthesis calculus with `if-then-else` merging, and Skolemization
  equivalence (`main.tex:548-550`).

## Main results

* `alasca_rewrite_equiv` and `alasca_superposition_step`: Linear arithmetic superposition rewrite
  modulo real linear arithmetic (`main.tex:480`).
* `arith_subterm_generalization`, `arith_linear_generalization`, and
  `not_arith_linear_generalization_zero`: Equivalence `(∀ x y : ℝ, P (3 * x + y)) ↔ ∀ x : ℝ, P x`,
  its general nonzero-coefficient version, and sharpness at zero coefficients (`main.tex:492`).
* `theory_instantiation_example_model`, `theory_instantiation_example`,
  `theory_instantiation_example_iff`, `theory_instantiation_sound`, and
  `theory_instantiation_unique_model_iff`: Soundness and unique-model characterization of theory
  instantiation, instantiated on `∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1` (`main.tex:495-496`).
* `fool_sort_domain_axiom_holds`, `fool_bool_rule_sound`, `fool_bool_rule_iff`,
  `fool_bool_rule_equisatisfiable`, `fool_ite_elim_equiv`, `fool_letIn_elim_equiv`, and
  `fool_ms_nonvacuity`: Many-sorted FOOL Boolean sort axiom, dedicated case-instantiation rule,
  `ite`/`let-in` elimination, and non-vacuity (`main.tex:536-538`).
* `fool_boolean_domain_axiom`, `fool_boolean_case_split_iff`, and `fool_boolean_refutation_rule`:
  Two-element domain axiom and inference rule specialized to Lean's `Bool` (`main.tex:536-538`).
* `synthesize_program_from_answer_derivation`, `synth_max_zero_correct`, and
  `synthesis_skolem_equiv`: Constructive answer-literal program extraction with `if-then-else`
  merging (`Classical.choice`-free) together with the relational Skolemization equivalence
  (`main.tex:548-550`).
-/

public section

namespace Papers.arxiv_2506_03030

section ArithmeticReasoning

/-- Equivalence behind ALASCA linear arithmetic rewriting (`main.tex:480`): a zero-normalized
equation `0 = x + a - b` is logically equivalent to the oriented rewrite rule `b = x + a`. -/
theorem alasca_rewrite_equiv (x a b : ℝ) : (0 = x + a - b) ↔ (b = x + a) := by
  constructor <;> intro h <;> linarith

/-- Soundness of an ALASCA superposition rewrite modulo linear real arithmetic (`main.tex:480`):
a linear equation `0 = s - t` rewrites any occurrence of `t` inside a predicate `P` to `s`. -/
theorem alasca_superposition_step (P : ℝ → Prop) {s t : ℝ} (hEq : 0 = s - t) (ht : P t) :
    P s := by
  have hst : s = t := by linarith
  rwa [hst]

/-- Arithmetic subterm generalization example from Section 4.1 (`main.tex:492`):
`∀ x y : ℝ, P (3 * x + y)` is logically equivalent to `∀ x : ℝ, P x`. -/
theorem arith_subterm_generalization (P : ℝ → Prop) :
    (∀ x y : ℝ, P (3 * x + y)) ↔ (∀ x : ℝ, P x) := by
  constructor
  · intro h x
    simpa using h 0 x
  · intro h x y
    exact h (3 * x + y)

/-- General nonzero linear subterm generalization over `ℝ` (`main.tex:492`): whenever at least one
coefficient `a, b : ℝ` is nonzero, `∀ x y : ℝ, P (a * x + b * y)` is equivalent to
`∀ z : ℝ, P z`. -/
theorem arith_linear_generalization {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (P : ℝ → Prop) :
    (∀ x y : ℝ, P (a * x + b * y)) ↔ (∀ z : ℝ, P z) := by
  constructor
  · intro h z
    rcases hab with ha | hb
    · have h' := h (z / a) 0
      simpa [mul_div_cancel₀ _ ha] using h'
    · have h' := h 0 (z / b)
      simpa [mul_div_cancel₀ _ hb] using h'
  · intro h x y
    exact h (a * x + b * y)

/-- Sharpness of the nonzero-coefficient condition in `arith_linear_generalization`: when both
coefficients are `0`, `∀ x y : ℝ, P (0 * x + 0 * y)` does not imply `∀ z : ℝ, P z`. -/
theorem not_arith_linear_generalization_zero :
    ∃ P : ℝ → Prop, (∀ x y : ℝ, P (0 * x + 0 * y)) ∧ ¬ (∀ z : ℝ, P z) := by
  refine ⟨fun z ↦ z = 0, ?_, ?_⟩
  · intro x y
    simp
  · intro h
    have h1 : (1 : ℝ) = 0 := h 1
    norm_num at h1

/-- Unique integer model characterization for the theory instantiation example in Section 4.1
(`main.tex:496`): over `ℤ`, `¬ (0 > 3 * x ∨ x ≥ 1)` holds if and only if `x = 0`. -/
theorem theory_instantiation_example_model (x : ℤ) :
    ¬ (0 > 3 * x ∨ x ≥ 1) ↔ x = 0 := by
  constructor <;> intro h <;> omega

/-- General soundness of theory instantiation (`main.tex:495-496`): if a clause `∀ x, P x ∨ A x`
holds and an SMT solver returns a model `c` satisfying `¬ A c`, then `P c` follows. -/
theorem theory_instantiation_sound {α : Type*} (P A : α → Prop) {c : α}
    (hModel : ¬ A c) (hClause : ∀ x : α, P x ∨ A x) : P c :=
  (hClause c).resolve_right hModel

/-- Unique-model equivalence for theory instantiation (`main.tex:496`): when `c` is the unique
element satisfying `¬ A x`, the quantified clause `∀ x, P x ∨ A x` is logically equivalent to its
instance `P c`. -/
theorem theory_instantiation_unique_model_iff {α : Type*} (P A : α → Prop) {c : α}
    (hUnique : ∀ x : α, ¬ A x ↔ x = c) :
    (∀ x : α, P x ∨ A x) ↔ P c := by
  constructor
  · exact theory_instantiation_sound P A ((hUnique c).mpr rfl)
  · intro hc x
    classical
    by_cases hA : A x
    · exact Or.inr hA
    · left
      exact ((hUnique x).mp hA) ▸ hc

/-- Theory instantiation example from Section 4.1 (`main.tex:496`): instantiating
`∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1` with the unique SMT model `{x ↦ 0}` simplifies it to `P 0`. -/
theorem theory_instantiation_example (P : ℤ → Prop) :
    (∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1) → P 0 :=
  theory_instantiation_sound P (fun x ↦ 0 > 3 * x ∨ x ≥ 1)
    ((theory_instantiation_example_model 0).mpr rfl)

/-- Full logical equivalence of the Section 4.1 theory instantiation example (`main.tex:496`):
because `x = 0` is the unique integer model of `¬ (0 > 3 * x ∨ x ≥ 1)`, the clause
`∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1` is equivalent to `P 0`. -/
theorem theory_instantiation_example_iff (P : ℤ → Prop) :
    (∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1) ↔ P 0 :=
  theory_instantiation_unique_model_iff P (fun x ↦ 0 > 3 * x ∨ x ≥ 1)
    theory_instantiation_example_model

/-- Joint non-vacuity witness for the Section 4.1 arithmetic reasoning rules on non-trivial
predicates over `ℝ` and `ℤ`. -/
theorem arithmetic_rules_nonvacuity :
    (∀ x y : ℝ, (3 * x + y) ^ 2 ≥ 0) ∧
    (∀ x : ℤ, (x % 2 = 0) ∨ 0 > 3 * x ∨ x ≥ 1) ∧
    ((0 : ℤ) % 2 = 0) := by
  refine ⟨?_, ?_, by norm_num⟩
  · exact (arith_subterm_generalization (fun z ↦ z ^ 2 ≥ 0)).mpr (fun x ↦ sq_nonneg x)
  · exact (theory_instantiation_example_iff (fun x : ℤ ↦ x % 2 = 0)).mpr (by norm_num)

end ArithmeticReasoning

section BeyondFirstOrderAndSynthesis

/-- FOOL Boolean sort two-element domain axiom (`main.tex:536`): `∀ x : o, x = 0 ∨ x = 1`,
formalized on canonical `Bool`. -/
theorem fool_boolean_domain_axiom (x : Bool) : x = false ∨ x = true := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- FOOL Boolean sort case-splitting equivalence (`main.tex:536-538`): universal quantification
over the two-element Boolean sort is equivalent to checking both truth values. -/
theorem fool_boolean_case_split_iff (P : Bool → Prop) :
    (∀ x : Bool, P x) ↔ P false ∧ P true := by
  constructor
  · intro h
    exact ⟨h false, h true⟩
  · rintro ⟨hf, ht⟩ x
    rcases fool_boolean_domain_axiom x with rfl | rfl
    · exact hf
    · exact ht

/-- FOOL Boolean sort refutation rule (`main.tex:536-538`): refuting both truth-value instances
`false` and `true` refutes `∃ x : Bool, P x`. -/
theorem fool_boolean_refutation_rule (P : Bool → Prop)
    (hf : ¬ P false) (ht : ¬ P true) : ¬ ∃ x : Bool, P x := by
  rintro ⟨x, hx⟩
  rcases fool_boolean_domain_axiom x with rfl | rfl
  · exact hf hx
  · exact ht hx

/-- Relational specification and program synthesis equivalence (`main.tex:548-550`):
a specification `∀ x, ∃ y, R x y` holds if and only if there exists a function `f : α → β`
computing a valid output `f x` for every input `x`. -/
theorem synthesis_skolem_equiv {α β : Type*} (R : α → β → Prop) :
    (∀ x : α, ∃ y : β, R x y) ↔ ∃ f : α → β, ∀ x : α, R x (f x) :=
  ⟨fun h ↦ ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec⟩,
   fun ⟨f, hf⟩ x ↦ ⟨f x, hf x⟩⟩

/-- Concrete non-degenerate synthesis witness (`main.tex:548-550`): for the relational
specification `R x y := y > x` on `ℤ`, the successor function `fun x ↦ x + 1` realizes
`∀ x : ℤ, ∃ y : ℤ, y > x`. -/
theorem synthesis_witness_int_gt :
    ∃ f : ℤ → ℤ, ∀ x : ℤ, f x > x :=
  (synthesis_skolem_equiv (fun x y : ℤ ↦ y > x)).mp (fun x ↦ ⟨x + 1, by omega⟩)

end BeyondFirstOrderAndSynthesis

section ManySortedFOOL

/-- Sorts of a many-sorted FOOL signature (`main.tex:535-538`): the distinguished first-class
Boolean sort `o` (`FoolSort.bool`) together with user-supplied domain sorts `S`. -/
inductive FoolSort (S : Type) : Type where
  | bool : FoolSort S
  | sort (s : S) : FoolSort S
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  instDecidableEqFoolSort instDecidableEqFoolSort.decEq

/-- A many-sorted FOOL signature with function and relation symbols of finite arity. -/
structure FoolSignature (S : Type) : Type 1 where
  /-- Function symbols. -/
  Func : Type
  /-- Arity of each function symbol. -/
  funcArity : Func → ℕ
  /-- Argument sorts of each function symbol. -/
  funcArg : (f : Func) → Fin (funcArity f) → FoolSort S
  /-- Result sort of each function symbol. -/
  funcRes : Func → FoolSort S
  /-- Relation symbols. -/
  Rel : Type
  /-- Arity of each relation symbol. -/
  relArity : Rel → ℕ
  /-- Argument sorts of each relation symbol. -/
  relArg : (r : Rel) → Fin (relArity r) → FoolSort S

attribute [nolint defsWithUnderscore]
  FoolSignature.Func FoolSignature.funcArity FoolSignature.funcArg FoolSignature.funcRes
  FoolSignature.Rel FoolSignature.relArity FoolSignature.relArg

mutual
/-- Many-sorted FOOL terms (`main.tex:535-538`), supporting variables, distinguished Boolean
constants `0`/`1`, function applications, `if-then-else`, `let-in`, and first-class formulas as
Boolean-sort terms. -/
inductive FoolTerm {S : Type} (sig : FoolSignature S) : FoolSort S → Type where
  | var (τ : FoolSort S) (x : ℕ) : FoolTerm sig τ
  | zero : FoolTerm sig .bool
  | one : FoolTerm sig .bool
  | func (f : sig.Func) (args : ∀ i : Fin (sig.funcArity f), FoolTerm sig (sig.funcArg f i)) :
      FoolTerm sig (sig.funcRes f)
  | ite {τ : FoolSort S} (c : FoolFormula sig) (t₁ t₂ : FoolTerm sig τ) : FoolTerm sig τ
  | letIn {τ₁ τ₂ : FoolSort S} (x : ℕ) (t₁ : FoolTerm sig τ₁) (t₂ : FoolTerm sig τ₂) :
      FoolTerm sig τ₂
  | ofFormula (φ : FoolFormula sig) : FoolTerm sig .bool

/-- Many-sorted FOOL formulas (`main.tex:535-538`), supporting sorted equality, predicate
applications, Boolean terms as atomic formulas (`isTrue`), falsum, implication, and sorted
universal quantification. -/
inductive FoolFormula {S : Type} (sig : FoolSignature S) : Type where
  | eq {τ : FoolSort S} (t₁ t₂ : FoolTerm sig τ) : FoolFormula sig
  | rel (r : sig.Rel) (args : ∀ i : Fin (sig.relArity r), FoolTerm sig (sig.relArg r i)) :
      FoolFormula sig
  | isTrue (b : FoolTerm sig .bool) : FoolFormula sig
  | bot : FoolFormula sig
  | imp (φ ψ : FoolFormula sig) : FoolFormula sig
  | all (x : ℕ) (τ : FoolSort S) (φ : FoolFormula sig) : FoolFormula sig
end

/-- Semantic interpretation of a many-sorted FOOL signature `sig` with a carrier `Dom τ` for
every sort `τ` and distinguished interpretations `zeroVal`, `oneVal` of `0, 1 : o`. -/
structure FoolStructure {S : Type} (sig : FoolSignature S) where
  /-- Domain interpreting each sort `τ`. -/
  Dom : FoolSort S → Type
  /-- Every sort domain is nonempty. -/
  nonemptyDom : ∀ τ, Nonempty (Dom τ)
  /-- Interpretation of Boolean constant `0 : o`. -/
  zeroVal : Dom .bool
  /-- Interpretation of Boolean constant `1 : o`. -/
  oneVal : Dom .bool
  /-- Interpretation of function symbols. -/
  funMap :
    ∀ f : sig.Func, (∀ i : Fin (sig.funcArity f), Dom (sig.funcArg f i)) → Dom (sig.funcRes f)
  /-- Interpretation of relation symbols. -/
  relSet :
    ∀ r : sig.Rel, Set (∀ i : Fin (sig.relArity r), Dom (sig.relArg r i))

attribute [nolint defsWithUnderscore]
  FoolStructure.Dom FoolStructure.zeroVal FoolStructure.oneVal
  FoolStructure.funMap FoolStructure.relSet

/-- Two-element Boolean sort property (`main.tex:536`): `∀ x : o, x = 0 ∨ x = 1` and `0 ≠ 1`. -/
@[nolint defsWithUnderscore, expose]
def FoolStructure.HasTwoElementBool {S : Type} {sig : FoolSignature S}
    (M : FoolStructure sig) : Prop :=
  (∀ x : M.Dom .bool, x = M.zeroVal ∨ x = M.oneVal) ∧ M.zeroVal ≠ M.oneVal

/-- Sorted variable assignment into a FOOL structure `M`. -/
@[nolint defsWithUnderscore, expose]
def FoolEnv {S : Type} {sig : FoolSignature S} (M : FoolStructure sig) : Type :=
  ∀ τ : FoolSort S, ℕ → M.Dom τ

/-- Updates a sorted assignment at sort `τ₀` and variable `x`. -/
@[nolint defsWithUnderscore, expose]
def updateFoolEnv {S : Type} [DecidableEq S] {sig : FoolSignature S}
    {M : FoolStructure sig} (ρ : FoolEnv M) (τ₀ : FoolSort S) (x : ℕ)
    (v : M.Dom τ₀) : FoolEnv M
  | τ, y => if h : τ = τ₀ then (if y = x then h ▸ v else ρ τ y) else ρ τ y

private theorem updateFoolEnv_self {S : Type} [DecidableEq S] {sig : FoolSignature S}
    {M : FoolStructure sig} (ρ : FoolEnv M) (τ : FoolSort S) (x : ℕ) (v : M.Dom τ) :
    updateFoolEnv ρ τ x v τ x = v := by
  simp [updateFoolEnv]

private theorem updateFoolEnv_idem {S : Type} [DecidableEq S] {sig : FoolSignature S}
    {M : FoolStructure sig} (ρ : FoolEnv M) (τ : FoolSort S) (x : ℕ) (v₁ v₂ : M.Dom τ) :
    updateFoolEnv (updateFoolEnv ρ τ x v₁) τ x v₂ = updateFoolEnv ρ τ x v₂ := by
  funext τ' y
  by_cases hτ : τ' = τ
  · subst hτ
    by_cases hy : y = x <;> simp [updateFoolEnv, hy]
  · simp [updateFoolEnv, hτ]

private theorem updateFoolEnv_comm {S : Type} [DecidableEq S] {sig : FoolSignature S}
    {M : FoolStructure sig} (ρ : FoolEnv M) {τ₁ τ₂ : FoolSort S} {x₁ x₂ : ℕ}
    (hne : τ₁ ≠ τ₂ ∨ x₁ ≠ x₂) (v₁ : M.Dom τ₁) (v₂ : M.Dom τ₂) :
    updateFoolEnv (updateFoolEnv ρ τ₁ x₁ v₁) τ₂ x₂ v₂ =
      updateFoolEnv (updateFoolEnv ρ τ₂ x₂ v₂) τ₁ x₁ v₁ := by
  funext τ y
  rcases hne with hτ | hx
  · by_cases h1 : τ = τ₁
    · subst h1
      have h2 : τ ≠ τ₂ := hτ
      by_cases hy1 : y = x₁ <;> simp [updateFoolEnv, h2, hy1]
    · by_cases h2 : τ = τ₂
      · subst h2
        by_cases hy2 : y = x₂ <;> simp [updateFoolEnv, h1, hy2]
      · simp [updateFoolEnv, h1, h2]
  · by_cases h1 : τ = τ₁
    · subst h1
      by_cases h2 : τ = τ₂
      · subst h2
        by_cases hy1 : y = x₁ <;> by_cases hy2 : y = x₂
        · exact absurd (hy1.symm.trans hy2) hx
        · simp [updateFoolEnv, hy1, hx]
        · simp [updateFoolEnv, hy2, Ne.symm hx]
        · simp [updateFoolEnv, hy1, hy2]
      · by_cases hy1 : y = x₁ <;> simp [updateFoolEnv, h2, hy1]
    · by_cases h2 : τ = τ₂
      · subst h2
        by_cases hy2 : y = x₂ <;> simp [updateFoolEnv, h1, hy2]
      · simp [updateFoolEnv, h1, h2]

mutual
/-- Tarskian term evaluation in a FOOL structure `M` (`main.tex:535-538`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def evalFoolTerm {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (ρ : FoolEnv M) : {τ : FoolSort S} → FoolTerm sig τ → M.Dom τ
  | τ, .var _ x => ρ τ x
  | .bool, .zero => M.zeroVal
  | .bool, .one => M.oneVal
  | _, .func f args => M.funMap f (fun i ↦ evalFoolTerm M ρ (args i))
  | _, .ite c t₁ t₂ =>
    @ite _ (realizeFoolFormula M ρ c) (Classical.propDecidable _)
      (evalFoolTerm M ρ t₁) (evalFoolTerm M ρ t₂)
  | _, .letIn x t₁ t₂ =>
    evalFoolTerm M (updateFoolEnv ρ _ x (evalFoolTerm M ρ t₁)) t₂
  | .bool, .ofFormula φ =>
    @ite _ (realizeFoolFormula M ρ φ) (Classical.propDecidable _) M.oneVal M.zeroVal

/-- Tarskian satisfaction in a FOOL structure `M` (`main.tex:535-538`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def realizeFoolFormula {S : Type} [DecidableEq S]
    {sig : FoolSignature S} (M : FoolStructure sig) (ρ : FoolEnv M) : FoolFormula sig → Prop
  | .eq t₁ t₂ => evalFoolTerm M ρ t₁ = evalFoolTerm M ρ t₂
  | .rel r args => (fun i ↦ evalFoolTerm M ρ (args i)) ∈ M.relSet r
  | .isTrue b => evalFoolTerm M ρ b = M.oneVal
  | .bot => False
  | .imp φ ψ => realizeFoolFormula M ρ φ → realizeFoolFormula M ρ ψ
  | .all x τ φ => ∀ v : M.Dom τ, realizeFoolFormula M (updateFoolEnv ρ τ x v) φ
end

/-- Disjunction on FOOL formulas. -/
@[nolint defsWithUnderscore, expose]
def foolOr {S : Type} {sig : FoolSignature S}
    (φ ψ : FoolFormula sig) : FoolFormula sig :=
  .imp (.imp φ .bot) ψ

/-- FOOL Boolean sort domain axiom (`main.tex:536`): `∀ x : o, x = 0 ∨ x = 1`. -/
@[nolint defsWithUnderscore, expose]
def foolBoolDomainSentence {S : Type} (sig : FoolSignature S) : FoolFormula sig :=
  .all 0 .bool (foolOr (.eq (.var .bool 0) .zero) (.eq (.var .bool 0) .one))

mutual
/-- Syntactic instantiation of a Boolean-sort variable `x : o` with constant `0` (`false`) or
`1` (`true`) (`main.tex:536-538`). -/
@[nolint defsWithUnderscore, expose]
def substBoolTerm {S : Type} (x : ℕ) (b : Bool) {sig : FoolSignature S} :
    {τ : FoolSort S} → FoolTerm sig τ → FoolTerm sig τ
  | _, .var τ y => match τ with
    | .bool => if y = x then (if b then .one else .zero) else .var .bool y
    | .sort s => .var (.sort s) y
  | _, .zero => .zero
  | _, .one => .one
  | _, .func f args => .func f (fun i ↦ substBoolTerm x b (args i))
  | _, .ite c t₁ t₂ =>
    .ite (substBoolFormula x b c) (substBoolTerm x b t₁) (substBoolTerm x b t₂)
  | _, .letIn (τ₁ := .bool) y t₁ t₂ =>
    if y = x then .letIn y (substBoolTerm x b t₁) t₂
    else .letIn y (substBoolTerm x b t₁) (substBoolTerm x b t₂)
  | _, .letIn (τ₁ := .sort _) y t₁ t₂ =>
    .letIn y (substBoolTerm x b t₁) (substBoolTerm x b t₂)
  | _, .ofFormula φ => .ofFormula (substBoolFormula x b φ)

/-- Syntactic Boolean-sort instantiation on FOOL formulas (`main.tex:536-538`). -/
@[nolint defsWithUnderscore, expose]
def substBoolFormula {S : Type} (x : ℕ) (b : Bool) {sig : FoolSignature S} :
    FoolFormula sig → FoolFormula sig
  | .eq t₁ t₂ => .eq (substBoolTerm x b t₁) (substBoolTerm x b t₂)
  | .rel r args => .rel r (fun i ↦ substBoolTerm x b (args i))
  | .isTrue t => .isTrue (substBoolTerm x b t)
  | .bot => .bot
  | .imp φ ψ => .imp (substBoolFormula x b φ) (substBoolFormula x b ψ)
  | .all y .bool φ =>
    if y = x then .all y .bool φ else .all y .bool (substBoolFormula x b φ)
  | .all y (.sort s) φ => .all y (.sort s) (substBoolFormula x b φ)
end

private theorem realize_substBool_aux {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (x : ℕ) (b : Bool) :
    (∀ (τ : FoolSort S) (t : FoolTerm sig τ) (ρ : FoolEnv M),
      evalFoolTerm M ρ (substBoolTerm x b t) =
        evalFoolTerm M (updateFoolEnv ρ .bool x (if b then M.oneVal else M.zeroVal)) t) ∧
    (∀ (φ : FoolFormula sig) (ρ : FoolEnv M),
      realizeFoolFormula M ρ (substBoolFormula x b φ) ↔
        realizeFoolFormula M (updateFoolEnv ρ .bool x (if b then M.oneVal else M.zeroVal)) φ) := by
  let bVal : M.Dom .bool := if b then M.oneVal else M.zeroVal
  constructor
  · intro τ t
    refine
      @FoolTerm.rec S sig
        (fun τ t ↦ ∀ ρ : FoolEnv M,
          evalFoolTerm M ρ (substBoolTerm x b t) =
            evalFoolTerm M (updateFoolEnv ρ .bool x bVal) t)
        (fun φ ↦ ∀ ρ : FoolEnv M,
          realizeFoolFormula M ρ (substBoolFormula x b φ) ↔
            realizeFoolFormula M (updateFoolEnv ρ .bool x bVal) φ)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ τ t
    · intro τ y ρ
      cases τ with
      | bool =>
        by_cases hy : y = x
        · subst hy
          cases b <;> simp [substBoolTerm, evalFoolTerm, updateFoolEnv_self, bVal]
        · simp [substBoolTerm, evalFoolTerm, updateFoolEnv, hy]
      | sort s =>
        simp [substBoolTerm, evalFoolTerm, updateFoolEnv]
    · intro ρ
      rfl
    · intro ρ
      rfl
    · intro f args ih ρ
      simp only [substBoolTerm, evalFoolTerm]
      congr 1
      funext i
      exact ih i ρ
    · intro τ c t₁ t₂ ihc ih1 ih2 ρ
      simp only [substBoolTerm, evalFoolTerm]
      rw [ihc ρ, ih1 ρ, ih2 ρ]
    · intro τ₁ τ₂ y t₁ t₂ ih1 ih2 ρ
      cases τ₁ with
      | bool =>
        by_cases hy : y = x
        · subst hy
          simp only [substBoolTerm, ↓reduceIte, evalFoolTerm]
          rw [ih1 ρ, updateFoolEnv_idem]
        · simp only [substBoolTerm, hy, ↓reduceIte, evalFoolTerm]
          rw [ih1 ρ, ih2 _, updateFoolEnv_comm ρ (Or.inr hy)]
      | sort s =>
        simp only [substBoolTerm, evalFoolTerm]
        rw [ih1 ρ, ih2 _, updateFoolEnv_comm ρ (Or.inl (by simp))]
    · intro φ ih ρ
      simp only [substBoolTerm, evalFoolTerm]
      rw [ih ρ]
    · intro τ t₁ t₂ ih1 ih2 ρ
      simp only [substBoolFormula, realizeFoolFormula]
      rw [ih1 ρ, ih2 ρ]
    · intro r args ih ρ
      simp only [substBoolFormula, realizeFoolFormula]
      exact iff_of_eq (congr_arg (fun t ↦ t ∈ M.relSet r) (funext fun i ↦ ih i ρ))
    · intro t ih ρ
      simp only [substBoolFormula, realizeFoolFormula]
      rw [ih ρ]
    · intro ρ
      rfl
    · intro φ ψ ih1 ih2 ρ
      simp only [substBoolFormula, realizeFoolFormula]
      rw [ih1 ρ, ih2 ρ]
    · intro y τ φ ih ρ
      cases τ with
      | bool =>
        by_cases hy : y = x
        · subst hy
          simp only [substBoolFormula, ↓reduceIte, realizeFoolFormula]
          constructor <;> intro h v
          · simpa [updateFoolEnv_idem] using h v
          · simpa [updateFoolEnv_idem] using h v
        · simp only [substBoolFormula, hy, ↓reduceIte, realizeFoolFormula]
          constructor <;> intro h v
          · have hv := (ih (updateFoolEnv ρ .bool y v)).mp (h v)
            rwa [updateFoolEnv_comm ρ (Or.inr hy)] at hv
          · apply (ih (updateFoolEnv ρ .bool y v)).mpr
            rw [updateFoolEnv_comm ρ (Or.inr hy)]
            exact h v
      | sort s =>
        simp only [substBoolFormula, realizeFoolFormula]
        constructor <;> intro h v
        · have hv := (ih (updateFoolEnv ρ (.sort s) y v)).mp (h v)
          rwa [updateFoolEnv_comm ρ (Or.inl (by simp))] at hv
        · apply (ih (updateFoolEnv ρ (.sort s) y v)).mpr
          rw [updateFoolEnv_comm ρ (Or.inl (by simp))]
          exact h v
  · intro φ
    refine
      @FoolFormula.rec S sig
        (fun τ t ↦ ∀ ρ : FoolEnv M,
          evalFoolTerm M ρ (substBoolTerm x b t) =
            evalFoolTerm M (updateFoolEnv ρ .bool x bVal) t)
        (fun φ ↦ ∀ ρ : FoolEnv M,
          realizeFoolFormula M ρ (substBoolFormula x b φ) ↔
            realizeFoolFormula M (updateFoolEnv ρ .bool x bVal) φ)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ φ
    · intro τ y ρ
      cases τ with
      | bool =>
        by_cases hy : y = x
        · subst hy
          cases b <;> simp [substBoolTerm, evalFoolTerm, updateFoolEnv_self, bVal]
        · simp [substBoolTerm, evalFoolTerm, updateFoolEnv, hy]
      | sort s =>
        simp [substBoolTerm, evalFoolTerm, updateFoolEnv]
    · intro ρ
      rfl
    · intro ρ
      rfl
    · intro f args ih ρ
      simp only [substBoolTerm, evalFoolTerm]
      congr 1
      funext i
      exact ih i ρ
    · intro τ c t₁ t₂ ihc ih1 ih2 ρ
      simp only [substBoolTerm, evalFoolTerm]
      rw [ihc ρ, ih1 ρ, ih2 ρ]
    · intro τ₁ τ₂ y t₁ t₂ ih1 ih2 ρ
      cases τ₁ with
      | bool =>
        by_cases hy : y = x
        · subst hy
          simp only [substBoolTerm, ↓reduceIte, evalFoolTerm]
          rw [ih1 ρ, updateFoolEnv_idem]
        · simp only [substBoolTerm, hy, ↓reduceIte, evalFoolTerm]
          rw [ih1 ρ, ih2 _, updateFoolEnv_comm ρ (Or.inr hy)]
      | sort s =>
        simp only [substBoolTerm, evalFoolTerm]
        rw [ih1 ρ, ih2 _, updateFoolEnv_comm ρ (Or.inl (by simp))]
    · intro φ ih ρ
      simp only [substBoolTerm, evalFoolTerm]
      rw [ih ρ]
    · intro τ t₁ t₂ ih1 ih2 ρ
      simp only [substBoolFormula, realizeFoolFormula]
      rw [ih1 ρ, ih2 ρ]
    · intro r args ih ρ
      simp only [substBoolFormula, realizeFoolFormula]
      exact iff_of_eq (congr_arg (fun t ↦ t ∈ M.relSet r) (funext fun i ↦ ih i ρ))
    · intro t ih ρ
      simp only [substBoolFormula, realizeFoolFormula]
      rw [ih ρ]
    · intro ρ
      rfl
    · intro φ ψ ih1 ih2 ρ
      simp only [substBoolFormula, realizeFoolFormula]
      rw [ih1 ρ, ih2 ρ]
    · intro y τ φ ih ρ
      cases τ with
      | bool =>
        by_cases hy : y = x
        · subst hy
          simp only [substBoolFormula, ↓reduceIte, realizeFoolFormula]
          constructor <;> intro h v
          · simpa [updateFoolEnv_idem] using h v
          · simpa [updateFoolEnv_idem] using h v
        · simp only [substBoolFormula, hy, ↓reduceIte, realizeFoolFormula]
          constructor <;> intro h v
          · have hv := (ih (updateFoolEnv ρ .bool y v)).mp (h v)
            rwa [updateFoolEnv_comm ρ (Or.inr hy)] at hv
          · apply (ih (updateFoolEnv ρ .bool y v)).mpr
            rw [updateFoolEnv_comm ρ (Or.inr hy)]
            exact h v
      | sort s =>
        simp only [substBoolFormula, realizeFoolFormula]
        constructor <;> intro h v
        · have hv := (ih (updateFoolEnv ρ (.sort s) y v)).mp (h v)
          rwa [updateFoolEnv_comm ρ (Or.inl (by simp))] at hv
        · apply (ih (updateFoolEnv ρ (.sort s) y v)).mpr
          rw [updateFoolEnv_comm ρ (Or.inl (by simp))]
          exact h v

/-- Semantic correctness of syntactic Boolean variable substitution on FOOL formulas. -/
theorem realize_substBoolFormula {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (x : ℕ) (b : Bool) (φ : FoolFormula sig) (ρ : FoolEnv M) :
    realizeFoolFormula M ρ (substBoolFormula x b φ) ↔
      realizeFoolFormula M (updateFoolEnv ρ .bool x (if b then M.oneVal else M.zeroVal)) φ :=
  (realize_substBool_aux M x b).2 φ ρ

/-- The FOOL Boolean sort domain axiom `∀ x : o, x = 0 ∨ x = 1` (`main.tex:536`) holds in
every FOOL structure with a two-element Boolean sort. -/
theorem fool_sort_domain_axiom_holds {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (hTwo : M.HasTwoElementBool) (ρ : FoolEnv M) :
    realizeFoolFormula M ρ (foolBoolDomainSentence sig) := by
  intro (v : M.Dom .bool)
  simp only [foolOr, realizeFoolFormula, evalFoolTerm, updateFoolEnv_self]
  intro hNotZero
  rcases hTwo.1 v with h0 | h1
  · exact absurd h0 hNotZero
  · exact h1

/-- Soundness of Vampire's FOOL Boolean-sort instantiation inference rule (`main.tex:536-538`):
from `∀ x : o, φ`, infer both `φ[x ↦ 0]` and `φ[x ↦ 1]`. -/
theorem fool_bool_rule_sound {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (x : ℕ) (φ : FoolFormula sig) (ρ : FoolEnv M)
    (hAll : realizeFoolFormula M ρ (.all x .bool φ)) :
    realizeFoolFormula M ρ (substBoolFormula x false φ) ∧
    realizeFoolFormula M ρ (substBoolFormula x true φ) := by
  rw [realize_substBoolFormula, realize_substBoolFormula]
  exact ⟨hAll M.zeroVal, hAll M.oneVal⟩

/-- Soundness and completeness of the FOOL Boolean-sort inference rule (`main.tex:536-538`): in
any FOOL structure satisfying the two-element Boolean sort property, `∀ x : o, φ` holds if and
only if both syntactic ground-Boolean instances `φ[x ↦ 0]` and `φ[x ↦ 1]` hold. -/
theorem fool_bool_rule_iff {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (hTwo : M.HasTwoElementBool)
    (x : ℕ) (φ : FoolFormula sig) (ρ : FoolEnv M) :
    realizeFoolFormula M ρ (.all x .bool φ) ↔
      realizeFoolFormula M ρ (substBoolFormula x false φ) ∧
      realizeFoolFormula M ρ (substBoolFormula x true φ) := by
  constructor
  · exact fool_bool_rule_sound M x φ ρ
  · rintro ⟨h0, h1⟩ v
    rw [realize_substBoolFormula] at h0 h1
    rcases hTwo.1 v with rfl | rfl
    · exact h0
    · exact h1

/-- Equisatisfiability of Vampire's FOOL Boolean-sort rule (`main.tex:536-538`): replacing
`∀ x : o, φ` in a FOOL theory `T` by its two Boolean instances `φ[x ↦ 0]` and `φ[x ↦ 1]`
preserves satisfiability over FOOL structures without adding the axiom `∀ x : o, x = 0 ∨ x = 1`
to the clause set. -/
theorem fool_bool_rule_equisatisfiable {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (T : List (FoolFormula sig)) (x : ℕ) (φ : FoolFormula sig) :
    (∃ (M : FoolStructure sig) (ρ : FoolEnv M), M.HasTwoElementBool ∧
      ∀ ψ ∈ (.all x .bool φ :: T), realizeFoolFormula M ρ ψ) ↔
    (∃ (M : FoolStructure sig) (ρ : FoolEnv M), M.HasTwoElementBool ∧
      ∀ ψ ∈ (substBoolFormula x false φ :: substBoolFormula x true φ :: T),
        realizeFoolFormula M ρ ψ) := by
  constructor
  · rintro ⟨M, ρ, hTwo, hSat⟩
    refine ⟨M, ρ, hTwo, ?_⟩
    have hAll : realizeFoolFormula M ρ (.all x .bool φ) := hSat _ (by simp)
    obtain ⟨h0, h1⟩ := (fool_bool_rule_iff M hTwo x φ ρ).mp hAll
    intro ψ hψ
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | rfl | hT
    · exact h0
    · exact h1
    · exact hSat _ (by simp [hT])
  · rintro ⟨M, ρ, hTwo, hSat⟩
    refine ⟨M, ρ, hTwo, ?_⟩
    have h0 : realizeFoolFormula M ρ (substBoolFormula x false φ) := hSat _ (by simp)
    have h1 : realizeFoolFormula M ρ (substBoolFormula x true φ) := hSat _ (by simp)
    have hAll : realizeFoolFormula M ρ (.all x .bool φ) :=
      (fool_bool_rule_iff M hTwo x φ ρ).mpr ⟨h0, h1⟩
    intro ψ hψ
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | hT
    · exact hAll
    · exact hSat _ (by simp [hT])

/-- Conservative elimination of FOOL `if-then-else` expressions (`main.tex:535-536`). -/
theorem fool_ite_elim_equiv {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (ρ : FoolEnv M) {τ : FoolSort S}
    (c : FoolFormula sig) (t₁ t₂ u : FoolTerm sig τ) :
    realizeFoolFormula M ρ (.eq (.ite c t₁ t₂) u) ↔
      (realizeFoolFormula M ρ c → realizeFoolFormula M ρ (.eq t₁ u)) ∧
      (¬ realizeFoolFormula M ρ c → realizeFoolFormula M ρ (.eq t₂ u)) := by
  classical
  simp only [realizeFoolFormula, evalFoolTerm]
  by_cases hc : realizeFoolFormula M ρ c <;> simp [hc]

/-- Conservative elimination of FOOL `let-in` expressions (`main.tex:535-536`). -/
theorem fool_letIn_elim_equiv {S : Type} [DecidableEq S] {sig : FoolSignature S}
    (M : FoolStructure sig) (ρ : FoolEnv M) {τ₁ τ₂ : FoolSort S}
    (x : ℕ) (t₁ : FoolTerm sig τ₁) (t₂ u : FoolTerm sig τ₂) :
    realizeFoolFormula M ρ (.eq (.letIn x t₁ t₂) u) ↔
      evalFoolTerm M (updateFoolEnv ρ τ₁ x (evalFoolTerm M ρ t₁)) t₂ =
        evalFoolTerm M ρ u := by
  change (evalFoolTerm M (updateFoolEnv ρ τ₁ x (evalFoolTerm M ρ t₁)) t₂ : M.Dom τ₂) =
    (evalFoolTerm M ρ u : M.Dom τ₂) ↔ _
  rfl

/-- Concrete non-degenerate joint witness for many-sorted FOOL (`main.tex:535-538`): a
two-element Boolean sort `Fin 2` (distinct from Lean's `Bool`) paired with integer domain `ℤ` and
natural number domain `ℕ`. -/
theorem fool_ms_nonvacuity :
    let sig : FoolSignature Bool :=
      ⟨Empty, fun e ↦ Empty.elim e, fun e ↦ Empty.elim e, fun e ↦ Empty.elim e,
       Empty, fun e ↦ Empty.elim e, fun e ↦ Empty.elim e⟩
    let M : FoolStructure sig :=
      { Dom := fun τ ↦ match τ with
          | .bool => Fin 2 | .sort false => ℤ | .sort true => ℕ
        nonemptyDom := fun τ ↦ match τ with
          | .bool => ⟨0⟩ | .sort false => ⟨0⟩ | .sort true => ⟨0⟩
        zeroVal := 0
        oneVal := 1
        funMap := fun e ↦ Empty.elim e
        relSet := fun e ↦ Empty.elim e }
    M.HasTwoElementBool ∧
    realizeFoolFormula M
      (fun τ _ ↦ match τ with
        | .bool => (0 : Fin 2) | .sort false => (0 : ℤ) | .sort true => (0 : ℕ))
      (foolBoolDomainSentence sig) := by
  dsimp
  have hTwo :
      ({ Dom := fun τ ↦ match τ with
           | .bool => Fin 2 | .sort false => ℤ | .sort true => ℕ
         nonemptyDom := fun τ ↦ match τ with
           | .bool => ⟨0⟩ | .sort false => ⟨0⟩ | .sort true => ⟨0⟩
         zeroVal := (0 : Fin 2)
         oneVal := (1 : Fin 2)
         funMap := fun e ↦ Empty.elim e
         relSet := fun e ↦ Empty.elim e } :
        FoolStructure ⟨Empty, fun e ↦ Empty.elim e, fun e ↦ Empty.elim e,
          fun e ↦ Empty.elim e, Empty, fun e ↦ Empty.elim e,
          fun e ↦ Empty.elim e⟩).HasTwoElementBool := by
    refine ⟨fun x ↦ ?_, by decide⟩
    match x with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  exact ⟨hTwo, fool_sort_domain_axiom_holds _ hTwo _⟩

end ManySortedFOOL

section ConstructiveSynthesis

/-- Computable recursion-free program AST over `ℤ` (`main.tex:547-551`) representing synthesized
terms with linear integer arithmetic and FOOL-style `if-then-else` branching. -/
inductive SynthProg : Type where
  | input : SynthProg
  | const (k : ℤ) : SynthProg
  | add (p q : SynthProg) : SynthProg
  | sub (p q : SynthProg) : SynthProg
  | neg (p : SynthProg) : SynthProg
  | iteLe (lhs rhs thenBranch elseBranch : SynthProg) : SynthProg
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  instDecidableEqSynthProg instDecidableEqSynthProg.decEq

/-- Constructive evaluation of a synthesized `SynthProg` on an input `x : ℤ`
(`Classical.choice`-free). -/
@[nolint defsWithUnderscore, expose]
def SynthProg.eval (x : ℤ) : SynthProg → ℤ
  | .input => x
  | .const k => k
  | .add p q => p.eval x + q.eval x
  | .sub p q => p.eval x - q.eval x
  | .neg p => - p.eval x
  | .iteLe lhs rhs thenP elseP =>
    if lhs.eval x ≤ rhs.eval x then thenP.eval x else elseP.eval x

/-- Integer inequality literal `lhs ≤ rhs` used in synthesis clauses. -/
structure SynthLit : Type where
  /-- Left-hand term. -/
  lhs : SynthProg
  /-- Right-hand term. -/
  rhs : SynthProg
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  SynthLit.lhs SynthLit.rhs instDecidableEqSynthLit instDecidableEqSynthLit.decEq

/-- Computable truth evaluation of `SynthLit` at `x : ℤ`. -/
@[nolint defsWithUnderscore, expose]
def SynthLit.eval (x : ℤ) (l : SynthLit) : Bool :=
  decide (l.lhs.eval x ≤ l.rhs.eval x)

/-- Exact integer negation `rhs + 1 ≤ lhs` of `lhs ≤ rhs`. -/
@[nolint defsWithUnderscore, expose]
def SynthLit.negate (l : SynthLit) : SynthLit :=
  ⟨.add l.rhs (.const 1), l.lhs⟩

private theorem synthLit_negate_eval (x : ℤ) (l : SynthLit) :
    l.negate.eval x = ! l.eval x := by
  simp only [SynthLit.eval, SynthLit.negate, SynthProg.eval]
  by_cases h : l.lhs.eval x ≤ l.rhs.eval x
  · have hNot : ¬ (l.rhs.eval x + 1 ≤ l.lhs.eval x) := by omega
    simp [h, hNot]
  · have hGt : l.rhs.eval x + 1 ≤ l.lhs.eval x := by omega
    simp [h, hGt]

/-- A synthesis clause is a list of `SynthLit` literals. -/
@[nolint defsWithUnderscore]
abbrev SynthClause : Type := List SynthLit

/-- Computable disjunction evaluation of a `SynthClause` at `x : ℤ`. -/
@[nolint defsWithUnderscore, expose]
def SynthClause.eval (x : ℤ) (c : SynthClause) : Bool :=
  c.any (fun l ↦ l.eval x)

/-- An answer-literal clause `(c, ans)` represents `∀ x : ℤ, c(x) ∨ R(x, ans(x))`
(`main.tex:548-550`). -/
@[nolint defsWithUnderscore]
abbrev AnswerClause : Type := SynthClause × SynthProg

/-- Vampire-style constructive answer-literal derivation calculus (`main.tex:548-550`) with
resolution and `if-then-else` answer merging (`resolveMerge`). -/
inductive AnswerDerives (R : ℤ → ℤ → Prop) (Γ : List AnswerClause) : AnswerClause → Prop where
  | assume {c p} : (c, p) ∈ Γ → AnswerDerives R Γ (c, p)
  | validClause {c p} : (∀ x : ℤ, c.eval x = true) → AnswerDerives R Γ (c, p)
  | resolveMerge {l c₁ c₂ p₁ p₂} :
      AnswerDerives R Γ (l :: c₁, p₁) →
      AnswerDerives R Γ (l.negate :: c₂, p₂) →
      AnswerDerives R Γ (c₁ ++ c₂, .iteLe l.lhs l.rhs p₂ p₁)
  | weaken {c₁ c₂ p} :
      (∀ x : ℤ, c₁.eval x = true → c₂.eval x = true) →
      AnswerDerives R Γ (c₁, p) →
      AnswerDerives R Γ (c₂, p)

/-- Soundness of the answer-literal synthesis calculus (`main.tex:548-550`). -/
theorem answer_derives_sound {R : ℤ → ℤ → Prop} {Γ : List AnswerClause}
    (hΓ : ∀ ac ∈ Γ, ∀ x : ℤ, ac.1.eval x = true ∨ R x (ac.2.eval x))
    {ac : AnswerClause} (hDer : AnswerDerives R Γ ac) :
    ∀ x : ℤ, ac.1.eval x = true ∨ R x (ac.2.eval x) := by
  induction hDer with
  | assume hMem => exact hΓ _ hMem
  | validClause hValid => exact fun x ↦ Or.inl (hValid x)
  | @resolveMerge l c₁ c₂ p₁ p₂ _ _ ih1 ih2 =>
    intro x
    simp only [SynthClause.eval, List.any_append, Bool.or_eq_true, SynthProg.eval]
    by_cases hl : l.eval x = true
    · have hlNeg : l.negate.eval x = false := by
        rw [synthLit_negate_eval, hl]; rfl
      have hCond : l.lhs.eval x ≤ l.rhs.eval x := by
        simpa [SynthLit.eval] using hl
      simp only [hCond, ↓reduceIte]
      rcases ih2 x with h2 | hR2
      · simp only [SynthClause.eval, List.any_cons, Bool.or_eq_true, hlNeg] at h2
        rcases h2 with hFalse | hC2
        · exact absurd hFalse Bool.false_ne_true
        · exact Or.inl (Or.inr hC2)
      · exact Or.inr hR2
    · have hlFalse : l.eval x = false := by
        cases h : l.eval x <;> simp_all
      have hCond : ¬ (l.lhs.eval x ≤ l.rhs.eval x) := by
        simpa [SynthLit.eval] using hlFalse
      simp only [hCond, ↓reduceIte]
      rcases ih1 x with h1 | hR1
      · simp only [SynthClause.eval, List.any_cons, Bool.or_eq_true, hlFalse] at h1
        rcases h1 with hFalse | hC1
        · exact absurd hFalse Bool.false_ne_true
        · exact Or.inl (Or.inl hC1)
      · exact Or.inr hR1
  | weaken hImp _ ih =>
    intro x
    rcases ih x with h1 | hR
    · exact Or.inl (hImp x h1)
    · exact Or.inr hR

/-- Constructive program extraction from an empty-clause answer derivation (`main.tex:548-550`):
whenever `AnswerDerives R Γ ([], p)` is derived from valid assumptions `Γ`, the computable
program `p.eval : ℤ → ℤ` satisfies `∀ x : ℤ, R x (p.eval x)` without `Classical.choice`. -/
theorem synthesize_program_from_answer_derivation {R : ℤ → ℤ → Prop}
    {Γ : List AnswerClause}
    (hΓ : ∀ ac ∈ Γ, ∀ x : ℤ, ac.1.eval x = true ∨ R x (ac.2.eval x))
    {p : SynthProg} (hDer : AnswerDerives R Γ ([], p)) :
    ∀ x : ℤ, R x (p.eval x) := by
  intro x
  rcases answer_derives_sound hΓ hDer x with hEmpty | hR
  · simp [SynthClause.eval] at hEmpty
  · exact hR

/-- Specification `R x y := x ≤ y ∧ 0 ≤ y` (`∀ x : ℤ, ∃ y : ℤ, x ≤ y ∧ 0 ≤ y`) used to
demonstrate constructive synthesis of `if x ≤ 0 then 0 else x`. -/
@[nolint defsWithUnderscore, expose]
def synthMaxZeroSpec (x y : ℤ) : Prop :=
  x ≤ y ∧ 0 ≤ y

/-- Synthesized recursion-free program `if x ≤ 0 then 0 else x`. -/
@[nolint defsWithUnderscore, expose]
def synthMaxZeroProg : SynthProg :=
  .iteLe .input (.const 0) (.const 0) .input

/-- Concrete answer-literal derivation synthesizing `synthMaxZeroProg` via `if-then-else`
merging (`main.tex:548-550`). -/
theorem synth_max_zero_derivation :
    AnswerDerives synthMaxZeroSpec
      [([SynthLit.mk .input (.const 0)], .input),
       ([(SynthLit.mk .input (.const 0)).negate], .const 0)]
      ([], synthMaxZeroProg) := by
  have h1 : AnswerDerives synthMaxZeroSpec
      [([SynthLit.mk .input (.const 0)], .input),
       ([(SynthLit.mk .input (.const 0)).negate], .const 0)]
      ([SynthLit.mk .input (.const 0)], .input) :=
    AnswerDerives.assume (by simp)
  have h2 : AnswerDerives synthMaxZeroSpec
      [([SynthLit.mk .input (.const 0)], .input),
       ([(SynthLit.mk .input (.const 0)).negate], .const 0)]
      ([(SynthLit.mk .input (.const 0)).negate], .const 0) :=
    AnswerDerives.assume (by simp)
  exact AnswerDerives.resolveMerge h1 h2

/-- Constructive correctness of `synthMaxZeroProg` extracted from `synth_max_zero_derivation`,
together with concrete computable evaluations on `-3` and `5`. -/
theorem synth_max_zero_correct :
    (∀ x : ℤ, synthMaxZeroSpec x (synthMaxZeroProg.eval x)) ∧
    synthMaxZeroProg.eval (-3) = 0 ∧
    synthMaxZeroProg.eval 5 = 5 := by
  refine ⟨synthesize_program_from_answer_derivation ?_ synth_max_zero_derivation,
    by decide, by decide⟩
  intro ac hMem x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · by_cases hx : 0 ≤ x
    · right
      exact ⟨le_refl x, hx⟩
    · left
      change (decide (x ≤ 0) || false) = true
      rw [Bool.or_false]
      exact decide_eq_true (by omega)
  · by_cases hx : x ≤ 0
    · right
      exact ⟨hx, le_refl 0⟩
    · left
      change (decide (0 + 1 ≤ x) || false) = true
      rw [Bool.or_false]
      exact decide_eq_true (by omega)

end ConstructiveSynthesis

end Papers.arxiv_2506_03030

end
