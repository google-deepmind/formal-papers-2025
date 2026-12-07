module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, "Notes on applicative
   matching logic", arXiv:2506.10088 (v3), https://arxiv.org/abs/2506.10088. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.Variables
public import Papers.arxiv_2506_10088.Positivity
public import Papers.arxiv_2506_10088.SubstitutionEVar
public import Papers.arxiv_2506_10088.Substitution
public import Papers.arxiv_2506_10088.Contexts
public import Papers.arxiv_2506_10088.ContextsAndDerived
public import Papers.arxiv_2506_10088.Semantics
public import Papers.arxiv_2506_10088.Consequence
public import Papers.arxiv_2506_10088.Tautologies

import Papers.arxiv_2506_10088.SemanticSubstitutions
import Papers.arxiv_2506_10088.PredicatesAndRules
import Papers.arxiv_2506_10088.ApplicationLaws
import Papers.arxiv_2506_10088.FixpointAndSetVarLaws
import Papers.arxiv_2506_10088.ContextLaws

/-!
# AML Proof System, `Γ`-Proofs, Derived Rules, and Soundness Theorems

This module formalizes the Hilbert-style proof system $\mathcal{P}$ for applicative matching
logic (AML), its restricted fragments $\mathcal{P}_{\models_s}$ and $\mathcal{P}_{\models_l}$,
linear `Γ`-proofs, derived rules, and the soundness theorems for strong, local, and global
semantic consequence from Sections 4–5 and Appendix A (`fig:PSAML`) of Laurenţiu Leuştean,
*Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard Lean axioms.

## Main Definitions and Results

- `IsAMLAxiom`: all eight axiom schemas of $\mathcal{P}$ (`Tautology`, `∃-Quantifier`,
  `Propagation_⊥`, `Propagation_∨`, `Propagation_∃`, `Pre-Fixpoint`, `Existence`,
  `Singleton Variable`), with universe-polymorphic constructor `IsAMLAxiom.of_tautology` and
  semantic validity `IsAMLAxiom.valid`.
- `RuleConfig`, `ruleConfigSsc`, `ruleConfigLsc`, `ruleConfigFull`: rule-enablement switches
  for $\mathcal{P}_{\models_s}$, $\mathcal{P}_{\models_l}$, and $\mathcal{P}$.
- `ProvableWith`, `ProvableSsc`, `ProvableLsc`, `Provable`: inductive provability from `Γ`.
- `ProvableAlt`, `provableWith_iff_alt`, `induction_pspat`: intersection characterization and
  induction principle on `Γ`-theorems.
- `ProvableSetWith`, `ProvableSet`, `IsTheoremWith`, `IsTheorem`, and the four basic closure
  properties of `Thm(Γ)` (monotonicity, weakening from theorems, cut, and idempotence).
- `IsProofStepWith`, `IsProofWith`, `IsProofOfWith`, `provableWith_iff_exists_proof`:
  equivalence between inductive derivability and finite `Γ`-proof sequences.
- `provableWith_of_tautology_patIff`: derived rule for tautological equivalence.
- `soundness_ssc`, `soundness_lsc`, `soundness_gsc`: soundness of $\mathcal{P}_{\models_s}$,
  $\mathcal{P}_{\models_l}$, and $\mathcal{P}$ for strong, local, and global consequence.
- `provable_existence` and `not_provable_patBot`: non-vacuity and consistency of $\mathcal{P}$.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

/-! ## Axiom Schemas of $\mathcal{P}$ -/

section Axioms

variable {Sig : Type u}

/-- The eight axiom schemas of the AML proof system $\mathcal{P}$:
`Tautology`, `∃-Quantifier`, `Propagation_⊥`, `Propagation_∨`, `Propagation_∃`,
`Pre-Fixpoint`, `Existence`, and `Singleton Variable`.

In `tautology`, the carrier universe is fixed to `u` (matching `Sig : Type u`) so `IsAMLAxiom`
carries no extra universe parameter; use `IsAMLAxiom.of_tautology` for arbitrary universe `v`.
In `propExRight`, the consequent is `Pattern.ex x (Pattern.appl ψ φ)` per maximal right scope
of quantifiers. -/
inductive IsAMLAxiom {Sig : Type u} : Pattern Sig → Prop where
  /-- **Tautology**: `φ` whenever `φ` is a propositional tautology. -/
  | tautology {φ : Pattern Sig} (h : Tautology.{u, u} φ) : IsAMLAxiom φ
  /-- **∃-Quantifier**: `φ[y/x] → ∃ x. φ` whenever `x` is free for `y` in `φ`. -/
  | exQuant {x y : EVar} {φ : Pattern Sig} (hfree : IsFreeForE x (Pattern.evar y) φ) :
      IsAMLAxiom (Pattern.imp (subfE x (Pattern.evar y) φ) (Pattern.ex x φ))
  /-- **Propagation_⊥** (right): `φ ⊥ → ⊥`. -/
  | propBotRight (φ : Pattern Sig) :
      IsAMLAxiom (Pattern.imp (Pattern.appl φ patBot) patBot)
  /-- **Propagation_⊥** (left): `⊥ φ → ⊥`. -/
  | propBotLeft (φ : Pattern Sig) :
      IsAMLAxiom (Pattern.imp (Pattern.appl patBot φ) patBot)
  /-- **Propagation_∨** (left): `(φ ∨ ψ) χ → φ χ ∨ ψ χ`. -/
  | propOrLeft (φ ψ χ : Pattern Sig) :
      IsAMLAxiom (Pattern.imp (Pattern.appl (patOr φ ψ) χ)
        (patOr (Pattern.appl φ χ) (Pattern.appl ψ χ)))
  /-- **Propagation_∨** (right): `χ (φ ∨ ψ) → χ φ ∨ χ ψ`. -/
  | propOrRight (φ ψ χ : Pattern Sig) :
      IsAMLAxiom (Pattern.imp (Pattern.appl χ (patOr φ ψ))
        (patOr (Pattern.appl χ φ) (Pattern.appl χ ψ)))
  /-- **Propagation_∃** (left): `(∃ x. φ) ψ → ∃ x. (φ ψ)` when `x ∉ FV(ψ)`. -/
  | propExLeft {x : EVar} {φ ψ : Pattern Sig} (hx : x ∉ freeEVar ψ) :
      IsAMLAxiom (Pattern.imp (Pattern.appl (Pattern.ex x φ) ψ)
        (Pattern.ex x (Pattern.appl φ ψ)))
  /-- **Propagation_∃** (right): `ψ (∃ x. φ) → ∃ x. (ψ φ)` when `x ∉ FV(ψ)`. -/
  | propExRight {x : EVar} {φ ψ : Pattern Sig} (hx : x ∉ freeEVar ψ) :
      IsAMLAxiom (Pattern.imp (Pattern.appl ψ (Pattern.ex x φ))
        (Pattern.ex x (Pattern.appl ψ φ)))
  /-- **Pre-Fixpoint**: `φ[μ X. φ / X] → μ X. φ` when `φ` is positive in `X` and `X` is free
  for `μ X. φ` in `φ`. -/
  | preFixpoint {X : SVar} {φ : Pattern Sig} (hpos : IsPositiveIn φ X)
      (hfree : IsFreeForS X (Pattern.mu X φ) φ) :
      IsAMLAxiom (Pattern.imp (subfS X (Pattern.mu X φ) φ) (Pattern.mu X φ))
  /-- **Existence**: `∃ x. x`. -/
  | existence (x : EVar) : IsAMLAxiom (Pattern.ex x (Pattern.evar x))
  /-- **Singleton Variable**: `¬ (C₁[x ∧ φ] ∧ C₂[x ∧ ¬ φ])`. -/
  | singletonVar (C₁ C₂ : AMLContext Sig) (x : EVar) (φ : Pattern Sig) :
      IsAMLAxiom (patNeg (patAnd (C₁.subst (patAnd (Pattern.evar x) φ))
        (C₂.subst (patAnd (Pattern.evar x) (patNeg φ)))))

/-- Universe-polymorphic tautology axiom constructor: any `Tautology.{u, v} φ` is an axiom of
$\mathcal{P}$. -/
theorem IsAMLAxiom.of_tautology {φ : Pattern Sig} (h : Tautology.{u, v} φ) :
    IsAMLAxiom φ :=
  IsAMLAxiom.tautology ((tautology_universe_equiv.{u, v, u} φ).mp h)

/-- Every axiom of $\mathcal{P}$ is semantically valid in every carrier universe `v`. -/
theorem IsAMLAxiom.valid {φ : Pattern Sig} (h : IsAMLAxiom φ) : Valid.{u, v} φ := by
  cases h with
  | tautology ht =>
      exact ((tautology_universe_equiv.{u, u, v} _).mp ht).valid
  | exQuant hfree =>
      exact valid_subfE_imp_ex.{u, v} hfree
  | propBotRight ψ =>
      exact ((valid_patIff_iff.{u, v} _ _).mp (valid_appl_patBot_right.{u, v} ψ)).1
  | propBotLeft ψ =>
      exact ((valid_patIff_iff.{u, v} _ _).mp (valid_appl_patBot_left.{u, v} ψ)).1
  | propOrLeft ψ₁ ψ₂ χ =>
      exact ((valid_patIff_iff.{u, v} _ _).mp (valid_appl_patOr_left.{u, v} ψ₁ ψ₂ χ)).1
  | propOrRight ψ₁ ψ₂ χ =>
      exact ((valid_patIff_iff.{u, v} _ _).mp (valid_appl_patOr_right.{u, v} ψ₁ ψ₂ χ)).1
  | propExLeft hx =>
      exact ((valid_patIff_iff.{u, v} _ _).mp (valid_appl_ex_left.{u, v} _ _ _ hx)).1
  | propExRight hx =>
      exact ((valid_patIff_iff.{u, v} _ _).mp (valid_appl_ex_right.{u, v} _ _ _ hx)).1
  | preFixpoint hpos hfree =>
      exact valid_pre_fixpoint_imp.{u, v} hpos hfree
  | existence x =>
      exact valid_ex_self.{u, v} x
  | singletonVar C₁ C₂ x ψ =>
      exact valid_singleton_variable.{u, v} C₁ C₂ ψ x

end Axioms

/-! ## Rule Configurations and Inductive Provability -/

section Provability

variable {Sig : Type u}

/-- Configuration specifying which optional deduction rules (beyond modus ponens) are active in
a fragment of the AML proof system $\mathcal{P}$. -/
structure RuleConfig where
  /-- Whether the `∃`-quantifier rule is enabled. -/
  allowExRule : Bool
  /-- Whether the left and right framing rules are enabled. -/
  allowFraming : Bool
  /-- Whether the set variable substitution rule is enabled. -/
  allowSVarSub : Bool
  /-- Whether the Knaster–Tarski rule is enabled. -/
  allowKT : Bool
  deriving DecidableEq

/-- Rule configuration for $\mathcal{P}_{\models_s}$: modus ponens only. -/
def ruleConfigSsc : RuleConfig := ⟨false, false, false, false⟩
theorem ruleConfigSsc_def : ruleConfigSsc = ⟨false, false, false, false⟩ := by rw [ruleConfigSsc]
@[simp] theorem ruleConfigSsc_allowExRule : ruleConfigSsc.allowExRule = false := by
  rw [ruleConfigSsc_def]
@[simp] theorem ruleConfigSsc_allowFraming : ruleConfigSsc.allowFraming = false := by
  rw [ruleConfigSsc_def]
@[simp] theorem ruleConfigSsc_allowSVarSub : ruleConfigSsc.allowSVarSub = false := by
  rw [ruleConfigSsc_def]
@[simp] theorem ruleConfigSsc_allowKT : ruleConfigSsc.allowKT = false := by rw [ruleConfigSsc_def]

/-- Rule configuration for $\mathcal{P}_{\models_l}$: modus ponens, framing, and
Knaster–Tarski. -/
def ruleConfigLsc : RuleConfig := ⟨false, true, false, true⟩
theorem ruleConfigLsc_def : ruleConfigLsc = ⟨false, true, false, true⟩ := by rw [ruleConfigLsc]
@[simp] theorem ruleConfigLsc_allowExRule : ruleConfigLsc.allowExRule = false := by
  rw [ruleConfigLsc_def]
@[simp] theorem ruleConfigLsc_allowFraming : ruleConfigLsc.allowFraming = true := by
  rw [ruleConfigLsc_def]
@[simp] theorem ruleConfigLsc_allowSVarSub : ruleConfigLsc.allowSVarSub = false := by
  rw [ruleConfigLsc_def]
@[simp] theorem ruleConfigLsc_allowKT : ruleConfigLsc.allowKT = true := by rw [ruleConfigLsc_def]

/-- Rule configuration for the full AML proof system $\mathcal{P}$: all five deduction rules. -/
def ruleConfigFull : RuleConfig := ⟨true, true, true, true⟩
theorem ruleConfigFull_def : ruleConfigFull = ⟨true, true, true, true⟩ := by rw [ruleConfigFull]
@[simp] theorem ruleConfigFull_allowExRule : ruleConfigFull.allowExRule = true := by
  rw [ruleConfigFull_def]
@[simp] theorem ruleConfigFull_allowFraming : ruleConfigFull.allowFraming = true := by
  rw [ruleConfigFull_def]
@[simp] theorem ruleConfigFull_allowSVarSub : ruleConfigFull.allowSVarSub = true := by
  rw [ruleConfigFull_def]
@[simp] theorem ruleConfigFull_allowKT : ruleConfigFull.allowKT = true := by
  rw [ruleConfigFull_def]

/-- Inductive definition of `Γ`-theorems under rule configuration `R`.
Every axiom and every pattern in `Γ` is derivable, and derivability is closed under modus ponens
and whichever optional inference rules are enabled in `R`. -/
inductive ProvableWith (R : RuleConfig) {Sig : Type u} (Γ : Set (Pattern Sig)) :
    Pattern Sig → Prop where
  /-- Every axiom of $\mathcal{P}$ is a `Γ`-theorem. -/
  | ax {φ : Pattern Sig} (h : IsAMLAxiom φ) : ProvableWith R Γ φ
  /-- Every hypothesis in `Γ` is a `Γ`-theorem. -/
  | hyp {φ : Pattern Sig} (h : φ ∈ Γ) : ProvableWith R Γ φ
  /-- **Modus ponens**: from `φ` and `φ → ψ`, infer `ψ`. -/
  | mp {φ ψ : Pattern Sig} (hφ : ProvableWith R Γ φ)
      (himp : ProvableWith R Γ (Pattern.imp φ ψ)) :
      ProvableWith R Γ ψ
  /-- **∃-quantifier rule**: from `φ → ψ`, infer `(∃ x. φ) → ψ`, when `x ∉ FV(ψ)`. -/
  | exRule (hen : R.allowExRule = true) {x : EVar} {φ ψ : Pattern Sig}
      (hx : x ∉ freeEVar ψ) (h : ProvableWith R Γ (Pattern.imp φ ψ)) :
      ProvableWith R Γ (Pattern.imp (Pattern.ex x φ) ψ)
  /-- **Framing** (left argument): from `φ → ψ`, infer `φ χ → ψ χ`. -/
  | framingLeft (hen : R.allowFraming = true) {φ ψ : Pattern Sig} (χ : Pattern Sig)
      (h : ProvableWith R Γ (Pattern.imp φ ψ)) :
      ProvableWith R Γ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))
  /-- **Framing** (right argument): from `φ → ψ`, infer `χ φ → χ ψ`. -/
  | framingRight (hen : R.allowFraming = true) {φ ψ : Pattern Sig} (χ : Pattern Sig)
      (h : ProvableWith R Γ (Pattern.imp φ ψ)) :
      ProvableWith R Γ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))
  /-- **Set Variable Substitution**: from `φ`, infer `φ[ψ/X]` when `X` is free for `ψ` in `φ`. -/
  | svarSub (hen : R.allowSVarSub = true) {X : SVar} {φ ψ : Pattern Sig}
      (hfree : IsFreeForS X ψ φ) (h : ProvableWith R Γ φ) :
      ProvableWith R Γ (subfS X ψ φ)
  /-- **Knaster–Tarski**: from `φ[ψ/X] → ψ`, infer `μ X. φ → ψ` when `X` is free for `ψ` in
  `φ`. -/
  | knasterTarski (hen : R.allowKT = true) {X : SVar} {φ ψ : Pattern Sig}
      (hfree : IsFreeForS X ψ φ) (h : ProvableWith R Γ (Pattern.imp (subfS X ψ φ) ψ)) :
      ProvableWith R Γ (Pattern.imp (Pattern.mu X φ) ψ)

/-- Provability in $\mathcal{P}_{\models_s}$ (modus ponens only). -/
abbrev ProvableSsc {Sig : Type u} (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ProvableWith ruleConfigSsc Γ φ

/-- Provability in $\mathcal{P}_{\models_l}$ (modus ponens, framing, and Knaster–Tarski). -/
abbrev ProvableLsc {Sig : Type u} (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ProvableWith ruleConfigLsc Γ φ

/-- Provability in the full AML proof system $\mathcal{P}$ (`Γ ⊢ φ`). -/
abbrev Provable {Sig : Type u} (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ProvableWith ruleConfigFull Γ φ

/-- Monotonicity of provability in the rule configuration. -/
theorem provableWith_mono_config {R₁ R₂ : RuleConfig} {Γ : Set (Pattern Sig)}
    {φ : Pattern Sig}
    (hex : R₁.allowExRule = true → R₂.allowExRule = true)
    (hfr : R₁.allowFraming = true → R₂.allowFraming = true)
    (hsub : R₁.allowSVarSub = true → R₂.allowSVarSub = true)
    (hkt : R₁.allowKT = true → R₂.allowKT = true)
    (h : ProvableWith R₁ Γ φ) : ProvableWith R₂ Γ φ := by
  induction h with
  | ax hax => exact ProvableWith.ax hax
  | hyp hmem => exact ProvableWith.hyp hmem
  | mp _ _ ihφ ihimp => exact ProvableWith.mp ihφ ihimp
  | exRule hen hx _ ih => exact ProvableWith.exRule (hex hen) hx ih
  | framingLeft hen χ _ ih => exact ProvableWith.framingLeft (hfr hen) χ ih
  | framingRight hen χ _ ih => exact ProvableWith.framingRight (hfr hen) χ ih
  | svarSub hen hfree _ ih => exact ProvableWith.svarSub (hsub hen) hfree ih
  | knasterTarski hen hfree _ ih => exact ProvableWith.knasterTarski (hkt hen) hfree ih

/-- Every $\mathcal{P}_{\models_s}$-derivation is a $\mathcal{P}_{\models_l}$-derivation. -/
theorem provableSsc_imp_provableLsc {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (h : ProvableSsc Γ φ) : ProvableLsc Γ φ :=
  provableWith_mono_config (fun h => by simp at h) (fun h => by simp at h)
    (fun h => by simp at h) (fun h => by simp at h) h

/-- Every $\mathcal{P}_{\models_l}$-derivation is a $\mathcal{P}$-derivation. -/
theorem provableLsc_imp_provable {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (h : ProvableLsc Γ φ) : Provable Γ φ :=
  provableWith_mono_config (fun h => by simp at h) (fun _ => rfl)
    (fun h => by simp at h) (fun _ => rfl) h

/-- A set of patterns `Δ` is closed under all deduction rules enabled in `R`. -/
def IsRuleClosed (R : RuleConfig) {Sig : Type u} (Δ : Set (Pattern Sig)) : Prop :=
  (∀ φ ψ, φ ∈ Δ → Pattern.imp φ ψ ∈ Δ → ψ ∈ Δ) ∧
  (R.allowExRule = true → ∀ (x : EVar) (φ ψ : Pattern Sig),
    x ∉ freeEVar ψ → Pattern.imp φ ψ ∈ Δ → Pattern.imp (Pattern.ex x φ) ψ ∈ Δ) ∧
  (R.allowFraming = true → ∀ (φ ψ χ : Pattern Sig),
    Pattern.imp φ ψ ∈ Δ → Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ) ∈ Δ) ∧
  (R.allowFraming = true → ∀ (φ ψ χ : Pattern Sig),
    Pattern.imp φ ψ ∈ Δ → Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ) ∈ Δ) ∧
  (R.allowSVarSub = true → ∀ (X : SVar) (φ ψ : Pattern Sig),
    IsFreeForS X ψ φ → φ ∈ Δ → subfS X ψ φ ∈ Δ) ∧
  (R.allowKT = true → ∀ (X : SVar) (φ ψ : Pattern Sig),
    IsFreeForS X ψ φ → Pattern.imp (subfS X ψ φ) ψ ∈ Δ →
      Pattern.imp (Pattern.mu X φ) ψ ∈ Δ)

/-- Definitional unfolding of `IsRuleClosed`. -/
theorem isRuleClosed_def (R : RuleConfig) (Δ : Set (Pattern Sig)) :
    IsRuleClosed R Δ ↔
      (∀ φ ψ, φ ∈ Δ → Pattern.imp φ ψ ∈ Δ → ψ ∈ Δ) ∧
      (R.allowExRule = true → ∀ (x : EVar) (φ ψ : Pattern Sig),
        x ∉ freeEVar ψ → Pattern.imp φ ψ ∈ Δ → Pattern.imp (Pattern.ex x φ) ψ ∈ Δ) ∧
      (R.allowFraming = true → ∀ (φ ψ χ : Pattern Sig),
        Pattern.imp φ ψ ∈ Δ → Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ) ∈ Δ) ∧
      (R.allowFraming = true → ∀ (φ ψ χ : Pattern Sig),
        Pattern.imp φ ψ ∈ Δ → Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ) ∈ Δ) ∧
      (R.allowSVarSub = true → ∀ (X : SVar) (φ ψ : Pattern Sig),
        IsFreeForS X ψ φ → φ ∈ Δ → subfS X ψ φ ∈ Δ) ∧
      (R.allowKT = true → ∀ (X : SVar) (φ ψ : Pattern Sig),
        IsFreeForS X ψ φ → Pattern.imp (subfS X ψ φ) ψ ∈ Δ →
          Pattern.imp (Pattern.mu X φ) ψ ∈ Δ) := by
  rw [IsRuleClosed]

/-- Alternative definition of `Γ`-theorems as the intersection of all sets containing every
axiom, containing `Γ`, and closed under all deduction rules enabled in `R`. -/
def ProvableAlt (R : RuleConfig) {Sig : Type u} (Γ : Set (Pattern Sig))
    (φ : Pattern Sig) : Prop :=
  φ ∈ ⋂₀ {Δ : Set (Pattern Sig) |
    (∀ ψ, IsAMLAxiom ψ → ψ ∈ Δ) ∧ Γ ⊆ Δ ∧ IsRuleClosed R Δ}

/-- Definitional unfolding of `ProvableAlt`. -/
theorem provableAlt_def (R : RuleConfig) (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    ProvableAlt R Γ φ ↔
      φ ∈ ⋂₀ {Δ : Set (Pattern Sig) |
        (∀ ψ, IsAMLAxiom ψ → ψ ∈ Δ) ∧ Γ ⊆ Δ ∧ IsRuleClosed R Δ} := by
  rw [ProvableAlt]

/-- Characterization of `ProvableAlt` via universal quantification over closed supersets. -/
@[simp]
theorem provableAlt_iff (R : RuleConfig) (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    ProvableAlt R Γ φ ↔
      ∀ Δ : Set (Pattern Sig),
        (∀ ψ, IsAMLAxiom ψ → ψ ∈ Δ) → Γ ⊆ Δ → IsRuleClosed R Δ → φ ∈ Δ := by
  rw [provableAlt_def, Set.mem_sInter]
  constructor
  · intro h Δ hax hΓ hrules
    exact h Δ ⟨hax, hΓ, hrules⟩
  · intro h Δ ⟨hax, hΓ, hrules⟩
    exact h Δ hax hΓ hrules

/-- Equivalence of the inductive and intersection definitions of `Γ`-theorems. -/
theorem provableWith_iff_alt (R : RuleConfig) (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    ProvableWith R Γ φ ↔ ProvableAlt R Γ φ := by
  rw [provableAlt_iff]
  constructor
  · intro h Δ hax hΓ hrules
    rcases (isRuleClosed_def R Δ).mp hrules with ⟨hmp, hex, hfl, hfr, hsub, hkt⟩
    induction h with
    | ax ha => exact hax _ ha
    | hyp hmem => exact hΓ hmem
    | mp _ _ ihφ ihimp => exact hmp _ _ ihφ ihimp
    | exRule hen hx _ ih => exact hex hen _ _ _ hx ih
    | framingLeft hen χ _ ih => exact hfl hen _ _ χ ih
    | framingRight hen χ _ ih => exact hfr hen _ _ χ ih
    | svarSub hen hfree _ ih => exact hsub hen _ _ _ hfree ih
    | knasterTarski hen hfree _ ih => exact hkt hen _ _ _ hfree ih
  · intro h
    refine h {ψ | ProvableWith R Γ ψ} (fun _ ha => ProvableWith.ax ha)
      (fun _ hmem => ProvableWith.hyp hmem) ?_
    rw [isRuleClosed_def]
    exact ⟨fun _ _ hφ himp => ProvableWith.mp hφ himp,
      fun hen _ _ _ hx h => ProvableWith.exRule hen hx h,
      fun hen _ _ χ h => ProvableWith.framingLeft hen χ h,
      fun hen _ _ χ h => ProvableWith.framingRight hen χ h,
      fun hen _ _ _ hfree h => ProvableWith.svarSub hen hfree h,
      fun hen _ _ _ hfree h => ProvableWith.knasterTarski hen hfree h⟩

/-- Induction principle on `Γ`-theorems: any set `Δ` containing all axioms and `Γ` and closed
under all enabled inference rules contains every `Γ`-theorem. -/
theorem induction_pspat {R : RuleConfig} {Γ Δ : Set (Pattern Sig)}
    (hax : ∀ ψ, IsAMLAxiom ψ → ψ ∈ Δ)
    (hΓ : Γ ⊆ Δ)
    (hrules : IsRuleClosed R Δ) :
    {φ | ProvableWith R Γ φ} ⊆ Δ :=
  fun φ hφ => (provableAlt_iff R Γ φ).mp ((provableWith_iff_alt R Γ φ).mp hφ) Δ hax hΓ hrules

/-- Set-level provability `Γ ⊢ Δ` under rule configuration `R`: every pattern in `Δ` is a
`Γ`-theorem. -/
def ProvableSetWith (R : RuleConfig) {Sig : Type u} (Γ Δ : Set (Pattern Sig)) : Prop :=
  ∀ φ ∈ Δ, ProvableWith R Γ φ

/-- Definitional unfolding of `ProvableSetWith`. -/
theorem provableSetWith_def (R : RuleConfig) (Γ Δ : Set (Pattern Sig)) :
    ProvableSetWith R Γ Δ ↔ ∀ φ ∈ Δ, ProvableWith R Γ φ := by
  rw [ProvableSetWith]

@[simp]
theorem provableSetWith_iff (R : RuleConfig) (Γ Δ : Set (Pattern Sig)) :
    ProvableSetWith R Γ Δ ↔ ∀ φ ∈ Δ, ProvableWith R Γ φ :=
  provableSetWith_def R Γ Δ

/-- Set-level provability `Γ ⊢ Δ` in the full AML proof system $\mathcal{P}$. -/
abbrev ProvableSet {Sig : Type u} (Γ Δ : Set (Pattern Sig)) : Prop :=
  ProvableSetWith ruleConfigFull Γ Δ

/-- Predicate expressing that `φ` is a theorem under rule configuration `R` (`⊢ φ`),
i.e., `∅ ⊢ φ`. -/
def IsTheoremWith (R : RuleConfig) {Sig : Type u} : Pattern Sig → Prop :=
  fun φ => ProvableWith R ∅ φ

/-- Definitional unfolding of `IsTheoremWith`. -/
theorem isTheoremWith_def (R : RuleConfig) (φ : Pattern Sig) :
    IsTheoremWith R φ ↔ ProvableWith R ∅ φ := by
  rw [IsTheoremWith]

@[simp]
theorem isTheoremWith_iff (R : RuleConfig) (φ : Pattern Sig) :
    IsTheoremWith R φ ↔ ProvableWith R ∅ φ :=
  isTheoremWith_def R φ

/-- Predicate expressing that `φ` is a theorem of the full AML proof system $\mathcal{P}$
(`⊢ φ`). -/
abbrev IsTheorem {Sig : Type u} : Pattern Sig → Prop :=
  IsTheoremWith ruleConfigFull

/-- Basic property (i) of `Thm(Γ)`: monotonicity with respect to hypothesis inclusion
(`Δ ⊆ Γ` implies `Thm(Δ) ⊆ Thm(Γ)`). -/
theorem provableWith_mono {R : RuleConfig} {Γ Δ : Set (Pattern Sig)} {φ : Pattern Sig}
    (hsub : Δ ⊆ Γ) (h : ProvableWith R Δ φ) : ProvableWith R Γ φ := by
  induction h with
  | ax ha => exact ProvableWith.ax ha
  | hyp hmem => exact ProvableWith.hyp (hsub hmem)
  | mp _ _ ihφ ihimp => exact ProvableWith.mp ihφ ihimp
  | exRule hen hx _ ih => exact ProvableWith.exRule hen hx ih
  | framingLeft hen χ _ ih => exact ProvableWith.framingLeft hen χ ih
  | framingRight hen χ _ ih => exact ProvableWith.framingRight hen χ ih
  | svarSub hen hfree _ ih => exact ProvableWith.svarSub hen hfree ih
  | knasterTarski hen hfree _ ih => exact ProvableWith.knasterTarski hen hfree ih

/-- Basic property (ii) of `Thm(Γ)`: every theorem (`∅ ⊢ φ`) is a `Γ`-theorem. -/
theorem provableWith_of_isTheoremWith {R : RuleConfig} {Γ : Set (Pattern Sig)}
    {φ : Pattern Sig} (h : IsTheoremWith R φ) : ProvableWith R Γ φ :=
  provableWith_mono (Set.empty_subset Γ) ((isTheoremWith_def R φ).mp h)

/-- Basic property (iii) of `Thm(Γ)`: cut / transitivity (`Γ ⊢ Δ` and `Δ ⊢ φ` imply `Γ ⊢ φ`). -/
theorem provableWith_cut {R : RuleConfig} {Γ Δ : Set (Pattern Sig)} {φ : Pattern Sig}
    (hΓΔ : ProvableSetWith R Γ Δ) (hΔφ : ProvableWith R Δ φ) : ProvableWith R Γ φ := by
  induction hΔφ with
  | ax ha => exact ProvableWith.ax ha
  | hyp hmem => exact (provableSetWith_def R Γ Δ).mp hΓΔ _ hmem
  | mp _ _ ihφ ihimp => exact ProvableWith.mp ihφ ihimp
  | exRule hen hx _ ih => exact ProvableWith.exRule hen hx ih
  | framingLeft hen χ _ ih => exact ProvableWith.framingLeft hen χ ih
  | framingRight hen χ _ ih => exact ProvableWith.framingRight hen χ ih
  | svarSub hen hfree _ ih => exact ProvableWith.svarSub hen hfree ih
  | knasterTarski hen hfree _ ih => exact ProvableWith.knasterTarski hen hfree ih

/-- Basic property (iv) of `Thm(Γ)`: idempotence `Thm(Γ) ⊢ φ ↔ Γ ⊢ φ`. -/
theorem provableWith_idemp {R : RuleConfig} {Γ : Set (Pattern Sig)} {φ : Pattern Sig} :
    ProvableWith R {ψ | ProvableWith R Γ ψ} φ ↔ ProvableWith R Γ φ :=
  ⟨fun h => provableWith_cut ((provableSetWith_def R Γ _).mpr fun _ hψ => hψ) h,
   fun h => provableWith_mono (fun _ hmem => ProvableWith.hyp hmem) h⟩

/-- Set-equality form of idempotence: `Thm(Thm(Γ)) = Thm(Γ)`. -/
theorem thmSet_idemp (R : RuleConfig) (Γ : Set (Pattern Sig)) :
    {φ | ProvableWith R {ψ | ProvableWith R Γ ψ} φ} = {φ | ProvableWith R Γ φ} :=
  Set.ext fun _ => provableWith_idemp

end Provability

/-! ## Linear `Γ`-Proofs -/

section LinearProofs

variable {Sig : Type u}

/-- A single valid step `θ` in a linear `Γ`-proof under rule configuration `R`, given the list
`prev` of preceding patterns in the proof. -/
inductive IsProofStepWith (R : RuleConfig) {Sig : Type u} (Γ : Set (Pattern Sig))
    (prev : List (Pattern Sig)) : Pattern Sig → Prop where
  /-- Axiom step. -/
  | ax {φ : Pattern Sig} (h : IsAMLAxiom φ) : IsProofStepWith R Γ prev φ
  /-- Hypothesis step from `Γ`. -/
  | hyp {φ : Pattern Sig} (h : φ ∈ Γ) : IsProofStepWith R Γ prev φ
  /-- Modus ponens from preceding patterns `φ` and `φ → ψ`. -/
  | mp {φ ψ : Pattern Sig} (hφ : φ ∈ prev) (himp : Pattern.imp φ ψ ∈ prev) :
      IsProofStepWith R Γ prev ψ
  /-- `∃`-quantifier rule from a preceding pattern `φ → ψ` with `x ∉ FV(ψ)`. -/
  | exRule (hen : R.allowExRule = true) {x : EVar} {φ ψ : Pattern Sig}
      (hx : x ∉ freeEVar ψ) (h : Pattern.imp φ ψ ∈ prev) :
      IsProofStepWith R Γ prev (Pattern.imp (Pattern.ex x φ) ψ)
  /-- Left framing from a preceding pattern `φ → ψ`. -/
  | framingLeft (hen : R.allowFraming = true) {φ ψ : Pattern Sig} (χ : Pattern Sig)
      (h : Pattern.imp φ ψ ∈ prev) :
      IsProofStepWith R Γ prev (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))
  /-- Right framing from a preceding pattern `φ → ψ`. -/
  | framingRight (hen : R.allowFraming = true) {φ ψ : Pattern Sig} (χ : Pattern Sig)
      (h : Pattern.imp φ ψ ∈ prev) :
      IsProofStepWith R Γ prev (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))
  /-- Set variable substitution from a preceding pattern `φ`. -/
  | svarSub (hen : R.allowSVarSub = true) {X : SVar} {φ ψ : Pattern Sig}
      (hfree : IsFreeForS X ψ φ) (h : φ ∈ prev) :
      IsProofStepWith R Γ prev (subfS X ψ φ)
  /-- Knaster–Tarski rule from a preceding pattern `φ[ψ/X] → ψ`. -/
  | knasterTarski (hen : R.allowKT = true) {X : SVar} {φ ψ : Pattern Sig}
      (hfree : IsFreeForS X ψ φ) (h : Pattern.imp (subfS X ψ φ) ψ ∈ prev) :
      IsProofStepWith R Γ prev (Pattern.imp (Pattern.mu X φ) ψ)

/-- A valid proof step remains valid when more preceding patterns are available. -/
theorem IsProofStepWith.mono {R : RuleConfig} {Γ : Set (Pattern Sig)}
    {prev₁ prev₂ : List (Pattern Sig)} {θ : Pattern Sig}
    (hsub : ∀ χ ∈ prev₁, χ ∈ prev₂) (h : IsProofStepWith R Γ prev₁ θ) :
    IsProofStepWith R Γ prev₂ θ := by
  cases h with
  | ax ha => exact IsProofStepWith.ax ha
  | hyp hmem => exact IsProofStepWith.hyp hmem
  | mp hφ himp => exact IsProofStepWith.mp (hsub _ hφ) (hsub _ himp)
  | exRule hen hx h => exact IsProofStepWith.exRule hen hx (hsub _ h)
  | framingLeft hen χ h => exact IsProofStepWith.framingLeft hen χ (hsub _ h)
  | framingRight hen χ h => exact IsProofStepWith.framingRight hen χ (hsub _ h)
  | svarSub hen hfree h => exact IsProofStepWith.svarSub hen hfree (hsub _ h)
  | knasterTarski hen hfree h => exact IsProofStepWith.knasterTarski hen hfree (hsub _ h)

/-- A linear `Γ`-proof under rule configuration `R`: a nonempty finite sequence of patterns in
which every entry is an axiom, a member of `Γ`, or the conclusion of an enabled inference rule
applied to earlier entries. -/
def IsProofWith (R : RuleConfig) {Sig : Type u} (Γ : Set (Pattern Sig))
    (l : List (Pattern Sig)) : Prop :=
  l ≠ [] ∧ ∀ (i : ℕ) (hi : i < l.length), IsProofStepWith R Γ (l.take i) l[i]

/-- Definitional unfolding of `IsProofWith`. -/
theorem isProofWith_def (R : RuleConfig) (Γ : Set (Pattern Sig)) (l : List (Pattern Sig)) :
    IsProofWith R Γ l ↔
      l ≠ [] ∧ ∀ (i : ℕ) (hi : i < l.length), IsProofStepWith R Γ (l.take i) l[i] := by
  rw [IsProofWith]

/-- The empty sequence is not a `Γ`-proof. -/
@[simp]
theorem not_isProofWith_nil (R : RuleConfig) (Γ : Set (Pattern Sig)) :
    ¬ IsProofWith R Γ [] :=
  fun h => h.1 rfl

/-- A linear `Γ`-proof of `φ` under rule configuration `R`: a `Γ`-proof whose last entry is
`φ`. -/
def IsProofOfWith (R : RuleConfig) {Sig : Type u} (Γ : Set (Pattern Sig))
    (l : List (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  IsProofWith R Γ l ∧ l.getLast? = some φ

/-- Definitional unfolding of `IsProofOfWith`. -/
theorem isProofOfWith_def (R : RuleConfig) (Γ : Set (Pattern Sig))
    (l : List (Pattern Sig)) (φ : Pattern Sig) :
    IsProofOfWith R Γ l φ ↔ IsProofWith R Γ l ∧ l.getLast? = some φ := by
  rw [IsProofOfWith]

@[simp]
theorem isProofOfWith_iff (R : RuleConfig) (Γ : Set (Pattern Sig))
    (l : List (Pattern Sig)) (φ : Pattern Sig) :
    IsProofOfWith R Γ l φ ↔ IsProofWith R Γ l ∧ l.getLast? = some φ :=
  isProofOfWith_def R Γ l φ

/-- A linear `Γ`-proof in the full AML proof system $\mathcal{P}$. -/
abbrev IsProof {Sig : Type u} (Γ : Set (Pattern Sig)) (l : List (Pattern Sig)) : Prop :=
  IsProofWith ruleConfigFull Γ l

/-- A linear `Γ`-proof of `φ` in the full AML proof system $\mathcal{P}$. -/
abbrev IsProofOf {Sig : Type u} (Γ : Set (Pattern Sig)) (l : List (Pattern Sig))
    (φ : Pattern Sig) : Prop :=
  IsProofOfWith ruleConfigFull Γ l φ

private theorem isProofWith_singleton {R : RuleConfig} {Γ : Set (Pattern Sig)}
    {φ : Pattern Sig} (h : IsProofStepWith R Γ [] φ) :
    IsProofOfWith R Γ [φ] φ := by
  refine ⟨(isProofWith_def R Γ [φ]).mpr ⟨by simp, fun i hi => ?_⟩, rfl⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  exact h

private theorem isProofWith_snoc {R : RuleConfig} {Γ : Set (Pattern Sig)}
    {l : List (Pattern Sig)} {θ : Pattern Sig}
    (hl : IsProofWith R Γ l) (hθ : IsProofStepWith R Γ l θ) :
    IsProofOfWith R Γ (l ++ [θ]) θ := by
  refine ⟨(isProofWith_def R Γ (l ++ [θ])).mpr ⟨by simp, fun i hi => ?_⟩, by simp⟩
  by_cases hilt : i < l.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hilt), List.getElem_append_left hilt]
    exact ((isProofWith_def R Γ l).mp hl).2 i hilt
  · have hi_eq : i = l.length := by
      have hlen : (l ++ [θ]).length = l.length + 1 := by simp
      omega
    subst hi_eq
    simpa using hθ

private theorem isProofWith_append {R : RuleConfig} {Γ : Set (Pattern Sig)}
    {l₁ l₂ : List (Pattern Sig)}
    (h₁ : IsProofWith R Γ l₁) (h₂ : IsProofWith R Γ l₂) :
    IsProofWith R Γ (l₁ ++ l₂) := by
  rw [isProofWith_def]
  refine ⟨List.append_ne_nil_of_left_ne_nil ((isProofWith_def R Γ l₁).mp h₁).1 l₂,
    fun i hi => ?_⟩
  by_cases hilt : i < l₁.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hilt), List.getElem_append_left hilt]
    exact ((isProofWith_def R Γ l₁).mp h₁).2 i hilt
  · have hge : l₁.length ≤ i := Nat.le_of_not_lt hilt
    have hj : i - l₁.length < l₂.length := by
      have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
      omega
    rw [List.getElem_append_right hge]
    refine IsProofStepWith.mono (prev₁ := l₂.take (i - l₁.length)) (fun χ hχ => ?_)
      (((isProofWith_def R Γ l₂).mp h₂).2 (i - l₁.length) hj)
    rw [List.take_append]
    exact List.mem_append_right _ hχ

private theorem provableWith_of_isProofWith_getElem {R : RuleConfig} {Γ : Set (Pattern Sig)}
    {l : List (Pattern Sig)} (hl : IsProofWith R Γ l) :
    ∀ (i : ℕ) (hi : i < l.length), ProvableWith R Γ l[i] := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hprev : ∀ χ ∈ l.take i, ProvableWith R Γ χ := by
      intro χ hχ
      rcases List.mem_iff_getElem.mp hχ with ⟨j, hj, rfl⟩
      have hj_lt : j < i := by
        have := List.length_take_le i l
        omega
      rw [List.getElem_take]
      exact ih j hj_lt (Nat.lt_trans hj_lt hi)
    have hstep : IsProofStepWith R Γ (l.take i) l[i] :=
      ((isProofWith_def R Γ l).mp hl).2 i hi
    generalize hθ : l[i] = θ at hstep
    cases hstep with
    | ax ha => exact ProvableWith.ax ha
    | hyp hmem => exact ProvableWith.hyp hmem
    | mp hφ himp => exact ProvableWith.mp (hprev _ hφ) (hprev _ himp)
    | exRule hen hx h => exact ProvableWith.exRule hen hx (hprev _ h)
    | framingLeft hen χ h => exact ProvableWith.framingLeft hen χ (hprev _ h)
    | framingRight hen χ h => exact ProvableWith.framingRight hen χ (hprev _ h)
    | svarSub hen hfree h => exact ProvableWith.svarSub hen hfree (hprev _ h)
    | knasterTarski hen hfree h => exact ProvableWith.knasterTarski hen hfree (hprev _ h)

/-- Equivalence between inductive `Γ`-provability and the existence of a finite linear
`Γ`-proof ending in `φ`. -/
theorem provableWith_iff_exists_proof (R : RuleConfig) (Γ : Set (Pattern Sig))
    (φ : Pattern Sig) :
    ProvableWith R Γ φ ↔ ∃ l : List (Pattern Sig), IsProofOfWith R Γ l φ := by
  constructor
  · intro h
    induction h with
    | ax ha => exact ⟨[_], isProofWith_singleton (IsProofStepWith.ax ha)⟩
    | hyp hmem => exact ⟨[_], isProofWith_singleton (IsProofStepWith.hyp hmem)⟩
    | mp _ _ ihφ ihimp =>
        rcases ihφ with ⟨l₁, hl₁, hlast₁⟩
        rcases ihimp with ⟨l₂, hl₂, hlast₂⟩
        exact ⟨(l₁ ++ l₂) ++ [_], isProofWith_snoc (isProofWith_append hl₁ hl₂)
          (IsProofStepWith.mp (List.mem_append_left _ (List.mem_of_getLast? hlast₁))
            (List.mem_append_right _ (List.mem_of_getLast? hlast₂)))⟩
    | exRule hen hx _ ih =>
        rcases ih with ⟨l, hl, hlast⟩
        exact ⟨l ++ [_],
          isProofWith_snoc hl (IsProofStepWith.exRule hen hx (List.mem_of_getLast? hlast))⟩
    | framingLeft hen χ _ ih =>
        rcases ih with ⟨l, hl, hlast⟩
        exact ⟨l ++ [_],
          isProofWith_snoc hl (IsProofStepWith.framingLeft hen χ (List.mem_of_getLast? hlast))⟩
    | framingRight hen χ _ ih =>
        rcases ih with ⟨l, hl, hlast⟩
        exact ⟨l ++ [_],
          isProofWith_snoc hl (IsProofStepWith.framingRight hen χ (List.mem_of_getLast? hlast))⟩
    | svarSub hen hfree _ ih =>
        rcases ih with ⟨l, hl, hlast⟩
        exact ⟨l ++ [_],
          isProofWith_snoc hl (IsProofStepWith.svarSub hen hfree (List.mem_of_getLast? hlast))⟩
    | knasterTarski hen hfree _ ih =>
        rcases ih with ⟨l, hl, hlast⟩
        exact ⟨l ++ [_],
          isProofWith_snoc hl
            (IsProofStepWith.knasterTarski hen hfree (List.mem_of_getLast? hlast))⟩
  · rintro ⟨l, hl, hlast⟩
    have hne : l ≠ [] := fun hnil => by rw [hnil] at hlast; simp at hlast
    have hidx : l.length - 1 < l.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
    have hlast_eq : l[l.length - 1] = φ := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      rw [← Option.some.inj hlast, List.getLast_eq_getElem]
    rw [← hlast_eq]
    exact provableWith_of_isProofWith_getElem hl (l.length - 1) hidx

end LinearProofs

/-! ## Derived Rules -/

section DerivedRules

variable {Sig : Type u}

/-- Derived rule for tautological equivalence: from `Γ ⊢ φ` and a tautology `φ ↔ ψ`, infer
`Γ ⊢ ψ` under any rule configuration `R`. -/
theorem provableWith_of_tautology_patIff {R : RuleConfig} {Γ : Set (Pattern Sig)}
    {φ ψ : Pattern Sig} (hφ : ProvableWith R Γ φ)
    (hiff : Tautology.{u, v} (patIff φ ψ)) :
    ProvableWith R Γ ψ := by
  have h1 : IsTheoremWith R (patIff φ ψ) :=
    (isTheoremWith_def R _).mpr (ProvableWith.ax (IsAMLAxiom.of_tautology hiff))
  have h2 : IsTheoremWith R (Pattern.imp (patIff φ ψ) (Pattern.imp φ ψ)) :=
    (isTheoremWith_def R _).mpr
      (ProvableWith.ax (IsAMLAxiom.of_tautology (tautology_patIff_mp_imp.{u, v} φ ψ)))
  have h3 : IsTheoremWith R (Pattern.imp φ ψ) :=
    (isTheoremWith_def R _).mpr
      (ProvableWith.mp ((isTheoremWith_def R _).mp h1) ((isTheoremWith_def R _).mp h2))
  exact ProvableWith.mp hφ (provableWith_of_isTheoremWith h3)

end DerivedRules

/-! ## Soundness Theorems and Consistency -/

section Soundness

variable {Sig : Type u}

/-- Soundness of $\mathcal{P}_{\models_s}$ for strong semantic consequence:
if `Γ ⊢_s φ`, then `Γ ⊨_s φ` in every carrier universe `v`. -/
theorem soundness_ssc {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (h : ProvableSsc Γ φ) : StrongConseqSet.{u, v} Γ φ := by
  induction h with
  | ax hax => exact strongConseqSet_of_valid.{u, v} (IsAMLAxiom.valid.{u, v} hax)
  | hyp hmem =>
      exact (strongConseqSet_def.{u, v} Γ _).mpr fun A e => Set.biInter_subset_of_mem hmem
  | mp _ _ ihφ ihimp => exact strongConseqSet_mp.{u, v} ihφ ihimp
  | exRule hen => simp at hen
  | framingLeft hen => simp at hen
  | framingRight hen => simp at hen
  | svarSub hen => simp at hen
  | knasterTarski hen => simp at hen

/-- Soundness of $\mathcal{P}_{\models_l}$ for local semantic consequence:
if `Γ ⊢_l φ`, then `Γ ⊨_l φ` in every carrier universe `v`. -/
theorem soundness_lsc {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (h : ProvableLsc Γ φ) : LocalConseqSet.{u, v} Γ φ := by
  induction h with
  | ax hax =>
      exact strongConseqSet_imp_localConseqSet.{u, v} (soundness_ssc.{u, v} (ProvableWith.ax hax))
  | hyp hmem =>
      exact strongConseqSet_imp_localConseqSet.{u, v}
        (soundness_ssc.{u, v} (ProvableWith.hyp hmem))
  | mp _ _ ihφ ihimp => exact localConseqSet_mp.{u, v} ihφ ihimp
  | exRule hen => simp at hen
  | framingLeft _ χ _ ih => exact localConseqSet_appl_right.{u, v} χ ih
  | framingRight _ χ _ ih => exact localConseqSet_appl_left.{u, v} χ ih
  | svarSub hen => simp at hen
  | knasterTarski _ hfree _ ih => exact localConseqSet_knaster_tarski.{u, v} hfree ih

/-- Soundness of the full AML proof system $\mathcal{P}$ for global semantic consequence:
if `Γ ⊢ φ`, then `Γ ⊨_g φ` in every carrier universe `v`. -/
theorem soundness_gsc {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (h : Provable Γ φ) : GlobalConseqSet.{u, v} Γ φ := by
  induction h with
  | ax hax =>
      exact localConseqSet_imp_globalConseqSet.{u, v}
        (strongConseqSet_imp_localConseqSet.{u, v} (soundness_ssc.{u, v} (ProvableWith.ax hax)))
  | hyp hmem =>
      exact localConseqSet_imp_globalConseqSet.{u, v}
        (strongConseqSet_imp_localConseqSet.{u, v} (soundness_ssc.{u, v} (ProvableWith.hyp hmem)))
  | mp _ _ ihφ ihimp => exact globalConseqSet_mp.{u, v} ihφ ihimp
  | exRule _ hx _ ih => exact globalConseqSet_ex_elim.{u, v} hx ih
  | framingLeft _ χ _ ih => exact globalConseqSet_appl_right.{u, v} χ ih
  | framingRight _ χ _ ih => exact globalConseqSet_appl_left.{u, v} χ ih
  | svarSub _ hfree _ ih => exact globalConseqSet_subfS.{u, v} hfree ih
  | knasterTarski _ hfree _ ih => exact globalConseqSet_knaster_tarski.{u, v} hfree ih

/-- Every theorem of $\mathcal{P}$ is valid in every carrier universe `v`. -/
theorem soundness_theorem {φ : Pattern Sig} (h : IsTheorem φ) : Valid.{u, v} φ :=
  (empty_globalConseqSet_iff_valid.{u, v} φ).mp
    (soundness_gsc.{u, v} ((isTheoremWith_def ruleConfigFull φ).mp h))

/-- Non-vacuity witness: `∃ v₀. v₀` is provable from the empty set of hypotheses
in $\mathcal{P}$. -/
theorem provable_existence :
    Provable (∅ : Set (Pattern Sig)) (Pattern.ex 0 (Pattern.evar 0)) :=
  ProvableWith.ax (IsAMLAxiom.existence 0)

/-- Consistency of $\mathcal{P}$: `⊥` is not provable from the empty set of hypotheses. -/
theorem not_provable_patBot : ¬ Provable (∅ : Set (Pattern Sig)) (patBot : Pattern Sig) :=
  fun h => not_valid_patBot.{u, u} (soundness_theorem.{u, u} ((isTheoremWith_def _ _).mpr h))

end Soundness

end Papers.arxiv_2506_10088
