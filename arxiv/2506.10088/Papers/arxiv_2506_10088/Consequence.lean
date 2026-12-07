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
public import Papers.arxiv_2506_10088.ContextsAndDerived
public import Papers.arxiv_2506_10088.Semantics

import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Bounded

/-!
# AML Semantic Consequence and Logical Equivalence

This module formalizes global, local, and strong semantic consequence and logical equivalence for
patterns and sets of patterns in applicative matching logic (AML), strict separations between
them, finite-set conjunction reductions, and coincidence of local and global semantic consequence
over sets of closed patterns, under standard Lean axioms.

## Main declarations

- `GlobalConseq`, `GlobalEquiv`, `GlobalConseqSet`, `GlobalEquivSet`, `GlobalConseqSets`,
  `GlobalEquivSets`, `LocalConseq`, `LocalEquiv`, `LocalConseqSet`, `LocalEquivSet`,
  `LocalConseqSets`, `LocalEquivSets`, `StrongConseq`, `StrongEquiv`, `StrongConseqSet`,
  `StrongEquivSet`, `StrongConseqSets`, `StrongEquivSets`.
- `fact_strict_separation_gsc_lsc_ssc`, `finite_set_globalEquiv`, `finite_set_localEquiv`,
  `finite_set_strongEquiv`, `closed_localConseqSet_iff_globalConseqSet`.

## Source correspondence

- `AML-semantics-consequence.tex`, `AML-semantics-sets-consequence.tex`, and
  `AML-semantics-closed-patterns.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section ConsequenceDefinitions

variable {Sig : Type u}

/-- Global semantic consequence $\varphi \models_g \psi$. -/
def GlobalConseq (φ ψ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, Models A φ → Models A ψ
theorem globalConseq_def (φ ψ : Pattern Sig) :
    GlobalConseq.{u, v} φ ψ ↔
      ∀ A : AMLStructure.{u, v} Sig, Models A φ → Models A ψ := by rw [GlobalConseq]
@[simp] theorem globalConseq_iff (φ ψ : Pattern Sig) :
    GlobalConseq.{u, v} φ ψ ↔ ∀ A : AMLStructure.{u, v} Sig,
      (∀ e : Valuation A, evalp A e φ = Set.univ) →
        ∀ e : Valuation A, evalp A e ψ = Set.univ := by simp only [GlobalConseq, models_iff]

/-- Global logical equivalence $\varphi \vDashv_g \psi$. -/
def GlobalEquiv (φ ψ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, Models A φ ↔ Models A ψ
theorem globalEquiv_def (φ ψ : Pattern Sig) :
    GlobalEquiv.{u, v} φ ψ ↔
      ∀ A : AMLStructure.{u, v} Sig, Models A φ ↔ Models A ψ := by rw [GlobalEquiv]
@[simp] theorem globalEquiv_iff (φ ψ : Pattern Sig) :
    GlobalEquiv.{u, v} φ ψ ↔ ∀ A : AMLStructure.{u, v} Sig,
      (∀ e : Valuation A, evalp A e φ = Set.univ) ↔
        (∀ e : Valuation A, evalp A e ψ = Set.univ) := by simp only [GlobalEquiv, models_iff]

/-- Global consequence $\Gamma \models_g \varphi$. -/
def GlobalConseqSet (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ → Models A φ
theorem globalConseqSet_def (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    GlobalConseqSet.{u, v} Γ φ ↔
      ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ → Models A φ := by rw [GlobalConseqSet]
@[simp] theorem globalConseqSet_iff (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    GlobalConseqSet.{u, v} Γ φ ↔ ∀ A : AMLStructure.{u, v} Sig,
      (∀ (e : Valuation A) (γ : Pattern Sig), γ ∈ Γ → evalp A e γ = Set.univ) →
        ∀ e : Valuation A, evalp A e φ = Set.univ := by
  simp only [GlobalConseqSet, modelsSet_iff, models_iff]

/-- Global logical equivalence between a set and a pattern $\Gamma \vDashv_g \varphi$. -/
def GlobalEquivSet (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ ↔ Models A φ
theorem globalEquivSet_def (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    GlobalEquivSet.{u, v} Γ φ ↔
      ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ ↔ Models A φ := by rw [GlobalEquivSet]
@[simp] theorem globalEquivSet_iff (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    GlobalEquivSet.{u, v} Γ φ ↔ ∀ A : AMLStructure.{u, v} Sig,
      (∀ (e : Valuation A) (γ : Pattern Sig), γ ∈ Γ → evalp A e γ = Set.univ) ↔
        (∀ e : Valuation A, evalp A e φ = Set.univ) := by
  simp only [GlobalEquivSet, modelsSet_iff, models_iff]

/-- Set global consequence $\Gamma \models_g \Delta$. -/
def GlobalConseqSets (Γ Δ : Set (Pattern Sig)) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ → ModelsSet A Δ
theorem globalConseqSets_def (Γ Δ : Set (Pattern Sig)) :
    GlobalConseqSets.{u, v} Γ Δ ↔
      ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ → ModelsSet A Δ := by rw [GlobalConseqSets]
@[simp] theorem globalConseqSets_iff (Γ Δ : Set (Pattern Sig)) :
    GlobalConseqSets.{u, v} Γ Δ ↔ ∀ A : AMLStructure.{u, v} Sig,
      (∀ (e : Valuation A) (γ : Pattern Sig), γ ∈ Γ → evalp A e γ = Set.univ) →
        ∀ (e : Valuation A) (δ : Pattern Sig), δ ∈ Δ → evalp A e δ = Set.univ := by
  simp only [GlobalConseqSets, modelsSet_iff]

/-- Set global equivalence $\Gamma \vDashv_g \Delta$. -/
def GlobalEquivSets (Γ Δ : Set (Pattern Sig)) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ ↔ ModelsSet A Δ
theorem globalEquivSets_def (Γ Δ : Set (Pattern Sig)) :
    GlobalEquivSets.{u, v} Γ Δ ↔
      ∀ A : AMLStructure.{u, v} Sig, ModelsSet A Γ ↔ ModelsSet A Δ := by rw [GlobalEquivSets]
@[simp] theorem globalEquivSets_iff (Γ Δ : Set (Pattern Sig)) :
    GlobalEquivSets.{u, v} Γ Δ ↔ ∀ A : AMLStructure.{u, v} Sig,
      (∀ (e : Valuation A) (γ : Pattern Sig), γ ∈ Γ → evalp A e γ = Set.univ) ↔
        (∀ (e : Valuation A) (δ : Pattern Sig), δ ∈ Δ → evalp A e δ = Set.univ) := by
  simp only [GlobalEquivSets, modelsSet_iff]

/-- Local semantic consequence $\varphi \models_l \psi$. -/
def LocalConseq (φ ψ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), Satisfies A e φ → Satisfies A e ψ
theorem localConseq_def (φ ψ : Pattern Sig) :
    LocalConseq.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      Satisfies A e φ → Satisfies A e ψ := by rw [LocalConseq]
@[simp] theorem localConseq_iff (φ ψ : Pattern Sig) :
    LocalConseq.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      evalp A e φ = Set.univ → evalp A e ψ = Set.univ := by simp only [LocalConseq, satisfies_iff]

/-- Local logical equivalence $\varphi \vDashv_l \psi$. -/
def LocalEquiv (φ ψ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), Satisfies A e φ ↔ Satisfies A e ψ
theorem localEquiv_def (φ ψ : Pattern Sig) :
    LocalEquiv.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      Satisfies A e φ ↔ Satisfies A e ψ := by rw [LocalEquiv]
@[simp] theorem localEquiv_iff (φ ψ : Pattern Sig) :
    LocalEquiv.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      evalp A e φ = Set.univ ↔ evalp A e ψ = Set.univ := by simp only [LocalEquiv, satisfies_iff]

/-- Local consequence $\Gamma \models_l \varphi$. -/
def LocalConseqSet (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), SatisfiesSet A e Γ → Satisfies A e φ
theorem localConseqSet_def (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    LocalConseqSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      SatisfiesSet A e Γ → Satisfies A e φ := by rw [LocalConseqSet]
@[simp] theorem localConseqSet_iff (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    LocalConseqSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (∀ γ ∈ Γ, evalp A e γ = Set.univ) → evalp A e φ = Set.univ := by
  simp only [LocalConseqSet, satisfiesSet_iff, satisfies_iff]

/-- Local logical equivalence between a set and a pattern $\Gamma \vDashv_l \varphi$. -/
def LocalEquivSet (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), SatisfiesSet A e Γ ↔ Satisfies A e φ
theorem localEquivSet_def (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    LocalEquivSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      SatisfiesSet A e Γ ↔ Satisfies A e φ := by rw [LocalEquivSet]
@[simp] theorem localEquivSet_iff (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    LocalEquivSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (∀ γ ∈ Γ, evalp A e γ = Set.univ) ↔ evalp A e φ = Set.univ := by
  simp only [LocalEquivSet, satisfiesSet_iff, satisfies_iff]

/-- Set local semantic consequence $\Gamma \models_l \Delta$. -/
def LocalConseqSets (Γ Δ : Set (Pattern Sig)) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), SatisfiesSet A e Γ → SatisfiesSet A e Δ
theorem localConseqSets_def (Γ Δ : Set (Pattern Sig)) :
    LocalConseqSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      SatisfiesSet A e Γ → SatisfiesSet A e Δ := by rw [LocalConseqSets]
@[simp] theorem localConseqSets_iff (Γ Δ : Set (Pattern Sig)) :
    LocalConseqSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (∀ γ ∈ Γ, evalp A e γ = Set.univ) → ∀ δ ∈ Δ, evalp A e δ = Set.univ := by
  simp only [LocalConseqSets, satisfiesSet_iff]

/-- Local logical equivalence between sets $\Gamma \vDashv_l \Delta$. -/
def LocalEquivSets (Γ Δ : Set (Pattern Sig)) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), SatisfiesSet A e Γ ↔ SatisfiesSet A e Δ
theorem localEquivSets_def (Γ Δ : Set (Pattern Sig)) :
    LocalEquivSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      SatisfiesSet A e Γ ↔ SatisfiesSet A e Δ := by rw [LocalEquivSets]
@[simp] theorem localEquivSets_iff (Γ Δ : Set (Pattern Sig)) :
    LocalEquivSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (∀ γ ∈ Γ, evalp A e γ = Set.univ) ↔ (∀ δ ∈ Δ, evalp A e δ = Set.univ) := by
  simp only [LocalEquivSets, satisfiesSet_iff]

/-- Strong consequence $\varphi \models_s \psi$. -/
def StrongConseq (φ ψ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), evalp A e φ ⊆ evalp A e ψ
theorem strongConseq_def (φ ψ : Pattern Sig) :
    StrongConseq.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      evalp A e φ ⊆ evalp A e ψ := by rw [StrongConseq]
@[simp] theorem strongConseq_iff (φ ψ : Pattern Sig) :
    StrongConseq.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      evalp A e φ ⊆ evalp A e ψ := by rw [StrongConseq]

/-- Strong equivalence $\varphi \vDashv_s \psi$. -/
def StrongEquiv (φ ψ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), evalp A e φ = evalp A e ψ
theorem strongEquiv_def (φ ψ : Pattern Sig) :
    StrongEquiv.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      evalp A e φ = evalp A e ψ := by rw [StrongEquiv]
@[simp] theorem strongEquiv_iff (φ ψ : Pattern Sig) :
    StrongEquiv.{u, v} φ ψ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      evalp A e φ = evalp A e ψ := by rw [StrongEquiv]

/-- Strong consequence $\Gamma \models_s \varphi$. -/
def StrongConseqSet (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), (⋂ γ ∈ Γ, evalp A e γ) ⊆ evalp A e φ
theorem strongConseqSet_def (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    StrongConseqSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) ⊆ evalp A e φ := by rw [StrongConseqSet]
@[simp] theorem strongConseqSet_iff (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    StrongConseqSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) ⊆ evalp A e φ := by rw [StrongConseqSet]

/-- Strong logical equivalence between a set and a pattern $\Gamma \vDashv_s \varphi$. -/
def StrongEquivSet (Γ : Set (Pattern Sig)) (φ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), (⋂ γ ∈ Γ, evalp A e γ) = evalp A e φ
theorem strongEquivSet_def (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    StrongEquivSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) = evalp A e φ := by rw [StrongEquivSet]
@[simp] theorem strongEquivSet_iff (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    StrongEquivSet.{u, v} Γ φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) = evalp A e φ := by rw [StrongEquivSet]

/-- Set strong consequence $\Gamma \models_s \Delta$ (`AML-semantics-sets-consequence.tex`). -/
def StrongConseqSets (Γ Δ : Set (Pattern Sig)) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
    (⋂ γ ∈ Γ, evalp A e γ) ⊆ (⋂ δ ∈ Δ, evalp A e δ)
theorem strongConseqSets_def (Γ Δ : Set (Pattern Sig)) :
    StrongConseqSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) ⊆ (⋂ δ ∈ Δ, evalp A e δ) := by rw [StrongConseqSets]
@[simp] theorem strongConseqSets_iff (Γ Δ : Set (Pattern Sig)) :
    StrongConseqSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) ⊆ (⋂ δ ∈ Δ, evalp A e δ) := by rw [StrongConseqSets]

/-- Set strong equivalence $\Gamma \vDashv_s \Delta$ (`AML-semantics-sets-consequence.tex`). -/
def StrongEquivSets (Γ Δ : Set (Pattern Sig)) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
    (⋂ γ ∈ Γ, evalp A e γ) = (⋂ δ ∈ Δ, evalp A e δ)
theorem strongEquivSets_def (Γ Δ : Set (Pattern Sig)) :
    StrongEquivSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) = (⋂ δ ∈ Δ, evalp A e δ) := by rw [StrongEquivSets]
@[simp] theorem strongEquivSets_iff (Γ Δ : Set (Pattern Sig)) :
    StrongEquivSets.{u, v} Γ Δ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      (⋂ γ ∈ Γ, evalp A e γ) = (⋂ δ ∈ Δ, evalp A e δ) := by rw [StrongEquivSets]

theorem globalConseq_iff_singleton (ψ φ : Pattern Sig) :
    GlobalConseq.{u, v} ψ φ ↔ GlobalConseqSet.{u, v} {ψ} φ := by simp
theorem globalConseqSet_iff_globalConseqSets (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    GlobalConseqSet.{u, v} Γ φ ↔ GlobalConseqSets.{u, v} Γ {φ} := by simp
theorem globalEquivSet_iff_globalEquivSets (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    GlobalEquivSet.{u, v} Γ φ ↔ GlobalEquivSets.{u, v} Γ {φ} := by simp
theorem localConseq_iff_singleton (ψ φ : Pattern Sig) :
    LocalConseq.{u, v} ψ φ ↔ LocalConseqSet.{u, v} {ψ} φ := by simp
theorem localConseqSet_iff_localConseqSets (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    LocalConseqSet.{u, v} Γ φ ↔ LocalConseqSets.{u, v} Γ {φ} := by simp
theorem localEquivSet_iff_localEquivSets (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    LocalEquivSet.{u, v} Γ φ ↔ LocalEquivSets.{u, v} Γ {φ} := by simp
theorem strongConseq_iff_singleton (ψ φ : Pattern Sig) :
    StrongConseq.{u, v} ψ φ ↔ StrongConseqSet.{u, v} {ψ} φ := by simp
theorem strongConseqSet_iff_strongConseqSets (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    StrongConseqSet.{u, v} Γ φ ↔ StrongConseqSets.{u, v} Γ {φ} := by simp
theorem strongEquivSet_iff_strongEquivSets (Γ : Set (Pattern Sig)) (φ : Pattern Sig) :
    StrongEquivSet.{u, v} Γ φ ↔ StrongEquivSets.{u, v} Γ {φ} := by simp

end ConsequenceDefinitions

section PatternConsequenceFacts

variable {Sig : Type u}

/-- Fact `\ref{gleq-two-gsc}`: $\varphi \vDashv_g \psi$ iff mutual global consequence. -/
theorem globalEquiv_iff_globalConseq (φ ψ : Pattern Sig) :
    GlobalEquiv.{u, v} φ ψ ↔ GlobalConseq.{u, v} φ ψ ∧ GlobalConseq.{u, v} ψ φ := by
  simp only [globalEquiv_def, globalConseq_def]
  exact ⟨fun h => ⟨fun A hA => (h A).mp hA, fun A hA => (h A).mpr hA⟩,
    fun ⟨h1, h2⟩ A => ⟨h1 A, h2 A⟩⟩
/-- Fact `\ref{gsc-gleq-models}`: global consequence preserves validity. -/
theorem globalConseq_valid_imp {φ ψ : Pattern Sig} (h : GlobalConseq.{u, v} φ ψ)
    (hφ : Valid.{u, v} φ) : Valid.{u, v} ψ :=
  (valid_def ψ).mpr fun A => (globalConseq_def φ ψ).mp h A ((valid_def φ).mp hφ A)
/-- Fact `\ref{gsc-gleq-models}`: global equivalence preserves validity. -/
theorem globalEquiv_valid_iff {φ ψ : Pattern Sig} (h : GlobalEquiv.{u, v} φ ψ) :
    Valid.{u, v} φ ↔ Valid.{u, v} ψ :=
  let h' := (globalEquiv_iff_globalConseq φ ψ).mp h
  ⟨globalConseq_valid_imp h'.1, globalConseq_valid_imp h'.2⟩

/-- Fact `\ref{lleq-two-lsc}`: $\varphi \vDashv_l \psi$ iff mutual local consequence. -/
theorem localEquiv_iff_localConseq (φ ψ : Pattern Sig) :
    LocalEquiv.{u, v} φ ψ ↔ LocalConseq.{u, v} φ ψ ∧ LocalConseq.{u, v} ψ φ := by
  simp only [localEquiv_def, localConseq_def]
  exact ⟨fun h => ⟨fun A e he => (h A e).mp he, fun A e he => (h A e).mpr he⟩,
    fun ⟨h1, h2⟩ A e => ⟨h1 A e, h2 A e⟩⟩
/-- Fact `\ref{lsc-lleq-models}`: local consequence preserves validity. -/
theorem localConseq_valid_imp {φ ψ : Pattern Sig} (h : LocalConseq.{u, v} φ ψ)
    (hφ : Valid.{u, v} φ) : Valid.{u, v} ψ :=
  (valid_def ψ).mpr fun A => (models_def A ψ).mpr fun e =>
    (localConseq_def φ ψ).mp h A e ((models_def A φ).mp ((valid_def φ).mp hφ A) e)
/-- Fact `\ref{lsc-lleq-models}`: local equivalence preserves validity. -/
theorem localEquiv_valid_iff {φ ψ : Pattern Sig} (h : LocalEquiv.{u, v} φ ψ) :
    Valid.{u, v} φ ↔ Valid.{u, v} ψ :=
  let h' := (localEquiv_iff_localConseq φ ψ).mp h
  ⟨localConseq_valid_imp h'.1, localConseq_valid_imp h'.2⟩

/-- Fact `\ref{sleqs-two-ssc}`: $\varphi \vDashv_s \psi$ iff mutual strong consequence. -/
theorem strongEquiv_iff_strongConseq (φ ψ : Pattern Sig) :
    StrongEquiv.{u, v} φ ψ ↔ StrongConseq.{u, v} φ ψ ∧ StrongConseq.{u, v} ψ φ := by
  simp only [strongEquiv_def, strongConseq_def]
  exact ⟨fun h => ⟨fun A e => (h A e).subset, fun A e => (h A e).symm.subset⟩,
    fun ⟨h1, h2⟩ A e => Set.Subset.antisymm (h1 A e) (h2 A e)⟩
/-- Fact `\ref{ssc-sleqs-to-dnd}`: $\varphi \models_s \psi$ iff $\models \varphi \to \psi$. -/
theorem strongConseq_iff_valid_imp (φ ψ : Pattern Sig) :
    StrongConseq.{u, v} φ ψ ↔ Valid.{u, v} (Pattern.imp φ ψ) := by
  simp only [strongConseq_def, valid_def, models_def, satisfies_imp_iff]
/-- Fact `\ref{ssc-sleqs-to-dnd}`: strong equivalence iff valid biconditional. -/
theorem strongEquiv_iff_valid_iff (φ ψ : Pattern Sig) :
    StrongEquiv.{u, v} φ ψ ↔ Valid.{u, v} (patIff φ ψ) := by
  simp only [strongEquiv_def, valid_def, models_def, satisfies_patIff_iff]
/-- Fact `\ref{ssc-sleqs-models}`: strong consequence preserves validity. -/
theorem strongConseq_valid_imp {φ ψ : Pattern Sig} (h : StrongConseq.{u, v} φ ψ)
    (hφ : Valid.{u, v} φ) : Valid.{u, v} ψ :=
  valid_mp ((strongConseq_iff_valid_imp φ ψ).mp h) hφ
/-- Fact `\ref{ssc-sleqs-models}`: strong equivalence preserves validity. -/
theorem strongEquiv_valid_iff {φ ψ : Pattern Sig} (h : StrongEquiv.{u, v} φ ψ) :
    Valid.{u, v} φ ↔ Valid.{u, v} ψ :=
  valid_iff_of_patIff ((strongEquiv_iff_valid_iff φ ψ).mp h)

/-- Prop `\ref{remark-conseq-equiv-to-dnd}`: strong implies local consequence. -/
theorem strongConseq_imp_localConseq {φ ψ : Pattern Sig} (h : StrongConseq.{u, v} φ ψ) :
    LocalConseq.{u, v} φ ψ :=
  (localConseq_def φ ψ).mpr fun A e hφ => (satisfies_def A e ψ).mpr <|
    Set.eq_univ_iff_forall.mpr fun _ => ((strongConseq_def φ ψ).mp h A e)
      (by rw [(satisfies_def A e φ).mp hφ]; trivial)
/-- Prop `\ref{remark-conseq-equiv-to-dnd}`: local implies global consequence. -/
theorem localConseq_imp_globalConseq {φ ψ : Pattern Sig} (h : LocalConseq.{u, v} φ ψ) :
    GlobalConseq.{u, v} φ ψ :=
  (globalConseq_def φ ψ).mpr fun A hφ => (models_def A ψ).mpr fun e =>
    (localConseq_def φ ψ).mp h A e ((models_def A φ).mp hφ e)
/-- Prop `\ref{remark-conseq-equiv-to-dnd}`: strong implies local equivalence. -/
theorem strongEquiv_imp_localEquiv {φ ψ : Pattern Sig} (h : StrongEquiv.{u, v} φ ψ) :
    LocalEquiv.{u, v} φ ψ :=
  let h' := (strongEquiv_iff_strongConseq φ ψ).mp h
  (localEquiv_iff_localConseq φ ψ).mpr
    ⟨strongConseq_imp_localConseq h'.1, strongConseq_imp_localConseq h'.2⟩
/-- Prop `\ref{remark-conseq-equiv-to-dnd}`: local implies global equivalence. -/
theorem localEquiv_imp_globalEquiv {φ ψ : Pattern Sig} (h : LocalEquiv.{u, v} φ ψ) :
    GlobalEquiv.{u, v} φ ψ :=
  let h' := (localEquiv_iff_localConseq φ ψ).mp h
  (globalEquiv_iff_globalConseq φ ψ).mpr
    ⟨localConseq_imp_globalConseq h'.1, localConseq_imp_globalConseq h'.2⟩

/-- Fact `\ref{x-y-lleq-gleq}`: any two element variables are locally equivalent. -/
theorem evar_localEquiv (x y : EVar) :
    LocalEquiv.{u, v} (Pattern.evar x : Pattern Sig) (Pattern.evar y) :=
  (localEquiv_def _ _).mpr fun _ _ => by
    rw [satisfies_evar_iff_subsingleton, satisfies_evar_iff_subsingleton]
/-- Fact `\ref{x-y-lleq-gleq}`: any two element variables are globally equivalent. -/
theorem evar_globalEquiv (x y : EVar) :
    GlobalEquiv.{u, v} (Pattern.evar x : Pattern Sig) (Pattern.evar y) :=
  localEquiv_imp_globalEquiv (evar_localEquiv x y)

/-- Counterexample: $x \vee y \vDashv_g x \wedge y$. -/
theorem patOr_evar_globalEquiv_patAnd_evar {x y : EVar} (hxy : x ≠ y) :
    GlobalEquiv.{u, v} (patOr (Pattern.evar x : Pattern Sig) (Pattern.evar y))
      (patAnd (Pattern.evar x) (Pattern.evar y)) := by
  rw [globalEquiv_def]; intro A
  have hor : Models A (patOr (Pattern.evar x : Pattern Sig) (Pattern.evar y)) ↔
      Subsingleton A.Carrier := by
    refine ⟨fun h => ⟨fun a b => ?_⟩, fun _ => (models_def _ _).mpr fun e => ?_⟩
    · obtain ⟨e₀⟩ := Valuation.nonempty A
      let e : Valuation A := (e₀.updateE x a).updateE y a
      have he := (satisfies_patOr_iff _ _).mp ((models_def _ _).mp h e)
      have hb : b ∈ ({a} ∪ {a} : Set A.Carrier) := by
        simpa [e, evalp_evar, Valuation.updateE_evarVal_ne _ hxy, ← he] using Set.mem_univ b
      exact (Set.mem_singleton_iff.mp (by simpa using hb)).symm
    · rw [satisfies_patOr_iff, evalp_evar, evalp_evar]
      exact Set.eq_univ_iff_forall.mpr fun a =>
        Or.inl (Set.mem_singleton_iff.mpr (Subsingleton.elim a (e.evarVal x)))
  have hand : Models A (patAnd (Pattern.evar x : Pattern Sig) (Pattern.evar y)) ↔
      Subsingleton A.Carrier := by
    rw [models_patAnd_iff, models_evar_iff_subsingleton, models_evar_iff_subsingleton, and_self]
  exact hor.trans hand.symm

/-- Counterexample: $x \vee y \not\models_l x \wedge y$. -/
theorem not_localConseq_patOr_patAnd {x y : EVar} (hxy : x ≠ y) :
    ¬ LocalConseq.{u, v} (patOr (Pattern.evar x : Pattern Sig) (Pattern.evar y))
      (patAnd (Pattern.evar x) (Pattern.evar y)) := by
  intro h
  let A : AMLStructure.{u, v} Sig :=
    ⟨ULift.{v} Bool, ⟨⟨false⟩⟩, fun _ _ => {⟨false⟩}, fun _ => {⟨true⟩}⟩
  let e : Valuation A := ⟨fun v => if v = x then ⟨false⟩ else ⟨true⟩, fun _ => ∅⟩
  have hsatOr : Satisfies A e (patOr (Pattern.evar x) (Pattern.evar y)) := by
    rw [satisfies_patOr_iff, evalp_evar, evalp_evar]
    refine Set.eq_univ_iff_forall.mpr fun b => ?_
    rw [show e.evarVal x = ⟨false⟩ from ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
      show e.evarVal y = ⟨true⟩ from ite_eq_right_iff.mpr (fun hy => absurd hy hxy.symm)]
    cases b with | up b => cases b <;> simp
  have hsub := (satisfies_evar_iff_subsingleton x).mp
    ((satisfies_patAnd_iff _ _).mp ((localConseq_def _ _).mp h A e hsatOr)).1
  exact Bool.false_ne_true (congrArg ULift.down (@Subsingleton.elim _ hsub ⟨false⟩ ⟨true⟩))

/-- Counterexample: $x \not\models_s y$
witnessed by `boolStructure`. -/
theorem not_strongConseq_evar {x y : EVar} (hxy : x ≠ y) :
    ¬ StrongConseq.{u, v} (Pattern.evar x : Pattern Sig) (Pattern.evar y) := by
  intro h
  obtain ⟨a, b, hne⟩ := boolStructure_nontrivial.{u, v} Sig
  let e : Valuation (boolStructure.{u, v} Sig) := ⟨fun v => if v = x then a else b, fun _ => ∅⟩
  have hsub := (strongConseq_def _ _).mp h (boolStructure.{u, v} Sig) e
  rw [evalp_evar, evalp_evar, Set.singleton_subset_singleton] at hsub
  rw [show e.evarVal x = a from ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
    show e.evarVal y = b from ite_eq_right_iff.mpr (fun hy => absurd hy hxy.symm)] at hsub
  exact hne hsub

/-- Fact `\ref{does-not-imply-gsc-lsc-ssc}`: global consequence does not imply local. -/
theorem exists_globalConseq_not_localConseq :
    ∃ φ ψ : Pattern Sig, GlobalConseq.{u, v} φ ψ ∧ ¬ LocalConseq.{u, v} φ ψ :=
  ⟨patOr (Pattern.evar 0) (Pattern.evar 1), patAnd (Pattern.evar 0) (Pattern.evar 1),
    ((globalEquiv_iff_globalConseq _ _).mp
      (patOr_evar_globalEquiv_patAnd_evar (Sig := Sig) (by decide))).1,
    not_localConseq_patOr_patAnd (by decide)⟩
/-- Fact `\ref{does-not-imply-gsc-lsc-ssc}`: global equivalence does not imply local. -/
theorem exists_globalEquiv_not_localEquiv :
    ∃ φ ψ : Pattern Sig, GlobalEquiv.{u, v} φ ψ ∧ ¬ LocalEquiv.{u, v} φ ψ :=
  ⟨patOr (Pattern.evar 0) (Pattern.evar 1), patAnd (Pattern.evar 0) (Pattern.evar 1),
    patOr_evar_globalEquiv_patAnd_evar (Sig := Sig) (by decide),
    fun h => not_localConseq_patOr_patAnd (by decide) ((localEquiv_iff_localConseq _ _).mp h).1⟩
/-- Fact `\ref{does-not-imply-gsc-lsc-ssc}`: local consequence does not imply strong. -/
theorem exists_localConseq_not_strongConseq :
    ∃ φ ψ : Pattern Sig, LocalConseq.{u, v} φ ψ ∧ ¬ StrongConseq.{u, v} φ ψ :=
  ⟨Pattern.evar 0, Pattern.evar 1,
    ((localEquiv_iff_localConseq _ _).mp (evar_localEquiv 0 1)).1,
    not_strongConseq_evar (Sig := Sig) (by decide)⟩
/-- Fact `\ref{does-not-imply-gsc-lsc-ssc}`: local equivalence does not imply strong. -/
theorem exists_localEquiv_not_strongEquiv :
    ∃ φ ψ : Pattern Sig, LocalEquiv.{u, v} φ ψ ∧ ¬ StrongEquiv.{u, v} φ ψ :=
  ⟨Pattern.evar 0, Pattern.evar 1, evar_localEquiv 0 1,
    fun h => not_strongConseq_evar (Sig := Sig) (by decide)
      ((strongEquiv_iff_strongConseq _ _).mp h).1⟩
/-- Fact `\ref{does-not-imply-gsc-lsc-ssc}`: strict separation across all three notions. -/
theorem fact_strict_separation_gsc_lsc_ssc :
    (∃ φ ψ : Pattern Sig, GlobalConseq.{u, v} φ ψ ∧ ¬ LocalConseq.{u, v} φ ψ) ∧
    (∃ φ ψ : Pattern Sig, GlobalEquiv.{u, v} φ ψ ∧ ¬ LocalEquiv.{u, v} φ ψ) ∧
    (∃ φ ψ : Pattern Sig, LocalConseq.{u, v} φ ψ ∧ ¬ StrongConseq.{u, v} φ ψ) ∧
    (∃ φ ψ : Pattern Sig, LocalEquiv.{u, v} φ ψ ∧ ¬ StrongEquiv.{u, v} φ ψ) :=
  ⟨exists_globalConseq_not_localConseq, exists_globalEquiv_not_localEquiv,
    exists_localConseq_not_strongConseq, exists_localEquiv_not_strongEquiv⟩

end PatternConsequenceFacts

section SetGlobalConsequence

variable {Sig : Type u}

/-- Fact `\ref{basic-gsc-gamma}`: $\emptyset \models_g \varphi$ iff $\models \varphi$. -/
theorem empty_globalConseqSet_iff_valid (φ : Pattern Sig) :
    GlobalConseqSet.{u, v} ∅ φ ↔ Valid.{u, v} φ := by
  simp only [globalConseqSet_def, valid_def, modelsSet_iff_forall_models,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, forall_true_left]
/-- Fact `\ref{basic-gsc-gamma}`: if $\models \varphi$ then $\Gamma \models_g \varphi$. -/
theorem globalConseqSet_of_valid {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (hφ : Valid.{u, v} φ) : GlobalConseqSet.{u, v} Γ φ :=
  (globalConseqSet_def Γ φ).mpr fun A _ => (valid_def φ).mp hφ A

/-- Lemma `\ref{gsc-gleq-Gamma}`: monotonicity wrt global semantic consequence. -/
theorem globalConseqSet_of_globalConseq {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (h : GlobalConseq.{u, v} φ ψ) (hΓ : GlobalConseqSet.{u, v} Γ φ) :
    GlobalConseqSet.{u, v} Γ ψ :=
  (globalConseqSet_def Γ ψ).mpr fun A hA =>
    (globalConseq_def φ ψ).mp h A ((globalConseqSet_def Γ φ).mp hΓ A hA)
/-- Lemma `\ref{gsc-gleq-Gamma}`: invariance under global logical equivalence. -/
theorem globalConseqSet_iff_of_globalEquiv {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (h : GlobalEquiv.{u, v} φ ψ) : GlobalConseqSet.{u, v} Γ φ ↔ GlobalConseqSet.{u, v} Γ ψ :=
  let h' := (globalEquiv_iff_globalConseq φ ψ).mp h
  ⟨globalConseqSet_of_globalConseq h'.1, globalConseqSet_of_globalConseq h'.2⟩
/-- Lemma `\ref{gsc-gleq-Gamma}`: conjunction under $\Gamma \models_g$. -/
theorem globalConseqSet_patAnd_iff (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    GlobalConseqSet.{u, v} Γ (patAnd φ ψ) ↔
      GlobalConseqSet.{u, v} Γ φ ∧ GlobalConseqSet.{u, v} Γ ψ := by
  simp only [globalConseqSet_def, models_patAnd_iff, forall_and]
/-- Lemma `\ref{gsc-gleq-Gamma}`: biconditional under $\Gamma \models_g$. -/
theorem globalConseqSet_patIff_iff (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    GlobalConseqSet.{u, v} Γ (patIff φ ψ) ↔
      GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ) ∧
        GlobalConseqSet.{u, v} Γ (Pattern.imp ψ φ) := by
  rw [patIff_def, globalConseqSet_patAnd_iff]
/-- Lemma `\ref{gsc-gleq-Gamma}`: bundled global consequence properties. -/
theorem lem_gsc_gleq_Gamma (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    (GlobalConseq.{u, v} φ ψ → GlobalConseqSet.{u, v} Γ φ → GlobalConseqSet.{u, v} Γ ψ) ∧
    (GlobalEquiv.{u, v} φ ψ → (GlobalConseqSet.{u, v} Γ φ ↔ GlobalConseqSet.{u, v} Γ ψ)) ∧
    (GlobalConseqSet.{u, v} Γ (patAnd φ ψ) ↔
      GlobalConseqSet.{u, v} Γ φ ∧ GlobalConseqSet.{u, v} Γ ψ) ∧
    (GlobalConseqSet.{u, v} Γ (patIff φ ψ) ↔
      GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ) ∧ GlobalConseqSet.{u, v} Γ (Pattern.imp ψ φ)) :=
  ⟨globalConseqSet_of_globalConseq, globalConseqSet_iff_of_globalEquiv,
    globalConseqSet_patAnd_iff Γ φ ψ, globalConseqSet_patIff_iff Γ φ ψ⟩

/-- Fact `\ref{Gamma-gleqn-two-gsc}`: $\Gamma \vDashv_g \Delta$ iff mutual consequence. -/
theorem globalEquivSets_iff_globalConseqSets (Γ Δ : Set (Pattern Sig)) :
    GlobalEquivSets.{u, v} Γ Δ ↔
      GlobalConseqSets.{u, v} Γ Δ ∧ GlobalConseqSets.{u, v} Δ Γ := by
  simp only [globalEquivSets_def, globalConseqSets_def]
  exact ⟨fun h => ⟨fun A hA => (h A).mp hA, fun A hA => (h A).mpr hA⟩,
    fun ⟨h1, h2⟩ A => ⟨h1 A, h2 A⟩⟩

/-- Lemma `\ref{Gamma-Delta-vp-psi-gleq}`: one-sided transfer for $\models_g$. -/
theorem globalConseqSet_of_sets_of_equiv {Γ Δ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hΓΔ : GlobalConseqSets.{u, v} Γ Δ) (hφψ : GlobalEquiv.{u, v} φ ψ)
    (hΔφ : GlobalConseqSet.{u, v} Δ φ) : GlobalConseqSet.{u, v} Γ ψ :=
  (globalConseqSet_def Γ ψ).mpr fun A hA => ((globalEquiv_def φ ψ).mp hφψ A).mp
    ((globalConseqSet_def Δ φ).mp hΔφ A ((globalConseqSets_def Γ Δ).mp hΓΔ A hA))
/-- Lemma `\ref{Gamma-Delta-vp-psi-gleq}`: two-sided equivalence transfer for $\models_g$. -/
theorem globalConseqSet_iff_of_sets_of_equiv {Γ Δ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hΓΔ : GlobalEquivSets.{u, v} Γ Δ) (hφψ : GlobalEquiv.{u, v} φ ψ) :
    GlobalConseqSet.{u, v} Γ φ ↔ GlobalConseqSet.{u, v} Δ ψ :=
  let h12 := (globalEquivSets_iff_globalConseqSets Γ Δ).mp hΓΔ
  let hψφ : GlobalEquiv.{u, v} ψ φ :=
    (globalEquiv_def ψ φ).mpr fun A => ((globalEquiv_def φ ψ).mp hφψ A).symm
  ⟨globalConseqSet_of_sets_of_equiv h12.2 hφψ, globalConseqSet_of_sets_of_equiv h12.1 hψφ⟩
/-- Lemma `\ref{Gamma-Delta-vp-psi-gleq}`: bundled global transfer properties. -/
theorem lem_Gamma_Delta_vp_psi_gleq (Γ Δ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    (GlobalConseqSets.{u, v} Γ Δ → GlobalEquiv.{u, v} φ ψ →
      GlobalConseqSet.{u, v} Δ φ → GlobalConseqSet.{u, v} Γ ψ) ∧
    (GlobalEquivSets.{u, v} Γ Δ → GlobalEquiv.{u, v} φ ψ →
      (GlobalConseqSet.{u, v} Γ φ ↔ GlobalConseqSet.{u, v} Δ ψ)) :=
  ⟨globalConseqSet_of_sets_of_equiv, globalConseqSet_iff_of_sets_of_equiv⟩

/-- Finite-set global equivalence (`AML-semantics-sets-consequence.tex`). -/
theorem finite_set_globalEquiv {n : ℕ} (φ : Fin (n + 1) → Pattern Sig) :
    GlobalEquivSets.{u, v} (Set.range φ) {finAnd φ} :=
  (globalEquivSets_def _ _).mpr fun _ => by
    rw [modelsSet_iff_forall_models, modelsSet_iff_forall_models, Set.forall_mem_range,
      Set.forall_mem_singleton, models_finAnd_iff]

end SetGlobalConsequence

section SetLocalConsequence

variable {Sig : Type u}

/-- Fact `\ref{basic-lsc-gamma}`: $\emptyset \models_l \varphi$ iff $\models \varphi$. -/
theorem empty_localConseqSet_iff_valid (φ : Pattern Sig) :
    LocalConseqSet.{u, v} ∅ φ ↔ Valid.{u, v} φ := by
  simp only [localConseqSet_def, valid_def, models_def, satisfiesSet_def,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, forall_true_left]
/-- Fact `\ref{basic-lsc-gamma}`: if $\models \varphi$ then $\Gamma \models_l \varphi$. -/
theorem localConseqSet_of_valid {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (hφ : Valid.{u, v} φ) : LocalConseqSet.{u, v} Γ φ :=
  (localConseqSet_def Γ φ).mpr fun A e _ => (models_def A φ).mp ((valid_def φ).mp hφ A) e

/-- Lemma `\ref{lsc-lleq-Gamma}`: monotonicity wrt local semantic consequence. -/
theorem localConseqSet_of_localConseq {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (h : LocalConseq.{u, v} φ ψ) (hΓ : LocalConseqSet.{u, v} Γ φ) :
    LocalConseqSet.{u, v} Γ ψ :=
  (localConseqSet_def Γ ψ).mpr fun A e he =>
    (localConseq_def φ ψ).mp h A e ((localConseqSet_def Γ φ).mp hΓ A e he)
/-- Lemma `\ref{lsc-lleq-Gamma}`: invariance under local logical equivalence. -/
theorem localConseqSet_iff_of_localEquiv {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (h : LocalEquiv.{u, v} φ ψ) : LocalConseqSet.{u, v} Γ φ ↔ LocalConseqSet.{u, v} Γ ψ :=
  let h' := (localEquiv_iff_localConseq φ ψ).mp h
  ⟨localConseqSet_of_localConseq h'.1, localConseqSet_of_localConseq h'.2⟩
/-- Lemma `\ref{lsc-lleq-Gamma}`: conjunction under $\Gamma \models_l$. -/
theorem localConseqSet_patAnd_iff (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    LocalConseqSet.{u, v} Γ (patAnd φ ψ) ↔
      LocalConseqSet.{u, v} Γ φ ∧ LocalConseqSet.{u, v} Γ ψ := by
  simp only [localConseqSet_def, satisfies_patAnd_iff, forall_and]
/-- Lemma `\ref{lsc-lleq-Gamma}`: biconditional under $\Gamma \models_l$. -/
theorem localConseqSet_patIff_iff (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    LocalConseqSet.{u, v} Γ (patIff φ ψ) ↔
      LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ) ∧
        LocalConseqSet.{u, v} Γ (Pattern.imp ψ φ) := by
  rw [patIff_def, localConseqSet_patAnd_iff]
/-- Lemma `\ref{lsc-lleq-Gamma}`: bundled local consequence properties. -/
theorem lem_lsc_lleq_Gamma (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    (LocalConseq.{u, v} φ ψ → LocalConseqSet.{u, v} Γ φ → LocalConseqSet.{u, v} Γ ψ) ∧
    (LocalEquiv.{u, v} φ ψ → (LocalConseqSet.{u, v} Γ φ ↔ LocalConseqSet.{u, v} Γ ψ)) ∧
    (LocalConseqSet.{u, v} Γ (patAnd φ ψ) ↔
      LocalConseqSet.{u, v} Γ φ ∧ LocalConseqSet.{u, v} Γ ψ) ∧
    (LocalConseqSet.{u, v} Γ (patIff φ ψ) ↔
      LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ) ∧ LocalConseqSet.{u, v} Γ (Pattern.imp ψ φ)) :=
  ⟨localConseqSet_of_localConseq, localConseqSet_iff_of_localEquiv,
    localConseqSet_patAnd_iff Γ φ ψ, localConseqSet_patIff_iff Γ φ ψ⟩

/-- Fact `\ref{Gamma-lleq-two-lsc}`: $\Gamma \vDashv_l \Delta$ iff mutual consequence. -/
theorem localEquivSets_iff_localConseqSets (Γ Δ : Set (Pattern Sig)) :
    LocalEquivSets.{u, v} Γ Δ ↔
      LocalConseqSets.{u, v} Γ Δ ∧ LocalConseqSets.{u, v} Δ Γ := by
  simp only [localEquivSets_def, localConseqSets_def]
  exact ⟨fun h => ⟨fun A e he => (h A e).mp he, fun A e he => (h A e).mpr he⟩,
    fun ⟨h1, h2⟩ A e => ⟨h1 A e, h2 A e⟩⟩

/-- Lemma `\ref{Gamma-Delta-vp-psi-lleq}`: one-sided transfer for $\models_l$. -/
theorem localConseqSet_of_sets_of_equiv {Γ Δ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hΓΔ : LocalConseqSets.{u, v} Γ Δ) (hφψ : LocalEquiv.{u, v} φ ψ)
    (hΔφ : LocalConseqSet.{u, v} Δ φ) : LocalConseqSet.{u, v} Γ ψ :=
  (localConseqSet_def Γ ψ).mpr fun A e he => ((localEquiv_def φ ψ).mp hφψ A e).mp
    ((localConseqSet_def Δ φ).mp hΔφ A e ((localConseqSets_def Γ Δ).mp hΓΔ A e he))
/-- Lemma `\ref{Gamma-Delta-vp-psi-lleq}`: two-sided equivalence transfer for $\models_l$. -/
theorem localConseqSet_iff_of_sets_of_equiv {Γ Δ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hΓΔ : LocalEquivSets.{u, v} Γ Δ) (hφψ : LocalEquiv.{u, v} φ ψ) :
    LocalConseqSet.{u, v} Γ φ ↔ LocalConseqSet.{u, v} Δ ψ :=
  let h12 := (localEquivSets_iff_localConseqSets Γ Δ).mp hΓΔ
  let hψφ : LocalEquiv.{u, v} ψ φ :=
    (localEquiv_def ψ φ).mpr fun A e => ((localEquiv_def φ ψ).mp hφψ A e).symm
  ⟨localConseqSet_of_sets_of_equiv h12.2 hφψ, localConseqSet_of_sets_of_equiv h12.1 hψφ⟩
/-- Lemma `\ref{Gamma-Delta-vp-psi-lleq}`: bundled local transfer properties. -/
theorem lem_Gamma_Delta_vp_psi_lleq (Γ Δ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    (LocalConseqSets.{u, v} Γ Δ → LocalEquiv.{u, v} φ ψ →
      LocalConseqSet.{u, v} Δ φ → LocalConseqSet.{u, v} Γ ψ) ∧
    (LocalEquivSets.{u, v} Γ Δ → LocalEquiv.{u, v} φ ψ →
      (LocalConseqSet.{u, v} Γ φ ↔ LocalConseqSet.{u, v} Δ ψ)) :=
  ⟨localConseqSet_of_sets_of_equiv, localConseqSet_iff_of_sets_of_equiv⟩

/-- Finite-set local equivalence (`AML-semantics-sets-consequence.tex`). -/
theorem finite_set_localEquiv {n : ℕ} (φ : Fin (n + 1) → Pattern Sig) :
    LocalEquivSets.{u, v} (Set.range φ) {finAnd φ} :=
  (localEquivSets_def _ _).mpr fun _ _ => by
    rw [satisfiesSet_def, satisfiesSet_def, Set.forall_mem_range, Set.forall_mem_singleton,
      satisfies_finAnd_iff]

end SetLocalConsequence

section SetStrongConsequence

variable {Sig : Type u}

/-- Fact `\ref{basic-ssc-gamma}`: $\emptyset \models_s \varphi$ iff $\models \varphi$. -/
theorem empty_strongConseqSet_iff_valid (φ : Pattern Sig) :
    StrongConseqSet.{u, v} ∅ φ ↔ Valid.{u, v} φ := by
  simp only [strongConseqSet_def, valid_def, models_def, satisfies_def,
    Set.biInter_empty, Set.univ_subset_iff]
/-- Fact `\ref{basic-ssc-gamma}`: if $\models \varphi$ then $\Gamma \models_s \varphi$. -/
theorem strongConseqSet_of_valid {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (hφ : Valid.{u, v} φ) : StrongConseqSet.{u, v} Γ φ :=
  (strongConseqSet_def Γ φ).mpr fun A e => by
    rw [(satisfies_def A e φ).mp ((models_def A φ).mp ((valid_def φ).mp hφ A) e)]
    exact Set.subset_univ _

/-- Fact `\ref{ssc-sleqs-Gamma}`: monotonicity wrt strong semantic consequence. -/
theorem strongConseqSet_of_strongConseq {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (h : StrongConseq.{u, v} φ ψ) (hΓ : StrongConseqSet.{u, v} Γ φ) :
    StrongConseqSet.{u, v} Γ ψ :=
  (strongConseqSet_def Γ ψ).mpr fun A e =>
    ((strongConseqSet_def Γ φ).mp hΓ A e).trans ((strongConseq_def φ ψ).mp h A e)
/-- Fact `\ref{ssc-sleqs-Gamma}`: invariance under strong logical equivalence. -/
theorem strongConseqSet_iff_of_strongEquiv {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (h : StrongEquiv.{u, v} φ ψ) : StrongConseqSet.{u, v} Γ φ ↔ StrongConseqSet.{u, v} Γ ψ :=
  let h' := (strongEquiv_iff_strongConseq φ ψ).mp h
  ⟨strongConseqSet_of_strongConseq h'.1, strongConseqSet_of_strongConseq h'.2⟩
/-- Fact `\ref{ssc-sleqs-Gamma}`: conjunction under $\Gamma \models_s$. -/
theorem strongConseqSet_patAnd_iff (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    StrongConseqSet.{u, v} Γ (patAnd φ ψ) ↔
      StrongConseqSet.{u, v} Γ φ ∧ StrongConseqSet.{u, v} Γ ψ := by
  simp only [strongConseqSet_def, evalp_patAnd, Set.subset_inter_iff, forall_and]
/-- Fact `\ref{ssc-sleqs-Gamma}`: biconditional under $\Gamma \models_s$. -/
theorem strongConseqSet_patIff_iff (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    StrongConseqSet.{u, v} Γ (patIff φ ψ) ↔
      StrongConseqSet.{u, v} Γ (Pattern.imp φ ψ) ∧
        StrongConseqSet.{u, v} Γ (Pattern.imp ψ φ) := by
  rw [patIff_def, strongConseqSet_patAnd_iff]
/-- Fact `\ref{ssc-sleqs-Gamma}`: bundled strong consequence properties. -/
theorem lem_ssc_sleqs_Gamma (Γ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    (StrongConseq.{u, v} φ ψ → StrongConseqSet.{u, v} Γ φ → StrongConseqSet.{u, v} Γ ψ) ∧
    (StrongEquiv.{u, v} φ ψ → (StrongConseqSet.{u, v} Γ φ ↔ StrongConseqSet.{u, v} Γ ψ)) ∧
    (StrongConseqSet.{u, v} Γ (patAnd φ ψ) ↔
      StrongConseqSet.{u, v} Γ φ ∧ StrongConseqSet.{u, v} Γ ψ) ∧
    (StrongConseqSet.{u, v} Γ (patIff φ ψ) ↔
      StrongConseqSet.{u, v} Γ (Pattern.imp φ ψ) ∧ StrongConseqSet.{u, v} Γ (Pattern.imp ψ φ)) :=
  ⟨strongConseqSet_of_strongConseq, strongConseqSet_iff_of_strongEquiv,
    strongConseqSet_patAnd_iff Γ φ ψ, strongConseqSet_patIff_iff Γ φ ψ⟩

/-- Fact `\ref{Gamma-sleqs-two-ssc}`: $\Gamma \vDashv_s \Delta$ iff mutual consequence. -/
theorem strongEquivSets_iff_strongConseqSets (Γ Δ : Set (Pattern Sig)) :
    StrongEquivSets.{u, v} Γ Δ ↔
      StrongConseqSets.{u, v} Γ Δ ∧ StrongConseqSets.{u, v} Δ Γ := by
  simp only [strongEquivSets_def, strongConseqSets_def]
  exact ⟨fun h => ⟨fun A e => (h A e).subset, fun A e => (h A e).symm.subset⟩,
    fun ⟨h1, h2⟩ A e => Set.Subset.antisymm (h1 A e) (h2 A e)⟩

/-- Lemma `\ref{Gamma-Delta-vp-psi-sleqs}`: one-sided transfer for $\models_s$. -/
theorem strongConseqSet_of_sets_of_equiv {Γ Δ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hΓΔ : StrongConseqSets.{u, v} Γ Δ) (hφψ : StrongEquiv.{u, v} φ ψ)
    (hΔφ : StrongConseqSet.{u, v} Δ φ) : StrongConseqSet.{u, v} Γ ψ :=
  (strongConseqSet_def Γ ψ).mpr fun A e =>
    (((strongConseqSets_def Γ Δ).mp hΓΔ A e).trans ((strongConseqSet_def Δ φ).mp hΔφ A e)).trans
      ((strongEquiv_def φ ψ).mp hφψ A e).subset
/-- Lemma `\ref{Gamma-Delta-vp-psi-sleqs}`: two-sided equivalence transfer for $\models_s$. -/
theorem strongConseqSet_iff_of_sets_of_equiv {Γ Δ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hΓΔ : StrongEquivSets.{u, v} Γ Δ) (hφψ : StrongEquiv.{u, v} φ ψ) :
    StrongConseqSet.{u, v} Γ φ ↔ StrongConseqSet.{u, v} Δ ψ :=
  let h12 := (strongEquivSets_iff_strongConseqSets Γ Δ).mp hΓΔ
  let hψφ : StrongEquiv.{u, v} ψ φ :=
    (strongEquiv_def ψ φ).mpr fun A e => ((strongEquiv_def φ ψ).mp hφψ A e).symm
  ⟨strongConseqSet_of_sets_of_equiv h12.2 hφψ, strongConseqSet_of_sets_of_equiv h12.1 hψφ⟩
/-- Lemma `\ref{Gamma-Delta-vp-psi-sleqs}`: bundled strong transfer properties. -/
theorem lem_Gamma_Delta_vp_psi_sleqs (Γ Δ : Set (Pattern Sig)) (φ ψ : Pattern Sig) :
    (StrongConseqSets.{u, v} Γ Δ → StrongEquiv.{u, v} φ ψ →
      StrongConseqSet.{u, v} Δ φ → StrongConseqSet.{u, v} Γ ψ) ∧
    (StrongEquivSets.{u, v} Γ Δ → StrongEquiv.{u, v} φ ψ →
      (StrongConseqSet.{u, v} Γ φ ↔ StrongConseqSet.{u, v} Δ ψ)) :=
  ⟨strongConseqSet_of_sets_of_equiv, strongConseqSet_iff_of_sets_of_equiv⟩

/-- Finite-set strong equivalence (`AML-semantics-sets-consequence.tex`). -/
theorem finite_set_strongEquiv {n : ℕ} (φ : Fin (n + 1) → Pattern Sig) :
    StrongEquivSets.{u, v} (Set.range φ) {finAnd φ} :=
  (strongEquivSets_def _ _).mpr fun A e => by ext a; simp [evalp_finAnd]

end SetStrongConsequence

section ConsequenceHierarchyAndClosedSets

variable {Sig : Type u}

/-- Prop `\ref{Gamma-ssc-imp-lsc-imp-gsc}`: strong implies local set consequence. -/
theorem strongConseqSet_imp_localConseqSet {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (h : StrongConseqSet.{u, v} Γ φ) : LocalConseqSet.{u, v} Γ φ := by
  rw [localConseqSet_def]; intro A e he
  have hcap : (⋂ γ ∈ Γ, evalp A e γ) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ => Set.mem_iInter₂.mpr fun γ hγ => by
      rw [(satisfies_def A e γ).mp ((satisfiesSet_def A e Γ).mp he γ hγ)]; trivial
  have hsub := (strongConseqSet_def Γ φ).mp h A e
  rw [hcap, Set.univ_subset_iff] at hsub; exact (satisfies_def A e φ).mpr hsub

/-- Prop `\ref{Gamma-ssc-imp-lsc-imp-gsc}`: local implies global set consequence. -/
theorem localConseqSet_imp_globalConseqSet {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (h : LocalConseqSet.{u, v} Γ φ) : GlobalConseqSet.{u, v} Γ φ :=
  (globalConseqSet_def Γ φ).mpr fun A hΓ => (models_def A φ).mpr fun e =>
    (localConseqSet_def Γ φ).mp h A e ((modelsSet_def A Γ).mp hΓ e)

/-- Prop `\ref{closed-gsc-lsc}`: over a set $\Gamma$ of closed patterns,
$\Gamma \models_l \varphi$ iff $\Gamma \models_g \varphi$. -/
theorem closed_localConseqSet_iff_globalConseqSet {Γ : Set (Pattern Sig)}
    (hΓ : ∀ γ ∈ Γ, IsClosedPattern γ) (φ : Pattern Sig) :
    LocalConseqSet.{u, v} Γ φ ↔ GlobalConseqSet.{u, v} Γ φ := by
  refine ⟨localConseqSet_imp_globalConseqSet, fun hg => ?_⟩
  rw [localConseqSet_def]; intro A e he
  have hmod : ModelsSet A Γ := (modelsSet_iff_forall_models A Γ).mpr fun γ hγ =>
    (models_closed_iff_exists (hΓ γ hγ)).mpr ⟨e, (satisfiesSet_def A e Γ).mp he γ hγ⟩
  exact (models_def A φ).mp ((globalConseqSet_def Γ φ).mp hg A hmod) e

end ConsequenceHierarchyAndClosedSets

end Papers.arxiv_2506_10088
