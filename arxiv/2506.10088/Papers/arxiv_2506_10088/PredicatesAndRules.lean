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
public import Papers.arxiv_2506_10088.ContextsAndDerived
public import Papers.arxiv_2506_10088.Semantics
public import Papers.arxiv_2506_10088.Consequence

import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Bounded
import Papers.arxiv_2506_10088.SetTheoryAndFixpoints
import Papers.arxiv_2506_10088.Tautologies

/-!
# AML Predicates, Validity Examples, and Semantic Consequence Rules

This module formalizes predicates (`IsStructurePredicate`, `IsPredicate`), validity schemas for
equivalence, implication, and quantifiers, and closure rules for strong, local, and global
semantic consequence from Laurenţiu Leuştean, *Notes on applicative matching logic*
(`arXiv:2506.10088v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_10088.IsStructurePredicate`, `Papers.arxiv_2506_10088.IsPredicate`,
  closure under all propositional connectives, quantifiers, and finite conjunctions/disjunctions,
  `Papers.arxiv_2506_10088.closed_predicates_conseq_equiv`, and predicate implication rules.
- Validity schemas: `valid_iff_refl`, `valid_iff_symm`, `valid_iff_trans`, `valid_imp_trans`,
  `valid_patForall_imp_ex`, `valid_patForall_imp`, `valid_imp_ex`, `valid_ex_self`,
  `valid_patForall_iff`, `valid_ex_iff_of_not_mem`, `valid_patForall_iff_of_not_mem`, and
  `valid_patForall_imp_distrib`.
- Semantic consequence rules: `strongConseqSet_{mp,syllogism,export,import}`,
  `localConseqSet_{mp,syllogism,export,import}`, and
  `globalConseqSet_{mp,syllogism,export,import,expansion_or,ex_elim,gen}`.

## Source correspondence

- `AML-semantics-predicates.tex`.
- `AML-semantics-examples.tex` (`\label{dnd-reflexive}` through
  `\label{forallxvptopsi-to-forallxvptoforallxpsi}`).
- `AML-semantics-examples-rules.tex` (`\label{ssc-closure-mp}`
  through `\label{closure-gen}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section Predicates

variable {Sig : Type u}

/-- A pattern $\varphi$ is an $\mathcal{A}$-predicate if for every $\mathcal{A}$-valuation $e$,
$\overline{e}(\varphi) \in \{\emptyset, A\}$ (`AML-semantics-predicates.tex`). -/
def IsStructurePredicate (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) : Prop :=
  ∀ e : Valuation A, evalp A e φ = ∅ ∨ evalp A e φ = Set.univ

/-- Definitional unfolding of `IsStructurePredicate`. -/
theorem isStructurePredicate_def (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) :
    IsStructurePredicate A φ ↔
      ∀ e : Valuation A, evalp A e φ = ∅ ∨ evalp A e φ = Set.univ := by
  rw [IsStructurePredicate]

/-- Characterization of `IsStructurePredicate`. -/
@[simp] theorem isStructurePredicate_iff (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) :
    IsStructurePredicate A φ ↔
      ∀ e : Valuation A, evalp A e φ = ∅ ∨ evalp A e φ = Set.univ := by
  rw [IsStructurePredicate]

/-- A pattern $\varphi$ is a predicate (in universe `v`) if it is an $\mathcal{A}$-predicate for
every $\tau$-structure $\mathcal{A}$ (`AML-semantics-predicates.tex`). -/
def IsPredicate (φ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, IsStructurePredicate A φ

/-- Definitional unfolding of `IsPredicate`. -/
theorem isPredicate_def (φ : Pattern Sig) :
    IsPredicate.{u, v} φ ↔ ∀ A : AMLStructure.{u, v} Sig, IsStructurePredicate A φ := by
  rw [IsPredicate]

/-- Valuation-level characterization of `IsPredicate`. -/
@[simp] theorem isPredicate_iff (φ : Pattern Sig) :
    IsPredicate.{u, v} φ ↔ ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
      evalp A e φ = ∅ ∨ evalp A e φ = Set.univ := by
  simp only [IsPredicate, isStructurePredicate_iff]

/-- Every $\mathcal{A}$-predicate evaluates to $\emptyset$ or `Set.univ` at any valuation. -/
theorem IsStructurePredicate.eq_empty_or_univ {A : AMLStructure.{u, v} Sig} {φ : Pattern Sig}
    (h : IsStructurePredicate A φ) (e : Valuation A) :
    evalp A e φ = ∅ ∨ evalp A e φ = Set.univ :=
  (isStructurePredicate_iff A φ).mp h e

/-- Every predicate is an $\mathcal{A}$-predicate in every structure $\mathcal{A}$. -/
theorem IsPredicate.isStructurePredicate {φ : Pattern Sig} (h : IsPredicate.{u, v} φ)
    (A : AMLStructure.{u, v} Sig) : IsStructurePredicate A φ :=
  (isPredicate_def φ).mp h A

/-- Prop `\ref{predicates-closed}`(i): $\bot$ is an $\mathcal{A}$-predicate. -/
theorem isStructurePredicate_patBot (A : AMLStructure.{u, v} Sig) :
    IsStructurePredicate A (patBot : Pattern Sig) :=
  (isStructurePredicate_iff A patBot).mpr fun e => Or.inl (evalp_patBot A e)

/-- Prop `\ref{predicates-closed}`(i): $\top$ is an $\mathcal{A}$-predicate. -/
theorem isStructurePredicate_patTop (A : AMLStructure.{u, v} Sig) :
    IsStructurePredicate A (patTop : Pattern Sig) :=
  (isStructurePredicate_iff A patTop).mpr fun e => Or.inr (evalp_patTop A e)

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under $\neg$. -/
theorem isStructurePredicate_patNeg {A : AMLStructure.{u, v} Sig} {φ : Pattern Sig}
    (hφ : IsStructurePredicate A φ) : IsStructurePredicate A (patNeg φ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_patNeg]
  rcases hφ.eq_empty_or_univ e with h | h <;> simp [h]

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under finite
conjunctions. -/
theorem isStructurePredicate_finAnd {A : AMLStructure.{u, v} Sig} {n : ℕ}
    {φ : Fin (n + 1) → Pattern Sig} (h : ∀ i : Fin (n + 1), IsStructurePredicate A (φ i)) :
    IsStructurePredicate A (finAnd φ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_finAnd]
  by_cases hex : ∃ i : Fin (n + 1), evalp A e (φ i) = ∅
  · rcases hex with ⟨i, hi⟩
    exact Or.inl (Set.eq_empty_of_subset_empty (hi ▸ Set.iInter_subset _ i))
  · have hall : ∀ i : Fin (n + 1), evalp A e (φ i) = Set.univ := fun i =>
      ((h i).eq_empty_or_univ e).resolve_left fun hi => hex ⟨i, hi⟩
    exact Or.inr (Set.iInter_eq_univ.mpr fun i => by rw [hall i])

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under finite
disjunctions. -/
theorem isStructurePredicate_finOr {A : AMLStructure.{u, v} Sig} {n : ℕ}
    {φ : Fin (n + 1) → Pattern Sig} (h : ∀ i : Fin (n + 1), IsStructurePredicate A (φ i)) :
    IsStructurePredicate A (finOr φ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_finOr]
  by_cases hex : ∃ i : Fin (n + 1), evalp A e (φ i) = Set.univ
  · rcases hex with ⟨i, hi⟩
    have hsub := Set.subset_iUnion (fun j : Fin (n + 1) => evalp A e (φ j)) i
    rw [hi, Set.univ_subset_iff] at hsub; exact Or.inr hsub
  · have hall : ∀ i : Fin (n + 1), evalp A e (φ i) = ∅ := fun i =>
      ((h i).eq_empty_or_univ e).resolve_right fun hi => hex ⟨i, hi⟩
    exact Or.inl (Set.iUnion_eq_empty.mpr hall)

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under $\wedge$. -/
theorem isStructurePredicate_patAnd {A : AMLStructure.{u, v} Sig} {φ ψ : Pattern Sig}
    (hφ : IsStructurePredicate A φ) (hψ : IsStructurePredicate A ψ) :
    IsStructurePredicate A (patAnd φ ψ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_patAnd]
  rcases hφ.eq_empty_or_univ e with h1 | h1 <;>
    rcases hψ.eq_empty_or_univ e with h2 | h2 <;> simp [h1, h2]

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under $\vee$. -/
theorem isStructurePredicate_patOr {A : AMLStructure.{u, v} Sig} {φ ψ : Pattern Sig}
    (hφ : IsStructurePredicate A φ) (hψ : IsStructurePredicate A ψ) :
    IsStructurePredicate A (patOr φ ψ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_patOr]
  rcases hφ.eq_empty_or_univ e with h1 | h1 <;>
    rcases hψ.eq_empty_or_univ e with h2 | h2 <;> simp [h1, h2]

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under $\to$. -/
theorem isStructurePredicate_imp {A : AMLStructure.{u, v} Sig} {φ ψ : Pattern Sig}
    (hφ : IsStructurePredicate A φ) (hψ : IsStructurePredicate A ψ) :
    IsStructurePredicate A (Pattern.imp φ ψ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_imp_eq_compl_union]
  rcases hφ.eq_empty_or_univ e with h1 | h1 <;>
    rcases hψ.eq_empty_or_univ e with h2 | h2 <;> simp [h1, h2]

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under
$\leftrightarrow$. -/
theorem isStructurePredicate_patIff {A : AMLStructure.{u, v} Sig} {φ ψ : Pattern Sig}
    (hφ : IsStructurePredicate A φ) (hψ : IsStructurePredicate A ψ) :
    IsStructurePredicate A (patIff φ ψ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_patIff]
  rcases hφ.eq_empty_or_univ e with h1 | h1 <;>
    rcases hψ.eq_empty_or_univ e with h2 | h2 <;> simp [h1, h2]

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under $\exists x$. -/
theorem isStructurePredicate_ex {A : AMLStructure.{u, v} Sig} (x : EVar) {φ : Pattern Sig}
    (hφ : IsStructurePredicate A φ) : IsStructurePredicate A (Pattern.ex x φ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_ex]
  by_cases hex : ∃ a : A.Carrier, evalp A (e.updateE x a) φ = Set.univ
  · rcases hex with ⟨a, ha⟩
    have hsub := Set.subset_iUnion (fun b : A.Carrier => evalp A (e.updateE x b) φ) a
    rw [ha, Set.univ_subset_iff] at hsub; exact Or.inr hsub
  · have hall : ∀ a : A.Carrier, evalp A (e.updateE x a) φ = ∅ := fun a =>
      (hφ.eq_empty_or_univ (e.updateE x a)).resolve_right fun ha => hex ⟨a, ha⟩
    exact Or.inl (Set.iUnion_eq_empty.mpr hall)

/-- Prop `\ref{predicates-closed}`(i): $\mathcal{A}$-predicates are closed under $\forall x$. -/
theorem isStructurePredicate_patForall {A : AMLStructure.{u, v} Sig} (x : EVar)
    {φ : Pattern Sig} (hφ : IsStructurePredicate A φ) :
    IsStructurePredicate A (patForall x φ) := by
  rw [isStructurePredicate_iff]; intro e; rw [evalp_patForall]
  by_cases hex : ∃ a : A.Carrier, evalp A (e.updateE x a) φ = ∅
  · rcases hex with ⟨a, ha⟩
    exact Or.inl (Set.eq_empty_of_subset_empty (ha ▸ Set.iInter_subset _ a))
  · have hall : ∀ a : A.Carrier, evalp A (e.updateE x a) φ = Set.univ := fun a =>
      (hφ.eq_empty_or_univ (e.updateE x a)).resolve_left fun ha => hex ⟨a, ha⟩
    exact Or.inr (Set.iInter_eq_univ.mpr fun a => by rw [hall a])

/-- Prop `\ref{predicates-closed}`(ii): $\bot$ is a predicate. -/
theorem isPredicate_patBot : IsPredicate.{u, v} (patBot : Pattern Sig) :=
  fun A => isStructurePredicate_patBot A

/-- Prop `\ref{predicates-closed}`(ii): $\top$ is a predicate. -/
theorem isPredicate_patTop : IsPredicate.{u, v} (patTop : Pattern Sig) :=
  fun A => isStructurePredicate_patTop A

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under $\neg$. -/
theorem isPredicate_patNeg {φ : Pattern Sig} (hφ : IsPredicate.{u, v} φ) :
    IsPredicate.{u, v} (patNeg φ) :=
  fun A => isStructurePredicate_patNeg (hφ.isStructurePredicate A)

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under finite conjunctions. -/
theorem isPredicate_finAnd {n : ℕ} {φ : Fin (n + 1) → Pattern Sig}
    (h : ∀ i : Fin (n + 1), IsPredicate.{u, v} (φ i)) : IsPredicate.{u, v} (finAnd φ) :=
  fun A => isStructurePredicate_finAnd fun i => (h i).isStructurePredicate A

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under finite disjunctions. -/
theorem isPredicate_finOr {n : ℕ} {φ : Fin (n + 1) → Pattern Sig}
    (h : ∀ i : Fin (n + 1), IsPredicate.{u, v} (φ i)) : IsPredicate.{u, v} (finOr φ) :=
  fun A => isStructurePredicate_finOr fun i => (h i).isStructurePredicate A

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under $\wedge$. -/
theorem isPredicate_patAnd {φ ψ : Pattern Sig} (hφ : IsPredicate.{u, v} φ)
    (hψ : IsPredicate.{u, v} ψ) : IsPredicate.{u, v} (patAnd φ ψ) :=
  fun A => isStructurePredicate_patAnd (hφ.isStructurePredicate A) (hψ.isStructurePredicate A)

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under $\vee$. -/
theorem isPredicate_patOr {φ ψ : Pattern Sig} (hφ : IsPredicate.{u, v} φ)
    (hψ : IsPredicate.{u, v} ψ) : IsPredicate.{u, v} (patOr φ ψ) :=
  fun A => isStructurePredicate_patOr (hφ.isStructurePredicate A) (hψ.isStructurePredicate A)

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under $\to$. -/
theorem isPredicate_imp {φ ψ : Pattern Sig} (hφ : IsPredicate.{u, v} φ)
    (hψ : IsPredicate.{u, v} ψ) : IsPredicate.{u, v} (Pattern.imp φ ψ) :=
  fun A => isStructurePredicate_imp (hφ.isStructurePredicate A) (hψ.isStructurePredicate A)

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under $\leftrightarrow$. -/
theorem isPredicate_patIff {φ ψ : Pattern Sig} (hφ : IsPredicate.{u, v} φ)
    (hψ : IsPredicate.{u, v} ψ) : IsPredicate.{u, v} (patIff φ ψ) :=
  fun A => isStructurePredicate_patIff (hφ.isStructurePredicate A) (hψ.isStructurePredicate A)

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under $\exists x$. -/
theorem isPredicate_ex (x : EVar) {φ : Pattern Sig} (hφ : IsPredicate.{u, v} φ) :
    IsPredicate.{u, v} (Pattern.ex x φ) :=
  fun A => isStructurePredicate_ex x (hφ.isStructurePredicate A)

/-- Prop `\ref{predicates-closed}`(ii): predicates are closed under $\forall x$. -/
theorem isPredicate_patForall (x : EVar) {φ : Pattern Sig} (hφ : IsPredicate.{u, v} φ) :
    IsPredicate.{u, v} (patForall x φ) :=
  fun A => isStructurePredicate_patForall x (hφ.isStructurePredicate A)

/-- Non-vacuity check: element variables are not predicates (witnessed by `boolStructure`). -/
theorem not_isPredicate_evar (x : EVar) :
    ¬ IsPredicate.{u, v} (Pattern.evar x : Pattern Sig) := by
  intro h
  obtain ⟨a, b, hne⟩ := boolStructure_nontrivial.{u, v} Sig
  let A : AMLStructure.{u, v} Sig := boolStructure.{u, v} Sig
  let e : Valuation A := ⟨fun _ => a, fun _ => ∅⟩
  have hval := (isPredicate_iff (Pattern.evar x)).mp h A e
  rw [evalp_evar] at hval
  rcases hval with h0 | h1
  · exact (by rw [← h0]; exact Set.mem_singleton _ : a ∈ (∅ : Set A.Carrier))
  · have hb : b ∈ ({e.evarVal x} : Set A.Carrier) := by rw [h1]; trivial
    exact hne (Set.mem_singleton_iff.mp hb).symm

/-- Non-vacuity check: set variables are not predicates (witnessed by `boolStructure`). -/
theorem not_isPredicate_svar (X : SVar) :
    ¬ IsPredicate.{u, v} (Pattern.svar X : Pattern Sig) := by
  intro h
  obtain ⟨a, b, hne⟩ := boolStructure_nontrivial.{u, v} Sig
  let A : AMLStructure.{u, v} Sig := boolStructure.{u, v} Sig
  let e : Valuation A := ⟨fun _ => a, fun _ => {a}⟩
  have hval := (isPredicate_iff (Pattern.svar X)).mp h A e
  rw [evalp_svar] at hval
  rcases hval with h0 | h1
  · exact (by rw [← h0]; exact Set.mem_singleton _ : a ∈ (∅ : Set A.Carrier))
  · have hb : b ∈ ({a} : Set A.Carrier) := by change b ∈ e.svarVal X; rw [h1]; trivial
    exact hne (Set.mem_singleton_iff.mp hb).symm

/-- Per-structure lemma for `\ref{patterns-gsc-lsc-ssc}`: if every pattern in $\Gamma$ is an
$\mathcal{A}$-predicate and local satisfaction implies $\varphi$ in $\mathcal{A}$, then
$\bigcap_{\gamma \in \Gamma} \overline{e}(\gamma) \subseteq \overline{e}(\varphi)$. -/
theorem structurePredicates_strong_of_local {A : AMLStructure.{u, v} Sig}
    {Γ : Set (Pattern Sig)} {φ : Pattern Sig}
    (hΓ : ∀ γ ∈ Γ, IsStructurePredicate A γ)
    (h : ∀ e : Valuation A, SatisfiesSet A e Γ → Satisfies A e φ) (e : Valuation A) :
    (⋂ γ ∈ Γ, evalp A e γ) ⊆ evalp A e φ := by
  by_cases hex : ∃ γ₀ ∈ Γ, evalp A e γ₀ ≠ Set.univ
  · rcases hex with ⟨γ₀, hγ₀, hne⟩
    have h0 := ((hΓ γ₀ hγ₀).eq_empty_or_univ e).resolve_right hne
    intro a ha
    have ha0 : a ∈ evalp A e γ₀ := Set.mem_iInter₂.mp ha γ₀ hγ₀
    rw [h0] at ha0; exact False.elim ha0
  · have hall : ∀ γ ∈ Γ, evalp A e γ = Set.univ := fun γ hγ => by
      by_contra hne; exact hex ⟨γ, hγ, hne⟩
    have hφ := (satisfies_def A e φ).mp (h e ((satisfiesSet_iff A e Γ).mpr hall))
    rw [hφ]; exact Set.subset_univ _

/-- Over a set of predicates $\Gamma$, local semantic consequence coincides with strong semantic
consequence. -/
theorem predicates_localConseqSet_iff_strongConseqSet {Γ : Set (Pattern Sig)}
    (hΓ : ∀ γ ∈ Γ, IsPredicate.{u, v} γ) (φ : Pattern Sig) :
    LocalConseqSet.{u, v} Γ φ ↔ StrongConseqSet.{u, v} Γ φ := by
  refine ⟨fun hl => (strongConseqSet_def Γ φ).mpr fun A e => ?_,
    strongConseqSet_imp_localConseqSet⟩
  exact structurePredicates_strong_of_local (fun γ hγ => (hΓ γ hγ).isStructurePredicate A)
    (fun e' he' => (localConseqSet_def Γ φ).mp hl A e' he') e

/-- Prop `\ref{patterns-gsc-lsc-ssc}`: if $\Gamma$ is a set of closed predicates, then
$\Gamma \models_g \varphi \iff \Gamma \models_l \varphi \iff \Gamma \models_s \varphi$. -/
theorem closed_predicates_conseq_equiv {Γ : Set (Pattern Sig)}
    (hΓ : ∀ γ ∈ Γ, IsClosedPattern γ ∧ IsPredicate.{u, v} γ) (φ : Pattern Sig) :
    (GlobalConseqSet.{u, v} Γ φ ↔ LocalConseqSet.{u, v} Γ φ) ∧
    (LocalConseqSet.{u, v} Γ φ ↔ StrongConseqSet.{u, v} Γ φ) :=
  ⟨(closed_localConseqSet_iff_globalConseqSet (fun γ hγ => (hΓ γ hγ).1) φ).symm,
    predicates_localConseqSet_iff_strongConseqSet (fun γ hγ => (hΓ γ hγ).2) φ⟩

/-- Prop `\ref{predicate-imp-rules-lsc-gsc-Gamma}`(i): if $\sigma$ is a predicate and
$\varphi \models_l \psi$, then $\sigma \to \varphi \models_l \sigma \to \psi$. -/
theorem predicate_imp_localConseq {σ φ ψ : Pattern Sig} (hσ : IsPredicate.{u, v} σ)
    (h : LocalConseq.{u, v} φ ψ) :
    LocalConseq.{u, v} (Pattern.imp σ φ) (Pattern.imp σ ψ) := by
  rw [localConseq_def]; intro A e himp; rw [satisfies_imp_iff] at himp ⊢
  rcases (hσ.isStructurePredicate A).eq_empty_or_univ e with h0 | h1
  · rw [h0]; exact Set.empty_subset _
  · rw [h1, Set.univ_subset_iff] at himp
    have hψ := (satisfies_def A e ψ).mp
      ((localConseq_def φ ψ).mp h A e ((satisfies_def A e φ).mpr himp))
    rw [hψ]; exact Set.subset_univ _

/-- Prop `\ref{predicate-imp-rules-lsc-gsc-Gamma}`(ii): if $\sigma$ is a predicate and
$\varphi \models_l \psi$, then $\sigma \to \varphi \models_g \sigma \to \psi$. -/
theorem predicate_imp_globalConseq {σ φ ψ : Pattern Sig} (hσ : IsPredicate.{u, v} σ)
    (h : LocalConseq.{u, v} φ ψ) :
    GlobalConseq.{u, v} (Pattern.imp σ φ) (Pattern.imp σ ψ) :=
  localConseq_imp_globalConseq (predicate_imp_localConseq hσ h)

/-- Prop `\ref{predicate-imp-rules-lsc-gsc-Gamma}`(iii): if $\sigma$ is a predicate and
$\varphi \models_l \psi$, then $\Gamma \models_l \sigma \to \varphi$ implies
$\Gamma \models_l \sigma \to \psi$. -/
theorem predicate_imp_localConseqSet {Γ : Set (Pattern Sig)} {σ φ ψ : Pattern Sig}
    (hσ : IsPredicate.{u, v} σ) (h : LocalConseq.{u, v} φ ψ)
    (hΓ : LocalConseqSet.{u, v} Γ (Pattern.imp σ φ)) :
    LocalConseqSet.{u, v} Γ (Pattern.imp σ ψ) :=
  (lem_lsc_lleq_Gamma Γ (Pattern.imp σ φ) (Pattern.imp σ ψ)).1
    (predicate_imp_localConseq hσ h) hΓ

/-- Prop `\ref{predicate-imp-rules-lsc-gsc-Gamma}`(iv): if $\sigma$ is a predicate and
$\varphi \models_l \psi$, then $\Gamma \models_g \sigma \to \varphi$ implies
$\Gamma \models_g \sigma \to \psi$. -/
theorem predicate_imp_globalConseqSet {Γ : Set (Pattern Sig)} {σ φ ψ : Pattern Sig}
    (hσ : IsPredicate.{u, v} σ) (h : LocalConseq.{u, v} φ ψ)
    (hΓ : GlobalConseqSet.{u, v} Γ (Pattern.imp σ φ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp σ ψ) :=
  (lem_gsc_gleq_Gamma Γ (Pattern.imp σ φ) (Pattern.imp σ ψ)).1
    (predicate_imp_globalConseq hσ h) hΓ

end Predicates

section ValidityExamples

variable {Sig : Type u}

/-- Reflexivity of valid equivalence: $\models \varphi \leftrightarrow \varphi$
(`\eqref{dnd-reflexive}`). -/
theorem valid_iff_refl (φ : Pattern Sig) : Valid.{u, v} (patIff φ φ) :=
  (tautology_patIff_self φ).valid

/-- Symmetry of valid equivalence: $\models \varphi \leftrightarrow \psi$ iff
$\models \psi \leftrightarrow \varphi$ (`\eqref{dnd-symmetric}`). -/
theorem valid_iff_symm (φ ψ : Pattern Sig) :
    Valid.{u, v} (patIff φ ψ) ↔ Valid.{u, v} (patIff ψ φ) := by
  simp only [valid_def, models_def, satisfies_patIff_iff, eq_comm]

/-- Transitivity of valid equivalence: $\models \varphi \leftrightarrow \psi$ and
$\models \psi \leftrightarrow \chi$ imply $\models \varphi \leftrightarrow \chi$
(`\eqref{dnd-tranzitive}`). -/
theorem valid_iff_trans {φ ψ χ : Pattern Sig}
    (h1 : Valid.{u, v} (patIff φ ψ)) (h2 : Valid.{u, v} (patIff ψ χ)) :
    Valid.{u, v} (patIff φ χ) := by
  simp only [valid_def, models_def, satisfies_patIff_iff] at h1 h2 ⊢
  exact fun A e => (h1 A e).trans (h2 A e)

/-- Transitivity of valid implication: $\models \varphi \to \psi$ and
$\models \psi \to \chi$ imply $\models \varphi \to \chi$ (`\eqref{to-tranzitive}`). -/
theorem valid_imp_trans {φ ψ χ : Pattern Sig}
    (h1 : Valid.{u, v} (Pattern.imp φ ψ)) (h2 : Valid.{u, v} (Pattern.imp ψ χ)) :
    Valid.{u, v} (Pattern.imp φ χ) := by
  simp only [valid_def, models_def, satisfies_imp_iff] at h1 h2 ⊢
  exact fun A e => (h1 A e).trans (h2 A e)

/-- Validity of $\forall x.\,\varphi \to \exists x.\,\varphi$
(`\eqref{forallxvp-imp-existsx-vp}`). -/
theorem valid_patForall_imp_ex (x : EVar) (φ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp (patForall x φ) (Pattern.ex x φ)) := by
  simp only [valid_def, models_def, satisfies_imp_iff, evalp_patForall, evalp_ex]
  intro A e; obtain ⟨a₀⟩ := A.nonempty
  exact (Set.iInter_subset _ a₀).trans
    (Set.subset_iUnion (fun a => evalp A (e.updateE x a) φ) a₀)

/-- Validity of $\forall x.\,\varphi \to \varphi$ (`\eqref{forallxvp-imp-x}`). -/
theorem valid_patForall_imp (x : EVar) (φ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp (patForall x φ) φ) := by
  simp only [valid_def, models_def, satisfies_imp_iff, evalp_patForall]
  intro A e
  have hsub := Set.iInter_subset (fun a => evalp A (e.updateE x a) φ) (e.evarVal x)
  rwa [Valuation.updateE_updateE_self] at hsub

/-- Validity of $\varphi \to \exists x.\,\varphi$ (`\eqref{vp-imp-existsvp}`). -/
theorem valid_imp_ex (x : EVar) (φ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp φ (Pattern.ex x φ)) := by
  simp only [valid_def, models_def, satisfies_imp_iff, evalp_ex]
  intro A e
  have hsub := Set.subset_iUnion (fun a => evalp A (e.updateE x a) φ) (e.evarVal x)
  rwa [Valuation.updateE_updateE_self] at hsub

/-- Validity of $\exists x.\,x$ (`\eqref{existsx-x}`). -/
theorem valid_ex_self (x : EVar) :
    Valid.{u, v} (Pattern.ex x (Pattern.evar x) : Pattern Sig) := by
  simp only [valid_def, models_def, satisfies_ex_iff]
  intro A e
  refine Set.eq_univ_iff_forall.mpr fun a => Set.mem_iUnion.mpr ⟨a, ?_⟩
  rw [evalp_evar, Valuation.updateE_evarVal_self]
  exact Set.mem_singleton a

/-- Validity of $\forall x.\,\varphi$ iff validity of $\varphi$ (`\eqref{forallxvp-vp}`). -/
theorem valid_patForall_iff (x : EVar) (φ : Pattern Sig) :
    Valid.{u, v} (patForall x φ) ↔ Valid.{u, v} φ := by
  simp only [valid_def, models_patForall_iff]

/-- Updating an element variable not free in $\varphi$ leaves `evalp` unchanged. -/
theorem evalp_updateE_of_not_mem {A : AMLStructure.{u, v} Sig} (e : Valuation A)
    {x : EVar} {φ : Pattern Sig} (hx : x ∉ freeEVar φ) (a : A.Carrier) :
    evalp A (e.updateE x a) φ = evalp A e φ := by
  refine evalp_eq_of_eqOn_freeVars (fun y hy => ?_)
    (fun Y _ => Valuation.updateE_svarVal e x a Y)
  exact Valuation.updateE_evarVal_ne e (x := x) (v := y) (fun hyx => hx (hyx ▸ hy)) a

/-- If $x \notin FV(\varphi)$, then $\models \exists x.\,\varphi \leftrightarrow \varphi$
(`\eqref{existsx-equiv-x-FV}`). -/
theorem valid_ex_iff_of_not_mem {x : EVar} {φ : Pattern Sig} (hx : x ∉ freeEVar φ) :
    Valid.{u, v} (patIff (Pattern.ex x φ) φ) := by
  simp only [valid_def, models_def, satisfies_patIff_iff, evalp_ex]
  intro A e; ext b; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨a, ha⟩ => (evalp_updateE_of_not_mem e hx a) ▸ ha, fun hb => ?_⟩
  obtain ⟨a₀⟩ := A.nonempty
  exact ⟨a₀, (evalp_updateE_of_not_mem e hx a₀).symm ▸ hb⟩

/-- If $x \notin FV(\varphi)$, then $\models \forall x.\,\varphi \leftrightarrow \varphi$
(`\eqref{forallx-equiv-x-FV}`). -/
theorem valid_patForall_iff_of_not_mem {x : EVar} {φ : Pattern Sig} (hx : x ∉ freeEVar φ) :
    Valid.{u, v} (patIff (patForall x φ) φ) := by
  simp only [valid_def, models_def, satisfies_patIff_iff, evalp_patForall]
  intro A e; ext b; simp only [Set.mem_iInter]
  refine ⟨fun hb => ?_, fun hb a => (evalp_updateE_of_not_mem e hx a).symm ▸ hb⟩
  obtain ⟨a₀⟩ := A.nonempty
  exact (evalp_updateE_of_not_mem e hx a₀) ▸ hb a₀

/-- Distributivity of $\forall x$ over implication:
$\models \forall x.\,(\varphi \to \psi) \to (\forall x.\,\varphi \to \forall x.\,\psi)$
(`\eqref{forallxvptopsi-to-forallxvptoforallxpsi}`). -/
theorem valid_patForall_imp_distrib (x : EVar) (φ ψ : Pattern Sig) :
    Valid.{u, v}
      (Pattern.imp (patForall x (Pattern.imp φ ψ))
        (Pattern.imp (patForall x φ) (patForall x ψ))) := by
  simp only [valid_def, models_def, satisfies_imp_iff]; intro A e
  calc
    evalp A e (patForall x (Pattern.imp φ ψ))
      = ⋂ a : A.Carrier, ((evalp A (e.updateE x a) φ)ᶜ ∪ evalp A (e.updateE x a) ψ) := by
        rw [evalp_patForall]; congr 1; funext a
        exact evalp_imp_eq_compl_union A (e.updateE x a) φ ψ
    _ ⊆ ⋂ a : A.Carrier,
          ((⋃ b : A.Carrier, (evalp A (e.updateE x b) φ)ᶜ) ∪ evalp A (e.updateE x a) ψ) :=
        Set.iInter_mono fun a => Set.union_subset_union_left _
          (Set.subset_iUnion (fun b => (evalp A (e.updateE x b) φ)ᶜ) a)
    _ = (⋃ b : A.Carrier, (evalp A (e.updateE x b) φ)ᶜ) ∪
          (⋂ a : A.Carrier, evalp A (e.updateE x a) ψ) :=
        (union_iInter_left _ _).symm
    _ = (⋂ b : A.Carrier, evalp A (e.updateE x b) φ)ᶜ ∪
          (⋂ a : A.Carrier, evalp A (e.updateE x a) ψ) := by
        rw [compl_iInter]
    _ = evalp A e (Pattern.imp (patForall x φ) (patForall x ψ)) := by
        rw [evalp_imp_eq_compl_union, evalp_patForall, evalp_patForall]

end ValidityExamples

section ConsequenceRules

variable {Sig : Type u}

private theorem export_import_strongEquiv (φ ψ χ : Pattern Sig) :
    StrongEquiv.{u, v} (Pattern.imp φ (Pattern.imp ψ χ)) (Pattern.imp (patAnd φ ψ) χ) :=
  (strongEquiv_iff_valid_iff _ _).mpr (tautology_export_import φ ψ χ).valid

/-- Modus ponens for strong consequence (`\eqref{ssc-closure-mp}`). -/
theorem strongConseqSet_mp {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hφ : StrongConseqSet.{u, v} Γ φ)
    (himp : StrongConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    StrongConseqSet.{u, v} Γ ψ := by
  rw [strongConseqSet_def]; intro A e
  refine (Set.subset_inter ((strongConseqSet_def Γ φ).mp hφ A e)
    ((strongConseqSet_def Γ (Pattern.imp φ ψ)).mp himp A e)).trans ?_
  rw [evalp_imp_eq_compl_union, inter_union_distrib, Set.inter_compl_self, Set.empty_union]
  exact Set.inter_subset_right

/-- Hypothetical syllogism for strong consequence (`\eqref{ssc-closure-syllogism}`). -/
theorem strongConseqSet_syllogism {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h1 : StrongConseqSet.{u, v} Γ (Pattern.imp φ ψ))
    (h2 : StrongConseqSet.{u, v} Γ (Pattern.imp ψ χ)) :
    StrongConseqSet.{u, v} Γ (Pattern.imp φ χ) := by
  rw [strongConseqSet_def]; intro A e
  refine (Set.subset_inter ((strongConseqSet_def Γ (Pattern.imp φ ψ)).mp h1 A e)
    ((strongConseqSet_def Γ (Pattern.imp ψ χ)).mp h2 A e)).trans ?_
  rw [evalp_imp, evalp_imp, evalp_imp, ← compl_union_eq]
  exact (subset_iff_compl_subset _ _).mp (diff_subset_diff_union_diff _ _ _)

/-- Exportation for strong consequence (`\eqref{ssc-closure-exportation}`). -/
theorem strongConseqSet_export {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h : StrongConseqSet.{u, v} Γ (Pattern.imp (patAnd φ ψ) χ)) :
    StrongConseqSet.{u, v} Γ (Pattern.imp φ (Pattern.imp ψ χ)) :=
  ((lem_ssc_sleqs_Gamma Γ _ _).2.1 (export_import_strongEquiv φ ψ χ)).mpr h

/-- Importation for strong consequence (`\eqref{ssc-closure-importation}`). -/
theorem strongConseqSet_import {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h : StrongConseqSet.{u, v} Γ (Pattern.imp φ (Pattern.imp ψ χ))) :
    StrongConseqSet.{u, v} Γ (Pattern.imp (patAnd φ ψ) χ) :=
  ((lem_ssc_sleqs_Gamma Γ _ _).2.1 (export_import_strongEquiv φ ψ χ)).mp h

/-- Modus ponens for local consequence (`\eqref{lsc-closure-mp}`). -/
theorem localConseqSet_mp {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hφ : LocalConseqSet.{u, v} Γ φ)
    (himp : LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    LocalConseqSet.{u, v} Γ ψ := by
  rw [localConseqSet_def]; intro A e he
  have h1 := (satisfies_def A e φ).mp ((localConseqSet_def Γ φ).mp hφ A e he)
  have h2 := (satisfies_imp_iff φ ψ).mp
    ((localConseqSet_def Γ (Pattern.imp φ ψ)).mp himp A e he)
  rw [h1, Set.univ_subset_iff] at h2
  exact (satisfies_def A e ψ).mpr h2

/-- Hypothetical syllogism for local consequence (`\eqref{lsc-closure-syllogism}`). -/
theorem localConseqSet_syllogism {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h1 : LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ))
    (h2 : LocalConseqSet.{u, v} Γ (Pattern.imp ψ χ)) :
    LocalConseqSet.{u, v} Γ (Pattern.imp φ χ) := by
  rw [localConseqSet_def]; intro A e he
  have s1 := (satisfies_imp_iff φ ψ).mp ((localConseqSet_def Γ _).mp h1 A e he)
  have s2 := (satisfies_imp_iff ψ χ).mp ((localConseqSet_def Γ _).mp h2 A e he)
  exact (satisfies_imp_iff φ χ).mpr (s1.trans s2)

/-- Exportation for local consequence (`\eqref{lsc-closure-exportation}`). -/
theorem localConseqSet_export {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h : LocalConseqSet.{u, v} Γ (Pattern.imp (patAnd φ ψ) χ)) :
    LocalConseqSet.{u, v} Γ (Pattern.imp φ (Pattern.imp ψ χ)) :=
  ((lem_lsc_lleq_Gamma Γ _ _).2.1
    (strongEquiv_imp_localEquiv (export_import_strongEquiv φ ψ χ))).mpr h

/-- Importation for local consequence (`\eqref{lsc-closure-importation}`). -/
theorem localConseqSet_import {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h : LocalConseqSet.{u, v} Γ (Pattern.imp φ (Pattern.imp ψ χ))) :
    LocalConseqSet.{u, v} Γ (Pattern.imp (patAnd φ ψ) χ) :=
  ((lem_lsc_lleq_Gamma Γ _ _).2.1
    (strongEquiv_imp_localEquiv (export_import_strongEquiv φ ψ χ))).mp h

/-- Modus ponens for global consequence (`\eqref{closure-mp-gsc}`). -/
theorem globalConseqSet_mp {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (hφ : GlobalConseqSet.{u, v} Γ φ)
    (himp : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ ψ :=
  (globalConseqSet_def Γ ψ).mpr fun A hA =>
    models_mp ((globalConseqSet_def Γ _).mp himp A hA) ((globalConseqSet_def Γ φ).mp hφ A hA)

/-- Hypothetical syllogism for global consequence (`\eqref{closure-syllogism-gsc}`). -/
theorem globalConseqSet_syllogism {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h1 : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ))
    (h2 : GlobalConseqSet.{u, v} Γ (Pattern.imp ψ χ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp φ χ) := by
  simp only [globalConseqSet_def, models_def, satisfies_imp_iff] at h1 h2 ⊢
  exact fun A hA e => (h1 A hA e).trans (h2 A hA e)

/-- Exportation for global consequence (`\eqref{closure-exportation-gsc}`). -/
theorem globalConseqSet_export {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h : GlobalConseqSet.{u, v} Γ (Pattern.imp (patAnd φ ψ) χ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp φ (Pattern.imp ψ χ)) :=
  ((lem_gsc_gleq_Gamma Γ _ _).2.1
    (localEquiv_imp_globalEquiv (strongEquiv_imp_localEquiv
      (export_import_strongEquiv φ ψ χ)))).mpr h

/-- Importation for global consequence (`\eqref{closure-importation-gsc}`). -/
theorem globalConseqSet_import {Γ : Set (Pattern Sig)} {φ ψ χ : Pattern Sig}
    (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ (Pattern.imp ψ χ))) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp (patAnd φ ψ) χ) :=
  ((lem_gsc_gleq_Gamma Γ _ _).2.1
    (localEquiv_imp_globalEquiv (strongEquiv_imp_localEquiv
      (export_import_strongEquiv φ ψ χ)))).mp h

/-- Left disjunctive expansion for global consequence (`\eqref{closure-expansion-gsc}`). -/
theorem globalConseqSet_expansion_or {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp (patOr χ φ) (patOr χ ψ)) := by
  simp only [globalConseqSet_def, models_def, satisfies_imp_iff, evalp_patOr] at h ⊢
  exact fun A hA e => Set.union_subset_union_right (evalp A e χ) (h A hA e)

/-- Existential elimination for global consequence (`\eqref{closure-exists-quantifier-gsc}`). -/
theorem globalConseqSet_ex_elim {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig} {x : EVar}
    (hx : x ∉ freeEVar ψ) (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp (Pattern.ex x φ) ψ) := by
  simp only [globalConseqSet_def, models_def, satisfies_imp_iff, evalp_ex] at h ⊢
  intro A hA e
  refine Set.iUnion_subset fun a => ?_
  simpa only [evalp_updateE_of_not_mem e hx a] using h A hA (e.updateE x a)

/-- Universal generalization for global consequence (`\eqref{closure-gen}`). -/
theorem globalConseqSet_gen {Γ : Set (Pattern Sig)} {φ : Pattern Sig} (x : EVar)
    (h : GlobalConseqSet.{u, v} Γ φ) :
    GlobalConseqSet.{u, v} Γ (patForall x φ) :=
  (globalConseqSet_def Γ _).mpr fun A hA =>
    (models_patForall_iff x φ).mpr ((globalConseqSet_def Γ φ).mp h A hA)

end ConsequenceRules

end Papers.arxiv_2506_10088
