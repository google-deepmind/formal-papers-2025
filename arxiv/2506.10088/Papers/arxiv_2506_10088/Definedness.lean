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
public import Papers.arxiv_2506_10088.PredicatesAndRules

import Mathlib.Data.Set.Insert
import Papers.arxiv_2506_10088.SetTheoryAndFixpoints

/-!
# AML Definedness, Totality, Equality, and Membership

This module formalizes Section 6 ("Adding definedness, equality, totality, membership") of
Laurenţiu Leuştean, *Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard
Lean axioms.

## Main declarations

- Derived connectives parameterized by `(defSymb : Sig)`: `patDefined`, `patTotal`, `patEq`,
  `patMem`, with definitional `_def` lemmas.
- Definedness structures and semantics: `IsDefStructure`, `defBoolStructure`,
  `exists_nontrivial_defStructure`, `DefModels`, `DefValid`, `IsDefPredicate`.
- Basic definedness structure properties:
  `defStructure_univ_appSet_singleton`, `defStructure_const_appSet_nonempty`.
- Evaluation and predicatehood: `evalp_patDefined_eq_empty`, `evalp_patDefined_eq_univ`,
  `evalp_patDefined_ite`, `evalp_patTotal_eq_univ`, `evalp_patTotal_eq_empty`,
  `evalp_patTotal_ite`, `evalp_patEq_ite`, `evalp_patMem_ite`, `isStructurePredicate_patDefined`,
  `isStructurePredicate_patTotal`, `isStructurePredicate_patEq`, `isDefPredicate_patDefined`,
  `isDefPredicate_patTotal`, `isDefPredicate_patEq`.
- Validity theorems over definedness structures: `defValid_patDefined_evar`,
  `defValid_imp_patDefined`, `defValid_patTotal_imp`, `defValid_ex_patEq`,
  `defValid_ex_patEq_of_ne`, `defValid_patDefined_appl_left`, `defValid_patDefined_appl_right`,
  `defValid_patDefined_patBot_iff`, and `defValid_not_mem_or_not_mem_neg`.

## Source correspondence

- `AML-semantics-def-equal-tot.tex` (`\label{basic-prop-AMLsigdef}`,
  `\eqref{ceil-x-valid}`, `\eqref{ax-vp-to-defvp-new-system}`, `\eqref{totvp-to-vp}`,
  `\eqref{exists-x-x=y-new-system}`, `\eqref{ax-propagation-def-1-new-system}`,
  `\eqref{ax-propagation-def-2-new-system}`, `\eqref{ax-bot-dnd-ceilbot-new-system}`, and
  `\eqref{singleton-simple-valid}`).
- `defValid_ex_patEq` generalizes `\eqref{exists-x-x=y-new-system}` from distinct `x ≠ y` to all
  `x y : EVar`, and `defValid_ex_patEq_of_ne` states the literal distinct-variable form.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section DefinednessConnectives

variable {Sig : Type u}

/-- Definedness pattern $\lceil \varphi \rceil := \mathrm{DEF} \cdot \varphi$
(`AML-semantics-def-equal-tot.tex`). -/
def patDefined (defSymb : Sig) (φ : Pattern Sig) : Pattern Sig :=
  Pattern.appl (Pattern.const defSymb) φ

/-- Definitional unfolding of `patDefined`. -/
theorem patDefined_def (defSymb : Sig) (φ : Pattern Sig) :
    patDefined defSymb φ = Pattern.appl (Pattern.const defSymb) φ := by
  rw [patDefined]

/-- Totality pattern $\lfloor \varphi \rfloor := \neg \lceil \neg \varphi \rceil$
(`AML-semantics-def-equal-tot.tex`). -/
def patTotal (defSymb : Sig) (φ : Pattern Sig) : Pattern Sig :=
  patNeg (patDefined defSymb (patNeg φ))

/-- Definitional unfolding of `patTotal`. -/
theorem patTotal_def (defSymb : Sig) (φ : Pattern Sig) :
    patTotal defSymb φ = patNeg (patDefined defSymb (patNeg φ)) := by
  rw [patTotal]

/-- Equality pattern $\varphi = \psi := \lfloor \varphi \leftrightarrow \psi \rfloor$
(`AML-semantics-def-equal-tot.tex`). -/
def patEq (defSymb : Sig) (φ ψ : Pattern Sig) : Pattern Sig :=
  patTotal defSymb (patIff φ ψ)

/-- Definitional unfolding of `patEq`. -/
theorem patEq_def (defSymb : Sig) (φ ψ : Pattern Sig) :
    patEq defSymb φ ψ = patTotal defSymb (patIff φ ψ) := by
  rw [patEq]

/-- Membership pattern $x \in \varphi := \lceil x \wedge \varphi \rceil$
(`AML-semantics-def-equal-tot.tex`). -/
def patMem (defSymb : Sig) (x : EVar) (φ : Pattern Sig) : Pattern Sig :=
  patDefined defSymb (patAnd (Pattern.evar x) φ)

/-- Definitional unfolding of `patMem`. -/
theorem patMem_def (defSymb : Sig) (x : EVar) (φ : Pattern Sig) :
    patMem defSymb x φ = patDefined defSymb (patAnd (Pattern.evar x) φ) := by
  rw [patMem]

end DefinednessConnectives

section DefinednessStructures

variable {Sig : Type u}

/-- A $\tau_{\mathrm{DEF}}$-structure is a $\tau$-structure satisfying
$\mathrm{DEF}^{\mathcal{A}} \star \{a\} = A$ for all $a \in A$
(`AML-semantics-def-equal-tot.tex`). -/
def IsDefStructure (defSymb : Sig) (A : AMLStructure.{u, v} Sig) : Prop :=
  ∀ a : A.Carrier, A.extApp (A.constInterp defSymb) {a} = Set.univ

/-- Definitional unfolding of `IsDefStructure`. -/
theorem isDefStructure_def (defSymb : Sig) (A : AMLStructure.{u, v} Sig) :
    IsDefStructure defSymb A ↔
      ∀ a : A.Carrier, A.extApp (A.constInterp defSymb) {a} = Set.univ := by
  rw [IsDefStructure]

/-- Characterization of `IsDefStructure`. -/
@[simp]
theorem isDefStructure_iff (defSymb : Sig) (A : AMLStructure.{u, v} Sig) :
    IsDefStructure defSymb A ↔
      ∀ a : A.Carrier, A.extApp (A.constInterp defSymb) {a} = Set.univ := by
  rw [IsDefStructure]

/-- Concrete two-element $\tau_{\mathrm{DEF}}$-structure on `ULift.{v} Bool` witnessing
non-vacuity across arbitrary signatures and carrier universes. -/
def defBoolStructure (Sig : Type u) : AMLStructure.{u, v} Sig where
  Carrier := ULift.{v} Bool
  nonempty := ⟨⟨false⟩⟩
  app b _ := if b.down then Set.univ else ∅
  constInterp _ := {⟨true⟩}

/-- `defBoolStructure.{u, v} Sig` has a `Nontrivial` carrier. -/
theorem defBoolStructure_nontrivial (Sig : Type u) :
    Nontrivial (defBoolStructure.{u, v} Sig).Carrier :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h => Bool.false_ne_true (congrArg ULift.down h)⟩⟩

/-- Every constant symbol satisfies the definedness axiom in `defBoolStructure.{u, v} Sig`. -/
theorem defBoolStructure_isDefStructure (defSymb : Sig) :
    IsDefStructure defSymb (defBoolStructure.{u, v} Sig) := by
  rw [isDefStructure_def]
  intro a
  refine Set.eq_univ_iff_forall.mpr fun x => ?_
  rw [AMLStructure.mem_extApp_iff]
  have hmem : (⟨true⟩ : (defBoolStructure.{u, v} Sig).Carrier) ∈
      (defBoolStructure.{u, v} Sig).constInterp defSymb := by
    change (⟨true⟩ : ULift.{v} Bool) ∈ ({⟨true⟩} : Set (ULift.{v} Bool))
    exact Set.mem_singleton _
  have happ : x ∈ (defBoolStructure.{u, v} Sig).app ⟨true⟩ a := by
    change x ∈ (if (⟨true⟩ : ULift.{v} Bool).down then Set.univ else ∅)
    exact Set.mem_univ x
  exact ⟨⟨true⟩, hmem, a, Set.mem_singleton a, happ⟩

/-- Non-vacuity witness: there exists a nontrivial $\tau_{\mathrm{DEF}}$-structure over `Unit`
with carrier in `Type v`. -/
theorem exists_nontrivial_defStructure :
    ∃ A : AMLStructure.{0, v} Unit, Nontrivial A.Carrier ∧ IsDefStructure () A :=
  ⟨defBoolStructure.{0, v} Unit, defBoolStructure_nontrivial.{0, v} Unit,
    defBoolStructure_isDefStructure.{0, v} ()⟩

/-- A $\tau_{\mathrm{DEF}}$-model of $\varphi$: $\mathcal{A}$ is a
$\tau_{\mathrm{DEF}}$-structure and $\mathcal{A} \models \varphi$. -/
def DefModels (defSymb : Sig) (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) : Prop :=
  IsDefStructure defSymb A ∧ Models A φ

/-- Definitional unfolding of `DefModels`. -/
theorem defModels_def (defSymb : Sig) (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) :
    DefModels defSymb A φ ↔ IsDefStructure defSymb A ∧ Models A φ := by
  rw [DefModels]

/-- Characterization of `DefModels`. -/
@[simp]
theorem defModels_iff (defSymb : Sig) (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) :
    DefModels defSymb A φ ↔ IsDefStructure defSymb A ∧ Models A φ := by
  rw [DefModels]

/-- Validity over $\tau_{\mathrm{DEF}}$-structures in universe `v`:
$\models_{\tau_{\mathrm{DEF}}} \varphi$ (`AML-semantics-def-equal-tot.tex`). -/
def DefValid (defSymb : Sig) (φ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, IsDefStructure defSymb A → Models A φ

/-- Definitional unfolding of `DefValid`. -/
theorem defValid_def (defSymb : Sig) (φ : Pattern Sig) :
    DefValid.{u, v} defSymb φ ↔
      ∀ A : AMLStructure.{u, v} Sig, IsDefStructure defSymb A → Models A φ := by
  rw [DefValid]

/-- Valuation-level characterization of `DefValid`. -/
@[simp]
theorem defValid_iff (defSymb : Sig) (φ : Pattern Sig) :
    DefValid.{u, v} defSymb φ ↔
      ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
        IsDefStructure defSymb A → evalp A e φ = Set.univ := by
  simp only [DefValid, models_iff]
  exact ⟨fun h A e hA => h A hA e, fun h A hA e => h A e hA⟩

/-- Every generally valid pattern is valid over $\tau_{\mathrm{DEF}}$-structures. -/
theorem Valid.defValid {defSymb : Sig} {φ : Pattern Sig} (h : Valid.{u, v} φ) :
    DefValid.{u, v} defSymb φ := by
  rw [defValid_def]
  intro A _
  exact (valid_def φ).mp h A

/-- Non-vacuity check: `patBot` is not valid over $\tau_{\mathrm{DEF}}$-structures. -/
theorem not_defValid_patBot (defSymb : Sig) :
    ¬ DefValid.{u, v} defSymb (patBot : Pattern Sig) := by
  intro h
  exact not_models_patBot
    ((defValid_def defSymb patBot).mp h (defBoolStructure.{u, v} Sig)
      (defBoolStructure_isDefStructure defSymb))

/-- Non-vacuity check: element variables are not valid over $\tau_{\mathrm{DEF}}$-structures. -/
theorem not_defValid_evar (defSymb : Sig) (x : EVar) :
    ¬ DefValid.{u, v} defSymb (Pattern.evar x : Pattern Sig) := by
  intro h
  have hsub := (models_evar_iff_subsingleton x).mp
    ((defValid_def defSymb (Pattern.evar x)).mp h (defBoolStructure.{u, v} Sig)
      (defBoolStructure_isDefStructure defSymb))
  obtain ⟨a, b, hne⟩ := defBoolStructure_nontrivial.{u, v} Sig
  exact hne (@Subsingleton.elim _ hsub a b)

/-- A $\tau_{\mathrm{DEF}}$-predicate pattern in universe `v`: a pattern $\varphi$ that is an
$\mathcal{A}$-predicate in every $\tau_{\mathrm{DEF}}$-structure $\mathcal{A}$
(`AML-semantics-def-equal-tot.tex`). -/
def IsDefPredicate (defSymb : Sig) (φ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, IsDefStructure defSymb A → IsStructurePredicate A φ

/-- Definitional unfolding of `IsDefPredicate`. -/
theorem isDefPredicate_def (defSymb : Sig) (φ : Pattern Sig) :
    IsDefPredicate.{u, v} defSymb φ ↔
      ∀ A : AMLStructure.{u, v} Sig, IsDefStructure defSymb A → IsStructurePredicate A φ := by
  rw [IsDefPredicate]

/-- Valuation-level characterization of `IsDefPredicate`. -/
@[simp]
theorem isDefPredicate_iff (defSymb : Sig) (φ : Pattern Sig) :
    IsDefPredicate.{u, v} defSymb φ ↔
      ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
        IsDefStructure defSymb A → evalp A e φ = ∅ ∨ evalp A e φ = Set.univ := by
  simp only [IsDefPredicate, isStructurePredicate_iff]
  exact ⟨fun h A e hA => h A hA e, fun h A hA e => h A e hA⟩

/-- Lemma `\ref{basic-prop-AMLsigdef}`(1): in a $\tau_{\mathrm{DEF}}$-structure $\mathcal{A}$,
$A \star \{a\} = A$ for every $a \in A$. -/
theorem defStructure_univ_appSet_singleton {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (a : A.Carrier) :
    A.extApp Set.univ {a} = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc
    Set.univ = A.extApp (A.constInterp defSymb) {a} :=
      ((isDefStructure_def defSymb A).mp hA a).symm
    _ ⊆ A.extApp Set.univ {a} := by
      rw [AMLStructure.extApp_def, AMLStructure.extApp_def]
      exact appSet_mono_left (Set.subset_univ _)

/-- Lemma `\ref{basic-prop-AMLsigdef}`(2): in a $\tau_{\mathrm{DEF}}$-structure $\mathcal{A}$,
$\mathrm{DEF}^{\mathcal{A}} \star B = A$ for every nonempty $B \subseteq A$. -/
theorem defStructure_const_appSet_nonempty {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) {B : Set A.Carrier} (hB : B.Nonempty) :
    A.extApp (A.constInterp defSymb) B = Set.univ := by
  obtain ⟨a, ha⟩ := hB
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc
    Set.univ = A.extApp (A.constInterp defSymb) {a} :=
      ((isDefStructure_def defSymb A).mp hA a).symm
    _ ⊆ A.extApp (A.constInterp defSymb) B := by
      rw [AMLStructure.extApp_def, AMLStructure.extApp_def]
      exact appSet_mono_right (Set.singleton_subset_iff.mpr ha)

end DefinednessStructures

section DefinednessEvaluation

variable {Sig : Type u}

/-- Proposition `\ref{evalp-ceil-floor-vp}` (`\eqref{evalp-ceil-vp}`, empty case):
if $\overline{e}(\varphi) = \emptyset$, then $\overline{e}(\lceil\varphi\rceil) = \emptyset$. -/
theorem evalp_patDefined_eq_empty {A : AMLStructure.{u, v} Sig} (defSymb : Sig)
    (e : Valuation A) {φ : Pattern Sig} (hφ : evalp A e φ = ∅) :
    evalp A e (patDefined defSymb φ) = ∅ := by
  rw [patDefined_def, evalp_appl, evalp_const, hφ, AMLStructure.extApp_empty_right]

/-- Proposition `\ref{evalp-ceil-floor-vp}` (`\eqref{evalp-ceil-vp}`, nonempty case):
if $\overline{e}(\varphi) \neq \emptyset$, then $\overline{e}(\lceil\varphi\rceil) = A$. -/
theorem evalp_patDefined_eq_univ {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) {φ : Pattern Sig}
    (hφ : evalp A e φ ≠ ∅) :
    evalp A e (patDefined defSymb φ) = Set.univ := by
  rw [patDefined_def, evalp_appl, evalp_const]
  exact defStructure_const_appSet_nonempty hA (Set.nonempty_iff_ne_empty.mpr hφ)

/-- Proposition `\ref{evalp-ceil-floor-vp}` (`\eqref{evalp-ceil-vp}`): piecewise evaluation of
$\lceil\varphi\rceil$. -/
theorem evalp_patDefined_ite {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (φ : Pattern Sig)
    [Decidable (evalp A e φ = ∅)] :
    evalp A e (patDefined defSymb φ) = if evalp A e φ = ∅ then ∅ else Set.univ := by
  split_ifs with h
  · exact evalp_patDefined_eq_empty defSymb e h
  · exact evalp_patDefined_eq_univ hA e h

/-- Proposition `\ref{evalp-ceil-floor-vp}` (`\eqref{evalp-floor-vp}`, full case):
if $\overline{e}(\varphi) = A$, then $\overline{e}(\lfloor\varphi\rfloor) = A$. -/
theorem evalp_patTotal_eq_univ {A : AMLStructure.{u, v} Sig} (defSymb : Sig)
    (e : Valuation A) {φ : Pattern Sig} (hφ : evalp A e φ = Set.univ) :
    evalp A e (patTotal defSymb φ) = Set.univ := by
  rw [patTotal_def, evalp_patNeg,
    evalp_patDefined_eq_empty defSymb e (by rw [evalp_patNeg, hφ, Set.compl_univ]),
    Set.compl_empty]

/-- Proposition `\ref{evalp-ceil-floor-vp}` (`\eqref{evalp-floor-vp}`, proper case):
if $\overline{e}(\varphi) \neq A$, then $\overline{e}(\lfloor\varphi\rfloor) = \emptyset$. -/
theorem evalp_patTotal_eq_empty {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) {φ : Pattern Sig}
    (hφ : evalp A e φ ≠ Set.univ) :
    evalp A e (patTotal defSymb φ) = ∅ := by
  have hneg : evalp A e (patNeg φ) ≠ ∅ := by
    rw [evalp_patNeg, ne_eq, compl_eq_empty_iff]
    exact hφ
  rw [patTotal_def, evalp_patNeg, evalp_patDefined_eq_univ hA e hneg, Set.compl_univ]

/-- Proposition `\ref{evalp-ceil-floor-vp}` (`\eqref{evalp-floor-vp}`): piecewise evaluation of
$\lfloor\varphi\rfloor$. -/
theorem evalp_patTotal_ite {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (φ : Pattern Sig)
    [Decidable (evalp A e φ = Set.univ)] :
    evalp A e (patTotal defSymb φ) = if evalp A e φ = Set.univ then Set.univ else ∅ := by
  split_ifs with h
  · exact evalp_patTotal_eq_univ defSymb e h
  · exact evalp_patTotal_eq_empty hA e h

/-- If $\overline{e}(\varphi) = \overline{e}(\psi)$, then
$\overline{e}(\varphi = \psi) = A$. -/
theorem evalp_patEq_eq_univ {A : AMLStructure.{u, v} Sig} (defSymb : Sig) (e : Valuation A)
    {φ ψ : Pattern Sig} (h : evalp A e φ = evalp A e ψ) :
    evalp A e (patEq defSymb φ ψ) = Set.univ := by
  rw [patEq_def]
  exact evalp_patTotal_eq_univ defSymb e
    ((satisfies_def A e (patIff φ ψ)).mp ((satisfies_patIff_iff φ ψ).mpr h))

/-- If $\overline{e}(\varphi) \neq \overline{e}(\psi)$, then
$\overline{e}(\varphi = \psi) = \emptyset$. -/
theorem evalp_patEq_eq_empty {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) {φ ψ : Pattern Sig}
    (h : evalp A e φ ≠ evalp A e ψ) :
    evalp A e (patEq defSymb φ ψ) = ∅ := by
  rw [patEq_def]
  apply evalp_patTotal_eq_empty hA e
  rw [evalp_patIff, ne_eq, compl_eq_univ_iff, symmDiff_eq_empty_iff]
  exact h

/-- Piecewise evaluation of equality $\varphi = \psi$. -/
theorem evalp_patEq_ite {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (φ ψ : Pattern Sig)
    [Decidable (evalp A e φ = evalp A e ψ)] :
    evalp A e (patEq defSymb φ ψ) =
      if evalp A e φ = evalp A e ψ then Set.univ else ∅ := by
  split_ifs with h
  · exact evalp_patEq_eq_univ defSymb e h
  · exact evalp_patEq_eq_empty hA e h

/-- If $e(x) \in \overline{e}(\varphi)$, then $\overline{e}(x \in \varphi) = A$. -/
theorem evalp_patMem_eq_univ {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) {x : EVar} {φ : Pattern Sig}
    (hx : e.evarVal x ∈ evalp A e φ) :
    evalp A e (patMem defSymb x φ) = Set.univ := by
  rw [patMem_def]
  apply evalp_patDefined_eq_univ hA e
  rw [evalp_patAnd, evalp_evar, ne_eq, Set.singleton_inter_eq_empty, not_not]
  exact hx

/-- If $e(x) \notin \overline{e}(\varphi)$, then $\overline{e}(x \in \varphi) = \emptyset$. -/
theorem evalp_patMem_eq_empty {A : AMLStructure.{u, v} Sig} (defSymb : Sig) (e : Valuation A)
    {x : EVar} {φ : Pattern Sig} (hx : e.evarVal x ∉ evalp A e φ) :
    evalp A e (patMem defSymb x φ) = ∅ := by
  rw [patMem_def]
  apply evalp_patDefined_eq_empty
  rw [evalp_patAnd, evalp_evar, Set.singleton_inter_eq_empty]
  exact hx

/-- Piecewise evaluation of membership $x \in \varphi$. -/
theorem evalp_patMem_ite {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (x : EVar) (φ : Pattern Sig)
    [Decidable (e.evarVal x ∈ evalp A e φ)] :
    evalp A e (patMem defSymb x φ) =
      if e.evarVal x ∈ evalp A e φ then Set.univ else ∅ := by
  split_ifs with h
  · exact evalp_patMem_eq_univ hA e h
  · exact evalp_patMem_eq_empty defSymb e h

/-- Satisfaction characterization of $\lceil\varphi\rceil$ in a
$\tau_{\mathrm{DEF}}$-structure. -/
theorem satisfies_patDefined_iff {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (φ : Pattern Sig) :
    Satisfies A e (patDefined defSymb φ) ↔ (evalp A e φ).Nonempty := by
  classical
  rw [satisfies_def, evalp_patDefined_ite hA e φ, Set.nonempty_iff_ne_empty]
  split_ifs with h
  · refine ⟨fun h0 => ?_, fun hn => absurd h hn⟩
    exfalso
    obtain ⟨a⟩ := A.nonempty
    have ha : a ∈ (∅ : Set A.Carrier) := by rw [h0]; trivial
    exact ha
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- Satisfaction characterization of $\lfloor\varphi\rfloor$ in a
$\tau_{\mathrm{DEF}}$-structure. -/
theorem satisfies_patTotal_iff {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (φ : Pattern Sig) :
    Satisfies A e (patTotal defSymb φ) ↔ Satisfies A e φ := by
  classical
  rw [satisfies_def, satisfies_def, evalp_patTotal_ite hA e φ]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · refine ⟨fun h0 => ?_, fun h1 => absurd h1 h⟩
    exfalso
    obtain ⟨a⟩ := A.nonempty
    have ha : a ∈ (∅ : Set A.Carrier) := by rw [h0]; trivial
    exact ha

/-- Satisfaction characterization of $\varphi = \psi$ in a $\tau_{\mathrm{DEF}}$-structure. -/
theorem satisfies_patEq_iff {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (φ ψ : Pattern Sig) :
    Satisfies A e (patEq defSymb φ ψ) ↔ evalp A e φ = evalp A e ψ := by
  rw [patEq_def, satisfies_patTotal_iff hA e (patIff φ ψ), satisfies_patIff_iff]

/-- Satisfaction characterization of $x \in \varphi$ in a $\tau_{\mathrm{DEF}}$-structure. -/
theorem satisfies_patMem_iff {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (e : Valuation A) (x : EVar) (φ : Pattern Sig) :
    Satisfies A e (patMem defSymb x φ) ↔ e.evarVal x ∈ evalp A e φ := by
  rw [patMem_def, satisfies_patDefined_iff hA e (patAnd (Pattern.evar x) φ),
    evalp_patAnd, evalp_evar]
  exact ⟨fun ⟨a, ha, hφ⟩ => by rwa [Set.mem_singleton_iff.mp ha] at hφ,
    fun hx => ⟨e.evarVal x, Set.mem_singleton _, hx⟩⟩

/-- Proposition `\ref{def-tot-vp-predicate}` (definedness): in a
$\tau_{\mathrm{DEF}}$-structure $\mathcal{A}$, $\lceil\varphi\rceil$ is an
$\mathcal{A}$-predicate. -/
theorem isStructurePredicate_patDefined {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (φ : Pattern Sig) :
    IsStructurePredicate A (patDefined defSymb φ) := by
  classical
  rw [isStructurePredicate_iff]
  intro e
  rw [evalp_patDefined_ite hA e φ]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Proposition `\ref{def-tot-vp-predicate}` (totality): in a
$\tau_{\mathrm{DEF}}$-structure $\mathcal{A}$, $\lfloor\varphi\rfloor$ is an
$\mathcal{A}$-predicate. -/
theorem isStructurePredicate_patTotal {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (φ : Pattern Sig) :
    IsStructurePredicate A (patTotal defSymb φ) := by
  rw [patTotal_def]
  exact isStructurePredicate_patNeg (isStructurePredicate_patDefined hA (patNeg φ))

/-- Proposition `\ref{eqdef-predicate}`: in a $\tau_{\mathrm{DEF}}$-structure $\mathcal{A}$,
$\varphi = \psi$ is an $\mathcal{A}$-predicate. -/
theorem isStructurePredicate_patEq {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (φ ψ : Pattern Sig) :
    IsStructurePredicate A (patEq defSymb φ ψ) := by
  rw [patEq_def]
  exact isStructurePredicate_patTotal hA (patIff φ ψ)

/-- In a $\tau_{\mathrm{DEF}}$-structure $\mathcal{A}$, $x \in \varphi$ is an
$\mathcal{A}$-predicate. -/
theorem isStructurePredicate_patMem {A : AMLStructure.{u, v} Sig} {defSymb : Sig}
    (hA : IsDefStructure defSymb A) (x : EVar) (φ : Pattern Sig) :
    IsStructurePredicate A (patMem defSymb x φ) := by
  rw [patMem_def]
  exact isStructurePredicate_patDefined hA (patAnd (Pattern.evar x) φ)

/-- Proposition `\ref{def-tot-vp-predicate}` (definedness): $\lceil\varphi\rceil$ is a
$\tau_{\mathrm{DEF}}$-predicate pattern. -/
theorem isDefPredicate_patDefined (defSymb : Sig) (φ : Pattern Sig) :
    IsDefPredicate.{u, v} defSymb (patDefined defSymb φ) := fun _ hA =>
  isStructurePredicate_patDefined hA φ

/-- Proposition `\ref{def-tot-vp-predicate}` (totality): $\lfloor\varphi\rfloor$ is a
$\tau_{\mathrm{DEF}}$-predicate pattern. -/
theorem isDefPredicate_patTotal (defSymb : Sig) (φ : Pattern Sig) :
    IsDefPredicate.{u, v} defSymb (patTotal defSymb φ) := fun _ hA =>
  isStructurePredicate_patTotal hA φ

/-- Proposition `\ref{eqdef-predicate}`: $\varphi = \psi$ is a
$\tau_{\mathrm{DEF}}$-predicate pattern. -/
theorem isDefPredicate_patEq (defSymb : Sig) (φ ψ : Pattern Sig) :
    IsDefPredicate.{u, v} defSymb (patEq defSymb φ ψ) := fun _ hA =>
  isStructurePredicate_patEq hA φ ψ

/-- $x \in \varphi$ is a $\tau_{\mathrm{DEF}}$-predicate pattern. -/
theorem isDefPredicate_patMem (defSymb : Sig) (x : EVar) (φ : Pattern Sig) :
    IsDefPredicate.{u, v} defSymb (patMem defSymb x φ) := fun _ hA =>
  isStructurePredicate_patMem hA x φ

end DefinednessEvaluation

section DefinednessValidities

variable {Sig : Type u}

/-- `\eqref{ceil-x-valid}`: for every element variable $x$, $\models_{\tau_{\mathrm{DEF}}}
\lceil x \rceil$. -/
theorem defValid_patDefined_evar (defSymb : Sig) (x : EVar) :
    DefValid.{u, v} defSymb (patDefined defSymb (Pattern.evar x)) := by
  rw [defValid_iff]
  intro A e hA
  exact evalp_patDefined_eq_univ hA e (by rw [evalp_evar]; exact Set.singleton_ne_empty _)

/-- `\eqref{ax-vp-to-defvp-new-system}`: for every pattern $\varphi$,
$\models_{\tau_{\mathrm{DEF}}} \varphi \to \lceil\varphi\rceil$. -/
theorem defValid_imp_patDefined (defSymb : Sig) (φ : Pattern Sig) :
    DefValid.{u, v} defSymb (Pattern.imp φ (patDefined defSymb φ)) := by
  classical
  rw [defValid_def]
  intro A hA
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_patDefined_ite hA e φ]
  split_ifs with h
  · rw [h]
  · exact Set.subset_univ _

/-- `\eqref{totvp-to-vp}`: for every pattern $\varphi$,
$\models_{\tau_{\mathrm{DEF}}} \lfloor\varphi\rfloor \to \varphi$. -/
theorem defValid_patTotal_imp (defSymb : Sig) (φ : Pattern Sig) :
    DefValid.{u, v} defSymb (Pattern.imp (patTotal defSymb φ) φ) := by
  classical
  rw [defValid_def]
  intro A hA
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_patTotal_ite hA e φ]
  split_ifs with h
  · rw [h]
  · exact Set.empty_subset _

/-- `\eqref{exists-x-x=y-new-system}`: for all element variables $x, y$,
$\models_{\tau_{\mathrm{DEF}}} \exists x.\,(x = y)$ (generalizing the distinctness assumption
`x ≠ y` in `AML-semantics-def-equal-tot.tex`). -/
theorem defValid_ex_patEq (defSymb : Sig) (x y : EVar) :
    DefValid.{u, v} defSymb (Pattern.ex x (patEq defSymb (Pattern.evar x) (Pattern.evar y))) := by
  rw [defValid_def]
  intro A _
  rw [models_def]
  intro e
  refine satisfies_ex_of_exists ⟨e.evarVal y, ?_⟩
  rw [satisfies_def]
  apply evalp_patEq_eq_univ
  rw [evalp_evar, evalp_evar, Valuation.updateE_evarVal_self]
  by_cases hxy : y = x
  · subst hxy; rw [Valuation.updateE_evarVal_self]
  · rw [Valuation.updateE_evarVal_ne _ hxy]

/-- `\eqref{exists-x-x=y-new-system}` (literal distinct-variable statement): for distinct
element variables $x \neq y$, $\models_{\tau_{\mathrm{DEF}}} \exists x.\,(x = y)$. -/
theorem defValid_ex_patEq_of_ne (defSymb : Sig) {x y : EVar} (hxy : x ≠ y) :
    DefValid.{u, v} defSymb (Pattern.ex x (patEq defSymb (Pattern.evar x) (Pattern.evar y))) := by
  rw [defValid_def]
  intro A _
  rw [models_def]
  intro e
  refine satisfies_ex_of_exists ⟨e.evarVal y, ?_⟩
  rw [satisfies_def]
  apply evalp_patEq_eq_univ
  rw [evalp_evar, evalp_evar, Valuation.updateE_evarVal_self,
    Valuation.updateE_evarVal_ne _ hxy.symm]

/-- `\eqref{ax-propagation-def-1-new-system}`: for all patterns $\varphi, \psi$,
$\models_{\tau_{\mathrm{DEF}}} (\lceil\varphi\rceil \cdot \psi) \to \lceil\varphi\rceil$. -/
theorem defValid_patDefined_appl_left (defSymb : Sig) (φ ψ : Pattern Sig) :
    DefValid.{u, v} defSymb
      (Pattern.imp (Pattern.appl (patDefined defSymb φ) ψ) (patDefined defSymb φ)) := by
  rw [defValid_def]
  intro A hA
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_appl]
  by_cases h : evalp A e φ = ∅
  · rw [evalp_patDefined_eq_empty defSymb e h, AMLStructure.extApp_empty_left]
  · rw [evalp_patDefined_eq_univ hA e h]; exact Set.subset_univ _

/-- `\eqref{ax-propagation-def-2-new-system}`: for all patterns $\varphi, \psi$,
$\models_{\tau_{\mathrm{DEF}}} (\psi \cdot \lceil\varphi\rceil) \to \lceil\varphi\rceil$. -/
theorem defValid_patDefined_appl_right (defSymb : Sig) (φ ψ : Pattern Sig) :
    DefValid.{u, v} defSymb
      (Pattern.imp (Pattern.appl ψ (patDefined defSymb φ)) (patDefined defSymb φ)) := by
  rw [defValid_def]
  intro A hA
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_appl]
  by_cases h : evalp A e φ = ∅
  · rw [evalp_patDefined_eq_empty defSymb e h, AMLStructure.extApp_empty_right]
  · rw [evalp_patDefined_eq_univ hA e h]; exact Set.subset_univ _

/-- `\eqref{ax-bot-dnd-ceilbot-new-system}`:
$\models_{\tau_{\mathrm{DEF}}} \lceil\bot\rceil \leftrightarrow \bot$. -/
theorem defValid_patDefined_patBot_iff (defSymb : Sig) :
    DefValid.{u, v} defSymb (patIff (patDefined defSymb patBot) patBot) := by
  rw [defValid_def]
  intro A _
  rw [models_def]
  intro e
  rw [satisfies_patIff_iff, evalp_patDefined_eq_empty defSymb e (evalp_patBot A e), evalp_patBot]

/-- `\eqref{singleton-simple-valid}`: for every pattern $\varphi$ and element variable $x$,
$\models_{\tau_{\mathrm{DEF}}} \neg(x \in \varphi) \vee \neg(x \in \neg\varphi)$. -/
theorem defValid_not_mem_or_not_mem_neg (defSymb : Sig) (x : EVar) (φ : Pattern Sig) :
    DefValid.{u, v} defSymb
      (patOr (patNeg (patMem defSymb x φ)) (patNeg (patMem defSymb x (patNeg φ)))) := by
  rw [defValid_def]
  intro A _
  rw [models_def]
  intro e
  rw [satisfies_def, evalp_patOr, evalp_patNeg, evalp_patNeg, ← compl_inter_eq, compl_eq_univ_iff]
  by_cases hx : e.evarVal x ∈ evalp A e φ
  · have hmem : evalp A e (patMem defSymb x (patNeg φ)) = ∅ := by
      apply evalp_patMem_eq_empty
      rw [evalp_patNeg, Set.mem_compl_iff]
      exact not_not.mpr hx
    rw [hmem, Set.inter_empty]
  · have hmem : evalp A e (patMem defSymb x φ) = ∅ := evalp_patMem_eq_empty defSymb e hx
    rw [hmem, Set.empty_inter]

end DefinednessValidities

end Papers.arxiv_2506_10088
