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
public import Papers.arxiv_2506_10088.Contexts
public import Papers.arxiv_2506_10088.ContextsAndDerived
public import Papers.arxiv_2506_10088.Semantics
public import Papers.arxiv_2506_10088.Consequence

import Papers.arxiv_2506_10088.Variables
import Papers.arxiv_2506_10088.PredicatesAndRules
import Papers.arxiv_2506_10088.ApplicationLaws

/-!
# AML Context Evaluation, Context Validities, Framing, and Singleton Variable

This module formalizes evaluation of contexts, context propagation validities, local and global
semantic consequence framing under arbitrary contexts, and the `Singleton Variable` validity
schema from Laurenţiu Leuştean, *Notes on applicative matching logic* (`arXiv:2506.10088v3`),
under standard Lean axioms.

## Main declarations

- Context evaluation (`evalp_context_box`, `evalp_context_applLeft`, `evalp_context_applRight`).
- Context propagation validities (`valid_context_bot`, `valid_context_or`, `valid_context_ex`,
  `valid_context_and_imp`, `valid_context_forall_imp`).
- Context framing for local consequence (`localConseq_context_imp`, `localConseq_context_iff`,
  `localConseqSet_context_imp`, `localConseqSet_context_iff`).
- Context framing for global consequence (`globalConseq_context_imp`, `globalConseq_context_iff`,
  `globalConseqSet_context_imp`, `globalConseqSet_context_iff`).
- Empty-evaluation preservation and `Singleton Variable` (`evalp_context_eq_empty_of_eq_empty`,
  `valid_singleton_variable`).

## Source correspondence

- `AML-semantics-examples-contexts.tex`
  (`\label{def-evaluation-contexts}`, `\eqref{context-bot}` through `\eqref{context-forall}`,
  `\eqref{framing-context-Gamma-lsc}`,
  `\eqref{framing-context-dnd-Gamma-lsc}`,
  `\eqref{framing-context-Gamma-gsc}`, `\eqref{framing-context-dnd-Gamma-gsc}`,
  `\eqref{Singleton-Variable}`).

## Formalization Notes

- Typographical only: `AML-semantics-examples-contexts.tex:8` omits `C =` in the third branch
  condition; lines `61`, `71`, `115`, `126` write `C_2` for `C_1`; and lines `78`, `89`, `134`,
  `145` write `FV(\vp)` for `FV(\psi)` in the induction step decompositions of `FV(C)`. All
  proposition statements and proofs are mathematically sound.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section ContextEvaluation

variable {Sig : Type u}

/-- Evaluation of a hole context substitution:
$\overline{e}(\Box[\varphi]) = \overline{e}(\varphi)$. -/
theorem evalp_context_box (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig) :
    evalp A e (AMLContext.box.subst φ) = evalp A e φ := by
  rw [AMLContext.subst_box]

/-- Evaluation of a left-applied context substitution:
$\overline{e}((C_1 \cdot \psi)[\varphi]) = \overline{e}(C_1[\varphi]) \star \overline{e}(\psi)$. -/
theorem evalp_context_applLeft (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (C₁ : AMLContext Sig) (ψ φ : Pattern Sig) :
    evalp A e ((AMLContext.applLeft C₁ ψ).subst φ) =
      A.extApp (evalp A e (C₁.subst φ)) (evalp A e ψ) := by
  rw [AMLContext.subst_applLeft, evalp_appl]

/-- Evaluation of a right-applied context substitution:
$\overline{e}((\psi \cdot C_1)[\varphi]) = \overline{e}(\psi) \star \overline{e}(C_1[\varphi])$. -/
theorem evalp_context_applRight (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (ψ : Pattern Sig) (C₁ : AMLContext Sig) (φ : Pattern Sig) :
    evalp A e ((AMLContext.applRight ψ C₁).subst φ) =
      A.extApp (evalp A e ψ) (evalp A e (C₁.subst φ)) := by
  rw [AMLContext.subst_applRight, evalp_appl]

end ContextEvaluation

section ContextPropagationValidities

variable {Sig : Type u}

/-- Context annihilation validity for falsum: $\models C[\bot] \leftrightarrow \bot$
(`\eqref{context-bot}`). -/
theorem valid_context_bot (C : AMLContext Sig) :
    Valid.{u, v} (patIff (C.subst patBot) patBot) := by
  induction C using AMLContext.ind with
  | hbox =>
    rw [AMLContext.subst_box]
    exact valid_iff_refl patBot
  | hleft C₁ ψ ih =>
    rw [AMLContext.subst_applLeft]
    have hstep :
        Valid.{u, v} (patIff (Pattern.appl (C₁.subst patBot) ψ) (Pattern.appl patBot ψ)) :=
      globalConseq_valid_imp (globalConseq_appl_right_iff (C₁.subst patBot) patBot ψ) ih
    exact valid_iff_trans hstep (valid_appl_patBot_left ψ)
  | hright ψ C₁ ih =>
    rw [AMLContext.subst_applRight]
    have hstep :
        Valid.{u, v} (patIff (Pattern.appl ψ (C₁.subst patBot)) (Pattern.appl ψ patBot)) :=
      globalConseq_valid_imp (globalConseq_appl_left_iff (C₁.subst patBot) patBot ψ) ih
    exact valid_iff_trans hstep (valid_appl_patBot_right ψ)

/-- Context disjunction propagation validity:
$\models C[\varphi \vee \psi] \leftrightarrow (C[\varphi] \vee C[\psi])$
(`\eqref{context-vee}`). -/
theorem valid_context_or (C : AMLContext Sig) (φ ψ : Pattern Sig) :
    Valid.{u, v} (patIff (C.subst (patOr φ ψ)) (patOr (C.subst φ) (C.subst ψ))) := by
  induction C using AMLContext.ind with
  | hbox =>
    rw [AMLContext.subst_box, AMLContext.subst_box, AMLContext.subst_box]
    exact valid_iff_refl (patOr φ ψ)
  | hleft C₁ χ ih =>
    rw [AMLContext.subst_applLeft, AMLContext.subst_applLeft, AMLContext.subst_applLeft]
    have hstep :
        Valid.{u, v}
          (patIff (Pattern.appl (C₁.subst (patOr φ ψ)) χ)
            (Pattern.appl (patOr (C₁.subst φ) (C₁.subst ψ)) χ)) :=
      globalConseq_valid_imp
        (globalConseq_appl_right_iff (C₁.subst (patOr φ ψ))
          (patOr (C₁.subst φ) (C₁.subst ψ)) χ)
        ih
    exact valid_iff_trans hstep (valid_appl_patOr_left (C₁.subst φ) (C₁.subst ψ) χ)
  | hright χ C₁ ih =>
    rw [AMLContext.subst_applRight, AMLContext.subst_applRight, AMLContext.subst_applRight]
    have hstep :
        Valid.{u, v}
          (patIff (Pattern.appl χ (C₁.subst (patOr φ ψ)))
            (Pattern.appl χ (patOr (C₁.subst φ) (C₁.subst ψ)))) :=
      globalConseq_valid_imp
        (globalConseq_appl_left_iff (C₁.subst (patOr φ ψ))
          (patOr (C₁.subst φ) (C₁.subst ψ)) χ)
        ih
    exact valid_iff_trans hstep (valid_appl_patOr_right (C₁.subst φ) (C₁.subst ψ) χ)

/-- Context existential propagation validity: if $x \notin FV(C)$, then
$\models C[\exists x.\,\varphi] \leftrightarrow \exists x.\,C[\varphi]$
(`\eqref{context-exists}`). -/
theorem valid_context_ex (C : AMLContext Sig) (x : EVar) (φ : Pattern Sig)
    (hx : x ∉ freeEVarContext C) :
    Valid.{u, v} (patIff (C.subst (Pattern.ex x φ)) (Pattern.ex x (C.subst φ))) := by
  induction C using AMLContext.ind with
  | hbox =>
    rw [AMLContext.subst_box, AMLContext.subst_box]
    exact valid_iff_refl (Pattern.ex x φ)
  | hleft C₁ ψ ih =>
    rw [freeEVarContext_applLeft, Set.mem_union, not_or] at hx
    rw [AMLContext.subst_applLeft, AMLContext.subst_applLeft]
    have hstep :
        Valid.{u, v}
          (patIff (Pattern.appl (C₁.subst (Pattern.ex x φ)) ψ)
            (Pattern.appl (Pattern.ex x (C₁.subst φ)) ψ)) :=
      globalConseq_valid_imp
        (globalConseq_appl_right_iff (C₁.subst (Pattern.ex x φ))
          (Pattern.ex x (C₁.subst φ)) ψ)
        (ih hx.1)
    exact valid_iff_trans hstep (valid_appl_ex_left x (C₁.subst φ) ψ hx.2)
  | hright ψ C₁ ih =>
    rw [freeEVarContext_applRight, Set.mem_union, not_or] at hx
    rw [AMLContext.subst_applRight, AMLContext.subst_applRight]
    have hstep :
        Valid.{u, v}
          (patIff (Pattern.appl ψ (C₁.subst (Pattern.ex x φ)))
            (Pattern.appl ψ (Pattern.ex x (C₁.subst φ)))) :=
      globalConseq_valid_imp
        (globalConseq_appl_left_iff (C₁.subst (Pattern.ex x φ))
          (Pattern.ex x (C₁.subst φ)) ψ)
        (ih hx.1)
    exact valid_iff_trans hstep (valid_appl_ex_right x (C₁.subst φ) ψ hx.2)

/-- Context conjunction subdistributivity validity:
$\models C[\varphi \wedge \psi] \to (C[\varphi] \wedge C[\psi])$ (`\eqref{context-si}`). -/
theorem valid_context_and_imp (C : AMLContext Sig) (φ ψ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp (C.subst (patAnd φ ψ)) (patAnd (C.subst φ) (C.subst ψ))) := by
  induction C using AMLContext.ind with
  | hbox =>
    rw [AMLContext.subst_box, AMLContext.subst_box, AMLContext.subst_box]
    exact ((valid_patIff_iff _ _).mp (valid_iff_refl (patAnd φ ψ))).1
  | hleft C₁ χ ih =>
    rw [AMLContext.subst_applLeft, AMLContext.subst_applLeft, AMLContext.subst_applLeft]
    have hstep :
        Valid.{u, v}
          (Pattern.imp (Pattern.appl (C₁.subst (patAnd φ ψ)) χ)
            (Pattern.appl (patAnd (C₁.subst φ) (C₁.subst ψ)) χ)) :=
      globalConseq_valid_imp
        (globalConseq_appl_right (C₁.subst (patAnd φ ψ))
          (patAnd (C₁.subst φ) (C₁.subst ψ)) χ)
        ih
    exact valid_imp_trans hstep (valid_appl_patAnd_left (C₁.subst φ) (C₁.subst ψ) χ)
  | hright χ C₁ ih =>
    rw [AMLContext.subst_applRight, AMLContext.subst_applRight, AMLContext.subst_applRight]
    have hstep :
        Valid.{u, v}
          (Pattern.imp (Pattern.appl χ (C₁.subst (patAnd φ ψ)))
            (Pattern.appl χ (patAnd (C₁.subst φ) (C₁.subst ψ)))) :=
      globalConseq_valid_imp
        (globalConseq_appl_left (C₁.subst (patAnd φ ψ))
          (patAnd (C₁.subst φ) (C₁.subst ψ)) χ)
        ih
    exact valid_imp_trans hstep (valid_appl_patAnd_right (C₁.subst φ) (C₁.subst ψ) χ)

/-- Context universal propagation validity: if $x \notin FV(C)$, then
$\models C[\forall x.\,\varphi] \to \forall x.\,C[\varphi]$ (`\eqref{context-forall}`). -/
theorem valid_context_forall_imp (C : AMLContext Sig) (x : EVar) (φ : Pattern Sig)
    (hx : x ∉ freeEVarContext C) :
    Valid.{u, v} (Pattern.imp (C.subst (patForall x φ)) (patForall x (C.subst φ))) := by
  induction C using AMLContext.ind with
  | hbox =>
    rw [AMLContext.subst_box, AMLContext.subst_box]
    exact ((valid_patIff_iff _ _).mp (valid_iff_refl (patForall x φ))).1
  | hleft C₁ ψ ih =>
    rw [freeEVarContext_applLeft, Set.mem_union, not_or] at hx
    rw [AMLContext.subst_applLeft, AMLContext.subst_applLeft]
    have hstep :
        Valid.{u, v}
          (Pattern.imp (Pattern.appl (C₁.subst (patForall x φ)) ψ)
            (Pattern.appl (patForall x (C₁.subst φ)) ψ)) :=
      globalConseq_valid_imp
        (globalConseq_appl_right (C₁.subst (patForall x φ))
          (patForall x (C₁.subst φ)) ψ)
        (ih hx.1)
    exact valid_imp_trans hstep (valid_appl_patForall_left x (C₁.subst φ) ψ hx.2)
  | hright ψ C₁ ih =>
    rw [freeEVarContext_applRight, Set.mem_union, not_or] at hx
    rw [AMLContext.subst_applRight, AMLContext.subst_applRight]
    have hstep :
        Valid.{u, v}
          (Pattern.imp (Pattern.appl ψ (C₁.subst (patForall x φ)))
            (Pattern.appl ψ (patForall x (C₁.subst φ)))) :=
      globalConseq_valid_imp
        (globalConseq_appl_left (C₁.subst (patForall x φ))
          (patForall x (C₁.subst φ)) ψ)
        (ih hx.1)
    exact valid_imp_trans hstep (valid_appl_patForall_right x (C₁.subst φ) ψ hx.2)

end ContextPropagationValidities

section LocalContextFraming

variable {Sig : Type u}

/-- Context monotonicity wrt local consequence:
$\varphi \to \psi \models_l C[\varphi] \to C[\psi]$
(`\label{framing-context-left-right-to-dnd-lsc}`, `\eqref{framing-context-lsc}`). -/
theorem localConseq_context_imp (C : AMLContext Sig) (φ ψ : Pattern Sig) :
    LocalConseq.{u, v} (Pattern.imp φ ψ) (Pattern.imp (C.subst φ) (C.subst ψ)) := by
  rw [localConseq_def]
  intro A e h
  induction C using AMLContext.ind with
  | hbox =>
    rw [AMLContext.subst_box, AMLContext.subst_box]
    exact h
  | hleft C₁ χ ih =>
    rw [AMLContext.subst_applLeft, AMLContext.subst_applLeft]
    exact (localConseq_def _ _).mp
      (localConseq_appl_right (C₁.subst φ) (C₁.subst ψ) χ) A e ih
  | hright χ C₁ ih =>
    rw [AMLContext.subst_applRight, AMLContext.subst_applRight]
    exact (localConseq_def _ _).mp
      (localConseq_appl_left (C₁.subst φ) (C₁.subst ψ) χ) A e ih

/-- Context congruence wrt local consequence:
$\varphi \leftrightarrow \psi \models_l C[\varphi] \leftrightarrow C[\psi]$
(`\label{framing-context-left-right-to-dnd-lsc}`, `\eqref{framing-context-dnd-lsc}`). -/
theorem localConseq_context_iff (C : AMLContext Sig) (φ ψ : Pattern Sig) :
    LocalConseq.{u, v} (patIff φ ψ) (patIff (C.subst φ) (C.subst ψ)) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_patIff_iff_imp] at h ⊢
  exact ⟨(localConseq_def _ _).mp (localConseq_context_imp C φ ψ) A e h.1,
    (localConseq_def _ _).mp (localConseq_context_imp C ψ φ) A e h.2⟩

/-- Context framing for $\Gamma \models_l$:
$\Gamma \models_l \varphi \to \psi$ implies $\Gamma \models_l C[\varphi] \to C[\psi]$
(`\eqref{framing-context-Gamma-lsc}`). -/
theorem localConseqSet_context_imp {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (C : AMLContext Sig) (h : LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    LocalConseqSet.{u, v} Γ (Pattern.imp (C.subst φ) (C.subst ψ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_context_imp C φ ψ) h

/-- Context equivalence framing for $\Gamma \models_l$:
$\Gamma \models_l \varphi \leftrightarrow \psi$ implies
$\Gamma \models_l C[\varphi] \leftrightarrow C[\psi]$
(`\eqref{framing-context-dnd-Gamma-lsc}`). -/
theorem localConseqSet_context_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (C : AMLContext Sig) (h : LocalConseqSet.{u, v} Γ (patIff φ ψ)) :
    LocalConseqSet.{u, v} Γ (patIff (C.subst φ) (C.subst ψ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_context_iff C φ ψ) h

end LocalContextFraming

section GlobalContextFraming

variable {Sig : Type u}

/-- Context monotonicity wrt global consequence:
$\varphi \to \psi \models_g C[\varphi] \to C[\psi]$
(`\label{framing-context-left-right-to-dnd-gsc}`, `\eqref{framing-context-gsc}`). -/
theorem globalConseq_context_imp (C : AMLContext Sig) (φ ψ : Pattern Sig) :
    GlobalConseq.{u, v} (Pattern.imp φ ψ) (Pattern.imp (C.subst φ) (C.subst ψ)) :=
  localConseq_imp_globalConseq (localConseq_context_imp C φ ψ)

/-- Context congruence wrt global consequence:
$\varphi \leftrightarrow \psi \models_g C[\varphi] \leftrightarrow C[\psi]$
(`\label{framing-context-left-right-to-dnd-gsc}`, `\eqref{framing-context-dnd-gsc}`). -/
theorem globalConseq_context_iff (C : AMLContext Sig) (φ ψ : Pattern Sig) :
    GlobalConseq.{u, v} (patIff φ ψ) (patIff (C.subst φ) (C.subst ψ)) :=
  localConseq_imp_globalConseq (localConseq_context_iff C φ ψ)

/-- Context framing for $\Gamma \models_g$:
$\Gamma \models_g \varphi \to \psi$ implies $\Gamma \models_g C[\varphi] \to C[\psi]$
(`\eqref{framing-context-Gamma-gsc}`). -/
theorem globalConseqSet_context_imp {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (C : AMLContext Sig) (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp (C.subst φ) (C.subst ψ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_context_imp C φ ψ) h

/-- Context equivalence framing for $\Gamma \models_g$:
$\Gamma \models_g \varphi \leftrightarrow \psi$ implies
$\Gamma \models_g C[\varphi] \leftrightarrow C[\psi]$
(`\eqref{framing-context-dnd-Gamma-gsc}`). -/
theorem globalConseqSet_context_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (C : AMLContext Sig) (h : GlobalConseqSet.{u, v} Γ (patIff φ ψ)) :
    GlobalConseqSet.{u, v} Γ (patIff (C.subst φ) (C.subst ψ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_context_iff C φ ψ) h

end GlobalContextFraming

section SingletonVariable

variable {Sig : Type u}

/-- Empty evaluation is preserved by arbitrary contexts:
$\overline{e}(\varphi) = \emptyset \implies \overline{e}(C[\varphi]) = \emptyset$. -/
theorem evalp_context_eq_empty_of_eq_empty {A : AMLStructure.{u, v} Sig} {e : Valuation A}
    (C : AMLContext Sig) {φ : Pattern Sig} (h : evalp A e φ = ∅) :
    evalp A e (C.subst φ) = ∅ := by
  have hs : Satisfies A e (patIff φ patBot) := by
    rw [satisfies_patIff_iff, h, evalp_patBot]
  have hc : Satisfies A e (patIff (C.subst φ) (C.subst patBot)) :=
    (localConseq_def _ _).mp (localConseq_context_iff C φ patBot) A e hs
  rw [satisfies_patIff_iff] at hc
  have hbot : evalp A e (C.subst patBot) = evalp A e patBot :=
    (satisfies_patIff_iff _ _).mp ((models_def A _).mp ((valid_def _).mp
      (valid_context_bot C) A) e)
  rw [hc, hbot, evalp_patBot]

/-- The `Singleton Variable` validity schema:
$\models \neg (C_1[x \wedge \varphi] \wedge C_2[x \wedge \neg \varphi])$
(`\eqref{Singleton-Variable}`). -/
theorem valid_singleton_variable (C₁ C₂ : AMLContext Sig) (φ : Pattern Sig) (x : EVar) :
    Valid.{u, v}
      (patNeg (patAnd (C₁.subst (patAnd (Pattern.evar x) φ))
        (C₂.subst (patAnd (Pattern.evar x) (patNeg φ))))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_patNeg_iff, evalp_patAnd]
  by_cases hx : e.evarVal x ∈ evalp A e φ
  · have h2 : evalp A e (patAnd (Pattern.evar x) (patNeg φ)) = ∅ := by
      rw [evalp_patAnd, evalp_evar, evalp_patNeg]
      ext a
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro ha
      subst ha
      exact fun hna => hna hx
    rw [evalp_context_eq_empty_of_eq_empty C₂ h2, Set.inter_empty]
  · have h1 : evalp A e (patAnd (Pattern.evar x) φ) = ∅ := by
      rw [evalp_patAnd, evalp_evar]
      ext a
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro ha
      subst ha
      exact hx
    rw [evalp_context_eq_empty_of_eq_empty C₁ h1, Set.empty_inter]

end SingletonVariable

end Papers.arxiv_2506_10088
