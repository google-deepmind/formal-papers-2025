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
public import Papers.arxiv_2506_10088.PredicatesAndRules

import Papers.arxiv_2506_10088.SetTheoryAndFixpoints

/-!
# AML Application Laws and Semantic Consequence Framing

This module formalizes the propagation laws and local/global semantic consequence framing rules
for application (`Pattern.appl`) in applicative matching logic (AML), from Laurenţiu Leuştean,
*Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard Lean axioms.

## Main declarations

- Propagation validities (`valid_appl_patBot_right`, `valid_appl_patBot_left`,
  `valid_appl_patOr_left`, `valid_appl_patOr_right`, `valid_appl_ex_left`, `valid_appl_ex_right`,
  `not_valid_appl_ex_right_literal`, `valid_appl_patAnd_left`, `valid_appl_patAnd_right`,
  `valid_appl_patForall_left`, `valid_appl_patForall_right`).
- Local consequence framing (`localConseq_appl_*`, `localConseqSet_appl_*`,
  `localConseq_predicate_appl_*`, `localConseqSet_predicate_appl_*`) and erratum counterexamples
  (`apply_predicate_lsc_erratum_counterexample`,
  `apply_predicate_lsc_Gamma_erratum_counterexample`).
- Global consequence framing (`globalConseq_appl_*`, `globalConseqSet_appl_*`,
  `globalConseq_predicate_appl_*`, `globalConseqSet_predicate_appl_*`).

## Source correspondence

- `AML-semantics-examples-application.tex` (`\eqref{propagation-l}`
  through `\eqref{predicate-framing-r-gsc-Gamma}`).

## Formalization Notes

- In `AML-semantics-examples-application.tex:14, 68` (`\eqref{propagation-exists-r}`,
  `\eqref{propagation-forall-r}`), the displayed right-hand sides write
  `\appln{\exists x.\psi}{\vp}` and `\appln{\forall x.\psi}{\vp}`, where the quantifiers have
  maximal right scope `\exists x.(\psi \cdot \vp)` and `\forall x.(\psi \cdot \vp)` as in lines
  55 and 102 of the proofs. Under the literal narrow-scope reading `(\exists x.\psi) \cdot \vp`,
  `\eqref{propagation-exists-r}` is not valid in general (`not_valid_appl_ex_right_literal`).
- In `AML-semantics-examples-application.tex:202-209, 216-226`
  (`\label{apply-left-right-to-dnd-lsc-predicate}` and the following `\Gamma \models_l`
  proposition), the hypothesis declares `\chi` to be a predicate pattern instead of `\sigma`. The
  literal claims fail even with `\chi = \top` (`apply_predicate_lsc_erratum_counterexample`,
  `apply_predicate_lsc_Gamma_erratum_counterexample`); the sharp repaired theorems
  (`localConseq_predicate_appl_left`, `localConseq_predicate_appl_right`,
  `localConseqSet_predicate_appl_left`, `localConseqSet_predicate_appl_right`) assume
  `IsPredicate.{u, v} σ`, matching the global-consequence counterparts in lines 287–315.
- Typographical only: `AML-semantics-examples-application.tex:195` uses
  `\label{right-apply-neg-sdnd-gsc-Gamma}` on the `\Gamma \models_l` biconditional item.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section ApplicationPropagationValidities

variable {Sig : Type u}

/-- Right annihilation validity for application:
$\models (\varphi \cdot \bot) \leftrightarrow \bot$ (`\eqref{propagation-l}`). -/
theorem valid_appl_patBot_right (φ : Pattern Sig) :
    Valid.{u, v} (patIff (Pattern.appl φ patBot) patBot) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_patIff_iff, evalp_appl, evalp_patBot, AMLStructure.extApp_def,
    appSet_empty_right]

/-- Left annihilation validity for application:
$\models (\bot \cdot \varphi) \leftrightarrow \bot$ (`\eqref{propagation-r}`). -/
theorem valid_appl_patBot_left (φ : Pattern Sig) :
    Valid.{u, v} (patIff (Pattern.appl patBot φ) patBot) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_patIff_iff, evalp_appl, evalp_patBot, AMLStructure.extApp_def,
    appSet_empty_left]

/-- Left disjunction propagation validity:
$\models ((\varphi \vee \psi) \cdot \chi) \leftrightarrow ((\varphi \cdot \chi) \vee
(\psi \cdot \chi))$ (`\eqref{propagation-sau-l}`). -/
theorem valid_appl_patOr_left (φ ψ χ : Pattern Sig) :
    Valid.{u, v}
      (patIff (Pattern.appl (patOr φ ψ) χ) (patOr (Pattern.appl φ χ) (Pattern.appl ψ χ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_patIff_iff, evalp_appl, evalp_patOr, evalp_patOr, evalp_appl, evalp_appl,
    AMLStructure.extApp_def, AMLStructure.extApp_def, AMLStructure.extApp_def, appSet_union_left]

/-- Right disjunction propagation validity:
$\models (\chi \cdot (\varphi \vee \psi)) \leftrightarrow ((\chi \cdot \varphi) \vee
(\chi \cdot \psi))$ (`\eqref{propagation-sau-r}`). -/
theorem valid_appl_patOr_right (φ ψ χ : Pattern Sig) :
    Valid.{u, v}
      (patIff (Pattern.appl χ (patOr φ ψ)) (patOr (Pattern.appl χ φ) (Pattern.appl χ ψ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_patIff_iff, evalp_appl, evalp_patOr, evalp_patOr, evalp_appl, evalp_appl,
    AMLStructure.extApp_def, AMLStructure.extApp_def, AMLStructure.extApp_def, appSet_union_right]

/-- Left existential propagation validity: if $x \notin FV(\psi)$, then
$\models ((\exists x.\,\varphi) \cdot \psi) \leftrightarrow \exists x.\,(\varphi \cdot \psi)$
(`\eqref{propagation-exists-l}`). -/
theorem valid_appl_ex_left (x : EVar) (φ ψ : Pattern Sig) (hx : x ∉ freeEVar ψ) :
    Valid.{u, v}
      (patIff (Pattern.appl (Pattern.ex x φ) ψ) (Pattern.ex x (Pattern.appl φ ψ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_patIff_iff, evalp_appl, evalp_ex, evalp_ex, AMLStructure.extApp_def,
    appSet_iUnion_left]
  congr 1
  funext a
  rw [← evalp_updateE_of_not_mem e hx a, ← AMLStructure.extApp_def, ← evalp_appl]

/-- Right existential propagation validity (maximal-scope reading matching line 55 of the proof):
if $x \notin FV(\psi)$, then
$\models (\psi \cdot (\exists x.\,\varphi)) \leftrightarrow \exists x.\,(\psi \cdot \varphi)$
(`\eqref{propagation-exists-r}`). -/
theorem valid_appl_ex_right (x : EVar) (φ ψ : Pattern Sig) (hx : x ∉ freeEVar ψ) :
    Valid.{u, v}
      (patIff (Pattern.appl ψ (Pattern.ex x φ)) (Pattern.ex x (Pattern.appl ψ φ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_patIff_iff, evalp_appl, evalp_ex, evalp_ex, AMLStructure.extApp_def,
    appSet_iUnion_right]
  congr 1
  funext a
  rw [← evalp_updateE_of_not_mem e hx a, ← AMLStructure.extApp_def, ← evalp_appl]

/-- Counterexample for the narrow-scope literal reading of `\eqref{propagation-exists-r}`:
$(\psi \cdot \exists x.\,\varphi) \leftrightarrow ((\exists x.\,\psi) \cdot \varphi)$ is not valid
in general even when $x \notin FV(\psi)$. -/
theorem not_valid_appl_ex_right_literal :
    ∃ (x : EVar) (φ ψ : Pattern Sig), x ∉ freeEVar ψ ∧
      ¬ Valid.{u, v}
        (patIff (Pattern.appl ψ (Pattern.ex x φ)) (Pattern.appl (Pattern.ex x ψ) φ)) := by
  refine ⟨0, Pattern.evar 0, Pattern.evar 1, by simp, fun hv => ?_⟩
  let A : AMLStructure.{u, v} Sig :=
    ⟨ULift.{v} Bool, ⟨⟨false⟩⟩, fun _ b => {b}, fun _ => ∅⟩
  let e : Valuation A := ⟨fun _ => ⟨false⟩, fun _ => ∅⟩
  have heq := (satisfies_patIff_iff _ _).mp
    ((models_def A _).mp ((valid_def _).mp hv A) e)
  have hmemL : (⟨true⟩ : ULift.{v} Bool) ∈
      evalp A e (Pattern.appl (Pattern.evar 1) (Pattern.ex 0 (Pattern.evar 0))) := by
    rw [evalp_appl, AMLStructure.mem_extApp_iff]
    refine ⟨⟨false⟩, by simp [e], ⟨true⟩, ?_, by simp [A]⟩
    rw [evalp_ex]
    exact Set.mem_iUnion.mpr ⟨⟨true⟩, by simp⟩
  have hmemR : (⟨true⟩ : ULift.{v} Bool) ∈
      evalp A e (Pattern.appl (Pattern.ex 0 (Pattern.evar 1)) (Pattern.evar 0)) := by
    rwa [← heq]
  rw [evalp_appl, AMLStructure.mem_extApp_iff] at hmemR
  rcases hmemR with ⟨b, _, c, hc, hbc⟩
  rw [evalp_evar, Set.mem_singleton_iff] at hc
  subst hc
  dsimp only [A] at hbc
  rw [Set.mem_singleton_iff] at hbc
  exact Bool.false_ne_true (congrArg ULift.down hbc).symm

/-- Left conjunction subdistributivity validity:
$\models ((\varphi \wedge \psi) \cdot \chi) \to ((\varphi \cdot \chi) \wedge (\psi \cdot \chi))$
(`\eqref{propagation-si-l}`). -/
theorem valid_appl_patAnd_left (φ ψ χ : Pattern Sig) :
    Valid.{u, v}
      (Pattern.imp (Pattern.appl (patAnd φ ψ) χ)
        (patAnd (Pattern.appl φ χ) (Pattern.appl ψ χ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_appl, evalp_patAnd, evalp_patAnd, evalp_appl, evalp_appl,
    AMLStructure.extApp_def, AMLStructure.extApp_def, AMLStructure.extApp_def]
  exact appSet_inter_left_subset A.app (evalp A e φ) (evalp A e ψ) (evalp A e χ)

/-- Right conjunction subdistributivity validity:
$\models (\chi \cdot (\varphi \wedge \psi)) \to ((\chi \cdot \varphi) \wedge (\chi \cdot \psi))$
(`\eqref{propagation-si-r}`). -/
theorem valid_appl_patAnd_right (φ ψ χ : Pattern Sig) :
    Valid.{u, v}
      (Pattern.imp (Pattern.appl χ (patAnd φ ψ))
        (patAnd (Pattern.appl χ φ) (Pattern.appl χ ψ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_appl, evalp_patAnd, evalp_patAnd, evalp_appl, evalp_appl,
    AMLStructure.extApp_def, AMLStructure.extApp_def, AMLStructure.extApp_def]
  exact appSet_inter_right_subset A.app (evalp A e χ) (evalp A e φ) (evalp A e ψ)

/-- Left universal propagation validity: if $x \notin FV(\psi)$, then
$\models ((\forall x.\,\varphi) \cdot \psi) \to \forall x.\,(\varphi \cdot \psi)$
(`\eqref{propagation-forall-l}`). -/
theorem valid_appl_patForall_left (x : EVar) (φ ψ : Pattern Sig) (hx : x ∉ freeEVar ψ) :
    Valid.{u, v}
      (Pattern.imp (Pattern.appl (patForall x φ) ψ) (patForall x (Pattern.appl φ ψ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_appl, evalp_patForall, evalp_patForall, AMLStructure.extApp_def]
  refine (appSet_iInter_left_subset A.app _ _).trans (Set.iInter_mono fun a => ?_)
  rw [← evalp_updateE_of_not_mem e hx a, ← AMLStructure.extApp_def, ← evalp_appl]

/-- Right universal propagation validity (maximal-scope reading matching line 102 of the proof):
if $x \notin FV(\psi)$, then
$\models (\psi \cdot (\forall x.\,\varphi)) \to \forall x.\,(\psi \cdot \varphi)$
(`\eqref{propagation-forall-r}`). -/
theorem valid_appl_patForall_right (x : EVar) (φ ψ : Pattern Sig) (hx : x ∉ freeEVar ψ) :
    Valid.{u, v}
      (Pattern.imp (Pattern.appl ψ (patForall x φ)) (patForall x (Pattern.appl ψ φ))) := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_imp_iff, evalp_appl, evalp_patForall, evalp_patForall, AMLStructure.extApp_def]
  refine (appSet_iInter_right_subset A.app _ _).trans (Set.iInter_mono fun a => ?_)
  rw [← evalp_updateE_of_not_mem e hx a, ← AMLStructure.extApp_def, ← evalp_appl]

end ApplicationPropagationValidities

section LocalApplicationFraming

variable {Sig : Type u}

/-- Left-applied monotonicity wrt local consequence:
$\varphi \to \psi \models_l (\chi \cdot \varphi) \to (\chi \cdot \psi)$
(`\eqref{left-apply-to-lsc}`). -/
theorem localConseq_appl_left (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (Pattern.imp φ ψ) (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ)) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_imp_iff] at h ⊢
  rw [evalp_appl, evalp_appl, AMLStructure.extApp_def, AMLStructure.extApp_def]
  exact appSet_mono_right h

/-- Left-applied congruence wrt local consequence:
$\varphi \leftrightarrow \psi \models_l (\chi \cdot \varphi) \leftrightarrow (\chi \cdot \psi)$
(`\eqref{left-apply-dnd-lsc}`). -/
theorem localConseq_appl_left_iff (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (patIff φ ψ) (patIff (Pattern.appl χ φ) (Pattern.appl χ ψ)) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_patIff_iff_imp] at h ⊢
  exact ⟨(localConseq_def _ _).mp (localConseq_appl_left φ ψ χ) A e h.1,
    (localConseq_def _ _).mp (localConseq_appl_left ψ φ χ) A e h.2⟩

/-- Right-applied monotonicity wrt local consequence:
$\varphi \to \psi \models_l (\varphi \cdot \chi) \to (\psi \cdot \chi)$
(`\eqref{right-apply-to-lsc}`). -/
theorem localConseq_appl_right (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (Pattern.imp φ ψ) (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ)) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_imp_iff] at h ⊢
  rw [evalp_appl, evalp_appl, AMLStructure.extApp_def, AMLStructure.extApp_def]
  exact appSet_mono_left h

/-- Right-applied congruence wrt local consequence:
$\varphi \leftrightarrow \psi \models_l (\varphi \cdot \chi) \leftrightarrow (\psi \cdot \chi)$
(`\eqref{right-apply-dnd-lsc}`). -/
theorem localConseq_appl_right_iff (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (patIff φ ψ) (patIff (Pattern.appl φ χ) (Pattern.appl ψ χ)) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_patIff_iff_imp] at h ⊢
  exact ⟨(localConseq_def _ _).mp (localConseq_appl_right φ ψ χ) A e h.1,
    (localConseq_def _ _).mp (localConseq_appl_right ψ φ χ) A e h.2⟩

/-- Left-applied negated antitonicity wrt local consequence:
$\varphi \to \psi \models_l (\chi \cdot \neg \psi) \to (\chi \cdot \neg \varphi)$
(`\eqref{left-apply-neg-lsc}`). -/
theorem localConseq_appl_left_neg (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (Pattern.imp φ ψ)
      (Pattern.imp (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_imp_iff] at h ⊢
  rw [evalp_appl, evalp_appl, evalp_patNeg, evalp_patNeg,
    AMLStructure.extApp_def, AMLStructure.extApp_def]
  exact appSet_compl_anti_right h

/-- Left-applied negated congruence wrt local consequence:
$\varphi \leftrightarrow \psi \models_l
(\chi \cdot \neg \psi) \leftrightarrow (\chi \cdot \neg \varphi)$
(`\eqref{left-apply-neg-dnd-lsc}`). -/
theorem localConseq_appl_left_neg_iff (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (patIff φ ψ)
      (patIff (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_patIff_iff_imp] at h ⊢
  exact ⟨(localConseq_def _ _).mp (localConseq_appl_left_neg φ ψ χ) A e h.1,
    (localConseq_def _ _).mp (localConseq_appl_left_neg ψ φ χ) A e h.2⟩

/-- Right-applied negated antitonicity wrt local consequence:
$\varphi \to \psi \models_l (\neg \psi \cdot \chi) \to (\neg \varphi \cdot \chi)$
(`\eqref{right-apply-neg-lsc}`). -/
theorem localConseq_appl_right_neg (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (Pattern.imp φ ψ)
      (Pattern.imp (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_imp_iff] at h ⊢
  rw [evalp_appl, evalp_appl, evalp_patNeg, evalp_patNeg,
    AMLStructure.extApp_def, AMLStructure.extApp_def]
  exact appSet_compl_anti_left h

/-- Right-applied negated congruence wrt local consequence:
$\varphi \leftrightarrow \psi \models_l
(\neg \psi \cdot \chi) \leftrightarrow (\neg \varphi \cdot \chi)$
(`\eqref{right-apply-neg-dnd-lsc}`). -/
theorem localConseq_appl_right_neg_iff (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (patIff φ ψ)
      (patIff (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) := by
  rw [localConseq_def]
  intro A e h
  rw [satisfies_patIff_iff_imp] at h ⊢
  exact ⟨(localConseq_def _ _).mp (localConseq_appl_right_neg φ ψ χ) A e h.1,
    (localConseq_def _ _).mp (localConseq_appl_right_neg ψ φ χ) A e h.2⟩

/-- Right-applied framing for $\Gamma \models_l$: $\Gamma \models_l \varphi \to \psi$ implies
$\Gamma \models_l (\varphi \cdot \chi) \to (\psi \cdot \chi)$ (`\eqref{framing-l-lsc-Gamma}`). -/
theorem localConseqSet_appl_right {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig} (χ : Pattern Sig)
    (h : LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    LocalConseqSet.{u, v} Γ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_right φ ψ χ) h

/-- Right-applied equivalence framing for $\Gamma \models_l$:
$\Gamma \models_l \varphi \leftrightarrow \psi$ implies
$\Gamma \models_l (\varphi \cdot \chi) \leftrightarrow (\psi \cdot \chi)$
(`\eqref{framing-l-dnd-lsc-Gamma}`). -/
theorem localConseqSet_appl_right_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : LocalConseqSet.{u, v} Γ (patIff φ ψ)) :
    LocalConseqSet.{u, v} Γ (patIff (Pattern.appl φ χ) (Pattern.appl ψ χ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_right_iff φ ψ χ) h

/-- Left-applied framing for $\Gamma \models_l$: $\Gamma \models_l \varphi \to \psi$ implies
$\Gamma \models_l (\chi \cdot \varphi) \to (\chi \cdot \psi)$ (`\eqref{framing-r-lsc-Gamma}`). -/
theorem localConseqSet_appl_left {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig} (χ : Pattern Sig)
    (h : LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    LocalConseqSet.{u, v} Γ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_left φ ψ χ) h

/-- Left-applied equivalence framing for $\Gamma \models_l$:
$\Gamma \models_l \varphi \leftrightarrow \psi$ implies
$\Gamma \models_l (\chi \cdot \varphi) \leftrightarrow (\chi \cdot \psi)$
(`\eqref{framing-r-dnd-lsc-Gamma}`). -/
theorem localConseqSet_appl_left_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig} (χ : Pattern Sig)
    (h : LocalConseqSet.{u, v} Γ (patIff φ ψ)) :
    LocalConseqSet.{u, v} Γ (patIff (Pattern.appl χ φ) (Pattern.appl χ ψ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_left_iff φ ψ χ) h

/-- Negated left-applied framing for $\Gamma \models_l$
(`\eqref{left-apply-neg-lsc-Gamma}`). -/
theorem localConseqSet_appl_left_neg {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig} (χ : Pattern Sig)
    (h : LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    LocalConseqSet.{u, v} Γ
      (Pattern.imp (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_left_neg φ ψ χ) h

/-- Negated left-applied equivalence framing for $\Gamma \models_l$
(`\eqref{left-apply-neg-dnd-lsc-Gamma}`). -/
theorem localConseqSet_appl_left_neg_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : LocalConseqSet.{u, v} Γ (patIff φ ψ)) :
    LocalConseqSet.{u, v} Γ
      (patIff (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_left_neg_iff φ ψ χ) h

/-- Negated right-applied framing for $\Gamma \models_l$
(`\eqref{right-apply-neg-lsc-Gamma}`). -/
theorem localConseqSet_appl_right_neg {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : LocalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    LocalConseqSet.{u, v} Γ
      (Pattern.imp (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_right_neg φ ψ χ) h

/-- Negated right-applied equivalence framing for $\Gamma \models_l$
(`\eqref{right-apply-neg-sdnd-gsc-Gamma}`). -/
theorem localConseqSet_appl_right_neg_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : LocalConseqSet.{u, v} Γ (patIff φ ψ)) :
    LocalConseqSet.{u, v} Γ
      (patIff (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) :=
  (lem_lsc_lleq_Gamma Γ _ _).1 (localConseq_appl_right_neg_iff φ ψ χ) h

/-- Counterexample disproving the literal text of Proposition
`\ref{apply-left-right-to-dnd-lsc-predicate}` (`AML-semantics-examples-application.tex:202-209`),
where `χ` rather than `σ` is assumed to be a predicate pattern. -/
theorem apply_predicate_lsc_erratum_counterexample :
    ∃ (σ χ φ ψ : Pattern Sig), IsPredicate.{u, v} χ ∧
      ¬ LocalConseq.{u, v} (Pattern.imp σ (Pattern.imp φ ψ))
          (Pattern.imp σ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))) ∧
      ¬ LocalConseq.{u, v} (Pattern.imp σ (Pattern.imp φ ψ))
          (Pattern.imp σ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))) := by
  let σ : Pattern Sig := Pattern.svar 0
  let χ : Pattern Sig := patTop
  let φ : Pattern Sig := Pattern.evar 0
  let ψ : Pattern Sig := patBot
  refine ⟨σ, χ, φ, ψ, isPredicate_patTop, ?_, ?_⟩
  all_goals
    intro h
    let A : AMLStructure.{u, v} Sig :=
      ⟨ULift.{v} Bool, ⟨⟨false⟩⟩,
        fun a b => if a = ⟨true⟩ ∧ b = ⟨true⟩ then {⟨false⟩} else ∅, fun _ => ∅⟩
    let e : Valuation A := ⟨fun _ => ⟨true⟩, fun _ => {⟨false⟩}⟩
    have hsat : Satisfies A e (Pattern.imp σ (Pattern.imp φ ψ)) := by
      rw [satisfies_imp_iff]
      intro a ha
      rw [evalp_svar] at ha
      dsimp only [e] at ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      rw [evalp_imp, evalp_evar, evalp_patBot, Set.sdiff_empty, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      dsimp only [e]
      intro htf
      exact Bool.false_ne_true (congrArg ULift.down htf)
    have hcon := (satisfies_imp_iff _ _).mp ((localConseq_def _ _).mp h A e hsat)
    have hfalse_in : (⟨false⟩ : ULift.{v} Bool) ∈ evalp A e σ := by
      simp [σ, e]
    have himp := hcon hfalse_in
    rw [evalp_imp, Set.mem_compl_iff, Set.mem_sdiff, not_and_or, not_not] at himp
  · rcases himp with hnot | hin
    · apply hnot
      rw [evalp_appl, AMLStructure.mem_extApp_iff]
      exact ⟨⟨true⟩, by simp [χ], ⟨true⟩, by simp [φ, e], by simp [A]⟩
    · rw [evalp_appl, AMLStructure.extApp_def, evalp_patBot, appSet_empty_right] at hin
      exact hin
  · rcases himp with hnot | hin
    · apply hnot
      rw [evalp_appl, AMLStructure.mem_extApp_iff]
      exact ⟨⟨true⟩, by simp [φ, e], ⟨true⟩, by simp [χ], by simp [A]⟩
    · rw [evalp_appl, AMLStructure.extApp_def, evalp_patBot, appSet_empty_left] at hin
      exact hin

/-- Counterexample disproving the literal text of the `\Gamma \models_l` predicate-framing
proposition (`AML-semantics-examples-application.tex:216-226`), where `χ` rather than `σ` is
assumed to be a predicate pattern. -/
theorem apply_predicate_lsc_Gamma_erratum_counterexample :
    ∃ (Γ : Set (Pattern Sig)) (σ χ φ ψ : Pattern Sig), IsPredicate.{u, v} χ ∧
      LocalConseqSet.{u, v} Γ (Pattern.imp σ (Pattern.imp φ ψ)) ∧
      ¬ LocalConseqSet.{u, v} Γ
          (Pattern.imp σ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))) ∧
      ¬ LocalConseqSet.{u, v} Γ
          (Pattern.imp σ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))) := by
  obtain ⟨σ, χ, φ, ψ, hχ, hnl, hnr⟩ :=
    apply_predicate_lsc_erratum_counterexample.{u, v} (Sig := Sig)
  refine ⟨{Pattern.imp σ (Pattern.imp φ ψ)}, σ, χ, φ, ψ, hχ, ?_, ?_, ?_⟩
  · rw [localConseqSet_def]
    intro _ _ hΓ
    exact (satisfiesSet_def _ _ _).mp hΓ _ (Set.mem_singleton _)
  · rwa [← localConseq_iff_singleton]
  · rwa [← localConseq_iff_singleton]

/-- Repaired sharp left predicate-guarded framing for local consequence:
if `σ` is a predicate pattern, then
$\sigma \to (\varphi \to \psi) \models_l \sigma \to ((\chi \cdot \varphi) \to (\chi \cdot \psi))$
(repairing `\eqref{predicate-left-apply-to-lsc}`). -/
theorem localConseq_predicate_appl_left {σ : Pattern Sig} (hσ : IsPredicate.{u, v} σ)
    (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (Pattern.imp σ (Pattern.imp φ ψ))
      (Pattern.imp σ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))) :=
  predicate_imp_localConseq hσ (localConseq_appl_left φ ψ χ)

/-- Repaired sharp right predicate-guarded framing for local consequence:
if `σ` is a predicate pattern, then
$\sigma \to (\varphi \to \psi) \models_l \sigma \to ((\varphi \cdot \chi) \to (\psi \cdot \chi))$
(repairing `\eqref{predicate-right-apply-to-lsc}`). -/
theorem localConseq_predicate_appl_right {σ : Pattern Sig} (hσ : IsPredicate.{u, v} σ)
    (φ ψ χ : Pattern Sig) :
    LocalConseq.{u, v} (Pattern.imp σ (Pattern.imp φ ψ))
      (Pattern.imp σ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))) :=
  predicate_imp_localConseq hσ (localConseq_appl_right φ ψ χ)

/-- Repaired sharp left predicate-guarded framing for $\Gamma \models_l$:
if `σ` is a predicate pattern and $\Gamma \models_l \sigma \to (\varphi \to \psi)$, then
$\Gamma \models_l \sigma \to ((\chi \cdot \varphi) \to (\chi \cdot \psi))$
(repairing `\eqref{predicate-framing-l-lsc-Gamma}`). -/
theorem localConseqSet_predicate_appl_left {Γ : Set (Pattern Sig)} {σ φ ψ : Pattern Sig}
    (hσ : IsPredicate.{u, v} σ) (χ : Pattern Sig)
    (h : LocalConseqSet.{u, v} Γ (Pattern.imp σ (Pattern.imp φ ψ))) :
    LocalConseqSet.{u, v} Γ
      (Pattern.imp σ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))) :=
  predicate_imp_localConseqSet hσ (localConseq_appl_left φ ψ χ) h

/-- Repaired sharp right predicate-guarded framing for $\Gamma \models_l$:
if `σ` is a predicate pattern and $\Gamma \models_l \sigma \to (\varphi \to \psi)$, then
$\Gamma \models_l \sigma \to ((\varphi \cdot \chi) \to (\psi \cdot \chi))$
(repairing `\eqref{predicate-framing-r-lsc-Gamma}`). -/
theorem localConseqSet_predicate_appl_right {Γ : Set (Pattern Sig)} {σ φ ψ : Pattern Sig}
    (hσ : IsPredicate.{u, v} σ) (χ : Pattern Sig)
    (h : LocalConseqSet.{u, v} Γ (Pattern.imp σ (Pattern.imp φ ψ))) :
    LocalConseqSet.{u, v} Γ
      (Pattern.imp σ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))) :=
  predicate_imp_localConseqSet hσ (localConseq_appl_right φ ψ χ) h

end LocalApplicationFraming

section GlobalApplicationFraming

variable {Sig : Type u}

/-- Left-applied monotonicity wrt global consequence:
$\varphi \to \psi \models_g (\chi \cdot \varphi) \to (\chi \cdot \psi)$
(`\eqref{left-apply-to-gsc}`). -/
theorem globalConseq_appl_left (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (Pattern.imp φ ψ) (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ)) :=
  localConseq_imp_globalConseq (localConseq_appl_left φ ψ χ)

/-- Left-applied congruence wrt global consequence:
$\varphi \leftrightarrow \psi \models_g (\chi \cdot \varphi) \leftrightarrow (\chi \cdot \psi)$
(`\eqref{left-apply-dnd-gsc}`). -/
theorem globalConseq_appl_left_iff (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (patIff φ ψ) (patIff (Pattern.appl χ φ) (Pattern.appl χ ψ)) :=
  localConseq_imp_globalConseq (localConseq_appl_left_iff φ ψ χ)

/-- Right-applied monotonicity wrt global consequence:
$\varphi \to \psi \models_g (\varphi \cdot \chi) \to (\psi \cdot \chi)$
(`\eqref{right-apply-to-gsc}`). -/
theorem globalConseq_appl_right (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (Pattern.imp φ ψ) (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ)) :=
  localConseq_imp_globalConseq (localConseq_appl_right φ ψ χ)

/-- Right-applied congruence wrt global consequence:
$\varphi \leftrightarrow \psi \models_g (\varphi \cdot \chi) \leftrightarrow (\psi \cdot \chi)$
(`\eqref{right-apply-dnd-gsc}`). -/
theorem globalConseq_appl_right_iff (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (patIff φ ψ) (patIff (Pattern.appl φ χ) (Pattern.appl ψ χ)) :=
  localConseq_imp_globalConseq (localConseq_appl_right_iff φ ψ χ)

/-- Left-applied negated antitonicity wrt global consequence:
$\varphi \to \psi \models_g (\chi \cdot \neg \psi) \to (\chi \cdot \neg \varphi)$
(`\eqref{left-apply-neg-gsc}`). -/
theorem globalConseq_appl_left_neg (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (Pattern.imp φ ψ)
      (Pattern.imp (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) :=
  localConseq_imp_globalConseq (localConseq_appl_left_neg φ ψ χ)

/-- Left-applied negated congruence wrt global consequence:
$\varphi \leftrightarrow \psi \models_g
(\chi \cdot \neg \psi) \leftrightarrow (\chi \cdot \neg \varphi)$
(`\eqref{left-apply-neg-dnd-gsc}`). -/
theorem globalConseq_appl_left_neg_iff (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (patIff φ ψ)
      (patIff (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) :=
  localConseq_imp_globalConseq (localConseq_appl_left_neg_iff φ ψ χ)

/-- Right-applied negated antitonicity wrt global consequence:
$\varphi \to \psi \models_g (\neg \psi \cdot \chi) \to (\neg \varphi \cdot \chi)$
(`\eqref{right-apply-neg-gsc}`). -/
theorem globalConseq_appl_right_neg (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (Pattern.imp φ ψ)
      (Pattern.imp (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) :=
  localConseq_imp_globalConseq (localConseq_appl_right_neg φ ψ χ)

/-- Right-applied negated congruence wrt global consequence:
$\varphi \leftrightarrow \psi \models_g
(\neg \psi \cdot \chi) \leftrightarrow (\neg \varphi \cdot \chi)$
(`\eqref{right-apply-neg-dnd-gsc}`). -/
theorem globalConseq_appl_right_neg_iff (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (patIff φ ψ)
      (patIff (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) :=
  localConseq_imp_globalConseq (localConseq_appl_right_neg_iff φ ψ χ)

/-- Right-applied framing for $\Gamma \models_g$: $\Gamma \models_g \varphi \to \psi$ implies
$\Gamma \models_g (\varphi \cdot \chi) \to (\psi \cdot \chi)$ (`\eqref{framing-l-gsc-Gamma}`). -/
theorem globalConseqSet_appl_right {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig} (χ : Pattern Sig)
    (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_right φ ψ χ) h

/-- Right-applied equivalence framing for $\Gamma \models_g$:
$\Gamma \models_g \varphi \leftrightarrow \psi$ implies
$\Gamma \models_g (\varphi \cdot \chi) \leftrightarrow (\psi \cdot \chi)$
(`\eqref{framing-l-dnd-gsc-Gamma}`). -/
theorem globalConseqSet_appl_right_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : GlobalConseqSet.{u, v} Γ (patIff φ ψ)) :
    GlobalConseqSet.{u, v} Γ (patIff (Pattern.appl φ χ) (Pattern.appl ψ χ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_right_iff φ ψ χ) h

/-- Left-applied framing for $\Gamma \models_g$: $\Gamma \models_g \varphi \to \psi$ implies
$\Gamma \models_g (\chi \cdot \varphi) \to (\chi \cdot \psi)$ (`\eqref{framing-r-gsc-Gamma}`). -/
theorem globalConseqSet_appl_left {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig} (χ : Pattern Sig)
    (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_left φ ψ χ) h

/-- Left-applied equivalence framing for $\Gamma \models_g$:
$\Gamma \models_g \varphi \leftrightarrow \psi$ implies
$\Gamma \models_g (\chi \cdot \varphi) \leftrightarrow (\chi \cdot \psi)$
(`\eqref{framing-r-dnd-gsc-Gamma}`). -/
theorem globalConseqSet_appl_left_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : GlobalConseqSet.{u, v} Γ (patIff φ ψ)) :
    GlobalConseqSet.{u, v} Γ (patIff (Pattern.appl χ φ) (Pattern.appl χ ψ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_left_iff φ ψ χ) h

/-- Negated left-applied framing for $\Gamma \models_g$
(`\eqref{left-apply-neg-gsc-Gamma}`). -/
theorem globalConseqSet_appl_left_neg {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ
      (Pattern.imp (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_left_neg φ ψ χ) h

/-- Negated left-applied equivalence framing for $\Gamma \models_g$
(`\eqref{left-apply-neg-dnd-gsc-Gamma}`). -/
theorem globalConseqSet_appl_left_neg_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : GlobalConseqSet.{u, v} Γ (patIff φ ψ)) :
    GlobalConseqSet.{u, v} Γ
      (patIff (Pattern.appl χ (patNeg ψ)) (Pattern.appl χ (patNeg φ))) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_left_neg_iff φ ψ χ) h

/-- Negated right-applied framing for $\Gamma \models_g$
(`\eqref{right-apply-neg-gsc-Gamma}`). -/
theorem globalConseqSet_appl_right_neg {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : GlobalConseqSet.{u, v} Γ (Pattern.imp φ ψ)) :
    GlobalConseqSet.{u, v} Γ
      (Pattern.imp (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_right_neg φ ψ χ) h

/-- Negated right-applied equivalence framing for $\Gamma \models_g$
(`\eqref{right-apply-neg-dnd-gsc-Gamma}`). -/
theorem globalConseqSet_appl_right_neg_iff {Γ : Set (Pattern Sig)} {φ ψ : Pattern Sig}
    (χ : Pattern Sig) (h : GlobalConseqSet.{u, v} Γ (patIff φ ψ)) :
    GlobalConseqSet.{u, v} Γ
      (patIff (Pattern.appl (patNeg ψ) χ) (Pattern.appl (patNeg φ) χ)) :=
  (lem_gsc_gleq_Gamma Γ _ _).1 (globalConseq_appl_right_neg_iff φ ψ χ) h

/-- Left predicate-guarded framing for global consequence: if `σ` is a predicate pattern, then
$\sigma \to (\varphi \to \psi) \models_g \sigma \to ((\chi \cdot \varphi) \to (\chi \cdot \psi))$
(`\eqref{predicate-left-apply-to-gsc}`). -/
theorem globalConseq_predicate_appl_left {σ : Pattern Sig} (hσ : IsPredicate.{u, v} σ)
    (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (Pattern.imp σ (Pattern.imp φ ψ))
      (Pattern.imp σ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))) :=
  predicate_imp_globalConseq hσ (localConseq_appl_left φ ψ χ)

/-- Right predicate-guarded framing for global consequence: if `σ` is a predicate pattern, then
$\sigma \to (\varphi \to \psi) \models_g \sigma \to ((\varphi \cdot \chi) \to (\psi \cdot \chi))$
(`\eqref{predicate-right-apply-to-gsc}`). -/
theorem globalConseq_predicate_appl_right {σ : Pattern Sig} (hσ : IsPredicate.{u, v} σ)
    (φ ψ χ : Pattern Sig) :
    GlobalConseq.{u, v} (Pattern.imp σ (Pattern.imp φ ψ))
      (Pattern.imp σ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))) :=
  predicate_imp_globalConseq hσ (localConseq_appl_right φ ψ χ)

/-- Left predicate-guarded framing for $\Gamma \models_g$: if `σ` is a predicate pattern and
$\Gamma \models_g \sigma \to (\varphi \to \psi)$, then
$\Gamma \models_g \sigma \to ((\chi \cdot \varphi) \to (\chi \cdot \psi))$
(`\eqref{predicate-framing-l-gsc-Gamma}`). -/
theorem globalConseqSet_predicate_appl_left {Γ : Set (Pattern Sig)} {σ φ ψ : Pattern Sig}
    (hσ : IsPredicate.{u, v} σ) (χ : Pattern Sig)
    (h : GlobalConseqSet.{u, v} Γ (Pattern.imp σ (Pattern.imp φ ψ))) :
    GlobalConseqSet.{u, v} Γ
      (Pattern.imp σ (Pattern.imp (Pattern.appl χ φ) (Pattern.appl χ ψ))) :=
  predicate_imp_globalConseqSet hσ (localConseq_appl_left φ ψ χ) h

/-- Right predicate-guarded framing for $\Gamma \models_g$: if `σ` is a predicate pattern and
$\Gamma \models_g \sigma \to (\varphi \to \psi)$, then
$\Gamma \models_g \sigma \to ((\varphi \cdot \chi) \to (\psi \cdot \chi))$
(`\eqref{predicate-framing-r-gsc-Gamma}`). -/
theorem globalConseqSet_predicate_appl_right {Γ : Set (Pattern Sig)} {σ φ ψ : Pattern Sig}
    (hσ : IsPredicate.{u, v} σ) (χ : Pattern Sig)
    (h : GlobalConseqSet.{u, v} Γ (Pattern.imp σ (Pattern.imp φ ψ))) :
    GlobalConseqSet.{u, v} Γ
      (Pattern.imp σ (Pattern.imp (Pattern.appl φ χ) (Pattern.appl ψ χ))) :=
  predicate_imp_globalConseqSet hσ (localConseq_appl_right φ ψ χ) h

end GlobalApplicationFraming

end Papers.arxiv_2506_10088
