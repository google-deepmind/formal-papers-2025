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
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.Subpatterns
public import Papers.arxiv_2506_10088.Variables
public import Papers.arxiv_2506_10088.Positivity
public import Papers.arxiv_2506_10088.SubstitutionEVar
public import Papers.arxiv_2506_10088.Substitution
public import Papers.arxiv_2506_10088.SubstitutionFree
public import Papers.arxiv_2506_10088.SetTheoryAndFixpoints
public import Papers.arxiv_2506_10088.ContextsAndDerived
public import Papers.arxiv_2506_10088.Semantics

import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Bounded

/-!
# Semantic Substitution, Semantics of `ν`, and Fixpoint Operators in AML

This module formalizes Subsections 3.9–3.11 (semantic substitution for element and set
variables, semantics of `ν`, and the Knaster–Tarski pattern operators `fKntar`/`gKntar`) of
Laurenţiu Leuştean, *Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2506_10088.evalp_subfE`, `evalp_subfE_evar`, `valid_subfE_imp_ex`,
  `valid_forall_imp_subfE`, `evalp_subbE`, `valid_iff_subbE`.
- `Papers.arxiv_2506_10088.evalp_subfS`, `evalp_subfS_svar`, `evalp_subbS`, `valid_iff_subbS`.
- `Papers.arxiv_2506_10088.evalp_renameBoundVars`, `valid_iff_renameBoundVars`,
  `evalp_freeSubE`, `evalp_freeSubE_evar`, `valid_freeSubE_imp_ex`, `valid_forall_imp_freeSubE`,
  `evalp_freeSubS`, `models_freeSubS_of_models`.
- `Papers.arxiv_2506_10088.evalp_patNu`, `evalp_patNu_eq_nuSet`.
- `Papers.arxiv_2506_10088.fKntar`, `gKntar`, `fKntar_monotone`, `gKntar_monotone`,
  `evalp_mu_eq_muSet`, `evalp_nu_eq_nuSet`, `evalp_mu_eq_lfp`, `evalp_nu_eq_gfp`,
  `fKntar_mu_fixpoint`, `fKntar_nu_fixpoint`, `evalp_mu_subset_of_fixpoint`,
  `subset_evalp_nu_of_fixpoint`.

## Source correspondence

- `AML-semantics-substitution.tex` (`\label{eval-subfvpxdeltagma}`, `\eqref{exists-axiom}`,
  `\eqref{forall-axiom}`).
- `AML-semantics-substitution-svar.tex`.
- `AML-semantics-nu.tex`.
- `AML-semantics-lfn-lgn.tex`.

## Formalization Notes

- Typographical slips in source proofs only (all proposition statements are sound):
  `AML-semantics-substitution.tex:28,37` and `AML-semantics-substitution-svar.tex:24,34` write
  $x \in FV(\psi), x \in FV(\chi)$ (resp. $X$) instead of disjunction from
  $x \in FV(\psi \cdot \chi)$ / $FV(\psi \to \chi)$; `AML-semantics-substitution-svar.tex:115`
  repeats `Subb^X_Y ψ` in place of `Subb^X_Y χ`, and line 129 writes `\bigcap` in place of
  `\bigcup` for $\exists x$.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section ElementVariableSemanticSubstitution

variable {Sig : Type u}

private theorem evalp_updateE_of_not_mem {A : AMLStructure.{u, v} Sig} (e : Valuation A)
    {z : EVar} {δ : Pattern Sig} (hz : z ∉ freeEVar δ) (a : A.Carrier) :
    evalp A (e.updateE z a) δ = evalp A e δ :=
  evalp_eq_of_eqOn_freeVars
    (fun y hy => Valuation.updateE_evarVal_ne e (fun h : y = z => hz (h ▸ hy)) a)
    (fun Y _ => Valuation.updateE_svarVal e z a Y)

private theorem evalp_updateS_of_not_mem {A : AMLStructure.{u, v} Sig} (e : Valuation A)
    {Z : SVar} {δ : Pattern Sig} (hZ : Z ∉ freeSVar δ) (B : Set A.Carrier) :
    evalp A (e.updateS Z B) δ = evalp A e δ :=
  evalp_eq_of_eqOn_freeVars
    (fun y _ => Valuation.updateS_evarVal e Z B y)
    (fun Y hY => Valuation.updateS_svarVal_ne e (fun h : Y = Z => hZ (h ▸ hY)) B)

private theorem evalp_subfE_of_not_mem {A : AMLStructure.{u, v} Sig} {x : EVar}
    {δ φ : Pattern Sig} (hx : x ∉ freeEVar φ) (e : Valuation A) (c : A.Carrier) :
    evalp A e (subfE x δ φ) = evalp A (e.updateE x c) φ := by
  rw [subfE_of_not_mem_freeEVar hx, evalp_updateE_of_not_mem e hx c]

/-- Proposition `\ref{eval-subfvpxdeltagma}`: if `x` is free for `δ` in `φ` and `δ` evaluates
to singletons under every valuation, then `e⁺(Subf^x_δ φ) = (e_{x ↦ c})⁺(φ)` when
`e⁺(δ) = {c}`. -/
theorem evalp_subfE {A : AMLStructure.{u, v} Sig} {x : EVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForE x δ φ)
    (hsing : ∀ e' : Valuation A, ∃ c : A.Carrier, evalp A e' δ = {c}) :
    ∀ (e : Valuation A) (c : A.Carrier), evalp A e δ = {c} →
      evalp A e (subfE x δ φ) = evalp A (e.updateE x c) φ := by
  induction φ using Pattern.ind with
  | hevar z =>
    intro e c hc
    by_cases hxz : x = z <;> [subst hxz; skip] <;> simp [*, Ne.symm]
  | hsvar _ | hconst _ => intro e c _; simp
  | happl ψ χ ih1 ih2 =>
    intro e c hc
    simp only [isFreeForE_appl] at hfree
    simp [ih1 hfree.1 e c hc, ih2 hfree.2 e c hc]
  | himp ψ χ ih1 ih2 =>
    intro e c hc
    simp only [isFreeForE_imp] at hfree
    simp [ih1 hfree.1 e c hc, ih2 hfree.2 e c hc]
  | hex z ψ ih =>
    intro e c hc
    by_cases hxz : x = z
    · subst hxz; exact evalp_subfE_of_not_mem (by simp) e c
    · by_cases hxψ : x ∈ freeEVar ψ
      · simp only [isFreeForE_ex] at hfree
        have hzδ : z ∉ freeEVar δ := fun hz => hfree.1 hz hxz hxψ
        simp only [subfE_ex_ne hxz, evalp_ex]; congr 1; funext a
        obtain ⟨c', hc'⟩ := hsing (e.updateE z a)
        have hcc' : c' = c :=
          Set.singleton_eq_singleton_iff.mp (by rw [← hc', evalp_updateE_of_not_mem e hzδ a, hc])
        subst hcc'
        rw [ih hfree.2 (e.updateE z a) c' hc', Valuation.updateE_updateE_comm e (Ne.symm hxz)]
      · exact evalp_subfE_of_not_mem (by simp [hxψ]) e c
  | hmu Z ψ ih =>
    intro e c hc
    by_cases hxψ : x ∈ freeEVar ψ
    · simp only [isFreeForE_mu] at hfree
      have hZδ : Z ∉ freeSVar δ := fun hZ => hfree.1 hZ hxψ
      simp only [subfE_mu, evalp_mu]; refine congrArg muSet (funext fun B => ?_)
      obtain ⟨c', hc'⟩ := hsing (e.updateS Z B)
      have hcc' : c' = c :=
        Set.singleton_eq_singleton_iff.mp (by rw [← hc', evalp_updateS_of_not_mem e hZδ B, hc])
      subst hcc'
      rw [ih hfree.2 (e.updateS Z B) c' hc', Valuation.updateE_updateS_comm]
    · exact evalp_subfE_of_not_mem (by simp [hxψ]) e c

/-- Corollary `\ref{eval-subfvpxpy}`: if `x` is free for `y` in `φ`, then
`e⁺(Subf^x_y φ) = (e_{x ↦ e(y)})⁺(φ)`. -/
theorem evalp_subfE_evar {A : AMLStructure.{u, v} Sig} {x y : EVar} {φ : Pattern Sig}
    (hfree : IsFreeForE x (Pattern.evar y) φ) (e : Valuation A) :
    evalp A e (subfE x (Pattern.evar y) φ) = evalp A (e.updateE x (e.evarVal y)) φ :=
  evalp_subfE hfree (fun e' => ⟨e'.evarVal y, evalp_evar A e' y⟩) e (e.evarVal y)
    (evalp_evar A e y)

/-- Satisfaction form of `\eqref{exists-axiom-subfvpxy}`: if `x` is free for `y` in `φ`, then
`A ⊨ (Subf^x_y φ → ∃ x. φ)[e]`. -/
theorem satisfies_subfE_imp_ex {A : AMLStructure.{u, v} Sig} {x y : EVar} {φ : Pattern Sig}
    (hfree : IsFreeForE x (Pattern.evar y) φ) (e : Valuation A) :
    Satisfies A e (Pattern.imp (subfE x (Pattern.evar y) φ) (Pattern.ex x φ)) := by
  rw [satisfies_imp_iff, evalp_subfE_evar hfree e, evalp_ex]
  exact fun _ ha => Set.mem_iUnion.mpr ⟨e.evarVal y, ha⟩

/-- Proposition `\ref{exists-forall-substitution-subfvpxy}`(1): if `x` is free for `y` in `φ`,
then `⊨ Subf^x_y φ → ∃ x. φ`. -/
theorem valid_subfE_imp_ex {x y : EVar} {φ : Pattern Sig}
    (hfree : IsFreeForE x (Pattern.evar y) φ) :
    Valid.{u, v} (Pattern.imp (subfE x (Pattern.evar y) φ) (Pattern.ex x φ)) :=
  (valid_def _).mpr fun A => (models_def A _).mpr fun e => satisfies_subfE_imp_ex hfree e

/-- Satisfaction form of `\eqref{forall-axiom-subfvpxy}`: if `x` is free for `y` in `φ`, then
`A ⊨ (∀ x. φ → Subf^x_y φ)[e]`. -/
theorem satisfies_forall_imp_subfE {A : AMLStructure.{u, v} Sig} {x y : EVar} {φ : Pattern Sig}
    (hfree : IsFreeForE x (Pattern.evar y) φ) (e : Valuation A) :
    Satisfies A e (Pattern.imp (patForall x φ) (subfE x (Pattern.evar y) φ)) := by
  rw [satisfies_imp_iff, evalp_subfE_evar hfree e, evalp_patForall]
  exact fun _ ha => Set.mem_iInter.mp ha (e.evarVal y)

/-- Proposition `\ref{exists-forall-substitution-subfvpxy}`(2): if `x` is free for `y` in `φ`,
then `⊨ ∀ x. φ → Subf^x_y φ`. -/
theorem valid_forall_imp_subfE {x y : EVar} {φ : Pattern Sig}
    (hfree : IsFreeForE x (Pattern.evar y) φ) :
    Valid.{u, v} (Pattern.imp (patForall x φ) (subfE x (Pattern.evar y) φ)) :=
  (valid_def _).mpr fun A => (models_def A _).mpr fun e => satisfies_forall_imp_subfE hfree e

/-- Valuation invariance under bounded element-variable substitution when `y ∉ occEVar φ`
(Proposition `\ref{bounded-subst-equiv-x}`). -/
theorem evalp_subbE {A : AMLStructure.{u, v} Sig} {y : EVar} {φ : Pattern Sig}
    (hy : y ∉ occEVar φ) (x : EVar) (e : Valuation A) :
    evalp A e (subbE x y φ) = evalp A e φ := by
  by_cases hxy : x = y
  · subst hxy; rw [subbE_self]
  · induction φ using Pattern.ind generalizing e with
    | hevar _ | hsvar _ | hconst _ => simp
    | happl ψ χ ih1 ih2 =>
      simp only [occEVar_appl, Set.mem_union, not_or] at hy; simp [ih1 hy.1, ih2 hy.2]
    | himp ψ χ ih1 ih2 =>
      simp only [occEVar_imp, Set.mem_union, not_or] at hy; simp [ih1 hy.1, ih2 hy.2]
    | hex z ψ ih =>
      simp only [occEVar_ex, Set.mem_insert_iff, not_or] at hy
      by_cases hxz : x = z
      · subst hxz; simp only [subbE_ex_self, evalp_ex]; congr 1; funext a
        have hfree := subbE_isFreeForE hxy hy.2
        have hyfree : y ∉ freeEVar (subbE x y ψ) :=
          fun hm => hy.2 (freeEVar_subset_occEVar (freeEVar_subbE_subset x y ψ hm))
        rw [evalp_subfE_evar hfree (e.updateE y a), Valuation.updateE_evarVal_self,
          Valuation.updateE_updateE_comm e (Ne.symm hxy),
          evalp_updateE_of_not_mem (e.updateE x a) hyfree a, ih hy.2]
      · simp only [subbE_ex_ne hxz, evalp_ex]; congr 1; funext a; exact ih hy.2 (e.updateE z a)
    | hmu Z ψ ih =>
      simp only [occEVar_mu] at hy; simp only [subbE_mu, evalp_mu]
      exact congrArg muSet (funext fun B => ih hy (e.updateS Z B))

/-- Satisfaction invariance under bounded element-variable substitution when `y ∉ occEVar φ`. -/
theorem satisfies_iff_subbE {A : AMLStructure.{u, v} Sig} {y : EVar} {φ : Pattern Sig}
    (hy : y ∉ occEVar φ) (x : EVar) (e : Valuation A) :
    Satisfies A e φ ↔ Satisfies A e (subbE x y φ) := by
  rw [satisfies_def, satisfies_def, evalp_subbE hy x e]

/-- Model invariance under bounded element-variable substitution when `y ∉ occEVar φ`. -/
theorem models_iff_subbE {A : AMLStructure.{u, v} Sig} {y : EVar} {φ : Pattern Sig}
    (hy : y ∉ occEVar φ) (x : EVar) :
    Models A φ ↔ Models A (subbE x y φ) := by
  simp only [models_def, satisfies_iff_subbE hy x]

/-- Proposition `\ref{bounded-subst-equiv-x}`: if `y` does not occur in `φ`, then
`⊨ φ ↔ Subb^x_y φ`. -/
theorem valid_iff_subbE {y : EVar} {φ : Pattern Sig} (hy : y ∉ occEVar φ) (x : EVar) :
    Valid.{u, v} (patIff φ (subbE x y φ)) :=
  (valid_def _).mpr fun A => (models_def A _).mpr fun e =>
    (satisfies_patIff_iff _ _).mpr (evalp_subbE hy x e).symm

end ElementVariableSemanticSubstitution

section SetVariableSemanticSubstitution

variable {Sig : Type u}

private theorem evalp_subfS_of_not_mem {A : AMLStructure.{u, v} Sig} {X : SVar}
    {δ φ : Pattern Sig} (hX : X ∉ freeSVar φ) (e : Valuation A) :
    evalp A e (subfS X δ φ) = evalp A (e.updateS X (evalp A e δ)) φ := by
  rw [subfS_of_not_mem_freeSVar hX, evalp_updateS_of_not_mem e hX (evalp A e δ)]

/-- Proposition `\ref{eval-subfvpXdelta}`: if `X` is free for `δ` in `φ`, then
`e⁺(Subf^X_δ φ) = (e_{X ↦ e⁺(δ)})⁺(φ)`. -/
theorem evalp_subfS {A : AMLStructure.{u, v} Sig} {X : SVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForS X δ φ) (e : Valuation A) :
    evalp A e (subfS X δ φ) = evalp A (e.updateS X (evalp A e δ)) φ := by
  induction φ using Pattern.ind generalizing e with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases hXZ : X = Z <;> [subst hXZ; skip] <;> simp [*, Ne.symm]
  | happl ψ χ ih1 ih2 =>
    simp only [isFreeForS_appl] at hfree; simp [ih1 hfree.1 e, ih2 hfree.2 e]
  | himp ψ χ ih1 ih2 =>
    simp only [isFreeForS_imp] at hfree; simp [ih1 hfree.1 e, ih2 hfree.2 e]
  | hex x ψ ih =>
    by_cases hXψ : X ∈ freeSVar ψ
    · simp only [isFreeForS_ex] at hfree
      have hxδ : x ∉ freeEVar δ := fun hx => hfree.1 hx hXψ
      simp only [subfS_ex, evalp_ex]; congr 1; funext a
      rw [ih hfree.2 (e.updateE x a), evalp_updateE_of_not_mem e hxδ a,
        Valuation.updateE_updateS_comm]
    · exact evalp_subfS_of_not_mem (by simp [hXψ]) e
  | hmu Z ψ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; exact evalp_subfS_of_not_mem (by simp) e
    · by_cases hXψ : X ∈ freeSVar ψ
      · simp only [isFreeForS_mu] at hfree
        have hZδ : Z ∉ freeSVar δ := fun hZ => hfree.1 hZ hXZ hXψ
        simp only [subfS_mu_ne hXZ, evalp_mu]; refine congrArg muSet (funext fun B => ?_)
        rw [ih hfree.2 (e.updateS Z B), evalp_updateS_of_not_mem e hZδ B,
          Valuation.updateS_updateS_comm e (Ne.symm hXZ)]
      · exact evalp_subfS_of_not_mem (by simp [hXψ]) e

/-- Corollary `\ref{eval-subfvpXpY}`: if `X` is free for `Y` in `φ`, then
`e⁺(Subf^X_Y φ) = (e_{X ↦ e(Y)})⁺(φ)`. -/
theorem evalp_subfS_svar {A : AMLStructure.{u, v} Sig} {X Y : SVar} {φ : Pattern Sig}
    (hfree : IsFreeForS X (Pattern.svar Y) φ) (e : Valuation A) :
    evalp A e (subfS X (Pattern.svar Y) φ) = evalp A (e.updateS X (e.svarVal Y)) φ := by
  rw [evalp_subfS hfree e, evalp_svar]

/-- Valuation invariance under bounded set-variable substitution when `Y ∉ occSVar φ`
(Proposition `\ref{bounded-subst-equiv-X}`). -/
theorem evalp_subbS {A : AMLStructure.{u, v} Sig} {Y : SVar} {φ : Pattern Sig}
    (hY : Y ∉ occSVar φ) (X : SVar) (e : Valuation A) :
    evalp A e (subbS X Y φ) = evalp A e φ := by
  by_cases hXY : X = Y
  · subst hXY; rw [subbS_self]
  · induction φ using Pattern.ind generalizing e with
    | hevar _ | hsvar _ | hconst _ => simp
    | happl ψ χ ih1 ih2 =>
      simp only [occSVar_appl, Set.mem_union, not_or] at hY; simp [ih1 hY.1, ih2 hY.2]
    | himp ψ χ ih1 ih2 =>
      simp only [occSVar_imp, Set.mem_union, not_or] at hY; simp [ih1 hY.1, ih2 hY.2]
    | hex x ψ ih =>
      simp only [occSVar_ex] at hY; simp only [subbS_ex, evalp_ex]; congr 1; funext a
      exact ih hY (e.updateE x a)
    | hmu Z ψ ih =>
      simp only [occSVar_mu, Set.mem_insert_iff, not_or] at hY
      by_cases hXZ : X = Z
      · subst hXZ; simp only [subbS_mu_self, evalp_mu]; refine congrArg muSet (funext fun B => ?_)
        have hfree := subbS_isFreeForS hXY hY.2
        have hYfree : Y ∉ freeSVar (subbS X Y ψ) :=
          fun hm => hY.2 (freeSVar_subset_occSVar (freeSVar_subbS_subset X Y ψ hm))
        rw [evalp_subfS_svar hfree (e.updateS Y B), Valuation.updateS_svarVal_self,
          Valuation.updateS_updateS_comm e (Ne.symm hXY),
          evalp_updateS_of_not_mem (e.updateS X B) hYfree B, ih hY.2]
      · simp only [subbS_mu_ne hXZ, evalp_mu]
        exact congrArg muSet (funext fun B => ih hY.2 (e.updateS Z B))

/-- Satisfaction invariance under bounded set-variable substitution when `Y ∉ occSVar φ`. -/
theorem satisfies_iff_subbS {A : AMLStructure.{u, v} Sig} {Y : SVar} {φ : Pattern Sig}
    (hY : Y ∉ occSVar φ) (X : SVar) (e : Valuation A) :
    Satisfies A e φ ↔ Satisfies A e (subbS X Y φ) := by
  rw [satisfies_def, satisfies_def, evalp_subbS hY X e]

/-- Model invariance under bounded set-variable substitution when `Y ∉ occSVar φ`. -/
theorem models_iff_subbS {A : AMLStructure.{u, v} Sig} {Y : SVar} {φ : Pattern Sig}
    (hY : Y ∉ occSVar φ) (X : SVar) :
    Models A φ ↔ Models A (subbS X Y φ) := by
  simp only [models_def, satisfies_iff_subbS hY X]

/-- Proposition `\ref{bounded-subst-equiv-X}`: if `Y` does not occur in `φ`, then
`⊨ φ ↔ Subb^X_Y φ`. -/
theorem valid_iff_subbS {Y : SVar} {φ : Pattern Sig} (hY : Y ∉ occSVar φ) (X : SVar) :
    Valid.{u, v} (patIff φ (subbS X Y φ)) :=
  (valid_def _).mpr fun A => (models_def A _).mpr fun e =>
    (satisfies_patIff_iff _ _).mpr (evalp_subbS hY X e).symm

end SetVariableSemanticSubstitution

section FreeSubstitutionSemantics

variable {Sig : Type u}

/-- Deterministic capture-avoiding renaming preserves pattern evaluation under every
`(A, e)`. -/
theorem evalp_renameBoundVars (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ δ : Pattern Sig) :
    evalp A e (renameBoundVars φ δ) = evalp A e φ := by
  have hrel : ∀ (e' : Valuation A), evalp A e' (renameBoundVars φ δ) = evalp A e' φ := by
    refine renameBoundVars_preserves_rel
      (P := fun ψ => ∀ (e' : Valuation A), evalp A e' ψ = evalp A e' φ)
      (fun u z ψ hz hψ e' => ?_) (fun U Z ψ hZ hψ e' => ?_) (fun _ => rfl)
    · rw [evalp_subbE hz u e', hψ e']
    · rw [evalp_subbS hZ U e', hψ e']
  exact hrel e

/-- Capture-avoiding renaming preserves valuation satisfaction. -/
theorem satisfies_iff_renameBoundVars (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ δ : Pattern Sig) :
    Satisfies A e φ ↔ Satisfies A e (renameBoundVars φ δ) := by
  rw [satisfies_def, satisfies_def, evalp_renameBoundVars]

/-- Capture-avoiding renaming preserves structure satisfaction (`Models`). -/
theorem models_iff_renameBoundVars (A : AMLStructure.{u, v} Sig) (φ δ : Pattern Sig) :
    Models A φ ↔ Models A (renameBoundVars φ δ) := by
  simp only [models_def]
  exact forall_congr' fun e => satisfies_iff_renameBoundVars A e φ δ

/-- Capture-avoiding renaming produces a globally equivalent pattern: `⊨ φ ↔ θ`. -/
theorem valid_iff_renameBoundVars (φ δ : Pattern Sig) :
    Valid.{u, v} (patIff φ (renameBoundVars φ δ)) :=
  (valid_def _).mpr fun A => (models_def A _).mpr fun e =>
    (satisfies_patIff_iff _ _).mpr (evalp_renameBoundVars A e φ δ).symm

/-- Semantic substitution for capture-avoiding element-variable substitution `freeSubE` when
`δ` evaluates to singletons under every valuation. -/
theorem evalp_freeSubE {A : AMLStructure.{u, v} Sig} {x : EVar} {δ φ : Pattern Sig}
    (hsing : ∀ e' : Valuation A, ∃ c : A.Carrier, evalp A e' δ = {c})
    (e : Valuation A) (c : A.Carrier) (hc : evalp A e δ = {c}) :
    evalp A e (freeSubE x δ φ) = evalp A (e.updateE x c) φ := by
  by_cases hfree : IsFreeForE x δ φ
  · rw [freeSubE_of_isFreeForE hfree, evalp_subfE hfree hsing e c hc]
  · rw [freeSubE_of_not_isFreeForE hfree,
      evalp_subfE (isFreeForE_renameVars x δ φ) hsing e c hc, evalp_renameBoundVars]

/-- Semantic substitution for capture-avoiding variable-for-variable substitution `φ_x(y)`. -/
theorem evalp_freeSubE_evar (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (x y : EVar) (φ : Pattern Sig) :
    evalp A e (freeSubE x (Pattern.evar y) φ) = evalp A (e.updateE x (e.evarVal y)) φ :=
  evalp_freeSubE (fun e' => ⟨e'.evarVal y, evalp_evar A e' y⟩) e (e.evarVal y)
    (evalp_evar A e y)

/-- Satisfaction form of `\eqref{exists-axiom}`: `A ⊨ (φ_x(y) → ∃ x. φ)[e]`. -/
theorem satisfies_freeSubE_imp_ex (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (x y : EVar) (φ : Pattern Sig) :
    Satisfies A e (Pattern.imp (freeSubE x (Pattern.evar y) φ) (Pattern.ex x φ)) := by
  rw [satisfies_imp_iff, evalp_freeSubE_evar A e x y φ, evalp_ex]
  exact fun _ ha => Set.mem_iUnion.mpr ⟨e.evarVal y, ha⟩

/-- Validity `\eqref{exists-axiom}`: `⊨ φ_x(y) → ∃ x. φ`. -/
theorem valid_freeSubE_imp_ex (x y : EVar) (φ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp (freeSubE x (Pattern.evar y) φ) (Pattern.ex x φ)) :=
  (valid_def _).mpr fun A => (models_def A _).mpr fun e => satisfies_freeSubE_imp_ex A e x y φ

/-- Satisfaction form of `\eqref{forall-axiom}`: `A ⊨ (∀ x. φ → φ_x(y))[e]`. -/
theorem satisfies_forall_imp_freeSubE (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (x y : EVar) (φ : Pattern Sig) :
    Satisfies A e (Pattern.imp (patForall x φ) (freeSubE x (Pattern.evar y) φ)) := by
  rw [satisfies_imp_iff, evalp_freeSubE_evar A e x y φ, evalp_patForall]
  exact fun _ ha => Set.mem_iInter.mp ha (e.evarVal y)

/-- Validity `\eqref{forall-axiom}`: `⊨ ∀ x. φ → φ_x(y)`. -/
theorem valid_forall_imp_freeSubE (x y : EVar) (φ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp (patForall x φ) (freeSubE x (Pattern.evar y) φ)) :=
  (valid_def _).mpr fun A => (models_def A _).mpr fun e =>
    satisfies_forall_imp_freeSubE A e x y φ

/-- Semantic substitution for capture-avoiding set-variable substitution `φ_X(δ)`:
`e⁺(FSub^X_δ φ) = (e_{X ↦ e⁺(δ)})⁺(φ)`. -/
theorem evalp_freeSubS (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (X : SVar) (δ φ : Pattern Sig) :
    evalp A e (freeSubS X δ φ) = evalp A (e.updateS X (evalp A e δ)) φ := by
  by_cases hfree : IsFreeForS X δ φ
  · rw [freeSubS_of_isFreeForS hfree, evalp_subfS hfree e]
  · rw [freeSubS_of_not_isFreeForS hfree, evalp_subfS (isFreeForS_renameVars X δ φ) e,
      evalp_renameBoundVars]

/-- Set-variable substitution preserves structure satisfaction (`Models`):
`A ⊨ φ` implies `A ⊨ φ_X(δ)`. -/
theorem models_freeSubS_of_models {A : AMLStructure.{u, v} Sig} {X : SVar} {δ φ : Pattern Sig}
    (h : Models A φ) : Models A (freeSubS X δ φ) := by
  rw [models_def] at h ⊢
  intro e
  rw [satisfies_def, evalp_freeSubS]
  exact (satisfies_def _ _ _).mp (h (e.updateS X (evalp A e δ)))

/-- Set-variable substitution preserves validity: `⊨ φ` implies `⊨ φ_X(δ)`. -/
theorem valid_freeSubS_of_valid {X : SVar} {δ φ : Pattern Sig} (h : Valid.{u, v} φ) :
    Valid.{u, v} (freeSubS X δ φ) := by
  rw [valid_def] at h ⊢
  exact fun A => models_freeSubS_of_models (h A)

end FreeSubstitutionSemantics

section SemanticsOfNu

variable {Sig : Type u}

/-- Proposition `\ref{val-patterns-nu}`: evaluation of the derived greatest fixpoint pattern
`ν X. φ = ¬ μ X. ¬ Subf^X_{¬ X} φ`. -/
theorem evalp_patNu (A : AMLStructure.{u, v} Sig) (e : Valuation A) (X : SVar)
    (φ : Pattern Sig) :
    evalp A e (patNu X φ) =
      ⋃ D ∈ { D : Set A.Carrier | D ⊆ evalp A (e.updateS X D) φ }, D := by
  have hfree : IsFreeForS X (patNeg (Pattern.svar X)) φ := by
    rw [patNeg_def, patBot_def]
    exact isFreeForS_neg_svar X 0 φ
  ext a
  simp only [patNu_def, evalp_patNeg, evalp_mu_eq_iInter, Set.mem_compl_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨B, hB, haB⟩
    refine ⟨Bᶜ, ?_, haB⟩
    have hsub : evalp A (e.updateS X B) (subfS X (patNeg (Pattern.svar X)) φ) =
        evalp A (e.updateS X Bᶜ) φ := by
      rw [evalp_subfS hfree (e.updateS X B), evalp_patNeg, evalp_svar,
        Valuation.updateS_svarVal_self, Valuation.updateS_updateS_idem]
    rw [← hsub]
    intro x hx
    by_contra hxB
    exact hx (hB hxB)
  · rintro ⟨D, hD, haD⟩
    refine ⟨Dᶜ, ?_, by simpa using haD⟩
    have hsub : evalp A (e.updateS X Dᶜ) (subfS X (patNeg (Pattern.svar X)) φ) =
        evalp A (e.updateS X D) φ := by
      rw [evalp_subfS hfree (e.updateS X Dᶜ), evalp_patNeg, evalp_svar,
        Valuation.updateS_svarVal_self, compl_compl_eq, Valuation.updateS_updateS_idem]
    rw [hsub]
    intro x hx hxD
    exact hx (hD hxD)

end SemanticsOfNu

section FixpointOperators

variable {Sig : Type u}

/-- Knaster–Tarski set operator `F^{A, e}_{φ, X}(B) = (e_{X ↦ B})⁺(φ)`
(`AML-semantics-lfn-lgn.tex:4-5`). -/
def fKntar (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig) (X : SVar)
    (B : Set A.Carrier) : Set A.Carrier :=
  evalp A (e.updateS X B) φ

/-- Definitional unfolding of `fKntar`. -/
theorem fKntar_def (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig)
    (X : SVar) :
    fKntar A e φ X = fun B => evalp A (e.updateS X B) φ := by
  funext B; rw [fKntar]

@[simp] theorem fKntar_apply (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig)
    (X : SVar) (B : Set A.Carrier) :
    fKntar A e φ X B = evalp A (e.updateS X B) φ := by
  rw [fKntar]

/-- Complemented Knaster–Tarski set operator `G^{A, e}_{φ, X}(B) = (F^{A, e}_{φ, X}(B))ᶜ`
(`AML-semantics-lfn-lgn.tex:6`). -/
def gKntar (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig) (X : SVar)
    (B : Set A.Carrier) : Set A.Carrier :=
  (fKntar A e φ X B)ᶜ

/-- Definitional unfolding of `gKntar`. -/
theorem gKntar_def (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig)
    (X : SVar) :
    gKntar A e φ X = fun B => (fKntar A e φ X B)ᶜ := by
  funext B; rw [gKntar]

@[simp] theorem gKntar_apply (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig)
    (X : SVar) (B : Set A.Carrier) :
    gKntar A e φ X B = (evalp A (e.updateS X B) φ)ᶜ := by
  rw [gKntar, fKntar_apply]

private theorem fKntar_gKntar_monotone (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig)
    (X : SVar) :
    ∀ (e : Valuation A),
      (IsPositiveIn φ X → Monotone (fKntar A e φ X)) ∧
      (IsNegativeIn φ X → Monotone (gKntar A e φ X)) := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ =>
    intro e
    exact ⟨fun _ B C _ => by simp, fun _ B C _ => by simp⟩
  | hsvar Y =>
    intro e
    refine ⟨fun _ B C hBC => ?_, fun hneg B C _ => ?_⟩
    · by_cases hXY : X = Y
      · subst hXY; simpa using hBC
      · simp [Ne.symm hXY]
    · have hYX : Y ≠ X := (isNegativeIn_svar Y X).mp hneg
      simp [hYX]
  | happl ψ χ ih1 ih2 =>
    intro e
    refine ⟨fun hpos B C hBC => ?_, fun hneg B C hBC => ?_⟩
    · rw [isPositiveIn_appl] at hpos
      have h1 := (ih1 e).1 hpos.1 hBC
      have h2 := (ih2 e).1 hpos.2 hBC
      simp only [fKntar_apply, evalp_appl, AMLStructure.extApp_def] at h1 h2 ⊢
      exact appSet_mono h1 h2
    · rw [isNegativeIn_appl] at hneg
      have h1 := (subset_iff_compl_subset _ _).mpr ((ih1 e).2 hneg.1 hBC)
      have h2 := (subset_iff_compl_subset _ _).mpr ((ih2 e).2 hneg.2 hBC)
      simp only [gKntar_apply] at h1 h2 ⊢
      rw [← subset_iff_compl_subset]
      simp only [evalp_appl, AMLStructure.extApp_def]
      exact appSet_mono h1 h2
  | himp ψ χ ih1 ih2 =>
    intro e
    refine ⟨fun hpos B C hBC => ?_, fun hneg B C hBC => ?_⟩
    · rw [isPositiveIn_imp] at hpos
      have h1 := (ih1 e).2 hpos.1 hBC
      have h2 := (ih2 e).1 hpos.2 hBC
      simp only [fKntar_apply, gKntar_apply, evalp_imp_eq_compl_union] at h1 h2 ⊢
      exact Set.union_subset_union h1 h2
    · rw [isNegativeIn_imp] at hneg
      have h1 := (ih1 e).1 hneg.1 hBC
      have h2 := (ih2 e).2 hneg.2 hBC
      simp only [gKntar_apply, fKntar_apply, evalp_imp_eq_compl_union, compl_union_eq,
        compl_compl_eq] at h1 h2 ⊢
      exact Set.inter_subset_inter h1 h2
  | hex x ψ ih =>
    intro e
    refine ⟨fun hpos B C hBC => ?_, fun hneg B C hBC => ?_⟩
    · rw [isPositiveIn_ex] at hpos
      simp only [fKntar_apply, evalp_ex]
      intro a ha
      rcases Set.mem_iUnion.mp ha with ⟨d, hd⟩
      refine Set.mem_iUnion.mpr ⟨d, ?_⟩
      rw [← Valuation.updateE_updateS_comm] at hd ⊢
      exact (ih (e.updateE x d)).1 hpos hBC hd
    · rw [isNegativeIn_ex] at hneg
      simp only [gKntar_apply]
      rw [← subset_iff_compl_subset]
      simp only [evalp_ex]
      intro a ha
      rcases Set.mem_iUnion.mp ha with ⟨d, hd⟩
      refine Set.mem_iUnion.mpr ⟨d, ?_⟩
      have hsub := (ih (e.updateE x d)).2 hneg hBC
      simp only [gKntar_apply] at hsub
      rw [← subset_iff_compl_subset] at hsub
      simp only [Valuation.updateE_updateS_comm] at hsub
      exact hsub hd
  | hmu Z ψ ih =>
    intro e
    by_cases hZX : Z = X
    · subst hZX
      have heq : ∀ B C : Set A.Carrier,
          evalp A (e.updateS Z B) (Pattern.mu Z ψ) =
          evalp A (e.updateS Z C) (Pattern.mu Z ψ) := fun B C =>
        (evalp_updateS_of_not_mem e (by simp) B).trans
          (evalp_updateS_of_not_mem e (by simp) C).symm
      exact ⟨fun _ B C _ => by simp only [fKntar_apply]; exact (heq B C).subset,
        fun _ B C _ => by
          simp only [gKntar_apply]
          exact (subset_iff_compl_subset _ _).mp (heq C B).subset⟩
    · refine ⟨fun hpos B C hBC => ?_, fun hneg B C hBC => ?_⟩
      · rw [isPositiveIn_mu_ne hZX] at hpos
        simp only [fKntar_apply, evalp_mu_eq_iInter]
        intro a ha
        refine Set.mem_iInter₂.mpr fun D hD => Set.mem_iInter₂.mp ha D ?_
        have hsub := (ih (e.updateS Z D)).1 hpos hBC
        simp only [fKntar_apply] at hsub
        simp only [Valuation.updateS_updateS_comm e hZX] at hsub
        exact hsub.trans hD
      · rw [isNegativeIn_mu_ne hZX] at hneg
        simp only [gKntar_apply]
        rw [← subset_iff_compl_subset]
        simp only [evalp_mu_eq_iInter]
        intro a ha
        refine Set.mem_iInter₂.mpr fun D hD => Set.mem_iInter₂.mp ha D ?_
        have hsub := (ih (e.updateS Z D)).2 hneg hBC
        simp only [gKntar_apply] at hsub
        rw [← subset_iff_compl_subset] at hsub
        simp only [Valuation.updateS_updateS_comm e hZX] at hsub
        exact hsub.trans hD

/-- Proposition `\ref{fkntar-monotone}`(i): if `φ` is positive in `X`, then `fKntar A e φ X`
is monotone. -/
theorem fKntar_monotone (A : AMLStructure.{u, v} Sig) (e : Valuation A) {φ : Pattern Sig}
    {X : SVar} (hpos : IsPositiveIn φ X) : Monotone (fKntar A e φ X) :=
  (fKntar_gKntar_monotone A φ X e).1 hpos

/-- Proposition `\ref{fkntar-monotone}`(ii): if `φ` is negative in `X`, then `gKntar A e φ X`
is monotone. -/
theorem gKntar_monotone (A : AMLStructure.{u, v} Sig) (e : Valuation A) {φ : Pattern Sig}
    {X : SVar} (hneg : IsNegativeIn φ X) : Monotone (gKntar A e φ X) :=
  (fKntar_gKntar_monotone A φ X e).2 hneg

/-- Evaluation of `μ X. φ` equals `muSet (fKntar A e φ X)`. -/
theorem evalp_mu_eq_muSet (A : AMLStructure.{u, v} Sig) (e : Valuation A) (X : SVar)
    (φ : Pattern Sig) :
    evalp A e (Pattern.mu X φ) = muSet (fKntar A e φ X) := by
  rw [evalp_mu]
  exact congrArg muSet (fKntar_def A e φ X).symm

/-- Evaluation of `ν X. φ` equals `nuSet (fKntar A e φ X)`. -/
theorem evalp_nu_eq_nuSet (A : AMLStructure.{u, v} Sig) (e : Valuation A) (X : SVar)
    (φ : Pattern Sig) :
    evalp A e (patNu X φ) = nuSet (fKntar A e φ X) := by
  rw [evalp_patNu, nuSet_def]
  simp only [fKntar_apply]

/-- Alias for `evalp_nu_eq_nuSet`. -/
theorem evalp_patNu_eq_nuSet (A : AMLStructure.{u, v} Sig) (e : Valuation A) (X : SVar)
    (φ : Pattern Sig) :
    evalp A e (patNu X φ) = nuSet (fKntar A e φ X) :=
  evalp_nu_eq_nuSet A e X φ

/-- Bridge identifying `evalp A e (Pattern.mu X φ)` with `OrderHom.lfp` when `φ` is positive
in `X`. -/
theorem evalp_mu_eq_lfp (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) :
    evalp A e (Pattern.mu X φ) =
      OrderHom.lfp ⟨fKntar A e φ X, fKntar_monotone A e hpos⟩ := by
  rw [evalp_mu_eq_muSet, muSet_eq_orderHom_lfp]

/-- Bridge identifying `evalp A e (patNu X φ)` with `OrderHom.gfp` when `φ` is positive in
`X`. -/
theorem evalp_nu_eq_gfp (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) :
    evalp A e (patNu X φ) =
      OrderHom.gfp ⟨fKntar A e φ X, fKntar_monotone A e hpos⟩ := by
  rw [evalp_nu_eq_nuSet, nuSet_eq_orderHom_gfp]

/-- Intersection-of-fixpoints characterization of `e⁺(μ X. φ)` when `φ` is positive in `X`. -/
theorem evalp_mu_eq_sInf_fixpoints (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) :
    evalp A e (Pattern.mu X φ) =
      ⋂ D ∈ { D : Set A.Carrier | evalp A (e.updateS X D) φ = D }, D := by
  rw [evalp_mu_eq_muSet, muSet_eq_sInf_fixpoints (fKntar_monotone A e hpos)]
  simp only [fKntar_apply]

/-- Union-of-fixpoints characterization of `e⁺(ν X. φ)` when `φ` is positive in `X`. -/
theorem evalp_nu_eq_sSup_fixpoints (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) :
    evalp A e (patNu X φ) =
      ⋃ D ∈ { D : Set A.Carrier | evalp A (e.updateS X D) φ = D }, D := by
  rw [evalp_nu_eq_nuSet, nuSet_eq_sSup_fixpoints (fKntar_monotone A e hpos)]
  simp only [fKntar_apply]

/-- Proposition `\ref{fkntar-fp}`(i) for `μ`: when `φ` is positive in `X`, `e⁺(μ X. φ)` is a
fixpoint of `fKntar A e φ X`. -/
theorem fKntar_mu_fixpoint (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) :
    evalp A (e.updateS X (evalp A e (Pattern.mu X φ))) φ = evalp A e (Pattern.mu X φ) := by
  rw [evalp_mu_eq_muSet, ← fKntar_apply A e φ X (muSet (fKntar A e φ X))]
  exact muSet_fixpoint (fKntar_monotone A e hpos)

/-- Proposition `\ref{fkntar-fp}`(i) for `ν`: when `φ` is positive in `X`, `e⁺(ν X. φ)` is a
fixpoint of `fKntar A e φ X`. -/
theorem fKntar_nu_fixpoint (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) :
    evalp A (e.updateS X (evalp A e (patNu X φ))) φ = evalp A e (patNu X φ) := by
  rw [evalp_nu_eq_nuSet, ← fKntar_apply A e φ X (nuSet (fKntar A e φ X))]
  exact nuSet_fixpoint (fKntar_monotone A e hpos)

/-- Proposition `\ref{fkntar-fp}`(ii) for `μ`: when `φ` is positive in `X`, `e⁺(μ X. φ)` is
contained in every fixpoint `B` of `fKntar A e φ X`. -/
theorem evalp_mu_subset_of_fixpoint (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) {B : Set A.Carrier}
    (hB : evalp A (e.updateS X B) φ = B) :
    evalp A e (Pattern.mu X φ) ⊆ B := by
  rw [evalp_mu_eq_muSet]
  exact ((isLeastFixpoint_iff _ _).mp (muSet_isLeastFixpoint (fKntar_monotone A e hpos))).2 B
    (by simpa [fKntar_apply] using hB)

/-- Proposition `\ref{fkntar-fp}`(ii) for `ν`: when `φ` is positive in `X`, every fixpoint `B`
of `fKntar A e φ X` is contained in `e⁺(ν X. φ)`. -/
theorem subset_evalp_nu_of_fixpoint (A : AMLStructure.{u, v} Sig) (e : Valuation A) {X : SVar}
    {φ : Pattern Sig} (hpos : IsPositiveIn φ X) {B : Set A.Carrier}
    (hB : evalp A (e.updateS X B) φ = B) :
    B ⊆ evalp A e (patNu X φ) := by
  rw [evalp_nu_eq_nuSet]
  exact ((isGreatestFixpoint_iff _ _).mp
    (nuSet_isGreatestFixpoint (fKntar_monotone A e hpos))).2 B
    (by simpa [fKntar_apply] using hB)

end FixpointOperators

end Papers.arxiv_2506_10088
