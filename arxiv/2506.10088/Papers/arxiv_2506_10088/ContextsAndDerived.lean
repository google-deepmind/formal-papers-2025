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
public import Mathlib.Data.Set.Lattice.Indexed
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.Subpatterns
public import Papers.arxiv_2506_10088.Variables
public import Papers.arxiv_2506_10088.SubstitutionEVar
public import Papers.arxiv_2506_10088.Substitution
public import Papers.arxiv_2506_10088.SubstitutionFree
public import Papers.arxiv_2506_10088.Contexts

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Insert

/-!
# Context Substitution, Free Variables of Contexts, and Derived Connectives

This module re-exports `Papers.arxiv_2506_10088.Contexts` and formalizes the remainder of
Sections 2.9–2.10 of Laurenţiu Leuştean, *Notes on applicative matching logic*
(`arXiv:2506.10088v3`), under standard Lean axioms:

- **Context substitution (`substContextExpr`, `AMLContext.subst`,
  `AMLContext.subst_expr_eq_substContextExpr`, `AMLContext.substContextExpr_isPattern`)**:
  expression-replacement and recursive definitions of $C[\delta]$, their equivalence via
  `recursion_principle_contexts`, and pattern-preservation.
- **Free variables of contexts (`freeEVarContext`, `freeSVarContext`, `freeVarsContext`,
  `freeEVar_subst`, `freeSVar_subst`, `freeVars_subst`)**: recursive definitions via
  `AMLContext.fold`, uniqueness via `recursion_principle_contexts`, and exact identities
  $FV(C[\delta]) = FV(C) \cup FV(\delta)$.
- **Derived connectives and finite conjunctions/disjunctions (`patBot`, `patNeg`, `patTop`,
  `patOr`, `patAnd`, `patIff`, `patForall`, `patNu`, `finAnd`, `finOr`)**: all derived
  abbreviations, their free-variable identities (using `isFreeForS_neg_svar` for $\nu X.\,\varphi$),
  and $n \ge 1$ finite conjunctions and disjunctions.

## Main declarations

- `Papers.arxiv_2506_10088.substContextExpr`, `AMLContext.subst`,
  `AMLContext.subst_expr_eq_substContextExpr`, `AMLContext.substContextExpr_isPattern`,
  `AMLContext.subst_unique`.
- `Papers.arxiv_2506_10088.freeEVarContext`, `freeSVarContext`, `freeVarsContext`,
  `freeVarsContext_unique`, `freeEVar_subst`, `freeSVar_subst`, `freeVars_subst`.
- `Papers.arxiv_2506_10088.patBot`, `patNeg`, `patTop`, `patOr`, `patAnd`, `patIff`,
  `patForall`, `patNu`, `finAnd`, `finOr`.

## Source correspondence

- `AML-language-contexts.tex`.
- `AML-language-derived-conventions.tex`.

## Formalization Notes

- Typographical only: `AML-language-contexts.tex:128` writes "by recursion on patterns" instead
  of "by recursion on contexts" in the proof of the recursive characterization of $C[\delta]$.
- In `AML-language-derived-conventions.tex:18`, $\bot = \mu X.\,X$ leaves the fixed dummy
  bound variable $X \in SVar$ implicit; we fix `0 : SVar` (`Pattern.mu 0 (Pattern.svar 0)`).
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section ContextSubstitutionAndFreeVars

variable {Sig : Type u}

/-- Replace every `.box` with `δ`, `.applC` with `.appl`, and `.ofSym s` with `s` in a
`ContextExpr` (`AML-language-contexts.tex:111-115`). -/
def substContextExpr : ContextExpr Sig → Expr Sig → Expr Sig
  | [], _ => []
  | .ofSym s :: rest, δ => s :: substContextExpr rest δ
  | .box :: rest, δ => δ ++ substContextExpr rest δ
  | .applC :: rest, δ => .appl :: substContextExpr rest δ

/-- Definitional unfolding of `substContextExpr`. -/
theorem substContextExpr_def (e : ContextExpr Sig) (δ : Expr Sig) :
    substContextExpr e δ =
      match e with
      | [] => []
      | .ofSym s :: rest => s :: substContextExpr rest δ
      | .box :: rest => δ ++ substContextExpr rest δ
      | .applC :: rest => .appl :: substContextExpr rest δ := by
  cases e with | nil => rfl | cons s tl => cases s <;> rfl

@[simp] theorem substContextExpr_nil (δ : Expr Sig) :
    substContextExpr ([] : ContextExpr Sig) δ = [] := by
  rw [substContextExpr]

@[simp] theorem substContextExpr_cons_ofSym (s : Sym Sig) (rest : ContextExpr Sig)
    (δ : Expr Sig) :
    substContextExpr (.ofSym s :: rest) δ = s :: substContextExpr rest δ := by
  rw [substContextExpr]

@[simp] theorem substContextExpr_cons_box (rest : ContextExpr Sig) (δ : Expr Sig) :
    substContextExpr (.box :: rest) δ = δ ++ substContextExpr rest δ := by
  rw [substContextExpr]

@[simp] theorem substContextExpr_cons_applC (rest : ContextExpr Sig) (δ : Expr Sig) :
    substContextExpr (.applC :: rest) δ = .appl :: substContextExpr rest δ := by
  rw [substContextExpr]

@[simp] theorem substContextExpr_append (e1 e2 : ContextExpr Sig) (δ : Expr Sig) :
    substContextExpr (e1 ++ e2) δ = substContextExpr e1 δ ++ substContextExpr e2 δ := by
  induction e1 with
  | nil => simp
  | cons s tl ih => cases s <;> simp [ih]

@[simp] theorem substContextExpr_map_ofSym (e δ : Expr Sig) :
    substContextExpr (e.map ContextSym.ofSym) δ = e := by
  induction e with
  | nil => simp
  | cons s tl ih => simp [ih]

namespace AMLContext

/-- Recursive context substitution $C[\delta]$ (`AML-language-contexts.tex:118-126`). -/
def subst (C : AMLContext Sig) (δ : Pattern Sig) : Pattern Sig :=
  fold δ (fun acc φ => Pattern.appl acc φ) (fun acc φ => Pattern.appl φ acc) C

/-- Definitional unfolding of `AMLContext.subst`. -/
theorem subst_def (C : AMLContext Sig) (δ : Pattern Sig) :
    C.subst δ = fold δ (fun acc φ => Pattern.appl acc φ) (fun acc φ => Pattern.appl φ acc) C := by
  rw [subst]

@[simp] theorem subst_box (δ : Pattern Sig) : (box : AMLContext Sig).subst δ = δ := by
  simp [subst]

@[simp] theorem subst_applLeft (C : AMLContext Sig) (φ δ : Pattern Sig) :
    (applLeft C φ).subst δ = Pattern.appl (C.subst δ) φ := by
  simp [subst]

@[simp] theorem subst_applRight (φ : Pattern Sig) (C : AMLContext Sig) (δ : Pattern Sig) :
    (applRight φ C).subst δ = Pattern.appl φ (C.subst δ) := by
  simp [subst]

/-- Uniqueness of context substitution via `recursion_principle_contexts`. -/
theorem subst_unique (G : AMLContext Sig → Pattern Sig → Pattern Sig)
    (hbox : ∀ δ : Pattern Sig, G box δ = δ)
    (hleft : ∀ (C : AMLContext Sig) (φ δ : Pattern Sig),
      G (applLeft C φ) δ = Pattern.appl (G C δ) φ)
    (hright : ∀ (φ : Pattern Sig) (C : AMLContext Sig) (δ : Pattern Sig),
      G (applRight φ C) δ = Pattern.appl φ (G C δ)) :
    G = subst := by
  obtain ⟨_, _, huniq⟩ := recursion_principle_contexts (Sig := Sig)
    (D := Pattern Sig → Pattern Sig) id (fun f φ δ => Pattern.appl (f δ) φ)
    (fun f φ δ => Pattern.appl φ (f δ))
  have hG := huniq G ⟨funext hbox, fun C φ => funext (hleft C φ), fun φ C => funext (hright φ C)⟩
  have hS := huniq subst ⟨funext subst_box, fun C φ => funext (subst_applLeft C φ),
    fun φ C => funext (subst_applRight φ C)⟩
  exact hG.trans hS.symm

/-- Equivalence of expression-replacement and recursive definitions of $C[\delta]$ via
`recursion_principle_contexts` (`AML-language-contexts.tex:127-149`). -/
theorem subst_expr_eq_substContextExpr (C : AMLContext Sig) (δ : Pattern Sig) :
    (C.subst δ).expr = substContextExpr C.expr δ.expr := by
  obtain ⟨_, _, huniq⟩ := recursion_principle_contexts (Sig := Sig) (D := Pattern Sig → Expr Sig)
    (fun d => d.expr) (fun f φ d => .appl :: (f d ++ φ.expr))
    (fun f φ d => .appl :: (φ.expr ++ f d))
  have h1 := huniq (fun C d => (C.subst d).expr)
    ⟨funext fun d => by simp, fun C φ => funext fun d => by simp,
      fun φ C => funext fun d => by simp⟩
  have h2 := huniq (fun C d => substContextExpr C.expr d.expr)
    ⟨funext fun d => by simp, fun C φ => funext fun d => by simp,
      fun φ C => funext fun d => by simp⟩
  exact congrFun (congrFun (h1.trans h2.symm) C) δ

/-- Replacing $\Box$ with a pattern $\delta$ in a context yields a pattern
(`AML-language-contexts.tex:151-163`). -/
theorem substContextExpr_isPattern (C : AMLContext Sig) (δ : Pattern Sig) :
    IsPattern (substContextExpr C.expr δ.expr) := by
  induction C using AMLContext.ind with
  | hbox => simpa using δ.isPattern
  | hleft C φ ih => simpa using IsPattern.appl ih φ.isPattern
  | hright φ C ih => simpa using IsPattern.appl φ.isPattern ih

end AMLContext

/-- Free element variables of a context. -/
def freeEVarContext (C : AMLContext Sig) : Set EVar :=
  AMLContext.fold ∅ (fun s φ => s ∪ freeEVar φ) (fun s φ => s ∪ freeEVar φ) C

/-- Definitional unfolding of `freeEVarContext`. -/
theorem freeEVarContext_def (C : AMLContext Sig) :
    freeEVarContext C =
      AMLContext.fold ∅ (fun s φ => s ∪ freeEVar φ) (fun s φ => s ∪ freeEVar φ) C := by
  rw [freeEVarContext]

@[simp] theorem freeEVarContext_box :
    freeEVarContext (AMLContext.box : AMLContext Sig) = ∅ := by simp [freeEVarContext]

@[simp] theorem freeEVarContext_applLeft (C : AMLContext Sig) (φ : Pattern Sig) :
    freeEVarContext (AMLContext.applLeft C φ) = freeEVarContext C ∪ freeEVar φ := by
  simp [freeEVarContext]

@[simp] theorem freeEVarContext_applRight (φ : Pattern Sig) (C : AMLContext Sig) :
    freeEVarContext (AMLContext.applRight φ C) = freeEVarContext C ∪ freeEVar φ := by
  simp [freeEVarContext]

/-- Free set variables of a context. -/
def freeSVarContext (C : AMLContext Sig) : Set SVar :=
  AMLContext.fold ∅ (fun s φ => s ∪ freeSVar φ) (fun s φ => s ∪ freeSVar φ) C

/-- Definitional unfolding of `freeSVarContext`. -/
theorem freeSVarContext_def (C : AMLContext Sig) :
    freeSVarContext C =
      AMLContext.fold ∅ (fun s φ => s ∪ freeSVar φ) (fun s φ => s ∪ freeSVar φ) C := by
  rw [freeSVarContext]

@[simp] theorem freeSVarContext_box :
    freeSVarContext (AMLContext.box : AMLContext Sig) = ∅ := by simp [freeSVarContext]

@[simp] theorem freeSVarContext_applLeft (C : AMLContext Sig) (φ : Pattern Sig) :
    freeSVarContext (AMLContext.applLeft C φ) = freeSVarContext C ∪ freeSVar φ := by
  simp [freeSVarContext]

@[simp] theorem freeSVarContext_applRight (φ : Pattern Sig) (C : AMLContext Sig) :
    freeSVarContext (AMLContext.applRight φ C) = freeSVarContext C ∪ freeSVar φ := by
  simp [freeSVarContext]

/-- Combined set $FV(C) \subseteq EVar \cup SVar$ of free variables of context $C$. -/
def freeVarsContext (C : AMLContext Sig) : Set (EVar ⊕ SVar) :=
  AMLContext.fold ∅ (fun V φ => V ∪ freeVars φ) (fun V φ => V ∪ freeVars φ) C

/-- Definitional unfolding of `freeVarsContext`. -/
theorem freeVarsContext_def (C : AMLContext Sig) :
    freeVarsContext C =
      AMLContext.fold ∅ (fun V φ => V ∪ freeVars φ) (fun V φ => V ∪ freeVars φ) C := by
  rw [freeVarsContext]

@[simp] theorem freeVarsContext_box :
    freeVarsContext (AMLContext.box : AMLContext Sig) = ∅ := by simp [freeVarsContext]

@[simp] theorem freeVarsContext_applLeft (C : AMLContext Sig) (φ : Pattern Sig) :
    freeVarsContext (AMLContext.applLeft C φ) = freeVarsContext C ∪ freeVars φ := by
  simp [freeVarsContext]

@[simp] theorem freeVarsContext_applRight (φ : Pattern Sig) (C : AMLContext Sig) :
    freeVarsContext (AMLContext.applRight φ C) = freeVarsContext C ∪ freeVars φ := by
  simp [freeVarsContext]

/-- Uniqueness of `freeVarsContext` via `recursion_principle_contexts`. -/
theorem freeVarsContext_unique (G : AMLContext Sig → Set (EVar ⊕ SVar))
    (hbox : G AMLContext.box = ∅)
    (hleft : ∀ (C : AMLContext Sig) (φ : Pattern Sig),
      G (AMLContext.applLeft C φ) = G C ∪ freeVars φ)
    (hright : ∀ (φ : Pattern Sig) (C : AMLContext Sig),
      G (AMLContext.applRight φ C) = G C ∪ freeVars φ) :
    G = freeVarsContext := by
  obtain ⟨_, _, huniq⟩ := AMLContext.recursion_principle_contexts (Sig := Sig)
    (D := Set (EVar ⊕ SVar)) ∅ (fun V φ => V ∪ freeVars φ) (fun V φ => V ∪ freeVars φ)
  exact (huniq G ⟨hbox, hleft, hright⟩).trans
    (huniq freeVarsContext ⟨freeVarsContext_box, freeVarsContext_applLeft,
      freeVarsContext_applRight⟩).symm

theorem freeVarsContext_eq (C : AMLContext Sig) :
    freeVarsContext C = Sum.inl '' freeEVarContext C ∪ Sum.inr '' freeSVarContext C := by
  induction C using AMLContext.ind with
  | hbox => simp
  | hleft C φ ih =>
    ext v; rcases v with x | X <;>
      simp [ih, or_comm]
  | hright φ C ih =>
    ext v; rcases v with x | X <;>
      simp [ih, or_comm]

@[simp] theorem mem_freeVarsContext_inl {C : AMLContext Sig} {x : EVar} :
    Sum.inl x ∈ freeVarsContext C ↔ x ∈ freeEVarContext C := by
  simp [freeVarsContext_eq]

@[simp] theorem mem_freeVarsContext_inr {C : AMLContext Sig} {X : SVar} :
    Sum.inr X ∈ freeVarsContext C ↔ X ∈ freeSVarContext C := by
  simp [freeVarsContext_eq]

@[simp] theorem freeEVar_subst (C : AMLContext Sig) (δ : Pattern Sig) :
    freeEVar (C.subst δ) = freeEVarContext C ∪ freeEVar δ := by
  induction C using AMLContext.ind with
  | hbox => simp
  | hleft C φ ih => simp [ih, Set.union_right_comm]
  | hright φ C ih => simp [ih, Set.union_left_comm, Set.union_comm]

@[simp] theorem freeSVar_subst (C : AMLContext Sig) (δ : Pattern Sig) :
    freeSVar (C.subst δ) = freeSVarContext C ∪ freeSVar δ := by
  induction C using AMLContext.ind with
  | hbox => simp
  | hleft C φ ih => simp [ih, Set.union_right_comm]
  | hright φ C ih => simp [ih, Set.union_left_comm, Set.union_comm]

@[simp] theorem freeVars_subst (C : AMLContext Sig) (δ : Pattern Sig) :
    freeVars (C.subst δ) = freeVarsContext C ∪ freeVars δ := by
  ext v; rcases v with x | X <;> simp

end ContextSubstitutionAndFreeVars

section DerivedConnectives

variable {Sig : Type u}

/-- Derived falsum pattern $\bot := \mu V_0.\, V_0$
(`AML-language-derived-conventions.tex:18`). -/
def patBot : Pattern Sig := Pattern.mu 0 (Pattern.svar 0)

/-- Definitional unfolding of `patBot`. -/
theorem patBot_def : (patBot : Pattern Sig) = Pattern.mu 0 (Pattern.svar 0) := by rw [patBot]

/-- Derived negation $\neg \varphi := \varphi \to \bot$
(`AML-language-derived-conventions.tex:18`). -/
def patNeg (φ : Pattern Sig) : Pattern Sig := Pattern.imp φ patBot

/-- Definitional unfolding of `patNeg`. -/
theorem patNeg_def (φ : Pattern Sig) : patNeg φ = Pattern.imp φ patBot := by rw [patNeg]

/-- Derived truth pattern $\top := \neg \bot$
(`AML-language-derived-conventions.tex:18`). -/
def patTop : Pattern Sig := patNeg patBot

/-- Definitional unfolding of `patTop`. -/
theorem patTop_def : (patTop : Pattern Sig) = patNeg patBot := by rw [patTop]

/-- Derived disjunction $\varphi \vee \psi := \neg \varphi \to \psi$
(`AML-language-derived-conventions.tex:19`). -/
def patOr (φ ψ : Pattern Sig) : Pattern Sig := Pattern.imp (patNeg φ) ψ

/-- Definitional unfolding of `patOr`. -/
theorem patOr_def (φ ψ : Pattern Sig) : patOr φ ψ = Pattern.imp (patNeg φ) ψ := by rw [patOr]

/-- Derived conjunction $\varphi \wedge \psi := \neg(\neg \varphi \vee \neg \psi)$
(`AML-language-derived-conventions.tex:19`). -/
def patAnd (φ ψ : Pattern Sig) : Pattern Sig := patNeg (patOr (patNeg φ) (patNeg ψ))

/-- Definitional unfolding of `patAnd`. -/
theorem patAnd_def (φ ψ : Pattern Sig) :
    patAnd φ ψ = patNeg (patOr (patNeg φ) (patNeg ψ)) := by
  rw [patAnd]

/-- Derived equivalence $\varphi \leftrightarrow \psi := (\varphi \to \psi) \wedge
(\psi \to \varphi)$ (`AML-language-derived-conventions.tex:19`). -/
def patIff (φ ψ : Pattern Sig) : Pattern Sig := patAnd (Pattern.imp φ ψ) (Pattern.imp ψ φ)

/-- Definitional unfolding of `patIff`. -/
theorem patIff_def (φ ψ : Pattern Sig) :
    patIff φ ψ = patAnd (Pattern.imp φ ψ) (Pattern.imp ψ φ) := by
  rw [patIff]

/-- Derived universal quantification $\forall x.\,\varphi := \neg \exists x.\,\neg \varphi$
(`AML-language-derived-conventions.tex:20`). -/
def patForall (x : EVar) (φ : Pattern Sig) : Pattern Sig := patNeg (Pattern.ex x (patNeg φ))

/-- Definitional unfolding of `patForall`. -/
theorem patForall_def (x : EVar) (φ : Pattern Sig) :
    patForall x φ = patNeg (Pattern.ex x (patNeg φ)) := by
  rw [patForall]

/-- Derived greatest fixpoint $\nu X.\,\varphi := \neg \mu X.\,\neg Subf^X_{\neg X} \varphi$
(`AML-language-derived-conventions.tex:20`). -/
def patNu (X : SVar) (φ : Pattern Sig) : Pattern Sig :=
  patNeg (Pattern.mu X (patNeg (subfS X (patNeg (Pattern.svar X)) φ)))

/-- Definitional unfolding of `patNu`. -/
theorem patNu_def (X : SVar) (φ : Pattern Sig) :
    patNu X φ = patNeg (Pattern.mu X (patNeg (subfS X (patNeg (Pattern.svar X)) φ))) := by
  rw [patNu]

@[simp] theorem freeEVar_patBot : freeEVar (patBot : Pattern Sig) = ∅ := by simp [patBot]
@[simp] theorem freeSVar_patBot : freeSVar (patBot : Pattern Sig) = ∅ := by simp [patBot]
@[simp] theorem freeVars_patBot : freeVars (patBot : Pattern Sig) = ∅ := by
  ext v; rcases v with x | X <;> simp

@[simp] theorem freeEVar_patNeg (φ : Pattern Sig) : freeEVar (patNeg φ) = freeEVar φ := by
  simp [patNeg]
@[simp] theorem freeSVar_patNeg (φ : Pattern Sig) : freeSVar (patNeg φ) = freeSVar φ := by
  simp [patNeg]
@[simp] theorem freeVars_patNeg (φ : Pattern Sig) : freeVars (patNeg φ) = freeVars φ := by
  ext v; rcases v with x | X <;> simp

@[simp] theorem freeEVar_patTop : freeEVar (patTop : Pattern Sig) = ∅ := by simp [patTop]
@[simp] theorem freeSVar_patTop : freeSVar (patTop : Pattern Sig) = ∅ := by simp [patTop]
@[simp] theorem freeVars_patTop : freeVars (patTop : Pattern Sig) = ∅ := by
  ext v; rcases v with x | X <;> simp

@[simp] theorem freeEVar_patOr (φ ψ : Pattern Sig) :
    freeEVar (patOr φ ψ) = freeEVar φ ∪ freeEVar ψ := by simp [patOr]
@[simp] theorem freeSVar_patOr (φ ψ : Pattern Sig) :
    freeSVar (patOr φ ψ) = freeSVar φ ∪ freeSVar ψ := by simp [patOr]
@[simp] theorem freeVars_patOr (φ ψ : Pattern Sig) :
    freeVars (patOr φ ψ) = freeVars φ ∪ freeVars ψ := by
  ext v; rcases v with x | X <;> simp

@[simp] theorem freeEVar_patAnd (φ ψ : Pattern Sig) :
    freeEVar (patAnd φ ψ) = freeEVar φ ∪ freeEVar ψ := by simp [patAnd]
@[simp] theorem freeSVar_patAnd (φ ψ : Pattern Sig) :
    freeSVar (patAnd φ ψ) = freeSVar φ ∪ freeSVar ψ := by simp [patAnd]
@[simp] theorem freeVars_patAnd (φ ψ : Pattern Sig) :
    freeVars (patAnd φ ψ) = freeVars φ ∪ freeVars ψ := by
  ext v; rcases v with x | X <;> simp

@[simp] theorem freeEVar_patIff (φ ψ : Pattern Sig) :
    freeEVar (patIff φ ψ) = freeEVar φ ∪ freeEVar ψ := by simp [patIff, Set.union_comm]
@[simp] theorem freeSVar_patIff (φ ψ : Pattern Sig) :
    freeSVar (patIff φ ψ) = freeSVar φ ∪ freeSVar ψ := by simp [patIff, Set.union_comm]
@[simp] theorem freeVars_patIff (φ ψ : Pattern Sig) :
    freeVars (patIff φ ψ) = freeVars φ ∪ freeVars ψ := by
  ext v; rcases v with x | X <;> simp

@[simp] theorem freeEVar_patForall (x : EVar) (φ : Pattern Sig) :
    freeEVar (patForall x φ) = freeEVar φ \ {x} := by simp [patForall]
@[simp] theorem freeSVar_patForall (x : EVar) (φ : Pattern Sig) :
    freeSVar (patForall x φ) = freeSVar φ := by simp [patForall]
@[simp] theorem freeVars_patForall (x : EVar) (φ : Pattern Sig) :
    freeVars (patForall x φ) = freeVars φ \ {Sum.inl x} := by
  ext v; rcases v with y | Y <;> simp

@[simp] theorem freeEVar_patNu (X : SVar) (φ : Pattern Sig) :
    freeEVar (patNu X φ) = freeEVar φ := by
  rw [patNu_def, freeEVar_patNeg, freeEVar_mu, freeEVar_patNeg]
  by_cases hX : X ∈ freeSVar φ
  · have hfree : IsFreeForS X (patNeg (Pattern.svar X)) φ := by
      simpa [patNeg_def, patBot_def] using isFreeForS_neg_svar X 0 φ
    rw [freeEVar_subfS_of_isFreeForS hfree hX, freeEVar_patNeg, freeEVar_svar, Set.union_empty]
  · rw [subfS_of_not_mem_freeSVar hX]

@[simp] theorem freeSVar_patNu (X : SVar) (φ : Pattern Sig) :
    freeSVar (patNu X φ) = freeSVar φ \ {X} := by
  rw [patNu_def, freeSVar_patNeg, freeSVar_mu, freeSVar_patNeg]
  by_cases hX : X ∈ freeSVar φ
  · have hfree : IsFreeForS X (patNeg (Pattern.svar X)) φ := by
      simpa [patNeg_def, patBot_def] using isFreeForS_neg_svar X 0 φ
    rw [freeSVar_subfS_of_isFreeForS hfree hX, freeSVar_patNeg, freeSVar_svar]
    ext Y; simp
  · rw [subfS_of_not_mem_freeSVar hX]

@[simp] theorem freeVars_patNu (X : SVar) (φ : Pattern Sig) :
    freeVars (patNu X φ) = freeVars φ \ {Sum.inr X} := by
  ext v; rcases v with x | Y <;> simp

/-- Finite conjunction $\bigwedge_{i=1}^n \varphi_i$ for $n \ge 1$ (`n + 1` patterns). -/
def finAnd : {n : ℕ} → (Fin (n + 1) → Pattern Sig) → Pattern Sig
  | 0, φ => φ 0
  | n + 1, φ =>
    patAnd (finAnd (fun i : Fin (n + 1) => φ i.castSucc)) (φ (Fin.last (n + 1)))

@[simp] theorem finAnd_zero (φ : Fin 1 → Pattern Sig) : finAnd φ = φ 0 := by
  rw [finAnd]

@[simp] theorem finAnd_succ {n : ℕ} (φ : Fin (n + 2) → Pattern Sig) :
    finAnd φ =
      patAnd (finAnd (fun i : Fin (n + 1) => φ i.castSucc)) (φ (Fin.last (n + 1))) := by
  rw [finAnd]

theorem finAnd_one (φ : Fin 2 → Pattern Sig) : finAnd φ = patAnd (φ 0) (φ 1) := by
  rw [finAnd_succ, finAnd_zero]; rfl

/-- Finite disjunction $\bigvee_{i=1}^n \varphi_i$ for $n \ge 1$ (`n + 1` patterns). -/
def finOr : {n : ℕ} → (Fin (n + 1) → Pattern Sig) → Pattern Sig
  | 0, φ => φ 0
  | n + 1, φ =>
    patOr (finOr (fun i : Fin (n + 1) => φ i.castSucc)) (φ (Fin.last (n + 1)))

@[simp] theorem finOr_zero (φ : Fin 1 → Pattern Sig) : finOr φ = φ 0 := by
  rw [finOr]

@[simp] theorem finOr_succ {n : ℕ} (φ : Fin (n + 2) → Pattern Sig) :
    finOr φ =
      patOr (finOr (fun i : Fin (n + 1) => φ i.castSucc)) (φ (Fin.last (n + 1))) := by
  rw [finOr]

theorem finOr_one (φ : Fin 2 → Pattern Sig) : finOr φ = patOr (φ 0) (φ 1) := by
  rw [finOr_succ, finOr_zero]; rfl

theorem freeEVar_finAnd : ∀ {n : ℕ} (φ : Fin (n + 1) → Pattern Sig),
    freeEVar (finAnd φ) = ⋃ i : Fin (n + 1), freeEVar (φ i)
  | 0, φ => by
    ext x; simp only [finAnd_zero, Set.mem_iUnion]
    exact ⟨fun hx => ⟨0, hx⟩, fun ⟨i, hi⟩ => by
      have : i = 0 := Fin.ext (by omega)
      subst this; exact hi⟩
  | n + 1, φ => by
    have ih := freeEVar_finAnd (fun i : Fin (n + 1) => φ i.castSucc)
    ext x; simp only [finAnd_succ, freeEVar_patAnd, ih, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (n + 1), h⟩
    · rintro ⟨i, hi⟩
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast; exact Or.inr hi
      · exact Or.inl ⟨⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
          (fun heq => hlast (Fin.ext heq))⟩, hi⟩

theorem freeSVar_finAnd : ∀ {n : ℕ} (φ : Fin (n + 1) → Pattern Sig),
    freeSVar (finAnd φ) = ⋃ i : Fin (n + 1), freeSVar (φ i)
  | 0, φ => by
    ext X; simp only [finAnd_zero, Set.mem_iUnion]
    exact ⟨fun hX => ⟨0, hX⟩, fun ⟨i, hi⟩ => by
      have : i = 0 := Fin.ext (by omega)
      subst this; exact hi⟩
  | n + 1, φ => by
    have ih := freeSVar_finAnd (fun i : Fin (n + 1) => φ i.castSucc)
    ext X; simp only [finAnd_succ, freeSVar_patAnd, ih, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (n + 1), h⟩
    · rintro ⟨i, hi⟩
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast; exact Or.inr hi
      · exact Or.inl ⟨⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
          (fun heq => hlast (Fin.ext heq))⟩, hi⟩

theorem freeVars_finAnd {n : ℕ} (φ : Fin (n + 1) → Pattern Sig) :
    freeVars (finAnd φ) = ⋃ i : Fin (n + 1), freeVars (φ i) := by
  ext v; rcases v with x | X <;> simp [freeEVar_finAnd, freeSVar_finAnd]

theorem freeEVar_finOr : ∀ {n : ℕ} (φ : Fin (n + 1) → Pattern Sig),
    freeEVar (finOr φ) = ⋃ i : Fin (n + 1), freeEVar (φ i)
  | 0, φ => by
    ext x; simp only [finOr_zero, Set.mem_iUnion]
    exact ⟨fun hx => ⟨0, hx⟩, fun ⟨i, hi⟩ => by
      have : i = 0 := Fin.ext (by omega)
      subst this; exact hi⟩
  | n + 1, φ => by
    have ih := freeEVar_finOr (fun i : Fin (n + 1) => φ i.castSucc)
    ext x; simp only [finOr_succ, freeEVar_patOr, ih, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (n + 1), h⟩
    · rintro ⟨i, hi⟩
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast; exact Or.inr hi
      · exact Or.inl ⟨⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
          (fun heq => hlast (Fin.ext heq))⟩, hi⟩

theorem freeSVar_finOr : ∀ {n : ℕ} (φ : Fin (n + 1) → Pattern Sig),
    freeSVar (finOr φ) = ⋃ i : Fin (n + 1), freeSVar (φ i)
  | 0, φ => by
    ext X; simp only [finOr_zero, Set.mem_iUnion]
    exact ⟨fun hX => ⟨0, hX⟩, fun ⟨i, hi⟩ => by
      have : i = 0 := Fin.ext (by omega)
      subst this; exact hi⟩
  | n + 1, φ => by
    have ih := freeSVar_finOr (fun i : Fin (n + 1) => φ i.castSucc)
    ext X; simp only [finOr_succ, freeSVar_patOr, ih, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (n + 1), h⟩
    · rintro ⟨i, hi⟩
      by_cases hlast : i = Fin.last (n + 1)
      · subst hlast; exact Or.inr hi
      · exact Or.inl ⟨⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
          (fun heq => hlast (Fin.ext heq))⟩, hi⟩

theorem freeVars_finOr {n : ℕ} (φ : Fin (n + 1) → Pattern Sig) :
    freeVars (finOr φ) = ⋃ i : Fin (n + 1), freeVars (φ i) := by
  ext v; rcases v with x | X <;> simp [freeEVar_finOr, freeSVar_finOr]

end DerivedConnectives

end Papers.arxiv_2506_10088
