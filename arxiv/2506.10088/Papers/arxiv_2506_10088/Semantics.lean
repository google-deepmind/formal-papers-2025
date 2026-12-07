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
public import Papers.arxiv_2506_10088.SetTheoryAndFixpoints
public import Papers.arxiv_2506_10088.ContextsAndDerived

import Mathlib.Data.Set.Insert

/-!
# AML Semantics: Structures, Valuations, Satisfaction, Models, Validity, and Closed Patterns

This module formalizes the core semantics of applicative matching logic (AML) from Section 3 of
Laurenţiu Leuştean, *Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2506_10088.AMLStructure`, `AMLStructure.extApp`, `boolStructure`,
  `boolStructure_nontrivial`.
- `Papers.arxiv_2506_10088.Valuation`, `Valuation.updateE`, `Valuation.updateS`.
- `Papers.arxiv_2506_10088.evalp`, `evalp_unique`, `evalp_eq_of_eqOn_freeVars`.
- `Papers.arxiv_2506_10088.Satisfies`, `Models`, `Valid`, `SatisfiesSet`, `ModelsSet`,
  `IsClosedPattern`.

## Source correspondence

- `AML-semantics.tex`.
- `AML-semantics-models-valid-log-equiv.tex`.
- `AML-semantics-finite-conj-disj.tex`.
- `AML-semantics-sets-patterns.tex`: `SatisfiesSet`, `ModelsSet`.
- `AML-semantics-change-val.tex`: multi-variable valuation update identities.
- `AML-semantics-closed-patterns.tex`: `IsClosedPattern`,
  `evalp_closed`, `satisfies_closed_iff`, `models_closed_iff_exists`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section StructuresAndValuations

/-- A $\tau$-structure $\mathcal{A} = (A, \_\star\_, \Sigma^{\mathcal{A}})$ with nonempty carrier
(`AML-semantics.tex:6-15`). -/
structure AMLStructure (Sig : Type u) : Type (max u (v + 1)) where
  /-- Nonempty carrier set $A = |\mathcal{A}|$. -/
  Carrier : Type v
  /-- Witness that the carrier is nonempty. -/
  nonempty : Nonempty Carrier
  /-- Binary set-valued application function $\_\star\_ : A \times A \to \mathcal{P}(A)$. -/
  app : Carrier → Carrier → Set Carrier
  /-- Interpretation $\sigma^{\mathcal{A}} \subseteq A$ of each $\sigma \in \Sigma$. -/
  constInterp : Sig → Set Carrier

namespace AMLStructure

/-- Extended application $B \star C = \bigcup_{b \in B, c \in C} b \star c$
(`AML-semantics.tex:19-22`). -/
def extApp {Sig : Type u} (A : AMLStructure.{u, v} Sig)
    (B C : Set A.Carrier) : Set A.Carrier :=
  appSet A.app B C

/-- Definitional unfolding of `AMLStructure.extApp`. -/
theorem extApp_def {Sig : Type u} (A : AMLStructure.{u, v} Sig) (B C : Set A.Carrier) :
    A.extApp B C = appSet A.app B C := by rw [extApp]

@[simp] theorem mem_extApp_iff {Sig : Type u} (A : AMLStructure.{u, v} Sig)
    {B C : Set A.Carrier} {a : A.Carrier} :
    a ∈ A.extApp B C ↔ ∃ b ∈ B, ∃ c ∈ C, a ∈ A.app b c := by simp [extApp_def]

@[simp] theorem extApp_empty_left {Sig : Type u} (A : AMLStructure.{u, v} Sig)
    (C : Set A.Carrier) :
    A.extApp ∅ C = ∅ := by rw [extApp_def, appSet_empty_left]

@[simp] theorem extApp_empty_right {Sig : Type u} (A : AMLStructure.{u, v} Sig)
    (B : Set A.Carrier) :
    A.extApp B ∅ = ∅ := by rw [extApp_def, appSet_empty_right]

end AMLStructure

/-- Concrete two-element $\tau$-structure on `ULift.{v} Bool` witnessing non-vacuity across
arbitrary universes. -/
def boolStructure (Sig : Type u) : AMLStructure.{u, v} Sig where
  Carrier := ULift.{v} Bool
  nonempty := ⟨⟨false⟩⟩
  app b c := {⟨b.down && c.down⟩}
  constInterp _ := {⟨true⟩}

/-- `boolStructure.{u, v} Sig` has a `Nontrivial` carrier. -/
theorem boolStructure_nontrivial (Sig : Type u) :
    Nontrivial (boolStructure.{u, v} Sig).Carrier :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h => Bool.false_ne_true (congrArg ULift.down h)⟩⟩

/-- `boolStructure.{u, v} Sig` is not a subsingleton. -/
theorem boolStructure_not_subsingleton (Sig : Type u) :
    ¬ Subsingleton (boolStructure.{u, v} Sig).Carrier := by
  intro _
  obtain ⟨a, b, hne⟩ := boolStructure_nontrivial.{u, v} Sig
  exact hne (Subsingleton.elim a b)

/-- An $\mathcal{A}$-valuation assigning element variables to `A.Carrier` and set variables to
subsets of `A.Carrier` (`AML-semantics.tex:25-32`). -/
@[ext]
structure Valuation {Sig : Type u} (A : AMLStructure.{u, v} Sig) : Type v where
  /-- Assignment of element variables $e(x) \in A$. -/
  evarVal : EVar → A.Carrier
  /-- Assignment of set variables $e(X) \subseteq A$. -/
  svarVal : SVar → Set A.Carrier

namespace Valuation

variable {Sig : Type u} {A : AMLStructure.{u, v} Sig}

/-- Every $\tau$-structure admits at least one valuation since `A.Carrier` is nonempty. -/
theorem nonempty (A : AMLStructure.{u, v} Sig) : Nonempty (Valuation A) := by
  obtain ⟨a⟩ := A.nonempty
  exact ⟨⟨fun _ => a, fun _ => ∅⟩⟩

/-- Element-variable valuation update $e_{x \mapsto a}$ (`AML-semantics.tex:38-46`). -/
def updateE (e : Valuation A) (x : EVar) (a : A.Carrier) : Valuation A where
  evarVal v := if v = x then a else e.evarVal v
  svarVal := e.svarVal

/-- Set-variable valuation update $e_{X \mapsto B}$ (`AML-semantics.tex:47-55`). -/
def updateS (e : Valuation A) (X : SVar) (B : Set A.Carrier) : Valuation A where
  evarVal := e.evarVal
  svarVal V := if V = X then B else e.svarVal V

/-- Pointwise evaluation of `e.updateE x a` on element variables. -/
theorem updateE_evarVal_apply (e : Valuation A) (x : EVar) (a : A.Carrier) (v : EVar) :
    (e.updateE x a).evarVal v = if v = x then a else e.evarVal v := by rw [updateE]

@[simp] theorem updateE_evarVal_self (e : Valuation A) (x : EVar) (a : A.Carrier) :
    (e.updateE x a).evarVal x = a := by
  rw [updateE_evarVal_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h)]

@[simp] theorem updateE_evarVal_ne (e : Valuation A) {x v : EVar} (h : v ≠ x)
    (a : A.Carrier) :
    (e.updateE x a).evarVal v = e.evarVal v := by
  rw [updateE_evarVal_apply, ite_eq_right_iff.mpr (fun hv => absurd hv h)]
@[simp] theorem updateE_svarVal (e : Valuation A) (x : EVar) (a : A.Carrier) (V : SVar) :
    (e.updateE x a).svarVal V = e.svarVal V := by rw [updateE]
/-- Unapplied set-variable projection of `e.updateE x a`. -/
theorem updateE_svarVal_eq (e : Valuation A) (x : EVar) (a : A.Carrier) :
    (e.updateE x a).svarVal = e.svarVal := by rw [updateE]

/-- Pointwise evaluation of `e.updateS X B` on set variables. -/
theorem updateS_svarVal_apply (e : Valuation A) (X : SVar) (B : Set A.Carrier) (V : SVar) :
    (e.updateS X B).svarVal V = if V = X then B else e.svarVal V := by rw [updateS]
@[simp] theorem updateS_svarVal_self (e : Valuation A) (X : SVar) (B : Set A.Carrier) :
    (e.updateS X B).svarVal X = B := by
  rw [updateS_svarVal_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
@[simp] theorem updateS_svarVal_ne (e : Valuation A) {X V : SVar} (h : V ≠ X)
    (B : Set A.Carrier) :
    (e.updateS X B).svarVal V = e.svarVal V := by
  rw [updateS_svarVal_apply, ite_eq_right_iff.mpr (fun hV => absurd hV h)]
@[simp] theorem updateS_evarVal (e : Valuation A) (X : SVar) (B : Set A.Carrier) (v : EVar) :
    (e.updateS X B).evarVal v = e.evarVal v := by rw [updateS]
/-- Unapplied element-variable projection of `e.updateS X B`. -/
theorem updateS_evarVal_eq (e : Valuation A) (X : SVar) (B : Set A.Carrier) :
    (e.updateS X B).evarVal = e.evarVal := by rw [updateS]

@[simp] theorem updateE_updateE_self (e : Valuation A) (x : EVar) :
    e.updateE x (e.evarVal x) = e := by
  ext v <;> [by_cases hv : v = x <;> simp [hv]; simp]
@[simp] theorem updateS_updateS_self (e : Valuation A) (X : SVar) :
    e.updateS X (e.svarVal X) = e := by
  ext v <;> [simp; by_cases hV : v = X <;> simp [hV]]
@[simp] theorem updateE_updateE_idem (e : Valuation A) (x : EVar) (a b : A.Carrier) :
    (e.updateE x a).updateE x b = e.updateE x b := by
  ext v <;> [by_cases hv : v = x <;> simp [hv]; simp]
@[simp] theorem updateS_updateS_idem (e : Valuation A) (X : SVar) (B C : Set A.Carrier) :
    (e.updateS X B).updateS X C = e.updateS X C := by
  ext v <;> [simp; by_cases hV : v = X <;> simp [hV]]

/-- Commutativity of distinct element-variable updates $e_{x \mapsto a, z \mapsto b}$. -/
theorem updateE_updateE_comm (e : Valuation A) {x z : EVar} (h : x ≠ z) (a b : A.Carrier) :
    (e.updateE x a).updateE z b = (e.updateE z b).updateE x a := by
  ext v
  · by_cases hvx : v = x
    · subst hvx; simp [h]
    · by_cases hvz : v = z
      · subst hvz; simp [h.symm]
      · simp [hvx, hvz]
  · simp

/-- Commutativity of distinct set-variable updates $e_{X \mapsto B, Z \mapsto C}$. -/
theorem updateS_updateS_comm (e : Valuation A) {X Z : SVar} (h : X ≠ Z) (B C : Set A.Carrier) :
    (e.updateS X B).updateS Z C = (e.updateS Z C).updateS X B := by
  ext v
  · simp
  · by_cases hVX : v = X
    · subst hVX; simp [h]
    · by_cases hVZ : v = Z
      · subst hVZ; simp [h.symm]
      · simp [hVX, hVZ]

/-- Commutativity of element- and set-variable updates $e_{x \mapsto a, X \mapsto B}$. -/
theorem updateE_updateS_comm (e : Valuation A) (x : EVar) (a : A.Carrier) (X : SVar)
    (B : Set A.Carrier) :
    (e.updateE x a).updateS X B = (e.updateS X B).updateE x a := by
  ext v <;> [by_cases hv : v = x <;> simp [hv]; by_cases hV : v = X <;> simp [hV]]

end Valuation

end StructuresAndValuations

section PatternEvaluation

variable {Sig : Type u}

/-- Pattern valuation $\overline{e} : \mathrm{Pattern}_\tau \to \mathcal{P}(A)$ defined via
`Pattern.fold`. -/
def evalp (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig) : Set A.Carrier :=
  Pattern.fold
    (fun x f => {f.evarVal x}) (fun X f => f.svarVal X) (fun σ _ => A.constInterp σ)
    (fun f₁ f₂ _ _ g => A.extApp (f₁ g) (f₂ g))
    (fun f₁ f₂ _ _ g => (f₁ g \ f₂ g)ᶜ)
    (fun f x _ g => ⋃ a : A.Carrier, f (g.updateE x a))
    (fun f X _ g => muSet (fun B => f (g.updateS X B))) φ e

/-- Definitional unfolding of `evalp`. -/
theorem evalp_def (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig) :
    evalp A e φ =
      Pattern.fold (fun x f => {f.evarVal x}) (fun X f => f.svarVal X)
        (fun σ _ => A.constInterp σ) (fun f₁ f₂ _ _ g => A.extApp (f₁ g) (f₂ g))
        (fun f₁ f₂ _ _ g => (f₁ g \ f₂ g)ᶜ)
        (fun f x _ g => ⋃ a : A.Carrier, f (g.updateE x a))
        (fun f X _ g => muSet (fun B => f (g.updateS X B))) φ e := by rw [evalp]

@[simp] theorem evalp_evar (A : AMLStructure.{u, v} Sig) (e : Valuation A) (x : EVar) :
    evalp A e (Pattern.evar x) = {e.evarVal x} := by simp [evalp]
@[simp] theorem evalp_svar (A : AMLStructure.{u, v} Sig) (e : Valuation A) (X : SVar) :
    evalp A e (Pattern.svar X) = e.svarVal X := by simp [evalp]
@[simp] theorem evalp_const (A : AMLStructure.{u, v} Sig) (e : Valuation A) (σ : Sig) :
    evalp A e (Pattern.const σ) = A.constInterp σ := by simp [evalp]
@[simp] theorem evalp_appl (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ ψ : Pattern Sig) :
    evalp A e (Pattern.appl φ ψ) = A.extApp (evalp A e φ) (evalp A e ψ) := by simp [evalp]
@[simp] theorem evalp_imp (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ ψ : Pattern Sig) :
    evalp A e (Pattern.imp φ ψ) = (evalp A e φ \ evalp A e ψ)ᶜ := by simp [evalp]
@[simp] theorem evalp_ex (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (x : EVar) (φ : Pattern Sig) :
    evalp A e (Pattern.ex x φ) = ⋃ a : A.Carrier, evalp A (e.updateE x a) φ := by simp [evalp]
@[simp] theorem evalp_mu (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (X : SVar) (φ : Pattern Sig) :
    evalp A e (Pattern.mu X φ) = muSet (fun B => evalp A (e.updateS X B) φ) := by simp [evalp]

/-- Expanded pre-fixpoint intersection form of `evalp` on $\mu X.\,\varphi$. -/
theorem evalp_mu_eq_iInter (A : AMLStructure.{u, v} Sig) (e : Valuation A) (X : SVar)
    (φ : Pattern Sig) :
    evalp A e (Pattern.mu X φ) =
      ⋂ B ∈ { B : Set A.Carrier | evalp A (e.updateS X B) φ ⊆ B }, B := by
  rw [evalp_mu, muSet_def]

/-- Uniqueness of `evalp` via `Pattern.recursion_principle`. -/
theorem evalp_unique (A : AMLStructure.{u, v} Sig)
    (G : Pattern Sig → Valuation A → Set A.Carrier)
    (hevar : ∀ (x : EVar) (e : Valuation A), G (Pattern.evar x) e = {e.evarVal x})
    (hsvar : ∀ (X : SVar) (e : Valuation A), G (Pattern.svar X) e = e.svarVal X)
    (hconst : ∀ (σ : Sig) (e : Valuation A), G (Pattern.const σ) e = A.constInterp σ)
    (happl : ∀ (φ ψ : Pattern Sig) (e : Valuation A),
      G (Pattern.appl φ ψ) e = A.extApp (G φ e) (G ψ e))
    (himp : ∀ (φ ψ : Pattern Sig) (e : Valuation A),
      G (Pattern.imp φ ψ) e = (G φ e \ G ψ e)ᶜ)
    (hex : ∀ (x : EVar) (φ : Pattern Sig) (e : Valuation A),
      G (Pattern.ex x φ) e = ⋃ a : A.Carrier, G φ (e.updateE x a))
    (hmu : ∀ (X : SVar) (φ : Pattern Sig) (e : Valuation A),
      G (Pattern.mu X φ) e = muSet (fun B => G φ (e.updateS X B))) :
    ∀ (φ : Pattern Sig) (e : Valuation A), G φ e = evalp A e φ := by
  let g0 : { d : Expr Sig // IsAtomic d } → Valuation A → Set A.Carrier := fun ⟨d, _⟩ e =>
    match d with
    | [.evar x] => {e.evarVal x} | [.svar X] => e.svarVal X
    | [.const σ] => A.constInterp σ | _ => ∅
  obtain ⟨_, _, huniq⟩ := Pattern.recursion_principle (Sig := Sig)
    (D := Valuation A → Set A.Carrier) g0
    (fun f₁ f₂ _ _ e => A.extApp (f₁ e) (f₂ e)) (fun f₁ f₂ _ _ e => (f₁ e \ f₂ e)ᶜ)
    (fun f x _ e => ⋃ a : A.Carrier, f (e.updateE x a))
    (fun f X _ e => muSet (fun B => f (e.updateS X B)))
  have hG := huniq G ⟨fun d hd => by
      rcases hd with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩ <;>
        [exact funext (hevar x); exact funext (hsvar X); exact funext (hconst σ)],
    fun φ ψ => funext (happl φ ψ), fun φ ψ => funext (himp φ ψ),
    fun x φ => funext (hex x φ), fun X φ => funext (hmu X φ)⟩
  have hE := huniq (fun φ e => evalp A e φ) ⟨fun d hd => by
      rcases hd with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩ <;>
        [exact funext (evalp_evar A · x); exact funext (evalp_svar A · X);
         exact funext (evalp_const A · σ)],
    fun φ ψ => funext (evalp_appl A · φ ψ), fun φ ψ => funext (evalp_imp A · φ ψ),
    fun x φ => funext (evalp_ex A · x φ), fun X φ => funext (evalp_mu A · X φ)⟩
  exact fun φ e => congrFun (congrFun (hG.trans hE.symm) φ) e

/-- Prop `\ref{basic-val}`(i):
$\overline{e}(\varphi \to \psi) = \overline{e}(\varphi)^c \cup \overline{e}(\psi)$. -/
theorem evalp_imp_eq_compl_union (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ ψ : Pattern Sig) :
    evalp A e (Pattern.imp φ ψ) = (evalp A e φ)ᶜ ∪ evalp A e ψ := by
  rw [evalp_imp, diff_eq_inter_compl, compl_inter_eq, compl_compl_eq]

/-- Prop `\ref{basic-val}`(ii): $\overline{e}(\bot) = \emptyset$. -/
@[simp] theorem evalp_patBot (A : AMLStructure.{u, v} Sig) (e : Valuation A) :
    evalp A e patBot = ∅ := by
  rw [patBot_def, evalp_mu]
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ha =>
    mem_muSet_iff.mp ha ∅ (fun _ hb => by simp at hb)

/-- Prop `\ref{basic-val}`(iii): $\overline{e}(\neg \varphi) = \overline{e}(\varphi)^c$. -/
@[simp] theorem evalp_patNeg (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ : Pattern Sig) :
    evalp A e (patNeg φ) = (evalp A e φ)ᶜ := by
  rw [patNeg_def, evalp_imp_eq_compl_union, evalp_patBot, Set.union_empty]

/-- Prop `\ref{basic-val}`(iv): $\overline{e}(\top) = A$. -/
@[simp] theorem evalp_patTop (A : AMLStructure.{u, v} Sig) (e : Valuation A) :
    evalp A e patTop = Set.univ := by
  rw [patTop_def, evalp_patNeg, evalp_patBot, Set.compl_empty]

/-- Prop `\ref{basic-val}`(v):
$\overline{e}(\varphi \vee \psi) = \overline{e}(\varphi) \cup \overline{e}(\psi)$. -/
@[simp] theorem evalp_patOr (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ ψ : Pattern Sig) :
    evalp A e (patOr φ ψ) = evalp A e φ ∪ evalp A e ψ := by
  rw [patOr_def, evalp_imp_eq_compl_union, evalp_patNeg, compl_compl_eq]

/-- Prop `\ref{basic-val}`(vi):
$\overline{e}(\varphi \wedge \psi) = \overline{e}(\varphi) \cap \overline{e}(\psi)$. -/
@[simp] theorem evalp_patAnd (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ ψ : Pattern Sig) :
    evalp A e (patAnd φ ψ) = evalp A e φ ∩ evalp A e ψ := by
  rw [patAnd_def, evalp_patNeg, evalp_patOr, evalp_patNeg, evalp_patNeg,
    compl_compl_union_compl]

/-- Prop `\ref{basic-val}`(vii):
$\overline{e}(\varphi \leftrightarrow \psi) =
(\overline{e}(\varphi) \mathbin{\triangle} \overline{e}(\psi))^c$. -/
theorem evalp_patIff (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ ψ : Pattern Sig) :
    evalp A e (patIff φ ψ) = (symmDiff (evalp A e φ) (evalp A e ψ))ᶜ := by
  rw [patIff_def, evalp_patAnd, evalp_imp, evalp_imp, inter_compl_diff_eq_compl_symmDiff]

/-- Prop `\ref{basic-val}`(viii):
$\overline{e}(\forall x.\,\varphi) = \bigcap_{a \in A} \overline{e_{x \mapsto a}}(\varphi)$. -/
@[simp] theorem evalp_patForall (A : AMLStructure.{u, v} Sig) (e : Valuation A) (x : EVar)
    (φ : Pattern Sig) :
    evalp A e (patForall x φ) = ⋂ a : A.Carrier, evalp A (e.updateE x a) φ := by
  rw [patForall_def, evalp_patNeg, evalp_ex, compl_iUnion]
  congr 1; funext a; rw [evalp_patNeg, compl_compl_eq]

/-- Proposition `\ref{evaluation-patterns-free-variables}`: evaluation depends only on free
variables. -/
theorem evalp_eq_of_eqOn_freeVars {A : AMLStructure.{u, v} Sig} {e₁ e₂ : Valuation A}
    {φ : Pattern Sig}
    (he : Set.EqOn e₁.evarVal e₂.evarVal (freeEVar φ))
    (hS : Set.EqOn e₁.svarVal e₂.svarVal (freeSVar φ)) :
    evalp A e₁ φ = evalp A e₂ φ := by
  induction φ using Pattern.ind generalizing e₁ e₂ with
  | hevar x => simp only [freeEVar_evar] at he; simp [he (Set.mem_singleton x)]
  | hsvar X => simp only [freeSVar_svar] at hS; simp [hS (Set.mem_singleton X)]
  | hconst σ => simp
  | happl ψ χ ihψ ihχ =>
    simp only [freeEVar_appl, freeSVar_appl, Set.eqOn_union] at he hS
    simp [ihψ he.1 hS.1, ihχ he.2 hS.2]
  | himp ψ χ ihψ ihχ =>
    simp only [freeEVar_imp, freeSVar_imp, Set.eqOn_union] at he hS
    simp [ihψ he.1 hS.1, ihχ he.2 hS.2]
  | hex x ψ ih =>
    simp only [freeEVar_ex, freeSVar_ex] at he hS; simp only [evalp_ex]
    congr 1; funext a
    refine ih (fun y hy => ?_) (fun Y hY => ?_)
    · by_cases hyx : y = x
      · subst hyx; simp
      · simp only [Valuation.updateE_evarVal_ne _ hyx]; exact he ⟨hy, hyx⟩
    · simp only [Valuation.updateE_svarVal]; exact hS hY
  | hmu X ψ ih =>
    simp only [freeEVar_mu, freeSVar_mu] at he hS; simp only [evalp_mu]
    congr 1; funext B
    refine ih (fun y hy => ?_) (fun Y hY => ?_)
    · simp only [Valuation.updateS_evarVal]; exact he hy
    · by_cases hYX : Y = X
      · subst hYX; simp
      · simp only [Valuation.updateS_svarVal_ne _ hYX]; exact hS ⟨hY, hYX⟩

end PatternEvaluation

section SatisfactionModelsAndValidity

variable {Sig : Type u}

/-- Valuation satisfaction: $\mathcal{A} \models \varphi[e]$ iff $\overline{e}(\varphi) = A$
(`AML-semantics.tex:144-154`). -/
def Satisfies (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig) : Prop :=
  evalp A e φ = Set.univ

/-- Definitional unfolding of `Satisfies`. -/
theorem satisfies_def (A : AMLStructure.{u, v} Sig) (e : Valuation A) (φ : Pattern Sig) :
    Satisfies A e φ ↔ evalp A e φ = Set.univ := by rw [Satisfies]

@[simp] theorem satisfies_iff (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (φ : Pattern Sig) :
    Satisfies A e φ ↔ evalp A e φ = Set.univ := by rw [Satisfies]

/-- Corollary of Proposition `\ref{evaluation-patterns-free-variables}` (`AML-semantics.tex`). -/
theorem satisfies_iff_of_eqOn_freeVars {A : AMLStructure.{u, v} Sig} {e₁ e₂ : Valuation A}
    {φ : Pattern Sig}
    (he : Set.EqOn e₁.evarVal e₂.evarVal (freeEVar φ))
    (hS : Set.EqOn e₁.svarVal e₂.svarVal (freeSVar φ)) :
    Satisfies A e₁ φ ↔ Satisfies A e₂ φ := by
  rw [satisfies_def, satisfies_def, evalp_eq_of_eqOn_freeVars he hS]

section SatisfiesProps

variable {A : AMLStructure.{u, v} Sig} {e : Valuation A}

/-- Prop `\ref{A-e-models}`(i): $\mathcal{A} \models x[e]$ iff $|A| = 1$. -/
theorem satisfies_evar_iff_subsingleton (x : EVar) :
    Satisfies A e (Pattern.evar x) ↔ Subsingleton A.Carrier := by
  rw [satisfies_def, evalp_evar]
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ ({e.evarVal x} : Set A.Carrier) := by rw [h]; trivial
    have hb : b ∈ ({e.evarVal x} : Set A.Carrier) := by rw [h]; trivial
    rw [Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  · intro _; ext a; simp [Subsingleton.elim a (e.evarVal x)]

/-- Prop `\ref{A-e-models}`(ii): $\mathcal{A} \models X[e]$ iff $e(X) = A$. -/
theorem satisfies_svar_iff (X : SVar) :
    Satisfies A e (Pattern.svar X) ↔ e.svarVal X = Set.univ := by rw [satisfies_def, evalp_svar]

/-- Prop `\ref{A-e-models}`(iii): $\mathcal{A} \models \sigma[e]$ iff
$\sigma^{\mathcal{A}} = A$. -/
theorem satisfies_const_iff (σ : Sig) :
    Satisfies A e (Pattern.const σ) ↔ A.constInterp σ = Set.univ := by
  rw [satisfies_def, evalp_const]

/-- Prop `\ref{A-e-models}`(iv): $\mathcal{A} \not\models \bot[e]$. -/
theorem not_satisfies_patBot : ¬ Satisfies A e patBot := by
  rw [satisfies_def, evalp_patBot]
  intro h; obtain ⟨a⟩ := A.nonempty
  have ha : a ∈ (∅ : Set A.Carrier) := by rw [h]; trivial
  exact ha

/-- Prop `\ref{A-e-models}`(iv): $\mathcal{A} \models \top[e]$. -/
theorem satisfies_patTop : Satisfies A e patTop := by rw [satisfies_def, evalp_patTop]

/-- Prop `\ref{A-e-models}`(v):
$\mathcal{A} \models (\neg \varphi)[e]$ iff $\overline{e}(\varphi) = \emptyset$. -/
theorem satisfies_patNeg_iff (φ : Pattern Sig) :
    Satisfies A e (patNeg φ) ↔ evalp A e φ = ∅ := by
  rw [satisfies_def, evalp_patNeg, compl_eq_univ_iff]
/-- Prop `\ref{A-e-models}`(vi):
$\mathcal{A} \models (\varphi \cdot \psi)[e]$ iff extended application equals $A$. -/
theorem satisfies_appl_iff (φ ψ : Pattern Sig) :
    Satisfies A e (Pattern.appl φ ψ) ↔
      (⋃ b ∈ evalp A e φ, ⋃ c ∈ evalp A e ψ, A.app b c) = Set.univ := by
  rw [satisfies_def, evalp_appl, AMLStructure.extApp_def, appSet_def]
/-- Prop `\ref{A-e-models}`(vii): $\mathcal{A} \models (\varphi \wedge \psi)[e]$ iff both hold. -/
theorem satisfies_patAnd_iff (φ ψ : Pattern Sig) :
    Satisfies A e (patAnd φ ψ) ↔ Satisfies A e φ ∧ Satisfies A e ψ := by
  simp only [satisfies_def, evalp_patAnd, Set.eq_univ_iff_forall, Set.mem_inter_iff, forall_and]
/-- Prop `\ref{A-e-models}`(viii): $\mathcal{A} \models (\varphi \vee \psi)[e]$ iff
$\overline{e}(\varphi) \cup \overline{e}(\psi) = A$. -/
theorem satisfies_patOr_iff (φ ψ : Pattern Sig) :
    Satisfies A e (patOr φ ψ) ↔ evalp A e φ ∪ evalp A e ψ = Set.univ := by
  rw [satisfies_def, evalp_patOr]
/-- Prop `\ref{A-e-models}`(ix): $\mathcal{A} \models (\varphi \to \psi)[e]$ iff
$\overline{e}(\varphi) \subseteq \overline{e}(\psi)$. -/
theorem satisfies_imp_iff (φ ψ : Pattern Sig) :
    Satisfies A e (Pattern.imp φ ψ) ↔ evalp A e φ ⊆ evalp A e ψ := by
  rw [satisfies_def, evalp_imp, compl_eq_univ_iff, diff_eq_empty_iff]
/-- Prop `\ref{A-e-models}`(x): $\mathcal{A} \models (\varphi \leftrightarrow \psi)[e]$ iff
$\overline{e}(\varphi) = \overline{e}(\psi)$. -/
theorem satisfies_patIff_iff (φ ψ : Pattern Sig) :
    Satisfies A e (patIff φ ψ) ↔ evalp A e φ = evalp A e ψ := by
  rw [satisfies_def, evalp_patIff, compl_eq_univ_iff, symmDiff_eq_empty_iff]
/-- Prop `\ref{A-e-models}`(xi): equivalence iff mutual implication. -/
theorem satisfies_patIff_iff_imp (φ ψ : Pattern Sig) :
    Satisfies A e (patIff φ ψ) ↔
      Satisfies A e (Pattern.imp φ ψ) ∧ Satisfies A e (Pattern.imp ψ φ) := by
  rw [patIff_def, satisfies_patAnd_iff]
/-- Prop `\ref{A-e-models}`(xii): $\mathcal{A} \models (\exists x.\,\varphi)[e]$ iff
$\bigcup_{a \in A} \overline{e_{x \mapsto a}}(\varphi) = A$. -/
theorem satisfies_ex_iff (x : EVar) (φ : Pattern Sig) :
    Satisfies A e (Pattern.ex x φ) ↔
      (⋃ a : A.Carrier, evalp A (e.updateE x a) φ) = Set.univ := by
  rw [satisfies_def, evalp_ex]
/-- Prop `\ref{A-e-models}`(xiii): existential satisfaction from a witness $b \in A$. -/
theorem satisfies_ex_of_exists {x : EVar} {φ : Pattern Sig}
    (h : ∃ b : A.Carrier, Satisfies A (e.updateE x b) φ) :
    Satisfies A e (Pattern.ex x φ) := by
  rcases h with ⟨b, hb⟩; rw [satisfies_ex_iff]
  refine Set.eq_univ_iff_forall.mpr fun _ => Set.mem_iUnion.mpr ⟨b, ?_⟩
  rw [satisfies_def] at hb; rw [hb]; trivial
/-- Prop `\ref{A-e-models}`(xiv): $\mathcal{A} \models (\forall x.\,\varphi)[e]$ iff
$\forall a \in A, \mathcal{A} \models \varphi[e_{x \mapsto a}]$. -/
theorem satisfies_patForall_iff (x : EVar) (φ : Pattern Sig) :
    Satisfies A e (patForall x φ) ↔ ∀ a : A.Carrier, Satisfies A (e.updateE x a) φ := by
  simp only [satisfies_def, evalp_patForall, Set.iInter_eq_univ]
/-- Prop `\ref{A-e-models}`(xv): fixpoint satisfaction if satisfied for all $B \subseteq A$. -/
theorem satisfies_mu_of_forall {X : SVar} {φ : Pattern Sig}
    (h : ∀ B : Set A.Carrier, Satisfies A (e.updateS X B) φ) :
    Satisfies A e (Pattern.mu X φ) := by
  rw [satisfies_def, evalp_mu]
  refine Set.eq_univ_iff_forall.mpr fun _ => mem_muSet_iff.mpr fun B hB => ?_
  have hU := (satisfies_def _ _ _).mp (h B)
  rw [hU] at hB; exact hB trivial

end SatisfiesProps

/-- Model relation: $\mathcal{A} \models \varphi$ iff $\mathcal{A} \models \varphi[e]$ for all
$e$ (`AML-semantics-models-valid-log-equiv.tex:4-9`). -/
def Models (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) : Prop :=
  ∀ e : Valuation A, Satisfies A e φ

/-- Definitional unfolding of `Models`. -/
theorem models_def (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) :
    Models A φ ↔ ∀ e : Valuation A, Satisfies A e φ := by rw [Models]

@[simp] theorem models_iff (A : AMLStructure.{u, v} Sig) (φ : Pattern Sig) :
    Models A φ ↔ ∀ e : Valuation A, evalp A e φ = Set.univ := by
  simp only [Models, satisfies_iff]

section ModelsProps

variable {A : AMLStructure.{u, v} Sig}

/-- Prop `\ref{A-models}`(i): $\mathcal{A} \models x$ iff $|A| = 1$. -/
theorem models_evar_iff_subsingleton (x : EVar) :
    Models A (Pattern.evar x) ↔ Subsingleton A.Carrier := by
  rw [models_def]
  exact ⟨fun h => let ⟨e⟩ := Valuation.nonempty A; (satisfies_evar_iff_subsingleton x).mp (h e),
    fun h _ => (satisfies_evar_iff_subsingleton x).mpr h⟩
/-- Prop `\ref{A-models}`(ii): $\mathcal{A} \models \sigma$ iff $\sigma^{\mathcal{A}} = A$. -/
theorem models_const_iff (σ : Sig) :
    Models A (Pattern.const σ) ↔ A.constInterp σ = Set.univ := by
  rw [models_def]
  exact ⟨fun h => let ⟨e⟩ := Valuation.nonempty A; (satisfies_const_iff σ).mp (h e),
    fun h _ => (satisfies_const_iff σ).mpr h⟩
/-- Prop `\ref{A-models}`(iii): $\mathcal{A} \not\models \bot$. -/
theorem not_models_patBot : ¬ Models A patBot := by
  rw [models_def]; intro h; obtain ⟨e⟩ := Valuation.nonempty A; exact not_satisfies_patBot (h e)
/-- Prop `\ref{A-models}`(iii): $\mathcal{A} \models \top$. -/
theorem models_patTop : Models A patTop := fun _ => satisfies_patTop
/-- Prop `\ref{A-models}`(iv): $\mathcal{A} \models \varphi \wedge \psi$ iff both hold. -/
theorem models_patAnd_iff (φ ψ : Pattern Sig) :
    Models A (patAnd φ ψ) ↔ Models A φ ∧ Models A ψ := by
  simp only [models_def, satisfies_patAnd_iff, forall_and]
/-- Prop `\ref{A-models}`(v): equivalence in $\mathcal{A}$ iff mutual implication. -/
theorem models_patIff_iff (φ ψ : Pattern Sig) :
    Models A (patIff φ ψ) ↔ Models A (Pattern.imp φ ψ) ∧ Models A (Pattern.imp ψ φ) := by
  simp only [models_def, satisfies_patIff_iff_imp, forall_and]
/-- Prop `\ref{A-models}`(vi): modus ponens for `Models`. -/
theorem models_mp {φ ψ : Pattern Sig} (himp : Models A (Pattern.imp φ ψ)) (hφ : Models A φ) :
    Models A ψ := by
  intro e
  have h1 := (satisfies_imp_iff φ ψ).mp (himp e)
  have h2 := (satisfies_def _ _ _).mp (hφ e)
  rw [satisfies_def]; rw [h2, Set.univ_subset_iff] at h1; exact h1
/-- Prop `\ref{A-models}`(vii): $\mathcal{A} \models \varphi \leftrightarrow \psi$ implies
$\mathcal{A} \models \varphi \iff \mathcal{A} \models \psi$. -/
theorem models_iff_of_patIff {φ ψ : Pattern Sig} (h : Models A (patIff φ ψ)) :
    Models A φ ↔ Models A ψ := by
  rw [models_patIff_iff] at h; exact ⟨models_mp h.1, models_mp h.2⟩
/-- Prop `\ref{A-models}`(viii):
$\mathcal{A} \models \forall x.\,\varphi$ iff $\mathcal{A} \models \varphi$. -/
theorem models_patForall_iff (x : EVar) (φ : Pattern Sig) :
    Models A (patForall x φ) ↔ Models A φ := by
  rw [models_def, models_def]
  refine ⟨fun h e => ?_, fun h e => (satisfies_patForall_iff x φ).mpr fun a => h (e.updateE x a)⟩
  have ha := (satisfies_patForall_iff x φ).mp (h e) (e.evarVal x)
  rwa [Valuation.updateE_updateE_self] at ha

end ModelsProps

/-- Validity in universe `v`: $\models \varphi$ iff every $\tau$-structure with carrier in
`Type v` is a model of $\varphi$ (`AML-semantics-models-valid-log-equiv.tex:37-41`). -/
def Valid (φ : Pattern Sig) : Prop :=
  ∀ A : AMLStructure.{u, v} Sig, Models A φ

/-- Definitional unfolding of `Valid`. -/
theorem valid_def (φ : Pattern Sig) :
    Valid.{u, v} φ ↔ ∀ A : AMLStructure.{u, v} Sig, Models A φ := by rw [Valid]

@[simp] theorem valid_iff (φ : Pattern Sig) :
    Valid.{u, v} φ ↔
      ∀ (A : AMLStructure.{u, v} Sig) (e : Valuation A), evalp A e φ = Set.univ := by
  simp only [Valid, models_iff]

/-- Fact `\ref{valid-basic}`(i): $\models \top$. -/
theorem valid_patTop : Valid.{u, v} (patTop : Pattern Sig) := fun _ => models_patTop
/-- Fact `\ref{valid-basic}`(ii):
$\models \varphi \wedge \psi$ iff $\models \varphi$ and $\models \psi$. -/
theorem valid_patAnd_iff (φ ψ : Pattern Sig) :
    Valid.{u, v} (patAnd φ ψ) ↔ Valid.{u, v} φ ∧ Valid.{u, v} ψ := by
  simp only [valid_def, models_patAnd_iff, forall_and]
/-- Fact `\ref{valid-basic}`(iii):
$\models \varphi \leftrightarrow \psi$ iff mutual implication is valid. -/
theorem valid_patIff_iff (φ ψ : Pattern Sig) :
    Valid.{u, v} (patIff φ ψ) ↔
      Valid.{u, v} (Pattern.imp φ ψ) ∧ Valid.{u, v} (Pattern.imp ψ φ) := by
  simp only [valid_def, models_patIff_iff, forall_and]
/-- Fact `\ref{valid-basic}`(iv): modus ponens for `Valid`. -/
theorem valid_mp {φ ψ : Pattern Sig} (himp : Valid.{u, v} (Pattern.imp φ ψ))
    (hφ : Valid.{u, v} φ) : Valid.{u, v} ψ := fun A => models_mp (himp A) (hφ A)
/-- Fact `\ref{valid-basic}`(v):
$\models \varphi \leftrightarrow \psi$ implies $\models \varphi \iff \models \psi$. -/
theorem valid_iff_of_patIff {φ ψ : Pattern Sig} (h : Valid.{u, v} (patIff φ ψ)) :
    Valid.{u, v} φ ↔ Valid.{u, v} ψ := by
  rw [valid_patIff_iff] at h; exact ⟨valid_mp h.1, valid_mp h.2⟩
/-- Non-vacuity check: element variables are not valid (witnessed by `boolStructure`). -/
theorem not_valid_evar (x : EVar) : ¬ Valid.{u, v} (Pattern.evar x : Pattern Sig) := fun h =>
  boolStructure_not_subsingleton.{u, v} Sig
    ((models_evar_iff_subsingleton x).mp (h (boolStructure.{u, v} Sig)))
/-- Non-vacuity check: `patBot` is not valid (witnessed by `boolStructure`). -/
theorem not_valid_patBot : ¬ Valid.{u, v} (patBot : Pattern Sig) :=
  fun h => not_models_patBot (h (boolStructure.{u, v} Sig))

end SatisfactionModelsAndValidity

section FiniteConjunctionsAndDisjunctions

variable {Sig : Type u}

/-- Evaluation of a finite conjunction (`AML-semantics-finite-conj-disj.tex:6-12`). -/
theorem evalp_finAnd (A : AMLStructure.{u, v} Sig) (e : Valuation A) :
    ∀ {n : ℕ} (φ : Fin (n + 1) → Pattern Sig),
      evalp A e (finAnd φ) = ⋂ i : Fin (n + 1), evalp A e (φ i)
  | 0, φ => by
    ext a; simp only [finAnd_zero, Set.mem_iInter]
    exact ⟨fun ha i => by have : i = 0 := Fin.ext (by omega); subst this; exact ha, fun h => h 0⟩
  | n + 1, φ => by
    have ih := evalp_finAnd A e (fun i : Fin (n + 1) => φ i.castSucc)
    ext a; simp only [finAnd_succ, evalp_patAnd, ih, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨h1, h2⟩ i => ?_, fun h => ⟨fun i => h i.castSucc, h (Fin.last (n + 1))⟩⟩
    by_cases hlast : i = Fin.last (n + 1)
    · subst hlast; exact h2
    · exact h1 ⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun hq => hlast (Fin.ext hq))⟩

/-- Evaluation of a finite disjunction (`AML-semantics-finite-conj-disj.tex:6-12`). -/
theorem evalp_finOr (A : AMLStructure.{u, v} Sig) (e : Valuation A) :
    ∀ {n : ℕ} (φ : Fin (n + 1) → Pattern Sig),
      evalp A e (finOr φ) = ⋃ i : Fin (n + 1), evalp A e (φ i)
  | 0, φ => by
    ext a; simp only [finOr_zero, Set.mem_iUnion]
    exact ⟨fun ha => ⟨0, ha⟩, fun ⟨i, hi⟩ => by
      have : i = 0 := Fin.ext (by omega); subst this; exact hi⟩
  | n + 1, φ => by
    have ih := evalp_finOr A e (fun i : Fin (n + 1) => φ i.castSucc)
    ext a; simp only [finOr_succ, evalp_patOr, ih, Set.mem_union, Set.mem_iUnion]
    refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
    · rintro (⟨i, hi⟩ | h); exacts [⟨i.castSucc, hi⟩, ⟨Fin.last (n + 1), h⟩]
    · by_cases hlast : i = Fin.last (n + 1)
      · subst hlast; exact Or.inr hi
      · exact Or.inl ⟨⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
          (fun hq => hlast (Fin.ext hq))⟩, hi⟩

/-- Prop `\ref{A-e-models-finite-disj-conj}`(1)(a): satisfaction of a finite conjunction. -/
theorem satisfies_finAnd_iff {A : AMLStructure.{u, v} Sig} {e : Valuation A} {n : ℕ}
    (φ : Fin (n + 1) → Pattern Sig) :
    Satisfies A e (finAnd φ) ↔ ∀ i : Fin (n + 1), Satisfies A e (φ i) := by
  simp only [satisfies_def, evalp_finAnd A e φ, Set.iInter_eq_univ]

/-- Prop `\ref{A-e-models-finite-disj-conj}`(1)(b): satisfaction of a finite disjunction. -/
theorem satisfies_finOr_iff {A : AMLStructure.{u, v} Sig} {e : Valuation A} {n : ℕ}
    (φ : Fin (n + 1) → Pattern Sig) :
    Satisfies A e (finOr φ) ↔ (⋃ i : Fin (n + 1), evalp A e (φ i)) = Set.univ := by
  rw [satisfies_def, evalp_finOr A e φ]

/-- Prop `\ref{A-e-models-finite-disj-conj}`(2): `Models` for a finite conjunction. -/
theorem models_finAnd_iff {A : AMLStructure.{u, v} Sig} {n : ℕ}
    (φ : Fin (n + 1) → Pattern Sig) :
    Models A (finAnd φ) ↔ ∀ i : Fin (n + 1), Models A (φ i) := by
  simp only [models_def, satisfies_finAnd_iff]; exact forall_comm

/-- Prop `\ref{A-e-models-finite-disj-conj}`(3): `Valid` for a finite conjunction. -/
theorem valid_finAnd_iff {n : ℕ} (φ : Fin (n + 1) → Pattern Sig) :
    Valid.{u, v} (finAnd φ) ↔ ∀ i : Fin (n + 1), Valid.{u, v} (φ i) := by
  simp only [valid_def, models_finAnd_iff]; exact forall_comm

end FiniteConjunctionsAndDisjunctions

section SetsOfPatternsAndClosedPatterns

variable {Sig : Type u}

/-- Valuation satisfaction for a set of patterns (`AML-semantics-sets-patterns.tex:5-10`). -/
def SatisfiesSet (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (Γ : Set (Pattern Sig)) : Prop :=
  ∀ γ ∈ Γ, Satisfies A e γ

/-- Definitional unfolding of `SatisfiesSet`. -/
theorem satisfiesSet_def (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (Γ : Set (Pattern Sig)) :
    SatisfiesSet A e Γ ↔ ∀ γ ∈ Γ, Satisfies A e γ := by rw [SatisfiesSet]

@[simp] theorem satisfiesSet_iff (A : AMLStructure.{u, v} Sig) (e : Valuation A)
    (Γ : Set (Pattern Sig)) :
    SatisfiesSet A e Γ ↔ ∀ γ ∈ Γ, evalp A e γ = Set.univ := by
  simp only [SatisfiesSet, satisfies_iff]

/-- Structure satisfaction for a set of patterns (`AML-semantics-sets-patterns.tex:12-16`). -/
def ModelsSet (A : AMLStructure.{u, v} Sig) (Γ : Set (Pattern Sig)) : Prop :=
  ∀ e : Valuation A, SatisfiesSet A e Γ

/-- Definitional unfolding of `ModelsSet`. -/
theorem modelsSet_def (A : AMLStructure.{u, v} Sig) (Γ : Set (Pattern Sig)) :
    ModelsSet A Γ ↔ ∀ e : Valuation A, SatisfiesSet A e Γ := by rw [ModelsSet]

@[simp] theorem modelsSet_iff (A : AMLStructure.{u, v} Sig) (Γ : Set (Pattern Sig)) :
    ModelsSet A Γ ↔ ∀ (e : Valuation A) (γ : Pattern Sig), γ ∈ Γ → evalp A e γ = Set.univ := by
  simp only [ModelsSet, satisfiesSet_iff]

/-- Structure satisfaction of $\Gamma$ iff $\mathcal{A} \models \gamma$ for all
$\gamma \in \Gamma$. -/
theorem modelsSet_iff_forall_models (A : AMLStructure.{u, v} Sig) (Γ : Set (Pattern Sig)) :
    ModelsSet A Γ ↔ ∀ γ ∈ Γ, Models A γ := by
  simp only [modelsSet_def, satisfiesSet_def, models_def]
  exact ⟨fun h γ hγ e => h e γ hγ, fun h e γ hγ => h γ hγ e⟩

/-- A pattern is closed iff $FV(\varphi) = \emptyset$
(`AML-semantics-closed-patterns.tex:3-5`). -/
def IsClosedPattern (φ : Pattern Sig) : Prop :=
  freeVars φ = ∅

/-- Definitional unfolding of `IsClosedPattern`. -/
theorem isClosedPattern_def (φ : Pattern Sig) :
    IsClosedPattern φ ↔ freeVars φ = ∅ := by rw [IsClosedPattern]

@[simp] theorem isClosedPattern_iff (φ : Pattern Sig) :
    IsClosedPattern φ ↔ freeEVar φ = ∅ ∧ freeSVar φ = ∅ := by
  rw [isClosedPattern_def]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨he, hS⟩ => ?_⟩
  · ext x; simp only [Set.mem_empty_iff_false, iff_false]
    intro hx; have hm := mem_freeVars_inl.mpr hx; rw [h] at hm; exact hm
  · ext X; simp only [Set.mem_empty_iff_false, iff_false]
    intro hX; have hm := mem_freeVars_inr.mpr hX; rw [h] at hm; exact hm
  · ext v; rcases v with x | X <;> simp [he, hS]

/-- Closed patterns evaluate identically under all valuations
(`AML-semantics-closed-patterns.tex:10-15`). -/
theorem evalp_closed {A : AMLStructure.{u, v} Sig} {φ : Pattern Sig} (hφ : IsClosedPattern φ)
    (e₁ e₂ : Valuation A) :
    evalp A e₁ φ = evalp A e₂ φ := by
  obtain ⟨he, hS⟩ := (isClosedPattern_iff φ).mp hφ
  exact evalp_eq_of_eqOn_freeVars (by rw [he]; exact Set.eqOn_empty _ _)
    (by rw [hS]; exact Set.eqOn_empty _ _)

/-- Closed patterns are satisfied uniformly across valuations
(`AML-semantics-closed-patterns.tex:10-15`). -/
theorem satisfies_closed_iff {A : AMLStructure.{u, v} Sig} {φ : Pattern Sig}
    (hφ : IsClosedPattern φ) (e₁ e₂ : Valuation A) :
    Satisfies A e₁ φ ↔ Satisfies A e₂ φ := by
  rw [satisfies_def, satisfies_def, evalp_closed hφ e₁ e₂]

/-- Corollary `\ref{closed-eval-all}`(1): a closed pattern is satisfied by all valuations or
none. -/
theorem satisfies_closed_dichotomy {A : AMLStructure.{u, v} Sig} {φ : Pattern Sig}
    (hφ : IsClosedPattern φ) :
    (∀ e : Valuation A, Satisfies A e φ) ∨ (∀ e : Valuation A, ¬ Satisfies A e φ) := by
  obtain ⟨e₀⟩ := Valuation.nonempty A
  by_cases h : Satisfies A e₀ φ
  · exact Or.inl fun e => (satisfies_closed_iff hφ e e₀).mpr h
  · exact Or.inr fun e he => h ((satisfies_closed_iff hφ e e₀).mp he)

/-- Corollary `\ref{closed-eval-all}`(2): $\mathcal{A} \models \varphi$ iff
$\mathcal{A} \models \varphi[e]$ for some $e$. -/
theorem models_closed_iff_exists {A : AMLStructure.{u, v} Sig} {φ : Pattern Sig}
    (hφ : IsClosedPattern φ) :
    Models A φ ↔ ∃ e : Valuation A, Satisfies A e φ := by
  refine ⟨fun h => let ⟨e⟩ := Valuation.nonempty A; ⟨e, h e⟩, ?_⟩
  rintro ⟨e, he⟩ e'; exact (satisfies_closed_iff hφ e' e).mpr he

end SetsOfPatternsAndClosedPatterns

end Papers.arxiv_2506_10088
