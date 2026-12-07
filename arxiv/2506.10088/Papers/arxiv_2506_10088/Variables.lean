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
public import Papers.arxiv_2506_10088.Subpatterns

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Insert

/-!
# Free and Bound Variables in AML

This module formalizes Section 2.4 of Laurenţiu Leuştean, *Notes on applicative matching logic*
(`arXiv:2506.10088v3`):

- **Positional quantifiers, binders, and free/bound occurrences (`IsQuantifierOnAt`,
  `OccursBoundEVarAt`, `OccursFreeEVarAt`, `IsBoundEVar`, `IsFreeEVar`, `IsBinderOnAt`,
  `OccursBoundSVarAt`, `OccursFreeSVarAt`, `IsBoundSVar`, `IsFreeSVar`)**: literal positional
  definitions over Polish expressions `φ.expr` and positional shift lemmas.
- **Recursive free-variable sets (`freeEVar`, `freeSVar`, `freeVars`, `freeEVar_unique`,
  `freeSVar_unique`, `freeVars_unique`)**: recursive sets of free element and set variables,
  their uniqueness via `Pattern.recursion_principle`, and their equivalence
  (`isFreeEVar_iff_mem_freeEVar`, `isFreeSVar_iff_mem_freeSVar`) with the positional definitions.

## Source correspondence

- `AML-language-free-bound.tex`:
  `IsQuantifierOnAt`, `OccursBoundEVarAt`, `OccursFreeEVarAt`, `IsBoundEVar`, `IsFreeEVar`,
  `IsBinderOnAt`, `OccursBoundSVarAt`, `OccursFreeSVarAt`, `IsBoundSVar`, `IsFreeSVar`,
  `freeEVar`, `freeSVar`, `freeVars`, `freeEVar_unique`, `freeSVar_unique`, `freeVars_unique`
  (`AML-language-free-bound.tex:57-71`).
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section FreeAndBoundVariables

variable {Sig : Type u}

/-- $\exists$ is a quantifier on $x$ at the $i$-th place of $\varphi$ with scope $\psi$
(`AML-language-free-bound.tex:7-8`). -/
def IsQuantifierOnAt (φ : Pattern Sig) (x : EVar) (i : ℕ) (ψ : Pattern Sig) : Prop :=
  ∃ j : ℕ, i < j ∧ j < φ.expr.length ∧
    φ.expr[i]? = some .ex ∧ φ.expr[i + 1]? = some (.evar x) ∧
    Pattern.subexpr φ.expr i j = ψ.expr

/-- Characterization of `IsQuantifierOnAt`. -/
@[simp]
theorem isQuantifierOnAt_iff {φ : Pattern Sig} {x : EVar} {i : ℕ} {ψ : Pattern Sig} :
    IsQuantifierOnAt φ x i ψ ↔
      ∃ j : ℕ, i < j ∧ j < φ.expr.length ∧
        φ.expr[i]? = some .ex ∧ φ.expr[i + 1]? = some (.evar x) ∧
        Pattern.subexpr φ.expr i j = ψ.expr :=
  Iff.rfl

/-- Element variable $x$ occurs bound at the $k$-th place of $\varphi$
(`AML-language-free-bound.tex:9-12`). -/
def OccursBoundEVarAt (φ : Pattern Sig) (x : EVar) (k : ℕ) : Prop :=
  φ.expr[k]? = some (.evar x) ∧
    ∃ (i j : ℕ) (ψ : Pattern Sig), i < k ∧ k ≤ j ∧
      IsQuantifierOnAt φ x i ψ ∧ Pattern.subexpr φ.expr i j = ψ.expr

/-- Characterization of `OccursBoundEVarAt`. -/
@[simp]
theorem occursBoundEVarAt_iff {φ : Pattern Sig} {x : EVar} {k : ℕ} :
    OccursBoundEVarAt φ x k ↔
      φ.expr[k]? = some (.evar x) ∧
        ∃ (i j : ℕ) (ψ : Pattern Sig), i < k ∧ k ≤ j ∧
          IsQuantifierOnAt φ x i ψ ∧ Pattern.subexpr φ.expr i j = ψ.expr :=
  Iff.rfl

/-- Simplified positional characterization of `OccursBoundEVarAt` avoiding redundant `j`. -/
theorem occursBoundEVarAt_iff_span {φ : Pattern Sig} {x : EVar} {k : ℕ} :
    OccursBoundEVarAt φ x k ↔
      φ.expr[k]? = some (.evar x) ∧
        ∃ i j : ℕ, i < k ∧ k ≤ j ∧ j < φ.expr.length ∧
          φ.expr[i]? = some .ex ∧ φ.expr[i + 1]? = some (.evar x) ∧
          IsPattern (Pattern.subexpr φ.expr i j) := by
  constructor
  · rintro ⟨hk, i, j, ψ, hik, hkj, ⟨j', hij', hj', hex, hx, hsub'⟩, hsub⟩
    have hk_lt := (List.getElem?_eq_some_iff.mp hk).1
    have hlen_j : (Pattern.subexpr φ.expr i j).length = ψ.expr.length := congrArg List.length hsub
    have hlen' : (Pattern.subexpr φ.expr i j').length = ψ.expr.length :=
      congrArg List.length hsub'
    rw [Pattern.subexpr_length hij'.le hj'] at hlen'
    rw [Pattern.subexpr_length_min] at hlen_j
    have hkj' : k ≤ j' := by omega
    refine ⟨hk, i, j', hik, hkj', hj', hex, hx, hsub' ▸ ψ.isPattern⟩
  · rintro ⟨hk, i, j, hik, hkj, hj, hex, hx, hpat⟩
    exact ⟨hk, i, j, ⟨Pattern.subexpr φ.expr i j, hpat⟩, hik, hkj,
      ⟨j, by omega, hj, hex, hx, rfl⟩, rfl⟩

/-- Element variable $x$ occurs free at the $k$-th place of $\varphi$
(`AML-language-free-bound.tex:13-14`). -/
def OccursFreeEVarAt (φ : Pattern Sig) (x : EVar) (k : ℕ) : Prop :=
  φ.expr[k]? = some (.evar x) ∧ ¬ OccursBoundEVarAt φ x k

@[simp]
theorem occursFreeEVarAt_iff {φ : Pattern Sig} {x : EVar} {k : ℕ} :
    OccursFreeEVarAt φ x k ↔ φ.expr[k]? = some (.evar x) ∧ ¬ OccursBoundEVarAt φ x k :=
  Iff.rfl

/-- Element variable $x$ is a bound variable of $\varphi$ (`AML-language-free-bound.tex:15-16`). -/
def IsBoundEVar (φ : Pattern Sig) (x : EVar) : Prop :=
  ∃ k : ℕ, OccursBoundEVarAt φ x k

/-- Definitional unfolding of `IsBoundEVar`. -/
theorem isBoundEVar_def (φ : Pattern Sig) (x : EVar) :
    IsBoundEVar φ x = ∃ k : ℕ, OccursBoundEVarAt φ x k := by
  rw [IsBoundEVar]

/-- Characterization of `IsBoundEVar`. -/
theorem isBoundEVar_iff {φ : Pattern Sig} {x : EVar} :
    IsBoundEVar φ x ↔ ∃ k : ℕ, OccursBoundEVarAt φ x k :=
  Iff.rfl

/-- Element variable $x$ is a free variable of $\varphi$ (`AML-language-free-bound.tex:17-18`). -/
def IsFreeEVar (φ : Pattern Sig) (x : EVar) : Prop :=
  ∃ k : ℕ, OccursFreeEVarAt φ x k

/-- Definitional unfolding of `IsFreeEVar`. -/
theorem isFreeEVar_def (φ : Pattern Sig) (x : EVar) :
    IsFreeEVar φ x = ∃ k : ℕ, OccursFreeEVarAt φ x k := by
  rw [IsFreeEVar]

/-- Characterization of `IsFreeEVar`. -/
theorem isFreeEVar_iff {φ : Pattern Sig} {x : EVar} :
    IsFreeEVar φ x ↔ ∃ k : ℕ, OccursFreeEVarAt φ x k :=
  Iff.rfl

/-- $\mu$ is a binder on $X$ at the $i$-th place of $\varphi$ with scope $\psi$
(`AML-language-free-bound.tex:26-28`). -/
def IsBinderOnAt (φ : Pattern Sig) (X : SVar) (i : ℕ) (ψ : Pattern Sig) : Prop :=
  ∃ j : ℕ, i < j ∧ j < φ.expr.length ∧
    φ.expr[i]? = some .mu ∧ φ.expr[i + 1]? = some (.svar X) ∧
    Pattern.subexpr φ.expr i j = ψ.expr

@[simp]
theorem isBinderOnAt_iff {φ : Pattern Sig} {X : SVar} {i : ℕ} {ψ : Pattern Sig} :
    IsBinderOnAt φ X i ψ ↔
      ∃ j : ℕ, i < j ∧ j < φ.expr.length ∧
        φ.expr[i]? = some .mu ∧ φ.expr[i + 1]? = some (.svar X) ∧
        Pattern.subexpr φ.expr i j = ψ.expr :=
  Iff.rfl

/-- Set variable $X$ occurs bound at the $k$-th place of $\varphi$
(`AML-language-free-bound.tex:29-31`). -/
def OccursBoundSVarAt (φ : Pattern Sig) (X : SVar) (k : ℕ) : Prop :=
  φ.expr[k]? = some (.svar X) ∧
    ∃ (i j : ℕ) (ψ : Pattern Sig), i < k ∧ k ≤ j ∧
      IsBinderOnAt φ X i ψ ∧ Pattern.subexpr φ.expr i j = ψ.expr

@[simp]
theorem occursBoundSVarAt_iff {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursBoundSVarAt φ X k ↔
      φ.expr[k]? = some (.svar X) ∧
        ∃ (i j : ℕ) (ψ : Pattern Sig), i < k ∧ k ≤ j ∧
          IsBinderOnAt φ X i ψ ∧ Pattern.subexpr φ.expr i j = ψ.expr :=
  Iff.rfl

/-- Simplified positional characterization of `OccursBoundSVarAt`. -/
theorem occursBoundSVarAt_iff_span {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursBoundSVarAt φ X k ↔
      φ.expr[k]? = some (.svar X) ∧
        ∃ i j : ℕ, i < k ∧ k ≤ j ∧ j < φ.expr.length ∧
          φ.expr[i]? = some .mu ∧ φ.expr[i + 1]? = some (.svar X) ∧
          IsPattern (Pattern.subexpr φ.expr i j) := by
  constructor
  · rintro ⟨hk, i, j, ψ, hik, hkj, ⟨j', hij', hj', hmu, hX, hsub'⟩, hsub⟩
    have hk_lt := (List.getElem?_eq_some_iff.mp hk).1
    have hlen_j : (Pattern.subexpr φ.expr i j).length = ψ.expr.length := congrArg List.length hsub
    have hlen' : (Pattern.subexpr φ.expr i j').length = ψ.expr.length :=
      congrArg List.length hsub'
    rw [Pattern.subexpr_length hij'.le hj'] at hlen'
    rw [Pattern.subexpr_length_min] at hlen_j
    have hkj' : k ≤ j' := by omega
    refine ⟨hk, i, j', hik, hkj', hj', hmu, hX, hsub' ▸ ψ.isPattern⟩
  · rintro ⟨hk, i, j, hik, hkj, hj, hmu, hX, hpat⟩
    exact ⟨hk, i, j, ⟨Pattern.subexpr φ.expr i j, hpat⟩, hik, hkj,
      ⟨j, by omega, hj, hmu, hX, rfl⟩, rfl⟩

/-- Set variable $X$ occurs free at the $k$-th place of $\varphi$
(`AML-language-free-bound.tex:32-33`). -/
def OccursFreeSVarAt (φ : Pattern Sig) (X : SVar) (k : ℕ) : Prop :=
  φ.expr[k]? = some (.svar X) ∧ ¬ OccursBoundSVarAt φ X k

@[simp]
theorem occursFreeSVarAt_iff {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursFreeSVarAt φ X k ↔ φ.expr[k]? = some (.svar X) ∧ ¬ OccursBoundSVarAt φ X k :=
  Iff.rfl

/-- Set variable $X$ is a bound variable of $\varphi$ (`AML-language-free-bound.tex:34-35`). -/
def IsBoundSVar (φ : Pattern Sig) (X : SVar) : Prop :=
  ∃ k : ℕ, OccursBoundSVarAt φ X k

/-- Definitional unfolding of `IsBoundSVar`. -/
theorem isBoundSVar_def (φ : Pattern Sig) (X : SVar) :
    IsBoundSVar φ X = ∃ k : ℕ, OccursBoundSVarAt φ X k := by
  rw [IsBoundSVar]

/-- Characterization of `IsBoundSVar`. -/
theorem isBoundSVar_iff {φ : Pattern Sig} {X : SVar} :
    IsBoundSVar φ X ↔ ∃ k : ℕ, OccursBoundSVarAt φ X k :=
  Iff.rfl

/-- Set variable $X$ is a free variable of $\varphi$ (`AML-language-free-bound.tex:36-37`). -/
def IsFreeSVar (φ : Pattern Sig) (X : SVar) : Prop :=
  ∃ k : ℕ, OccursFreeSVarAt φ X k

/-- Definitional unfolding of `IsFreeSVar`. -/
theorem isFreeSVar_def (φ : Pattern Sig) (X : SVar) :
    IsFreeSVar φ X = ∃ k : ℕ, OccursFreeSVarAt φ X k := by
  rw [IsFreeSVar]

/-- Characterization of `IsFreeSVar`. -/
theorem isFreeSVar_iff {φ : Pattern Sig} {X : SVar} :
    IsFreeSVar φ X ↔ ∃ k : ℕ, OccursFreeSVarAt φ X k :=
  Iff.rfl

/-- Recursive set of free element variables of $\varphi$ (`AML-language-free-bound.tex:50-55`). -/
def freeEVar (φ : Pattern Sig) : Set EVar :=
  Pattern.fold
    (fun x => ({x} : Set EVar))
    (fun _ => ∅)
    (fun _ => ∅)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s x _ => s \ {x})
    (fun s _ _ => s)
    φ

/-- Definitional unfolding of `freeEVar`. -/
theorem freeEVar_def (φ : Pattern Sig) :
    freeEVar φ =
      Pattern.fold (fun x => ({x} : Set EVar)) (fun _ => ∅) (fun _ => ∅)
        (fun s1 s2 _ _ => s1 ∪ s2) (fun s1 s2 _ _ => s1 ∪ s2)
        (fun s x _ => s \ {x}) (fun s _ _ => s) φ := by
  rw [freeEVar]

@[simp] theorem freeEVar_evar (x : EVar) : freeEVar (Pattern.evar x : Pattern Sig) = {x} := by
  simp [freeEVar]

@[simp] theorem freeEVar_svar (X : SVar) : freeEVar (Pattern.svar X : Pattern Sig) = ∅ := by
  simp [freeEVar]

@[simp] theorem freeEVar_const (σ : Sig) : freeEVar (Pattern.const σ : Pattern Sig) = ∅ := by
  simp [freeEVar]

@[simp] theorem freeEVar_appl (φ ψ : Pattern Sig) :
    freeEVar (Pattern.appl φ ψ) = freeEVar φ ∪ freeEVar ψ := by
  simp [freeEVar]

@[simp] theorem freeEVar_imp (φ ψ : Pattern Sig) :
    freeEVar (Pattern.imp φ ψ) = freeEVar φ ∪ freeEVar ψ := by
  simp [freeEVar]

@[simp] theorem freeEVar_ex (x : EVar) (φ : Pattern Sig) :
    freeEVar (Pattern.ex x φ) = freeEVar φ \ {x} := by
  simp [freeEVar]

@[simp] theorem freeEVar_mu (X : SVar) (φ : Pattern Sig) :
    freeEVar (Pattern.mu X φ) = freeEVar φ := by
  simp [freeEVar]

/-- Recursive set of free set variables of $\varphi$ (`AML-language-free-bound.tex:50-55`). -/
def freeSVar (φ : Pattern Sig) : Set SVar :=
  Pattern.fold
    (fun _ => ∅)
    (fun X => ({X} : Set SVar))
    (fun _ => ∅)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s _ _ => s)
    (fun s X _ => s \ {X})
    φ

/-- Definitional unfolding of `freeSVar`. -/
theorem freeSVar_def (φ : Pattern Sig) :
    freeSVar φ =
      Pattern.fold (fun _ => ∅) (fun X => ({X} : Set SVar)) (fun _ => ∅)
        (fun s1 s2 _ _ => s1 ∪ s2) (fun s1 s2 _ _ => s1 ∪ s2)
        (fun s _ _ => s) (fun s X _ => s \ {X}) φ := by
  rw [freeSVar]

@[simp] theorem freeSVar_evar (x : EVar) : freeSVar (Pattern.evar x : Pattern Sig) = ∅ := by
  simp [freeSVar]

@[simp] theorem freeSVar_svar (X : SVar) : freeSVar (Pattern.svar X : Pattern Sig) = {X} := by
  simp [freeSVar]

@[simp] theorem freeSVar_const (σ : Sig) : freeSVar (Pattern.const σ : Pattern Sig) = ∅ := by
  simp [freeSVar]

@[simp] theorem freeSVar_appl (φ ψ : Pattern Sig) :
    freeSVar (Pattern.appl φ ψ) = freeSVar φ ∪ freeSVar ψ := by
  simp [freeSVar]

@[simp] theorem freeSVar_imp (φ ψ : Pattern Sig) :
    freeSVar (Pattern.imp φ ψ) = freeSVar φ ∪ freeSVar ψ := by
  simp [freeSVar]

@[simp] theorem freeSVar_ex (x : EVar) (φ : Pattern Sig) :
    freeSVar (Pattern.ex x φ) = freeSVar φ := by
  simp [freeSVar]

@[simp] theorem freeSVar_mu (X : SVar) (φ : Pattern Sig) :
    freeSVar (Pattern.mu X φ) = freeSVar φ \ {X} := by
  simp [freeSVar]

/-- Combined set of free element and set variables $FV(\varphi) \subseteq EVar \cup SVar$
(`AML-language-free-bound.tex:42`). -/
def freeVars (φ : Pattern Sig) : Set (EVar ⊕ SVar) :=
  Sum.inl '' freeEVar φ ∪ Sum.inr '' freeSVar φ

@[simp] theorem mem_freeVars_inl {φ : Pattern Sig} {x : EVar} :
    Sum.inl x ∈ freeVars φ ↔ x ∈ freeEVar φ := by
  simp [freeVars]

@[simp] theorem mem_freeVars_inr {φ : Pattern Sig} {X : SVar} :
    Sum.inr X ∈ freeVars φ ↔ X ∈ freeSVar φ := by
  simp [freeVars]

theorem freeVars_evar (x : EVar) : freeVars (Pattern.evar x : Pattern Sig) = {Sum.inl x} := by
  ext v; rcases v with y | Y <;> simp

theorem freeVars_svar (X : SVar) : freeVars (Pattern.svar X : Pattern Sig) = {Sum.inr X} := by
  ext v; rcases v with y | Y <;> simp

theorem freeVars_const (σ : Sig) : freeVars (Pattern.const σ : Pattern Sig) = ∅ := by
  ext v; rcases v with y | Y <;> simp

theorem freeVars_appl (φ ψ : Pattern Sig) :
    freeVars (Pattern.appl φ ψ) = freeVars φ ∪ freeVars ψ := by
  ext v; rcases v with y | Y <;> simp

theorem freeVars_imp (φ ψ : Pattern Sig) :
    freeVars (Pattern.imp φ ψ) = freeVars φ ∪ freeVars ψ := by
  ext v; rcases v with y | Y <;> simp

theorem freeVars_ex (x : EVar) (φ : Pattern Sig) :
    freeVars (Pattern.ex x φ) = freeVars φ \ {Sum.inl x} := by
  ext v; rcases v with y | Y <;> simp

theorem freeVars_mu (X : SVar) (φ : Pattern Sig) :
    freeVars (Pattern.mu X φ) = freeVars φ \ {Sum.inr X} := by
  ext v; rcases v with y | Y <;> simp

/-- Uniqueness of `freeEVar` via `Pattern.recursion_principle`
(`AML-language-free-bound.tex:57-71`). -/
theorem freeEVar_unique (F : Pattern Sig → Set EVar)
    (hevar : ∀ x : EVar, F (Pattern.evar x) = {x})
    (hsvar : ∀ X : SVar, F (Pattern.svar X) = ∅)
    (hconst : ∀ σ : Sig, F (Pattern.const σ) = ∅)
    (happl : ∀ φ ψ : Pattern Sig, F (Pattern.appl φ ψ) = F φ ∪ F ψ)
    (himp : ∀ φ ψ : Pattern Sig, F (Pattern.imp φ ψ) = F φ ∪ F ψ)
    (hex : ∀ (x : EVar) (φ : Pattern Sig), F (Pattern.ex x φ) = F φ \ {x})
    (hmu : ∀ (X : SVar) (φ : Pattern Sig), F (Pattern.mu X φ) = F φ) :
    F = freeEVar := by
  let g0 : { e : Expr Sig // IsAtomic e } → Set EVar := fun ⟨e, _⟩ =>
    match e with
    | [.evar x] => {x}
    | _ => ∅
  obtain ⟨_, _, huniq⟩ := Pattern.recursion_principle (Sig := Sig) (D := Set EVar) g0
    (fun s1 s2 _ _ => s1 ∪ s2) (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s x _ => s \ {x}) (fun s _ _ => s)
  have hF := huniq F ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact hevar x
      · exact hsvar X
      · exact hconst σ,
    happl, himp, hex, hmu⟩
  have hE := huniq freeEVar ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact freeEVar_evar x
      · exact freeEVar_svar X
      · exact freeEVar_const σ,
    freeEVar_appl, freeEVar_imp, freeEVar_ex, freeEVar_mu⟩
  exact hF.trans hE.symm

/-- Uniqueness of `freeSVar` via `Pattern.recursion_principle`
(`AML-language-free-bound.tex:57-71`). -/
theorem freeSVar_unique (F : Pattern Sig → Set SVar)
    (hevar : ∀ x : EVar, F (Pattern.evar x) = ∅)
    (hsvar : ∀ X : SVar, F (Pattern.svar X) = {X})
    (hconst : ∀ σ : Sig, F (Pattern.const σ) = ∅)
    (happl : ∀ φ ψ : Pattern Sig, F (Pattern.appl φ ψ) = F φ ∪ F ψ)
    (himp : ∀ φ ψ : Pattern Sig, F (Pattern.imp φ ψ) = F φ ∪ F ψ)
    (hex : ∀ (x : EVar) (φ : Pattern Sig), F (Pattern.ex x φ) = F φ)
    (hmu : ∀ (X : SVar) (φ : Pattern Sig), F (Pattern.mu X φ) = F φ \ {X}) :
    F = freeSVar := by
  let g0 : { e : Expr Sig // IsAtomic e } → Set SVar := fun ⟨e, _⟩ =>
    match e with
    | [.svar X] => {X}
    | _ => ∅
  obtain ⟨_, _, huniq⟩ := Pattern.recursion_principle (Sig := Sig) (D := Set SVar) g0
    (fun s1 s2 _ _ => s1 ∪ s2) (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s _ _ => s) (fun s X _ => s \ {X})
  have hF := huniq F ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact hevar x
      · exact hsvar X
      · exact hconst σ,
    happl, himp, hex, hmu⟩
  have hS := huniq freeSVar ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact freeSVar_evar x
      · exact freeSVar_svar X
      · exact freeSVar_const σ,
    freeSVar_appl, freeSVar_imp, freeSVar_ex, freeSVar_mu⟩
  exact hF.trans hS.symm

/-- Uniqueness of `freeVars` via `Pattern.recursion_principle`
(`AML-language-free-bound.tex:57-71`). -/
theorem freeVars_unique (F : Pattern Sig → Set (EVar ⊕ SVar))
    (hevar : ∀ x : EVar, F (Pattern.evar x) = {Sum.inl x})
    (hsvar : ∀ X : SVar, F (Pattern.svar X) = {Sum.inr X})
    (hconst : ∀ σ : Sig, F (Pattern.const σ) = ∅)
    (happl : ∀ φ ψ : Pattern Sig, F (Pattern.appl φ ψ) = F φ ∪ F ψ)
    (himp : ∀ φ ψ : Pattern Sig, F (Pattern.imp φ ψ) = F φ ∪ F ψ)
    (hex : ∀ (x : EVar) (φ : Pattern Sig), F (Pattern.ex x φ) = F φ \ {Sum.inl x})
    (hmu : ∀ (X : SVar) (φ : Pattern Sig), F (Pattern.mu X φ) = F φ \ {Sum.inr X}) :
    F = freeVars := by
  let g0 : { e : Expr Sig // IsAtomic e } → Set (EVar ⊕ SVar) := fun ⟨e, _⟩ =>
    match e with
    | [.evar x] => {Sum.inl x}
    | [.svar X] => {Sum.inr X}
    | _ => ∅
  obtain ⟨_, _, huniq⟩ := Pattern.recursion_principle (Sig := Sig)
    (D := Set (EVar ⊕ SVar)) g0
    (fun s1 s2 _ _ => s1 ∪ s2) (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s x _ => s \ {Sum.inl x}) (fun s X _ => s \ {Sum.inr X})
  have hF := huniq F ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact hevar x
      · exact hsvar X
      · exact hconst σ,
    happl, himp, hex, hmu⟩
  have hV := huniq freeVars ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact freeVars_evar x
      · exact freeVars_svar X
      · exact freeVars_const σ,
    freeVars_appl, freeVars_imp, freeVars_ex, freeVars_mu⟩
  exact hF.trans hV.symm

private theorem occursBoundEVarAt_bin_iff {s : Sym Sig} (hs : s ≠ .ex) {ψ χ : Pattern Sig}
    (hhead : IsPattern (s :: (ψ.expr ++ χ.expr))) {x : EVar} {k : ℕ} :
    OccursBoundEVarAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ x k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursBoundEVarAt ψ x (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursBoundEVarAt χ x (k - 1 - ψ.expr.length)) := by
  let φ : Pattern Sig := ⟨s :: (ψ.expr ++ χ.expr), hhead⟩
  simp only [occursBoundEVarAt_iff_span]
  constructor
  · rintro ⟨hk, i, j, hik, hkj, hj, hex, hx, hpat⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hex
      exact hs hex
    have hk1 : 1 ≤ k := by omega
    have hidx : φ.expr[k]? = (ψ.expr ++ χ.expr)[k - 1]? := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩; rfl
    by_cases hkψ : k - 1 < ψ.expr.length
    · have hiψ : i - 1 < ψ.expr.length := by omega
      have hjen : j < (s :: (ψ.expr ++ χ.expr)).length := hj
      have hjlen : j ≤ ψ.expr.length + χ.expr.length := by simp at hjen; omega
      have hjle : j ≤ ψ.expr.length := by
        have h1 : i - 1 ≤ j - 1 := by omega
        have hj1 : j - 1 < (ψ.expr ++ χ.expr).length := by simp; omega
        change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
        rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
        simp only [List.length_singleton] at hpat
        have := subexpr_isPattern_no_cross hiψ h1 hj1 hpat
        omega
      refine Or.inl ⟨hk1, hkψ, ?_, i - 1, j - 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left hkψ] at hidx; exact hidx ▸ hk
      · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some .ex at hex
        rw [List.getElem?_append_left (by omega)] at hex
        exact hex
      · change (ψ.expr ++ χ.expr)[i]? = some (.evar x) at hx
        rw [List.getElem?_append_left (by omega)] at hx
        rw [show i - 1 + 1 = i by omega]
        exact hx
      · change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
        rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
        simp only [List.length_singleton] at hpat
        rw [Pattern.subexpr_take_left (by omega) (by omega)] at hpat
        exact hpat
    · by_cases hiψ : i - 1 < ψ.expr.length
      · exfalso
        have hjen : j < (s :: (ψ.expr ++ χ.expr)).length := hj
        have hjlen : j ≤ ψ.expr.length + χ.expr.length := by simp at hjen; omega
        have hjle : j ≤ ψ.expr.length := by
          have h1 : i - 1 ≤ j - 1 := by omega
          have hj1 : j - 1 < (ψ.expr ++ χ.expr).length := by simp; omega
          change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
          rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
          simp only [List.length_singleton] at hpat
          have := subexpr_isPattern_no_cross hiψ h1 hj1 hpat
          omega
        omega
      · refine Or.inr ⟨by omega, ?_, i - 1 - ψ.expr.length, j - 1 - ψ.expr.length,
            by omega, by omega, by simp at hj; omega, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right (by omega)] at hidx; exact hidx ▸ hk
        · have hi_ge : ψ.expr.length ≤ i - 1 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
          change (ψ.expr ++ χ.expr)[m]? = some .ex at hex
          have hm_ge : ψ.expr.length ≤ m := by omega
          rw [List.getElem?_append_right hm_ge] at hex
          simpa using hex
        · have hidx1 : i - ψ.expr.length = i - 1 - ψ.expr.length + 1 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
          change (ψ.expr ++ χ.expr)[m + 1]? = some (.evar x) at hx
          rw [List.getElem?_append_right (by omega)] at hx
          simpa [Nat.succ_sub_one, hidx1] using hx
        · change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
          rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
          simp only [List.length_singleton] at hpat
          rw [Pattern.subexpr_shift_add (by omega) (by omega)] at hpat
          exact hpat
  · rintro (⟨hk1, hkψ, hk, i, j, hik, hkj, hj, hex, hx, hpat⟩ |
        ⟨hkge, hk, i, j, hik, hkj, hj, hex, hx, hpat⟩)
    · refine ⟨?_, i + 1, j + 1, by omega, by omega, by simp; omega, ?_, ?_, ?_⟩
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some (.evar x)
        simp only [Nat.succ_sub_one] at hkψ hk
        rw [List.getElem?_append_left hkψ]
        exact hk
      · change (ψ.expr ++ χ.expr)[i]? = some .ex
        rw [List.getElem?_append_left (by omega : i < ψ.expr.length)]
        exact hex
      · change (ψ.expr ++ χ.expr)[i + 1]? = some (.evar x)
        rw [List.getElem?_append_left (by omega : i + 1 < ψ.expr.length)]
        exact hx
      · change IsPattern (Pattern.subexpr ((s :: ψ.expr) ++ χ.expr) (i + 1) (j + 1))
        rw [Pattern.subexpr_take_left (by omega) (by simp; omega)]
        change IsPattern (Pattern.subexpr ([s] ++ ψ.expr) (i + 1) (j + 1))
        rw [Pattern.subexpr_shift_add (by simp) (by omega)]
        simpa using hpat
    · refine ⟨?_, i + 1 + ψ.expr.length, j + 1 + ψ.expr.length,
          by omega, by omega, by simp; omega, ?_, ?_, ?_⟩
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some (.evar x)
        rw [List.getElem?_append_right (by omega)]
        simpa using hk
      · rw [Nat.add_right_comm]
        change (ψ.expr ++ χ.expr)[i + ψ.expr.length]? = some .ex
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
        exact hex
      · change (ψ.expr ++ χ.expr)[i + 1 + ψ.expr.length]? = some (.evar x)
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
        exact hx
      · change IsPattern (Pattern.subexpr ((s :: ψ.expr) ++ χ.expr)
            (i + 1 + ψ.expr.length) (j + 1 + ψ.expr.length))
        rw [Pattern.subexpr_shift_add (a := s :: ψ.expr) (by simp; omega) (by omega)]
        have h1 : i + 1 + ψ.expr.length - (s :: ψ.expr).length = i := by simp; omega
        have h2 : j + 1 + ψ.expr.length - (s :: ψ.expr).length = j := by simp; omega
        rw [h1, h2]; exact hpat

private theorem occursBoundSVarAt_bin_iff {s : Sym Sig} (hs : s ≠ .mu) {ψ χ : Pattern Sig}
    (hhead : IsPattern (s :: (ψ.expr ++ χ.expr))) {X : SVar} {k : ℕ} :
    OccursBoundSVarAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ X k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursBoundSVarAt ψ X (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursBoundSVarAt χ X (k - 1 - ψ.expr.length)) := by
  let φ : Pattern Sig := ⟨s :: (ψ.expr ++ χ.expr), hhead⟩
  simp only [occursBoundSVarAt_iff_span]
  constructor
  · rintro ⟨hk, i, j, hik, hkj, hj, hmu, hX, hpat⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmu
      exact hs hmu
    have hk1 : 1 ≤ k := by omega
    have hidx : φ.expr[k]? = (ψ.expr ++ χ.expr)[k - 1]? := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩; rfl
    by_cases hkψ : k - 1 < ψ.expr.length
    · have hiψ : i - 1 < ψ.expr.length := by omega
      have hjen : j < (s :: (ψ.expr ++ χ.expr)).length := hj
      have hjlen : j ≤ ψ.expr.length + χ.expr.length := by simp at hjen; omega
      have hjle : j ≤ ψ.expr.length := by
        have h1 : i - 1 ≤ j - 1 := by omega
        have hj1 : j - 1 < (ψ.expr ++ χ.expr).length := by simp; omega
        change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
        rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
        simp only [List.length_singleton] at hpat
        have := subexpr_isPattern_no_cross hiψ h1 hj1 hpat
        omega
      refine Or.inl ⟨hk1, hkψ, ?_, i - 1, j - 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left hkψ] at hidx; exact hidx ▸ hk
      · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some .mu at hmu
        rw [List.getElem?_append_left (by omega)] at hmu
        exact hmu
      · change (ψ.expr ++ χ.expr)[i]? = some (.svar X) at hX
        rw [List.getElem?_append_left (by omega)] at hX
        rw [show i - 1 + 1 = i by omega]
        exact hX
      · change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
        rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
        simp only [List.length_singleton] at hpat
        rw [Pattern.subexpr_take_left (by omega) (by omega)] at hpat
        exact hpat
    · by_cases hiψ : i - 1 < ψ.expr.length
      · exfalso
        have hjen : j < (s :: (ψ.expr ++ χ.expr)).length := hj
        have hjlen : j ≤ ψ.expr.length + χ.expr.length := by simp at hjen; omega
        have hjle : j ≤ ψ.expr.length := by
          have h1 : i - 1 ≤ j - 1 := by omega
          have hj1 : j - 1 < (ψ.expr ++ χ.expr).length := by simp; omega
          change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
          rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
          simp only [List.length_singleton] at hpat
          have := subexpr_isPattern_no_cross hiψ h1 hj1 hpat
          omega
        omega
      · refine Or.inr ⟨by omega, ?_, i - 1 - ψ.expr.length, j - 1 - ψ.expr.length,
            by omega, by omega, by simp at hj; omega, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right (by omega)] at hidx; exact hidx ▸ hk
        · have hi_ge : ψ.expr.length ≤ i - 1 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
          change (ψ.expr ++ χ.expr)[m]? = some .mu at hmu
          have hm_ge : ψ.expr.length ≤ m := by omega
          rw [List.getElem?_append_right hm_ge] at hmu
          simpa using hmu
        · have hidx1 : i - ψ.expr.length = i - 1 - ψ.expr.length + 1 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
          change (ψ.expr ++ χ.expr)[m + 1]? = some (.svar X) at hX
          rw [List.getElem?_append_right (by omega)] at hX
          simpa [Nat.succ_sub_one, hidx1] using hX
        · change IsPattern (Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j) at hpat
          rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
          simp only [List.length_singleton] at hpat
          rw [Pattern.subexpr_shift_add (by omega) (by omega)] at hpat
          exact hpat
  · rintro (⟨hk1, hkψ, hk, i, j, hik, hkj, hj, hmu, hX, hpat⟩ |
        ⟨hkge, hk, i, j, hik, hkj, hj, hmu, hX, hpat⟩)
    · refine ⟨?_, i + 1, j + 1, by omega, by omega, by simp; omega, ?_, ?_, ?_⟩
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some (.svar X)
        simp only [Nat.succ_sub_one] at hkψ hk
        rw [List.getElem?_append_left hkψ]
        exact hk
      · change (ψ.expr ++ χ.expr)[i]? = some .mu
        rw [List.getElem?_append_left (by omega : i < ψ.expr.length)]
        exact hmu
      · change (ψ.expr ++ χ.expr)[i + 1]? = some (.svar X)
        rw [List.getElem?_append_left (by omega : i + 1 < ψ.expr.length)]
        exact hX
      · change IsPattern (Pattern.subexpr ((s :: ψ.expr) ++ χ.expr) (i + 1) (j + 1))
        rw [Pattern.subexpr_take_left (by omega) (by simp; omega)]
        change IsPattern (Pattern.subexpr ([s] ++ ψ.expr) (i + 1) (j + 1))
        rw [Pattern.subexpr_shift_add (by simp) (by omega)]
        simpa using hpat
    · refine ⟨?_, i + 1 + ψ.expr.length, j + 1 + ψ.expr.length,
          by omega, by omega, by simp; omega, ?_, ?_, ?_⟩
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some (.svar X)
        rw [List.getElem?_append_right (by omega)]
        simpa using hk
      · rw [Nat.add_right_comm]
        change (ψ.expr ++ χ.expr)[i + ψ.expr.length]? = some .mu
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
        exact hmu
      · change (ψ.expr ++ χ.expr)[i + 1 + ψ.expr.length]? = some (.svar X)
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
        exact hX
      · change IsPattern (Pattern.subexpr ((s :: ψ.expr) ++ χ.expr)
            (i + 1 + ψ.expr.length) (j + 1 + ψ.expr.length))
        rw [Pattern.subexpr_shift_add (a := s :: ψ.expr) (by simp; omega) (by omega)]
        have h1 : i + 1 + ψ.expr.length - (s :: ψ.expr).length = i := by simp; omega
        have h2 : j + 1 + ψ.expr.length - (s :: ψ.expr).length = j := by simp; omega
        rw [h1, h2]; exact hpat

private theorem occursFreeEVarAt_bin_iff {s : Sym Sig} (hs : s ≠ .ex)
    (hs_ev : ∀ y, s ≠ .evar y) {ψ χ : Pattern Sig}
    (hhead : IsPattern (s :: (ψ.expr ++ χ.expr))) {x : EVar} {k : ℕ} :
    OccursFreeEVarAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ x k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeEVarAt ψ x (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursFreeEVarAt χ x (k - 1 - ψ.expr.length)) := by
  have hb := occursBoundEVarAt_bin_iff hs hhead (x := x) (k := k)
  cases k with
  | zero =>
    constructor
    · rintro ⟨hk, _⟩; simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact absurd hk (hs_ev x)
    · rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> omega
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    by_cases hm : m < ψ.expr.length
    · have hidx : (⟨s :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig).expr[m + 1]? = ψ.expr[m]? := by
        change (ψ.expr ++ χ.expr)[m]? = ψ.expr[m]?
        exact List.getElem?_append_left hm
      constructor
      · rintro ⟨hk, hnb⟩
        refine Or.inl ⟨hm1, hm, hidx ▸ hk, fun hbm => hnb (hb.mpr (Or.inl ⟨hm1, hm, hbm⟩))⟩
      · rintro (⟨_, _, hk, hnb⟩ | ⟨hge, _⟩)
        · refine ⟨hidx.symm ▸ hk, fun hbm => ?_⟩
          rcases hb.mp hbm with ⟨_, _, h⟩ | ⟨hge, _⟩
          · exact hnb h
          · omega
        · omega
    · have hge : 1 + ψ.expr.length ≤ m + 1 := by omega
      have hidx : (⟨s :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig).expr[m + 1]? =
          χ.expr[m - ψ.expr.length]? := by
        change (ψ.expr ++ χ.expr)[m]? = χ.expr[m - ψ.expr.length]?
        exact List.getElem?_append_right (by omega)
      constructor
      · rintro ⟨hk, hnb⟩
        refine Or.inr ⟨hge, hidx ▸ hk, fun hbm => hnb (hb.mpr (Or.inr ⟨hge, hbm⟩))⟩
      · rintro (⟨_, hlt, _⟩ | ⟨_, hk, hnb⟩)
        · omega
        · refine ⟨hidx.symm ▸ hk, fun hbm => ?_⟩
          rcases hb.mp hbm with ⟨_, hlt, _⟩ | ⟨_, h⟩
          · omega
          · exact hnb h

/-- Free-occurrence characterization of `Pattern.appl` for element variables. -/
theorem occursFreeEVarAt_appl_iff {ψ χ : Pattern Sig} {x : EVar} {k : ℕ} :
    OccursFreeEVarAt (Pattern.appl ψ χ) x k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeEVarAt ψ x (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursFreeEVarAt χ x (k - 1 - ψ.expr.length)) :=
  occursFreeEVarAt_bin_iff (by simp) (by intro y h; cases h) (Pattern.appl ψ χ).isPattern

/-- Free-occurrence characterization of `Pattern.imp` for element variables. -/
theorem occursFreeEVarAt_imp_iff {ψ χ : Pattern Sig} {x : EVar} {k : ℕ} :
    OccursFreeEVarAt (Pattern.imp ψ χ) x k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeEVarAt ψ x (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursFreeEVarAt χ x (k - 1 - ψ.expr.length)) :=
  occursFreeEVarAt_bin_iff (by simp) (by intro y h; cases h) (Pattern.imp ψ χ).isPattern

/-- Free-occurrence characterization of `Pattern.ex` for element variables. -/
theorem occursFreeEVarAt_ex_iff {y : EVar} {ψ : Pattern Sig} {x : EVar} {k : ℕ} :
    OccursFreeEVarAt (Pattern.ex y ψ) x k ↔
      x ≠ y ∧ 2 ≤ k ∧ OccursFreeEVarAt ψ x (k - 2) := by
  simp only [occursFreeEVarAt_iff, occursBoundEVarAt_iff_span]
  constructor
  · rintro ⟨hk, hnb⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hk1 : k ≠ 1 := by
      rintro rfl
      simp only [Pattern.ex_expr, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Sym.evar.injEq] at hk
      have hyx : y = x := hk
      subst hyx
      have hpos := (Pattern.unique_read_patterns (Pattern.ex y ψ)).1
      exact hnb ⟨by simp, 0, (Pattern.ex y ψ).expr.length - 1,
        by omega, by simp, by omega, rfl, rfl,
        by rw [Pattern.subexpr_full hpos]; exact (Pattern.ex y ψ).isPattern⟩
    have hk2 : 2 ≤ k := by omega
    have hxy : x ≠ y := by
      rintro rfl
      have hkl : k < (Pattern.ex x ψ).expr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hpos := (Pattern.unique_read_patterns (Pattern.ex x ψ)).1
      exact hnb ⟨hk, 0, (Pattern.ex x ψ).expr.length - 1, by omega,
        by omega, by omega, rfl, rfl,
        by rw [Pattern.subexpr_full hpos]; exact (Pattern.ex x ψ).isPattern⟩
    refine ⟨hxy, hk2, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simpa [Pattern.ex_expr] using hk
    · rintro ⟨hk', i, j, hik, hkj, hj, hex, hx, hpat⟩
      exact hnb ⟨hk, i + 2, j + 2, by omega, by omega, by simp; omega,
        by simpa [Pattern.ex_expr] using hex, by simpa [Pattern.ex_expr] using hx, by
        rw [Pattern.ex_expr]
        change IsPattern (Pattern.subexpr ([.ex, .evar y] ++ ψ.expr) (i + 2) (j + 2))
        rw [Pattern.subexpr_shift_add (by simp) (by omega)]
        simpa using hpat⟩
  · rintro ⟨hxy, hk2, hk, hnb⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨by simpa [Pattern.ex_expr] using hk, ?_⟩
    rintro ⟨_, i, j, hik, hkj, hj, hex, hx, hpat⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp only [Nat.zero_add, Pattern.ex_expr, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Sym.evar.injEq] at hx
      exact hxy hx.symm
    have hi1 : i ≠ 1 := by rintro rfl; simp [Pattern.ex_expr] at hex
    have hi2 : 2 ≤ i := by omega
    refine hnb ⟨by simpa using hk, i - 2, j - 2, by omega, by omega, by simp at hj; omega,
      ?_, ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; simpa [Pattern.ex_expr] using hex
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      simpa [Pattern.ex_expr, Nat.add_assoc] using hx
    · rw [Pattern.ex_expr] at hpat
      change IsPattern (Pattern.subexpr ([.ex, .evar y] ++ ψ.expr) i j) at hpat
      rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
      simpa using hpat

/-- Free-occurrence characterization of `Pattern.mu` for element variables. -/
theorem occursFreeEVarAt_mu_iff {Y : SVar} {ψ : Pattern Sig} {x : EVar} {k : ℕ} :
    OccursFreeEVarAt (Pattern.mu Y ψ) x k ↔ 2 ≤ k ∧ OccursFreeEVarAt ψ x (k - 2) := by
  simp only [occursFreeEVarAt_iff, occursBoundEVarAt_iff_span]
  constructor
  · rintro ⟨hk, hnb⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hk1 : k ≠ 1 := by rintro rfl; simp [Pattern.mu_expr] at hk
    have hk2 : 2 ≤ k := by omega
    refine ⟨hk2, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; simpa [Pattern.mu_expr] using hk
    · rintro ⟨hk', i, j, hik, hkj, hj, hex, hx, hpat⟩
      exact hnb ⟨hk, i + 2, j + 2, by omega, by omega, by simp; omega,
        by simpa [Pattern.mu_expr] using hex, by simpa [Pattern.mu_expr] using hx, by
        rw [Pattern.mu_expr]
        change IsPattern (Pattern.subexpr ([.mu, .svar Y] ++ ψ.expr) (i + 2) (j + 2))
        rw [Pattern.subexpr_shift_add (by simp) (by omega)]
        simpa using hpat⟩
  · rintro ⟨hk2, hk, hnb⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨by simpa [Pattern.mu_expr] using hk, ?_⟩
    rintro ⟨_, i, j, hik, hkj, hj, hex, hx, hpat⟩
    have hi0 : i ≠ 0 := by rintro rfl; simp [Pattern.mu_expr] at hex
    have hi1 : i ≠ 1 := by rintro rfl; simp [Pattern.mu_expr] at hex
    have hi2 : 2 ≤ i := by omega
    refine hnb ⟨by simpa using hk, i - 2, j - 2, by omega, by omega, by simp at hj; omega,
      ?_, ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; simpa [Pattern.mu_expr] using hex
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      simpa [Pattern.mu_expr, Nat.add_assoc] using hx
    · rw [Pattern.mu_expr] at hpat
      change IsPattern (Pattern.subexpr ([.mu, .svar Y] ++ ψ.expr) i j) at hpat
      rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
      simpa using hpat

private theorem occursFreeSVarAt_bin_iff {s : Sym Sig} (hs : s ≠ .mu)
    (hs_sv : ∀ Y, s ≠ .svar Y) {ψ χ : Pattern Sig}
    (hhead : IsPattern (s :: (ψ.expr ++ χ.expr))) {X : SVar} {k : ℕ} :
    OccursFreeSVarAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ X k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeSVarAt ψ X (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursFreeSVarAt χ X (k - 1 - ψ.expr.length)) := by
  have hb := occursBoundSVarAt_bin_iff hs hhead (X := X) (k := k)
  cases k with
  | zero =>
    constructor
    · rintro ⟨hk, _⟩; simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact absurd hk (hs_sv X)
    · rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> omega
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    by_cases hm : m < ψ.expr.length
    · have hidx : (⟨s :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig).expr[m + 1]? = ψ.expr[m]? := by
        change (ψ.expr ++ χ.expr)[m]? = ψ.expr[m]?
        exact List.getElem?_append_left hm
      constructor
      · rintro ⟨hk, hnb⟩
        refine Or.inl ⟨hm1, hm, hidx ▸ hk, fun hbm => hnb (hb.mpr (Or.inl ⟨hm1, hm, hbm⟩))⟩
      · rintro (⟨_, _, hk, hnb⟩ | ⟨hge, _⟩)
        · refine ⟨hidx.symm ▸ hk, fun hbm => ?_⟩
          rcases hb.mp hbm with ⟨_, _, h⟩ | ⟨hge, _⟩
          · exact hnb h
          · omega
        · omega
    · have hge : 1 + ψ.expr.length ≤ m + 1 := by omega
      have hidx : (⟨s :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig).expr[m + 1]? =
          χ.expr[m - ψ.expr.length]? := by
        change (ψ.expr ++ χ.expr)[m]? = χ.expr[m - ψ.expr.length]?
        exact List.getElem?_append_right (by omega)
      constructor
      · rintro ⟨hk, hnb⟩
        refine Or.inr ⟨hge, hidx ▸ hk, fun hbm => hnb (hb.mpr (Or.inr ⟨hge, hbm⟩))⟩
      · rintro (⟨_, hlt, _⟩ | ⟨_, hk, hnb⟩)
        · omega
        · refine ⟨hidx.symm ▸ hk, fun hbm => ?_⟩
          rcases hb.mp hbm with ⟨_, hlt, _⟩ | ⟨_, h⟩
          · omega
          · exact hnb h

/-- Free-occurrence characterization of `Pattern.appl` for set variables. -/
theorem occursFreeSVarAt_appl_iff {ψ χ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursFreeSVarAt (Pattern.appl ψ χ) X k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeSVarAt ψ X (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursFreeSVarAt χ X (k - 1 - ψ.expr.length)) :=
  occursFreeSVarAt_bin_iff (by simp) (by intro Y h; cases h) (Pattern.appl ψ χ).isPattern

/-- Free-occurrence characterization of `Pattern.imp` for set variables. -/
theorem occursFreeSVarAt_imp_iff {ψ χ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursFreeSVarAt (Pattern.imp ψ χ) X k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeSVarAt ψ X (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursFreeSVarAt χ X (k - 1 - ψ.expr.length)) :=
  occursFreeSVarAt_bin_iff (by simp) (by intro Y h; cases h) (Pattern.imp ψ χ).isPattern

/-- Free-occurrence characterization of `Pattern.ex` for set variables. -/
theorem occursFreeSVarAt_ex_iff {y : EVar} {ψ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursFreeSVarAt (Pattern.ex y ψ) X k ↔ 2 ≤ k ∧ OccursFreeSVarAt ψ X (k - 2) := by
  simp only [occursFreeSVarAt_iff, occursBoundSVarAt_iff_span]
  constructor
  · rintro ⟨hk, hnb⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hk1 : k ≠ 1 := by rintro rfl; simp [Pattern.ex_expr] at hk
    have hk2 : 2 ≤ k := by omega
    refine ⟨hk2, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; simpa [Pattern.ex_expr] using hk
    · rintro ⟨hk', i, j, hik, hkj, hj, hmu, hX, hpat⟩
      exact hnb ⟨hk, i + 2, j + 2, by omega, by omega, by simp; omega,
        by simpa [Pattern.ex_expr] using hmu, by simpa [Pattern.ex_expr] using hX, by
        rw [Pattern.ex_expr]
        change IsPattern (Pattern.subexpr ([.ex, .evar y] ++ ψ.expr) (i + 2) (j + 2))
        rw [Pattern.subexpr_shift_add (by simp) (by omega)]
        simpa using hpat⟩
  · rintro ⟨hk2, hk, hnb⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨by simpa [Pattern.ex_expr] using hk, ?_⟩
    rintro ⟨_, i, j, hik, hkj, hj, hmu, hX, hpat⟩
    have hi0 : i ≠ 0 := by rintro rfl; simp [Pattern.ex_expr] at hmu
    have hi1 : i ≠ 1 := by rintro rfl; simp [Pattern.ex_expr] at hmu
    have hi2 : 2 ≤ i := by omega
    refine hnb ⟨by simpa using hk, i - 2, j - 2, by omega, by omega, by simp at hj; omega,
      ?_, ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; simpa [Pattern.ex_expr] using hmu
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      simpa [Pattern.ex_expr, Nat.add_assoc] using hX
    · rw [Pattern.ex_expr] at hpat
      change IsPattern (Pattern.subexpr ([.ex, .evar y] ++ ψ.expr) i j) at hpat
      rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
      simpa using hpat

/-- Free-occurrence characterization of `Pattern.mu` for set variables. -/
theorem occursFreeSVarAt_mu_iff {Y : SVar} {ψ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursFreeSVarAt (Pattern.mu Y ψ) X k ↔
      X ≠ Y ∧ 2 ≤ k ∧ OccursFreeSVarAt ψ X (k - 2) := by
  simp only [occursFreeSVarAt_iff, occursBoundSVarAt_iff_span]
  constructor
  · rintro ⟨hk, hnb⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hk1 : k ≠ 1 := by
      rintro rfl
      simp only [Pattern.mu_expr, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Sym.svar.injEq] at hk
      have hYX : Y = X := hk
      subst hYX
      have hpos := (Pattern.unique_read_patterns (Pattern.mu Y ψ)).1
      exact hnb ⟨by simp, 0, (Pattern.mu Y ψ).expr.length - 1,
        by omega, by simp, by omega, rfl, rfl,
        by rw [Pattern.subexpr_full hpos]; exact (Pattern.mu Y ψ).isPattern⟩
    have hk2 : 2 ≤ k := by omega
    have hXY : X ≠ Y := by
      rintro rfl
      have hkl : k < (Pattern.mu X ψ).expr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hpos := (Pattern.unique_read_patterns (Pattern.mu X ψ)).1
      exact hnb ⟨hk, 0, (Pattern.mu X ψ).expr.length - 1, by omega,
        by omega, by omega, rfl, rfl,
        by rw [Pattern.subexpr_full hpos]; exact (Pattern.mu X ψ).isPattern⟩
    refine ⟨hXY, hk2, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simpa [Pattern.mu_expr] using hk
    · rintro ⟨hk', i, j, hik, hkj, hj, hmu, hX, hpat⟩
      exact hnb ⟨hk, i + 2, j + 2, by omega, by omega, by simp; omega,
        by simpa [Pattern.mu_expr] using hmu, by simpa [Pattern.mu_expr] using hX, by
        rw [Pattern.mu_expr]
        change IsPattern (Pattern.subexpr ([.mu, .svar Y] ++ ψ.expr) (i + 2) (j + 2))
        rw [Pattern.subexpr_shift_add (by simp) (by omega)]
        simpa using hpat⟩
  · rintro ⟨hXY, hk2, hk, hnb⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨by simpa [Pattern.mu_expr] using hk, ?_⟩
    rintro ⟨_, i, j, hik, hkj, hj, hmu, hX, hpat⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp only [Nat.zero_add, Pattern.mu_expr, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Sym.svar.injEq] at hX
      exact hXY hX.symm
    have hi1 : i ≠ 1 := by rintro rfl; simp [Pattern.mu_expr] at hmu
    have hi2 : 2 ≤ i := by omega
    refine hnb ⟨by simpa using hk, i - 2, j - 2, by omega, by omega, by simp at hj; omega,
      ?_, ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; simpa [Pattern.mu_expr] using hmu
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      simpa [Pattern.mu_expr, Nat.add_assoc] using hX
    · rw [Pattern.mu_expr] at hpat
      change IsPattern (Pattern.subexpr ([.mu, .svar Y] ++ ψ.expr) i j) at hpat
      rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hpat
      simpa using hpat

/-- Equivalence between positional `IsFreeEVar` and recursive `freeEVar`. -/
theorem isFreeEVar_iff_mem_freeEVar {φ : Pattern Sig} {x : EVar} :
    IsFreeEVar φ x ↔ x ∈ freeEVar φ := by
  induction φ using Pattern.ind with
  | hevar y =>
    simp only [IsFreeEVar, freeEVar_evar, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, _⟩
      cases k with
      | zero => simp at hk; exact hk.symm
      | succ m => simp at hk
    · rintro rfl
      refine ⟨0, ?_, ?_⟩
      · simp
      · rintro ⟨_, i, j, hik, _⟩; omega
  | hsvar Y =>
    simp only [IsFreeEVar, freeEVar_svar, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, _⟩; cases k <;> simp at hk
  | hconst σ =>
    simp only [IsFreeEVar, freeEVar_const, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, _⟩; cases k <;> simp at hk
  | happl ψ χ ih1 ih2 =>
    simp only [IsFreeEVar, freeEVar_appl, Set.mem_union, occursFreeEVarAt_appl_iff]
    constructor
    · rintro ⟨k, (⟨_, _, hk⟩ | ⟨_, hk⟩)⟩
      · exact Or.inl (ih1.mp ⟨k - 1, hk⟩)
      · exact Or.inr (ih2.mp ⟨k - 1 - ψ.expr.length, hk⟩)
    · rintro (h1 | h2)
      · obtain ⟨k, hfree⟩ := ih1.mpr h1
        have hkl := (List.getElem?_eq_some_iff.mp hfree.1).1
        exact ⟨k + 1, Or.inl ⟨by omega, by omega, by simpa using hfree⟩⟩
      · obtain ⟨k, hfree⟩ := ih2.mpr h2
        refine ⟨k + 1 + ψ.expr.length, Or.inr ⟨by omega, ?_⟩⟩
        have hsub : k + 1 + ψ.expr.length - 1 - ψ.expr.length = k := by omega
        simpa [hsub] using hfree
  | himp ψ χ ih1 ih2 =>
    simp only [IsFreeEVar, freeEVar_imp, Set.mem_union, occursFreeEVarAt_imp_iff]
    constructor
    · rintro ⟨k, (⟨_, _, hk⟩ | ⟨_, hk⟩)⟩
      · exact Or.inl (ih1.mp ⟨k - 1, hk⟩)
      · exact Or.inr (ih2.mp ⟨k - 1 - ψ.expr.length, hk⟩)
    · rintro (h1 | h2)
      · obtain ⟨k, hfree⟩ := ih1.mpr h1
        have hkl := (List.getElem?_eq_some_iff.mp hfree.1).1
        exact ⟨k + 1, Or.inl ⟨by omega, by omega, by simpa using hfree⟩⟩
      · obtain ⟨k, hfree⟩ := ih2.mpr h2
        refine ⟨k + 1 + ψ.expr.length, Or.inr ⟨by omega, ?_⟩⟩
        have hsub : k + 1 + ψ.expr.length - 1 - ψ.expr.length = k := by omega
        simpa [hsub] using hfree
  | hex y ψ ih =>
    simp only [IsFreeEVar, freeEVar_ex, Set.mem_sdiff, Set.mem_singleton_iff,
      occursFreeEVarAt_ex_iff]
    constructor
    · rintro ⟨k, hxy, hk2, hfree⟩
      exact ⟨ih.mp ⟨k - 2, hfree⟩, hxy⟩
    · rintro ⟨hmem, hxy⟩
      obtain ⟨k, hk⟩ := ih.mpr hmem
      exact ⟨k + 2, hxy, by omega, by simpa using hk⟩
  | hmu Y ψ ih =>
    simp only [IsFreeEVar, freeEVar_mu, occursFreeEVarAt_mu_iff]
    constructor
    · rintro ⟨k, hk2, hfree⟩
      exact ih.mp ⟨k - 2, hfree⟩
    · intro hmem
      obtain ⟨k, hk⟩ := ih.mpr hmem
      exact ⟨k + 2, by omega, by simpa using hk⟩

/-- Equivalence between positional `IsFreeSVar` and recursive `freeSVar`. -/
theorem isFreeSVar_iff_mem_freeSVar {φ : Pattern Sig} {X : SVar} :
    IsFreeSVar φ X ↔ X ∈ freeSVar φ := by
  induction φ using Pattern.ind with
  | hevar y =>
    simp only [IsFreeSVar, freeSVar_evar, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, _⟩; cases k <;> simp at hk
  | hsvar Y =>
    simp only [IsFreeSVar, freeSVar_svar, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, _⟩
      cases k with
      | zero => simp at hk; exact hk.symm
      | succ m => simp at hk
    · rintro rfl
      refine ⟨0, ?_, ?_⟩
      · simp
      · rintro ⟨_, i, j, hik, _⟩; omega
  | hconst σ =>
    simp only [IsFreeSVar, freeSVar_const, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, _⟩; cases k <;> simp at hk
  | happl ψ χ ih1 ih2 =>
    simp only [IsFreeSVar, freeSVar_appl, Set.mem_union, occursFreeSVarAt_appl_iff]
    constructor
    · rintro ⟨k, (⟨_, _, hk⟩ | ⟨_, hk⟩)⟩
      · exact Or.inl (ih1.mp ⟨k - 1, hk⟩)
      · exact Or.inr (ih2.mp ⟨k - 1 - ψ.expr.length, hk⟩)
    · rintro (h1 | h2)
      · obtain ⟨k, hfree⟩ := ih1.mpr h1
        have hkl := (List.getElem?_eq_some_iff.mp hfree.1).1
        exact ⟨k + 1, Or.inl ⟨by omega, by omega, by simpa using hfree⟩⟩
      · obtain ⟨k, hfree⟩ := ih2.mpr h2
        refine ⟨k + 1 + ψ.expr.length, Or.inr ⟨by omega, ?_⟩⟩
        have hsub : k + 1 + ψ.expr.length - 1 - ψ.expr.length = k := by omega
        simpa [hsub] using hfree
  | himp ψ χ ih1 ih2 =>
    simp only [IsFreeSVar, freeSVar_imp, Set.mem_union, occursFreeSVarAt_imp_iff]
    constructor
    · rintro ⟨k, (⟨_, _, hk⟩ | ⟨_, hk⟩)⟩
      · exact Or.inl (ih1.mp ⟨k - 1, hk⟩)
      · exact Or.inr (ih2.mp ⟨k - 1 - ψ.expr.length, hk⟩)
    · rintro (h1 | h2)
      · obtain ⟨k, hfree⟩ := ih1.mpr h1
        have hkl := (List.getElem?_eq_some_iff.mp hfree.1).1
        exact ⟨k + 1, Or.inl ⟨by omega, by omega, by simpa using hfree⟩⟩
      · obtain ⟨k, hfree⟩ := ih2.mpr h2
        refine ⟨k + 1 + ψ.expr.length, Or.inr ⟨by omega, ?_⟩⟩
        have hsub : k + 1 + ψ.expr.length - 1 - ψ.expr.length = k := by omega
        simpa [hsub] using hfree
  | hex y ψ ih =>
    simp only [IsFreeSVar, freeSVar_ex, occursFreeSVarAt_ex_iff]
    constructor
    · rintro ⟨k, hk2, hfree⟩
      exact ih.mp ⟨k - 2, hfree⟩
    · intro hmem
      obtain ⟨k, hk⟩ := ih.mpr hmem
      exact ⟨k + 2, by omega, by simpa using hk⟩
  | hmu Y ψ ih =>
    simp only [IsFreeSVar, freeSVar_mu, Set.mem_sdiff, Set.mem_singleton_iff,
      occursFreeSVarAt_mu_iff]
    constructor
    · rintro ⟨k, hXY, hk2, hfree⟩
      exact ⟨ih.mp ⟨k - 2, hfree⟩, hXY⟩
    · rintro ⟨hmem, hXY⟩
      obtain ⟨k, hk⟩ := ih.mpr hmem
      exact ⟨k + 2, hXY, by omega, by simpa using hk⟩

theorem occursFreeEVarAt_mem_freeEVar {φ : Pattern Sig} {x : EVar} {k : ℕ}
    (h : OccursFreeEVarAt φ x k) : x ∈ freeEVar φ :=
  isFreeEVar_iff_mem_freeEVar.mp ⟨k, h⟩

theorem occursFreeSVarAt_mem_freeSVar {φ : Pattern Sig} {X : SVar} {k : ℕ}
    (h : OccursFreeSVarAt φ X k) : X ∈ freeSVar φ :=
  isFreeSVar_iff_mem_freeSVar.mp ⟨k, h⟩

theorem isBoundEVar_subset_occEVar {φ : Pattern Sig} {x : EVar} (h : IsBoundEVar φ x) :
    x ∈ occEVar φ := by
  obtain ⟨k, hk, _⟩ := h
  exact occEVar_iff_mem_expr.mpr (List.mem_of_getElem? hk)

theorem isFreeEVar_subset_occEVar {φ : Pattern Sig} {x : EVar} (h : IsFreeEVar φ x) :
    x ∈ occEVar φ := by
  obtain ⟨k, hk, _⟩ := h
  exact occEVar_iff_mem_expr.mpr (List.mem_of_getElem? hk)

theorem isBoundSVar_subset_occSVar {φ : Pattern Sig} {X : SVar} (h : IsBoundSVar φ X) :
    X ∈ occSVar φ := by
  obtain ⟨k, hk, _⟩ := h
  exact occSVar_iff_mem_expr.mpr (List.mem_of_getElem? hk)

theorem isFreeSVar_subset_occSVar {φ : Pattern Sig} {X : SVar} (h : IsFreeSVar φ X) :
    X ∈ occSVar φ := by
  obtain ⟨k, hk, _⟩ := h
  exact occSVar_iff_mem_expr.mpr (List.mem_of_getElem? hk)

end FreeAndBoundVariables

end Papers.arxiv_2506_10088
