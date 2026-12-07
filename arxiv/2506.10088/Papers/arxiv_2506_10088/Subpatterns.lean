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
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2506_10088.Language

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Insert

/-!
# Occurring Variables and Subpatterns in AML

This module formalizes occurring variable sets and subpatterns from Section 2 and Section 2.3 of
Laurenţiu Leuştean, *Notes on applicative matching logic* (`arXiv:2506.10088v3`):

- **Occurring variables (`occEVar`, `occSVar`)**: sets $EVar(\varphi)$ and $SVar(\varphi)$ of
  element and set variables occurring in $\varphi$, shown finite and characterized by membership
  in the Polish expression `φ.expr`.
- **Subpatterns (`subpatterns`, `IsSubpattern`, `OccursSubpatAt`)**: the set
  $\mathrm{SubPattern}(\varphi)$ defined recursively via `Pattern.fold`, linked to
  subexpression occurrences (`mem_subpatterns_iff_occursSubpatAt`), plus the boundary theorem
  `subexpr_isPattern_no_cross` showing pattern spans cannot cross out of a subpattern.

## Source correspondence

- `AML-language.tex:58-60`: `occEVar`, `occSVar`.
- `AML-language-subpatterns.tex`: `subpatterns`, `IsSubpattern`,
  `OccursSubpatAt`, `mem_subpatterns_iff_occursSubpatAt`,
  `subpattern_literal_ex_binder_slot_erratum`, `subpattern_literal_mu_binder_slot_erratum`.

## Formalization Notes

- In `AML-language-subpatterns.tex:5`, a subpattern of $\varphi$ is literally defined as a pattern
  $\psi$ that occurs in $\varphi$, which by `appendix-set-theory.tex:34-35` means an
  $(i, j)$-subexpression of $\varphi$. Literally applied to $\exists v_0.\,v_1$ and $\mu V_0.\,v_1$,
  this includes the binder-variable slot at index $1$ as a $(1, 1)$-subexpression, contrary to
  `AML-language-subpatterns.tex:20-21`, where
  $\mathrm{SubPattern}(\exists x\varphi) = \mathrm{SubPattern}(\varphi) \cup \{\exists x\varphi\}$
  and $\mathrm{SubPattern}(\mu X\varphi) = \mathrm{SubPattern}(\varphi) \cup \{\mu X\varphi\}$.
  Hence `OccursSubpatAt` excludes binder variable slots via
  `(0 < i → φ.expr[i - 1]? ≠ some .ex ∧ φ.expr[i - 1]? ≠ some .mu)` to match `subpatterns`, and
  `subpattern_literal_ex_binder_slot_erratum` / `subpattern_literal_mu_binder_slot_erratum` refute
  the unguarded literal expression-occurrence reading.
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section OccurringVariables

variable {Sig : Type u}

/-- Set $EVar(\varphi)$ of element variables occurring in pattern $\varphi$. -/
def occEVar (φ : Pattern Sig) : Set EVar :=
  Pattern.fold
    (fun x => ({x} : Set EVar))
    (fun _ => ∅)
    (fun _ => ∅)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s x _ => insert x s)
    (fun s _ _ => s)
    φ

/-- Definitional unfolding of `occEVar`. -/
theorem occEVar_def (φ : Pattern Sig) :
    occEVar φ =
      Pattern.fold (fun x => ({x} : Set EVar)) (fun _ => ∅) (fun _ => ∅)
        (fun s1 s2 _ _ => s1 ∪ s2) (fun s1 s2 _ _ => s1 ∪ s2)
        (fun s x _ => insert x s) (fun s _ _ => s) φ := by
  rw [occEVar]

@[simp] theorem occEVar_evar (x : EVar) : occEVar (Pattern.evar x : Pattern Sig) = {x} := by
  simp [occEVar]

@[simp] theorem occEVar_svar (X : SVar) : occEVar (Pattern.svar X : Pattern Sig) = ∅ := by
  simp [occEVar]

@[simp] theorem occEVar_const (σ : Sig) : occEVar (Pattern.const σ : Pattern Sig) = ∅ := by
  simp [occEVar]

@[simp] theorem occEVar_appl (φ ψ : Pattern Sig) :
    occEVar (Pattern.appl φ ψ) = occEVar φ ∪ occEVar ψ := by
  simp [occEVar]

@[simp] theorem occEVar_imp (φ ψ : Pattern Sig) :
    occEVar (Pattern.imp φ ψ) = occEVar φ ∪ occEVar ψ := by
  simp [occEVar]

@[simp] theorem occEVar_ex (x : EVar) (φ : Pattern Sig) :
    occEVar (Pattern.ex x φ) = insert x (occEVar φ) := by
  simp [occEVar]

@[simp] theorem occEVar_mu (X : SVar) (φ : Pattern Sig) :
    occEVar (Pattern.mu X φ) = occEVar φ := by
  simp [occEVar]

/-- Membership in `occEVar φ` coincides with occurring in the expression `φ.expr`. -/
theorem occEVar_iff_mem_expr {φ : Pattern Sig} {x : EVar} :
    x ∈ occEVar φ ↔ Sym.evar x ∈ φ.expr := by
  induction φ using Pattern.ind with
  | hevar y => simp
  | hsvar Y => simp
  | hconst σ => simp
  | happl ψ χ ih1 ih2 => simp [ih1, ih2]
  | himp ψ χ ih1 ih2 => simp [ih1, ih2]
  | hex y ψ ih => simp [ih]
  | hmu X ψ ih => simp [ih]

/-- Finiteness of `occEVar φ`. -/
theorem occEVar_finite (φ : Pattern Sig) : (occEVar φ).Finite := by
  induction φ using Pattern.ind with
  | hevar x => simp
  | hsvar X => simp
  | hconst σ => simp
  | happl ψ χ ih1 ih2 => simpa using ih1.union ih2
  | himp ψ χ ih1 ih2 => simpa using ih1.union ih2
  | hex x ψ ih => simpa using ih.insert x
  | hmu X ψ ih => simpa using ih

/-- Set $SVar(\varphi)$ of set variables occurring in pattern $\varphi$. -/
def occSVar (φ : Pattern Sig) : Set SVar :=
  Pattern.fold
    (fun _ => ∅)
    (fun X => ({X} : Set SVar))
    (fun _ => ∅)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s1 s2 _ _ => s1 ∪ s2)
    (fun s _ _ => s)
    (fun s X _ => insert X s)
    φ

/-- Definitional unfolding of `occSVar`. -/
theorem occSVar_def (φ : Pattern Sig) :
    occSVar φ =
      Pattern.fold (fun _ => ∅) (fun X => ({X} : Set SVar)) (fun _ => ∅)
        (fun s1 s2 _ _ => s1 ∪ s2) (fun s1 s2 _ _ => s1 ∪ s2)
        (fun s _ _ => s) (fun s X _ => insert X s) φ := by
  rw [occSVar]

@[simp] theorem occSVar_evar (x : EVar) : occSVar (Pattern.evar x : Pattern Sig) = ∅ := by
  simp [occSVar]

@[simp] theorem occSVar_svar (X : SVar) : occSVar (Pattern.svar X : Pattern Sig) = {X} := by
  simp [occSVar]

@[simp] theorem occSVar_const (σ : Sig) : occSVar (Pattern.const σ : Pattern Sig) = ∅ := by
  simp [occSVar]

@[simp] theorem occSVar_appl (φ ψ : Pattern Sig) :
    occSVar (Pattern.appl φ ψ) = occSVar φ ∪ occSVar ψ := by
  simp [occSVar]

@[simp] theorem occSVar_imp (φ ψ : Pattern Sig) :
    occSVar (Pattern.imp φ ψ) = occSVar φ ∪ occSVar ψ := by
  simp [occSVar]

@[simp] theorem occSVar_ex (x : EVar) (φ : Pattern Sig) :
    occSVar (Pattern.ex x φ) = occSVar φ := by
  simp [occSVar]

@[simp] theorem occSVar_mu (X : SVar) (φ : Pattern Sig) :
    occSVar (Pattern.mu X φ) = insert X (occSVar φ) := by
  simp [occSVar]

/-- Membership in `occSVar φ` coincides with occurring in the expression `φ.expr`. -/
theorem occSVar_iff_mem_expr {φ : Pattern Sig} {X : SVar} :
    X ∈ occSVar φ ↔ Sym.svar X ∈ φ.expr := by
  induction φ using Pattern.ind with
  | hevar y => simp
  | hsvar Y => simp
  | hconst σ => simp
  | happl ψ χ ih1 ih2 => simp [ih1, ih2]
  | himp ψ χ ih1 ih2 => simp [ih1, ih2]
  | hex y ψ ih => simp [ih]
  | hmu Y ψ ih => simp [ih]

/-- Finiteness of `occSVar φ`. -/
theorem occSVar_finite (φ : Pattern Sig) : (occSVar φ).Finite := by
  induction φ using Pattern.ind with
  | hevar x => simp
  | hsvar X => simp
  | hconst σ => simp
  | happl ψ χ ih1 ih2 => simpa using ih1.union ih2
  | himp ψ χ ih1 ih2 => simpa using ih1.union ih2
  | hex x ψ ih => simpa using ih
  | hmu X ψ ih => simpa using ih.insert X

end OccurringVariables

section Subpatterns

variable {Sig : Type u}

/-- Set $\mathrm{SubPattern}(\varphi)$ of subpatterns of $\varphi$
(`AML-language-subpatterns.tex`). -/
def subpatterns (φ : Pattern Sig) : Set (Pattern Sig) :=
  Pattern.fold
    (fun x => ({Pattern.evar x} : Set (Pattern Sig)))
    (fun X => {Pattern.svar X})
    (fun σ => {Pattern.const σ})
    (fun s1 s2 ψ χ => s1 ∪ s2 ∪ {Pattern.appl ψ χ})
    (fun s1 s2 ψ χ => s1 ∪ s2 ∪ {Pattern.imp ψ χ})
    (fun s x ψ => s ∪ {Pattern.ex x ψ})
    (fun s X ψ => s ∪ {Pattern.mu X ψ})
    φ

/-- Definitional unfolding of `subpatterns`. -/
theorem subpatterns_def (φ : Pattern Sig) :
    subpatterns φ =
      Pattern.fold (fun x => ({Pattern.evar x} : Set (Pattern Sig)))
        (fun X => {Pattern.svar X}) (fun σ => {Pattern.const σ})
        (fun s1 s2 ψ χ => s1 ∪ s2 ∪ {Pattern.appl ψ χ})
        (fun s1 s2 ψ χ => s1 ∪ s2 ∪ {Pattern.imp ψ χ})
        (fun s x ψ => s ∪ {Pattern.ex x ψ}) (fun s X ψ => s ∪ {Pattern.mu X ψ}) φ := by
  rw [subpatterns]

@[simp] theorem subpatterns_evar (x : EVar) :
    subpatterns (Pattern.evar x : Pattern Sig) = {Pattern.evar x} := by
  simp [subpatterns]

@[simp] theorem subpatterns_svar (X : SVar) :
    subpatterns (Pattern.svar X : Pattern Sig) = {Pattern.svar X} := by
  simp [subpatterns]

@[simp] theorem subpatterns_const (σ : Sig) :
    subpatterns (Pattern.const σ : Pattern Sig) = {Pattern.const σ} := by
  simp [subpatterns]

@[simp] theorem subpatterns_appl (φ ψ : Pattern Sig) :
    subpatterns (Pattern.appl φ ψ) =
      subpatterns φ ∪ subpatterns ψ ∪ {Pattern.appl φ ψ} := by
  simp [subpatterns]

@[simp] theorem subpatterns_imp (φ ψ : Pattern Sig) :
    subpatterns (Pattern.imp φ ψ) =
      subpatterns φ ∪ subpatterns ψ ∪ {Pattern.imp φ ψ} := by
  simp [subpatterns]

@[simp] theorem subpatterns_ex (x : EVar) (φ : Pattern Sig) :
    subpatterns (Pattern.ex x φ) = subpatterns φ ∪ {Pattern.ex x φ} := by
  simp [subpatterns]

@[simp] theorem subpatterns_mu (X : SVar) (φ : Pattern Sig) :
    subpatterns (Pattern.mu X φ) = subpatterns φ ∪ {Pattern.mu X φ} := by
  simp [subpatterns]

/-- Uniqueness of `subpatterns` via `Pattern.recursion_principle`
(`AML-language-subpatterns.tex:24-43`). -/
public theorem subpatterns_unique (F : Pattern Sig → Set (Pattern Sig))
    (hevar : ∀ x : EVar, F (Pattern.evar x) = {Pattern.evar x})
    (hsvar : ∀ X : SVar, F (Pattern.svar X) = {Pattern.svar X})
    (hconst : ∀ σ : Sig, F (Pattern.const σ) = {Pattern.const σ})
    (happl : ∀ φ ψ : Pattern Sig, F (Pattern.appl φ ψ) = F φ ∪ F ψ ∪ {Pattern.appl φ ψ})
    (himp : ∀ φ ψ : Pattern Sig, F (Pattern.imp φ ψ) = F φ ∪ F ψ ∪ {Pattern.imp φ ψ})
    (hex : ∀ (x : EVar) (φ : Pattern Sig), F (Pattern.ex x φ) = F φ ∪ {Pattern.ex x φ})
    (hmu : ∀ (X : SVar) (φ : Pattern Sig), F (Pattern.mu X φ) = F φ ∪ {Pattern.mu X φ}) :
    F = subpatterns := by
  let g0 : { e : Expr Sig // IsAtomic e } → Set (Pattern Sig) :=
    fun ⟨e, he⟩ => {⟨e, IsPattern.of_atomic he⟩}
  obtain ⟨_, _, huniq⟩ := Pattern.recursion_principle (Sig := Sig)
    (D := Set (Pattern Sig)) g0
    (fun s1 s2 φ ψ => s1 ∪ s2 ∪ {Pattern.appl φ ψ})
    (fun s1 s2 φ ψ => s1 ∪ s2 ∪ {Pattern.imp φ ψ})
    (fun s x φ => s ∪ {Pattern.ex x φ})
    (fun s X φ => s ∪ {Pattern.mu X φ})
  have hF := huniq F ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact hevar x
      · exact hsvar X
      · exact hconst σ,
    happl, himp, hex, hmu⟩
  have hS := huniq subpatterns ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
      · exact subpatterns_evar x
      · exact subpatterns_svar X
      · exact subpatterns_const σ,
    subpatterns_appl, subpatterns_imp, subpatterns_ex, subpatterns_mu⟩
  exact hF.trans hS.symm

/-- Every pattern is a subpattern of itself. -/
@[simp]
theorem mem_subpatterns_self (φ : Pattern Sig) : φ ∈ subpatterns φ := by
  induction φ using Pattern.ind <;> simp

/-- Subpattern relation `IsSubpattern ψ φ` meaning `ψ` is a subpattern of `φ`. -/
def IsSubpattern (ψ φ : Pattern Sig) : Prop :=
  ψ ∈ subpatterns φ

/-- Characterization of `IsSubpattern`. -/
@[simp]
theorem isSubpattern_iff {ψ φ : Pattern Sig} : IsSubpattern ψ φ ↔ ψ ∈ subpatterns φ :=
  Iff.rfl

/-- Reflexivity of `IsSubpattern`. -/
theorem isSubpattern_refl (φ : Pattern Sig) : IsSubpattern φ φ :=
  mem_subpatterns_self φ

/-- Transitivity of `IsSubpattern`. -/
theorem subpatterns_trans {θ ψ φ : Pattern Sig}
    (h1 : θ ∈ subpatterns ψ) (h2 : ψ ∈ subpatterns φ) : θ ∈ subpatterns φ := by
  induction φ using Pattern.ind with
  | hevar x => simp_all
  | hsvar X => simp_all
  | hconst σ => simp_all
  | happl a b ih1 ih2 =>
    simp only [subpatterns_appl, Set.mem_union, Set.mem_singleton_iff] at h2 ⊢
    rcases h2 with (h | h) | rfl
    · exact Or.inl (Or.inl (ih1 h))
    · exact Or.inl (Or.inr (ih2 h))
    · simp only [subpatterns_appl, Set.mem_union, Set.mem_singleton_iff] at h1
      exact h1
  | himp a b ih1 ih2 =>
    simp only [subpatterns_imp, Set.mem_union, Set.mem_singleton_iff] at h2 ⊢
    rcases h2 with (h | h) | rfl
    · exact Or.inl (Or.inl (ih1 h))
    · exact Or.inl (Or.inr (ih2 h))
    · simp only [subpatterns_imp, Set.mem_union, Set.mem_singleton_iff] at h1
      exact h1
  | hex x a ih =>
    simp only [subpatterns_ex, Set.mem_union, Set.mem_singleton_iff] at h2 ⊢
    rcases h2 with h | rfl
    · exact Or.inl (ih h)
    · simp only [subpatterns_ex, Set.mem_union, Set.mem_singleton_iff] at h1
      exact h1
  | hmu X a ih =>
    simp only [subpatterns_mu, Set.mem_union, Set.mem_singleton_iff] at h2 ⊢
    rcases h2 with h | rfl
    · exact Or.inl (ih h)
    · simp only [subpatterns_mu, Set.mem_union, Set.mem_singleton_iff] at h1
      exact h1

/-- `ψ` occurs as a pattern node at expression indices `(i, j)` in `φ` (excluding the variable
slot at `i + 1` immediately after a leading `∃` or `μ` binder symbol). -/
def OccursSubpatAt (ψ φ : Pattern Sig) (i j : ℕ) : Prop :=
  i ≤ j ∧ j < φ.expr.length ∧ Pattern.subexpr φ.expr i j = ψ.expr ∧
    (0 < i → φ.expr[i - 1]? ≠ some .ex ∧ φ.expr[i - 1]? ≠ some .mu)

/-- Definitional unfolding of `OccursSubpatAt`. -/
theorem occursSubpatAt_def (ψ φ : Pattern Sig) (i j : ℕ) :
    OccursSubpatAt ψ φ i j =
      (i ≤ j ∧ j < φ.expr.length ∧ Pattern.subexpr φ.expr i j = ψ.expr ∧
        (0 < i → φ.expr[i - 1]? ≠ some .ex ∧ φ.expr[i - 1]? ≠ some .mu)) := by
  rw [OccursSubpatAt]

/-- Characterization of `OccursSubpatAt`. -/
@[simp]
public theorem occursSubpatAt_iff {ψ φ : Pattern Sig} {i j : ℕ} :
    OccursSubpatAt ψ φ i j ↔
      i ≤ j ∧ j < φ.expr.length ∧ Pattern.subexpr φ.expr i j = ψ.expr ∧
        (0 < i → φ.expr[i - 1]? ≠ some .ex ∧ φ.expr[i - 1]? ≠ some .mu) :=
  Iff.rfl

private theorem last_ne_ex_mu (a : Pattern Sig) :
    a.expr[a.expr.length - 1]? ≠ some .ex ∧
    a.expr[a.expr.length - 1]? ≠ some .mu := by
  have hpos := (Pattern.unique_read_patterns a).1
  constructor <;> intro heq
  · obtain ⟨k, _, hk_lt, _⟩ :=
      (Pattern.unique_subpat_exists_mu a (i := a.expr.length - 1) (Or.inl heq)).exists
    omega
  · obtain ⟨k, _, hk_lt, _⟩ :=
      (Pattern.unique_subpat_exists_mu a (i := a.expr.length - 1) (Or.inr heq)).exists
    omega

private theorem occursSubpatAt_bin_left {s : Sym Sig} {ψ a b : Pattern Sig}
    (hhead : IsPattern (s :: (a.expr ++ b.expr))) (hs : s ≠ .ex ∧ s ≠ .mu)
    {i j : ℕ} (hocc : OccursSubpatAt ψ a i j) :
    OccursSubpatAt ψ ⟨s :: (a.expr ++ b.expr), hhead⟩ (i + 1) (j + 1) := by
  rcases hocc with ⟨hij, hj, hsub, hnot⟩
  refine ⟨by omega, by simp; omega, ?_, ?_⟩
  · change Pattern.subexpr ((s :: a.expr) ++ b.expr) (i + 1) (j + 1) = ψ.expr
    rw [Pattern.subexpr_take_left (by omega) (by simp; omega)]
    change Pattern.subexpr ([s] ++ a.expr) (i + 1) (j + 1) = ψ.expr
    rw [Pattern.subexpr_shift_add (by simp) (by omega)]
    simpa using hsub
  · intro _
    cases i with
    | zero => simpa using hs
    | succ m =>
      have hnot' := hnot (by omega)
      have hlt : m < a.expr.length := by omega
      simpa [List.getElem?_append_left hlt] using hnot'

private theorem occursSubpatAt_bin_right {s : Sym Sig} {ψ a b : Pattern Sig}
    (hhead : IsPattern (s :: (a.expr ++ b.expr)))
    {i j : ℕ} (hocc : OccursSubpatAt ψ b i j) :
    OccursSubpatAt ψ ⟨s :: (a.expr ++ b.expr), hhead⟩
      (i + 1 + a.expr.length) (j + 1 + a.expr.length) := by
  rcases hocc with ⟨hij, hj, hsub, hnot⟩
  refine ⟨by omega, by simp; omega, ?_, ?_⟩
  · change Pattern.subexpr ((s :: a.expr) ++ b.expr)
      (i + 1 + a.expr.length) (j + 1 + a.expr.length) = ψ.expr
    rw [Pattern.subexpr_shift_add (a := s :: a.expr) (by simp; omega) (by omega)]
    have hi1 : i + 1 + a.expr.length - (s :: a.expr).length = i := by simp; omega
    have hj1 : j + 1 + a.expr.length - (s :: a.expr).length = j := by simp; omega
    rw [hi1, hj1]; exact hsub
  · intro _
    cases i with
    | zero =>
      have hpos := (Pattern.unique_read_patterns a).1
      have hlast_ne := last_ne_ex_mu a
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a.expr.length ≠ 0)
      have hlast : (s :: a.expr)[a.expr.length]? = a.expr[a.expr.length - 1]? := by
        rw [hm, List.getElem?_cons_succ]; simp
      have hlt2 : a.expr.length < (s :: a.expr).length := by simp
      change ((s :: a.expr) ++ b.expr)[0 + 1 + a.expr.length - 1]? ≠ some .ex ∧
        ((s :: a.expr) ++ b.expr)[0 + 1 + a.expr.length - 1]? ≠ some .mu
      have heqidx : 0 + 1 + a.expr.length - 1 = a.expr.length := by omega
      rw [heqidx, List.getElem?_append_left hlt2, hlast]
      exact hlast_ne
    | succ m =>
      have hnot' := hnot (by omega)
      change (s :: (a.expr ++ b.expr))[m + 1 + 1 + a.expr.length - 1]? ≠ some .ex ∧
        (s :: (a.expr ++ b.expr))[m + 1 + 1 + a.expr.length - 1]? ≠ some .mu
      have heqidx : m + 1 + 1 + a.expr.length - 1 = (1 + a.expr.length) + m := by omega
      rw [heqidx, show s :: (a.expr ++ b.expr) = (s :: a.expr) ++ b.expr from rfl,
        List.getElem?_append_right (by simp; omega)]
      have hsubidx : 1 + a.expr.length + m - (s :: a.expr).length = m := by simp; omega
      rw [hsubidx]
      simpa using hnot'

/-- Every pattern in `subpatterns φ` occurs as an expression slice `OccursSubpatAt ψ φ i j`. -/
theorem mem_subpatterns_implies_occursSubpatAt {ψ φ : Pattern Sig} (h : ψ ∈ subpatterns φ) :
    ∃ i j : ℕ, OccursSubpatAt ψ φ i j := by
  induction φ using Pattern.ind with
  | hevar x =>
    simp only [subpatterns_evar, Set.mem_singleton_iff] at h; subst h
    refine ⟨0, 0, le_rfl, by simp, ?_, fun h0 => by omega⟩
    exact Pattern.subexpr_cons_zero_zero (.evar x) []
  | hsvar X =>
    simp only [subpatterns_svar, Set.mem_singleton_iff] at h; subst h
    refine ⟨0, 0, le_rfl, by simp, ?_, fun h0 => by omega⟩
    exact Pattern.subexpr_cons_zero_zero (.svar X) []
  | hconst σ =>
    simp only [subpatterns_const, Set.mem_singleton_iff] at h; subst h
    refine ⟨0, 0, le_rfl, by simp, ?_, fun h0 => by omega⟩
    exact Pattern.subexpr_cons_zero_zero (.const σ) []
  | happl a b ih1 ih2 =>
    simp only [subpatterns_appl, Set.mem_union, Set.mem_singleton_iff] at h
    rcases h with (ha | hb) | rfl
    · obtain ⟨i, j, hocc⟩ := ih1 ha
      exact ⟨i + 1, j + 1, occursSubpatAt_bin_left (Pattern.appl a b).isPattern
        (by simp) hocc⟩
    · obtain ⟨i, j, hocc⟩ := ih2 hb
      exact ⟨i + 1 + a.expr.length, j + 1 + a.expr.length,
        occursSubpatAt_bin_right (Pattern.appl a b).isPattern hocc⟩
    · have hpos := (Pattern.unique_read_patterns (Pattern.appl a b)).1
      exact ⟨0, (Pattern.appl a b).expr.length - 1, by omega, by omega,
        Pattern.subexpr_full hpos, fun h0 => by omega⟩
  | himp a b ih1 ih2 =>
    simp only [subpatterns_imp, Set.mem_union, Set.mem_singleton_iff] at h
    rcases h with (ha | hb) | rfl
    · obtain ⟨i, j, hocc⟩ := ih1 ha
      exact ⟨i + 1, j + 1, occursSubpatAt_bin_left (Pattern.imp a b).isPattern
        (by simp) hocc⟩
    · obtain ⟨i, j, hocc⟩ := ih2 hb
      exact ⟨i + 1 + a.expr.length, j + 1 + a.expr.length,
        occursSubpatAt_bin_right (Pattern.imp a b).isPattern hocc⟩
    · have hpos := (Pattern.unique_read_patterns (Pattern.imp a b)).1
      exact ⟨0, (Pattern.imp a b).expr.length - 1, by omega, by omega,
        Pattern.subexpr_full hpos, fun h0 => by omega⟩
  | hex x a ih =>
    simp only [subpatterns_ex, Set.mem_union, Set.mem_singleton_iff] at h
    rcases h with ha | rfl
    · obtain ⟨i, j, hij, hj, hsub, hnot⟩ := ih ha
      refine ⟨i + 2, j + 2, by omega, by simp; omega, ?_, ?_⟩
      · rw [Pattern.ex_expr]
        change Pattern.subexpr ([.ex, .evar x] ++ a.expr) (i + 2) (j + 2) = ψ.expr
        rw [Pattern.subexpr_shift_add (a := [.ex, .evar x]) (by simp) (by omega)]
        simpa using hsub
      · intro _
        cases i with
        | zero => simp [Pattern.ex_expr]
        | succ m => simpa [Pattern.ex_expr] using hnot (by omega)
    · have hpos := (Pattern.unique_read_patterns (Pattern.ex x a)).1
      exact ⟨0, (Pattern.ex x a).expr.length - 1, by omega, by omega,
        Pattern.subexpr_full hpos, fun h0 => by omega⟩
  | hmu X a ih =>
    simp only [subpatterns_mu, Set.mem_union, Set.mem_singleton_iff] at h
    rcases h with ha | rfl
    · obtain ⟨i, j, hij, hj, hsub, hnot⟩ := ih ha
      refine ⟨i + 2, j + 2, by omega, by simp; omega, ?_, ?_⟩
      · rw [Pattern.mu_expr]
        change Pattern.subexpr ([.mu, .svar X] ++ a.expr) (i + 2) (j + 2) = ψ.expr
        rw [Pattern.subexpr_shift_add (a := [.mu, .svar X]) (by simp) (by omega)]
        simpa using hsub
      · intro _
        cases i with
        | zero => simp [Pattern.mu_expr]
        | succ m => simpa [Pattern.mu_expr] using hnot (by omega)
    · have hpos := (Pattern.unique_read_patterns (Pattern.mu X a)).1
      exact ⟨0, (Pattern.mu X a).expr.length - 1, by omega, by omega,
        Pattern.subexpr_full hpos, fun h0 => by omega⟩

private theorem subexpr_isPattern_singleton_no_cross {s : Sym Sig} (hs : IsPattern [s])
    {rest : Expr Sig} {i j : ℕ} (hi : i < ([s] : Expr Sig).length) (hij : i ≤ j)
    (hj : j < ([s] ++ rest).length)
    (hpat : IsPattern (Pattern.subexpr ([s] ++ rest) i j)) :
    j < ([s] : Expr Sig).length := by
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  by_cases hj0 : j = 0
  · simp [hj0]
  · exfalso
    have hlen := Pattern.subexpr_length hij hj
    have htake := Pattern.not_isPattern_take
      (φ := ⟨Pattern.subexpr ([s] ++ rest) 0 j, hpat⟩) (k := 1) (by omega) (by rw [hlen]; omega)
    have ht : (Pattern.subexpr ([s] ++ rest) 0 j).take 1 = [s] :=
      Pattern.subexpr_take_one_at hij rfl
    rw [ht] at htake
    exact htake hs

private theorem subexpr_isPattern_zero_no_cross {φ : Pattern Sig} {rest : Expr Sig} {j : ℕ}
    (hj : j < (φ.expr ++ rest).length)
    (hpat : IsPattern (Pattern.subexpr (φ.expr ++ rest) 0 j)) : j < φ.expr.length := by
  rcases lt_or_ge j φ.expr.length with hlt | hge
  · exact hlt
  · exfalso
    have hpos := (Pattern.unique_read_patterns φ).1
    have hlen := Pattern.subexpr_length (Nat.zero_le j) hj
    have htake := Pattern.not_isPattern_take
      (φ := ⟨Pattern.subexpr (φ.expr ++ rest) 0 j, hpat⟩) (k := φ.expr.length)
      hpos (by rw [hlen]; omega)
    have ht : (Pattern.subexpr (φ.expr ++ rest) 0 j).take φ.expr.length = φ.expr :=
      Pattern.subexpr_take_prefix (by omega)
    rw [ht] at htake
    exact htake φ.isPattern

private theorem subexpr_isPattern_no_cross_bin {s : Sym Sig} {ψ χ : Pattern Sig}
    (hfull : IsPattern (s :: (ψ.expr ++ χ.expr)))
    (ih1 : ∀ {rest : Expr Sig} {i j : ℕ}, i < ψ.expr.length → i ≤ j →
      j < (ψ.expr ++ rest).length → IsPattern (Pattern.subexpr (ψ.expr ++ rest) i j) →
      j < ψ.expr.length)
    (ih2 : ∀ {rest : Expr Sig} {i j : ℕ}, i < χ.expr.length → i ≤ j →
      j < (χ.expr ++ rest).length → IsPattern (Pattern.subexpr (χ.expr ++ rest) i j) →
      j < χ.expr.length)
    {rest : Expr Sig} {i j : ℕ} (hi : i < (s :: (ψ.expr ++ χ.expr)).length) (hij : i ≤ j)
    (hj : j < ((s :: (ψ.expr ++ χ.expr)) ++ rest).length)
    (hpat : IsPattern (Pattern.subexpr ((s :: (ψ.expr ++ χ.expr)) ++ rest) i j)) :
    j < (s :: (ψ.expr ++ χ.expr)).length := by
  by_cases hi0 : i = 0
  · subst hi0
    exact subexpr_isPattern_zero_no_cross (φ := ⟨s :: (ψ.expr ++ χ.expr), hfull⟩) hj hpat
  · have hi1 : 1 ≤ i := by omega
    have hlen_full : ((s :: (ψ.expr ++ χ.expr)) ++ rest).length =
        1 + (ψ.expr.length + χ.expr.length + rest.length) := by simp; omega
    have hlen_lhs : (s :: (ψ.expr ++ χ.expr)).length = 1 + ψ.expr.length + χ.expr.length := by
      simp; omega
    rw [show (s :: (ψ.expr ++ χ.expr)) ++ rest = [s] ++ (ψ.expr ++ (χ.expr ++ rest)) by simp,
      Pattern.subexpr_shift_add (by simp; omega) hij] at hpat
    simp only [List.length_singleton] at hpat
    by_cases hip : i - 1 < ψ.expr.length
    · have hj1 := ih1 hip (by omega) (by simp; omega) hpat
      omega
    · have hij2 : ψ.expr.length ≤ j - 1 := by omega
      rw [Pattern.subexpr_shift_add (by omega) (by omega)] at hpat
      have hj1 := ih2 (by omega) (by omega) (by simp; omega) hpat
      omega

private theorem subexpr_isPattern_no_cross_binder {s1 s2 : Sym Sig}
    (hs2 : IsPattern [s2]) {ψ : Pattern Sig}
    (hfull : IsPattern (s1 :: s2 :: ψ.expr))
    (ih : ∀ {rest : Expr Sig} {i j : ℕ}, i < ψ.expr.length → i ≤ j →
      j < (ψ.expr ++ rest).length → IsPattern (Pattern.subexpr (ψ.expr ++ rest) i j) →
      j < ψ.expr.length)
    {rest : Expr Sig} {i j : ℕ} (hi : i < (s1 :: s2 :: ψ.expr).length) (hij : i ≤ j)
    (hj : j < ((s1 :: s2 :: ψ.expr) ++ rest).length)
    (hpat : IsPattern (Pattern.subexpr ((s1 :: s2 :: ψ.expr) ++ rest) i j)) :
    j < (s1 :: s2 :: ψ.expr).length := by
  by_cases hi0 : i = 0
  · subst hi0
    exact subexpr_isPattern_zero_no_cross (φ := ⟨s1 :: s2 :: ψ.expr, hfull⟩) hj hpat
  · by_cases hi1 : i = 1
    · subst hi1
      by_cases hj1 : j = 1
      · simp [hj1]
      · exfalso
        have hlen := Pattern.subexpr_length hij hj
        have htake := Pattern.not_isPattern_take
          (φ := ⟨Pattern.subexpr ((s1 :: s2 :: ψ.expr) ++ rest) 1 j, hpat⟩)
          (k := 1) (by omega) (by rw [hlen]; omega)
        have ht : (Pattern.subexpr ((s1 :: s2 :: ψ.expr) ++ rest) 1 j).take 1 = [s2] :=
          Pattern.subexpr_take_one_at hij rfl
        rw [ht] at htake
        exact htake hs2
    · have hi2 : 2 ≤ i := by omega
      have hlen_full : ((s1 :: s2 :: ψ.expr) ++ rest).length =
          2 + ψ.expr.length + rest.length := by
        simp; omega
      have hlen_lhs : (s1 :: s2 :: ψ.expr).length = 2 + ψ.expr.length := by simp; omega
      rw [show (s1 :: s2 :: ψ.expr) ++ rest = [s1, s2] ++ (ψ.expr ++ rest) by simp,
        Pattern.subexpr_shift_add (by simp; omega) hij] at hpat
      simp only [List.length_cons, List.length_nil] at hpat
      have hj1 := ih (by omega) (by omega) (by simp; omega) hpat
      omega

/-- Any pattern subspan starting inside `φ` (`i < φ.expr.length`) cannot cross the end of `φ`
into a trailing suffix `rest`. -/
theorem subexpr_isPattern_no_cross {φ : Pattern Sig} {rest : Expr Sig} {i j : ℕ}
    (hi : i < φ.expr.length) (hij : i ≤ j) (hj : j < (φ.expr ++ rest).length)
    (hpat : IsPattern (Pattern.subexpr (φ.expr ++ rest) i j)) :
    j < φ.expr.length := by
  induction φ using Pattern.ind generalizing i j rest with
  | hevar x => exact subexpr_isPattern_singleton_no_cross (isPattern_evar x) hi hij hj hpat
  | hsvar X => exact subexpr_isPattern_singleton_no_cross (isPattern_svar X) hi hij hj hpat
  | hconst σ => exact subexpr_isPattern_singleton_no_cross (isPattern_const σ) hi hij hj hpat
  | happl ψ χ ih1 ih2 =>
    exact subexpr_isPattern_no_cross_bin (Pattern.appl ψ χ).isPattern ih1 ih2 hi hij hj hpat
  | himp ψ χ ih1 ih2 =>
    exact subexpr_isPattern_no_cross_bin (Pattern.imp ψ χ).isPattern ih1 ih2 hi hij hj hpat
  | hex x ψ ih =>
    exact subexpr_isPattern_no_cross_binder (isPattern_evar x) (Pattern.ex x ψ).isPattern
      ih hi hij hj hpat
  | hmu X ψ ih =>
    exact subexpr_isPattern_no_cross_binder (isPattern_svar X) (Pattern.mu X ψ).isPattern
      ih hi hij hj hpat

private theorem occursSubpatAt_zero_eq {ψ φ : Pattern Sig} {j : ℕ}
    (hocc : OccursSubpatAt ψ φ 0 j) : ψ = φ := by
  rcases hocc with ⟨_, hj, hsub, _⟩
  have hpos := (Pattern.unique_read_patterns φ).1
  have hj1 : j + 1 = φ.expr.length := by
    by_contra hne
    have hlt : j < φ.expr.length - 1 := by omega
    have htake := Pattern.not_isPattern_take (φ := φ) (k := j + 1) (by omega) (by omega)
    have hpref := Pattern.subexpr_prefix_of_lt (e := φ.expr) (Nat.zero_le j) hlt
    rw [Pattern.subexpr_full hpos, Nat.sub_zero, hsub] at hpref
    rw [hpref] at htake
    exact htake ψ.isPattern
  have hj_eq : j = φ.expr.length - 1 := by omega
  subst hj_eq
  rw [Pattern.subexpr_full hpos] at hsub
  exact Pattern.ext hsub.symm

private theorem occursSubpatAt_bin_cases {s : Sym Sig} {ψ a b : Pattern Sig}
    (hhead : IsPattern (s :: (a.expr ++ b.expr))) {i j : ℕ} (hi : 0 < i)
    (hocc : OccursSubpatAt ψ ⟨s :: (a.expr ++ b.expr), hhead⟩ i j) :
    (∃ i' j' : ℕ, OccursSubpatAt ψ a i' j') ∨
      (∃ i' j' : ℕ, OccursSubpatAt ψ b i' j') := by
  rcases hocc with ⟨hij, hj, hsub, hnot⟩
  have hnot' := hnot hi
  change Pattern.subexpr ([s] ++ (a.expr ++ b.expr)) i j = ψ.expr at hsub
  rw [Pattern.subexpr_shift_add (by simp; omega) hij] at hsub
  simp only [List.length_singleton] at hsub
  simp only [List.length_cons, List.length_append] at hj
  by_cases hia : i - 1 < a.expr.length
  · have hpat : IsPattern (Pattern.subexpr (a.expr ++ b.expr) (i - 1) (j - 1)) := by
      rw [hsub]; exact ψ.isPattern
    have hj_a : j - 1 < a.expr.length :=
      subexpr_isPattern_no_cross hia (by omega) (by simp; omega) hpat
    rw [Pattern.subexpr_take_left (by omega) hj_a] at hsub
    refine Or.inl ⟨i - 1, j - 1, by omega, hj_a, hsub, fun hi1 => ?_⟩
    have heq : (⟨s :: (a.expr ++ b.expr), hhead⟩ : Pattern Sig).expr[i - 1]? =
        a.expr[i - 1 - 1]? := by
      obtain ⟨m, hm⟩ : ∃ m, i - 1 = m + 1 := ⟨i - 2, by omega⟩
      have him1 : m + 1 - 1 = m := by omega
      rw [hm, him1]
      change (s :: (a.expr ++ b.expr))[m + 1]? = a.expr[m]?
      rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
    rw [← heq]
    exact hnot'
  · have ha_le : a.expr.length ≤ i - 1 := by omega
    rw [Pattern.subexpr_shift_add ha_le (by omega)] at hsub
    refine Or.inr ⟨i - 1 - a.expr.length, j - 1 - a.expr.length,
      by omega, by omega, hsub, fun hi2 => ?_⟩
    have heq : (⟨s :: (a.expr ++ b.expr), hhead⟩ : Pattern Sig).expr[i - 1]? =
        b.expr[i - 1 - a.expr.length - 1]? := by
      obtain ⟨m, hm⟩ : ∃ m, i - 1 = m + 1 := ⟨i - 2, by omega⟩
      have him1 : m + 1 - a.expr.length - 1 = m - a.expr.length := by omega
      rw [hm, him1]
      change (s :: (a.expr ++ b.expr))[m + 1]? = b.expr[m - a.expr.length]?
      rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    rw [← heq]
    exact hnot'

private theorem occursSubpatAt_binder_child {s1 s2 : Sym Sig} {ψ a : Pattern Sig}
    (hs1 : s1 = .ex ∨ s1 = .mu) (hhead : IsPattern (s1 :: s2 :: a.expr)) {i j : ℕ} (hi : 0 < i)
    (hocc : OccursSubpatAt ψ ⟨s1 :: s2 :: a.expr, hhead⟩ i j) :
    ∃ i' j' : ℕ, OccursSubpatAt ψ a i' j' := by
  rcases hocc with ⟨hij, hj, hsub, hnot⟩
  have hnot' := hnot hi
  have hi1 : i ≠ 1 := by
    rintro rfl
    rcases hs1 with rfl | rfl
    · exact hnot'.1 rfl
    · exact hnot'.2 rfl
  have hi2 : 2 ≤ i := by omega
  change Pattern.subexpr ([s1, s2] ++ a.expr) i j = ψ.expr at hsub
  rw [Pattern.subexpr_shift_add (by simp; omega) hij] at hsub
  simp only [List.length_cons, List.length_nil] at hsub hj
  refine ⟨i - 2, j - 2, by omega, by omega, hsub, fun hi3 => ?_⟩
  have heq : (⟨s1 :: s2 :: a.expr, hhead⟩ : Pattern Sig).expr[i - 1]? =
      a.expr[i - 2 - 1]? := by
    obtain ⟨m, hm⟩ : ∃ m, i - 2 = m + 1 := ⟨i - 3, by omega⟩
    have him1 : i - 1 = m + 2 := by omega
    have him2 : i - 2 - 1 = m := by omega
    rw [him1, him2]
    rfl
  rw [← heq]
  exact hnot'

/-- Every expression slice `OccursSubpatAt ψ φ i j` belongs to `subpatterns φ`. -/
public theorem occursSubpatAt_implies_mem_subpatterns {ψ φ : Pattern Sig} {i j : ℕ}
    (h : OccursSubpatAt ψ φ i j) : ψ ∈ subpatterns φ := by
  induction φ using Pattern.ind generalizing i j with
  | hevar x =>
    have hi0 : i = 0 := by rcases h with ⟨hij, hj, _⟩; simp at hj; omega
    subst hi0
    rw [occursSubpatAt_zero_eq h]
    exact mem_subpatterns_self _
  | hsvar X =>
    have hi0 : i = 0 := by rcases h with ⟨hij, hj, _⟩; simp at hj; omega
    subst hi0
    rw [occursSubpatAt_zero_eq h]
    exact mem_subpatterns_self _
  | hconst σ =>
    have hi0 : i = 0 := by rcases h with ⟨hij, hj, _⟩; simp at hj; omega
    subst hi0
    rw [occursSubpatAt_zero_eq h]
    exact mem_subpatterns_self _
  | happl a b ih1 ih2 =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [occursSubpatAt_zero_eq h]
      exact mem_subpatterns_self _
    · rcases occursSubpatAt_bin_cases (Pattern.appl a b).isPattern hi h with
        ⟨i', j', ha⟩ | ⟨i', j', hb⟩
      · simp only [subpatterns_appl, Set.mem_union, Set.mem_singleton_iff]
        exact Or.inl (Or.inl (ih1 ha))
      · simp only [subpatterns_appl, Set.mem_union, Set.mem_singleton_iff]
        exact Or.inl (Or.inr (ih2 hb))
  | himp a b ih1 ih2 =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [occursSubpatAt_zero_eq h]
      exact mem_subpatterns_self _
    · rcases occursSubpatAt_bin_cases (Pattern.imp a b).isPattern hi h with
        ⟨i', j', ha⟩ | ⟨i', j', hb⟩
      · simp only [subpatterns_imp, Set.mem_union, Set.mem_singleton_iff]
        exact Or.inl (Or.inl (ih1 ha))
      · simp only [subpatterns_imp, Set.mem_union, Set.mem_singleton_iff]
        exact Or.inl (Or.inr (ih2 hb))
  | hex x a ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [occursSubpatAt_zero_eq h]
      exact mem_subpatterns_self _
    · obtain ⟨i', j', ha⟩ := occursSubpatAt_binder_child (Or.inl rfl)
        (Pattern.ex x a).isPattern hi h
      simp only [subpatterns_ex, Set.mem_union, Set.mem_singleton_iff]
      exact Or.inl (ih ha)
  | hmu X a ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [occursSubpatAt_zero_eq h]
      exact mem_subpatterns_self _
    · obtain ⟨i', j', ha⟩ := occursSubpatAt_binder_child (Or.inr rfl)
        (Pattern.mu X a).isPattern hi h
      simp only [subpatterns_mu, Set.mem_union, Set.mem_singleton_iff]
      exact Or.inl (ih ha)

/-- Equivalence between recursive `subpatterns φ` and positional subpattern occurrence
`OccursSubpatAt ψ φ i j` (`AML-language-subpatterns.tex`). -/
public theorem mem_subpatterns_iff_occursSubpatAt {ψ φ : Pattern Sig} :
    ψ ∈ subpatterns φ ↔ ∃ i j : ℕ, OccursSubpatAt ψ φ i j :=
  ⟨mem_subpatterns_implies_occursSubpatAt,
    fun ⟨_, _, h⟩ => occursSubpatAt_implies_mem_subpatterns h⟩

/-- Under the literal expression-occurrence definition (`AML-language-subpatterns.tex:5`,
`appendix-set-theory.tex:34-35`), the bound variable slot `v₀` at index `1` of
`∃ v₀. v₁` is a pattern occurring as a `(1, 1)`-subexpression, contradicting
`AML-language-subpatterns.tex:20` (`SubPattern(∃ x φ) = SubPattern(φ) ∪ {∃ x φ}`). -/
public theorem subpattern_literal_ex_binder_slot_erratum :
    let φ : Pattern Sig := Pattern.ex 0 (Pattern.evar 1)
    let ψ : Pattern Sig := Pattern.evar 0
    1 ≤ 1 ∧ 1 < φ.expr.length ∧ Pattern.subexpr φ.expr 1 1 = ψ.expr ∧
      ψ ∉ subpatterns φ := by
  refine ⟨le_rfl, by simp, ?_, by simp⟩
  change Pattern.subexpr ([.ex] ++ [.evar 0, .evar 1]) 1 1 = [.evar 0]
  rw [Pattern.subexpr_shift_add (a := [.ex]) (by simp) le_rfl]
  exact Pattern.subexpr_cons_zero_zero (.evar 0) [.evar 1]

/-- Under the literal expression-occurrence definition (`AML-language-subpatterns.tex:5`,
`appendix-set-theory.tex:34-35`), the bound set-variable slot `V₀` at index `1` of
`μ V₀. v₁` is a pattern occurring as a `(1, 1)`-subexpression, contradicting
`AML-language-subpatterns.tex:21` (`SubPattern(μ X φ) = SubPattern(φ) ∪ {μ X φ}`). -/
public theorem subpattern_literal_mu_binder_slot_erratum :
    let φ : Pattern Sig := Pattern.mu 0 (Pattern.evar 1)
    let ψ : Pattern Sig := Pattern.svar 0
    1 ≤ 1 ∧ 1 < φ.expr.length ∧ Pattern.subexpr φ.expr 1 1 = ψ.expr ∧
      ψ ∉ subpatterns φ := by
  refine ⟨le_rfl, by simp, ?_, by simp⟩
  change Pattern.subexpr ([.mu] ++ [.svar 0, .evar 1]) 1 1 = [.svar 0]
  rw [Pattern.subexpr_shift_add (a := [.mu]) (by simp) le_rfl]
  exact Pattern.subexpr_cons_zero_zero (.svar 0) [.evar 1]

end Subpatterns

end Papers.arxiv_2506_10088
