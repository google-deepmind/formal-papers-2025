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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.Subpatterns
public import Papers.arxiv_2506_10088.Variables

/-!
# Positive and Negative Occurrences of Set Variables in AML

Formalization of Section 2.5 (`AML-language-positive.tex`) of Laurenţiu Leuştean,
*Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard Lean axioms.

## Main declarations
- `IsImplicationAt`, `isImplicationAt_unique`, `existsUnique_isImplicationAt`, `OccursLeftAt`,
  `occursLeftAt_iff_span`, `negLeftCount` ($N_{X,L}$, denoted $N_L(\varphi, X, k)$),
  `negLeftCount_atomic`, `negLeftCount_eq_zero_of_ge`, `negLeftCount_unique`,
  `occursLeftAt_iff_pos_negLeftCount`.
- `OccursPosAt`, `OccursNegAt`, `IsPositiveIn`, `IsNegativeIn`, `isPositiveIn_*`,
  `isNegativeIn_*`, `isPositiveIn_isNegativeIn_unique`, and the three positivity examples.

## Source correspondence
- `AML-language-positive.tex`:
  `\label{def-implication-i-left-right-scope}`,
  `negLeftCount_unique` (`AML-language-positive.tex:50-101`),
  `\label{def-negative-X-recursion}`.

## Formalization Notes
- Typographical only: `AML-language-positive.tex:74` prints $N_{X,L}(\to\psi\chi)$ for
  $N_{X,L}(\mathrm{Appl}\,\psi\chi)$, line 85 prints $G_{\mathrm{Appl}}$ for $G_\to$, and lines
  136–138 write $N_L(X, \varphi, k)$ instead of $N_L(\varphi, X, k)$ (line 104).
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section ImplicationScopesAndLeftOccurrences

variable {Sig : Type u}

/-- $\to$ is an implication at the $i$-th place of $\varphi$ with left scope $\psi$ and right
scope $\chi$. -/
def IsImplicationAt (φ : Pattern Sig) (i : ℕ) (ψ χ : Pattern Sig) : Prop :=
  ∃ j l : ℕ, i < j ∧ j < l ∧ l < φ.expr.length ∧ φ.expr[i]? = some .imp ∧
    Pattern.subexpr φ.expr (i + 1) j = ψ.expr ∧ Pattern.subexpr φ.expr (j + 1) l = χ.expr

theorem isImplicationAt_def (φ : Pattern Sig) (i : ℕ) (ψ χ : Pattern Sig) :
    IsImplicationAt φ i ψ χ = (∃ j l : ℕ, i < j ∧ j < l ∧ l < φ.expr.length ∧
      φ.expr[i]? = some .imp ∧ Pattern.subexpr φ.expr (i + 1) j = ψ.expr ∧
      Pattern.subexpr φ.expr (j + 1) l = χ.expr) := by rw [IsImplicationAt]

@[simp] theorem isImplicationAt_iff {φ : Pattern Sig} {i : ℕ} {ψ χ : Pattern Sig} :
    IsImplicationAt φ i ψ χ ↔ ∃ j l : ℕ, i < j ∧ j < l ∧ l < φ.expr.length ∧
      φ.expr[i]? = some .imp ∧ Pattern.subexpr φ.expr (i + 1) j = ψ.expr ∧
      Pattern.subexpr φ.expr (j + 1) l = χ.expr := Iff.rfl

/-- Uniqueness of left and right scopes of an implication at position `i`. -/
theorem isImplicationAt_unique {φ : Pattern Sig} {i : ℕ} {ψ₁ χ₁ ψ₂ χ₂ : Pattern Sig}
    (h1 : IsImplicationAt φ i ψ₁ χ₁) (h2 : IsImplicationAt φ i ψ₂ χ₂) : ψ₁ = ψ₂ ∧ χ₁ = χ₂ := by
  rcases h1 with ⟨j₁, l₁, hij₁, hjl₁, hl₁, himp, hψ₁, hχ₁⟩
  rcases h2 with ⟨j₂, l₂, hij₂, hjl₂, hl₂, _, hψ₂, hχ₂⟩
  have heq : (j₁, l₁) = (j₂, l₂) := (Pattern.unique_subpat_to_appl φ (Or.inr himp)).unique
    ⟨hij₁, hjl₁, hl₁, hψ₁ ▸ ψ₁.isPattern, hχ₁ ▸ χ₁.isPattern⟩
    ⟨hij₂, hjl₂, hl₂, hψ₂ ▸ ψ₂.isPattern, hχ₂ ▸ χ₂.isPattern⟩
  rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
  exact ⟨Pattern.ext (hψ₁.symm.trans hψ₂), Pattern.ext (hχ₁.symm.trans hχ₂)⟩

/-- Unique existence of the left and right scopes whenever `φ.expr[i]? = some .imp`. -/
theorem existsUnique_isImplicationAt {φ : Pattern Sig} {i : ℕ} (hi : φ.expr[i]? = some .imp) :
    ∃! p : Pattern Sig × Pattern Sig, IsImplicationAt φ i p.1 p.2 := by
  obtain ⟨⟨j, l⟩, ⟨hij, hjl, hl, hp1, hp2⟩, _⟩ := Pattern.unique_subpat_to_appl φ (Or.inr hi)
  have hmem : IsImplicationAt φ i ⟨_, hp1⟩ ⟨_, hp2⟩ := ⟨j, l, hij, hjl, hl, hi, rfl, rfl⟩
  exact ⟨(⟨_, hp1⟩, ⟨_, hp2⟩), hmem, fun ⟨_, _⟩ h =>
    have hu := isImplicationAt_unique h hmem; Prod.ext hu.1 hu.2⟩

/-- Set variable `X` occurs left at the `k`-th place of `φ`. -/
def OccursLeftAt (φ : Pattern Sig) (X : SVar) (k : ℕ) : Prop :=
  OccursFreeSVarAt φ X k ∧ ∃ (i j : ℕ) (ψ χ : Pattern Sig), i < k ∧ k ≤ j ∧
    IsImplicationAt φ i ψ χ ∧ Pattern.subexpr φ.expr (i + 1) j = ψ.expr

theorem occursLeftAt_def (φ : Pattern Sig) (X : SVar) (k : ℕ) :
    OccursLeftAt φ X k = (OccursFreeSVarAt φ X k ∧ ∃ (i j : ℕ) (ψ χ : Pattern Sig),
      i < k ∧ k ≤ j ∧ IsImplicationAt φ i ψ χ ∧ Pattern.subexpr φ.expr (i + 1) j = ψ.expr) := by
  rw [OccursLeftAt]

@[simp] theorem occursLeftAt_iff {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursLeftAt φ X k ↔ OccursFreeSVarAt φ X k ∧ ∃ (i j : ℕ) (ψ χ : Pattern Sig),
      i < k ∧ k ≤ j ∧ IsImplicationAt φ i ψ χ ∧ Pattern.subexpr φ.expr (i + 1) j = ψ.expr :=
  Iff.rfl

private theorem occursFreeSVarAt_lt {φ : Pattern Sig} {X : SVar} {k : ℕ}
    (h : OccursFreeSVarAt φ X k) : k < φ.expr.length :=
  (List.getElem?_eq_some_iff.mp (occursFreeSVarAt_iff.mp h).1).1
private theorem isImplicationAt_bound {φ : Pattern Sig} {i : ℕ} {ψ χ : Pattern Sig}
    (h : IsImplicationAt φ i ψ χ) : i + ψ.expr.length < φ.expr.length := by
  rcases h with ⟨j, _, _, _, hl, _, hψ, _⟩
  have hl' := congrArg List.length hψ; rw [Pattern.subexpr_length (by omega) (by omega)] at hl'
  omega
private theorem subexpr_bin_left {s : Sym Sig} {ψ χ : Pattern Sig} {a b : ℕ}
    (hab : a ≤ b) (hb : b < ψ.expr.length) :
    Pattern.subexpr (s :: (ψ.expr ++ χ.expr)) (a + 1) (b + 1) = Pattern.subexpr ψ.expr a b := by
  change Pattern.subexpr ((s :: ψ.expr) ++ χ.expr) (a + 1) (b + 1) = _
  rw [Pattern.subexpr_take_left (by omega) (by simp only [List.length_cons]; omega)]
  exact Pattern.subexpr_shift_add (a := [s]) (by simp) (by omega)
private theorem subexpr_bin_right {s : Sym Sig} {ψ χ : Pattern Sig} {a b : ℕ} (hab : a ≤ b) :
    Pattern.subexpr (s :: (ψ.expr ++ χ.expr)) (a + 1 + ψ.expr.length) (b + 1 + ψ.expr.length) =
      Pattern.subexpr χ.expr a b := by
  change Pattern.subexpr ((s :: ψ.expr) ++ χ.expr) _ _ = _
  rw [Pattern.subexpr_shift_add (a := s :: ψ.expr) (by simp; omega) (by omega), List.length_cons,
    show a + 1 + ψ.expr.length - (ψ.expr.length + 1) = a by omega,
    show b + 1 + ψ.expr.length - (ψ.expr.length + 1) = b by omega]
private theorem subexpr_cons2_shift {s1 s2 : Sym Sig} {e : Expr Sig} {a b : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    Pattern.subexpr (s1 :: s2 :: e) a b = Pattern.subexpr e (a - 2) (b - 2) :=
  Pattern.subexpr_shift_add (a := [s1, s2]) (by simp; omega) hab

private theorem occursLeftAt_iff_impAt {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursLeftAt φ X k ↔ OccursFreeSVarAt φ X k ∧ ∃ (i : ℕ) (ψ χ : Pattern Sig),
      IsImplicationAt φ i ψ χ ∧ i < k ∧ k ≤ i + ψ.expr.length := by
  refine ⟨?_, fun ⟨hf, i, ψ, χ, ⟨j, l, hij, hjl, hl, hi, hψ, hχ⟩, hik, hki⟩ => ?_⟩
  · rintro ⟨hf, i, j, ψ, χ, hik, hkj, ⟨j', l, hij', hj'l, hl, hi, hψ', hχ'⟩, hψ⟩
    have h1 := congrArg List.length (hψ'.trans hψ.symm)
    rw [Pattern.subexpr_length (by omega) (by omega), Pattern.subexpr_length_min] at h1
    obtain rfl : j = j' := by omega
    have hl' := congrArg List.length hψ; rw [Pattern.subexpr_length (by omega) (by omega)] at hl'
    exact ⟨hf, i, ψ, χ, ⟨j, l, hij', hj'l, hl, hi, hψ', hχ'⟩, hik, by omega⟩
  · have hl' := congrArg List.length hψ; rw [Pattern.subexpr_length (by omega) (by omega)] at hl'
    exact ⟨hf, i, j, ψ, χ, hik, by omega, ⟨j, l, hij, hjl, hl, hi, hψ, hχ⟩, hψ⟩

/-- Positional span characterization of `OccursLeftAt`. -/
theorem occursLeftAt_iff_span {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursLeftAt φ X k ↔ OccursFreeSVarAt φ X k ∧ ∃ i j l : ℕ,
      i < k ∧ k ≤ j ∧ j < l ∧ l < φ.expr.length ∧ φ.expr[i]? = some .imp ∧
      IsPattern (Pattern.subexpr φ.expr (i + 1) j) ∧
      IsPattern (Pattern.subexpr φ.expr (j + 1) l) := by
  rw [occursLeftAt_iff_impAt]
  refine ⟨?_, fun ⟨hf, i, j, l, hik, hkj, hjl, hl, himp, hp1, hp2⟩ => ?_⟩
  · rintro ⟨hf, i, ψ, χ, ⟨j, l, hij, hjl, hl, himp, hψ, hχ⟩, hik, hki⟩
    have hl' := congrArg List.length hψ; rw [Pattern.subexpr_length (by omega) (by omega)] at hl'
    exact ⟨hf, i, j, l, hik, by omega, hjl, hl, himp, hψ ▸ ψ.isPattern, hχ ▸ χ.isPattern⟩
  · have hl' := Pattern.subexpr_length (by omega : i + 1 ≤ j) (by omega : j < φ.expr.length)
    exact ⟨hf, i, ⟨_, hp1⟩, ⟨_, hp2⟩, ⟨j, l, by omega, hjl, hl, himp, rfl, rfl⟩, hik,
      by dsimp only; omega⟩

private theorem isImplicationAt_imp_zero (ψ χ : Pattern Sig) :
    IsImplicationAt (Pattern.imp ψ χ) 0 ψ χ := by
  have hψ := (Pattern.unique_read_patterns ψ).1; have hχ := (Pattern.unique_read_patterns χ).1
  refine ⟨ψ.expr.length, ψ.expr.length + χ.expr.length, hψ, by omega, by simp, rfl, ?_, ?_⟩
  · rw [Pattern.imp_expr, show ψ.expr.length = (ψ.expr.length - 1) + 1 by omega,
      subexpr_bin_left (by omega) (by omega), Pattern.subexpr_full hψ]
  · rw [Pattern.imp_expr, show ψ.expr.length + 1 = 0 + 1 + ψ.expr.length by omega,
      show ψ.expr.length + χ.expr.length = (χ.expr.length - 1) + 1 + ψ.expr.length by omega,
      subexpr_bin_right (by omega), Pattern.subexpr_full hχ]

private theorem isImplicationAt_of_unique_step {φ θ : Pattern Sig} {i r : ℕ}
    {ψ' χ' : Pattern Sig} (h : IsImplicationAt φ i ψ' χ') (hi : φ.expr[i]? = θ.expr[r]?)
    (hfwd : ∀ {ψ₀ χ₀}, IsImplicationAt θ r ψ₀ χ₀ → IsImplicationAt φ i ψ₀ χ₀) :
    IsImplicationAt θ r ψ' χ' := by
  have h0 := h.choose_spec.choose_spec.2.2.2.1; rw [hi] at h0
  obtain ⟨⟨_, _⟩, h0', _⟩ := existsUnique_isImplicationAt h0; dsimp only at h0'
  rcases isImplicationAt_unique h (hfwd h0') with ⟨rfl, rfl⟩; exact h0'

private theorem isImplicationAt_bin_left_iff {s : Sym Sig} {ψ χ ψ' χ' : Pattern Sig}
    (hhead : IsPattern (s :: (ψ.expr ++ χ.expr))) {m : ℕ} (hm : m < ψ.expr.length) :
    IsImplicationAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ (m + 1) ψ' χ' ↔
      IsImplicationAt ψ m ψ' χ' := by
  have hi : (⟨s :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig).expr[m + 1]? = ψ.expr[m]? :=
    List.getElem?_append_left hm
  have hfwd : ∀ {ψ₀ χ₀}, IsImplicationAt ψ m ψ₀ χ₀ → IsImplicationAt ⟨s :: (ψ.expr ++ χ.expr),
      hhead⟩ (m + 1) ψ₀ χ₀ := fun ⟨j, l, _, _, h3, himp, hψ, hχ⟩ =>
    ⟨j + 1, l + 1, by omega, by omega, by simp; omega, hi.trans himp,
      by rw [subexpr_bin_left (by omega) (by omega)]; exact hψ,
      by rw [subexpr_bin_left (by omega) h3]; exact hχ⟩
  exact ⟨fun h => isImplicationAt_of_unique_step h hi hfwd, hfwd⟩

private theorem isImplicationAt_bin_right_iff {s : Sym Sig} {ψ χ ψ' χ' : Pattern Sig}
    (hhead : IsPattern (s :: (ψ.expr ++ χ.expr))) {m : ℕ} (hm : ψ.expr.length ≤ m) :
    IsImplicationAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ (m + 1) ψ' χ' ↔
      IsImplicationAt χ (m - ψ.expr.length) ψ' χ' := by
  have hi : (⟨s :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig).expr[m + 1]? =
      χ.expr[m - ψ.expr.length]? := List.getElem?_append_right hm
  have hfwd : ∀ {ψ₀ χ₀}, IsImplicationAt χ (m - ψ.expr.length) ψ₀ χ₀ → IsImplicationAt
      ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ (m + 1) ψ₀ χ₀ := fun ⟨j, l, _, _, _, himp, hψ, hχ⟩ =>
    ⟨j + 1 + ψ.expr.length, l + 1 + ψ.expr.length, by omega, by omega, by simp; omega,
      hi.trans himp, by rw [show m + 1 + 1 = (m - ψ.expr.length + 1) + 1 + ψ.expr.length by omega,
        subexpr_bin_right (by omega)]; exact hψ,
      by rw [show j + 1 + ψ.expr.length + 1 = (j + 1) + 1 + ψ.expr.length by omega,
        subexpr_bin_right (by omega)]; exact hχ⟩
  exact ⟨fun h => isImplicationAt_of_unique_step h hi hfwd, hfwd⟩

private theorem isImplicationAt_binder_iff {φ ψ : Pattern Sig} {s1 s2 : Sym Sig}
    (hφ : φ.expr = s1 :: s2 :: ψ.expr) (hs1 : s1 ≠ .imp) (hs2 : s2 ≠ .imp)
    {i : ℕ} {ψ' χ' : Pattern Sig} :
    IsImplicationAt φ i ψ' χ' ↔ 2 ≤ i ∧ IsImplicationAt ψ (i - 2) ψ' χ' := by
  have hlen : φ.expr.length = ψ.expr.length + 2 := by rw [hφ]; simp
  refine ⟨fun ⟨j, l, hij, hjl, hl, himp, hψ, hχ⟩ => ?_,
    fun ⟨hi2, j, l, hij, hjl, hl, himp, hψ, hχ⟩ => ?_⟩
  · have hi0 : i ≠ 0 := by rintro rfl; rw [hφ] at himp; cases himp; exact hs1 rfl
    have hi1 : i ≠ 1 := by rintro rfl; rw [hφ] at himp; cases himp; exact hs2 rfl
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    rw [hφ, subexpr_cons2_shift (by omega) (by omega)] at hψ hχ
    refine ⟨by omega, j - 2, l - 2, by omega, by omega, by omega, by rw [hφ] at himp; exact himp,
      by rwa [show m + 2 + 1 - 2 = m + 1 by omega] at hψ,
      by rwa [show j + 1 - 2 = j - 2 + 1 by omega] at hχ⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    refine ⟨j + 2, l + 2, by omega, by omega, by omega, by rw [hφ]; exact himp,
      by rw [hφ, subexpr_cons2_shift (by omega) (by omega)]; simpa using hψ,
      by rw [hφ, subexpr_cons2_shift (by omega) (by omega)]; simpa using hχ⟩

end ImplicationScopesAndLeftOccurrences

section NegLeftCount

variable {Sig : Type u}

/-- Left-nesting depth $N_{X,L}(\varphi)(k)$ (also denoted $N_L(\varphi, X, k)$) counting
implications whose left scope contains position $k$ outside a $\mu X$-binder
(`AML-language-positive.tex:16-105`). -/
def negLeftCount (X : SVar) (φ : Pattern Sig) : ℕ → ℕ :=
  Pattern.fold (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun f g ψ χ k => if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then f (k - 1) else g (k - ψ.expr.length - 1))
    (fun f g ψ χ k => if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then f (k - 1) + 1 else g (k - ψ.expr.length - 1))
    (fun f _ ψ k => if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else f (k - 2))
    (fun f Z ψ k => if X = Z then 0
      else if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else f (k - 2)) φ

/-- Definitional unfolding of `negLeftCount`. -/
theorem negLeftCount_def (X : SVar) (φ : Pattern Sig) :
    negLeftCount X φ = Pattern.fold (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun f g ψ χ k => if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
        else if k ≤ ψ.expr.length then f (k - 1) else g (k - ψ.expr.length - 1))
      (fun f g ψ χ k => if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
        else if k ≤ ψ.expr.length then f (k - 1) + 1 else g (k - ψ.expr.length - 1))
      (fun f _ ψ k => if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else f (k - 2))
      (fun f Z ψ k => if X = Z then 0
        else if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else f (k - 2)) φ := by rw [negLeftCount]

@[simp] theorem negLeftCount_evar (X : SVar) (x : EVar) (k : ℕ) :
    negLeftCount X (Pattern.evar x : Pattern Sig) k = 0 := by simp [negLeftCount]
@[simp] theorem negLeftCount_svar (X Y : SVar) (k : ℕ) :
    negLeftCount X (Pattern.svar Y : Pattern Sig) k = 0 := by simp [negLeftCount]
@[simp] theorem negLeftCount_const (X : SVar) (σ : Sig) (k : ℕ) :
    negLeftCount X (Pattern.const σ : Pattern Sig) k = 0 := by simp [negLeftCount]
/-- `negLeftCount` vanishes on every atomic pattern. -/
theorem negLeftCount_atomic {φ : Pattern Sig} (h : IsAtomic φ.expr) (X : SVar) (k : ℕ) :
    negLeftCount X φ k = 0 := by
  cases φ using Pattern.ind with | hevar _ | hsvar _ | hconst _ => simp | _ => simp at h
@[simp] theorem negLeftCount_appl (X : SVar) (ψ χ : Pattern Sig) (k : ℕ) :
    negLeftCount X (Pattern.appl ψ χ) k =
      if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then negLeftCount X ψ (k - 1)
      else negLeftCount X χ (k - ψ.expr.length - 1) := by simp [negLeftCount]
@[simp] theorem negLeftCount_imp (X : SVar) (ψ χ : Pattern Sig) (k : ℕ) :
    negLeftCount X (Pattern.imp ψ χ) k =
      if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then negLeftCount X ψ (k - 1) + 1
      else negLeftCount X χ (k - ψ.expr.length - 1) := by simp [negLeftCount]
@[simp] theorem negLeftCount_ex (X : SVar) (x : EVar) (ψ : Pattern Sig) (k : ℕ) :
    negLeftCount X (Pattern.ex x ψ) k =
      if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else negLeftCount X ψ (k - 2) := by
  simp [negLeftCount]
@[simp] theorem negLeftCount_mu (X Z : SVar) (ψ : Pattern Sig) (k : ℕ) :
    negLeftCount X (Pattern.mu Z ψ) k = if X = Z then 0
      else if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else negLeftCount X ψ (k - 2) := by
  simp [negLeftCount]

/-- Vanishing of `negLeftCount` when the index meets or exceeds `φ.expr.length`. -/
theorem negLeftCount_eq_zero_of_ge {X : SVar} {φ : Pattern Sig} {k : ℕ}
    (hk : φ.expr.length ≤ k) : negLeftCount X φ k = 0 := by
  cases φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl ψ χ | himp ψ χ =>
    simp only [Pattern.appl_expr, Pattern.imp_expr, List.length_cons, List.length_append] at hk
    simp [show k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k by omega]
  | hex _ ψ | hmu _ ψ =>
    simp only [Pattern.ex_expr, Pattern.mu_expr, List.length_cons] at hk
    simp [show k < 2 ∨ 2 + ψ.expr.length ≤ k by omega]

/-- Uniqueness of `negLeftCount X` via `Pattern.recursion_principle`
(`AML-language-positive.tex:50-101`). -/
theorem negLeftCount_unique (X : SVar) (F : Pattern Sig → ℕ → ℕ)
    (hevar : ∀ (x : EVar) (k : ℕ), F (Pattern.evar x) k = 0)
    (hsvar : ∀ (Y : SVar) (k : ℕ), F (Pattern.svar Y) k = 0)
    (hconst : ∀ (σ : Sig) (k : ℕ), F (Pattern.const σ) k = 0)
    (happl : ∀ (ψ χ : Pattern Sig) (k : ℕ), F (Pattern.appl ψ χ) k =
      if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then F ψ (k - 1) else F χ (k - ψ.expr.length - 1))
    (himp : ∀ (ψ χ : Pattern Sig) (k : ℕ), F (Pattern.imp ψ χ) k =
      if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then F ψ (k - 1) + 1 else F χ (k - ψ.expr.length - 1))
    (hex : ∀ (x : EVar) (ψ : Pattern Sig) (k : ℕ), F (Pattern.ex x ψ) k =
      if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else F ψ (k - 2))
    (hmu : ∀ (Z : SVar) (ψ : Pattern Sig) (k : ℕ), F (Pattern.mu Z ψ) k =
      if X = Z then 0
      else if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else F ψ (k - 2)) :
    F = negLeftCount X := by
  let g0 : { e : Expr Sig // IsAtomic e } → ℕ → ℕ := fun _ _ => 0
  let gAppl : (ℕ → ℕ) → (ℕ → ℕ) → Pattern Sig → Pattern Sig → ℕ → ℕ :=
    fun f g ψ χ k => if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then f (k - 1) else g (k - ψ.expr.length - 1)
  let gImp : (ℕ → ℕ) → (ℕ → ℕ) → Pattern Sig → Pattern Sig → ℕ → ℕ :=
    fun f g ψ χ k => if k = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k then 0
      else if k ≤ ψ.expr.length then f (k - 1) + 1 else g (k - ψ.expr.length - 1)
  let gEx : (ℕ → ℕ) → EVar → Pattern Sig → ℕ → ℕ :=
    fun f _ ψ k => if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else f (k - 2)
  let gMu : (ℕ → ℕ) → SVar → Pattern Sig → ℕ → ℕ :=
    fun f Z ψ k => if X = Z then 0
      else if k < 2 ∨ 2 + ψ.expr.length ≤ k then 0 else f (k - 2)
  obtain ⟨_, _, huniq⟩ :=
    Pattern.recursion_principle (Sig := Sig) (D := ℕ → ℕ) g0 gAppl gImp gEx gMu
  have hF := huniq F ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨Y, rfl⟩ | ⟨σ, rfl⟩
      · exact funext (hevar x)
      · exact funext (hsvar Y)
      · exact funext (hconst σ),
    fun ψ χ => funext (happl ψ χ), fun ψ χ => funext (himp ψ χ),
    fun x ψ => funext (hex x ψ), fun Z ψ => funext (hmu Z ψ)⟩
  have hN := huniq (negLeftCount X) ⟨fun e he => by
      rcases he with ⟨x, rfl⟩ | ⟨Y, rfl⟩ | ⟨σ, rfl⟩
      · exact funext (negLeftCount_evar X x)
      · exact funext (negLeftCount_svar X Y)
      · exact funext (negLeftCount_const X σ),
    fun ψ χ => funext (negLeftCount_appl X ψ χ), fun ψ χ => funext (negLeftCount_imp X ψ χ),
    fun x ψ => funext (negLeftCount_ex X x ψ), fun Z ψ => funext (negLeftCount_mu X Z ψ)⟩
  exact hF.trans hN.symm

private theorem negLeftCount_appl_left {X : SVar} {ψ χ : Pattern Sig} {k : ℕ}
    (hk : k < ψ.expr.length) : negLeftCount X (Pattern.appl ψ χ) (k + 1) = negLeftCount X ψ k := by
  simp only [negLeftCount_appl, show ¬ (k + 1 = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k + 1)
    by omega, show k + 1 ≤ ψ.expr.length by omega, ite_false, ite_true, Nat.add_sub_cancel]
private theorem negLeftCount_appl_right {X : SVar} {ψ χ : Pattern Sig} {k : ℕ}
    (hk : k < χ.expr.length) :
    negLeftCount X (Pattern.appl ψ χ) (k + 1 + ψ.expr.length) = negLeftCount X χ k := by
  simp only [negLeftCount_appl, show ¬ (k + 1 + ψ.expr.length = 0 ∨ 1 + ψ.expr.length +
    χ.expr.length ≤ k + 1 + ψ.expr.length) by omega, show ¬ (k + 1 + ψ.expr.length ≤
    ψ.expr.length) by omega, ite_false, show k + 1 + ψ.expr.length - ψ.expr.length - 1 = k by omega]
private theorem negLeftCount_imp_left {X : SVar} {ψ χ : Pattern Sig} {k : ℕ}
    (hk : k < ψ.expr.length) :
    negLeftCount X (Pattern.imp ψ χ) (k + 1) = negLeftCount X ψ k + 1 := by
  simp only [negLeftCount_imp, show ¬ (k + 1 = 0 ∨ 1 + ψ.expr.length + χ.expr.length ≤ k + 1)
    by omega, show k + 1 ≤ ψ.expr.length by omega, ite_false, ite_true, Nat.add_sub_cancel]
private theorem negLeftCount_imp_right {X : SVar} {ψ χ : Pattern Sig} {k : ℕ}
    (hk : k < χ.expr.length) :
    negLeftCount X (Pattern.imp ψ χ) (k + 1 + ψ.expr.length) = negLeftCount X χ k := by
  simp only [negLeftCount_imp, show ¬ (k + 1 + ψ.expr.length = 0 ∨ 1 + ψ.expr.length +
    χ.expr.length ≤ k + 1 + ψ.expr.length) by omega, show ¬ (k + 1 + ψ.expr.length ≤
    ψ.expr.length) by omega, ite_false, show k + 1 + ψ.expr.length - ψ.expr.length - 1 = k by omega]
private theorem negLeftCount_ex_shift {X : SVar} {x : EVar} {ψ : Pattern Sig} {k : ℕ}
    (hk : k < ψ.expr.length) : negLeftCount X (Pattern.ex x ψ) (k + 2) = negLeftCount X ψ k := by
  simp only [negLeftCount_ex, show ¬ (k + 2 < 2 ∨ 2 + ψ.expr.length ≤ k + 2) by omega,
    ite_false, Nat.add_sub_cancel]
private theorem negLeftCount_mu_shift {X Z : SVar} (h : X ≠ Z) {ψ : Pattern Sig} {k : ℕ}
    (hk : k < ψ.expr.length) : negLeftCount X (Pattern.mu Z ψ) (k + 2) = negLeftCount X ψ k := by
  simp only [negLeftCount_mu, h, show ¬ (k + 2 < 2 ∨ 2 + ψ.expr.length ≤ k + 2) by omega,
    ite_false, Nat.add_sub_cancel]

private theorem pos_negLeftCount_iff_impAt {ψ : Pattern Sig} {X : SVar} {r : ℕ}
    (hf : OccursFreeSVarAt ψ X r)
    (ih : ∀ {k}, OccursLeftAt ψ X k ↔ OccursFreeSVarAt ψ X k ∧ 0 < negLeftCount X ψ k) :
    0 < negLeftCount X ψ r ↔
      ∃ i ψ' χ', IsImplicationAt ψ i ψ' χ' ∧ i < r ∧ r ≤ i + ψ'.expr.length := by
  rw [show 0 < negLeftCount X ψ r ↔ OccursLeftAt ψ X r from
    ⟨fun h => ih.mpr ⟨hf, h⟩, fun h => (ih.mp h).2⟩, occursLeftAt_iff_impAt]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

private theorem occursLeftAt_bin_iff_pos {s : Sym Sig} (hs : s = .appl ∨ s = .imp)
    {ψ χ : Pattern Sig} (hhead : IsPattern (s :: (ψ.expr ++ χ.expr))) {X : SVar} {k : ℕ}
    (ih1 : ∀ {k}, OccursLeftAt ψ X k ↔ OccursFreeSVarAt ψ X k ∧ 0 < negLeftCount X ψ k)
    (ih2 : ∀ {k}, OccursLeftAt χ X k ↔ OccursFreeSVarAt χ X k ∧ 0 < negLeftCount X χ k) :
    OccursLeftAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ X k ↔
      OccursFreeSVarAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ X k ∧
        0 < negLeftCount X ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ k := by
  have hiff (hfree : OccursFreeSVarAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ X k) :
      (∃ i ψ' χ', IsImplicationAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ i ψ' χ' ∧
        i < k ∧ k ≤ i + ψ'.expr.length) ↔
      0 < negLeftCount X ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ k := by
    have hfree' : (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeSVarAt ψ X (k - 1)) ∨
        (1 + ψ.expr.length ≤ k ∧ OccursFreeSVarAt χ X (k - 1 - ψ.expr.length)) := by
      rcases hs with rfl | rfl <;>
        [exact occursFreeSVarAt_appl_iff.mp hfree; exact occursFreeSVarAt_imp_iff.mp hfree]
    rcases hfree' with ⟨_, hrψ, hfψ⟩ | ⟨_, hfχ⟩
    · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      have hfψ' : OccursFreeSVarAt ψ X r := by simpa only [Nat.add_sub_cancel] using hfψ
      rcases hs with rfl | rfl
      · rw [show (⟨.appl :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig) = Pattern.appl ψ χ from rfl,
          negLeftCount_appl_left (by omega), pos_negLeftCount_iff_impAt hfψ' ih1]
        refine ⟨fun ⟨i, ψ', χ', himp, _, _⟩ => ?_, fun ⟨m, ψ', χ', himp, _, _⟩ => ?_⟩
        · have hi0 : i ≠ 0 := by rintro rfl; rcases himp with ⟨_, _, _, _, _, h0, _⟩; simp at h0
          obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          exact ⟨m, ψ', χ', (isImplicationAt_bin_left_iff hhead (by omega)).mp himp,
            by omega, by omega⟩
        · exact ⟨m + 1, ψ', χ', (isImplicationAt_bin_left_iff hhead (by omega)).mpr himp,
            by omega, by omega⟩
      · rw [show (⟨.imp :: (ψ.expr ++ χ.expr), hhead⟩ : Pattern Sig) = Pattern.imp ψ χ from rfl,
          negLeftCount_imp_left (by omega)]
        exact ⟨fun _ => Nat.succ_pos _,
          fun _ => ⟨0, ψ, χ, isImplicationAt_imp_zero ψ χ, by omega, by omega⟩⟩
    · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 + ψ.expr.length := ⟨k - 1 - ψ.expr.length, by omega⟩
      have hfχ' : OccursFreeSVarAt χ X r := by
        simpa only [show r + 1 + ψ.expr.length - 1 - ψ.expr.length = r by omega] using hfχ
      have hr : r < χ.expr.length := occursFreeSVarAt_lt hfχ'
      have hnl : negLeftCount X ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ (r + 1 + ψ.expr.length) =
          negLeftCount X χ r := by rcases hs with rfl | rfl <;>
        [exact negLeftCount_appl_right hr; exact negLeftCount_imp_right hr]
      rw [hnl, pos_negLeftCount_iff_impAt hfχ' ih2]
      refine ⟨fun ⟨i, ψ', χ', himp, _, _⟩ => ?_, fun ⟨m, ψ', χ', himp, _, _⟩ => ?_⟩
      · have hi0 : i ≠ 0 := by
          rintro rfl; rcases hs with rfl | rfl
          · rcases himp with ⟨_, _, _, _, _, h0, _⟩; simp at h0
          · rcases isImplicationAt_unique himp (isImplicationAt_imp_zero ψ χ) with ⟨rfl, rfl⟩; omega
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        by_cases hm : m < ψ.expr.length
        · have hbd := isImplicationAt_bound ((isImplicationAt_bin_left_iff hhead hm).mp himp); omega
        · exact ⟨m - ψ.expr.length, ψ', χ',
            (isImplicationAt_bin_right_iff hhead (by omega)).mp himp, by omega, by omega⟩
      · refine ⟨m + ψ.expr.length + 1, ψ', χ',
          (isImplicationAt_bin_right_iff hhead (Nat.le_add_left _ _)).mpr ?_, by omega, by omega⟩
        simpa only [Nat.add_sub_cancel] using himp
  rw [occursLeftAt_iff_impAt]; exact and_congr_right hiff

private theorem occursLeftAt_binder_iff_pos {φ ψ : Pattern Sig} {s1 s2 : Sym Sig} {X : SVar} {k : ℕ}
    (hφ : φ.expr = s1 :: s2 :: ψ.expr) (hs1 : s1 ≠ .imp) (hs2 : s2 ≠ .imp)
    (hocc : OccursFreeSVarAt φ X k → 2 ≤ k ∧ OccursFreeSVarAt ψ X (k - 2))
    (hnl : OccursFreeSVarAt φ X k → ∀ r, r < ψ.expr.length →
      negLeftCount X φ (r + 2) = negLeftCount X ψ r)
    (ih : ∀ {k}, OccursLeftAt ψ X k ↔ OccursFreeSVarAt ψ X k ∧ 0 < negLeftCount X ψ k) :
    OccursLeftAt φ X k ↔ OccursFreeSVarAt φ X k ∧ 0 < negLeftCount X φ k := by
  have hiff (hfree : OccursFreeSVarAt φ X k) :
      (∃ i ψ' χ', IsImplicationAt φ i ψ' χ' ∧ i < k ∧ k ≤ i + ψ'.expr.length) ↔
        0 < negLeftCount X φ k := by
    obtain ⟨_, hfψ⟩ := hocc hfree; obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hfψ' : OccursFreeSVarAt ψ X r := by simpa only [Nat.add_sub_cancel] using hfψ
    rw [hnl hfree r (occursFreeSVarAt_lt hfψ'), pos_negLeftCount_iff_impAt hfψ' ih]
    refine ⟨fun ⟨i, ψ', χ', himp, _, _⟩ => ?_, fun ⟨m, ψ', χ', himp, _, _⟩ => ?_⟩
    · obtain ⟨_, himp'⟩ := (isImplicationAt_binder_iff hφ hs1 hs2).mp himp
      exact ⟨i - 2, ψ', χ', himp', by omega, by omega⟩
    · exact ⟨m + 2, ψ', χ', (isImplicationAt_binder_iff hφ hs1 hs2).mpr
        ⟨by omega, by simpa using himp⟩, by omega, by omega⟩
  rw [occursLeftAt_iff_impAt]; exact and_congr_right hiff

/-- A set variable occurs left at position `k` iff it occurs free at `k` with positive
`negLeftCount`. -/
theorem occursLeftAt_iff_pos_negLeftCount {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursLeftAt φ X k ↔ OccursFreeSVarAt φ X k ∧ 0 < negLeftCount X φ k := by
  induction φ using Pattern.ind generalizing k with
  | hevar _ | hsvar _ | hconst _ =>
    rw [occursLeftAt_iff_impAt]; simp only [negLeftCount_evar, negLeftCount_svar,
      negLeftCount_const, Nat.lt_irrefl, and_false, iff_false]
    rintro ⟨_, i, ψ', χ', ⟨_, _, _, _, hl, _⟩, _⟩; simp at hl; omega
  | happl ψ χ ih1 ih2 =>
    exact occursLeftAt_bin_iff_pos (Or.inl rfl) (Pattern.appl ψ χ).isPattern @ih1 @ih2
  | himp ψ χ ih1 ih2 =>
    exact occursLeftAt_bin_iff_pos (Or.inr rfl) (Pattern.imp ψ χ).isPattern @ih1 @ih2
  | hex x ψ ih =>
    exact occursLeftAt_binder_iff_pos (Pattern.ex_expr x ψ) (by simp) (by simp)
      occursFreeSVarAt_ex_iff.mp (fun _ _ hk => negLeftCount_ex_shift hk) @ih
  | hmu Z ψ ih =>
    exact occursLeftAt_binder_iff_pos (Pattern.mu_expr Z ψ) (by simp) (by simp)
      (fun h => (occursFreeSVarAt_mu_iff.mp h).2)
      (fun h _ hk => negLeftCount_mu_shift (occursFreeSVarAt_mu_iff.mp h).1 hk) @ih

end NegLeftCount

section PositiveAndNegativeOccurrences

variable {Sig : Type u}

/-- Set variable `X` occurs positively at the `k`-th place of `φ`
(`AML-language-positive.tex:111-112`). -/
def OccursPosAt (φ : Pattern Sig) (X : SVar) (k : ℕ) : Prop :=
  OccursFreeSVarAt φ X k ∧ Even (negLeftCount X φ k)
theorem occursPosAt_def (φ : Pattern Sig) (X : SVar) (k : ℕ) :
    OccursPosAt φ X k = (OccursFreeSVarAt φ X k ∧ Even (negLeftCount X φ k)) := by rw [OccursPosAt]
@[simp] theorem occursPosAt_iff {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursPosAt φ X k ↔ OccursFreeSVarAt φ X k ∧ Even (negLeftCount X φ k) := Iff.rfl
/-- Literal characterization matching "$N_L(\varphi, X, k) = 0$ or even". -/
theorem occursPosAt_iff_zero_or_even {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursPosAt φ X k ↔
      OccursFreeSVarAt φ X k ∧ (negLeftCount X φ k = 0 ∨ Even (negLeftCount X φ k)) :=
  ⟨fun ⟨hf, hev⟩ => ⟨hf, Or.inr hev⟩, fun ⟨hf, h⟩ => ⟨hf, h.elim (· ▸ Even.zero) id⟩⟩

/-- Set variable `X` occurs negatively at the `k`-th place of `φ`
(`AML-language-positive.tex:113-114`). -/
def OccursNegAt (φ : Pattern Sig) (X : SVar) (k : ℕ) : Prop :=
  OccursFreeSVarAt φ X k ∧ Odd (negLeftCount X φ k)
theorem occursNegAt_def (φ : Pattern Sig) (X : SVar) (k : ℕ) :
    OccursNegAt φ X k = (OccursFreeSVarAt φ X k ∧ Odd (negLeftCount X φ k)) := by rw [OccursNegAt]
@[simp] theorem occursNegAt_iff {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursNegAt φ X k ↔ OccursFreeSVarAt φ X k ∧ Odd (negLeftCount X φ k) := Iff.rfl

/-- Every free occurrence of `X` at `k` is either positive or negative. -/
theorem occursFreeSVarAt_iff_occursPosAt_or_occursNegAt {φ : Pattern Sig} {X : SVar} {k : ℕ} :
    OccursFreeSVarAt φ X k ↔ OccursPosAt φ X k ∨ OccursNegAt φ X k :=
  ⟨fun hf => (Nat.even_or_odd (negLeftCount X φ k)).elim
    (fun h => Or.inl ⟨hf, h⟩) (fun h => Or.inr ⟨hf, h⟩), fun h => h.elim (·.1) (·.1)⟩
/-- No position can be both a positive and a negative occurrence of `X`. -/
theorem not_occursPosAt_and_occursNegAt (φ : Pattern Sig) (X : SVar) (k : ℕ) :
    ¬ (OccursPosAt φ X k ∧ OccursNegAt φ X k) :=
  fun ⟨⟨_, hev⟩, ⟨_, hod⟩⟩ => Nat.not_even_iff_odd.mpr hod hev

/-- Pattern `φ` is positive in set variable `X`. -/
def IsPositiveIn (φ : Pattern Sig) (X : SVar) : Prop :=
  ¬ IsFreeSVar φ X ∨ ∀ k : ℕ, OccursFreeSVarAt φ X k → OccursPosAt φ X k
theorem isPositiveIn_def (φ : Pattern Sig) (X : SVar) :
    IsPositiveIn φ X = (¬ IsFreeSVar φ X ∨ ∀ k : ℕ, OccursFreeSVarAt φ X k → OccursPosAt φ X k) :=
  by rw [IsPositiveIn]
/-- Direct parity characterization of `IsPositiveIn`. -/
theorem isPositiveIn_iff {φ : Pattern Sig} {X : SVar} :
    IsPositiveIn φ X ↔ ∀ k : ℕ, OccursFreeSVarAt φ X k → Even (negLeftCount X φ k) :=
  ⟨fun h k hk => h.elim (fun hnf => absurd (isFreeSVar_iff_mem_freeSVar.mpr
    (occursFreeSVarAt_mem_freeSVar hk)) hnf) (fun hp => (hp k hk).2),
   fun h => Or.inr (fun k hk => ⟨hk, h k hk⟩)⟩

/-- Pattern `φ` is negative in set variable `X`. -/
def IsNegativeIn (φ : Pattern Sig) (X : SVar) : Prop :=
  ¬ IsFreeSVar φ X ∨ ∀ k : ℕ, OccursFreeSVarAt φ X k → OccursNegAt φ X k
theorem isNegativeIn_def (φ : Pattern Sig) (X : SVar) :
    IsNegativeIn φ X = (¬ IsFreeSVar φ X ∨ ∀ k : ℕ, OccursFreeSVarAt φ X k → OccursNegAt φ X k) :=
  by rw [IsNegativeIn]
/-- Direct parity characterization of `IsNegativeIn`. -/
theorem isNegativeIn_iff {φ : Pattern Sig} {X : SVar} :
    IsNegativeIn φ X ↔ ∀ k : ℕ, OccursFreeSVarAt φ X k → Odd (negLeftCount X φ k) :=
  ⟨fun h k hk => h.elim (fun hnf => absurd (isFreeSVar_iff_mem_freeSVar.mpr
    (occursFreeSVarAt_mem_freeSVar hk)) hnf) (fun hn => (hn k hk).2),
   fun h => Or.inr (fun k hk => ⟨hk, h k hk⟩)⟩

/-- Any pattern in which `X` does not occur free is positive in `X`. -/
theorem isPositiveIn_of_not_isFreeSVar {φ : Pattern Sig} {X : SVar} (h : ¬ IsFreeSVar φ X) :
    IsPositiveIn φ X := Or.inl h
/-- Any pattern in which `X` does not occur free is negative in `X`. -/
theorem isNegativeIn_of_not_isFreeSVar {φ : Pattern Sig} {X : SVar} (h : ¬ IsFreeSVar φ X) :
    IsNegativeIn φ X := Or.inl h
/-- Any pattern with `X ∉ freeSVar φ` is positive in `X`. -/
theorem isPositiveIn_of_not_mem_freeSVar {φ : Pattern Sig} {X : SVar} (h : X ∉ freeSVar φ) :
    IsPositiveIn φ X := isPositiveIn_of_not_isFreeSVar (h ∘ isFreeSVar_iff_mem_freeSVar.mp)
/-- Any pattern with `X ∉ freeSVar φ` is negative in `X`. -/
theorem isNegativeIn_of_not_mem_freeSVar {φ : Pattern Sig} {X : SVar} (h : X ∉ freeSVar φ) :
    IsNegativeIn φ X := isNegativeIn_of_not_isFreeSVar (h ∘ isFreeSVar_iff_mem_freeSVar.mp)

@[simp] theorem isPositiveIn_evar (x : EVar) (X : SVar) :
    IsPositiveIn (Pattern.evar x : Pattern Sig) X := isPositiveIn_of_not_mem_freeSVar (by simp)
@[simp] theorem isPositiveIn_svar (Y X : SVar) :
    IsPositiveIn (Pattern.svar Y : Pattern Sig) X := by rw [isPositiveIn_iff]; intro k _; simp
@[simp] theorem isPositiveIn_const (σ : Sig) (X : SVar) :
    IsPositiveIn (Pattern.const σ : Pattern Sig) X := isPositiveIn_of_not_mem_freeSVar (by simp)
/-- Every atomic pattern is positive in `X`. -/
theorem isPositiveIn_atomic {φ : Pattern Sig} (h : IsAtomic φ.expr) (X : SVar) :
    IsPositiveIn φ X := by
  cases φ using Pattern.ind with | hevar _ | hsvar _ | hconst _ => simp | _ => simp at h

@[simp] theorem isNegativeIn_evar (x : EVar) (X : SVar) :
    IsNegativeIn (Pattern.evar x : Pattern Sig) X := isNegativeIn_of_not_mem_freeSVar (by simp)
@[simp] theorem isNegativeIn_const (σ : Sig) (X : SVar) :
    IsNegativeIn (Pattern.const σ : Pattern Sig) X := isNegativeIn_of_not_mem_freeSVar (by simp)
@[simp] theorem isNegativeIn_svar (Y X : SVar) :
    IsNegativeIn (Pattern.svar Y : Pattern Sig) X ↔ Y ≠ X := by
  refine ⟨fun h heq => ?_, fun hne => isNegativeIn_of_not_mem_freeSVar (by simp [hne.symm])⟩
  subst heq; rw [isNegativeIn_iff] at h
  have hfree : OccursFreeSVarAt (Pattern.svar Y : Pattern Sig) Y 0 := occursFreeSVarAt_iff.mpr
    ⟨rfl, fun hb => by rcases occursBoundSVarAt_iff.mp hb with ⟨_, i, _, _, hik, _⟩; omega⟩
  have hod := h 0 hfree; simp at hod
/-- An atomic pattern is negative in `X` iff it is not `X`. -/
theorem isNegativeIn_atomic {φ : Pattern Sig} (h : IsAtomic φ.expr) (X : SVar) :
    IsNegativeIn φ X ↔ φ ≠ Pattern.svar X := by
  cases φ using Pattern.ind with
  | hevar _ | hconst _ => simp [Pattern.ext_iff]
  | hsvar _ => simp
  | _ => simp at h

private theorem forall_freeSVarAt_bin_iff {ψ χ φ : Pattern Sig} {X : SVar} {Pφ Pψ Pχ : ℕ → Prop}
    (hocc : ∀ k, OccursFreeSVarAt φ X k ↔
      (1 ≤ k ∧ k - 1 < ψ.expr.length ∧ OccursFreeSVarAt ψ X (k - 1)) ∨
      (1 + ψ.expr.length ≤ k ∧ OccursFreeSVarAt χ X (k - 1 - ψ.expr.length)))
    (hL : ∀ k, k < ψ.expr.length → (Pφ (k + 1) ↔ Pψ k))
    (hR : ∀ k, k < χ.expr.length → (Pφ (k + 1 + ψ.expr.length) ↔ Pχ k)) :
    (∀ k, OccursFreeSVarAt φ X k → Pφ k) ↔
      (∀ k, OccursFreeSVarAt ψ X k → Pψ k) ∧ (∀ k, OccursFreeSVarAt χ X k → Pχ k) := by
  refine ⟨fun h => ⟨fun k hk => ?_, fun k hk => ?_⟩, fun ⟨hψ, hχ⟩ k hk => ?_⟩
  · exact (hL k (occursFreeSVarAt_lt hk)).mp (h (k + 1) ((hocc _).mpr
      (Or.inl ⟨by omega, occursFreeSVarAt_lt hk, by simpa only [Nat.add_sub_cancel] using hk⟩)))
  · have hsub : k + 1 + ψ.expr.length - 1 - ψ.expr.length = k := by omega
    exact (hR k (occursFreeSVarAt_lt hk)).mp (h (k + 1 + ψ.expr.length)
      ((hocc _).mpr (Or.inr ⟨by omega, by simpa only [hsub] using hk⟩)))
  · rcases (hocc k).mp hk with ⟨_, hkψ, hf⟩ | ⟨_, hf⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; exact (hL m hkψ).mpr (hψ m hf)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + ψ.expr.length := ⟨k - 1 - ψ.expr.length, by omega⟩
      rw [show m + 1 + ψ.expr.length - 1 - ψ.expr.length = m by omega] at hf
      exact (hR m (occursFreeSVarAt_lt hf)).mpr (hχ m hf)

private theorem forall_freeSVarAt_shift2_iff {ψ φ : Pattern Sig} {X : SVar} {Pφ Pψ : ℕ → Prop}
    (hocc : ∀ k, OccursFreeSVarAt φ X k ↔ 2 ≤ k ∧ OccursFreeSVarAt ψ X (k - 2))
    (hS : ∀ k, k < ψ.expr.length → (Pφ (k + 2) ↔ Pψ k)) :
    (∀ k, OccursFreeSVarAt φ X k → Pφ k) ↔ (∀ k, OccursFreeSVarAt ψ X k → Pψ k) := by
  refine ⟨fun h k hk => (hS k (occursFreeSVarAt_lt hk)).mp (h (k + 2)
      ((hocc _).mpr ⟨by omega, by simpa only [Nat.add_sub_cancel] using hk⟩)), fun h k hk => ?_⟩
  rcases (hocc k).mp hk with ⟨_, hf⟩; obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact (hS m (occursFreeSVarAt_lt hf)).mpr (h m hf)

@[simp] theorem isPositiveIn_appl (ψ χ : Pattern Sig) (X : SVar) :
    IsPositiveIn (Pattern.appl ψ χ) X ↔ IsPositiveIn ψ X ∧ IsPositiveIn χ X := by
  simp only [isPositiveIn_iff]; exact forall_freeSVarAt_bin_iff (fun _ => occursFreeSVarAt_appl_iff)
    (fun _ hk => by rw [negLeftCount_appl_left hk]) (fun _ hk => by rw [negLeftCount_appl_right hk])
@[simp] theorem isNegativeIn_appl (ψ χ : Pattern Sig) (X : SVar) :
    IsNegativeIn (Pattern.appl ψ χ) X ↔ IsNegativeIn ψ X ∧ IsNegativeIn χ X := by
  simp only [isNegativeIn_iff]; exact forall_freeSVarAt_bin_iff (fun _ => occursFreeSVarAt_appl_iff)
    (fun _ hk => by rw [negLeftCount_appl_left hk]) (fun _ hk => by rw [negLeftCount_appl_right hk])
@[simp] theorem isPositiveIn_imp (ψ χ : Pattern Sig) (X : SVar) :
    IsPositiveIn (Pattern.imp ψ χ) X ↔ IsNegativeIn ψ X ∧ IsPositiveIn χ X := by
  simp only [isPositiveIn_iff, isNegativeIn_iff]; exact forall_freeSVarAt_bin_iff
    (fun _ => occursFreeSVarAt_imp_iff) (fun _ hk => by rw [negLeftCount_imp_left hk,
      Nat.even_add_one, Nat.not_even_iff_odd]) (fun _ hk => by rw [negLeftCount_imp_right hk])
@[simp] theorem isNegativeIn_imp (ψ χ : Pattern Sig) (X : SVar) :
    IsNegativeIn (Pattern.imp ψ χ) X ↔ IsPositiveIn ψ X ∧ IsNegativeIn χ X := by
  simp only [isNegativeIn_iff, isPositiveIn_iff]; exact forall_freeSVarAt_bin_iff
    (fun _ => occursFreeSVarAt_imp_iff) (fun _ hk => by rw [negLeftCount_imp_left hk,
      Nat.odd_add_one, Nat.not_odd_iff_even]) (fun _ hk => by rw [negLeftCount_imp_right hk])
@[simp] theorem isPositiveIn_ex (x : EVar) (ψ : Pattern Sig) (X : SVar) :
    IsPositiveIn (Pattern.ex x ψ) X ↔ IsPositiveIn ψ X := by
  simp only [isPositiveIn_iff]; exact forall_freeSVarAt_shift2_iff
    (fun _ => occursFreeSVarAt_ex_iff) (fun _ hk => by rw [negLeftCount_ex_shift hk])
@[simp] theorem isNegativeIn_ex (x : EVar) (ψ : Pattern Sig) (X : SVar) :
    IsNegativeIn (Pattern.ex x ψ) X ↔ IsNegativeIn ψ X := by
  simp only [isNegativeIn_iff]; exact forall_freeSVarAt_shift2_iff
    (fun _ => occursFreeSVarAt_ex_iff) (fun _ hk => by rw [negLeftCount_ex_shift hk])
@[simp] theorem isPositiveIn_mu_self (X : SVar) (ψ : Pattern Sig) :
    IsPositiveIn (Pattern.mu X ψ) X := isPositiveIn_of_not_mem_freeSVar (by simp)
@[simp] theorem isNegativeIn_mu_self (X : SVar) (ψ : Pattern Sig) :
    IsNegativeIn (Pattern.mu X ψ) X := isNegativeIn_of_not_mem_freeSVar (by simp)
@[simp] theorem isPositiveIn_mu_ne {Z X : SVar} (h : Z ≠ X) (ψ : Pattern Sig) :
    IsPositiveIn (Pattern.mu Z ψ) X ↔ IsPositiveIn ψ X := by
  simp only [isPositiveIn_iff]; exact forall_freeSVarAt_shift2_iff
    (fun _ => by rw [occursFreeSVarAt_mu_iff]; simp [h.symm])
    (fun _ hk => by rw [negLeftCount_mu_shift h.symm hk])
@[simp] theorem isNegativeIn_mu_ne {Z X : SVar} (h : Z ≠ X) (ψ : Pattern Sig) :
    IsNegativeIn (Pattern.mu Z ψ) X ↔ IsNegativeIn ψ X := by
  simp only [isNegativeIn_iff]; exact forall_freeSVarAt_shift2_iff
    (fun _ => by rw [occursFreeSVarAt_mu_iff]; simp [h.symm])
    (fun _ hk => by rw [negLeftCount_mu_shift h.symm hk])

/-- General recursion equation for positivity under $\mu Z.\,\psi$. -/
theorem isPositiveIn_mu (Z X : SVar) (ψ : Pattern Sig) :
    IsPositiveIn (Pattern.mu Z ψ) X ↔ Z = X ∨ IsPositiveIn ψ X := by
  rcases eq_or_ne Z X with rfl | hne <;> simp [*]
/-- General recursion equation for negativity under $\mu Z.\,\psi$. -/
theorem isNegativeIn_mu (Z X : SVar) (ψ : Pattern Sig) :
    IsNegativeIn (Pattern.mu Z ψ) X ↔ Z = X ∨ IsNegativeIn ψ X := by
  rcases eq_or_ne Z X with rfl | hne <;> simp [*]

/-- Uniqueness of any pair of predicates satisfying the recursive equations for positivity and
negativity. -/
theorem isPositiveIn_isNegativeIn_unique (X : SVar) (P N : Pattern Sig → Prop)
    (hP_atom : ∀ φ : Pattern Sig, IsAtomic φ.expr → P φ)
    (hP_appl : ∀ ψ χ : Pattern Sig, P (Pattern.appl ψ χ) ↔ P ψ ∧ P χ)
    (hP_imp : ∀ ψ χ : Pattern Sig, P (Pattern.imp ψ χ) ↔ N ψ ∧ P χ)
    (hP_ex : ∀ (x : EVar) (ψ : Pattern Sig), P (Pattern.ex x ψ) ↔ P ψ)
    (hP_mu_self : ∀ ψ : Pattern Sig, P (Pattern.mu X ψ))
    (hP_mu_ne : ∀ (Z : SVar) (ψ : Pattern Sig), Z ≠ X → (P (Pattern.mu Z ψ) ↔ P ψ))
    (hN_atom : ∀ φ : Pattern Sig, IsAtomic φ.expr → (N φ ↔ φ ≠ Pattern.svar X))
    (hN_appl : ∀ ψ χ : Pattern Sig, N (Pattern.appl ψ χ) ↔ N ψ ∧ N χ)
    (hN_imp : ∀ ψ χ : Pattern Sig, N (Pattern.imp ψ χ) ↔ P ψ ∧ N χ)
    (hN_ex : ∀ (x : EVar) (ψ : Pattern Sig), N (Pattern.ex x ψ) ↔ N ψ)
    (hN_mu_self : ∀ ψ : Pattern Sig, N (Pattern.mu X ψ))
    (hN_mu_ne : ∀ (Z : SVar) (ψ : Pattern Sig), Z ≠ X → (N (Pattern.mu Z ψ) ↔ N ψ)) :
    ∀ φ : Pattern Sig, (P φ ↔ IsPositiveIn φ X) ∧ (N φ ↔ IsNegativeIn φ X) := by
  have hat {ψ : Pattern Sig} (ha : IsAtomic ψ.expr) :
      (P ψ ↔ IsPositiveIn ψ X) ∧ (N ψ ↔ IsNegativeIn ψ X) :=
    ⟨⟨fun _ => isPositiveIn_atomic ha X, fun _ => hP_atom ψ ha⟩,
     by rw [hN_atom ψ ha, isNegativeIn_atomic ha]⟩
  intro φ; induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => exact hat (by simp)
  | happl ψ χ ih1 ih2 =>
    simp only [hP_appl, hN_appl, isPositiveIn_appl, isNegativeIn_appl, ih1.1, ih2.1, ih1.2, ih2.2,
      and_self]
  | himp ψ χ ih1 ih2 =>
    simp only [hP_imp, hN_imp, isPositiveIn_imp, isNegativeIn_imp, ih1.1, ih2.1, ih1.2, ih2.2,
      and_self]
  | hex x ψ ih => simp only [hP_ex, hN_ex, isPositiveIn_ex, isNegativeIn_ex, ih.1, ih.2, and_self]
  | hmu Z ψ ih =>
    rcases eq_or_ne Z X with rfl | hne
    · exact ⟨⟨fun _ => isPositiveIn_mu_self Z ψ, fun _ => hP_mu_self ψ⟩,
        ⟨fun _ => isNegativeIn_mu_self Z ψ, fun _ => hN_mu_self ψ⟩⟩
    · rw [hP_mu_ne Z ψ hne, hN_mu_ne Z ψ hne, isPositiveIn_mu_ne hne, isNegativeIn_mu_ne hne,
        ih.1, ih.2]; exact ⟨Iff.rfl, Iff.rfl⟩

end PositiveAndNegativeOccurrences

section PositivityExamples

variable {Sig : Type u}

/-- Example 1 (`AML-language-positive.tex:136-137`): `X → (X → ⊥)` has `negLeftCount` equal
to `1` at indices `1` and `3`, and is negative (and not positive) in `X`. -/
theorem example_neg_double_imp (X : SVar) :
    let bot : Pattern Sig := Pattern.mu 0 (Pattern.svar 0)
    let φ : Pattern Sig := Pattern.imp (Pattern.svar X) (Pattern.imp (Pattern.svar X) bot)
    negLeftCount X φ 1 = 1 ∧ negLeftCount X φ 3 = 1 ∧ IsNegativeIn φ X ∧ ¬ IsPositiveIn φ X := by
  let bot : Pattern Sig := Pattern.mu 0 (Pattern.svar 0)
  have hlt : 1 < (Pattern.imp (Pattern.svar X) bot).expr.length := by simp [Pattern.imp_expr]
  refine ⟨?_, ?_, by simp [isNegativeIn_mu, eq_or_ne], by simp⟩
  · change negLeftCount X _ (0 + 1) = 1; rw [negLeftCount_imp_left (by simp), negLeftCount_svar]
  · change negLeftCount X _ (1 + 1 + (Pattern.svar X : Pattern Sig).expr.length) = 1
    rw [negLeftCount_imp_right hlt, negLeftCount_imp_left (by simp : 0 < _), negLeftCount_svar]

/-- Example 2 (`AML-language-positive.tex:138-139`): `(X → ⊥) → ⊥` has `negLeftCount` equal
to `2` at index `2`, and is positive (and not negative) in `X`. -/
theorem example_pos_imp_left (X : SVar) :
    let bot : Pattern Sig := Pattern.mu 0 (Pattern.svar 0)
    let φ : Pattern Sig := Pattern.imp (Pattern.imp (Pattern.svar X) bot) bot
    negLeftCount X φ 2 = 2 ∧ IsPositiveIn φ X ∧ ¬ IsNegativeIn φ X := by
  let bot : Pattern Sig := Pattern.mu 0 (Pattern.svar 0)
  have hlt : 1 < (Pattern.imp (Pattern.svar X) bot).expr.length := by simp [Pattern.imp_expr]
  refine ⟨?_, by simp [isPositiveIn_mu, isNegativeIn_mu, eq_or_ne], by simp⟩
  change negLeftCount X _ (1 + 1) = 2
  rw [negLeftCount_imp_left hlt, negLeftCount_imp_left (by simp : 0 < _), negLeftCount_svar]

/-- Example 3 (`AML-language-positive.tex:140`): `(X → (X → ⊥)) · ((X → ⊥) → ⊥)` is neither
positive nor negative in `X`. -/
theorem example_neither_pos_nor_neg (X : SVar) :
    let bot : Pattern Sig := Pattern.mu 0 (Pattern.svar 0)
    let φ₁ : Pattern Sig := Pattern.imp (Pattern.svar X) (Pattern.imp (Pattern.svar X) bot)
    let φ₂ : Pattern Sig := Pattern.imp (Pattern.imp (Pattern.svar X) bot) bot
    let φ : Pattern Sig := Pattern.appl φ₁ φ₂
    ¬ IsPositiveIn φ X ∧ ¬ IsNegativeIn φ X := by simp

end PositivityExamples

end Papers.arxiv_2506_10088
