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
public import Papers.arxiv_2506_10088.Variables

import Mathlib.Data.List.Basic

/-!
# Positional Binder Spans and Structural Bound-Variable Predicates in AML

This module provides structural characterizations of positional quantifiers (`IsQuantifierOnAt`),
binders (`IsBinderOnAt`), and bound variable predicates (`BoundEVar` and `BoundSVar`, which are
`abbrev`s for `IsBoundEVar` and `IsBoundSVar` from `Variables.lean`) needed for substitutability
and capture-avoiding substitution in Sections 2.4 and 2.6–2.8 of Laurenţiu Leuştean,
*Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard Lean axioms.

## Source correspondence

- `AML-language-free-bound.tex`:
  `IsHeadSpanAt`, `BoundEVar`, `BoundSVar`, `boundEVar_iff_exists_isQuantifierOnAt`,
  `boundSVar_iff_exists_isBinderOnAt`.
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section BinderSpans

variable {Sig : Type u}

theorem freeEVar_subset_occEVar {φ : Pattern Sig} : freeEVar φ ⊆ occEVar φ :=
  fun _ hx => isFreeEVar_subset_occEVar (isFreeEVar_iff_mem_freeEVar.mpr hx)

theorem freeSVar_subset_occSVar {φ : Pattern Sig} : freeSVar φ ⊆ occSVar φ :=
  fun _ hX => isFreeSVar_subset_occSVar (isFreeSVar_iff_mem_freeSVar.mpr hX)

/-- Generic binder-span predicate unifying `IsQuantifierOnAt` and `IsBinderOnAt`. -/
def IsHeadSpanAt (φ : Pattern Sig) (sym0 sym1 : Sym Sig)
    (i : ℕ) (θ : Pattern Sig) : Prop :=
  ∃ j : ℕ, i < j ∧ j < φ.expr.length ∧
    φ.expr[i]? = some sym0 ∧ φ.expr[i + 1]? = some sym1 ∧
    Pattern.subexpr φ.expr i j = θ.expr

theorem isHeadSpanAt_iff {φ : Pattern Sig} {sym0 sym1 : Sym Sig}
    {i : ℕ} {θ : Pattern Sig} :
    IsHeadSpanAt φ sym0 sym1 i θ ↔
      ∃ j : ℕ, i < j ∧ j < φ.expr.length ∧
        φ.expr[i]? = some sym0 ∧ φ.expr[i + 1]? = some sym1 ∧
        Pattern.subexpr φ.expr i j = θ.expr :=
  Iff.rfl

theorem isQuantifierOnAt_iff_isHeadSpanAt {φ θ : Pattern Sig} {z : EVar} {i : ℕ} :
    IsQuantifierOnAt φ z i θ ↔ IsHeadSpanAt φ .ex (.evar z) i θ := by
  rw [isQuantifierOnAt_iff, isHeadSpanAt_iff]

theorem isBinderOnAt_iff_isHeadSpanAt {φ θ : Pattern Sig} {Z : SVar} {i : ℕ} :
    IsBinderOnAt φ Z i θ ↔ IsHeadSpanAt φ .mu (.svar Z) i θ := by
  rw [isBinderOnAt_iff, isHeadSpanAt_iff]

theorem isHeadSpanAt_singleton {s sym0 sym1 : Sym Sig} (hs : IsPattern [s])
    {i : ℕ} {θ : Pattern Sig} : ¬ IsHeadSpanAt ⟨[s], hs⟩ sym0 sym1 i θ := by
  rw [isHeadSpanAt_iff]; rintro ⟨j, hij, hj, _⟩; simp at hj; omega

theorem isHeadSpanAt_bin {s sym0 sym1 : Sym Sig} (hs : s ≠ sym0)
    {ψ χ : Pattern Sig} (hhead : IsPattern (s :: (ψ.expr ++ χ.expr)))
    {P : Pattern Sig → Prop} :
    (∀ i θ, IsHeadSpanAt ⟨s :: (ψ.expr ++ χ.expr), hhead⟩ sym0 sym1 i θ → P θ) ↔
      (∀ i θ, IsHeadSpanAt ψ sym0 sym1 i θ → P θ) ∧
      (∀ i θ, IsHeadSpanAt χ sym0 sym1 i θ → P θ) := by
  simp only [isHeadSpanAt_iff]
  constructor
  · intro h
    refine ⟨fun i θ ⟨j, hij, hj, h0, h1, hsub⟩ => h (i + 1) θ ⟨j + 1, by omega, by simp; omega,
      ?_, ?_, ?_⟩, fun i θ ⟨j, hij, hj, h0, h1, hsub⟩ => h (i + 1 + ψ.expr.length) θ
      ⟨j + 1 + ψ.expr.length, by omega, by simp; omega, ?_, ?_, ?_⟩⟩
    · change (ψ.expr ++ χ.expr)[i]? = some sym0; rwa [List.getElem?_append_left (by omega)]
    · change (ψ.expr ++ χ.expr)[i + 1]? = some sym1; rwa [List.getElem?_append_left (by omega)]
    · change Pattern.subexpr ((s :: ψ.expr) ++ χ.expr) (i + 1) (j + 1) = θ.expr
      rw [Pattern.subexpr_take_left (by omega) (by simp; omega)]
      change Pattern.subexpr ([s] ++ ψ.expr) (i + 1) (j + 1) = θ.expr
      rw [Pattern.subexpr_shift_add (by simp) (by omega)]; simpa using hsub
    · rw [Nat.add_right_comm]
      change (ψ.expr ++ χ.expr)[i + ψ.expr.length]? = some sym0
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact h0
    · change (ψ.expr ++ χ.expr)[i + 1 + ψ.expr.length]? = some sym1
      rw [List.getElem?_append_right (by omega),
        show i + 1 + ψ.expr.length - ψ.expr.length = i + 1 by omega]; exact h1
    · change Pattern.subexpr ((s :: ψ.expr) ++ χ.expr)
        (i + 1 + ψ.expr.length) (j + 1 + ψ.expr.length) = θ.expr
      rw [Pattern.subexpr_shift_add (a := s :: ψ.expr) (by simp; omega) (by omega)]
      rw [show i + 1 + ψ.expr.length - (s :: ψ.expr).length = i by simp; omega,
        show j + 1 + ψ.expr.length - (s :: ψ.expr).length = j by simp; omega]
      exact hsub
  · rintro ⟨hψ, hχ⟩ i θ ⟨j, hij, hj, h0, h1, hsub⟩
    have hi0 : i ≠ 0 := by
      rintro rfl; simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; exact hs h0
    by_cases hiψ : i - 1 < ψ.expr.length
    · have hjle : j ≤ ψ.expr.length := by
        have hpat : IsPattern (Pattern.subexpr (ψ.expr ++ χ.expr) (i - 1) (j - 1)) := by
          have := Pattern.subexpr_shift_add (a := [s]) (b := ψ.expr ++ χ.expr)
            (i := i) (j := j) (by simp; omega) (by omega)
          simp only [List.length_singleton] at this
          change Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j = θ.expr at hsub
          rw [this] at hsub; exact hsub ▸ θ.isPattern
        have := subexpr_isPattern_no_cross hiψ (by omega) (by simp at hj ⊢; omega) hpat; omega
      refine hψ (i - 1) θ ⟨j - 1, by omega, by omega, ?_, ?_, ?_⟩
      · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some sym0 at h0
        rwa [List.getElem?_append_left (by omega)] at h0
      · change (ψ.expr ++ χ.expr)[i]? = some sym1 at h1
        rw [List.getElem?_append_left (by omega)] at h1; rwa [show i - 1 + 1 = i by omega]
      · change Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j = θ.expr at hsub
        rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hsub
        simp only [List.length_singleton] at hsub
        rwa [Pattern.subexpr_take_left (by omega) (by omega)] at hsub
    · refine hχ (i - 1 - ψ.expr.length) θ ⟨j - 1 - ψ.expr.length, by omega,
          by simp at hj; omega, ?_, ?_, ?_⟩
      · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m]? = some sym0 at h0
        rw [List.getElem?_append_right (by omega)] at h0; simpa using h0
      · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩
        change (ψ.expr ++ χ.expr)[m + 1]? = some sym1 at h1
        rw [List.getElem?_append_right (by omega)] at h1
        have hidx : m + 1 - ψ.expr.length = m - ψ.expr.length + 1 := by omega
        simpa [Nat.succ_sub_one, hidx] using h1
      · change Pattern.subexpr ([s] ++ (ψ.expr ++ χ.expr)) i j = θ.expr at hsub
        rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hsub
        simp only [List.length_singleton] at hsub
        rwa [Pattern.subexpr_shift_add (by omega) (by omega)] at hsub

theorem isHeadSpanAt_binder {s1 s2 sym0 sym1 : Sym Sig} (hs2 : s2 ≠ sym0)
    {ψ : Pattern Sig} (hhead : IsPattern (s1 :: s2 :: ψ.expr)) {P : Pattern Sig → Prop} :
    (∀ i θ, IsHeadSpanAt ⟨s1 :: s2 :: ψ.expr, hhead⟩ sym0 sym1 i θ → P θ) ↔
      (s1 = sym0 → s2 = sym1 → P ⟨s1 :: s2 :: ψ.expr, hhead⟩) ∧
      (∀ i θ, IsHeadSpanAt ψ sym0 sym1 i θ → P θ) := by
  have hpos : 0 < (⟨s1 :: s2 :: ψ.expr, hhead⟩ : Pattern Sig).expr.length := by simp
  simp only [isHeadSpanAt_iff]
  constructor
  · intro h
    refine ⟨fun hs1 hs1' => ?_, fun i θ ⟨j, hij, hj, h0, h1, hsub⟩ => h (i + 2) θ
        ⟨j + 2, by omega, by simp; omega, by simpa using h0, by simpa using h1, ?_⟩⟩
    · refine h 0 ⟨s1 :: s2 :: ψ.expr, hhead⟩ ⟨(s1 :: s2 :: ψ.expr).length - 1, by simp, by simp,
        by simp [hs1], by simp [hs1'], Pattern.subexpr_full hpos⟩
    · change Pattern.subexpr ([s1, s2] ++ ψ.expr) (i + 2) (j + 2) = θ.expr
      rw [Pattern.subexpr_shift_add (by simp) (by omega)]; simpa using hsub
  · rintro ⟨h0, hψ⟩ i θ ⟨j, hij, hj, hs0, hs1, hsub⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hs0 hs1
      have hθ : θ = ⟨s1 :: s2 :: ψ.expr, hhead⟩ := by
        apply Pattern.ext
        by_cases hj1 : j + 1 = (s1 :: s2 :: ψ.expr).length
        · have hjm : j = (s1 :: s2 :: ψ.expr).length - 1 := by omega
          rw [← hsub, hjm]; exact Pattern.subexpr_full hpos
        · exfalso
          have hj_lt_len : j + 1 < (s1 :: s2 :: ψ.expr).length := by
            change j < (s1 :: s2 :: ψ.expr).length at hj; omega
          have hjlt : j < (s1 :: s2 :: ψ.expr).length - 1 := by omega
          have htake : (s1 :: s2 :: ψ.expr).take (j + 1) = θ.expr := by
            rw [← hsub, ← Pattern.subexpr_prefix_of_lt (Nat.zero_le j) hjlt,
              Pattern.subexpr_full hpos, Nat.sub_zero]
          exact Pattern.not_isPattern_take (φ := ⟨s1 :: s2 :: ψ.expr, hhead⟩) (k := j + 1)
            (by omega) hj_lt_len (htake ▸ θ.isPattern)
      rw [hθ]; exact h0 hs0 hs1
    · have hi1 : i ≠ 1 := by
        rintro rfl
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs0
        exact hs2 hs0
      have hi2 : 2 ≤ i := by omega
      refine hψ (i - 2) θ ⟨j - 2, by omega, by simp at hj; omega, ?_, ?_, ?_⟩
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; simpa using hs0
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; simpa [Nat.add_assoc] using hs1
      · change Pattern.subexpr ([s1, s2] ++ ψ.expr) i j = θ.expr at hsub
        rw [Pattern.subexpr_shift_add (by simp; omega) (by omega)] at hsub; simpa using hsub

/-- Element variable `x` occurs bound at some position of `φ`
(`AML-language-free-bound.tex:15-16`). -/
abbrev BoundEVar (φ : Pattern Sig) (x : EVar) : Prop :=
  IsBoundEVar φ x

theorem boundEVar_def (φ : Pattern Sig) (x : EVar) :
    BoundEVar φ x = ∃ k : ℕ, OccursBoundEVarAt φ x k := by rw [BoundEVar, isBoundEVar_def]

/-- Set variable `X` occurs bound at some position of `φ`
(`AML-language-free-bound.tex:34-35`). -/
abbrev BoundSVar (φ : Pattern Sig) (X : SVar) : Prop :=
  IsBoundSVar φ X

theorem boundSVar_def (φ : Pattern Sig) (X : SVar) :
    BoundSVar φ X = ∃ k : ℕ, OccursBoundSVarAt φ X k := by rw [BoundSVar, isBoundSVar_def]

theorem isQuantifierOnAt_boundEVar {φ θ : Pattern Sig} {z : EVar} {i : ℕ}
    (h : IsQuantifierOnAt φ z i θ) : BoundEVar φ z := by
  rw [isQuantifierOnAt_iff] at h
  obtain ⟨j, hij, hj, hex, hx, hsub⟩ := h
  exact isBoundEVar_iff.mpr ⟨i + 1, occursBoundEVarAt_iff.mpr ⟨hx, i, j, θ, by omega, by omega,
    isQuantifierOnAt_iff.mpr ⟨j, hij, hj, hex, hx, hsub⟩, hsub⟩⟩

theorem isBinderOnAt_boundSVar {φ θ : Pattern Sig} {Z : SVar} {i : ℕ}
    (h : IsBinderOnAt φ Z i θ) : BoundSVar φ Z := by
  rw [isBinderOnAt_iff] at h
  obtain ⟨j, hij, hj, hmu, hX, hsub⟩ := h
  exact isBoundSVar_iff.mpr ⟨i + 1, occursBoundSVarAt_iff.mpr ⟨hX, i, j, θ, by omega, by omega,
    isBinderOnAt_iff.mpr ⟨j, hij, hj, hmu, hX, hsub⟩, hsub⟩⟩

theorem boundEVar_iff_exists_isQuantifierOnAt {φ : Pattern Sig} {x : EVar} :
    BoundEVar φ x ↔ ∃ (i : ℕ) (θ : Pattern Sig), IsQuantifierOnAt φ x i θ := by
  constructor
  · intro h; obtain ⟨k, hocc⟩ := isBoundEVar_iff.mp h
    rw [occursBoundEVarAt_iff] at hocc
    rcases hocc with ⟨_, i, _, θ, _, _, hq, _⟩; exact ⟨i, θ, hq⟩
  · rintro ⟨i, θ, hq⟩; exact isQuantifierOnAt_boundEVar hq

theorem boundSVar_iff_exists_isBinderOnAt {φ : Pattern Sig} {X : SVar} :
    BoundSVar φ X ↔ ∃ (i : ℕ) (θ : Pattern Sig), IsBinderOnAt φ X i θ := by
  constructor
  · intro h; obtain ⟨k, hocc⟩ := isBoundSVar_iff.mp h
    rw [occursBoundSVarAt_iff] at hocc
    rcases hocc with ⟨_, i, _, θ, _, _, hb, _⟩; exact ⟨i, θ, hb⟩
  · rintro ⟨i, θ, hb⟩; exact isBinderOnAt_boundSVar hb

@[simp] theorem boundEVar_evar (w x : EVar) :
    BoundEVar (Pattern.evar w : Pattern Sig) x ↔ False := by
  rw [boundEVar_iff_exists_isQuantifierOnAt, iff_false]
  rintro ⟨i, θ, hq⟩; rw [isQuantifierOnAt_iff_isHeadSpanAt] at hq
  exact isHeadSpanAt_singleton (isPattern_evar w) hq

@[simp] theorem boundEVar_svar (W : SVar) (x : EVar) :
    BoundEVar (Pattern.svar W : Pattern Sig) x ↔ False := by
  rw [boundEVar_iff_exists_isQuantifierOnAt, iff_false]
  rintro ⟨i, θ, hq⟩; rw [isQuantifierOnAt_iff_isHeadSpanAt] at hq
  exact isHeadSpanAt_singleton (isPattern_svar W) hq

@[simp] theorem boundEVar_const (σ : Sig) (x : EVar) :
    BoundEVar (Pattern.const σ : Pattern Sig) x ↔ False := by
  rw [boundEVar_iff_exists_isQuantifierOnAt, iff_false]
  rintro ⟨i, θ, hq⟩; rw [isQuantifierOnAt_iff_isHeadSpanAt] at hq
  exact isHeadSpanAt_singleton (isPattern_const σ) hq

@[simp] theorem boundEVar_appl_iff {ψ χ : Pattern Sig} {x : EVar} :
    BoundEVar (Pattern.appl ψ χ) x ↔ BoundEVar ψ x ∨ BoundEVar χ x := by
  simp only [boundEVar_iff_exists_isQuantifierOnAt, isQuantifierOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_bin (sym0 := .ex) (sym1 := .evar x) (by simp)
    (Pattern.appl ψ χ).isPattern (P := fun _ => False)
  simp only [imp_false] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.appl ψ χ) .ex (.evar x) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hq⟩; by_contra hno
    exact (h.mpr ⟨fun i' θ' h' => hno (Or.inl ⟨i', θ', h'⟩),
      fun i' θ' h' => hno (Or.inr ⟨i', θ', h'⟩)⟩) i θ hq
  · rintro (⟨i, θ, hq⟩ | ⟨i, θ, hq⟩) <;> by_contra hno
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).1 i θ hq
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).2 i θ hq

@[simp] theorem boundEVar_imp_iff {ψ χ : Pattern Sig} {x : EVar} :
    BoundEVar (Pattern.imp ψ χ) x ↔ BoundEVar ψ x ∨ BoundEVar χ x := by
  simp only [boundEVar_iff_exists_isQuantifierOnAt, isQuantifierOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_bin (sym0 := .ex) (sym1 := .evar x) (by simp)
    (Pattern.imp ψ χ).isPattern (P := fun _ => False)
  simp only [imp_false] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.imp ψ χ) .ex (.evar x) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hq⟩; by_contra hno
    exact (h.mpr ⟨fun i' θ' h' => hno (Or.inl ⟨i', θ', h'⟩),
      fun i' θ' h' => hno (Or.inr ⟨i', θ', h'⟩)⟩) i θ hq
  · rintro (⟨i, θ, hq⟩ | ⟨i, θ, hq⟩) <;> by_contra hno
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).1 i θ hq
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).2 i θ hq

@[simp] theorem boundEVar_ex_iff {w : EVar} {ψ : Pattern Sig} {x : EVar} :
    BoundEVar (Pattern.ex w ψ) x ↔ x = w ∨ BoundEVar ψ x := by
  simp only [boundEVar_iff_exists_isQuantifierOnAt, isQuantifierOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_binder (s1 := .ex) (s2 := .evar w) (sym0 := .ex) (sym1 := .evar x)
    (by simp) (Pattern.ex w ψ).isPattern (P := fun _ => False)
  simp only [imp_false, true_implies, Sym.evar.injEq] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.ex w ψ) .ex (.evar x) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hq⟩
    by_cases hwx : x = w
    · exact Or.inl hwx
    · right; by_contra hno
      exact (h.mpr ⟨fun h' => hwx h'.symm, fun i' θ' h' => hno ⟨i', θ', h'⟩⟩) i θ hq
  · rintro (rfl | ⟨i, θ, hq⟩)
    · by_contra hno; exact (h.mp (fun i θ h' => hno ⟨i, θ, h'⟩)).1 rfl
    · by_contra hno; exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).2 i θ hq

@[simp] theorem boundEVar_mu_iff {W : SVar} {ψ : Pattern Sig} {x : EVar} :
    BoundEVar (Pattern.mu W ψ) x ↔ BoundEVar ψ x := by
  simp only [boundEVar_iff_exists_isQuantifierOnAt, isQuantifierOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_binder (s1 := .mu) (s2 := .svar W) (sym0 := .ex) (sym1 := .evar x)
    (by simp) (Pattern.mu W ψ).isPattern (P := fun _ => False)
  have hs1 : (Sym.mu : Sym Sig) ≠ .ex := by simp
  simp only [hs1, false_implies, true_and] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.mu W ψ) .ex (.evar x) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hq⟩; by_contra hno
    exact (h.mpr (fun i' θ' h' => hno ⟨i', θ', h'⟩)) i θ hq
  · rintro ⟨i, θ, hq⟩; by_contra hno
    exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)) i θ hq

@[simp] theorem boundSVar_evar (w : EVar) (X : SVar) :
    BoundSVar (Pattern.evar w : Pattern Sig) X ↔ False := by
  rw [boundSVar_iff_exists_isBinderOnAt, iff_false]
  rintro ⟨i, θ, hb⟩; rw [isBinderOnAt_iff_isHeadSpanAt] at hb
  exact isHeadSpanAt_singleton (isPattern_evar w) hb

@[simp] theorem boundSVar_svar (W X : SVar) :
    BoundSVar (Pattern.svar W : Pattern Sig) X ↔ False := by
  rw [boundSVar_iff_exists_isBinderOnAt, iff_false]
  rintro ⟨i, θ, hb⟩; rw [isBinderOnAt_iff_isHeadSpanAt] at hb
  exact isHeadSpanAt_singleton (isPattern_svar W) hb

@[simp] theorem boundSVar_const (σ : Sig) (X : SVar) :
    BoundSVar (Pattern.const σ : Pattern Sig) X ↔ False := by
  rw [boundSVar_iff_exists_isBinderOnAt, iff_false]
  rintro ⟨i, θ, hb⟩; rw [isBinderOnAt_iff_isHeadSpanAt] at hb
  exact isHeadSpanAt_singleton (isPattern_const σ) hb

@[simp] theorem boundSVar_appl_iff {ψ χ : Pattern Sig} {X : SVar} :
    BoundSVar (Pattern.appl ψ χ) X ↔ BoundSVar ψ X ∨ BoundSVar χ X := by
  simp only [boundSVar_iff_exists_isBinderOnAt, isBinderOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_bin (sym0 := .mu) (sym1 := .svar X) (by simp)
    (Pattern.appl ψ χ).isPattern (P := fun _ => False)
  simp only [imp_false] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.appl ψ χ) .mu (.svar X) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hb⟩; by_contra hno
    exact (h.mpr ⟨fun i' θ' h' => hno (Or.inl ⟨i', θ', h'⟩),
      fun i' θ' h' => hno (Or.inr ⟨i', θ', h'⟩)⟩) i θ hb
  · rintro (⟨i, θ, hb⟩ | ⟨i, θ, hb⟩) <;> by_contra hno
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).1 i θ hb
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).2 i θ hb

@[simp] theorem boundSVar_imp_iff {ψ χ : Pattern Sig} {X : SVar} :
    BoundSVar (Pattern.imp ψ χ) X ↔ BoundSVar ψ X ∨ BoundSVar χ X := by
  simp only [boundSVar_iff_exists_isBinderOnAt, isBinderOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_bin (sym0 := .mu) (sym1 := .svar X) (by simp)
    (Pattern.imp ψ χ).isPattern (P := fun _ => False)
  simp only [imp_false] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.imp ψ χ) .mu (.svar X) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hb⟩; by_contra hno
    exact (h.mpr ⟨fun i' θ' h' => hno (Or.inl ⟨i', θ', h'⟩),
      fun i' θ' h' => hno (Or.inr ⟨i', θ', h'⟩)⟩) i θ hb
  · rintro (⟨i, θ, hb⟩ | ⟨i, θ, hb⟩) <;> by_contra hno
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).1 i θ hb
    · exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).2 i θ hb

@[simp] theorem boundSVar_ex_iff {w : EVar} {ψ : Pattern Sig} {X : SVar} :
    BoundSVar (Pattern.ex w ψ) X ↔ BoundSVar ψ X := by
  simp only [boundSVar_iff_exists_isBinderOnAt, isBinderOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_binder (s1 := .ex) (s2 := .evar w) (sym0 := .mu) (sym1 := .svar X)
    (by simp) (Pattern.ex w ψ).isPattern (P := fun _ => False)
  have hs1 : (Sym.ex : Sym Sig) ≠ .mu := by simp
  simp only [hs1, false_implies, true_and] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.ex w ψ) .mu (.svar X) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hb⟩; by_contra hno
    exact (h.mpr (fun i' θ' h' => hno ⟨i', θ', h'⟩)) i θ hb
  · rintro ⟨i, θ, hb⟩; by_contra hno
    exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)) i θ hb

@[simp] theorem boundSVar_mu_iff {W : SVar} {ψ : Pattern Sig} {X : SVar} :
    BoundSVar (Pattern.mu W ψ) X ↔ X = W ∨ BoundSVar ψ X := by
  simp only [boundSVar_iff_exists_isBinderOnAt, isBinderOnAt_iff_isHeadSpanAt]
  have h := isHeadSpanAt_binder (s1 := .mu) (s2 := .svar W) (sym0 := .mu) (sym1 := .svar X)
    (by simp) (Pattern.mu W ψ).isPattern (P := fun _ => False)
  simp only [imp_false, true_implies, Sym.svar.injEq] at h
  change (∃ i θ, IsHeadSpanAt (Pattern.mu W ψ) .mu (.svar X) i θ) ↔ _
  constructor
  · rintro ⟨i, θ, hb⟩
    by_cases hWX : X = W
    · exact Or.inl hWX
    · right; by_contra hno
      exact (h.mpr ⟨fun h' => hWX h'.symm, fun i' θ' h' => hno ⟨i', θ', h'⟩⟩) i θ hb
  · rintro (rfl | ⟨i, θ, hb⟩)
    · by_contra hno; exact (h.mp (fun i θ h' => hno ⟨i, θ, h'⟩)).1 rfl
    · by_contra hno; exact (h.mp (fun i' θ' h' => hno ⟨i', θ', h'⟩)).2 i θ hb

theorem isHeadSpanAt_subset_occVars {φ θ : Pattern Sig} {sym0 sym1 : Sym Sig} {i : ℕ}
    (hsym0 : sym0 = .ex ∨ sym0 = .mu) (h : IsHeadSpanAt φ sym0 sym1 i θ) :
    occEVar θ ⊆ occEVar φ ∧ occSVar θ ⊆ occSVar φ := by
  induction φ using Pattern.ind generalizing i θ with
  | hevar w => exact absurd h (isHeadSpanAt_singleton (isPattern_evar w))
  | hsvar W => exact absurd h (isHeadSpanAt_singleton (isPattern_svar W))
  | hconst σ => exact absurd h (isHeadSpanAt_singleton (isPattern_const σ))
  | happl ψ χ ih1 ih2 =>
    have hne : (Sym.appl : Sym Sig) ≠ sym0 := by rcases hsym0 with rfl | rfl <;> simp
    have hbin := (isHeadSpanAt_bin hne (Pattern.appl ψ χ).isPattern
      (P := fun θ' => occEVar θ' ⊆ occEVar ψ ∪ occEVar χ ∧
        occSVar θ' ⊆ occSVar ψ ∪ occSVar χ)).mpr
      ⟨fun i' θ' h1 => ⟨(ih1 h1).1.trans Set.subset_union_left,
        (ih1 h1).2.trans Set.subset_union_left⟩,
       fun i' θ' h2 => ⟨(ih2 h2).1.trans Set.subset_union_right,
        (ih2 h2).2.trans Set.subset_union_right⟩⟩
    simpa using hbin i θ h
  | himp ψ χ ih1 ih2 =>
    have hne : (Sym.imp : Sym Sig) ≠ sym0 := by rcases hsym0 with rfl | rfl <;> simp
    have hbin := (isHeadSpanAt_bin hne (Pattern.imp ψ χ).isPattern
      (P := fun θ' => occEVar θ' ⊆ occEVar ψ ∪ occEVar χ ∧
        occSVar θ' ⊆ occSVar ψ ∪ occSVar χ)).mpr
      ⟨fun i' θ' h1 => ⟨(ih1 h1).1.trans Set.subset_union_left,
        (ih1 h1).2.trans Set.subset_union_left⟩,
       fun i' θ' h2 => ⟨(ih2 h2).1.trans Set.subset_union_right,
        (ih2 h2).2.trans Set.subset_union_right⟩⟩
    simpa using hbin i θ h
  | hex w ψ ih =>
    have hne : (Sym.evar w : Sym Sig) ≠ sym0 := by rcases hsym0 with rfl | rfl <;> simp
    have hb := (isHeadSpanAt_binder hne (Pattern.ex w ψ).isPattern
      (P := fun θ' => occEVar θ' ⊆ insert w (occEVar ψ) ∧ occSVar θ' ⊆ occSVar ψ)).mpr
      ⟨fun _ _ => ⟨by change occEVar (Pattern.ex w ψ) ⊆ _; simp,
          by change occSVar (Pattern.ex w ψ) ⊆ _; simp⟩,
       fun i' θ' h1 => ⟨(ih h1).1.trans (Set.subset_insert _ _), (ih h1).2⟩⟩
    simpa using hb i θ h
  | hmu W ψ ih =>
    have hne : (Sym.svar W : Sym Sig) ≠ sym0 := by rcases hsym0 with rfl | rfl <;> simp
    have hb := (isHeadSpanAt_binder hne (Pattern.mu W ψ).isPattern
      (P := fun θ' => occEVar θ' ⊆ occEVar ψ ∧ occSVar θ' ⊆ insert W (occSVar ψ))).mpr
      ⟨fun _ _ => ⟨by change occEVar (Pattern.mu W ψ) ⊆ _; simp,
          by change occSVar (Pattern.mu W ψ) ⊆ _; simp⟩,
       fun i' θ' h1 => ⟨(ih h1).1, (ih h1).2.trans (Set.subset_insert _ _)⟩⟩
    simpa using hb i θ h

end BinderSpans

end Papers.arxiv_2506_10088
