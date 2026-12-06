module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yu Lin, "Graded Courrent PDL",
   arXiv:2501.09285, https://arxiv.org/abs/2501.09285. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09285.MVChain
public import Papers.arxiv_2501_09285.Syntax

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof Systems `𝐏𝐋_n` and `𝐃𝐋_n`, Soundness of `𝐏𝐋_n`, and Refutation of Theorem 1

This module formalizes Section 4 (`main.tex:213-259`) of *On Graded Concurrent PDL*
(`arXiv:2501.09285`):
* The Hilbert-style propositional proof system `𝐏𝐋_n` (`PLAxiom`, `PLDerivable`) and its
  equivalence with finite Hilbert derivation sequences (`PLSeqDerivable`, `main.tex:225-227`).
* Soundness of `𝐏𝐋_n` (`pl_soundness`) and of its enrichment with split bi-implications and full
  MV-algebra lattice axioms (`plEnriched_soundness`).
* Soundness of `𝐏𝐋_n` (and `PLEnrichedDerivable`) into the standard rational MV-algebra
  `[0, 1] ∩ ℚ`, yielding an unconditional refutation of **Theorem 1** (`main.tex:231-234`) for
  every `n ≥ 2` (`theorem1_refuted`, `theorem1_refuted_enriched`):
  the Grigolia/Wajsberg formula `((p →^{n-1} 0̄) → p) → p` is a `𝐋_n`-semantic consequence of
  `∅` (and `{1̄}`), yet unprovable in `𝐏𝐋_n` (and even in `PLEnrichedDerivable`).
* The modal proof system `𝐃𝐋_n` (`DLAxiom`, `DLDerivable`, `DLDerivableWithMono`,
  `DLDerivableSplit`, `DLDerivableSplitRepairedD7`) and `Thm` (`main.tex:236-259`).
* Proof that under standard split `↔` rules, `𝐃𝐋_n` is syntactically inconsistent (`⊢ 0̄` and
  `∀ φ, ⊢ φ`) for every `n ≥ 3`, even after repairing the typo in Axiom `(D7)`
  (`dlSplit_inconsistent`, `dlSplitRepairedD7_inconsistent`), whereas under pure conjunction `↔`
  without `∧`-elimination `⊬ 0̄` for all `n ≥ 2` (`dlWithMono_not_derivable_bot`).
-/

namespace Papers.arxiv_2501_09285

universe u v

public section

section PLSystem

/-- Axiom schemata of the propositional proof system `𝐏𝐋_n` (`main.tex:216-221`). -/
inductive PLAxiom (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) :
    Formula n ProgVar PropVar → Prop
  | /-- `φ → (ψ → φ)` (`main.tex:217`). -/
    luk1 (φ ψ : Formula n ProgVar PropVar) :
      PLAxiom n ProgVar PropVar (φ.imp (ψ.imp φ))
  | /-- `(φ → ψ) → ((ψ → χ) → (φ → χ))` (`main.tex:218`). -/
    luk2 (φ ψ χ : Formula n ProgVar PropVar) :
      PLAxiom n ProgVar PropVar ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ)))
  | /-- `((φ → ψ) → ψ) → ((ψ → φ) → φ)` (`main.tex:219`). -/
    luk3 (φ ψ : Formula n ProgVar PropVar) :
      PLAxiom n ProgVar PropVar (((φ.imp ψ).imp ψ).imp ((ψ.imp φ).imp φ))
  | /-- `(¬ψ → ¬φ) → (φ → ψ)` (`main.tex:220`). -/
    luk4 (φ ψ : Formula n ProgVar PropVar) :
      PLAxiom n ProgVar PropVar ((ψ.neg.imp φ.neg).imp (φ.imp ψ))
  | /-- Bookkeeping for `∧`: `overline{c ∧ d} ↔ (c̄ ∧ d̄)` (`main.tex:221`). -/
    book_and (c d : LukChain n) :
      PLAxiom n ProgVar PropVar ((Formula.const (c ⊓ d)).iff ((Formula.const c).and (.const d)))
  | /-- Bookkeeping for `∨`: `overline{c ∨ d} ↔ (c̄ ∨ d̄)` (`main.tex:221`). -/
    book_or (c d : LukChain n) :
      PLAxiom n ProgVar PropVar ((Formula.const (c ⊔ d)).iff ((Formula.const c).or (.const d)))
  | /-- Bookkeeping for `→`: `overline{c → d} ↔ (c̄ → d̄)` (`main.tex:221`). -/
    book_imp (c d : LukChain n) :
      PLAxiom n ProgVar PropVar ((Formula.const (c.imp d)).iff ((Formula.const c).imp (.const d)))

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

/-- Hilbert-style derivability `Θ ⊢_{𝐏𝐋_n} φ` (`main.tex:225-228`). -/
inductive PLDerivable (Θ : Set (Formula n ProgVar PropVar)) :
    Formula n ProgVar PropVar → Prop
  | /-- Axiom schema instance. -/
    ax {φ} : PLAxiom n ProgVar PropVar φ → PLDerivable Θ φ
  | /-- Premise from `Θ`. -/
    hyp {φ} : φ ∈ Θ → PLDerivable Θ φ
  | /-- Modus Ponens (`main.tex:222`). -/
    mp {φ ψ} : PLDerivable Θ φ → PLDerivable Θ (φ.imp ψ) → PLDerivable Θ ψ

/-- Explicit finite-sequence formulation of Hilbert derivability in `𝐏𝐋_n` (`main.tex:225-227`,
with the standard inclusive bound `i < l.length`, corresponding to `i ≤ m`). -/
def PLSeqDerivable (Θ : Set (Formula n ProgVar PropVar)) (φ : Formula n ProgVar PropVar) : Prop :=
  ∃ l : List (Formula n ProgVar PropVar),
    l.getLast? = some φ ∧
    ∀ (i : ℕ) (hi : i < l.length),
      PLAxiom n ProgVar PropVar (l[i]'hi) ∨
      (l[i]'hi) ∈ Θ ∨
      ∃ (j k : ℕ) (hj : j < i) (hk : k < i),
        l[k]'(Nat.lt_trans hk hi) = (l[j]'(Nat.lt_trans hj hi)).imp (l[i]'hi)

/-- Equivalence between inductive `PLDerivable` and finite derivation sequences
`PLSeqDerivable` (`main.tex:225-228`). -/
theorem plSeqDerivable_iff_plDerivable (Θ : Set (Formula n ProgVar PropVar))
    (φ : Formula n ProgVar PropVar) :
    PLSeqDerivable Θ φ ↔ PLDerivable Θ φ := by
  constructor
  · rintro ⟨l, hlast, hstep⟩
    have hall : ∀ (i : ℕ) (hi : i < l.length), PLDerivable Θ (l[i]'hi) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        rcases hstep i hi with hax | hmem | ⟨j, k, hj, hk, heq⟩
        · exact PLDerivable.ax hax
        · exact PLDerivable.hyp hmem
        · have h1 := ih j hj (Nat.lt_trans hj hi)
          have h2 := ih k hk (Nat.lt_trans hk hi)
          rw [heq] at h2
          exact PLDerivable.mp h1 h2
    cases l with
    | nil => simp at hlast
    | cons a t =>
      have hpos : 0 < (a :: t).length := Nat.succ_pos _
      have hidx : (a :: t).length - 1 < (a :: t).length := Nat.sub_lt hpos Nat.one_pos
      have heq : (a :: t)[(a :: t).length - 1]'hidx = φ := by
        rw [List.getLast?_eq_getElem?] at hlast
        simp only [List.getElem?_eq_getElem hidx, Option.some.injEq] at hlast
        exact hlast
      rw [← heq]
      exact hall _ hidx
  · intro h
    induction h with
    | @ax ψ hax =>
      refine ⟨[ψ], rfl, fun i hi ↦ ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      exact Or.inl hax
    | @hyp ψ hmem =>
      refine ⟨[ψ], rfl, fun i hi ↦ ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      exact Or.inr (Or.inl hmem)
    | @mp ψ χ _ _ ih1 ih2 =>
      obtain ⟨l₁, hl₁, hs₁⟩ := ih1
      obtain ⟨l₂, hl₂, hs₂⟩ := ih2
      have hl₁_ne : l₁ ≠ [] := by intro h; rw [h] at hl₁; simp at hl₁
      have hl₂_ne : l₂ ≠ [] := by intro h; rw [h] at hl₂; simp at hl₂
      have hl₁_pos : 0 < l₁.length := List.length_pos_iff.mpr hl₁_ne
      have hl₂_pos : 0 < l₂.length := List.length_pos_iff.mpr hl₂_ne
      refine ⟨l₁ ++ l₂ ++ [χ], by simp, fun i hi ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases h1 : i < l₁.length
      · have hi_12 : i < (l₁ ++ l₂).length := by simp; omega
        have heq : (l₁ ++ l₂ ++ [χ])[i] = l₁[i]'h1 := by
          rw [List.getElem_append_left hi_12, List.getElem_append_left h1]
        rw [heq]
        rcases hs₁ i h1 with hax | hmem | ⟨j, k, hj, hk, hjk⟩
        · exact Or.inl hax
        · exact Or.inr (Or.inl hmem)
        · refine Or.inr (Or.inr ⟨j, k, hj, hk, ?_⟩)
          have hj' : j < l₁.length := Nat.lt_trans hj h1
          have hk' : k < l₁.length := Nat.lt_trans hk h1
          have hj12 : j < (l₁ ++ l₂).length := by simp; omega
          have hk12 : k < (l₁ ++ l₂).length := by simp; omega
          rw [List.getElem_append_left hk12, List.getElem_append_left hk',
            List.getElem_append_left hj12, List.getElem_append_left hj']
          exact hjk
      · by_cases h2 : i < l₁.length + l₂.length
        · have hi2 : i - l₁.length < l₂.length := by omega
          have hi12 : i < (l₁ ++ l₂).length := by simp; omega
          have heq : (l₁ ++ l₂ ++ [χ])[i] = l₂[i - l₁.length]'hi2 := by
            rw [List.getElem_append_left hi12, List.getElem_append_right (by omega)]
          rw [heq]
          rcases hs₂ (i - l₁.length) hi2 with hax | hmem | ⟨j, k, hj, hk, hjk⟩
          · exact Or.inl hax
          · exact Or.inr (Or.inl hmem)
          · refine Or.inr (Or.inr ⟨l₁.length + j, l₁.length + k, by omega, by omega, ?_⟩)
            have hj2 : j < l₂.length := Nat.lt_trans hj hi2
            have hk2 : k < l₂.length := Nat.lt_trans hk hi2
            have hlt_j : l₁.length + j < (l₁ ++ l₂).length := by simp; omega
            have hlt_k : l₁.length + k < (l₁ ++ l₂).length := by simp; omega
            rw [List.getElem_append_left hlt_k,
              List.getElem_append_right (Nat.le_add_right _ _),
              List.getElem_append_left hlt_j,
              List.getElem_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left]
            exact hjk
        · have hi_last : i = l₁.length + l₂.length := by omega
          have heq : (l₁ ++ l₂ ++ [χ])[i] = χ := by
            rw [List.getElem_append_right (by simp; omega)]
            simp [hi_last]
          rw [heq]
          refine Or.inr (Or.inr
            ⟨l₁.length - 1, l₁.length + (l₂.length - 1), by omega, by omega, ?_⟩)
          have hlast1 : l₁[l₁.length - 1]'(Nat.sub_lt hl₁_pos Nat.one_pos) = ψ := by
            rw [List.getLast?_eq_getElem?] at hl₁
            simp only [List.getElem?_eq_getElem (Nat.sub_lt hl₁_pos Nat.one_pos),
              Option.some.injEq] at hl₁
            exact hl₁
          have hlast2 : l₂[l₂.length - 1]'(Nat.sub_lt hl₂_pos Nat.one_pos) = ψ.imp χ := by
            rw [List.getLast?_eq_getElem?] at hl₂
            simp only [List.getElem?_eq_getElem (Nat.sub_lt hl₂_pos Nat.one_pos),
              Option.some.injEq] at hl₂
            exact hl₂
          have h1lt : l₁.length - 1 < l₁.length := Nat.sub_lt hl₁_pos Nat.one_pos
          have h1_12 : l₁.length - 1 < (l₁ ++ l₂).length := by simp; omega
          have h2_12 : l₁.length + (l₂.length - 1) < (l₁ ++ l₂).length := by simp; omega
          rw [List.getElem_append_left h2_12,
            List.getElem_append_right (Nat.le_add_right _ _),
            List.getElem_append_left h1_12,
            List.getElem_append_left h1lt]
          simp only [Nat.add_sub_cancel_left, hlast1, hlast2]

/-- Enriched version of `𝐏𝐋_n` that additionally includes split implications for all `↔`
axioms as well as standard MV-algebra lattice defining axioms for `∨` and `∧`. Used to show
that the failure of Theorem 1 is intrinsic to missing finite-chain (Grigolia) axioms, not an
artifact of `↔` or `∧`/`∨` encoding. -/
inductive PLEnrichedDerivable (Θ : Set (Formula n ProgVar PropVar)) :
    Formula n ProgVar PropVar → Prop
  | /-- Any `𝐏𝐋_n` axiom schema. -/
    ax {φ : Formula n ProgVar PropVar} : PLAxiom n ProgVar PropVar φ → PLEnrichedDerivable Θ φ
  | /-- Left projection of any `↔` formula `φ ↔ ψ ⊢ φ → ψ`. -/
    iff_left {φ ψ : Formula n ProgVar PropVar} :
      PLEnrichedDerivable Θ (φ.iff ψ) → PLEnrichedDerivable Θ (φ.imp ψ)
  | /-- Right projection of any `↔` formula `φ ↔ ψ ⊢ ψ → φ`. -/
    iff_right {φ ψ : Formula n ProgVar PropVar} :
      PLEnrichedDerivable Θ (φ.iff ψ) → PLEnrichedDerivable Θ (ψ.imp φ)
  | /-- MV-algebra join axiom `(φ ∨ ψ) ↔ ((φ → ψ) → ψ)`. -/
    mv_or (φ ψ : Formula n ProgVar PropVar) :
      PLEnrichedDerivable Θ ((φ.or ψ).iff ((φ.imp ψ).imp ψ))
  | /-- MV-algebra meet axiom `(φ ∧ ψ) ↔ ¬(¬φ ∨ ¬ψ)`. -/
    mv_and (φ ψ : Formula n ProgVar PropVar) :
      PLEnrichedDerivable Θ ((φ.and ψ).iff ((φ.neg.or ψ.neg).neg))
  | /-- Premise from `Θ`. -/
    hyp {φ : Formula n ProgVar PropVar} : φ ∈ Θ → PLEnrichedDerivable Θ φ
  | /-- Modus Ponens. -/
    mp {φ ψ : Formula n ProgVar PropVar} :
      PLEnrichedDerivable Θ φ → PLEnrichedDerivable Θ (φ.imp ψ) →
      PLEnrichedDerivable Θ ψ

theorem plDerivable_to_enriched {Θ : Set (Formula n ProgVar PropVar)}
    {φ : Formula n ProgVar PropVar} (h : PLDerivable Θ φ) :
    PLEnrichedDerivable Θ φ := by
  induction h with
  | ax hax => exact PLEnrichedDerivable.ax hax
  | hyp hmem => exact PLEnrichedDerivable.hyp hmem
  | mp _ _ ih1 ih2 => exact PLEnrichedDerivable.mp ih1 ih2

end PLSystem

/-- Standard rational `[0, 1]`-valued MV-algebra valuation on `Φ_n`, interpreting every
truth constant `c̄` as its rational value `c.toRat ∈ [0, 1]`. -/
structure RatMVVal (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) where
  /-- Underlying rational assignment `Φ_n → ℚ`. -/
  toFun : Formula n ProgVar PropVar → ℚ
  /-- Lower bound `0 ≤ v(φ)`. -/
  nonneg : ∀ φ, 0 ≤ toFun φ
  /-- Upper bound `v(φ) ≤ 1`. -/
  le_one : ∀ φ, toFun φ ≤ 1
  /-- Preservation of truth constants `c̄ ↦ c.toRat`. -/
  map_const : ∀ c, toFun (.const c) = c.toRat
  /-- Disjunction interpreted as `max`. -/
  map_or : ∀ φ ψ, toFun (.or φ ψ) = max (toFun φ) (toFun ψ)
  /-- Conjunction interpreted as `min`. -/
  map_and : ∀ φ ψ, toFun (.and φ ψ) = min (toFun φ) (toFun ψ)
  /-- Implication interpreted as Łukasiewicz implication `min 1 (1 - a + b)`. -/
  map_imp : ∀ φ ψ, toFun (.imp φ ψ) = min 1 (1 - toFun φ + toFun ψ)

section PLSystem

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

private def ratImp (a b : ℚ) : ℚ := min 1 (1 - a + b)

private theorem ratImp_nonneg {a b : ℚ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) : 0 ≤ ratImp a b := by
  unfold ratImp
  exact le_min (by norm_num) (by linarith)

private theorem ratImp_le_one (a b : ℚ) : ratImp a b ≤ 1 :=
  min_le_left _ _

private theorem ratImp_eq_one_iff {a b : ℚ} : ratImp a b = 1 ↔ a ≤ b := by
  unfold ratImp
  constructor
  · intro h
    have h1 : 1 ≤ 1 - a + b := by
      have := min_le_right (1 : ℚ) (1 - a + b)
      linarith
    linarith
  · intro h
    exact min_eq_left (by linarith)

/-- Every theorem derivable in `PLEnrichedDerivable` (hence also `PLDerivable`) from `Θ`
evaluates to `1` under every standard `[0, 1] ∩ ℚ` MV-algebra valuation validating `Θ`. -/
theorem plEnriched_rat_soundness (hn : 2 ≤ n) {Θ : Set (Formula n ProgVar PropVar)}
    {φ : Formula n ProgVar PropVar} (h : PLEnrichedDerivable Θ φ)
    (v : RatMVVal n ProgVar PropVar) (hΘ : ∀ ψ ∈ Θ, v.toFun ψ = 1) :
    v.toFun φ = 1 := by
  have hneg : ∀ ψ, v.toFun ψ.neg = 1 - v.toFun ψ := fun ψ ↦ by
    change v.toFun (ψ.imp (.const ⊥)) = 1 - v.toFun ψ
    rw [v.map_imp, v.map_const, LukChain.toRat_bot, add_zero]
    have h0 := v.nonneg ψ
    exact min_eq_right (by linarith)
  induction h with
  | @ax ψ hax =>
    cases hax with
    | luk1 φ₁ φ₂ =>
      rw [v.map_imp, v.map_imp]
      have h2 := v.le_one φ₁
      have h4 := v.le_one φ₂
      exact min_eq_left (by
        rcases le_total (1 : ℚ) (1 - v.toFun φ₂ + v.toFun φ₁) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith)
    | luk2 φ₁ φ₂ φ₃ =>
      rw [v.map_imp, v.map_imp, v.map_imp, v.map_imp, v.map_imp]
      exact min_eq_left (by
        rcases le_total (1 : ℚ) (1 - v.toFun φ₁ + v.toFun φ₂) with h12 | h12 <;>
        rcases le_total (1 : ℚ) (1 - v.toFun φ₂ + v.toFun φ₃) with h23 | h23 <;>
        rcases le_total (1 : ℚ) (1 - v.toFun φ₁ + v.toFun φ₃) with h13 | h13 <;>
        simp only [min_eq_left, min_eq_right, h12, h23, h13]
        all_goals
          first
          | (rcases le_total (1 : ℚ) (1 - (1 - v.toFun φ₂ + v.toFun φ₃) +
                (1 - v.toFun φ₁ + v.toFun φ₃)) with h' | h' <;>
              simp only [min_eq_left, min_eq_right, h'] <;> linarith)
          | (rcases le_total (1 : ℚ) (1 - 1 + (1 - v.toFun φ₁ + v.toFun φ₃)) with h' | h' <;>
              simp only [min_eq_left, min_eq_right, h'] <;> linarith)
          | (rcases le_total (1 : ℚ) (1 - (1 - v.toFun φ₂ + v.toFun φ₃) + 1) with h' | h' <;>
              simp only [min_eq_left, min_eq_right, h'] <;> linarith)
          | (rcases le_total (1 : ℚ) (1 - 1 + 1) with h' | h' <;>
              simp only [min_eq_left, min_eq_right, h'] <;> linarith))
    | luk3 φ₁ φ₂ =>
      rw [v.map_imp, v.map_imp, v.map_imp, v.map_imp, v.map_imp]
      have ha1 := v.le_one φ₁
      have hb1 := v.le_one φ₂
      have hmax : ∀ x y : ℚ, x ≤ 1 → y ≤ 1 →
          min 1 (1 - min 1 (1 - x + y) + y) = max x y := by
        intro x y hx1 hy1
        rcases le_total x y with hxy | hyx
        · have h1 : (1 : ℚ) ≤ 1 - x + y := by linarith
          rw [max_eq_right hxy, min_eq_left h1, min_eq_right (by linarith)]
          ring
        · have h1 : 1 - x + y ≤ 1 := by linarith
          rw [max_eq_left hyx, min_eq_right h1, min_eq_right (by linarith)]
          ring
      rw [hmax _ _ ha1 hb1, hmax _ _ hb1 ha1, max_comm]
      exact min_eq_left (by linarith)
    | luk4 φ₁ φ₂ =>
      rw [v.map_imp, v.map_imp, v.map_imp, hneg φ₂, hneg φ₁]
      have h : 1 - (1 - v.toFun φ₂) + (1 - v.toFun φ₁) = 1 - v.toFun φ₁ + v.toFun φ₂ := by ring
      rw [h]
      exact min_eq_left (by linarith)
    | book_and c d =>
      rw [Formula.iff_eq, v.map_and, v.map_imp, v.map_imp, v.map_and, v.map_const, v.map_const,
        v.map_const, LukChain.toRat_inf hn]
      simp
    | book_or c d =>
      rw [Formula.iff_eq, v.map_and, v.map_imp, v.map_imp, v.map_or, v.map_const, v.map_const,
        v.map_const, LukChain.toRat_sup hn]
      simp
    | book_imp c d =>
      rw [Formula.iff_eq]
      simp only [v.map_and, v.map_imp, v.map_const, LukChain.toRat_imp hn]
      have hself : ∀ a : ℚ, min 1 (1 - a + a) = 1 := fun a ↦ by simp
      rw [hself, min_self]
  | @iff_left φ₁ φ₂ _ ih =>
    rw [Formula.iff_eq, v.map_and] at ih
    exact le_antisymm (v.le_one _) (ih ▸ min_le_left _ _)
  | @iff_right φ₁ φ₂ _ ih =>
    rw [Formula.iff_eq, v.map_and] at ih
    exact le_antisymm (v.le_one _) (ih ▸ min_le_right _ _)
  | mv_or φ₁ φ₂ =>
    rw [Formula.iff_eq]
    simp only [v.map_and, v.map_imp, v.map_or]
    have ha1 := v.le_one φ₁
    have hb1 := v.le_one φ₂
    have heq : min 1 (1 - min 1 (1 - v.toFun φ₁ + v.toFun φ₂) + v.toFun φ₂) =
        max (v.toFun φ₁) (v.toFun φ₂) := by
      rcases le_total (v.toFun φ₁) (v.toFun φ₂) with h | h
      · have h1 : (1 : ℚ) ≤ 1 - v.toFun φ₁ + v.toFun φ₂ := by linarith
        rw [max_eq_right h, min_eq_left h1, min_eq_right (by linarith)]
        ring
      · have h1 : 1 - v.toFun φ₁ + v.toFun φ₂ ≤ 1 := by linarith
        rw [max_eq_left h, min_eq_right h1, min_eq_right (by linarith)]
        ring
    rw [heq]
    have hself : ∀ a : ℚ, min 1 (1 - a + a) = 1 := fun a ↦ by simp
    rw [hself, min_self]
  | mv_and φ₁ φ₂ =>
    rw [Formula.iff_eq, v.map_and, v.map_imp, v.map_imp, v.map_and, hneg, v.map_or, hneg, hneg]
    have heq : 1 - max (1 - v.toFun φ₁) (1 - v.toFun φ₂) = min (v.toFun φ₁) (v.toFun φ₂) := by
      rcases le_total (v.toFun φ₁) (v.toFun φ₂) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    rw [heq]
    have hself : ∀ a : ℚ, min 1 (1 - a + a) = 1 := fun a ↦ by simp
    rw [hself, min_self]
  | hyp hmem => exact hΘ _ hmem
  | @mp φ₁ φ₂ _ _ ih1 ih2 =>
    rw [v.map_imp, ih1] at ih2
    have hle := v.le_one φ₂
    have : min 1 (1 - 1 + v.toFun φ₂) = v.toFun φ₂ := by
      have : 1 - 1 + v.toFun φ₂ = v.toFun φ₂ := by ring
      rw [this, min_eq_right hle]
    rwa [this] at ih2

private def mkRatMVValGo (valVar : PropVar → ℚ) : Formula n ProgVar PropVar → ℚ
  | .var p => valVar p
  | .const c => c.toRat
  | .or φ ψ => max (mkRatMVValGo valVar φ) (mkRatMVValGo valVar ψ)
  | .and φ ψ => min (mkRatMVValGo valVar φ) (mkRatMVValGo valVar ψ)
  | .imp φ ψ => min 1 (1 - mkRatMVValGo valVar φ + mkRatMVValGo valVar ψ)
  | .box _ _ => 1
  | .dia _ _ => 1

omit [NeZero n] in
private theorem mkRatMVValGo_bounds (hn : 2 ≤ n) (valVar : PropVar → ℚ)
    (h0 : ∀ p, 0 ≤ valVar p) (h1 : ∀ p, valVar p ≤ 1) (φ : Formula n ProgVar PropVar) :
    0 ≤ mkRatMVValGo valVar φ ∧ mkRatMVValGo valVar φ ≤ 1 := by
  cases φ with
  | var p => exact ⟨h0 p, h1 p⟩
  | const c => exact ⟨c.toRat_nonneg, c.toRat_le_one hn⟩
  | or φ ψ =>
    have ih1 := mkRatMVValGo_bounds hn valVar h0 h1 φ
    have ih2 := mkRatMVValGo_bounds hn valVar h0 h1 ψ
    exact ⟨le_trans ih1.1 (le_max_left _ _), max_le ih1.2 ih2.2⟩
  | and φ ψ =>
    have ih1 := mkRatMVValGo_bounds hn valVar h0 h1 φ
    have ih2 := mkRatMVValGo_bounds hn valVar h0 h1 ψ
    exact ⟨le_min ih1.1 ih2.1, le_trans (min_le_left _ _) ih1.2⟩
  | imp φ ψ =>
    have ih1 := mkRatMVValGo_bounds hn valVar h0 h1 φ
    have ih2 := mkRatMVValGo_bounds hn valVar h0 h1 ψ
    exact ⟨le_min (by norm_num) (by linarith [ih1.2, ih2.1]), min_le_left _ _⟩
  | box _ _ => exact ⟨by norm_num [mkRatMVValGo], by norm_num [mkRatMVValGo]⟩
  | dia _ _ => exact ⟨by norm_num [mkRatMVValGo], by norm_num [mkRatMVValGo]⟩

/-- Construct a `RatMVVal` from `[0, 1]`-bounded assignments to propositional variables. -/
private def mkRatMVVal (hn : 2 ≤ n) (valVar : PropVar → ℚ)
    (h0 : ∀ p, 0 ≤ valVar p) (h1 : ∀ p, valVar p ≤ 1) : RatMVVal n ProgVar PropVar where
  toFun := mkRatMVValGo valVar
  nonneg φ := (mkRatMVValGo_bounds hn valVar h0 h1 φ).1
  le_one φ := (mkRatMVValGo_bounds hn valVar h0 h1 φ).2
  map_const _ := rfl
  map_or _ _ := rfl
  map_and _ _ := rfl
  map_imp _ _ := rfl

/-- Soundness of `PLEnrichedDerivable` (hence `𝐏𝐋_n`) with respect to `𝐋_n`-valuations
(`main.tex:231-234`, `⇐` direction). -/
theorem plEnriched_soundness (hn : 2 ≤ n) {Θ : Set (Formula n ProgVar PropVar)}
    {φ : Formula n ProgVar PropVar} (h : PLEnrichedDerivable Θ φ) :
    PropSemConseq Θ φ := by
  rw [propSemConseq_iff]
  intro ν hΘ
  let v : RatMVVal n ProgVar PropVar :=
    { toFun := fun ψ ↦ (ν ψ).toRat
      nonneg := fun ψ ↦ (ν ψ).toRat_nonneg
      le_one := fun ψ ↦ (ν ψ).toRat_le_one hn
      map_const := fun c ↦ by rw [ν.apply_const]
      map_or := fun φ₁ φ₂ ↦ by rw [ν.apply_or, LukChain.toRat_sup hn]
      map_and := fun φ₁ φ₂ ↦ by rw [ν.apply_and, LukChain.toRat_inf hn]
      map_imp := fun φ₁ φ₂ ↦ by rw [ν.apply_imp, LukChain.toRat_imp hn] }
  have h1 : (ν φ).toRat = 1 :=
    plEnriched_rat_soundness hn h v (fun ψ hψ ↦ by
      change (ν ψ).toRat = 1
      rw [hΘ ψ hψ, LukChain.toRat_top hn])
  rw [← LukChain.toRat_top hn] at h1
  exact le_antisymm le_top ((LukChain.toRat_le_iff hn ⊤ (ν φ)).mp (le_of_eq h1.symm))

/-- Soundness of `𝐏𝐋_n`: `Θ ⊢_{𝐏𝐋_n} φ` implies `Θ ⊩_{𝐋_n} φ` (`main.tex:231-234`, `⇐`). -/
theorem pl_soundness (hn : 2 ≤ n) {Θ : Set (Formula n ProgVar PropVar)}
    {φ : Formula n ProgVar PropVar} (h : PLDerivable Θ φ) :
    PropSemConseq Θ φ :=
  plEnriched_soundness hn (plDerivable_to_enriched h)

private theorem ratMVVal_impChain (v : RatMVVal n ProgVar PropVar)
    (k : ℕ) (φ : Formula n ProgVar PropVar) :
    v.toFun (Formula.impChain k φ) = min 1 ((k : ℚ) * (1 - v.toFun φ)) := by
  induction k with
  | zero =>
    rw [Formula.impChain_zero, v.map_const, LukChain.toRat_bot]
    simp
  | succ k ih =>
    rw [Formula.impChain_succ, v.map_imp, ih, Nat.cast_add, Nat.cast_one]
    have h1 := v.le_one φ
    rcases le_total (1 : ℚ) ((k : ℚ) * (1 - v.toFun φ)) with hk | hk
    · rw [min_eq_left hk, min_eq_left (by linarith), min_eq_left (by nlinarith)]
    · rw [min_eq_right hk]
      have heq : 1 - v.toFun φ + (k : ℚ) * (1 - v.toFun φ) =
          ((k : ℚ) + 1) * (1 - v.toFun φ) := by ring
      rw [heq]

/-- The Grigolia/Wajsberg witness formula `grigoliaCounter n p` is NOT derivable in
`PLEnrichedDerivable` (nor in `𝐏𝐋_n`) from any subset of `{1̄}` for every `n ≥ 2`. -/
theorem not_plEnrichedDerivable_grigoliaCounter (hn : 2 ≤ n) (p : PropVar)
    {Θ : Set (Formula n ProgVar PropVar)} (hΘ : Θ ⊆ {Formula.const ⊤}) :
    ¬ PLEnrichedDerivable Θ (Formula.grigoliaCounter n p) := by
  intro hderiv
  let m : ℚ := (n - 1 : ℕ)
  have hm_pos : 0 < m := by
    change (0 : ℚ) < (n - 1 : ℕ)
    exact_mod_cast (show 0 < n - 1 by omega)
  have hm_ge_one : 1 ≤ m := by
    change (1 : ℚ) ≤ (n - 1 : ℕ)
    exact_mod_cast (show 1 ≤ n - 1 by omega)
  let x : ℚ := 1 - 1 / (2 * m)
  have hx_ge_half : (1 / 2 : ℚ) ≤ x := by
    have hle : 1 / (2 * m) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by
    have hpos : 0 < 1 / (2 * m) := div_pos zero_lt_one (by linarith)
    linarith
  have hx_lt_one : x < 1 := by
    have hpos : 0 < 1 / (2 * m) := div_pos zero_lt_one (by linarith)
    linarith
  let v := mkRatMVVal (n := n) (ProgVar := ProgVar) (PropVar := PropVar) hn
    (fun _ ↦ x) (fun _ ↦ hx0) (fun _ ↦ hx1)
  have hvΘ : ∀ ψ ∈ Θ, v.toFun ψ = 1 := by
    intro ψ hψ
    have hEq : ψ = .const ⊤ := Set.mem_singleton_iff.mp (hΘ hψ)
    subst hEq
    rw [v.map_const, LukChain.toRat_top hn]
  have hval := plEnriched_rat_soundness hn hderiv v hvΘ
  change v.toFun (((Formula.impChain (n - 1) (.var p)).imp (.var p)).imp (.var p)) = 1 at hval
  rw [v.map_imp, v.map_imp, ratMVVal_impChain] at hval
  have hvp : v.toFun (.var p) = x := rfl
  rw [hvp] at hval
  have hmul : ((n - 1 : ℕ) : ℚ) * (1 - x) = 1 / 2 := by
    change m * (1 - (1 - 1 / (2 * m))) = 1 / 2
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    field_simp [hm_ne]
    ring
  rw [hmul, min_eq_right (by norm_num : (1 / 2 : ℚ) ≤ 1)] at hval
  rw [min_eq_left (by linarith : (1 : ℚ) ≤ 1 - 1 / 2 + x)] at hval
  rw [min_eq_right (by linarith : 1 - 1 + x ≤ 1)] at hval
  linarith

/-- **Refutation of Theorem 1** (`main.tex:231-234`): for every `n ≥ 2` and
nonempty set of propositional variables, `Θ ⊩_{𝐋_n} φ ↔ Θ ⊢_{𝐏𝐋_n} φ` is false, already on
`Θ = ∅` (and on nonempty `Θ = {1̄}`). -/
theorem theorem1_refuted (hn : 2 ≤ n) [Nonempty PropVar] :
    ¬ (∀ (Θ : Set (Formula n ProgVar PropVar)) (φ : Formula n ProgVar PropVar),
      PropSemConseq Θ φ ↔ PLDerivable Θ φ) := by
  intro hall
  obtain ⟨p⟩ := ‹Nonempty PropVar›
  have hsem : PropSemConseq ({Formula.const ⊤} : Set (Formula n ProgVar PropVar))
      (Formula.grigoliaCounter n p) :=
    propSemConseq_grigoliaCounter _ p
  have hder : PLDerivable ({Formula.const ⊤} : Set (Formula n ProgVar PropVar))
      (Formula.grigoliaCounter n p) :=
    (hall _ _).mp hsem
  exact not_plEnrichedDerivable_grigoliaCounter hn p (Set.Subset.refl _)
    (plDerivable_to_enriched hder)

/-- **Stronger Refutation of Theorem 1** (`main.tex:231-234`): Theorem 1 remains false even if
`𝐏𝐋_n` is enriched with split `↔` rules and full MV-algebra defining axioms for `∧` and `∨`. -/
theorem theorem1_refuted_enriched (hn : 2 ≤ n) [Nonempty PropVar] :
    ¬ (∀ (Θ : Set (Formula n ProgVar PropVar)) (φ : Formula n ProgVar PropVar),
      PropSemConseq Θ φ ↔ PLEnrichedDerivable Θ φ) := by
  intro hall
  obtain ⟨p⟩ := ‹Nonempty PropVar›
  have hsem : PropSemConseq (∅ : Set (Formula n ProgVar PropVar))
      (Formula.grigoliaCounter n p) :=
    propSemConseq_grigoliaCounter _ p
  exact not_plEnrichedDerivable_grigoliaCounter hn p (Set.empty_subset _) ((hall _ _).mp hsem)

end PLSystem

section DLSystem

/-- Axiom schemata of the modal proof system `𝐃𝐋_n` (`main.tex:236-257`), faithfully recording
all 17 compiled schemata including the literal `(D7)` (`main.tex:245`). -/
inductive DLAxiom (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) :
    Formula n ProgVar PropVar → Prop
  | /-- Any propositional axiom of `𝐏𝐋_n`. -/
    ofPL {φ : Formula n ProgVar PropVar} : PLAxiom n ProgVar PropVar φ → DLAxiom n ProgVar PropVar φ
  | /-- `(D1)`: `[π]1̄` (`main.tex:239`). -/
    d1 (π : Prog n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar (Formula.box π (.const ⊤))
  | /-- `(D2)`: `[π]φ ∧ [π]ψ → [π](φ ∧ ψ)` (`main.tex:240`). -/
    d2 (π : Prog n ProgVar PropVar) (φ ψ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar (((Formula.box π φ).and (.box π ψ)).imp (.box π (φ.and ψ)))
  | /-- `(D3)`: `[π](c̄ → φ) ↔ (c̄ → [π]φ)` (`main.tex:241`). -/
    d3 (π : Prog n ProgVar PropVar) (c : LukChain n) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.box π ((Formula.const c).imp φ)).iff ((Formula.const c).imp (.box π φ)))
  | /-- `(D4)`: `[π](φ → c̄) ↔ (⟨π⟩φ → c̄)` (`main.tex:242`). -/
    d4 (π : Prog n ProgVar PropVar) (c : LukChain n) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.box π (φ.imp (.const c))).iff ((Formula.dia π φ).imp (.const c)))
  | /-- `(D5)`: `[π₀ ; π₁]φ ↔ [π₀][π₁]φ` (`main.tex:243`). -/
    d5 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar ((Formula.box (.seq π₀ π₁) φ).iff (.box π₀ (.box π₁ φ)))
  | /-- `(D6)`: `[π₀ ∪ π₁]φ ↔ [π₀]φ ∧ [π₁]φ` (`main.tex:244`). -/
    d6 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.box (.union π₀ π₁) φ).iff ((Formula.box π₀ φ).and (.box π₁ φ)))
  | /-- `(D7)` (literal `main.tex:245`):
    `[π₀ ∩ π₁]φ ↔ (⟨π₀⟩1̄ → [π₁]φ) ∧ (⟨π₁⟩1̄ → [π₁]φ)`. -/
    d7 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.box (.inter π₀ π₁) φ).iff
          (((Formula.dia π₀ (.const ⊤)).imp (.box π₁ φ)).and
            ((Formula.dia π₁ (.const ⊤)).imp (.box π₁ φ))))
  | /-- `(D8)`: `[π*]φ → φ ∧ [π][π*]φ` (`main.tex:246`). -/
    d8 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar ((Formula.box (.star π) φ).imp (φ.and (.box π (.box (.star π) φ))))
  | /-- `(D9)`: `[π*](φ → [π]φ) → (φ → [π*]φ)` (`main.tex:247`). -/
    d9 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.box (.star π) (φ.imp (.box π φ))).imp (φ.imp (.box (.star π) φ)))
  | /-- `(D10)`: `[φ?]ψ ↔ (φ → ψ)` (`main.tex:248`). -/
    d10 (φ ψ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar ((Formula.box (.test φ) ψ).iff (φ.imp ψ))
  | /-- `(D11)`: `⟨π₀ ; π₁⟩φ ↔ ⟨π₀⟩⟨π₁⟩φ` (`main.tex:249`). -/
    d11 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar ((Formula.dia (.seq π₀ π₁) φ).iff (.dia π₀ (.dia π₁ φ)))
  | /-- `(D12)`: `⟨π₀ ∪ π₁⟩φ ↔ ⟨π₀⟩φ ∨ ⟨π₁⟩φ` (`main.tex:250`). -/
    d12 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.dia (.union π₀ π₁) φ).iff ((Formula.dia π₀ φ).or (.dia π₁ φ)))
  | /-- `(D13)`: `⟨π₀ ∩ π₁⟩φ ↔ ⟨π₀⟩φ ∧ ⟨π₁⟩φ` (`main.tex:251`). -/
    d13 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.dia (.inter π₀ π₁) φ).iff ((Formula.dia π₀ φ).and (.dia π₁ φ)))
  | /-- `(D14)`: `φ ∨ ⟨π⟩⟨π*⟩φ → ⟨π*⟩φ` (`main.tex:252`). -/
    d14 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar ((φ.or (.dia π (.dia (.star π) φ))).imp (.dia (.star π) φ))
  | /-- `(D15)`: `[π*](⟨π⟩φ → φ) → (⟨π*⟩φ → φ)` (`main.tex:253`). -/
    d15 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar
        ((Formula.box (.star π) ((Formula.dia π φ).imp φ)).imp ((Formula.dia (.star π) φ).imp φ))
  | /-- `(D16)`: `⟨φ?⟩ψ ↔ (φ ∧ ψ)` (`main.tex:254`). -/
    d16 (φ ψ : Formula n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar ((Formula.dia (.test φ) ψ).iff (φ.and ψ))
  | /-- `(D17)`: `[π]0̄ ∨ ⟨π⟩1̄` (`main.tex:255`). -/
    d17 (π : Prog n ProgVar PropVar) :
      DLAxiom n ProgVar PropVar ((Formula.box π (.const ⊥)).or (.dia π (.const ⊤)))

/-- Variant of `DLAxiom` repairing the second conjunct of `(D7)` (`main.tex:245`) from
`[π₁]φ` to `[π₀]φ`. -/
inductive DLAxiomRepairedD7 (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) :
    Formula n ProgVar PropVar → Prop
  | ofPL {φ : Formula n ProgVar PropVar} :
      PLAxiom n ProgVar PropVar φ → DLAxiomRepairedD7 n ProgVar PropVar φ
  | d1 (π : Prog n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar (Formula.box π (.const ⊤))
  | d2 (π : Prog n ProgVar PropVar) (φ ψ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        (((Formula.box π φ).and (.box π ψ)).imp (.box π (φ.and ψ)))
  | d3 (π : Prog n ProgVar PropVar) (c : LukChain n) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box π ((Formula.const c).imp φ)).iff ((Formula.const c).imp (.box π φ)))
  | d4 (π : Prog n ProgVar PropVar) (c : LukChain n) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box π (φ.imp (.const c))).iff ((Formula.dia π φ).imp (.const c)))
  | d5 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box (.seq π₀ π₁) φ).iff (.box π₀ (.box π₁ φ)))
  | d6 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box (.union π₀ π₁) φ).iff ((Formula.box π₀ φ).and (.box π₁ φ)))
  | d7Repaired (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box (.inter π₀ π₁) φ).iff
          (((Formula.dia π₀ (.const ⊤)).imp (.box π₁ φ)).and
            ((Formula.dia π₁ (.const ⊤)).imp (.box π₀ φ))))
  | d8 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box (.star π) φ).imp (φ.and (.box π (.box (.star π) φ))))
  | d9 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box (.star π) (φ.imp (.box π φ))).imp (φ.imp (.box (.star π) φ)))
  | d10 (φ ψ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar ((Formula.box (.test φ) ψ).iff (φ.imp ψ))
  | d11 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.dia (.seq π₀ π₁) φ).iff (.dia π₀ (.dia π₁ φ)))
  | d12 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.dia (.union π₀ π₁) φ).iff ((Formula.dia π₀ φ).or (.dia π₁ φ)))
  | d13 (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.dia (.inter π₀ π₁) φ).iff ((Formula.dia π₀ φ).and (.dia π₁ φ)))
  | d14 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((φ.or (.dia π (.dia (.star π) φ))).imp (.dia (.star π) φ))
  | d15 (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar
        ((Formula.box (.star π) ((Formula.dia π φ).imp φ)).imp ((Formula.dia (.star π) φ).imp φ))
  | d16 (φ ψ : Formula n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar ((Formula.dia (.test φ) ψ).iff (φ.and ψ))
  | d17 (π : Prog n ProgVar PropVar) :
      DLAxiomRepairedD7 n ProgVar PropVar ((Formula.box π (.const ⊥)).or (.dia π (.const ⊤)))

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

/-- Derivability in `𝐃𝐋_n` (`main.tex:236-259`) with conjunction `↔` and Modus Ponens. -/
inductive DLDerivable (Θ : Set (Formula n ProgVar PropVar)) :
    Formula n ProgVar PropVar → Prop
  | ax {φ : Formula n ProgVar PropVar} : DLAxiom n ProgVar PropVar φ → DLDerivable Θ φ
  | hyp {φ : Formula n ProgVar PropVar} : φ ∈ Θ → DLDerivable Θ φ
  | mp {φ ψ : Formula n ProgVar PropVar} :
      DLDerivable Θ φ → DLDerivable Θ (φ.imp ψ) → DLDerivable Θ ψ

/-- Derivability in `𝐃𝐋_n` augmented with the box/diamond monotonicity rules cited in prose
at `main.tex:258` (Vidal 2017). -/
inductive DLDerivableWithMono (Θ : Set (Formula n ProgVar PropVar)) :
    Formula n ProgVar PropVar → Prop
  | ax {φ : Formula n ProgVar PropVar} : DLAxiom n ProgVar PropVar φ → DLDerivableWithMono Θ φ
  | hyp {φ : Formula n ProgVar PropVar} : φ ∈ Θ → DLDerivableWithMono Θ φ
  | mp {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableWithMono Θ φ → DLDerivableWithMono Θ (φ.imp ψ) →
      DLDerivableWithMono Θ ψ
  | monoBox {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableWithMono Θ (φ.imp ψ) →
      DLDerivableWithMono Θ ((Formula.box π φ).imp (.box π ψ))
  | monoDia {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableWithMono Θ (φ.imp ψ) →
      DLDerivableWithMono Θ ((Formula.dia π φ).imp (.dia π ψ))

/-- Derivability in `𝐃𝐋_n` under the split-`↔` Hilbert convention (allowing both directional
implications `φ → ψ` and `ψ → φ` from any `φ ↔ ψ` theorem) plus monotonicity. -/
inductive DLDerivableSplit (Θ : Set (Formula n ProgVar PropVar)) :
    Formula n ProgVar PropVar → Prop
  | ax {φ : Formula n ProgVar PropVar} : DLAxiom n ProgVar PropVar φ → DLDerivableSplit Θ φ
  | iff_left {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplit Θ (φ.iff ψ) → DLDerivableSplit Θ (φ.imp ψ)
  | iff_right {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplit Θ (φ.iff ψ) → DLDerivableSplit Θ (ψ.imp φ)
  | hyp {φ : Formula n ProgVar PropVar} : φ ∈ Θ → DLDerivableSplit Θ φ
  | mp {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplit Θ φ → DLDerivableSplit Θ (φ.imp ψ) → DLDerivableSplit Θ ψ
  | monoBox {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplit Θ (φ.imp ψ) →
      DLDerivableSplit Θ ((Formula.box π φ).imp (.box π ψ))
  | monoDia {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplit Θ (φ.imp ψ) →
      DLDerivableSplit Θ ((Formula.dia π φ).imp (.dia π ψ))

/-- Derivability in `𝐃𝐋_n` with split-`↔` rules, monotonicity, and the repaired `(D7)` axiom. -/
inductive DLDerivableSplitRepairedD7 (Θ : Set (Formula n ProgVar PropVar)) :
    Formula n ProgVar PropVar → Prop
  | ax {φ : Formula n ProgVar PropVar} :
      DLAxiomRepairedD7 n ProgVar PropVar φ → DLDerivableSplitRepairedD7 Θ φ
  | iff_left {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplitRepairedD7 Θ (φ.iff ψ) →
      DLDerivableSplitRepairedD7 Θ (φ.imp ψ)
  | iff_right {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplitRepairedD7 Θ (φ.iff ψ) →
      DLDerivableSplitRepairedD7 Θ (ψ.imp φ)
  | hyp {φ : Formula n ProgVar PropVar} : φ ∈ Θ → DLDerivableSplitRepairedD7 Θ φ
  | mp {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplitRepairedD7 Θ φ → DLDerivableSplitRepairedD7 Θ (φ.imp ψ) →
      DLDerivableSplitRepairedD7 Θ ψ
  | monoBox {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplitRepairedD7 Θ (φ.imp ψ) →
      DLDerivableSplitRepairedD7 Θ ((Formula.box π φ).imp (.box π ψ))
  | monoDia {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar} :
      DLDerivableSplitRepairedD7 Θ (φ.imp ψ) →
      DLDerivableSplitRepairedD7 Θ ((Formula.dia π φ).imp (.dia π ψ))

end DLSystem

/-- The set `Thm_n = { φ ∈ Φ_n | ⊢_{𝐃𝐋_n} φ }` of theorems of `𝐃𝐋_n` (`main.tex:259`). -/
def Thm (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) :
    Set (Formula n ProgVar PropVar) :=
  { φ | DLDerivable (∅ : Set (Formula n ProgVar PropVar)) φ }

section DLSystem

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

theorem mem_thm_iff {φ : Formula n ProgVar PropVar} :
    φ ∈ Thm n ProgVar PropVar ↔ DLDerivable (∅ : Set (Formula n ProgVar PropVar)) φ := Iff.rfl

theorem dlDerivable_to_withMono {Θ : Set (Formula n ProgVar PropVar)}
    {φ : Formula n ProgVar PropVar} (h : DLDerivable Θ φ) :
    DLDerivableWithMono Θ φ := by
  induction h with
  | ax hax => exact DLDerivableWithMono.ax hax
  | hyp hmem => exact DLDerivableWithMono.hyp hmem
  | mp _ _ ih1 ih2 => exact DLDerivableWithMono.mp ih1 ih2

theorem dlWithMono_to_split {Θ : Set (Formula n ProgVar PropVar)}
    {φ : Formula n ProgVar PropVar} (h : DLDerivableWithMono Θ φ) :
    DLDerivableSplit Θ φ := by
  induction h with
  | ax hax => exact DLDerivableSplit.ax hax
  | hyp hmem => exact DLDerivableSplit.hyp hmem
  | mp _ _ ih1 ih2 => exact DLDerivableSplit.mp ih1 ih2
  | monoBox _ ih => exact DLDerivableSplit.monoBox ih
  | monoDia _ ih => exact DLDerivableSplit.monoDia ih

/-! ### Syntactic inconsistency of split-`↔` `𝐃𝐋_n` for all `n ≥ 3` -/

omit [NeZero n] in
private theorem pl_imp_self {P : Formula n ProgVar PropVar → Prop}
    (h1 : ∀ φ ψ : Formula n ProgVar PropVar, P (φ.imp (ψ.imp φ)))
    (h2 : ∀ φ ψ χ : Formula n ProgVar PropVar, P ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))))
    (h3 : ∀ φ ψ : Formula n ProgVar PropVar, P (((φ.imp ψ).imp ψ).imp ((ψ.imp φ).imp φ)))
    (hmp : ∀ {φ ψ : Formula n ProgVar PropVar}, P φ → P (φ.imp ψ) → P ψ)
    (φ : Formula n ProgVar PropVar) : P (φ.imp φ) := by
  -- From Ł1 and Ł2: `P (B → ((B → φ) → φ))` and `P (((B → φ) → φ) → (φ → φ))`
  let T : Formula n ProgVar PropVar := φ.imp (φ.imp φ)
  have hT : P T := h1 φ φ
  have hA : P (T.imp ((φ.imp T).imp T)) := h1 T (φ.imp T)
  have hB : P (((φ.imp T).imp T).imp ((T.imp φ).imp φ)) := h3 φ T
  have hC : P (T.imp ((T.imp φ).imp φ)) := hmp hB (hmp hA (h2 _ _ _))
  have hD : P ((T.imp φ).imp φ) := hmp hT hC
  have hE : P (φ.imp (T.imp φ)) := h1 φ T
  have hF : P (((T.imp φ).imp φ).imp (φ.imp φ)) := hmp hE (h2 _ _ _)
  exact hmp hD hF

private theorem dlSplit_inconsistent_core (hn : 3 ≤ n)
    {P : Formula n ProgVar PropVar → Prop}
    (hpl : ∀ {φ : Formula n ProgVar PropVar}, PLAxiom n ProgVar PropVar φ → P φ)
    (hd4 : ∀ (π : Prog n ProgVar PropVar) (c : LukChain n) (φ : Formula n ProgVar PropVar),
      P ((Formula.box π (φ.imp (.const c))).iff ((Formula.dia π φ).imp (.const c))))
    (hd10 : ∀ φ ψ : Formula n ProgVar PropVar, P ((Formula.box (.test φ) ψ).iff (φ.imp ψ)))
    (hd16 : ∀ φ ψ : Formula n ProgVar PropVar, P ((Formula.dia (.test φ) ψ).iff (φ.and ψ)))
    (hleft : ∀ {φ ψ : Formula n ProgVar PropVar}, P (φ.iff ψ) → P (φ.imp ψ))
    (hright : ∀ {φ ψ : Formula n ProgVar PropVar}, P (φ.iff ψ) → P (ψ.imp φ))
    (hmp : ∀ {φ ψ : Formula n ProgVar PropVar}, P φ → P (φ.imp ψ) → P ψ) :
    P (.const ⊥) ∧ ∀ φ, P φ := by
  have htrans : ∀ {A B C : Formula n ProgVar PropVar},
      P (A.imp B) → P (B.imp C) → P (A.imp C) := fun hab hbc ↦
    hmp hbc (hmp hab (hpl (PLAxiom.luk2 _ _ _)))
  have hid : ∀ φ : Formula n ProgVar PropVar, P (φ.imp φ) :=
    pl_imp_self (fun φ ψ ↦ hpl (PLAxiom.luk1 φ ψ))
      (fun φ ψ χ ↦ hpl (PLAxiom.luk2 φ ψ χ))
      (fun φ ψ ↦ hpl (PLAxiom.luk3 φ ψ)) hmp
  -- Step 1: `⊢ 1̄` from `⊢ 0̄ → 0̄` and bookkeeping `0 → 0 = 1`.
  have htop : P (.const ⊤) := by
    have h00 : ((⊥ : LukChain n).imp ⊥) = ⊤ := LukChain.imp_self ⊥
    have hbk := hright (hpl (PLAxiom.book_imp (⊥ : LukChain n) ⊥))
    rw [h00] at hbk
    exact hmp (hid (.const ⊥)) hbk
  -- Step 2: Pick `c = 1/(n-1)` in `𝐋_n`; since `n ≥ 3`, `c → 0 = (n-2)/(n-1)` and
  -- `c → (c → 0) = 1`.
  let c : LukChain n := ⟨⟨1, by omega⟩⟩
  let d : LukChain n := c.imp ⊥
  have hd_val : d.toFin.val = n - 2 := by
    change (c.imp ⊥).toFin.val = n - 2
    rw [LukChain.val_imp, LukChain.val_bot]
    change min (n - 1) ((n - 1) - 1 + 0) = n - 2
    omega
  have hcd : c.imp d = ⊤ := by
    rw [LukChain.imp_eq_top_iff, LukChain.le_iff_val, hd_val]
    change 1 ≤ n - 2
    omega
  -- Step 3: `⊢ c̄ → (c̄ → 0̄)`.
  have hc_imp_d : P ((Formula.const c).imp (.const d)) := by
    have hbk := hleft (hpl (PLAxiom.book_imp c d))
    rw [hcd] at hbk
    exact hmp htop hbk
  have hd_to_imp : P ((Formula.const d).imp ((Formula.const c).imp (.const ⊥))) :=
    hleft (hpl (PLAxiom.book_imp c ⊥))
  have hc_imp_neg : P ((Formula.const c).imp ((Formula.const c).imp (.const ⊥))) :=
    htrans hc_imp_d hd_to_imp
  -- Step 4: Via `(D10)`, `(D4)`, `(D16)` on `π = c̄?`, derive `⊢ c̄ → 0̄`, hence `⊢ d̄`.
  have hbox : P (Formula.box (.test (.const c)) ((Formula.const c).imp (.const ⊥))) :=
    hmp hc_imp_neg (hright (hd10 (.const c) ((Formula.const c).imp (.const ⊥))))
  have hdia_imp : P ((Formula.dia (.test (.const c)) (.const c)).imp (.const ⊥)) :=
    hmp hbox (hleft (hd4 (.test (.const c)) ⊥ (.const c)))
  have hand_to_dia :
      P (((Formula.const c).and (.const c)).imp (.dia (.test (.const c)) (.const c))) :=
    hright (hd16 (.const c) (.const c))
  have hc_to_and : P ((Formula.const c).imp ((Formula.const c).and (.const c))) := by
    have hbk := hleft (hpl (PLAxiom.book_and c c))
    rwa [inf_idem] at hbk
  have hc_to_bot : P ((Formula.const c).imp (.const ⊥)) :=
    htrans (htrans hc_to_and hand_to_dia) hdia_imp
  have hd_prov : P (.const d) :=
    hmp hc_to_bot (hright (hpl (PLAxiom.book_imp c ⊥)))
  -- Step 5: Descend from `k = n - 2` down to `k = 0` using `k → (k - 1) = n - 2 = d`.
  have hdesc : ∀ k : ℕ, (hk : k ≤ n - 2) →
      P (.const ⟨⟨n - 2 - k, by omega⟩⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (⟨⟨n - 2 - 0, by omega⟩⟩ : LukChain n) = d := by
        rw [LukChain.eq_iff_val, hd_val]
        change n - 2 - 0 = n - 2
        omega
      rwa [heq]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let a : LukChain n := ⟨⟨n - 2 - k, by omega⟩⟩
      let b : LukChain n := ⟨⟨n - 2 - (k + 1), by omega⟩⟩
      have hab : a.imp b = d := by
        rw [LukChain.eq_iff_val, LukChain.val_imp, hd_val]
        change min (n - 1) ((n - 1) - (n - 2 - k) + (n - 2 - (k + 1))) = n - 2
        omega
      have hbk := hleft (hpl (PLAxiom.book_imp a b))
      rw [hab] at hbk
      exact hmp hprev (hmp hd_prov hbk)
  have hbot : P (.const ⊥) := by
    have h0 := hdesc (n - 2) le_rfl
    have heq : (⟨⟨n - 2 - (n - 2), by omega⟩⟩ : LukChain n) = ⊥ := by
      rw [LukChain.eq_iff_val, LukChain.val_bot]
      change n - 2 - (n - 2) = 0
      omega
    rwa [heq] at h0
  refine ⟨hbot, fun φ ↦ ?_⟩
  have hneg_bot : P (Formula.const (⊥ : LukChain n)).neg := hid (.const ⊥)
  have h1 : P (φ.neg.imp (Formula.const (⊥ : LukChain n)).neg) :=
    hmp hneg_bot (hpl (PLAxiom.luk1 _ _))
  have h2 : P ((Formula.const (⊥ : LukChain n)).imp φ) :=
    hmp h1 (hpl (PLAxiom.luk4 (.const ⊥) φ))
  exact hmp hbot h2

/-- Under the standard split-`↔` Hilbert convention, `𝐃𝐋_n` is syntactically inconsistent
(`⊢ 0̄` and `∀ φ, ⊢ φ`) for every `n ≥ 3`. -/
theorem dlSplit_inconsistent (hn : 3 ≤ n) :
    DLDerivableSplit (∅ : Set (Formula n ProgVar PropVar)) (.const ⊥) ∧
    ∀ φ : Formula n ProgVar PropVar,
      DLDerivableSplit (∅ : Set (Formula n ProgVar PropVar)) φ :=
  dlSplit_inconsistent_core hn
    (fun h ↦ DLDerivableSplit.ax (DLAxiom.ofPL h))
    (fun π c φ ↦ DLDerivableSplit.ax (DLAxiom.d4 π c φ))
    (fun φ ψ ↦ DLDerivableSplit.ax (DLAxiom.d10 φ ψ))
    (fun φ ψ ↦ DLDerivableSplit.ax (DLAxiom.d16 φ ψ))
    DLDerivableSplit.iff_left
    DLDerivableSplit.iff_right
    DLDerivableSplit.mp

/-- Even after repairing the typo in Axiom `(D7)` (`main.tex:245`), split-`↔` `𝐃𝐋_n` remains
syntactically inconsistent (`⊢ 0̄` and `∀ φ, ⊢ φ`) for every `n ≥ 3`. -/
theorem dlSplitRepairedD7_inconsistent (hn : 3 ≤ n) :
    DLDerivableSplitRepairedD7 (∅ : Set (Formula n ProgVar PropVar)) (.const ⊥) ∧
    ∀ φ : Formula n ProgVar PropVar,
      DLDerivableSplitRepairedD7 (∅ : Set (Formula n ProgVar PropVar)) φ :=
  dlSplit_inconsistent_core hn
    (fun h ↦ DLDerivableSplitRepairedD7.ax (DLAxiomRepairedD7.ofPL h))
    (fun π c φ ↦ DLDerivableSplitRepairedD7.ax (DLAxiomRepairedD7.d4 π c φ))
    (fun φ ψ ↦ DLDerivableSplitRepairedD7.ax (DLAxiomRepairedD7.d10 φ ψ))
    (fun φ ψ ↦ DLDerivableSplitRepairedD7.ax (DLAxiomRepairedD7.d16 φ ψ))
    DLDerivableSplitRepairedD7.iff_left
    DLDerivableSplitRepairedD7.iff_right
    DLDerivableSplitRepairedD7.mp

/-! ### Non-derivability of `0̄` under pure conjunction-`↔` `𝐃𝐋_n` (`n ≥ 2`) and split `𝐃𝐋_2` -/

/-- Non-standard valuation collapsing `∧` and `[π]` to `⊤` and `⟨π⟩φ` to `φ`, showing that
under conjunction-`↔` without `∧`-elimination, `0̄` is not derivable in `𝐃𝐋_n` (even with
monotonicity rules) for any `n ≥ 2`. -/
private noncomputable def conjCollapseVal : Formula n ProgVar PropVar → LukChain n
  | .var _ => ⊤
  | .const c => c
  | .or φ ψ => conjCollapseVal φ ⊔ conjCollapseVal ψ
  | .and _ _ => ⊤
  | .imp φ ψ => (conjCollapseVal φ).imp (conjCollapseVal ψ)
  | .box _ _ => ⊤
  | .dia _ φ => conjCollapseVal φ

private theorem conjCollapseVal_neg (φ : Formula n ProgVar PropVar) :
    conjCollapseVal φ.neg = (conjCollapseVal φ).neg := by
  change (conjCollapseVal φ).imp ⊥ = (conjCollapseVal φ).neg
  exact LukChain.imp_bot _

theorem dlWithMono_not_derivable_bot (hn : 2 ≤ n) :
    ¬ DLDerivableWithMono (∅ : Set (Formula n ProgVar PropVar)) (.const ⊥) := by
  have hsound : ∀ φ, DLDerivableWithMono (∅ : Set (Formula n ProgVar PropVar)) φ →
      conjCollapseVal φ = ⊤ := by
    intro φ h
    induction h with
    | @ax ψ hax =>
      cases hax with
      | ofPL hpl =>
        cases hpl with
        | luk1 a b =>
          change (conjCollapseVal a).imp ((conjCollapseVal b).imp (conjCollapseVal a)) = ⊤
          rw [LukChain.imp_eq_top_iff, ← LukChain.odot_le_iff]
          exact LukChain.odot_le_right _ _
        | luk2 a b c =>
          change ((conjCollapseVal a).imp (conjCollapseVal b)).imp
            (((conjCollapseVal b).imp (conjCollapseVal c)).imp
              ((conjCollapseVal a).imp (conjCollapseVal c))) = ⊤
          rw [LukChain.imp_eq_top_iff, ← LukChain.odot_le_iff, ← LukChain.odot_le_iff]
          rw [LukChain.odot_le_iff]
          have h1 : (conjCollapseVal a).odot ((conjCollapseVal a).imp (conjCollapseVal b)) ≤
              conjCollapseVal b := (LukChain.odot_le_iff _ _ _).mpr le_rfl
          have h2 : (conjCollapseVal b).odot ((conjCollapseVal b).imp (conjCollapseVal c)) ≤
              conjCollapseVal c := (LukChain.odot_le_iff _ _ _).mpr le_rfl
          rw [← LukChain.odot_le_iff]
          calc (conjCollapseVal a).odot
                (((conjCollapseVal b).imp (conjCollapseVal c)).odot
                  ((conjCollapseVal a).imp (conjCollapseVal b)))
              = ((conjCollapseVal a).odot ((conjCollapseVal a).imp (conjCollapseVal b))).odot
                ((conjCollapseVal b).imp (conjCollapseVal c)) := by
                  rw [LukChain.odot_comm ((conjCollapseVal b).imp _), ← LukChain.odot_assoc]
            _ ≤ (conjCollapseVal b).odot ((conjCollapseVal b).imp (conjCollapseVal c)) :=
                  LukChain.odot_mono h1 le_rfl
            _ ≤ conjCollapseVal c := h2
        | luk3 a b =>
          change (((conjCollapseVal a).imp (conjCollapseVal b)).imp (conjCollapseVal b)).imp
            (((conjCollapseVal b).imp (conjCollapseVal a)).imp (conjCollapseVal a)) = ⊤
          rw [← LukChain.sup_eq_imp_imp, ← LukChain.sup_eq_imp_imp, sup_comm, LukChain.imp_self]
        | luk4 a b =>
          change ((conjCollapseVal b.neg).imp (conjCollapseVal a.neg)).imp
            ((conjCollapseVal a).imp (conjCollapseVal b)) = ⊤
          rw [conjCollapseVal_neg, conjCollapseVal_neg, LukChain.imp_neg_neg, LukChain.imp_self]
        | book_and _ _ | book_or _ _ | book_imp _ _ => rfl
      | d1 _ | d3 _ _ _ | d4 _ _ _ | d5 _ _ _ | d6 _ _ _ | d7 _ _ _ | d10 _ _ | d11 _ _ _
      | d12 _ _ _ | d13 _ _ _ | d16 _ _ => rfl
      | d2 _ _ _ | d8 _ _ =>
        change (⊤ : LukChain n).imp ⊤ = ⊤
        exact LukChain.imp_self ⊤
      | d9 _ φ₁ =>
        change (⊤ : LukChain n).imp ((conjCollapseVal φ₁).imp ⊤) = ⊤
        rw [LukChain.imp_top, LukChain.top_imp]
      | d14 _ φ₁ =>
        change (conjCollapseVal φ₁ ⊔ conjCollapseVal φ₁).imp (conjCollapseVal φ₁) = ⊤
        rw [sup_idem, LukChain.imp_self]
      | d15 _ φ₁ =>
        change (⊤ : LukChain n).imp ((conjCollapseVal φ₁).imp (conjCollapseVal φ₁)) = ⊤
        rw [LukChain.imp_self, LukChain.top_imp]
      | d17 _ =>
        change (⊤ : LukChain n) ⊔ ⊤ = ⊤
        simp
    | hyp hmem => exact False.elim hmem
    | mp _ _ ih1 ih2 =>
      change (conjCollapseVal _).imp (conjCollapseVal _) = ⊤ at ih2
      rw [ih1, LukChain.top_imp] at ih2
      exact ih2
    | monoBox _ _ =>
      change (⊤ : LukChain n).imp ⊤ = ⊤
      exact LukChain.imp_self ⊤
    | monoDia _ ih => exact ih
  intro hbot
  have h := hsound (.const ⊥) hbot
  exact LukChain.bot_ne_top hn h

theorem dl_not_derivable_bot (hn : 2 ≤ n) :
    ¬ DLDerivable (∅ : Set (Formula n ProgVar PropVar)) (.const ⊥) :=
  fun h ↦ dlWithMono_not_derivable_bot hn (dlDerivable_to_withMono h)

end DLSystem

end

end Papers.arxiv_2501_09285
