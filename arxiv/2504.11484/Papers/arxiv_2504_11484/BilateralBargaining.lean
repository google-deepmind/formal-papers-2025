module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lü, "The Coase Theorem and Ideal
   Exchanges", arXiv:2504.11484 (v6), https://arxiv.org/abs/2504.11484v6. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11484.Foundations
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-!
# Bilateral Bargaining Dynamics and Counterexamples

Formalization of Section 4 of Daniel Lü, *"The Coase Theorem and Ideal Exchanges"*
(`arXiv:2504.11484v6`), under standard Lean axioms.

## Main declarations

- **Convergence of bilateral bargaining**: `IsBilateralProcess.no_swap_of_step_eq`,
  `IsBilateralProcess.eq_add_of_step_eq`, `convergence_lemma_card_bound`, `convergence_lemma`,
  `convergence_lemma_of_initial`.
- **Counterexamples to convergence under weakened `(C1)`**: `NoFrameDoubleCoincidence`,
  `DoubleCoincidence.noFrame`, `NoFrameDoubleCoincidence.literal`,
  `exists_counterexample_convergence_literal_C1`,
  `exists_counterexample_convergence_no_frame_C1`.
- **Non-invariance of ultimate outcomes**: `IsOutcomeInvariant`, `InvarianceProp`,
  `not_isOutcomeInvariant_fin_add_two`, `not_invarianceProp`.
- **Pareto suboptimality of bilateral outcomes**: `BilateralUltimateParetoOptimal`,
  `CoaseTheoremv1`, `disproofPrefList`, `disproofEconomy`, `disproofPref_iff_exists_lt`,
  `disproofInit`, `disproofTraj`, `isBilateralProcess_disproofTraj`, `disproofAlt`,
  `not_isParetoOptimal_disproofInit`, `not_bilateralUltimateParetoOptimal_disproofEconomy`,
  `primary_disproof`.

## Source correspondence

Anchored to Section 4 of
`The_Coase_Theorem_And_Ideal_Exchanges.tex` (`arXiv:2504.11484v6`):

- **Convergence Lemma**: `convergence_lemma_card_bound`,
  `convergence_lemma`, `convergence_lemma_of_initial`.
- **Invariance of the Ultimate Outcome and Refutation**:
  `IsOutcomeInvariant`, `InvarianceProp`, `not_isOutcomeInvariant_fin_add_two`,
  `not_invarianceProp`.
- **Bilateral Pareto Suboptimality and Primary Disproof**: `BilateralUltimateParetoOptimal`,
  `CoaseTheoremv1`,
  `disproofPrefList`, `disproofEconomy`, `disproofPref_iff_exists_lt`, `disproofInit`,
  `disproofTraj`, `isBilateralProcess_disproofTraj`, `disproofAlt`,
  `not_isParetoOptimal_disproofInit`, `not_bilateralUltimateParetoOptimal_disproofEconomy`,
  `primary_disproof`.

## Formalization Notes

1. **Literal and frame-free `(C1)` vs. the Convergence Lemma**: The literal symbolic formula of
   `(C1)` (`LiteralDoubleCoincidence`) neither binds the executed swap to a mutually beneficial
   trade nor preserves non-participating agents' bundles, admitting non-convergent alternating
   trajectories (`exists_counterexample_convergence_literal_C1`). Even when the executed swap is
   constrained to be mutually beneficial (`NoFrameDoubleCoincidence`), omitting third-party
   bundle invariance still permits non-convergent alternating trajectories on four agents and
   four resources (`exists_counterexample_convergence_no_frame_C1`). Requiring full
   `DoubleCoincidence` (`IsBilateralProcess`) restores convergence within `|A| ^ |R|` steps
   (`convergence_lemma_card_bound`).
-/

public section

namespace Papers.arxiv_2504_11484

/-! ### Convergence of bilateral bargaining processes -/

section Convergence

private theorem IsBilateralProcess.rel_of_lt {A R : Type*}
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsBilateralProcess W I)
    {a : A} {t₁ t₂ : ℕ} (hstep : (I t₁ a, I (t₁ + 1) a) ∈ W a) (hle : t₁ + 1 ≤ t₂) :
    (I t₁ a, I t₂ a) ∈ W a := by
  induction hle with
  | refl => exact hstep
  | @step m _ ih =>
    rcases hI.monotone_step m a with heq | hlt
    · exact heq ▸ ih
    · exact hW.trans ih hlt

/-- If a bilateral bargaining process repeats its allocation across consecutive steps `t` and
`t + 1` under rational preferences, then no mutually beneficial swap exists at step `t`. -/
theorem IsBilateralProcess.no_swap_of_step_eq {A R : Type*}
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsBilateralProcess W I)
    {t : ℕ} (heq : I (t + 1) = I t) :
    ∀ a b : A, ∀ R₁ R₂ : Set R, ¬ IsBeneficialSwap W (I t) a b R₁ R₂ := by
  intro a b R₁ R₂ hswap
  obtain ⟨_, _, hDC, _⟩ := isBilateralProcess_iff.mp hI
  obtain ⟨a', _, R₁', R₂', hswap', ha', _⟩ :=
    (doubleCoincidence_iff.mp hDC) t ⟨a, b, R₁, R₂, hswap⟩
  have hbund : (I t a' \ R₁') ∪ R₂' = I t a' := by rw [← ha', heq]
  have himp := (isBeneficialSwap_iff.mp hswap').2.2.2.2.2.1
  rw [hbund] at himp
  exact hW.irrefl a' (I t a') himp

/-- Once a bilateral bargaining process under rational preferences repeats its allocation across
consecutive steps `t` and `t + 1`, it remains constant at `I t` for all subsequent steps
`t + k`. -/
theorem IsBilateralProcess.eq_add_of_step_eq {A R : Type*}
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsBilateralProcess W I)
    {t : ℕ} (heq : I (t + 1) = I t) (k : ℕ) : I t = I (t + k) := by
  have hno := hI.no_swap_of_step_eq hW heq
  obtain ⟨_, _, _, hStag⟩ := isBilateralProcess_iff.mp hI
  have hstag := (bilateralStagnation_iff W I).mp hStag
  symm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    refine (hstag (t + k) fun a b R₁ R₂ hswap ↦ ?_).trans ih
    rw [ih] at hswap
    exact hno a b R₁ R₂ hswap

/-- Every bilateral bargaining process over finite agent and resource sets under rational
preferences stabilizes within at most `|A| ^ |R|` steps. -/
theorem convergence_lemma_card_bound {A R : Type*} [Fintype A] [Fintype R]
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsBilateralProcess W I) :
    ∃ t : ℕ, t ≤ Fintype.card A ^ Fintype.card R ∧ ∀ k : ℕ, I t = I (t + k) := by
  let N := Fintype.card A ^ Fintype.card R
  let f : Fin (N + 1) → Distribution A R :=
    fun i ↦ Distribution.ofIsDistribution (I i.val) (hI.isDistribution i.val)
  have hcard : Fintype.card (Distribution A R) < Fintype.card (Fin (N + 1)) := by
    rw [Distribution.card_eq, Fintype.card_fin]
    exact Nat.lt_succ_self N
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hIeq : I i.val = I j.val := by
    have hcoe := congrArg (DFunLike.coe : Distribution A R → A → Set R) hfeq
    simpa [f] using hcoe
  have hpair : ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₁ ≤ N ∧ I t₁ = I t₂ := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ i.isLt, hIeq⟩
    · exact False.elim (hij rfl)
    · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ j.isLt, hIeq.symm⟩
  obtain ⟨t₁, t₂, hlt, ht₁N, hIeq'⟩ := hpair
  have hstep : I (t₁ + 1) = I t₁ := by
    by_contra hne
    rcases hI.step_cases t₁ with heq | ⟨a, _, R₁, R₂, hswap, hswap_eq⟩
    · exact hne heq
    · have ha_step : (I t₁ a, I (t₁ + 1) a) ∈ W a := by
        rw [hswap_eq, swapBundles_apply_left]
        exact (isBeneficialSwap_iff.mp hswap).2.2.2.2.2.1
      have ha_loop : (I t₁ a, I t₂ a) ∈ W a := hI.rel_of_lt hW ha_step hlt
      rw [← hIeq'] at ha_loop
      exact hW.irrefl a (I t₁ a) ha_loop
  exact ⟨t₁, ht₁N, hI.eq_add_of_step_eq hW hstep⟩

/-- Every bilateral bargaining process over finite agent and resource sets under rational
preferences eventually reaches a permanent allocation. -/
theorem convergence_lemma {A R : Type*} [Finite A] [Finite R]
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsBilateralProcess W I) :
    ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) := by
  cases nonempty_fintype A
  cases nonempty_fintype R
  obtain ⟨t, _, ht⟩ := convergence_lemma_card_bound hW hI
  exact ⟨t, ht⟩

/-- For every initial distribution over finite agent and resource sets under rational
preferences, there exists a bilateral bargaining process starting from that distribution that
stabilizes in finitely many steps. -/
theorem convergence_lemma_of_initial {A R : Type*} [Finite A] [Finite R]
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    (I₀ : A → Set R) (hI₀ : IsDistribution I₀) :
    ∃ I : ℕ → A → Set R,
      I 0 = I₀ ∧ IsBilateralProcess W I ∧ ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) := by
  obtain ⟨I, h0, hI⟩ := exists_isBilateralProcess_of_isDistribution W I₀ hI₀
  exact ⟨I, h0, hI, convergence_lemma hW hI⟩

end Convergence

/-! ### Counterexamples to convergence under literal and frame-free `(C1)` -/

section ConvergenceCounterexamples

/-- Weakened double-coincidence condition requiring that whenever a mutually beneficial
bilateral swap exists at step `t`, some mutually beneficial swap is executed between two
agents `a` and `b` at step `t + 1`, without requiring third-party bundle invariance. -/
@[expose]
def NoFrameDoubleCoincidence {A R : Type*}
    (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ, (∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂) →
    ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
      I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁

/-- Definitional equality for `NoFrameDoubleCoincidence`. -/
theorem noFrameDoubleCoincidence_def {A R : Type*}
    (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    NoFrameDoubleCoincidence W I =
      (∀ t : ℕ, (∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂) →
        ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
          I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁) := rfl

/-- Logical characterization of `NoFrameDoubleCoincidence`. -/
theorem noFrameDoubleCoincidence_iff {A R : Type*}
    {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    NoFrameDoubleCoincidence W I ↔
      (∀ t : ℕ, (∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂) →
        ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
          I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁) := Iff.rfl

/-- `DoubleCoincidence` implies `NoFrameDoubleCoincidence`. -/
theorem DoubleCoincidence.noFrame {A R : Type*}
    {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R}
    (h : DoubleCoincidence W I) : NoFrameDoubleCoincidence W I := by
  intro t hex
  obtain ⟨a, b, R₁, R₂, hswap, ha, hb, _⟩ := (doubleCoincidence_iff.mp h) t hex
  exact ⟨a, b, R₁, R₂, hswap, ha, hb⟩

/-- `NoFrameDoubleCoincidence` implies `LiteralDoubleCoincidence`. -/
theorem NoFrameDoubleCoincidence.literal {A R : Type*}
    {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R}
    (h : NoFrameDoubleCoincidence W I) : LiteralDoubleCoincidence W I := by
  intro t ⟨a, b, hab, R₁, R₂, h1, h2⟩
  have hex : ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ :=
    ⟨a, b, R₁, R₂, isBeneficialSwap_iff.mpr ⟨hab, h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1, h2.2⟩⟩
  obtain ⟨a', b', R₁', R₂', hswap, ha', hb'⟩ := h t hex
  exact ⟨a', b', (isBeneficialSwap_iff.mp hswap).1, R₁', R₂', ha', hb'⟩

private theorem not_stabilizes_of_alternating {A R : Type*} {I : ℕ → A → Set R}
    (a : A) (r : R) (h : ∀ t : ℕ, (r ∈ I t a ↔ ¬ r ∈ I (t + 1) a)) :
    ¬ ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) := by
  rintro ⟨t, ht⟩
  have heq : I t a = I (t + 1) a := congrFun (ht 1) a
  have hiff := h t
  rw [heq] at hiff
  exact iff_not_self hiff

/-- Counterexample showing that `LiteralDoubleCoincidence` together with
`IsWellDefinedOwnership`, `HasNoUnclaimedResources`, and `BilateralStagnation` does not imply
convergence on a two-agent, two-resource exchange economy. -/
theorem exists_counterexample_convergence_literal_C1 :
    ∃ (E : ExchangeEconomy (Fin 2) (Fin 2)) (I : ℕ → Fin 2 → Set (Fin 2)),
      IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
        LiteralDoubleCoincidence E.pref I ∧ BilateralStagnation E.pref I ∧
        ¬ ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) := by
  classical
  let rank : Fin 2 → Set (Fin 2) → ℕ := fun a X ↦
    if a = 0 then
      if (0 : Fin 2) ∈ X then (if (1 : Fin 2) ∈ X then 3 else 0)
      else (if (1 : Fin 2) ∈ X then 1 else 2)
    else
      (if (0 : Fin 2) ∈ X then 2 else 0) + (if (1 : Fin 2) ∈ X then 1 else 0)
  have hrank : ∀ a : Fin 2, Function.Injective (rank a) := by
    intro a X Y hXY; ext x
    fin_cases a <;>
      by_cases h0X : (0 : Fin 2) ∈ X <;> by_cases h0Y : (0 : Fin 2) ∈ Y <;>
      by_cases h1X : (1 : Fin 2) ∈ X <;> by_cases h1Y : (1 : Fin 2) ∈ Y <;>
      fin_cases x <;> simp_all [rank]
  let E := ExchangeEconomy.ofRank rank hrank
  let I : ℕ → Fin 2 → Set (Fin 2) := fun t a ↦
    if Even t then (if a = 0 then {0} else {1}) else (if a = 0 then {1} else {0})
  have hown : IsWellDefinedOwnership I := by
    intro t a b hab
    dsimp only [I]
    split_ifs <;> fin_cases a <;> fin_cases b <;> simp_all
  have hunclaim : HasNoUnclaimedResources I := by
    intro t
    refine Set.eq_univ_of_forall fun r ↦ ?_
    by_cases ht : Even t <;> fin_cases r
    · exact Set.mem_iUnion.mpr ⟨0, by simp [I, ht]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [I, ht]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [I, ht]⟩
    · exact Set.mem_iUnion.mpr ⟨0, by simp [I, ht]⟩
  have hlit : LiteralDoubleCoincidence E.pref I := by
    intro t _
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      exact ⟨0, 1, by decide, {0}, {1}, by simp [I, ht, ht1], by simp [I, ht, ht1]⟩
    · have ht1 : Even (t + 1) := Nat.even_add_one.mpr ht
      exact ⟨0, 1, by decide, {1}, {0}, by simp [I, ht, ht1], by simp [I, ht, ht1]⟩
  have hstag : BilateralStagnation E.pref I := by
    rw [bilateralStagnation_iff]
    intro t hno
    by_cases ht : Even t
    · refine False.elim (hno 0 1 {0} {1} (isBeneficialSwap_iff.mpr
        ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩))
      · simp [E, rank]
      · simp [E, rank]
      · simp [I, ht]
      · simp [I, ht]
      · simp [I, ht, E, rank]
      · simp [I, ht, E, rank]
    · refine False.elim (hno 0 1 {1} ∅ (isBeneficialSwap_iff.mpr
        ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩))
      · simp [E, rank]
      · simp [E, rank]
      · simp [I, ht]
      · simp
      · simp [I, ht, E, rank]
      · simp [I, ht, E, rank]
  have hnonconv : ¬ ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) := by
    refine not_stabilizes_of_alternating 0 0 fun t ↦ ?_
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp [I, ht, ht1]
    · have ht1 : Even (t + 1) := Nat.even_add_one.mpr ht
      simp [I, ht, ht1]
  exact ⟨E, I, hown, hunclaim, hlit, hstag, hnonconv⟩

/-- Counterexample showing that `NoFrameDoubleCoincidence` together with
`IsWellDefinedOwnership`, `HasNoUnclaimedResources`, and `BilateralStagnation` does not imply
convergence on a four-agent, four-resource exchange economy. -/
theorem exists_counterexample_convergence_no_frame_C1 :
    ∃ (E : ExchangeEconomy (Fin 4) (Fin 4)) (I : ℕ → Fin 4 → Set (Fin 4)),
      IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
        NoFrameDoubleCoincidence E.pref I ∧ BilateralStagnation E.pref I ∧
        ¬ ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) := by
  classical
  let bits : Set (Fin 4) → ℕ := fun X ↦
    (if (0 : Fin 4) ∈ X then 1 else 0) + 2 * (if (1 : Fin 4) ∈ X then 1 else 0) +
      4 * (if (2 : Fin 4) ∈ X then 1 else 0) + 8 * (if (3 : Fin 4) ∈ X then 1 else 0)
  have bits_inj : Function.Injective bits := by
    intro X Y hXY
    dsimp only [bits] at hXY
    have h0 : (0 : Fin 4) ∈ X ↔ (0 : Fin 4) ∈ Y := by
      by_cases h0X : (0 : Fin 4) ∈ X <;> by_cases h0Y : (0 : Fin 4) ∈ Y <;>
        simp only [h0X, h0Y, ↓reduceIte, iff_self, true_iff, false_iff] at hXY ⊢ <;> omega
    simp only [h0] at hXY
    have h1 : (1 : Fin 4) ∈ X ↔ (1 : Fin 4) ∈ Y := by
      by_cases h1X : (1 : Fin 4) ∈ X <;> by_cases h1Y : (1 : Fin 4) ∈ Y <;>
        simp only [h1X, h1Y, ↓reduceIte, iff_self, true_iff, false_iff] at hXY ⊢ <;> omega
    simp only [h1] at hXY
    have h2 : (2 : Fin 4) ∈ X ↔ (2 : Fin 4) ∈ Y := by
      by_cases h2X : (2 : Fin 4) ∈ X <;> by_cases h2Y : (2 : Fin 4) ∈ Y <;>
        simp only [h2X, h2Y, ↓reduceIte, iff_self, true_iff, false_iff] at hXY ⊢ <;> omega
    simp only [h2] at hXY
    have h3 : (3 : Fin 4) ∈ X ↔ (3 : Fin 4) ∈ Y := by
      by_cases h3X : (3 : Fin 4) ∈ X <;> by_cases h3Y : (3 : Fin 4) ∈ Y <;>
        simp only [h3X, h3Y, ↓reduceIte, iff_self, true_iff, false_iff] at hXY ⊢ <;> omega
    ext r
    fin_cases r <;> assumption
  let rank : Fin 4 → Set (Fin 4) → ℕ := fun a X ↦
    if a = 1 then Equiv.swap 1 2 (bits X)
    else if a = 3 then Equiv.swap 4 8 (bits X)
    else bits X
  have hrank : ∀ a : Fin 4, Function.Injective (rank a) := by
    intro a
    fin_cases a
    · exact bits_inj
    · exact (Equiv.swap 1 2).injective.comp bits_inj
    · exact bits_inj
    · exact (Equiv.swap 4 8).injective.comp bits_inj
  let E := ExchangeEconomy.ofRank rank hrank
  let evenBundle : Fin 4 → Set (Fin 4)
    | 0 => {0}
    | 1 => {1}
    | 2 => {3}
    | 3 => {2}
  let oddBundle : Fin 4 → Set (Fin 4)
    | 0 => {1}
    | 1 => {0}
    | 2 => {2}
    | 3 => {3}
  let I : ℕ → Fin 4 → Set (Fin 4) := fun t ↦ if Even t then evenBundle else oddBundle
  have hown : IsWellDefinedOwnership I := by
    intro t a b hab
    dsimp only [I]
    split_ifs <;> fin_cases a <;> fin_cases b <;> simp_all [evenBundle, oddBundle]
  have hunclaim : HasNoUnclaimedResources I := by
    intro t
    refine Set.eq_univ_of_forall fun r ↦ ?_
    by_cases ht : Even t <;> fin_cases r
    · exact Set.mem_iUnion.mpr ⟨0, by simp [I, ht, evenBundle]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [I, ht, evenBundle]⟩
    · exact Set.mem_iUnion.mpr ⟨3, by simp [I, ht, evenBundle]⟩
    · exact Set.mem_iUnion.mpr ⟨2, by simp [I, ht, evenBundle]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [I, ht, oddBundle]⟩
    · exact Set.mem_iUnion.mpr ⟨0, by simp [I, ht, oddBundle]⟩
    · exact Set.mem_iUnion.mpr ⟨2, by simp [I, ht, oddBundle]⟩
    · exact Set.mem_iUnion.mpr ⟨3, by simp [I, ht, oddBundle]⟩
  have hswap_even : ∀ t : ℕ, Even t → IsBeneficialSwap E.pref (I t) 0 1 {0} {1} := by
    intro t ht
    refine isBeneficialSwap_iff.mpr ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [E, rank, bits]
    · simp [E, rank, bits]
    · simp [I, ht, evenBundle]
    · simp [I, ht, evenBundle]
    · simp [I, ht, evenBundle, E, rank, bits]
    · simp [I, ht, evenBundle, E, rank, bits]
  have hswap_odd : ∀ t : ℕ, ¬ Even t → IsBeneficialSwap E.pref (I t) 2 3 {2} {3} := by
    intro t ht
    refine isBeneficialSwap_iff.mpr ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [E, rank, bits]
    · simp [E, rank, bits]
    · simp [I, ht, oddBundle]
    · simp [I, ht, oddBundle]
    · simp [I, ht, oddBundle, E, rank, bits]
    · simp [I, ht, oddBundle, E, rank, bits]
  have hnoFrame : NoFrameDoubleCoincidence E.pref I := by
    intro t _
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      exact ⟨0, 1, {0}, {1}, hswap_even t ht,
        by simp [I, ht, ht1, evenBundle, oddBundle],
        by simp [I, ht, ht1, evenBundle, oddBundle]⟩
    · have ht1 : Even (t + 1) := Nat.even_add_one.mpr ht
      exact ⟨2, 3, {2}, {3}, hswap_odd t ht,
        by simp [I, ht, ht1, evenBundle, oddBundle],
        by simp [I, ht, ht1, evenBundle, oddBundle]⟩
  have hstag : BilateralStagnation E.pref I := by
    rw [bilateralStagnation_iff]
    intro t hno
    by_cases ht : Even t
    · exact False.elim (hno 0 1 {0} {1} (hswap_even t ht))
    · exact False.elim (hno 2 3 {2} {3} (hswap_odd t ht))
  have hnonconv : ¬ ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) := by
    refine not_stabilizes_of_alternating 0 0 fun t ↦ ?_
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp [I, ht, ht1, evenBundle, oddBundle]
    · have ht1 : Even (t + 1) := Nat.even_add_one.mpr ht
      simp [I, ht, ht1, evenBundle, oddBundle]
  exact ⟨E, I, hown, hunclaim, hnoFrame, hstag, hnonconv⟩

end ConvergenceCounterexamples

/-! ### Non-invariance of the ultimate outcome -/

section Invariance

/-- Outcome invariance of a preference profile `W`: any two bilateral bargaining processes
starting from distinct initial distributions converge to the same ultimate distribution `α`. -/
@[expose]
def IsOutcomeInvariant {A R : Type*} (W : A → Set (Set R × Set R)) : Prop :=
  ∀ I I' : ℕ → A → Set R, IsBilateralProcess W I → IsBilateralProcess W I' → I 0 ≠ I' 0 →
    ∃ α : A → Set R, ∃ t t' : ℕ, ∀ k k' : ℕ, I (t + k) = α ∧ I' (t' + k') = α

/-- Definitional equality for `IsOutcomeInvariant`. -/
theorem isOutcomeInvariant_def {A R : Type*} (W : A → Set (Set R × Set R)) :
    IsOutcomeInvariant W =
      (∀ I I' : ℕ → A → Set R, IsBilateralProcess W I → IsBilateralProcess W I' → I 0 ≠ I' 0 →
        ∃ α : A → Set R, ∃ t t' : ℕ, ∀ k k' : ℕ, I (t + k) = α ∧ I' (t' + k') = α) := rfl

/-- Logical characterization of `IsOutcomeInvariant`. -/
theorem isOutcomeInvariant_iff {A R : Type*} {W : A → Set (Set R × Set R)} :
    IsOutcomeInvariant W ↔
      (∀ I I' : ℕ → A → Set R, IsBilateralProcess W I → IsBilateralProcess W I' → I 0 ≠ I' 0 →
        ∃ α : A → Set R, ∃ t t' : ℕ, ∀ k k' : ℕ, I (t + k) = α ∧ I' (t' + k') = α) := Iff.rfl

/-- Outcome-invariance proposition asserting that under rational preferences over nonempty finite
agent and resource sets, all bilateral bargaining processes converge to the same ultimate
distribution regardless of initial allocation. -/
@[expose]
def InvarianceProp : Prop :=
  ∀ (A R : Type) [Nonempty A] [Finite A] [Nonempty R] [Finite R]
    (W : A → Set (Set R × Set R)), IsRationalPref W → IsOutcomeInvariant W

/-- Definitional equality for `InvarianceProp`. -/
theorem invarianceProp_def :
    InvarianceProp =
      (∀ (A R : Type) [Nonempty A] [Finite A] [Nonempty R] [Finite R]
        (W : A → Set (Set R × Set R)), IsRationalPref W → IsOutcomeInvariant W) := rfl

/-- Logical characterization of `InvarianceProp`. -/
theorem invarianceProp_iff :
    InvarianceProp ↔
      (∀ (A R : Type) [Nonempty A] [Finite A] [Nonempty R] [Finite R]
        (W : A → Set (Set R × Set R)), IsRationalPref W → IsOutcomeInvariant W) := Iff.rfl

/-- For every `n : ℕ`, there exists a rational exchange economy with `n + 2` agents and a single
resource whose bilateral bargaining outcome depends on the initial distribution. -/
theorem not_isOutcomeInvariant_fin_add_two (n : ℕ) :
    ∃ E : ExchangeEconomy (Fin (n + 2)) (Fin 1), ¬ IsOutcomeInvariant E.pref := by
  classical
  let rank : Fin (n + 2) → Set (Fin 1) → ℕ := fun _ X ↦ if (0 : Fin 1) ∈ X then 1 else 0
  have hrank : ∀ a : Fin (n + 2), Function.Injective (rank a) := by
    intro _ X Y hXY
    ext r
    fin_cases r
    by_cases hX : (0 : Fin 1) ∈ X <;> by_cases hY : (0 : Fin 1) ∈ Y <;> simp_all [rank]
  let E := ExchangeEconomy.ofRank rank hrank
  let constTraj : Fin (n + 2) → ℕ → Fin (n + 2) → Set (Fin 1) :=
    fun a₀ _ a ↦ Set.ofPred fun (_ : Fin 1) ↦ a = a₀
  have hproc : ∀ a₀ : Fin (n + 2), IsBilateralProcess E.pref (constTraj a₀) := by
    intro a₀
    refine isBilateralProcess_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro _ a b hab
      exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.trans hb.symm)
    · intro _
      exact Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨a₀, rfl⟩
    · refine doubleCoincidence_iff.mpr fun _ ⟨a, b, R₁, R₂, hswap⟩ ↦ ?_
      have h1 := (isBeneficialSwap_iff.mp hswap).2.1
      have h2 := (isBeneficialSwap_iff.mp hswap).2.2.1
      simp only [E, ExchangeEconomy.ofRank_pref, mem_rankPref_iff] at h1 h2
      exact False.elim (lt_asymm h1 h2)
    · intro _ _ _
      rfl
  refine ⟨E, fun hInv ↦ ?_⟩
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hinit : constTraj 0 0 ≠ constTraj 1 0 := by
    intro heq
    have hmem : (0 : Fin 1) ∈ constTraj 0 0 0 := rfl
    rw [heq] at hmem
    exact h01 hmem
  obtain ⟨α, t, t', hconv⟩ := hInv (constTraj 0) (constTraj 1) (hproc 0) (hproc 1) hinit
  obtain ⟨ht, ht'⟩ := hconv 0 0
  have hmem : (0 : Fin 1) ∈ constTraj 0 (t + 0) 0 := rfl
  rw [ht, ← ht'] at hmem
  exact h01 hmem

/-- Refutation of the outcome-invariance proposition for bilateral bargaining. -/
theorem not_invarianceProp : ¬ InvarianceProp := by
  intro hInv
  obtain ⟨E, hnot⟩ := not_isOutcomeInvariant_fin_add_two 0
  exact hnot (hInv (Fin 2) (Fin 1) E.pref E.rational)

end Invariance

/-! ### Pareto suboptimality of bilateral outcomes and primary disproof -/

section PrimaryDisproof

/-- Property that every ultimate distribution reached by a bilateral bargaining process under
preference profile `W` is Pareto optimal. -/
@[expose]
def BilateralUltimateParetoOptimal {A R : Type*} (W : A → Set (Set R × Set R)) : Prop :=
  ∀ I : ℕ → A → Set R, IsBilateralProcess W I →
    ∀ α : A → Set R, (∃ t : ℕ, ∀ k : ℕ, I (t + k) = α) → IsParetoOptimal W α

/-- Definitional equality for `BilateralUltimateParetoOptimal`. -/
theorem bilateralUltimateParetoOptimal_def {A R : Type*} (W : A → Set (Set R × Set R)) :
    BilateralUltimateParetoOptimal W =
      (∀ I : ℕ → A → Set R, IsBilateralProcess W I →
        ∀ α : A → Set R, (∃ t : ℕ, ∀ k : ℕ, I (t + k) = α) → IsParetoOptimal W α) := rfl

/-- Logical characterization of `BilateralUltimateParetoOptimal`. -/
theorem bilateralUltimateParetoOptimal_iff {A R : Type*} {W : A → Set (Set R × Set R)} :
    BilateralUltimateParetoOptimal W ↔
      (∀ I : ℕ → A → Set R, IsBilateralProcess W I →
        ∀ α : A → Set R, (∃ t : ℕ, ∀ k : ℕ, I (t + k) = α) → IsParetoOptimal W α) := Iff.rfl

/-- Bilateral Coase proposition asserting that under rational preferences over nonempty finite
agent and resource sets, every ultimate distribution of bilateral bargaining is Pareto
optimal. -/
@[expose]
def CoaseTheoremv1 : Prop :=
  ∀ (A R : Type) [Nonempty A] [Finite A] [Nonempty R] [Finite R]
    (W : A → Set (Set R × Set R)), IsRationalPref W → BilateralUltimateParetoOptimal W

/-- Definitional equality for `CoaseTheoremv1`. -/
theorem coaseTheoremv1_def :
    CoaseTheoremv1 =
      (∀ (A R : Type) [Nonempty A] [Finite A] [Nonempty R] [Finite R]
        (W : A → Set (Set R × Set R)), IsRationalPref W → BilateralUltimateParetoOptimal W) := rfl

/-- Logical characterization of `CoaseTheoremv1`. -/
theorem coaseTheoremv1_iff :
    CoaseTheoremv1 ↔
      (∀ (A R : Type) [Nonempty A] [Finite A] [Nonempty R] [Finite R]
        (W : A → Set (Set R × Set R)),
        IsRationalPref W → BilateralUltimateParetoOptimal W) := Iff.rfl

/-- Strict linear preference lists for the three agents in the bilateral Pareto-suboptimality
counterexample, ordered from least preferred (index `0`) to most preferred (index `7`). -/
def disproofPrefList : Fin 3 → Fin 8 → Set (Fin 3)
  | 0 => ![∅, {2}, {0}, {1}, {2, 0}, {2, 1}, {0, 1}, {0, 1, 2}]
  | 1 => ![∅, {1}, {2}, {0}, {1, 2}, {1, 0}, {2, 0}, {0, 1, 2}]
  | 2 => ![∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]

private def tripleIdx (p₀ p₁ p₂ : Prop) [Decidable p₀] [Decidable p₁] [Decidable p₂] : Fin 8 :=
  if p₀ then (if p₁ then (if p₂ then 7 else 4) else (if p₂ then 5 else 1))
  else (if p₁ then (if p₂ then 6 else 2) else (if p₂ then 3 else 0))

private noncomputable def disproofIdx (a : Fin 3) (X : Set (Fin 3)) : Fin 8 := by
  classical
  exact match a with
  | 0 => tripleIdx ((2 : Fin 3) ∈ X) ((0 : Fin 3) ∈ X) ((1 : Fin 3) ∈ X)
  | 1 => tripleIdx ((1 : Fin 3) ∈ X) ((2 : Fin 3) ∈ X) ((0 : Fin 3) ∈ X)
  | 2 => tripleIdx ((0 : Fin 3) ∈ X) ((1 : Fin 3) ∈ X) ((2 : Fin 3) ∈ X)

private theorem disproofPrefList_disproofIdx (a : Fin 3) (X : Set (Fin 3)) :
    disproofPrefList a (disproofIdx a X) = X := by
  classical
  fin_cases a <;>
    by_cases h0 : (0 : Fin 3) ∈ X <;>
    by_cases h1 : (1 : Fin 3) ∈ X <;>
    by_cases h2 : (2 : Fin 3) ∈ X <;>
    ext r <;> fin_cases r <;> simp_all [disproofPrefList, disproofIdx, tripleIdx]

private theorem disproofIdx_disproofPrefList (a : Fin 3) (i : Fin 8) :
    disproofIdx a (disproofPrefList a i) = i := by
  classical
  fin_cases a <;> fin_cases i <;> simp [disproofPrefList, disproofIdx, tripleIdx]

private theorem disproofIdx_injective (a : Fin 3) :
    Function.Injective (fun X ↦ (disproofIdx a X).val) := by
  intro X Y hXY
  have hfin : disproofIdx a X = disproofIdx a Y := Fin.ext hXY
  rw [← disproofPrefList_disproofIdx a X, ← disproofPrefList_disproofIdx a Y, hfin]

/-- Three-agent, three-resource rational exchange economy demonstrating that bilateral bargaining
can stagnate at a Pareto-suboptimal allocation. -/
noncomputable def disproofEconomy : ExchangeEconomy (Fin 3) (Fin 3) :=
  ExchangeEconomy.ofRank (fun a X ↦ (disproofIdx a X).val) disproofIdx_injective

/-- Characterization of preferences in `disproofEconomy` via strict index order in
`disproofPrefList`. -/
theorem disproofPref_iff_exists_lt (a : Fin 3) (X Y : Set (Fin 3)) :
    (X, Y) ∈ disproofEconomy.pref a ↔
      ∃ i j : Fin 8, disproofPrefList a i = X ∧ disproofPrefList a j = Y ∧ i < j := by
  rw [disproofEconomy, ExchangeEconomy.ofRank_pref, mem_rankPref_iff]
  constructor
  · intro hlt
    exact ⟨disproofIdx a X, disproofIdx a Y,
      disproofPrefList_disproofIdx a X, disproofPrefList_disproofIdx a Y, hlt⟩
  · rintro ⟨i, j, rfl, rfl, hij⟩
    simpa [disproofIdx_disproofPrefList] using hij

/-- Initial distribution `({0}, {2}, {1})` in `disproofEconomy`, where no mutually beneficial
bilateral swap is available. -/
def disproofInit : Fin 3 → Set (Fin 3)
  | 0 => {0}
  | 1 => {2}
  | 2 => {1}

/-- Constant trajectory starting at `disproofInit`. -/
def disproofTraj : ℕ → Fin 3 → Set (Fin 3) := fun _ ↦ disproofInit

private theorem subset_singleton_eq_empty_or_singleton {α : Type*} {S : Set α} {x : α}
    (hS : S ⊆ {x}) : S = ∅ ∨ S = {x} := by
  by_cases hx : x ∈ S
  · exact Or.inr (Set.Subset.antisymm hS (Set.singleton_subset_iff.mpr hx))
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun y hy ↦ hx (hS hy ▸ hy))

private theorem not_isBeneficialSwap_disproofInit (a b : Fin 3) (R₁ R₂ : Set (Fin 3)) :
    ¬ IsBeneficialSwap disproofEconomy.pref disproofInit a b R₁ R₂ := by
  classical
  intro hswap
  obtain ⟨hab, h1, h2, hR₁, hR₂, h3, h4⟩ := isBeneficialSwap_iff.mp hswap
  simp only [disproofEconomy, ExchangeEconomy.ofRank_pref, mem_rankPref_iff] at h1 h2 h3 h4
  fin_cases a <;> fin_cases b <;>
    simp only [ne_eq, not_true_eq_false, disproofInit] at hab hR₁ hR₂ h3 h4
  all_goals
    rcases subset_singleton_eq_empty_or_singleton hR₁ with rfl | rfl <;>
      rcases subset_singleton_eq_empty_or_singleton hR₂ with rfl | rfl <;>
      simp [disproofIdx, tripleIdx] at h1 h2 h3 h4

/-- The constant trajectory `disproofTraj` is a valid bilateral bargaining process in
`disproofEconomy`. -/
theorem isBilateralProcess_disproofTraj :
    IsBilateralProcess disproofEconomy.pref disproofTraj := by
  refine isBilateralProcess_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro _ a b hab
    fin_cases a <;> fin_cases b <;> simp_all [disproofTraj, disproofInit]
  · intro _
    refine Set.eq_univ_of_forall fun r ↦ ?_
    fin_cases r
    · exact Set.mem_iUnion.mpr ⟨0, by simp [disproofTraj, disproofInit]⟩
    · exact Set.mem_iUnion.mpr ⟨2, by simp [disproofTraj, disproofInit]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [disproofTraj, disproofInit]⟩
  · refine doubleCoincidence_iff.mpr fun _ ⟨a, b, R₁, R₂, hswap⟩ ↦ ?_
    exact False.elim (not_isBeneficialSwap_disproofInit a b R₁ R₂ hswap)
  · intro _ _ _
    rfl

/-- Alternative distribution `({1}, {0}, {2})` in `disproofEconomy` that Pareto-dominates
`disproofInit`. -/
def disproofAlt : Fin 3 → Set (Fin 3)
  | 0 => {1}
  | 1 => {0}
  | 2 => {2}

/-- The initial distribution `disproofInit` is not Pareto optimal in `disproofEconomy`. -/
theorem not_isParetoOptimal_disproofInit :
    ¬ IsParetoOptimal disproofEconomy.pref disproofInit := by
  classical
  intro hPO
  have hdist : IsDistribution disproofAlt := by
    refine isDistribution_iff.mpr ⟨fun a b hab ↦ ?_, Set.eq_univ_of_forall fun r ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [disproofAlt]
    · fin_cases r
      · exact Set.mem_iUnion.mpr ⟨1, by simp [disproofAlt]⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [disproofAlt]⟩
      · exact Set.mem_iUnion.mpr ⟨2, by simp [disproofAlt]⟩
  have hne : disproofAlt ≠ disproofInit := by
    intro heq
    have h0 := congrFun heq 0
    have hmem : (1 : Fin 3) ∈ disproofAlt 0 := rfl
    rw [h0] at hmem
    simp only [disproofInit, Set.mem_singleton_iff] at hmem
    exact absurd hmem (by decide)
  have hpref0 : (disproofInit 0, disproofAlt 0) ∈ disproofEconomy.pref 0 := by
    simp [disproofEconomy, disproofInit, disproofAlt, disproofIdx, tripleIdx]
  obtain ⟨b, hbne, hbpref⟩ := (isParetoOptimal_iff.mp hPO) disproofAlt hdist hne 0 hpref0
  fin_cases b
  · exact hbne rfl
  · have hpref1 : (disproofInit 1, disproofAlt 1) ∈ disproofEconomy.pref 1 := by
      simp [disproofEconomy, disproofInit, disproofAlt, disproofIdx, tripleIdx]
    exact disproofEconomy.asymm hpref1 hbpref
  · have hpref2 : (disproofInit 2, disproofAlt 2) ∈ disproofEconomy.pref 2 := by
      simp [disproofEconomy, disproofInit, disproofAlt, disproofIdx, tripleIdx]
    exact disproofEconomy.asymm hpref2 hbpref

/-- `disproofEconomy` fails `BilateralUltimateParetoOptimal`. -/
theorem not_bilateralUltimateParetoOptimal_disproofEconomy :
    ¬ BilateralUltimateParetoOptimal disproofEconomy.pref := by
  intro hBUPO
  exact not_isParetoOptimal_disproofInit
    (hBUPO disproofTraj isBilateralProcess_disproofTraj disproofInit ⟨0, fun _ ↦ rfl⟩)

/-- Refutation of `CoaseTheoremv1`: bilateral bargaining under rational preferences over finite
agent and resource sets can converge to a Pareto-suboptimal distribution. -/
theorem primary_disproof : ¬ CoaseTheoremv1 := by
  intro hCoase
  exact not_bilateralUltimateParetoOptimal_disproofEconomy
    (hCoase (Fin 3) (Fin 3) disproofEconomy.pref disproofEconomy.rational)

end PrimaryDisproof

end Papers.arxiv_2504_11484
