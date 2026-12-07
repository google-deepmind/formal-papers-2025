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

import Mathlib.Tactic.FinCases

/-!
# Ideal Exchanges and the Coase Theorem

Formalization of Section 5 of Daniel Lü, *"The Coase Theorem and Ideal Exchanges"*
(`arXiv:2504.11484v6`), under standard Lean axioms.

## Main declarations

- **Pareto improvement and ideal exchange dynamics**: `ParetoImproves`, `paretoImproves_def`,
  `paretoImproves_iff`, `ParetoImproves.irrefl`, `paretoImproves_iff_forall_weak_exists_strict`,
  `ParetoImproves.trans`, `not_isParetoOptimal_iff_exists_paretoImproves`, `IdealExchangeRule`,
  `idealExchangeRule_def`, `idealExchangeRule_iff`, `IdealStagnationRule`,
  `idealStagnationRule_def`, `idealStagnationRule_iff`, `IsIdealExchangeProcess`,
  `isIdealExchangeProcess_def`, `isIdealExchangeProcess_iff`,
  `IsIdealExchangeProcess.isDistribution`, `IsIdealExchangeProcess.step_cases`,
  `exists_isIdealExchangeProcess_of_isDistribution`.
- **Source discrepancy counterexamples**: `UniversalIdealExchangeRule`,
  `exists_not_universalIdealExchangeRule`, `LiteralUnrestrictedCoaseTheorem`,
  `not_literalUnrestrictedCoaseTheorem`.
- **The Coase theorem and three-agent benchmark**: `coase_theorem_card_bound`,
  `coase_theorem`, `coase_theorem_expanded`, `coase_theorem_of_initial`,
  `coase_theorem_three_agent_benchmark`.

## Source correspondence

Anchored to Section 5 of
`The_Coase_Theorem_And_Ideal_Exchanges.tex` (`arXiv:2504.11484v6`):

- **(D1)–(D2)**: `ParetoImproves`, `IdealExchangeRule`,
  `IdealStagnationRule`, `IsIdealExchangeProcess`,
  `exists_isIdealExchangeProcess_of_isDistribution`.
- **Theorem 5.1 (The Coase Theorem)**: `coase_theorem_card_bound`, `coase_theorem`,
  `coase_theorem_expanded`, `coase_theorem_of_initial`, `coase_theorem_three_agent_benchmark`.

## Formalization Notes

1. **Quantifier scope in (D1)**: The literal symbolic display places the existential quantifier
   over `K` inside the antecedent `(∃ K, ...) → I (t + 1) = K`, leaving `K` unbound in the
   consequent; reading `K` as universally quantified (`UniversalIdealExchangeRule`) is
   unsatisfiable on a 2-agent, 2-resource economy when an initial distribution admits two
   distinct Pareto improvements (`exists_not_universalIdealExchangeRule`). The intended rule
   `IdealExchangeRule` selects some Pareto-improving valid distribution at step `t + 1`.
2. **Partition constraint in Theorem 5.1**: The symbolic display omits the partition requirement
   `IsDistribution K` on competing allocations (`LiteralUnrestrictedCoaseTheorem`), which fails
   on a 2-agent, 1-resource economy along a constant Pareto-optimal trajectory
   (`not_literalUnrestrictedCoaseTheorem`). Restricting competing allocations to `IsDistribution`
   (`IsParetoOptimal`) yields `coase_theorem` and `coase_theorem_expanded`.
-/

@[expose] public section

namespace Papers.arxiv_2504_11484

/-! ### Pareto improvement and ideal exchange dynamics -/

section IdealExchangeRules

variable {A R : Type*}

/-- Strict Pareto improvement between two resource allocations `K` and `K'`: `K' ≠ K`, at least
one agent `q` strictly prefers `K' q` over `K q`, and no other agent `z ≠ q` strictly prefers
`K z` over `K' z`. -/
def ParetoImproves (W : A → Set (Set R × Set R)) (K K' : A → Set R) : Prop :=
  K' ≠ K ∧ ∃ q : A, (K q, K' q) ∈ W q ∧ ∀ z : A, z ≠ q → (K' z, K z) ∉ W z

/-- Definitional equality for `ParetoImproves`. -/
theorem paretoImproves_def (W : A → Set (Set R × Set R)) (K K' : A → Set R) :
    ParetoImproves W K K' =
      (K' ≠ K ∧ ∃ q : A, (K q, K' q) ∈ W q ∧ ∀ z : A, z ≠ q → (K' z, K z) ∉ W z) := rfl

/-- Logical characterization of `ParetoImproves`. -/
@[simp, grind =]
theorem paretoImproves_iff {W : A → Set (Set R × Set R)} {K K' : A → Set R} :
    ParetoImproves W K K' ↔
      (K' ≠ K ∧ ∃ q : A, (K q, K' q) ∈ W q ∧ ∀ z : A, z ≠ q → (K' z, K z) ∉ W z) := Iff.rfl

/-- Irreflexivity of `ParetoImproves`. -/
theorem ParetoImproves.irrefl (W : A → Set (Set R × Set R)) (K : A → Set R) :
    ¬ ParetoImproves W K K :=
  fun ⟨hne, _⟩ ↦ hne rfl

/-- Under rational preferences, `ParetoImproves W K K'` holds if and only if every agent weakly
prefers `K'` over `K` (`K a = K' a ∨ (K a, K' a) ∈ W a`) and some agent strictly prefers `K'`
over `K`. -/
theorem paretoImproves_iff_forall_weak_exists_strict {W : A → Set (Set R × Set R)}
    (hW : IsRationalPref W) {K K' : A → Set R} :
    ParetoImproves W K K' ↔
      (∀ a : A, K a = K' a ∨ (K a, K' a) ∈ W a) ∧ ∃ q : A, (K q, K' q) ∈ W q := by
  rw [paretoImproves_iff]
  refine ⟨fun ⟨_, q, hq, hz⟩ ↦ ⟨fun a ↦ ?_, q, hq⟩, fun ⟨hweak, q, hq⟩ ↦ ⟨?_, q, hq, ?_⟩⟩
  · by_cases haq : a = q
    · subst haq; exact Or.inr hq
    · exact hW.notMem_iff_eq_or_mem.mp (hz a haq)
  · intro heq; exact absurd hq (heq ▸ hW.irrefl q (K q))
  · intro z _; exact hW.notMem_iff_eq_or_mem.mpr (hweak z)

/-- Transitivity of `ParetoImproves` under rational preferences. -/
theorem ParetoImproves.trans {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {K₁ K₂ K₃ : A → Set R} (h₁₂ : ParetoImproves W K₁ K₂) (h₂₃ : ParetoImproves W K₂ K₃) :
    ParetoImproves W K₁ K₃ := by
  rw [paretoImproves_iff_forall_weak_exists_strict hW] at h₁₂ h₂₃ ⊢
  refine ⟨fun a ↦ ?_, ?_⟩
  · rcases h₁₂.1 a with h1 | h1 <;> rcases h₂₃.1 a with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inr (h2 ▸ h1)
    · exact Or.inr (hW.trans h1 h2)
  · obtain ⟨q, hq⟩ := h₁₂.2
    rcases h₂₃.1 q with h2 | h2
    · exact ⟨q, h2 ▸ hq⟩
    · exact ⟨q, hW.trans hq h2⟩

/-- A distribution fails to be Pareto optimal if and only if some valid distribution
Pareto-improves upon it. -/
theorem not_isParetoOptimal_iff_exists_paretoImproves
    (W : A → Set (Set R × Set R)) (K : A → Set R) :
    ¬ IsParetoOptimal W K ↔ ∃ K' : A → Set R, IsDistribution K' ∧ ParetoImproves W K K' := by
  rw [isParetoOptimal_iff]
  simp only [paretoImproves_iff]
  push Not
  rfl

/-- Ideal exchange rule: whenever at least one valid distribution Pareto-improves upon `I t`,
the next state `I (t + 1)` is a valid distribution that Pareto-improves upon `I t`. -/
def IdealExchangeRule (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ, (∃ K : A → Set R, IsDistribution K ∧ ParetoImproves W (I t) K) →
    IsDistribution (I (t + 1)) ∧ ParetoImproves W (I t) (I (t + 1))

/-- Definitional equality for `IdealExchangeRule`. -/
theorem idealExchangeRule_def (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    IdealExchangeRule W I =
      (∀ t : ℕ, (∃ K : A → Set R, IsDistribution K ∧ ParetoImproves W (I t) K) →
        IsDistribution (I (t + 1)) ∧ ParetoImproves W (I t) (I (t + 1))) := rfl

/-- Logical characterization of `IdealExchangeRule`. -/
theorem idealExchangeRule_iff {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    IdealExchangeRule W I ↔
      (∀ t : ℕ, (∃ K : A → Set R, IsDistribution K ∧ ParetoImproves W (I t) K) →
        IsDistribution (I (t + 1)) ∧ ParetoImproves W (I t) (I (t + 1))) := Iff.rfl

/-- Ideal stagnation rule: whenever `I t` is Pareto optimal, the allocation remains unchanged
at step `t + 1`. -/
def IdealStagnationRule (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ, IsParetoOptimal W (I t) → I (t + 1) = I t

/-- Definitional equality for `IdealStagnationRule`. -/
theorem idealStagnationRule_def (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    IdealStagnationRule W I = (∀ t : ℕ, IsParetoOptimal W (I t) → I (t + 1) = I t) := rfl

/-- Logical characterization of `IdealStagnationRule`. -/
theorem idealStagnationRule_iff {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    IdealStagnationRule W I ↔ ∀ t : ℕ, IsParetoOptimal W (I t) → I (t + 1) = I t := Iff.rfl

/-- Ideal exchange process combining well-defined ownership, absence of unclaimed resources,
the ideal exchange rule, and the ideal stagnation rule. -/
def IsIdealExchangeProcess (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
    IdealExchangeRule W I ∧ IdealStagnationRule W I

/-- Definitional equality for `IsIdealExchangeProcess`. -/
theorem isIdealExchangeProcess_def (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    IsIdealExchangeProcess W I =
      (IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
        IdealExchangeRule W I ∧ IdealStagnationRule W I) := rfl

/-- Logical characterization of `IsIdealExchangeProcess`. -/
theorem isIdealExchangeProcess_iff {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    IsIdealExchangeProcess W I ↔
      IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
        IdealExchangeRule W I ∧ IdealStagnationRule W I := Iff.rfl

/-- Every time slice of an ideal exchange process is a valid distribution. -/
theorem IsIdealExchangeProcess.isDistribution {W : A → Set (Set R × Set R)}
    {I : ℕ → A → Set R} (hI : IsIdealExchangeProcess W I) (t : ℕ) :
    IsDistribution (I t) :=
  (isDistribution_iff).mpr ⟨(isWellDefinedOwnership_iff.mp hI.1) t,
    (hasNoUnclaimedResources_iff.mp hI.2.1) t⟩

/-- One-step dichotomy for an ideal exchange process: either the allocation stagnates or it
moves to a Pareto-improving allocation. -/
theorem IsIdealExchangeProcess.step_cases {W : A → Set (Set R × Set R)}
    {I : ℕ → A → Set R} (hI : IsIdealExchangeProcess W I) (t : ℕ) :
    I (t + 1) = I t ∨ ParetoImproves W (I t) (I (t + 1)) := by
  classical
  by_cases hPO : IsParetoOptimal W (I t)
  · exact Or.inl ((idealStagnationRule_iff.mp hI.2.2.2) t hPO)
  · obtain ⟨K, hK, himp⟩ := (not_isParetoOptimal_iff_exists_paretoImproves W (I t)).mp hPO
    exact Or.inr ((idealExchangeRule_iff.mp hI.2.2.1) t ⟨K, hK, himp⟩).2

private noncomputable def stepIdeal
    (W : A → Set (Set R × Set R)) (K : A → Set R) : A → Set R := by
  classical
  exact if h : ∃ K' : A → Set R, IsDistribution K' ∧ ParetoImproves W K K' then
    h.choose
  else K

private theorem isDistribution_stepIdeal
    (W : A → Set (Set R × Set R)) {K : A → Set R} (hK : IsDistribution K) :
    IsDistribution (stepIdeal W K) := by
  dsimp only [stepIdeal]; split_ifs with h
  · exact h.choose_spec.1
  · exact hK

/-- Existence of an ideal exchange process starting from any valid initial distribution `I₀`. -/
theorem exists_isIdealExchangeProcess_of_isDistribution
    (W : A → Set (Set R × Set R)) (I₀ : A → Set R) (hI₀ : IsDistribution I₀) :
    ∃ I : ℕ → A → Set R, I 0 = I₀ ∧ IsIdealExchangeProcess W I := by
  let I : ℕ → A → Set R := Nat.rec I₀ (fun _ K ↦ stepIdeal W K)
  have hIdist : ∀ t : ℕ, IsDistribution (I t) :=
    Nat.rec hI₀ (fun _ ih ↦ isDistribution_stepIdeal W ih)
  obtain ⟨hown, hunclaim⟩ := (isWellDefinedOwnership_and_hasNoUnclaimedResources_iff I).mpr hIdist
  refine ⟨I, rfl, hown, hunclaim, ?_, ?_⟩
  · rw [idealExchangeRule_iff]
    intro t hex
    change IsDistribution (stepIdeal W (I t)) ∧ ParetoImproves W (I t) (stepIdeal W (I t))
    dsimp only [stepIdeal]; split_ifs
    exact hex.choose_spec
  · rw [idealStagnationRule_iff]
    intro t hPO
    change stepIdeal W (I t) = I t
    dsimp only [stepIdeal]; split_ifs with h
    · exact absurd hPO ((not_isParetoOptimal_iff_exists_paretoImproves W (I t)).mpr h)
    · rfl

end IdealExchangeRules

/-! ### Source discrepancy counterexamples -/

section ErrataCounterexamples

/-- Literal universal-quantifier reading of the ideal exchange rule requiring `I (t + 1) = K`
for every valid distribution `K` that Pareto-improves upon `I t`. -/
def UniversalIdealExchangeRule {A R : Type*}
    (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ, ∀ K : A → Set R, IsDistribution K → ParetoImproves W (I t) K → I (t + 1) = K

/-- Definitional equality for `UniversalIdealExchangeRule`. -/
theorem universalIdealExchangeRule_def {A R : Type*}
    (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    UniversalIdealExchangeRule W I =
      (∀ t : ℕ, ∀ K : A → Set R, IsDistribution K → ParetoImproves W (I t) K → I (t + 1) = K) :=
  rfl

/-- Logical characterization of `UniversalIdealExchangeRule`. -/
theorem universalIdealExchangeRule_iff {A R : Type*}
    {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    UniversalIdealExchangeRule W I ↔
      (∀ t : ℕ, ∀ K : A → Set R, IsDistribution K → ParetoImproves W (I t) K → I (t + 1) = K) :=
  Iff.rfl

/-- Witness showing that `UniversalIdealExchangeRule` is unsatisfiable on a 2-agent, 2-resource
exchange economy starting from an initial distribution having two distinct Pareto
improvements. -/
theorem exists_not_universalIdealExchangeRule :
    ∃ (E : ExchangeEconomy (Fin 2) (Fin 2)) (I₀ : Fin 2 → Set (Fin 2)),
      IsDistribution I₀ ∧
        ¬ ∃ I : ℕ → Fin 2 → Set (Fin 2), I 0 = I₀ ∧ UniversalIdealExchangeRule E.pref I := by
  classical
  let rank : Fin 2 → Set (Fin 2) → ℕ := fun a X ↦
    if a = 0 then
      if (0 : Fin 2) ∈ X then (if (1 : Fin 2) ∈ X then 1 else 2)
      else (if (1 : Fin 2) ∈ X then 3 else 0)
    else (if (1 : Fin 2) ∈ X then 2 else 0) + (if (0 : Fin 2) ∈ X then 1 else 0)
  have hrank : ∀ a : Fin 2, Function.Injective (rank a) := by
    intro a X Y hXY; ext x
    fin_cases a <;>
      by_cases h0X : (0 : Fin 2) ∈ X <;> by_cases h1X : (1 : Fin 2) ∈ X <;>
      by_cases h0Y : (0 : Fin 2) ∈ Y <;> by_cases h1Y : (1 : Fin 2) ∈ Y <;>
      fin_cases x <;> simp_all [rank]
  let E := ExchangeEconomy.ofRank rank hrank
  let I₀ : Fin 2 → Set (Fin 2) := fun a ↦ if a = 0 then Set.univ else ∅
  let K₁ : Fin 2 → Set (Fin 2) := fun a ↦ if a = 0 then {(0 : Fin 2)} else {(1 : Fin 2)}
  let K₂ : Fin 2 → Set (Fin 2) := fun a ↦ if a = 0 then {(1 : Fin 2)} else {(0 : Fin 2)}
  have hI₀ : IsDistribution I₀ := (isDistribution_iff).mpr
    ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [I₀],
     Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨0, by simp [I₀]⟩⟩
  have hK₁ : IsDistribution K₁ := (isDistribution_iff).mpr
    ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [K₁],
     Set.eq_univ_of_forall fun x ↦ by
       fin_cases x
       · exact Set.mem_iUnion.mpr ⟨0, by simp [K₁]⟩
       · exact Set.mem_iUnion.mpr ⟨1, by simp [K₁]⟩⟩
  have hK₂ : IsDistribution K₂ := (isDistribution_iff).mpr
    ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [K₂],
     Set.eq_univ_of_forall fun x ↦ by
       fin_cases x
       · exact Set.mem_iUnion.mpr ⟨1, by simp [K₂]⟩
       · exact Set.mem_iUnion.mpr ⟨0, by simp [K₂]⟩⟩
  have hne : K₁ ≠ K₂ := fun heq ↦ by
    have h0 : (0 : Fin 2) ∈ K₁ 0 := by simp [K₁]
    rw [heq] at h0; simp [K₂] at h0
  have himp₁ : ParetoImproves E.pref I₀ K₁ := by
    have hall : ∀ a : Fin 2, (I₀ a, K₁ a) ∈ E.pref a := fun a ↦ by
      fin_cases a <;> simp [E, I₀, K₁, rank]
    exact (paretoImproves_iff).mpr ⟨fun heq ↦ E.irrefl 0 (I₀ 0) (heq ▸ hall 0),
      0, hall 0, fun z _ ↦ E.asymm (hall z)⟩
  have himp₂ : ParetoImproves E.pref I₀ K₂ := by
    have hall : ∀ a : Fin 2, (I₀ a, K₂ a) ∈ E.pref a := fun a ↦ by
      fin_cases a <;> simp [E, I₀, K₂, rank]
    exact (paretoImproves_iff).mpr ⟨fun heq ↦ E.irrefl 0 (I₀ 0) (heq ▸ hall 0),
      0, hall 0, fun z _ ↦ E.asymm (hall z)⟩
  refine ⟨E, I₀, hI₀, fun ⟨I, h0, huniv⟩ ↦ ?_⟩
  have h1 : I 1 = K₁ := (universalIdealExchangeRule_iff.mp huniv) 0 K₁ hK₁ (h0 ▸ himp₁)
  have h2 : I 1 = K₂ := (universalIdealExchangeRule_iff.mp huniv) 0 K₂ hK₂ (h0 ▸ himp₂)
  exact hne (h1.symm.trans h2)

/-- Literal symbolic statement of the Coase theorem using `LiteralUnrestrictedParetoOptimal`
instead of `IsParetoOptimal`, omitting the partition constraint on competing allocations. -/
def LiteralUnrestrictedCoaseTheorem : Prop :=
  ∀ (A R : Type) [Finite A] [Finite R] (W : A → Set (Set R × Set R)),
    IsRationalPref W → ∀ I : ℕ → A → Set R, IsIdealExchangeProcess W I →
      ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) ∧
        LiteralUnrestrictedParetoOptimal W (I (t + k))

/-- Definitional equality for `LiteralUnrestrictedCoaseTheorem`. -/
theorem literalUnrestrictedCoaseTheorem_def :
    LiteralUnrestrictedCoaseTheorem =
      (∀ (A R : Type) [Finite A] [Finite R] (W : A → Set (Set R × Set R)),
        IsRationalPref W → ∀ I : ℕ → A → Set R, IsIdealExchangeProcess W I →
          ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) ∧
            LiteralUnrestrictedParetoOptimal W (I (t + k))) := rfl

/-- Logical characterization of `LiteralUnrestrictedCoaseTheorem`. -/
theorem literalUnrestrictedCoaseTheorem_iff :
    LiteralUnrestrictedCoaseTheorem ↔
      (∀ (A R : Type) [Finite A] [Finite R] (W : A → Set (Set R × Set R)),
        IsRationalPref W → ∀ I : ℕ → A → Set R, IsIdealExchangeProcess W I →
          ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) ∧
            LiteralUnrestrictedParetoOptimal W (I (t + k))) := Iff.rfl

/-- Refutation of `LiteralUnrestrictedCoaseTheorem` via a 2-agent, 1-resource exchange economy
and a constant trajectory satisfying `IsIdealExchangeProcess` whose allocations fail
`LiteralUnrestrictedParetoOptimal` at every step. -/
theorem not_literalUnrestrictedCoaseTheorem : ¬ LiteralUnrestrictedCoaseTheorem := by
  intro hCoase
  obtain ⟨E, K, hK, hPO, hNotLit⟩ := exists_isParetoOptimal_not_literalUnrestricted
  let I : ℕ → Fin 2 → Set (Fin 1) := fun _ ↦ K
  have hI : IsIdealExchangeProcess E.pref I := by
    rw [isIdealExchangeProcess_iff, isWellDefinedOwnership_iff, hasNoUnclaimedResources_iff,
      idealExchangeRule_iff, idealStagnationRule_iff]
    refine ⟨fun _ ↦ (isDistribution_iff.mp hK).1, fun _ ↦ (isDistribution_iff.mp hK).2,
      fun _ hex ↦ ?_, fun _ _ ↦ rfl⟩
    exact absurd hPO ((not_isParetoOptimal_iff_exists_paretoImproves E.pref K).mpr hex)
  obtain ⟨t, ht⟩ := (literalUnrestrictedCoaseTheorem_iff.mp hCoase)
    (Fin 2) (Fin 1) E.pref E.rational I hI
  exact hNotLit (ht 0).2

end ErrataCounterexamples

/-! ### The Coase theorem and three-agent benchmark -/

section CoaseTheorem

private theorem idealExchange_stagnate_forever {A R : Type*}
    {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} (hI : IsIdealExchangeProcess W I)
    {t : ℕ} (ht : IsParetoOptimal W (I t)) :
    ∀ k : ℕ, I t = I (t + k) ∧ IsParetoOptimal W (I (t + k)) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, ht⟩
  | succ k ih =>
    have hstep : I (t + k + 1) = I (t + k) := (idealStagnationRule_iff.mp hI.2.2.2) (t + k) ih.2
    have heq : I t = I (t + (k + 1)) := by rw [← Nat.add_assoc, hstep]; exact ih.1
    exact ⟨heq, heq ▸ ht⟩

private theorem idealExchange_paretoImproves_of_lt {A R : Type*}
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsIdealExchangeProcess W I)
    {n : ℕ} (hnot : ∀ m : ℕ, m < n → ¬ IsParetoOptimal W (I m))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    ParetoImproves W (I i) (I j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨K, hK, himp⟩ :=
      (not_isParetoOptimal_iff_exists_paretoImproves W (I j)).mp (hnot j (by omega))
    have hstep : ParetoImproves W (I j) (I (j + 1)) :=
      ((idealExchangeRule_iff.mp hI.2.2.1) j ⟨K, hK, himp⟩).2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hij' | rfl
    · exact ParetoImproves.trans hW (ih hij' (by omega)) hstep
    · exact hstep

/-- Quantitative finite-step convergence of any ideal exchange process with rational preferences
over finite agent and resource sets to a permanently Pareto-optimal distribution within at most
`|A| ^ |R|` steps. -/
theorem coase_theorem_card_bound {A R : Type*} [Fintype A] [Fintype R]
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsIdealExchangeProcess W I) :
    ∃ t : ℕ, t ≤ Fintype.card A ^ Fintype.card R ∧
      ∀ k : ℕ, I t = I (t + k) ∧ IsParetoOptimal W (I (t + k)) := by
  set N := Fintype.card A ^ Fintype.card R
  have hex : ∃ t ≤ N, IsParetoOptimal W (I t) := by
    by_contra hno
    push Not at hno
    let f : Fin (N + 1) → Distribution A R :=
      fun i ↦ Distribution.ofIsDistribution (I i.val) (hI.isDistribution i.val)
    have hinj : Function.Injective f := by
      intro i j hf
      have heq : I i.val = I j.val :=
        congrArg (DFunLike.coe : Distribution A R → A → Set R) hf
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hij | hji
      · have himp := idealExchange_paretoImproves_of_lt hW hI
          (fun m hm ↦ hno m (Nat.le_of_lt hm)) hij (Nat.lt_succ_iff.mp j.isLt)
        rw [heq] at himp
        exact ParetoImproves.irrefl W (I j.val) himp
      · have himp := idealExchange_paretoImproves_of_lt hW hI
          (fun m hm ↦ hno m (Nat.le_of_lt hm)) hji (Nat.lt_succ_iff.mp i.isLt)
        rw [heq] at himp
        exact ParetoImproves.irrefl W (I j.val) himp
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Distribution.card_eq] at hcard
    omega
  obtain ⟨t, htN, htPO⟩ := hex
  exact ⟨t, htN, idealExchange_stagnate_forever hI htPO⟩

/-- Convergence of any ideal exchange process with rational preferences over finite agent and
resource sets to a permanently Pareto-optimal distribution. -/
theorem coase_theorem {A R : Type*} [Finite A] [Finite R]
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsIdealExchangeProcess W I) :
    ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) ∧ IsParetoOptimal W (I (t + k)) := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype R := Fintype.ofFinite R
  obtain ⟨t, _, ht⟩ := coase_theorem_card_bound hW hI
  exact ⟨t, ht⟩

/-- Explicit expanded quantifier form of the Coase theorem on valid distributions. -/
theorem coase_theorem_expanded {A R : Type*} [Finite A] [Finite R]
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {I : ℕ → A → Set R} (hI : IsIdealExchangeProcess W I) :
    ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) ∧
      ∀ K : A → Set R, IsDistribution K → K ≠ I (t + k) →
        ∀ q : A, (I (t + k) q, K q) ∈ W q → ∃ z : A, z ≠ q ∧ (K z, I (t + k) z) ∈ W z := by
  simpa only [isParetoOptimal_iff] using coase_theorem hW hI

/-- Existence of a convergent ideal exchange process starting from any valid initial resource
distribution `I₀` under rational preferences over finite agent and resource sets. -/
theorem coase_theorem_of_initial {A R : Type*} [Finite A] [Finite R]
    {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    (I₀ : A → Set R) (hI₀ : IsDistribution I₀) :
    ∃ I : ℕ → A → Set R, I 0 = I₀ ∧ IsIdealExchangeProcess W I ∧
      ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) ∧ IsParetoOptimal W (I (t + k)) := by
  obtain ⟨I, h0, hI⟩ := exists_isIdealExchangeProcess_of_isDistribution W I₀ hI₀
  obtain ⟨t, ht⟩ := coase_theorem hW hI
  exact ⟨I, h0, hI, t, ht⟩

private theorem bitRank_eq {p q r : Fin 3} (hcov : ∀ x : Fin 3, x = p ∨ x = q ∨ x = r)
    {X Y : Set (Fin 3)} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (hXY : (if p ∈ X then (1 : ℕ) else 0) + 2 * (if q ∈ X then 1 else 0) +
        4 * (if r ∈ X then 1 else 0) =
      (if p ∈ Y then (1 : ℕ) else 0) + 2 * (if q ∈ Y then 1 else 0) +
        4 * (if r ∈ Y then 1 else 0)) : X = Y := by
  split_ifs at hXY with hpX hqX hrX hpY hqY hrY <;>
    (try omega) <;>
    (ext x; rcases hcov x with rfl | rfl | rfl <;> simp [*])

/-- Intended-domain 3-agent, 3-resource cyclic exchange benchmark applying
`coase_theorem_of_initial` to reach a permanently Pareto-optimal distribution from a strictly
suboptimal initial allocation. -/
theorem coase_theorem_three_agent_benchmark :
    ∃ (E : ExchangeEconomy (Fin 3) (Fin 3)) (I₀ : Fin 3 → Set (Fin 3)),
      IsDistribution I₀ ∧ ¬ IsParetoOptimal E.pref I₀ ∧
        ∃ I : ℕ → Fin 3 → Set (Fin 3), I 0 = I₀ ∧ IsIdealExchangeProcess E.pref I ∧
          ∃ t : ℕ, ∀ k : ℕ, I t = I (t + k) ∧ IsParetoOptimal E.pref (I (t + k)) := by
  classical
  let rank : Fin 3 → Set (Fin 3) → ℕ := fun a X ↦
    if a = 0 then
      (if (2 : Fin 3) ∈ X then 1 else 0) + 2 * (if (0 : Fin 3) ∈ X then 1 else 0) +
        4 * (if (1 : Fin 3) ∈ X then 1 else 0)
    else if a = 1 then
      (if (1 : Fin 3) ∈ X then 1 else 0) + 2 * (if (2 : Fin 3) ∈ X then 1 else 0) +
        4 * (if (0 : Fin 3) ∈ X then 1 else 0)
    else
      (if (0 : Fin 3) ∈ X then 1 else 0) + 2 * (if (1 : Fin 3) ∈ X then 1 else 0) +
        4 * (if (2 : Fin 3) ∈ X then 1 else 0)
  have hrank : ∀ a : Fin 3, Function.Injective (rank a) := by
    intro a X Y hXY
    fin_cases a
    · exact bitRank_eq (fun x ↦ by fin_cases x <;> decide) hXY
    · exact bitRank_eq (fun x ↦ by fin_cases x <;> decide) hXY
    · exact bitRank_eq (fun x ↦ by fin_cases x <;> decide) hXY
  let E := ExchangeEconomy.ofRank rank hrank
  let I₀ : Fin 3 → Set (Fin 3) := fun a ↦
    if a = 0 then {(0 : Fin 3)} else if a = 1 then {(2 : Fin 3)} else {(1 : Fin 3)}
  let K : Fin 3 → Set (Fin 3) := fun a ↦
    if a = 0 then {(1 : Fin 3)} else if a = 1 then {(0 : Fin 3)} else {(2 : Fin 3)}
  have hI₀ : IsDistribution I₀ := (isDistribution_iff).mpr
    ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [I₀],
     Set.eq_univ_of_forall fun x ↦ by
       fin_cases x
       · exact Set.mem_iUnion.mpr ⟨0, by simp [I₀]⟩
       · exact Set.mem_iUnion.mpr ⟨2, by simp [I₀]⟩
       · exact Set.mem_iUnion.mpr ⟨1, by simp [I₀]⟩⟩
  have hK : IsDistribution K := (isDistribution_iff).mpr
    ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [K],
     Set.eq_univ_of_forall fun x ↦ by
       fin_cases x
       · exact Set.mem_iUnion.mpr ⟨1, by simp [K]⟩
       · exact Set.mem_iUnion.mpr ⟨0, by simp [K]⟩
       · exact Set.mem_iUnion.mpr ⟨2, by simp [K]⟩⟩
  have hall : ∀ a : Fin 3, (I₀ a, K a) ∈ E.pref a := fun a ↦ by
    fin_cases a <;> simp [E, I₀, K, rank]
  have himp : ParetoImproves E.pref I₀ K :=
    (paretoImproves_iff).mpr ⟨fun heq ↦ E.irrefl 0 (I₀ 0) (heq ▸ hall 0),
      0, hall 0, fun z _ ↦ E.asymm (hall z)⟩
  have hnotPO : ¬ IsParetoOptimal E.pref I₀ :=
    (not_isParetoOptimal_iff_exists_paretoImproves E.pref I₀).mpr ⟨K, hK, himp⟩
  obtain ⟨I, h0, hI, t, ht⟩ := coase_theorem_of_initial E.rational I₀ hI₀
  exact ⟨E, I₀, hI₀, hnotPO, I, h0, hI, t, ht⟩

end CoaseTheorem

end Papers.arxiv_2504_11484
