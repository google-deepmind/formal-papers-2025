module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehan Im, Daniel Delahaye, David
   Fridovich-Keil, Ufuk Topcu, "Game-theoretic Regulated Decentralized Coordination for Airspace
   Sector Overload Mitigation", arXiv:2511.13770 (v3), https://arxiv.org/abs/2511.13770.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13770.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential Function and No-New-Overload Monotonicity

This module formalizes Sections 4.2–4.3 and Appendix A of Im, Delahaye, Fridovich-Keil, and Topcu
(`arXiv:2511.13770v3`), establishing:

- The overloaded sector-time set $\mathcal{O}(\mathbf{x})$ and potential function $\Phi(\mathbf{x})$
  (`overloadedPairs`, `potentialFn`), together with Theorem 2
  (`main.tex:231-254`: exact potential property whenever $\mathcal{O}$ is invariant)
  and Lemma 1 (`main.tex:260-265`: unconditional exact potential game for $\kappa = 1$).
- The newly overloaded sector-time set $\mathcal{O}_f(\mathbf{x}, \mathbf{x}'_i)$, the
  no-new-overload restriction (`IsNoNewOverload`, Definition 4),
  admissible local action sets (`admissibleActionSet`, `admissibleActionFinset`), and
  Lemma 2 (`main.tex:297-308`: strict subset decrease $\mathcal{O}(\mathbf{x}'_i) \subsetneq
  \mathcal{O}(\mathbf{x})$ whenever $\mathcal{O}$ changes).

## Main declarations

- `Papers.arxiv_2511_13770.AirspaceOverloadModel.overloadedPairs`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.potentialFn`: overloaded sector-time pairs
  $\mathcal{O}(\mathbf{x})$ and potential function $\Phi(\mathbf{x})$.
- `agentCost_sub_eq_potentialFn_sub_of_overloadedPairs_eq`,
  `isExactPotential_agentUtility_of_overloadedPairs_invariant`,
  `isExactPotentialOn_agentUtility_of_overloadedPairs_invariant`:
  Theorem 2, exact potential property under fixed
  $\mathcal{O}(\mathbf{x})$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.isExactPotential_agentUtility_one`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.isExactPotentialOn_agentUtility_one`:
  Lemma 1, unconditional potential game at $\kappa = 1$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.newOverloadedPairs`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.IsNoNewOverload`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.admissibleActionSet`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.admissibleActionFinset`: newly overloaded
  sector-time pairs $\mathcal{O}_f(\mathbf{x}, \mathbf{x}'_i)$ and Definition 4.
- `overloadedPairs_subset_of_isNoNewOverload`, `overloadedPairs_ssubset_of_isNoNewOverload_of_ne`:
  Lemma 2, monotonic and strict subset decrease of
  $\mathcal{O}(\mathbf{x})$.

## Source correspondence

Anchored to `main.tex` and `appendix.tex` (`arXiv:2511.13770v3`):

- Theorem 2 (`main.tex:231-254`) and
  Appendix A (`appendix.tex:47-132`):
  `overloadedPairs`, `potentialFn`, `agentCost_sub_eq_potentialFn_sub_of_overloadedPairs_eq`,
  `isExactPotential_agentUtility_of_overloadedPairs_invariant`,
  `isExactPotentialOn_agentUtility_of_overloadedPairs_invariant`.
- Lemma 1 (`main.tex:260-265`) and Appendix A (`appendix.tex:135-151`):
  `potentialFn_one`, `isExactPotential_agentUtility_one`, `isExactPotentialOn_agentUtility_one`.
- Definition 4 (`main.tex:278-292`):
  `newOverloadedPairs`, `IsNoNewOverload`, `admissibleActionSet`, `admissibleActionFinset`,
  `admissibleActionFinset_nonempty`.
- Lemma 2 (`main.tex:297-308`) and Appendix A (`appendix.tex:154-176`):
  `overloadedPairs_subset_of_isNoNewOverload`, `overloadedPairs_ssubset_of_isNoNewOverload_of_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13770

namespace AirspaceOverloadModel

section PotentialFunction

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- Equation (13): set `O(x) = {(i, τ) ∈ M × T | ℓ_i^τ(x) > 0}` of overloaded sector-time pairs
under joint schedule `x`. -/
@[nolint defsWithUnderscore]
noncomputable def overloadedPairs (m : AirspaceOverloadModel M F T) (x : F → ℝ) :
    Finset (M × T) :=
  by classical
  exact Finset.univ.filter (fun p : M × T ↦ 0 < m.binOverload p.1 p.2 x)

/-- Membership characterization for `overloadedPairs`. -/
@[simp]
theorem mem_overloadedPairs_iff (m : AirspaceOverloadModel M F T) {x : F → ℝ} {p : M × T} :
    p ∈ m.overloadedPairs x ↔ 0 < m.binOverload p.1 p.2 x := by
  classical
  change p ∈ Finset.univ.filter (fun p : M × T ↦ 0 < m.binOverload p.1 p.2 x) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Equation (14): potential function
`Φ(x) = κ ∑_{i ∈ M} L_i(x) + (1 - κ) ∑_{(i, τ) ∈ O(x)} C_{ii}^τ(x) Δτ`. -/
@[nolint defsWithUnderscore]
noncomputable def potentialFn (m : AirspaceOverloadModel M F T) (κ : ℝ) (x : F → ℝ) : ℝ :=
  κ * ∑ i : M, m.cumulativeOverload i x +
    (1 - κ) * ∑ p ∈ m.overloadedPairs x, m.occupancyContrib p.1 p.1 p.2 x * m.binLength

/-- Definitional equality for `potentialFn`. -/
theorem potentialFn_def (m : AirspaceOverloadModel M F T) (κ : ℝ) (x : F → ℝ) :
    m.potentialFn κ x =
      κ * ∑ i : M, m.cumulativeOverload i x +
        (1 - κ) * ∑ p ∈ m.overloadedPairs x,
          m.occupancyContrib p.1 p.1 p.2 x * m.binLength :=
  by rfl

/-- When `κ = 1`, the potential function simplifies to total system-wide cumulative overload
`Φ(x) = ∑_{i ∈ M} L_i(x)`. -/
@[simp]
theorem potentialFn_one (m : AirspaceOverloadModel M F T) (x : F → ℝ) :
    m.potentialFn 1 x = ∑ i : M, m.cumulativeOverload i x := by
  simp only [m.potentialFn_def, one_mul, sub_self, zero_mul, add_zero]

/-- When `O(x'_i) = O(x)`, the change in sector `j`'s cumulative overload under a unilateral
deviation by agent `i` equals `∑_{τ : (j, τ) ∈ O(x)} (C_{ij}^τ(x'_i) - C_{ij}^τ(x)) Δτ`. -/
private lemma cumulativeOverload_sub_eq_of_overloadedPairs_eq [DecidableEq T]
    (m : AirspaceOverloadModel M F T) {x : F → ℝ} {i : M} {a : AgentAction m.owner i}
    (hO : m.overloadedPairs (unilateralUpdate m.owner x i a) = m.overloadedPairs x) (j : M) :
    m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x =
      ∑ τ ∈ Finset.univ.filter (fun τ : T ↦ (j, τ) ∈ m.overloadedPairs x),
        (m.occupancyContrib i j τ (unilateralUpdate m.owner x i a) -
          m.occupancyContrib i j τ x) * m.binLength := by
  let x' := unilateralUpdate m.owner x i a
  have hterm : ∀ τ : T,
      m.binOverload j τ x' * m.binLength - m.binOverload j τ x * m.binLength =
        if (j, τ) ∈ m.overloadedPairs x then
          (m.occupancyContrib i j τ x' - m.occupancyContrib i j τ x) * m.binLength
        else 0 := by
    intro τ
    by_cases hmem : (j, τ) ∈ m.overloadedPairs x
    · simp only [hmem, ↓reduceIte]
      have hpos_x : 0 < m.binOverload j τ x := (m.mem_overloadedPairs_iff).mp hmem
      have hmem' : (j, τ) ∈ m.overloadedPairs x' := hO ▸ hmem
      have hpos_x' : 0 < m.binOverload j τ x' := (m.mem_overloadedPairs_iff).mp hmem'
      rw [m.binOverload_of_pos hpos_x, m.binOverload_of_pos hpos_x']
      have hocc_sub : m.totalOccupancy j τ x' - m.totalOccupancy j τ x =
          m.occupancyContrib i j τ x' - m.occupancyContrib i j τ x := by
        simp only [totalOccupancy_def]
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ m.occupancyContrib k j τ x')
          (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ m.occupancyContrib k j τ x)
            (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i, m.occupancyContrib k j τ x' =
            ∑ k ∈ Finset.univ.erase i, m.occupancyContrib k j τ x :=
          Finset.sum_congr rfl fun k hk ↦
            m.occupancyContrib_unilateralUpdate_of_ne x (Finset.ne_of_mem_erase hk) j τ a
        rw [hrest]
        ring
      calc
        (m.totalOccupancy j τ x' - (m.capacity j : ℝ)) * m.binLength -
            (m.totalOccupancy j τ x - (m.capacity j : ℝ)) * m.binLength
          = (m.totalOccupancy j τ x' - m.totalOccupancy j τ x) * m.binLength := by ring
        _ = (m.occupancyContrib i j τ x' - m.occupancyContrib i j τ x) * m.binLength := by
          rw [hocc_sub]
    · simp only [hmem, ↓reduceIte]
      have hle_x : m.binOverload j τ x ≤ 0 := by
        have hnot : ¬ 0 < m.binOverload j τ x := by
          simpa only [mem_overloadedPairs_iff] using hmem
        exact le_of_not_gt hnot
      have hzero_x : m.binOverload j τ x = 0 := le_antisymm hle_x (m.binOverload_nonneg j τ x)
      have hmem' : (j, τ) ∉ m.overloadedPairs x' := hO ▸ hmem
      have hle_x' : m.binOverload j τ x' ≤ 0 := by
        have hnot : ¬ 0 < m.binOverload j τ x' := by
          simpa only [mem_overloadedPairs_iff] using hmem'
        exact le_of_not_gt hnot
      have hzero_x' : m.binOverload j τ x' = 0 := le_antisymm hle_x' (m.binOverload_nonneg j τ x')
      rw [hzero_x, hzero_x']
      ring
  dsimp only [x'] at hterm
  simp only [cumulativeOverload_def, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← Finset.sum_filter]

/-- Theorem 2: if a unilateral deviation by agent `i` leaves the
set of overloaded sector-time pairs unchanged (`O(x'_i) = O(x)`), then the change in agent `i`'s
cost equals the change in the potential function `Φ`. -/
theorem agentCost_sub_eq_potentialFn_sub_of_overloadedPairs_eq
    (m : AirspaceOverloadModel M F T) (κ : ℝ) {x : F → ℝ} {i : M} {a : AgentAction m.owner i}
    (hO : m.overloadedPairs (unilateralUpdate m.owner x i a) = m.overloadedPairs x) :
    m.agentCost κ i (unilateralUpdate m.owner x i a) - m.agentCost κ i x =
      m.potentialFn κ (unilateralUpdate m.owner x i a) - m.potentialFn κ x := by
  classical
  let x' := unilateralUpdate m.owner x i a
  have hL : ∀ j : M, m.cumulativeOverload j x' - m.cumulativeOverload j x =
      ∑ τ ∈ Finset.univ.filter (fun τ : T ↦ (j, τ) ∈ m.overloadedPairs x),
        (m.occupancyContrib i j τ x' - m.occupancyContrib i j τ x) * m.binLength :=
    m.cumulativeOverload_sub_eq_of_overloadedPairs_eq hO
  have hdiag :
      ∑ p ∈ m.overloadedPairs x', m.occupancyContrib p.1 p.1 p.2 x' * m.binLength -
        ∑ p ∈ m.overloadedPairs x, m.occupancyContrib p.1 p.1 p.2 x * m.binLength =
      ∑ τ ∈ Finset.univ.filter (fun τ : T ↦ (i, τ) ∈ m.overloadedPairs x),
        (m.occupancyContrib i i τ x' - m.occupancyContrib i i τ x) * m.binLength := by
    rw [hO, ← Finset.sum_sub_distrib]
    have hsplit : ∀ p : M × T,
        (m.occupancyContrib p.1 p.1 p.2 x' * m.binLength -
          m.occupancyContrib p.1 p.1 p.2 x * m.binLength) =
        if p.1 = i then
          (m.occupancyContrib i i p.2 x' - m.occupancyContrib i i p.2 x) * m.binLength
        else 0 := by
      rintro ⟨j, τ⟩
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        ring
      · simp only [hji, ↓reduceIte]
        rw [m.occupancyContrib_unilateralUpdate_of_ne x hji j τ a]
        ring
    simp_rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact ⟨(i, τ), Finset.mem_filter.mpr ⟨hτ, rfl⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨-, rfl⟩ := hp
      rfl
  have hcost : m.agentCost κ i x' - m.agentCost κ i x =
      (1 - κ) * (m.cumulativeOverload i x' - m.cumulativeOverload i x) +
        κ * ∑ j : M, (m.cumulativeOverload j x' - m.cumulativeOverload j x) := by
    simp only [agentCost_eq_one_sub_mul_add_sum, Finset.sum_sub_distrib]
    ring
  have hpot : m.potentialFn κ x' - m.potentialFn κ x =
      κ * ∑ j : M, (m.cumulativeOverload j x' - m.cumulativeOverload j x) +
        (1 - κ) *
          (∑ p ∈ m.overloadedPairs x', m.occupancyContrib p.1 p.1 p.2 x' * m.binLength -
            ∑ p ∈ m.overloadedPairs x, m.occupancyContrib p.1 p.1 p.2 x * m.binLength) := by
    simp only [potentialFn_def, Finset.sum_sub_distrib]
    ring
  rw [hcost, hpot, hdiag, hL i]
  ring

/-- Theorem 2 (`main.tex:231-254`, global `GameTheory.IsExactPotential` form): if the
overloaded sector-time set is invariant under all unilateral deviations, `-potentialFn κ` is an
exact potential for `agentUtility κ`. -/
theorem isExactPotential_agentUtility_of_overloadedPairs_invariant
    (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (hO : ∀ (x : F → ℝ) (i : M) (a : AgentAction m.owner i),
      m.overloadedPairs (unilateralUpdate m.owner x i a) = m.overloadedPairs x) :
    GameTheory.IsExactPotential (m.agentUtility κ)
      (fun y ↦ -m.potentialFn κ (agentProfileEquiv m.owner y)) := by
  intro y i a
  simp only [agentUtility_def, agentProfileEquiv_update]
  have h := m.agentCost_sub_eq_potentialFn_sub_of_overloadedPairs_eq κ
    (hO (agentProfileEquiv m.owner y) i a)
  linarith

/-- Theorem 2 (`main.tex:231-254`, constrained `GameTheory.IsExactPotentialOn` form):
if the overloaded sector-time set is invariant under feasible unilateral deviations on `∏ i, A_i`,
`-potentialFn κ` is an exact potential on `m.agentFeasibleSet`. -/
theorem isExactPotentialOn_agentUtility_of_overloadedPairs_invariant
    (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (hO : ∀ x ∈ m.jointFeasibleSet, ∀ (i : M), ∀ a ∈ m.agentFeasibleSet i,
      m.overloadedPairs (unilateralUpdate m.owner x i a) = m.overloadedPairs x) :
    GameTheory.IsExactPotentialOn m.agentFeasibleSet (m.agentUtility κ)
      (fun y ↦ -m.potentialFn κ (agentProfileEquiv m.owner y)) := by
  intro y hy i a ha
  simp only [agentUtility_def, agentProfileEquiv_update]
  have hy' : agentProfileEquiv m.owner y ∈ m.jointFeasibleSet := by
    rw [← m.symm_mem_pi_agentFeasibleSet_iff, Equiv.symm_apply_apply]
    exact hy
  have h := m.agentCost_sub_eq_potentialFn_sub_of_overloadedPairs_eq κ (hO _ hy' i a ha)
  linarith

/-- Lemma 1: when `κ = 1`, `-potentialFn 1` is an unconditional exact
potential for `agentUtility 1` across the entire ambient profile space. -/
theorem isExactPotential_agentUtility_one (m : AirspaceOverloadModel M F T) :
    GameTheory.IsExactPotential (m.agentUtility 1)
      (fun y ↦ -m.potentialFn 1 (agentProfileEquiv m.owner y)) := by
  intro y i a
  simp only [m.agentUtility_def, agentProfileEquiv_update, m.agentCost_one, m.potentialFn_one]

/-- Lemma 1 (`main.tex:260-265`, constrained form): when `κ = 1`, `-potentialFn 1` is an
unconditional exact potential for `agentUtility 1` on `∏ i, A_i`. -/
theorem isExactPotentialOn_agentUtility_one (m : AirspaceOverloadModel M F T) :
    GameTheory.IsExactPotentialOn m.agentFeasibleSet (m.agentUtility 1)
      (fun y ↦ -m.potentialFn 1 (agentProfileEquiv m.owner y)) :=
  (m.isExactPotential_agentUtility_one).isExactPotentialOn m.agentFeasibleSet

end PotentialFunction

section NoNewOverloadAndMonotonicity

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- Equation (15): set `O_f(x, x'_i) = {(j, τ) ∈ M × T | ℓ_j^τ(x) = 0 ∧ ℓ_j^τ(x'_i) > 0}` of
sector-time pairs that were previously feasible (`ℓ_j^τ(x) = 0`) and become overloaded after
unilateral deviation `x'_i(a)`. -/
@[nolint defsWithUnderscore]
noncomputable def newOverloadedPairs (m : AirspaceOverloadModel M F T) (x : F → ℝ) (i : M)
    (a : AgentAction m.owner i) : Finset (M × T) :=
  by classical
  exact Finset.univ.filter (fun p : M × T ↦
    m.binOverload p.1 p.2 x = 0 ∧ 0 < m.binOverload p.1 p.2 (unilateralUpdate m.owner x i a))

/-- Membership characterization for `newOverloadedPairs`. -/
@[simp]
theorem mem_newOverloadedPairs_iff (m : AirspaceOverloadModel M F T) {x : F → ℝ} {i : M}
    {a : AgentAction m.owner i} {p : M × T} :
    p ∈ m.newOverloadedPairs x i a ↔
      m.binOverload p.1 p.2 x = 0 ∧ 0 < m.binOverload p.1 p.2 (unilateralUpdate m.owner x i a) := by
  classical
  change p ∈ Finset.univ.filter (fun p : M × T ↦
    m.binOverload p.1 p.2 x = 0 ∧ 0 < m.binOverload p.1 p.2 (unilateralUpdate m.owner x i a)) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Definition 4: unilateral action `a` satisfies the no-new-overload
restriction at `x` if `O_f(x, x'_i(a)) = ∅`. -/
@[nolint defsWithUnderscore]
noncomputable def IsNoNewOverload (m : AirspaceOverloadModel M F T) (x : F → ℝ) (i : M)
    (a : AgentAction m.owner i) : Prop :=
  m.newOverloadedPairs x i a = ∅

/-- Definitional equality for `IsNoNewOverload`. -/
theorem isNoNewOverload_def (m : AirspaceOverloadModel M F T) (x : F → ℝ) (i : M)
    (a : AgentAction m.owner i) :
    m.IsNoNewOverload x i a = (m.newOverloadedPairs x i a = ∅) := by rfl

/-- Logical characterization of `IsNoNewOverload`: no previously feasible sector-time pair
becomes overloaded. -/
theorem isNoNewOverload_iff (m : AirspaceOverloadModel M F T) {x : F → ℝ} {i : M}
    {a : AgentAction m.owner i} :
    m.IsNoNewOverload x i a ↔
      ∀ (j : M) (τ : T),
        m.binOverload j τ x = 0 → m.binOverload j τ (unilateralUpdate m.owner x i a) = 0 := by
  rw [isNoNewOverload_def, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h j τ h0
    have hnot : ¬ 0 < m.binOverload j τ (unilateralUpdate m.owner x i a) := by
      intro hpos
      exact h (j, τ) (m.mem_newOverloadedPairs_iff.mpr ⟨h0, hpos⟩)
    exact le_antisymm (le_of_not_gt hnot)
      (m.binOverload_nonneg j τ (unilateralUpdate m.owner x i a))
  · intro h p hp
    rcases m.mem_newOverloadedPairs_iff.mp hp with ⟨h0, hpos⟩
    rw [h p.1 p.2 h0] at hpos
    exact lt_irrefl 0 hpos

/-- Keeping agent `i`'s current action `restrictAction m.owner x i` always satisfies
`IsNoNewOverload`. -/
@[simp]
theorem isNoNewOverload_restrictAction (m : AirspaceOverloadModel M F T) (x : F → ℝ) (i : M) :
    m.IsNoNewOverload x i (restrictAction m.owner x i) := by
  rw [m.isNoNewOverload_iff]
  intro j τ h0
  simpa only [unilateralUpdate_restrictAction] using h0

/-- Set of admissible actions `A_i^{adm}(x)` for agent `i` at profile `x` induced by
Definition 4: actions in `A_i` satisfying `IsNoNewOverload m x i a`. -/
@[nolint defsWithUnderscore]
def admissibleActionSet (m : AirspaceOverloadModel M F T) (x : F → ℝ) (i : M) :
    Set (AgentAction m.owner i) :=
  {a ∈ m.agentFeasibleSet i | m.IsNoNewOverload x i a}

/-- Membership characterization for `admissibleActionSet`. -/
@[simp]
theorem mem_admissibleActionSet_iff (m : AirspaceOverloadModel M F T) {x : F → ℝ} {i : M}
    {a : AgentAction m.owner i} :
    a ∈ m.admissibleActionSet x i ↔ a ∈ m.agentFeasibleSet i ∧ m.IsNoNewOverload x i a := by rfl

/-- Finite set of all admissible local actions for agent `i` at profile `x`. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleActionFinset (m : AirspaceOverloadModel M F T)
    (x : F → ℝ) (i : M) : Finset (AgentAction m.owner i) :=
  by classical
  exact (Fintype.piFinset (fun _ : {f : F // m.owner f = i} ↦ m.actionSet)).filter
    (fun a ↦ m.IsNoNewOverload x i a)

/-- Membership characterization for `admissibleActionFinset`. -/
@[simp]
theorem mem_admissibleActionFinset_iff (m : AirspaceOverloadModel M F T)
    {x : F → ℝ} {i : M} {a : AgentAction m.owner i} :
    a ∈ m.admissibleActionFinset x i ↔ a ∈ m.admissibleActionSet x i := by
  classical
  simp only [admissibleActionFinset, Finset.mem_filter, Fintype.mem_piFinset,
    m.mem_admissibleActionSet_iff, m.mem_agentFeasibleSet_iff]

/-- Whenever `x ∈ A^n`, agent `i`'s current restriction `restrictAction m.owner x i` belongs to
`admissibleActionFinset m x i`, so the admissible set is nonempty. -/
theorem admissibleActionFinset_nonempty (m : AirspaceOverloadModel M F T)
    {x : F → ℝ} (hx : x ∈ m.jointFeasibleSet) (i : M) :
    (m.admissibleActionFinset x i).Nonempty := by
  refine ⟨restrictAction m.owner x i, (m.mem_admissibleActionFinset_iff).mpr ?_⟩
  rw [mem_admissibleActionSet_iff]
  refine ⟨?_, m.isNoNewOverload_restrictAction x i⟩
  rw [mem_agentFeasibleSet_iff]
  intro f
  rw [restrictAction_apply]
  exact (m.mem_jointFeasibleSet_iff.mp hx) f.1

/-- Under `IsNoNewOverload`, the overloaded sector-time set cannot expand:
`O(x'_i(a)) ⊆ O(x)`. -/
theorem overloadedPairs_subset_of_isNoNewOverload (m : AirspaceOverloadModel M F T)
    {x : F → ℝ} {i : M} {a : AgentAction m.owner i} (hadm : m.IsNoNewOverload x i a) :
    m.overloadedPairs (unilateralUpdate m.owner x i a) ⊆ m.overloadedPairs x := by
  intro p hp
  rw [mem_overloadedPairs_iff] at hp ⊢
  by_contra hnot
  have h0 : m.binOverload p.1 p.2 x = 0 :=
    le_antisymm (le_of_not_gt hnot) (m.binOverload_nonneg p.1 p.2 x)
  rw [(m.isNoNewOverload_iff.mp hadm) p.1 p.2 h0] at hp
  exact lt_irrefl 0 hp

/-- Lemma 2: under the no-new-overload restriction, if a unilateral
deviation changes the overloaded sector-time set (`O(x'_i) ≠ O(x)`), then it strictly shrinks
it: `O(x'_i) ⊂neq O(x)`. -/
theorem overloadedPairs_ssubset_of_isNoNewOverload_of_ne (m : AirspaceOverloadModel M F T)
    {x : F → ℝ} {i : M} {a : AgentAction m.owner i} (hadm : m.IsNoNewOverload x i a)
    (hne : m.overloadedPairs (unilateralUpdate m.owner x i a) ≠ m.overloadedPairs x) :
    m.overloadedPairs (unilateralUpdate m.owner x i a) ⊂ m.overloadedPairs x :=
  Finset.ssubset_iff_subset_ne.mpr ⟨m.overloadedPairs_subset_of_isNoNewOverload hadm, hne⟩

end NoNewOverloadAndMonotonicity

end AirspaceOverloadModel

end Papers.arxiv_2511_13770
