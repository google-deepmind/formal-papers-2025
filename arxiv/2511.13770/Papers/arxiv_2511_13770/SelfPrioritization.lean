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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Prioritizing Cooperative Behavior and Sufficient Bound on `κ`

This module formalizes Definition 3 (`Self-prioritizing cooperative behavior`) and Theorem 1
(`thm:self-prio`) from Section 4.1 and Appendix A of Im, Delahaye, Fridovich-Keil, and Topcu
(`arXiv:2511.13770v3`), together with a counterexample and sharp repair for non-integer-bin
dwell durations.

## Main declarations

- `Papers.arxiv_2511_13770.AirspaceOverloadModel.IsSelfPrioritizing`: predicate asserting that
  no unilateral deviation by agent `i` that reduces `agentCost` can strictly increase agent `i`'s
  own cumulative overload `L_i`.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.externalDwellTime`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.maxExternalDwellTime`: total dwell time
  $W_i = \sum_{f \in \mathcal{F}_i} \sum_{j \in \mathcal{S}_f \setminus \{i\}} (q_{fj}(0) -
  e_{fj}(0))$ and $\max_{i \in \mathcal{M}} W_i$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.binCeilingDwellTime`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.maxBinCeilingDwellTime`: discretized
  bin-ceiling dwell bound $W_i^{\mathrm{bin}} = \sum_{f \in \mathcal{F}_i} \sum_{j \ne i}
  \lceil (q_{fj}(0) - e_{fj}(0)) / \Delta\tau \rceil \Delta\tau$ valid for arbitrary real
  entry/exit times and actions.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.cumulativeOverload_step_ge_binLength`:
  granularity bound $\Delta L_i \ge \Delta\tau$ whenever $L_i(\mathbf{x}') > L_i(\mathbf{x})$.
- `isSelfPrioritizing_of_lt_binLength_div_max_ceiling` (in
  `Papers.arxiv_2511_13770.AirspaceOverloadModel`): unconditional repaired Theorem 1 for
  arbitrary real entry/exit times and actions using $W_i^{\mathrm{bin}}$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.isSelfPrioritizing_of_lt_binLength_div_max`:
  exact Theorem 1 bound $\kappa < \Delta\tau / \max_i W_i$ when each cross-sector dwell duration
  is an integer multiple of $\Delta\tau$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.selfPrioCounterexampleModel`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.selfPrioCounterexample_disjoint_intervals`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.selfPrioCounterexample_feasible_deviation`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.selfPrioCounterexample_not_isSelfPrioritizing`:
  two-sector counterexample showing that the unadjusted $W_i$ bound can fail when dwell durations
  are not integer multiples of $\Delta\tau$, and refuting unguarded Equation (10).

## Source correspondence

Anchored to `main.tex` and `appendix.tex` (`arXiv:2511.13770v3`):

- Definition 3 (`main.tex:196-204`): `IsSelfPrioritizing`.
- Equation (11) (`main.tex:209-214`): `externalDwellTime`,
  `externalDwellTime_eq_sum_traversedSectors`, `maxExternalDwellTime`.
- Theorem 1 (`main.tex:207-220`) and
  Appendix A proof (`appendix.tex:3-44`):
  `cumulativeOverload_step_ge_binLength`, `otherOverload_sub_ge_neg_binCeilingDwellTime`,
  `otherOverload_sub_ge_neg_externalDwellTime_of_dwell_nat_mul`,
  `isSelfPrioritizing_of_lt_binLength_div_max_ceiling`,
  `isSelfPrioritizing_of_lt_binLength_div_max`,
  `selfPrioCounterexample_disjoint_intervals`, `selfPrioCounterexample_feasible_deviation`,
  `selfPrioCounterexample_not_isSelfPrioritizing`.

## Formalization Notes

1. Theorem 1 (`main.tex:207-220`) and the dwell-time inequality in its
   proof (`appendix.tex:24-28`) assume that a flight spending duration $q_{fj}(0) - e_{fj}(0)$ in
   sector $j$ occupies at most $(q_{fj}(0) - e_{fj}(0)) / \Delta\tau$ discrete time bins of length
   $\Delta\tau$. For unaligned real entry/exit times (such as $q_{fj}(0) - e_{fj}(0) =
   1.01\Delta\tau$), a flight can occupy $\lceil (q_{fj}(0) - e_{fj}(0)) / \Delta\tau \rceil = 2$
   bins, so $\Delta L_{-i}$ can drop below $-W_i$ and violate self-prioritization; see
   `selfPrioCounterexample_not_isSelfPrioritizing` and `README.md#formalization-notes`.
2. Definition 3 display Equation (10) (`main.tex:200-202`) omits the cost-improvement antecedent
   $J_i(\mathbf{x}'_i(a)) \le J_i(\mathbf{x})$ stated in the definition prose (`main.tex:197-199`)
   and Appendix A (`appendix.tex:38-40`); `IsSelfPrioritizing` encodes the intended antecedent,
   and `selfPrioCounterexample_not_isSelfPrioritizing` refutes the unguarded display inequality on
   feasible schedules.
-/

public section

namespace Papers.arxiv_2511_13770

namespace AirspaceOverloadModel

section SelfPrioritizationCore

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- Definition 3 (Self-prioritizing cooperative behavior): agent `i` exhibits self-prioritizing
cooperative behavior if it never adopts a cost-improving unilateral action `a`
(`J_i(x'_i(a)) ≤ J_i(x)`) that strictly increases its own cumulative overload
(`L_i(x) < L_i(x'_i(a))`). -/
@[nolint defsWithUnderscore]
def IsSelfPrioritizing (m : AirspaceOverloadModel M F T) (κ : ℝ) (i : M) : Prop :=
  ∀ (x : F → ℝ) (a : AgentAction m.owner i),
    m.agentCost κ i (unilateralUpdate m.owner x i a) ≤ m.agentCost κ i x →
      m.cumulativeOverload i (unilateralUpdate m.owner x i a) ≤ m.cumulativeOverload i x

/-- Definitional equality for `IsSelfPrioritizing`. -/
theorem isSelfPrioritizing_def (m : AirspaceOverloadModel M F T) (κ : ℝ) (i : M) :
    m.IsSelfPrioritizing κ i =
      ∀ (x : F → ℝ) (a : AgentAction m.owner i),
        m.agentCost κ i (unilateralUpdate m.owner x i a) ≤ m.agentCost κ i x →
          m.cumulativeOverload i (unilateralUpdate m.owner x i a) ≤
            m.cumulativeOverload i x :=
  by rfl

/-- Strict-improvement specialization of `IsSelfPrioritizing`. -/
theorem IsSelfPrioritizing.le_of_agentCost_lt {m : AirspaceOverloadModel M F T} {κ : ℝ} {i : M}
    (h : m.IsSelfPrioritizing κ i) {x : F → ℝ} {a : AgentAction m.owner i}
    (hlt : m.agentCost κ i (unilateralUpdate m.owner x i a) < m.agentCost κ i x) :
    m.cumulativeOverload i (unilateralUpdate m.owner x i a) ≤ m.cumulativeOverload i x :=
  h x a hlt.le

/-- Equation (11): total dwell time `W_i = ∑_{f ∈ F_i} ∑_{j ∈ S_f \ {i}} (q_{fj}(0) - e_{fj}(0))`
of flights assigned to agent `i` in sectors other than `i`. Non-traversed sectors satisfy
`exitTime f j = entryTime f j` and contribute `0`. -/
@[nolint defsWithUnderscore]
def externalDwellTime (m : AirspaceOverloadModel M F T) (i : M) : ℝ :=
  ∑ f ∈ m.flightsOf i, ∑ j ∈ Finset.univ.erase i, (m.exitTime f j - m.entryTime f j)

/-- Definitional equality for `externalDwellTime`. -/
theorem externalDwellTime_def (m : AirspaceOverloadModel M F T) (i : M) :
    m.externalDwellTime i =
      ∑ f ∈ m.flightsOf i, ∑ j ∈ Finset.univ.erase i, (m.exitTime f j - m.entryTime f j) := by rfl

/-- `externalDwellTime` equals the sum restricted strictly to traversed external sectors
`j ∈ S_f \ {i}`. -/
theorem externalDwellTime_eq_sum_traversedSectors (m : AirspaceOverloadModel M F T) (i : M) :
    m.externalDwellTime i =
      ∑ f ∈ m.flightsOf i, ∑ j ∈ (m.traversedSectors f).erase i,
        (m.exitTime f j - m.entryTime f j) := by
  rw [externalDwellTime_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  symm
  refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) ?_
  intro j hj hnot
  rw [Finset.mem_erase] at hj hnot
  have hnot_trav : j ∉ m.traversedSectors f := fun ht ↦ hnot ⟨hj.1, ht⟩
  rw [mem_traversedSectors_iff, not_lt] at hnot_trav
  linarith [m.entryTime_le_exitTime f j]

/-- `externalDwellTime` is always nonnegative. -/
theorem externalDwellTime_nonneg (m : AirspaceOverloadModel M F T) (i : M) :
    0 ≤ m.externalDwellTime i :=
  Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun j _ ↦
    sub_nonneg.mpr (m.entryTime_le_exitTime f j)

/-- Maximum external dwell time `max_{i ∈ M} W_i` across all agents `i ∈ M`. -/
@[nolint defsWithUnderscore]
def maxExternalDwellTime (m : AirspaceOverloadModel M F T) [Nonempty M] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ m.externalDwellTime i)

/-- Every agent's external dwell time is bounded above by `maxExternalDwellTime`. -/
theorem externalDwellTime_le_max (m : AirspaceOverloadModel M F T) [Nonempty M] (i : M) :
    m.externalDwellTime i ≤ m.maxExternalDwellTime :=
  Finset.le_sup' (fun j ↦ m.externalDwellTime j) (Finset.mem_univ i)

/-- `maxExternalDwellTime` is nonnegative. -/
theorem maxExternalDwellTime_nonneg (m : AirspaceOverloadModel M F T) [Nonempty M] :
    0 ≤ m.maxExternalDwellTime :=
  let ⟨i⟩ := ‹Nonempty M›
  (m.externalDwellTime_nonneg i).trans (m.externalDwellTime_le_max i)

/-- Discretized external dwell bin count `∑_{f ∈ F_i} ∑_{j ≠ i} ⌈(q_{fj}(0) - e_{fj}(0)) / Δτ⌉`
bounding the maximum number of `Δτ`-spaced bins occupied in sectors `j ≠ i`. -/
@[nolint defsWithUnderscore]
noncomputable def binCeilingDwellCount (m : AirspaceOverloadModel M F T) (i : M) : ℕ :=
  ∑ f ∈ m.flightsOf i, ∑ j ∈ Finset.univ.erase i,
    Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength)

/-- Definitional equality for `binCeilingDwellCount`. -/
theorem binCeilingDwellCount_def (m : AirspaceOverloadModel M F T) (i : M) :
    m.binCeilingDwellCount i =
      ∑ f ∈ m.flightsOf i, ∑ j ∈ Finset.univ.erase i,
        Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) := by rfl

/-- Bin-ceiling external dwell time `W_i^{bin} = binCeilingDwellCount m i * Δτ`. -/
@[nolint defsWithUnderscore]
noncomputable def binCeilingDwellTime (m : AirspaceOverloadModel M F T) (i : M) : ℝ :=
  (m.binCeilingDwellCount i : ℝ) * m.binLength

/-- Definitional equality for `binCeilingDwellTime`. -/
theorem binCeilingDwellTime_def (m : AirspaceOverloadModel M F T) (i : M) :
    m.binCeilingDwellTime i = (m.binCeilingDwellCount i : ℝ) * m.binLength := by rfl

/-- `binCeilingDwellTime` is always nonnegative. -/
theorem binCeilingDwellTime_nonneg (m : AirspaceOverloadModel M F T) (i : M) :
    0 ≤ m.binCeilingDwellTime i :=
  mul_nonneg (Nat.cast_nonneg _) m.binLength_pos.le

/-- `externalDwellTime i ≤ binCeilingDwellTime i` always holds. -/
theorem externalDwellTime_le_binCeilingDwellTime (m : AirspaceOverloadModel M F T) (i : M) :
    m.externalDwellTime i ≤ m.binCeilingDwellTime i := by
  rw [externalDwellTime_def, binCeilingDwellTime_def, binCeilingDwellCount_def, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hceil : (m.exitTime f j - m.entryTime f j) / m.binLength ≤
      (Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) : ℝ) :=
    Nat.le_ceil _
  calc
    m.exitTime f j - m.entryTime f j
      = ((m.exitTime f j - m.entryTime f j) / m.binLength) * m.binLength := by
        field_simp [m.binLength_pos.ne']
    _ ≤ (Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) : ℝ) * m.binLength :=
        mul_le_mul_of_nonneg_right hceil m.binLength_pos.le

/-- When every cross-sector dwell duration `q_{fj}(0) - e_{fj}(0)` (`f ∈ F_i`, `j ≠ i`) is an
integer multiple of `Δτ`, `binCeilingDwellTime m i` coincides with `externalDwellTime m i`. -/
theorem binCeilingDwellTime_eq_externalDwellTime_of_dwell_nat_mul
    (m : AirspaceOverloadModel M F T) (i : M)
    (hmult : ∀ f ∈ m.flightsOf i, ∀ j ∈ Finset.univ.erase i,
      ∃ k : ℕ, m.exitTime f j - m.entryTime f j = (k : ℝ) * m.binLength) :
    m.binCeilingDwellTime i = m.externalDwellTime i := by
  rw [binCeilingDwellTime_def, binCeilingDwellCount_def, externalDwellTime_def, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases hmult f hf j hj with ⟨k, hk⟩
  rw [hk, mul_div_cancel_right₀ _ m.binLength_pos.ne', Nat.ceil_natCast]

/-- Maximum bin-ceiling external dwell time `max_{i ∈ M} W_i^{bin}` across all agents. -/
@[nolint defsWithUnderscore]
noncomputable def maxBinCeilingDwellTime (m : AirspaceOverloadModel M F T) [Nonempty M] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ m.binCeilingDwellTime i)

/-- Every agent's bin-ceiling external dwell time is bounded above by `maxBinCeilingDwellTime`. -/
theorem binCeilingDwellTime_le_max (m : AirspaceOverloadModel M F T) [Nonempty M] (i : M) :
    m.binCeilingDwellTime i ≤ m.maxBinCeilingDwellTime :=
  Finset.le_sup' (fun j ↦ m.binCeilingDwellTime j) (Finset.mem_univ i)

/-- `maxBinCeilingDwellTime` is nonnegative. -/
theorem maxBinCeilingDwellTime_nonneg (m : AirspaceOverloadModel M F T) [Nonempty M] :
    0 ≤ m.maxBinCeilingDwellTime :=
  let ⟨i⟩ := ‹Nonempty M›
  (m.binCeilingDwellTime_nonneg i).trans (m.binCeilingDwellTime_le_max i)

/-- Granularity lemma: because instantaneous overloads are nonnegative integer multiples of
`1` aircraft, any strict increase `L_i(x) < L_i(x')` in cumulative overload is at least `Δτ`. -/
theorem cumulativeOverload_step_ge_binLength (m : AirspaceOverloadModel M F T) (i : M)
    {x x' : F → ℝ} (hlt : m.cumulativeOverload i x < m.cumulativeOverload i x') :
    m.binLength ≤ m.cumulativeOverload i x' - m.cumulativeOverload i x := by
  let N : (F → ℝ) → ℕ := fun y ↦ ∑ τ : T, m.binOverloadCount i τ y
  have hcast : ∀ y : F → ℝ, m.cumulativeOverload i y = (N y : ℝ) * m.binLength := by
    intro y
    simp only [N, cumulativeOverload_def, binOverload_eq_natCast, Nat.cast_sum, Finset.sum_mul]
  rw [hcast x, hcast x'] at hlt ⊢
  have hN : N x < N x' := by
    have hmul : (N x : ℝ) < (N x' : ℝ) := (mul_lt_mul_iff_of_pos_right m.binLength_pos).mp hlt
    exact Nat.cast_lt.mp hmul
  have hdiff : (1 : ℝ) ≤ (N x' : ℝ) - (N x : ℝ) := by
    have hnat : 1 ≤ N x' - N x := by omega
    have h1 : (1 : ℝ) ≤ ((N x' - N x : ℕ) : ℝ) := Nat.one_le_cast.mpr hnat
    rwa [Nat.cast_sub hN.le] at h1
  calc
    m.binLength = 1 * m.binLength := (one_mul _).symm
    _ ≤ ((N x' : ℝ) - (N x : ℝ)) * m.binLength :=
      mul_le_mul_of_nonneg_right hdiff m.binLength_pos.le
    _ = (N x' : ℝ) * m.binLength - (N x : ℝ) * m.binLength := sub_mul _ _ _

omit [DecidableEq M] in
/-- Because distinct time bins are separated by at least `Δτ`, the number of time bins `τ ∈ T`
lying in `[e_{fj}(x_f), q_{fj}(x_f))` is at most `⌈(q_{fj}(0) - e_{fj}(0)) / Δτ⌉`. -/
private lemma card_occupied_bins_le_ceil_dwell (m : AirspaceOverloadModel M F T)
    (f : F) (j : M) (x : F → ℝ)
    [DecidablePred fun τ : T ↦
      m.shiftedEntryTime f j (x f) ≤ m.binTime τ ∧
        m.binTime τ < m.shiftedExitTime f j (x f)] :
    (Finset.univ.filter (fun τ : T ↦
      m.shiftedEntryTime f j (x f) ≤ m.binTime τ ∧
        m.binTime τ < m.shiftedExitTime f j (x f))).card ≤
      Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) := by
  let e := m.shiftedEntryTime f j (x f)
  let q := m.shiftedExitTime f j (x f)
  let S : Finset T := Finset.univ.filter (fun τ : T ↦
    m.shiftedEntryTime f j (x f) ≤ m.binTime τ ∧
      m.binTime τ < m.shiftedExitTime f j (x f))
  let N := Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength)
  let φ : T → ℕ := fun τ ↦ Nat.floor ((m.binTime τ - e) / m.binLength)
  have hlen : 0 < m.binLength := m.binLength_pos
  have hqsub : q - e = m.exitTime f j - m.entryTime f j :=
    m.shiftedExitTime_sub_shiftedEntryTime f j (x f)
  calc
    S.card ≤ (Finset.range N).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro τ hτ
        dsimp only [S] at hτ
        rw [Finset.mem_coe, Finset.mem_filter] at hτ
        rcases hτ with ⟨-, he_le, hlt_q⟩
        have hlt_diff : m.binTime τ - e < m.exitTime f j - m.entryTime f j := by
          change m.binTime τ < q at hlt_q
          linarith
        have hpos_diff : 0 < m.exitTime f j - m.entryTime f j := by
          change e ≤ m.binTime τ at he_le
          change m.binTime τ < q at hlt_q
          linarith
        have hlt_div : (m.binTime τ - e) / m.binLength <
            (m.exitTime f j - m.entryTime f j) / m.binLength :=
          div_lt_div_of_pos_right hlt_diff hlen
        have hpos_div : 0 < (m.exitTime f j - m.entryTime f j) / m.binLength :=
          div_pos hpos_diff hlen
        exact Finset.mem_range.mpr (Nat.floor_lt_ceil_of_lt_of_pos hlt_div hpos_div)
      · intro τ₁ hτ₁ τ₂ hτ₂ hφ
        dsimp only [S] at hτ₁ hτ₂
        rw [Finset.mem_coe, Finset.mem_filter] at hτ₁ hτ₂
        by_contra hne
        have hsep : m.binLength ≤ |m.binTime τ₁ - m.binTime τ₂| := m.binSpacing τ₁ τ₂ hne
        have hu₁ : 0 ≤ (m.binTime τ₁ - e) / m.binLength :=
          div_nonneg (sub_nonneg.mpr hτ₁.2.1) hlen.le
        have hu₂ : 0 ≤ (m.binTime τ₂ - e) / m.binLength :=
          div_nonneg (sub_nonneg.mpr hτ₂.2.1) hlen.le
        rcases le_abs.mp hsep with h12 | h21
        · have hle : (m.binTime τ₂ - e) / m.binLength + 1 ≤
              (m.binTime τ₁ - e) / m.binLength := by
            rw [← div_self hlen.ne', ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hlen.le
          have hfl : (φ τ₂ : ℝ) + 1 < (φ τ₁ : ℝ) + 1 := by
            have h1 : (φ τ₂ : ℝ) ≤ (m.binTime τ₂ - e) / m.binLength := Nat.floor_le hu₂
            have h2 : (m.binTime τ₁ - e) / m.binLength < (φ τ₁ : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            linarith
          have hlt_nat : φ τ₂ < φ τ₁ := by exact_mod_cast add_lt_add_iff_right 1 |>.mp hfl
          exact hlt_nat.ne' hφ
        · have hle : (m.binTime τ₁ - e) / m.binLength + 1 ≤
              (m.binTime τ₂ - e) / m.binLength := by
            rw [← div_self hlen.ne', ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hlen.le
          have hfl : (φ τ₁ : ℝ) + 1 < (φ τ₂ : ℝ) + 1 := by
            have h1 : (φ τ₁ : ℝ) ≤ (m.binTime τ₁ - e) / m.binLength := Nat.floor_le hu₁
            have h2 : (m.binTime τ₂ - e) / m.binLength < (φ τ₂ : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            linarith
          have hlt_nat : φ τ₁ < φ τ₂ := by exact_mod_cast add_lt_add_iff_right 1 |>.mp hfl
          exact hlt_nat.ne hφ
    _ = N := Finset.card_range N

/-- For any sector `j`, the sum of occupancy counts `C_{ij}^τ(x)` over all bins `τ ∈ T` is bounded
by the sum of bin-ceiling dwell counts `∑_{f ∈ F_i} ⌈(q_{fj}(0) - e_{fj}(0)) / Δτ⌉`. -/
private lemma sum_occupancyCount_le_ceil_dwell (m : AirspaceOverloadModel M F T)
    (i j : M) (x : F → ℝ) :
    ∑ τ : T, m.occupancyCount i j τ x ≤
      ∑ f ∈ m.flightsOf i, Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) := by
  classical
  have hcount : ∀ τ : T, m.occupancyCount i j τ x =
      ((m.flightsOf i).filter (fun f ↦
        m.shiftedEntryTime f j (x f) ≤ m.binTime τ ∧
          m.binTime τ < m.shiftedExitTime f j (x f))).card := fun τ ↦ by
    rw [occupancyCount_def]
  simp_rw [hcount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [← Finset.card_filter]
  exact m.card_occupied_bins_le_ceil_dwell f j x

/-- For each sector `j ≠ i`, a unilateral update by agent `i` decreases `L_j` by at most the
bin-ceiling dwell time of agent `i`'s flights in sector `j`. -/
private lemma cumulativeOverload_sub_ge_of_ne (m : AirspaceOverloadModel M F T)
    (x : F → ℝ) {i j : M} (_hij : j ≠ i) (a : AgentAction m.owner i) :
    -((∑ f ∈ m.flightsOf i,
        Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) : ℕ) : ℝ) * m.binLength ≤
      m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x := by
  let x' := unilateralUpdate m.owner x i a
  have hbin : ∀ τ : T, -(m.occupancyContrib i j τ x) ≤
      m.binOverload j τ x' - m.binOverload j τ x := by
    intro τ
    have hocc : m.totalOccupancy j τ x - m.totalOccupancy j τ x' ≤ m.occupancyContrib i j τ x := by
      simp only [totalOccupancy_def]
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ m.occupancyContrib k j τ x)
        (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ m.occupancyContrib k j τ x')
          (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, m.occupancyContrib k j τ x' =
          ∑ k ∈ Finset.univ.erase i, m.occupancyContrib k j τ x := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact m.occupancyContrib_unilateralUpdate_of_ne x (Finset.ne_of_mem_erase hk) j τ a
      rw [hrest]
      linarith [m.occupancyContrib_nonneg i j τ x']
    have hℓ_nonneg : 0 ≤ m.binOverload j τ x' := m.binOverload_nonneg j τ x'
    by_cases hpos : 0 < m.binOverload j τ x
    · have hℓx : m.binOverload j τ x = m.totalOccupancy j τ x - (m.capacity j : ℝ) :=
        m.binOverload_of_pos hpos
      have hℓx' : m.totalOccupancy j τ x' - (m.capacity j : ℝ) ≤ m.binOverload j τ x' := by
        rw [binOverload_def]
        exact le_max_right _ _
      linarith
    · push Not at hpos
      have hℓx0 : m.binOverload j τ x = 0 := le_antisymm hpos (m.binOverload_nonneg j τ x)
      linarith [m.occupancyContrib_nonneg i j τ x]
  have hsum : -(∑ τ : T, m.occupancyContrib i j τ x) * m.binLength ≤
      m.cumulativeOverload j x' - m.cumulativeOverload j x := by
    simp only [cumulativeOverload_def, ← Finset.sum_mul, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ m.binLength_pos.le
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun τ _ ↦ hbin τ
  have hdwell : (∑ τ : T, m.occupancyContrib i j τ x) ≤
      ((∑ f ∈ m.flightsOf i,
        Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) : ℕ) : ℝ) := by
    simp only [occupancyContrib_def, ← Nat.cast_sum]
    exact Nat.cast_le.mpr (m.sum_occupancyCount_le_ceil_dwell i j x)
  have hmul : -((∑ f ∈ m.flightsOf i,
        Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) : ℕ) : ℝ) * m.binLength ≤
      -(∑ τ : T, m.occupancyContrib i j τ x) * m.binLength := by
    nlinarith [m.binLength_pos]
  exact hmul.trans hsum

/-- Unconditional dwell-time lower bound (repaired Equation (23) in Appendix A): under any
unilateral deviation by agent `i`, the aggregate overload change across other sectors satisfies
`Δ L_{-i} ≥ -W_i^{bin}`. -/
theorem otherOverload_sub_ge_neg_binCeilingDwellTime (m : AirspaceOverloadModel M F T)
    (x : F → ℝ) (i : M) (a : AgentAction m.owner i) :
    -m.binCeilingDwellTime i ≤
      ∑ j ∈ Finset.univ.erase i,
        (m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x) := by
  calc
    -m.binCeilingDwellTime i
      = ∑ j ∈ Finset.univ.erase i,
          -((∑ f ∈ m.flightsOf i,
              Nat.ceil ((m.exitTime f j - m.entryTime f j) / m.binLength) : ℕ) : ℝ) *
            m.binLength := by
        simp only [binCeilingDwellTime_def, binCeilingDwellCount_def, Nat.cast_sum,
          Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
        rw [Finset.sum_comm]
    _ ≤ ∑ j ∈ Finset.univ.erase i,
          (m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x) :=
      Finset.sum_le_sum fun j hj ↦
        m.cumulativeOverload_sub_ge_of_ne x (Finset.ne_of_mem_erase hj) a

/-- Exact Equation (23) in Appendix A (`Δ L_{-i} ≥ -W_i`) when every external dwell duration
`q_{fj}(0) - e_{fj}(0)` (`f ∈ F_i`, `j ≠ i`) is an integer multiple of `Δτ`. -/
theorem otherOverload_sub_ge_neg_externalDwellTime_of_dwell_nat_mul
    (m : AirspaceOverloadModel M F T) (x : F → ℝ) (i : M) (a : AgentAction m.owner i)
    (hmult : ∀ f ∈ m.flightsOf i, ∀ j ∈ Finset.univ.erase i,
      ∃ k : ℕ, m.exitTime f j - m.entryTime f j = (k : ℝ) * m.binLength) :
    -m.externalDwellTime i ≤
      ∑ j ∈ Finset.univ.erase i,
        (m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x) := by
  rw [← m.binCeilingDwellTime_eq_externalDwellTime_of_dwell_nat_mul i hmult]
  exact m.otherOverload_sub_ge_neg_binCeilingDwellTime x i a

/-- Per-agent self-prioritization from `κ * W_i^{bin} < Δτ` (valid for arbitrary real entry/exit
times and actions). -/
theorem isSelfPrioritizing_of_mul_lt_binLength_ceiling (m : AirspaceOverloadModel M F T)
    {κ : ℝ} (hκ0 : 0 ≤ κ) {i : M} (hκi : κ * m.binCeilingDwellTime i < m.binLength) :
    m.IsSelfPrioritizing κ i := by
  intro x a hcost
  by_contra hnot
  push Not at hnot
  have hΔLi : m.binLength ≤ m.cumulativeOverload i (unilateralUpdate m.owner x i a) -
      m.cumulativeOverload i x :=
    m.cumulativeOverload_step_ge_binLength i hnot
  have hΔLother : -m.binCeilingDwellTime i ≤
      ∑ j ∈ Finset.univ.erase i,
        (m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x) :=
    m.otherOverload_sub_ge_neg_binCeilingDwellTime x i a
  have hcost_diff : m.agentCost κ i (unilateralUpdate m.owner x i a) - m.agentCost κ i x =
      (m.cumulativeOverload i (unilateralUpdate m.owner x i a) - m.cumulativeOverload i x) +
        κ * ∑ j ∈ Finset.univ.erase i,
          (m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x) := by
    simp only [agentCost_def, Finset.sum_sub_distrib]
    ring
  have hκ_other : -(κ * m.binCeilingDwellTime i) ≤
      κ * ∑ j ∈ Finset.univ.erase i,
        (m.cumulativeOverload j (unilateralUpdate m.owner x i a) - m.cumulativeOverload j x) := by
    nlinarith
  linarith

/-- Repaired Theorem 1: unconditionally for arbitrary real entry/exit
times and actions, if `0 ≤ κ < Δτ / max_{i ∈ M} W_i^{bin}` (with `0 < max_{i ∈ M} W_i^{bin}`),
every agent exhibits self-prioritizing cooperative behavior. -/
theorem isSelfPrioritizing_of_lt_binLength_div_max_ceiling (m : AirspaceOverloadModel M F T)
    [Nonempty M] {κ : ℝ} (hκ0 : 0 ≤ κ) (hWpos : 0 < m.maxBinCeilingDwellTime)
    (hκ : κ < m.binLength / m.maxBinCeilingDwellTime) (i : M) :
    m.IsSelfPrioritizing κ i := by
  have hmul : κ * m.maxBinCeilingDwellTime < m.binLength := (lt_div_iff₀ hWpos).mp hκ
  have hle : κ * m.binCeilingDwellTime i ≤ κ * m.maxBinCeilingDwellTime :=
    mul_le_mul_of_nonneg_left (m.binCeilingDwellTime_le_max i) hκ0
  exact m.isSelfPrioritizing_of_mul_lt_binLength_ceiling hκ0 (hle.trans_lt hmul)

/-- Per-agent Theorem 1 under integer-multiple cross-sector dwell durations: if `0 ≤ κ` and
`κ * W_i < Δτ`, then agent `i` is self-prioritizing. -/
theorem isSelfPrioritizing_of_mul_lt_binLength_of_dwell_nat_mul
    (m : AirspaceOverloadModel M F T) {κ : ℝ} (hκ0 : 0 ≤ κ) {i : M}
    (hmult : ∀ f ∈ m.flightsOf i, ∀ j ∈ Finset.univ.erase i,
      ∃ k : ℕ, m.exitTime f j - m.entryTime f j = (k : ℝ) * m.binLength)
    (hκi : κ * m.externalDwellTime i < m.binLength) :
    m.IsSelfPrioritizing κ i := by
  rw [← m.binCeilingDwellTime_eq_externalDwellTime_of_dwell_nat_mul i hmult] at hκi
  exact m.isSelfPrioritizing_of_mul_lt_binLength_ceiling hκ0 hκi

/-- Exact Theorem 1 under integer-multiple
external dwell durations: if every cross-sector dwell duration `q_{fj}(0) - e_{fj}(0)` (`j ≠ owner
f`) is an integer multiple of `Δτ` and `0 ≤ κ < Δτ / max_{i ∈ M} W_i` (with `0 < max_{i ∈ M}
W_i`), then every agent exhibits self-prioritizing cooperative behavior. -/
theorem isSelfPrioritizing_of_lt_binLength_div_max (m : AirspaceOverloadModel M F T) [Nonempty M]
    (hmult : ∀ f : F, ∀ j : M, j ≠ m.owner f →
      ∃ k : ℕ, m.exitTime f j - m.entryTime f j = (k : ℝ) * m.binLength)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hWpos : 0 < m.maxExternalDwellTime)
    (hκ : κ < m.binLength / m.maxExternalDwellTime) (i : M) :
    m.IsSelfPrioritizing κ i := by
  have hmul : κ * m.maxExternalDwellTime < m.binLength := (lt_div_iff₀ hWpos).mp hκ
  have hle : κ * m.externalDwellTime i ≤ κ * m.maxExternalDwellTime :=
    mul_le_mul_of_nonneg_left (m.externalDwellTime_le_max i) hκ0
  refine m.isSelfPrioritizing_of_mul_lt_binLength_of_dwell_nat_mul hκ0 ?_ (hle.trans_lt hmul)
  intro f hf j hj
  exact hmult f j (fun hown ↦ (Finset.mem_erase.mp hj).1 (hown.trans (m.mem_flightsOf_iff.mp hf)))

end SelfPrioritizationCore

section ErrataCounterexample

/-- Two-sector, three-flight, five-bin counterexample to Theorem 1
when external dwell times are not integer multiples of `Δτ`:
- Sectors `0, 1` with `capacity = 1`, `binLength = 1`, `binTime τ = τ` (`τ ∈ {0, 1, 2, 3, 4}`),
  `actionSet = {0, 2}`.
- Flight `0` (owned by `0`) traverses sector `0` on `[0, 1)` and sector `1` on `[1, 2.01)`
  (disjoint contiguous intervals).
- Flight `1` (owned by `1`) traverses sector `1` on `[1, 3)` only.
- Flight `2` (owned by `1`) traverses sector `0` on `[2, 3)` only.
Then `W₀ = 1.01`, `W₁ = 1`, so `κ = 4 / 5 < 1 / 1.01`, yet shifting flight `0` from `0` to `2`
is feasible, reduces `J₀` from `8 / 5` to `1`, and increases `L₀` from `0` to `1`. -/
@[nolint defsWithUnderscore]
noncomputable def selfPrioCounterexampleModel : AirspaceOverloadModel (Fin 2) (Fin 3) (Fin 5) where
  owner f := if f = 0 then 0 else 1
  binTime τ := (τ : ℕ)
  binLength := 1
  binLength_pos := zero_lt_one
  binSpacing := by
    intro τ₁ τ₂ hne
    fin_cases τ₁ <;> fin_cases τ₂ <;> simp_all <;> norm_num
  capacity _ := 1
  capacity_pos _ := zero_lt_one
  entryTime f i :=
    if f = 0 then (if i = 0 then 0 else 1)
    else if f = 1 then (if i = 0 then 0 else 1)
    else (if i = 0 then 2 else 0)
  exitTime f i :=
    if f = 0 then (if i = 0 then 1 else 201 / 100)
    else if f = 1 then (if i = 0 then 0 else 3)
    else (if i = 0 then 3 else 0)
  entryTime_le_exitTime := by
    intro f i
    fin_cases f <;> fin_cases i <;> norm_num
  actionSet := {0, 2}
  actionSet_nonempty := ⟨0, by simp⟩

/-- Every flight in `selfPrioCounterexampleModel` occupies pairwise disjoint time intervals across
distinct sectors (valid physical single-flight trajectory). -/
theorem selfPrioCounterexample_disjoint_intervals :
    ∀ (f : Fin 3) (i j : Fin 2), i ≠ j →
      Disjoint
        (Set.Ico (selfPrioCounterexampleModel.entryTime f i)
          (selfPrioCounterexampleModel.exitTime f i))
        (Set.Ico (selfPrioCounterexampleModel.entryTime f j)
          (selfPrioCounterexampleModel.exitTime f j)) := by
  intro f i j hij
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rcases ht1 with ⟨h1l, h1r⟩
  rcases ht2 with ⟨h2l, h2r⟩
  fin_cases f <;> fin_cases i <;> fin_cases j <;>
    simp [selfPrioCounterexampleModel] at hij h1l h1r h2l h2r <;>
    linarith

private lemma selfPrioCounterexample_flightsOf_zero :
    selfPrioCounterexampleModel.flightsOf 0 = {0} := by
  ext f
  simp only [mem_flightsOf_iff, Finset.mem_singleton, selfPrioCounterexampleModel]
  fin_cases f <;> decide

private lemma selfPrioCounterexample_flightsOf_one :
    selfPrioCounterexampleModel.flightsOf 1 = {1, 2} := by
  ext f
  simp only [mem_flightsOf_iff, Finset.mem_insert, Finset.mem_singleton,
    selfPrioCounterexampleModel]
  fin_cases f <;> decide

private lemma selfPrioCounterexample_occupancyCount_eval (j i : Fin 2) (τ : Fin 5) (x : Fin 3 → ℝ) :
    selfPrioCounterexampleModel.occupancyCount j i τ x =
      ∑ f ∈ selfPrioCounterexampleModel.flightsOf j,
        if selfPrioCounterexampleModel.shiftedEntryTime f i (x f) ≤
            selfPrioCounterexampleModel.binTime τ ∧
          selfPrioCounterexampleModel.binTime τ <
            selfPrioCounterexampleModel.shiftedExitTime f i (x f)
        then 1 else 0 := by
  classical
  rw [occupancyCount_def]
  convert Finset.card_filter _ _

private lemma selfPrioCounterexample_totalOccupancy_eval (i : Fin 2) (τ : Fin 5) (x : Fin 3 → ℝ) :
    selfPrioCounterexampleModel.totalOccupancy i τ x =
      ((if selfPrioCounterexampleModel.shiftedEntryTime 0 i (x 0) ≤
            selfPrioCounterexampleModel.binTime τ ∧
          selfPrioCounterexampleModel.binTime τ <
            selfPrioCounterexampleModel.shiftedExitTime 0 i (x 0)
          then (1 : ℝ) else 0) +
        (if selfPrioCounterexampleModel.shiftedEntryTime 1 i (x 1) ≤
            selfPrioCounterexampleModel.binTime τ ∧
          selfPrioCounterexampleModel.binTime τ <
            selfPrioCounterexampleModel.shiftedExitTime 1 i (x 1)
          then (1 : ℝ) else 0) +
        (if selfPrioCounterexampleModel.shiftedEntryTime 2 i (x 2) ≤
            selfPrioCounterexampleModel.binTime τ ∧
          selfPrioCounterexampleModel.binTime τ <
            selfPrioCounterexampleModel.shiftedExitTime 2 i (x 2)
          then (1 : ℝ) else 0)) := by
  rw [totalOccupancy_def, Fin.sum_univ_two, occupancyContrib_def, occupancyContrib_def,
    selfPrioCounterexample_occupancyCount_eval, selfPrioCounterexample_occupancyCount_eval,
    selfPrioCounterexample_flightsOf_zero, selfPrioCounterexample_flightsOf_one,
    Finset.sum_singleton, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

/-- Feasible witness data for `selfPrioCounterexampleModel`: `x₀ = (0, 0, 0) ∈ A^n` and
`a = 2 ∈ A_0` strictly reduce `J₀` at `κ = 4 / 5` while strictly increasing `L₀`. -/
theorem selfPrioCounterexample_feasible_deviation :
    let x₀ : Fin 3 → ℝ := fun _ ↦ 0
    let a : AgentAction selfPrioCounterexampleModel.owner 0 := fun _ ↦ 2
    x₀ ∈ selfPrioCounterexampleModel.jointFeasibleSet ∧
      a ∈ selfPrioCounterexampleModel.agentFeasibleSet 0 ∧
      selfPrioCounterexampleModel.agentCost (4 / 5) 0
          (unilateralUpdate selfPrioCounterexampleModel.owner x₀ 0 a) ≤
        selfPrioCounterexampleModel.agentCost (4 / 5) 0 x₀ ∧
      selfPrioCounterexampleModel.cumulativeOverload 0 x₀ <
        selfPrioCounterexampleModel.cumulativeOverload 0
          (unilateralUpdate selfPrioCounterexampleModel.owner x₀ 0 a) := by
  let x₀ : Fin 3 → ℝ := fun _ ↦ 0
  let a : AgentAction selfPrioCounterexampleModel.owner 0 := fun _ ↦ 2
  let x' := unilateralUpdate selfPrioCounterexampleModel.owner x₀ 0 a
  have hx₀_mem : x₀ ∈ selfPrioCounterexampleModel.jointFeasibleSet := by
    rw [mem_jointFeasibleSet_iff]
    intro f
    simp [x₀, selfPrioCounterexampleModel]
  have ha_mem : a ∈ selfPrioCounterexampleModel.agentFeasibleSet 0 := by
    rw [mem_agentFeasibleSet_iff]
    intro f
    simp [a, selfPrioCounterexampleModel]
  have hx'0 : x' 0 = 2 := by
    simpa [x', a] using
      unilateralUpdate_apply_of_eq selfPrioCounterexampleModel.owner x₀ 0 a (f := 0) (by decide)
  have hx'1 : x' 1 = 0 := by
    simpa [x', x₀] using
      unilateralUpdate_apply_of_ne selfPrioCounterexampleModel.owner x₀ 0 a (f := 1) (by decide)
  have hx'2 : x' 2 = 0 := by
    simpa [x', x₀] using
      unilateralUpdate_apply_of_ne selfPrioCounterexampleModel.owner x₀ 0 a (f := 2) (by decide)
  have hL0x₀ : selfPrioCounterexampleModel.cumulativeOverload 0 x₀ = 0 := by
    rw [cumulativeOverload_eq_zero_iff]
    intro τ
    rw [binOverload_eq_zero_iff, selfPrioCounterexample_totalOccupancy_eval]
    fin_cases τ <;>
      simp [shiftedEntryTime_def, shiftedExitTime_def, x₀, selfPrioCounterexampleModel] <;>
      norm_num
  have hL1x₀ : selfPrioCounterexampleModel.cumulativeOverload 1 x₀ = 2 := by
    simp only [cumulativeOverload_def, Fin.sum_univ_five, binOverload_def,
      selfPrioCounterexample_totalOccupancy_eval]
    simp [shiftedEntryTime_def, shiftedExitTime_def, x₀, selfPrioCounterexampleModel]
    norm_num
  have hL0x' : selfPrioCounterexampleModel.cumulativeOverload 0 x' = 1 := by
    simp only [cumulativeOverload_def, Fin.sum_univ_five, binOverload_def,
      selfPrioCounterexample_totalOccupancy_eval]
    simp [shiftedEntryTime_def, shiftedExitTime_def, hx'0, hx'1, hx'2,
      selfPrioCounterexampleModel]
    norm_num
  have hL1x' : selfPrioCounterexampleModel.cumulativeOverload 1 x' = 0 := by
    rw [cumulativeOverload_eq_zero_iff]
    intro τ
    rw [binOverload_eq_zero_iff, selfPrioCounterexample_totalOccupancy_eval]
    fin_cases τ <;>
      simp [shiftedEntryTime_def, shiftedExitTime_def, hx'0, hx'1, hx'2,
        selfPrioCounterexampleModel] <;>
      norm_num
  have hJ_le : selfPrioCounterexampleModel.agentCost (4 / 5) 0 x' ≤
      selfPrioCounterexampleModel.agentCost (4 / 5) 0 x₀ := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp only [agentCost_def, herase, Finset.sum_singleton]
    rw [hL0x₀, hL1x₀, hL0x', hL1x']
    norm_num
  have hL_lt : selfPrioCounterexampleModel.cumulativeOverload 0 x₀ <
      selfPrioCounterexampleModel.cumulativeOverload 0 x' := by
    rw [hL0x₀, hL0x']
    norm_num
  exact ⟨hx₀_mem, ha_mem, hJ_le, hL_lt⟩

/-- Disproof witness for Theorem 1 without dwell-duration alignment:
`κ = 4 / 5` satisfies `0 ≤ κ < Δτ / max_{i ∈ M} W_i`, yet agent `0` is not self-prioritizing even
on feasible profiles and feasible deviations. -/
theorem selfPrioCounterexample_not_isSelfPrioritizing :
    0 ≤ (4 / 5 : ℝ) ∧
      0 < selfPrioCounterexampleModel.maxExternalDwellTime ∧
      (4 / 5 : ℝ) < selfPrioCounterexampleModel.binLength /
        selfPrioCounterexampleModel.maxExternalDwellTime ∧
      ¬ selfPrioCounterexampleModel.IsSelfPrioritizing (4 / 5) 0 ∧
      ¬ (∀ x ∈ selfPrioCounterexampleModel.jointFeasibleSet,
          ∀ a ∈ selfPrioCounterexampleModel.agentFeasibleSet 0,
            selfPrioCounterexampleModel.cumulativeOverload 0
                (unilateralUpdate selfPrioCounterexampleModel.owner x 0 a) ≤
              selfPrioCounterexampleModel.cumulativeOverload 0 x) := by
  have hW0 : selfPrioCounterexampleModel.externalDwellTime 0 = 101 / 100 := by
    rw [externalDwellTime_def, selfPrioCounterexample_flightsOf_zero]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase]
    simp [selfPrioCounterexampleModel]
    norm_num
  have hW1 : selfPrioCounterexampleModel.externalDwellTime 1 = 1 := by
    rw [externalDwellTime_def, selfPrioCounterexample_flightsOf_one]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase]
    simp [selfPrioCounterexampleModel]
    norm_num
  have hmax : selfPrioCounterexampleModel.maxExternalDwellTime = 101 / 100 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> dsimp
      · exact hW0.le
      · rw [hW1]; norm_num
    · rw [← hW0]
      exact selfPrioCounterexampleModel.externalDwellTime_le_max 0
  have hWpos : 0 < selfPrioCounterexampleModel.maxExternalDwellTime := by
    rw [hmax]; norm_num
  have hκlt : (4 / 5 : ℝ) < selfPrioCounterexampleModel.binLength /
      selfPrioCounterexampleModel.maxExternalDwellTime := by
    rw [hmax]
    change (4 / 5 : ℝ) < 1 / (101 / 100)
    norm_num
  obtain ⟨hx₀, ha, hJ_le, hL_lt⟩ := selfPrioCounterexample_feasible_deviation
  refine ⟨by norm_num, hWpos, hκlt, fun hsp ↦ ?_, fun heq8 ↦ ?_⟩
  · exact not_le_of_gt hL_lt (hsp _ _ hJ_le)
  · exact not_le_of_gt hL_lt (heq8 _ hx₀ _ ha)

end ErrataCounterexample

end AirspaceOverloadModel

end Papers.arxiv_2511_13770
