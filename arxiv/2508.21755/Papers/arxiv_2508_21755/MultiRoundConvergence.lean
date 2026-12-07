module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "Analysis of Semantic Communication for Logic-based Hypothesis Deduction",
   arXiv:2508.21755 (v2), https://arxiv.org/abs/2508.21755v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2508_21755.SingleRoundWaterFilling

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Semantic Communication, Candidate Message Selection, and Convergence Analysis

Formalizes Sections VI–VIII of Saz, Xiong, and Fekri (`arXiv:2508.21755v2`): long-term vs.
recursive short-term water-filling (`main.tex:359-374`, Eq. 22), candidate subset and greedy
short-term selection (`main.tex:375-390`, Eq. 23), Lemma 2 rounding-preserving convergence and
counterexamples (`main.tex:391-405`, Eq. 24), Lemma 3 finite-capacity box bounds, arbitrary-pool
counterexample, complete-pool `< 1` bound, and granularity witness (`main.tex:407-414`, Eq. 25),
and joint infinite-world pipeline non-vacuity.
-/

public section

namespace Papers.arxiv_2508_21755

open scoped BigOperators

section MultiRoundWaterFilling

/-- Water level $\theta_{\mathrm{total}}$ for long-term water-filling over $T$ rounds with
per-round budget $B$ (`main.tex:363-365`). -/
noncomputable def longTermWaterFillLevel {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (T : ℕ) : ℝ :=
  waterFillLevel n ((T : ℝ) * B)

/-- Definitional unfolding of `longTermWaterFillLevel`. -/
theorem longTermWaterFillLevel_def {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (T : ℕ) :
    longTermWaterFillLevel n B T = waterFillLevel n ((T : ℝ) * B) := by rfl

/-- Ideal cumulative water-filling allocation $\mathrm{WF}^{(T)}$ for budget $TB$
(`main.tex:363-365`). -/
noncomputable def longTermWaterFill {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (T : ℕ) : Fin f → ℝ :=
  continuousWaterFill n ((T : ℝ) * B)

/-- Definitional unfolding of `longTermWaterFill`. -/
theorem longTermWaterFill_def {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (T : ℕ) (j : Fin f) :
    longTermWaterFill n B T j = min (longTermWaterFillLevel n B T) (n j) :=
  continuousWaterFill_def n ((T : ℝ) * B) j

/-- Feasibility of `longTermWaterFill` when $0 \le n_j$, $0 \le B$, and $TB \le \sum_j n_j$. -/
theorem isContinuousAllocationFeasible_longTermWaterFill {f : ℕ} {n : Fin f → ℝ} {B : ℝ} {T : ℕ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB : 0 ≤ B) (hTB : (T : ℝ) * B ≤ ∑ j : Fin f, n j) :
    IsContinuousAllocationFeasible n ((T : ℝ) * B) (longTermWaterFill n B T) :=
  isContinuousAllocationFeasible_continuousWaterFill hn (mul_nonneg (Nat.cast_nonneg T) hB) hTB

/-- **Eq. (22)**: remaining capacity $r_j(t) = n_j - \sum_{\tau < t} n_j'^{(\tau)}$ at round $t$
(`main.tex:370-372`). -/
def remainingCapacity {f : ℕ} (n : Fin f → ℝ) (alloc : ℕ → Fin f → ℝ)
    (t : ℕ) (j : Fin f) : ℝ := n j - ∑ τ ∈ Finset.range t, alloc τ j

/-- Definitional unfolding of `remainingCapacity`. -/
theorem remainingCapacity_def {f : ℕ} (n : Fin f → ℝ) (alloc : ℕ → Fin f → ℝ) (t : ℕ)
    (j : Fin f) : remainingCapacity n alloc t j = n j - ∑ τ ∈ Finset.range t, alloc τ j := by rfl

/-- At round `0`, `remainingCapacity` equals the initial capacities `n`. -/
@[simp, grind =]
theorem remainingCapacity_zero {f : ℕ} (n : Fin f → ℝ) (alloc : ℕ → Fin f → ℝ) (j : Fin f) :
    remainingCapacity n alloc 0 j = n j := by simp [remainingCapacity]

/-- One-step recurrence for `remainingCapacity`. -/
theorem remainingCapacity_succ {f : ℕ} (n : Fin f → ℝ) (alloc : ℕ → Fin f → ℝ) (t : ℕ)
    (j : Fin f) : remainingCapacity n alloc (t + 1) j = remainingCapacity n alloc t j - alloc t j :=
  by rw [remainingCapacity_def, Finset.sum_range_succ, ← sub_sub, ← remainingCapacity_def]

/-- Two-step truncated water-filling additivity against remaining capacity ($\delta_2 \ge 0$). -/
theorem waterFillAtLevel_add_remaining {c θ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) :
    min θ₁ c + min δ₂ (c - min θ₁ c) = min (θ₁ + δ₂) c := by
  rcases le_total θ₁ c with h | h
  · rw [min_eq_left h]
    rcases le_total (θ₁ + δ₂) c with h2 | h2
    · rw [min_eq_left (by linarith), min_eq_left h2]
    · rw [min_eq_right (by linarith), min_eq_right h2]; ring
  · rw [min_eq_right h, sub_self, min_eq_right hδ₂, add_zero, min_eq_right (by linarith)]

/-- Bounded-horizon short-term water-filling consistency over rounds `τ < t`. -/
theorem shortTerm_cumulative_eq_waterFillAtLevel_lt {f : ℕ} {n : Fin f → ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (θ : ℕ → ℝ) (alloc : ℕ → Fin f → ℝ) (t : ℕ)
    (hθ : ∀ τ < t, 0 ≤ θ τ)
    (hStep : ∀ τ < t, ∀ j : Fin f, alloc τ j = min (θ τ) (remainingCapacity n alloc τ j))
    {k : ℕ} (hk : k ≤ t) (j : Fin f) :
    (∑ τ ∈ Finset.range k, alloc τ j) = min (∑ τ ∈ Finset.range k, θ τ) (n j) := by
  induction k with
  | zero => simp [min_eq_left (hn j)]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hStep k (by omega) j, remainingCapacity_def,
      ih (by omega)]
    exact waterFillAtLevel_add_remaining (hθ k (by omega))

/-- **Multi-Round Short-Term Water-Filling Consistency (`main.tex:367-373`)**:
cumulative short-term allocation equals single-shot truncated water-filling at
$\sum_{\tau < t} \theta_\tau$. -/
theorem shortTerm_cumulative_eq_waterFillAtLevel {f : ℕ} {n : Fin f → ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (θ : ℕ → ℝ) (hθ : ∀ τ : ℕ, 0 ≤ θ τ) (alloc : ℕ → Fin f → ℝ)
    (hStep : ∀ (τ : ℕ) (j : Fin f), alloc τ j = min (θ τ) (remainingCapacity n alloc τ j))
    (t : ℕ) (j : Fin f) :
    (∑ τ ∈ Finset.range t, alloc τ j) = min (∑ τ ∈ Finset.range t, θ τ) (n j) :=
  shortTerm_cumulative_eq_waterFillAtLevel_lt hn θ alloc t (fun _ _ ↦ hθ _)
    (fun τ _ ↦ hStep τ) le_rfl j

/-- Bounded-horizon cumulative budget identity for `shortTerm_cumulative_eq_waterFillAtLevel_lt`. -/
theorem shortTerm_cumulative_sum_eq_mul_budget_lt {f : ℕ} {n : Fin f → ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (θ : ℕ → ℝ) (alloc : ℕ → Fin f → ℝ) (B : ℝ) (t : ℕ)
    (hθ : ∀ τ < t, 0 ≤ θ τ)
    (hStep : ∀ τ < t, ∀ j : Fin f, alloc τ j = min (θ τ) (remainingCapacity n alloc τ j))
    (hBudget : ∀ τ < t, ∑ j : Fin f, alloc τ j = B) :
    ∑ j : Fin f, min (∑ τ ∈ Finset.range t, θ τ) (n j) = (t : ℝ) * B := by
  have hL : ∑ j : Fin f, min (∑ τ ∈ Finset.range t, θ τ) (n j) =
      ∑ j : Fin f, ∑ τ ∈ Finset.range t, alloc τ j := Finset.sum_congr rfl fun j _ ↦
    (shortTerm_cumulative_eq_waterFillAtLevel_lt hn θ alloc t hθ hStep le_rfl j).symm
  rw [hL, Finset.sum_comm, Finset.sum_congr rfl fun τ hτ ↦ hBudget τ (Finset.mem_range.mp hτ)]
  simp

/-- Cumulative budget identity when every round uses budget $B$. -/
theorem shortTerm_cumulative_sum_eq_mul_budget {f : ℕ} {n : Fin f → ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (θ : ℕ → ℝ) (hθ : ∀ τ : ℕ, 0 ≤ θ τ) (alloc : ℕ → Fin f → ℝ)
    (B : ℝ) (hStep : ∀ (τ : ℕ) (j : Fin f), alloc τ j = min (θ τ) (remainingCapacity n alloc τ j))
    (hBudget : ∀ τ : ℕ, ∑ j : Fin f, alloc τ j = B) (t : ℕ) :
    ∑ j : Fin f, min (∑ τ ∈ Finset.range t, θ τ) (n j) = (t : ℝ) * B :=
  shortTerm_cumulative_sum_eq_mul_budget_lt hn θ alloc B t (fun _ _ ↦ hθ _)
    (fun τ _ ↦ hStep τ) (fun _ _ ↦ hBudget _)

/-- Recursive remaining capacity $r_j(t)$ under short-term iterative water-filling
(`main.tex:367-373`, Eq. 22). -/
noncomputable def shortTermRemaining {f : ℕ} (n : Fin f → ℝ) (B : ℝ) : ℕ → Fin f → ℝ
  | 0 => n
  | t + 1 => fun j ↦
      shortTermRemaining n B t j - continuousWaterFill (shortTermRemaining n B t) B j

/-- At round `0`, `shortTermRemaining n B 0 j = n j`. -/
@[simp, grind =]
theorem shortTermRemaining_zero {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (j : Fin f) :
    shortTermRemaining n B 0 j = n j := by rfl

/-- One-step recurrence for `shortTermRemaining`. -/
theorem shortTermRemaining_succ {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (t : ℕ) (j : Fin f) :
    shortTermRemaining n B (t + 1) j =
      shortTermRemaining n B t j - continuousWaterFill (shortTermRemaining n B t) B j := by rfl

/-- Short-term continuous water-filling allocation in round `t` (`main.tex:369-373`). -/
noncomputable def shortTermWaterFill {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (t : ℕ) : Fin f → ℝ :=
  continuousWaterFill (shortTermRemaining n B t) B

/-- Short-term water level $\theta_t$ in round `t` (`main.tex:373`). -/
noncomputable def shortTermWaterLevel {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (t : ℕ) : ℝ :=
  waterFillLevel (shortTermRemaining n B t) B

/-- Definitional unfolding of `shortTermWaterLevel`. -/
theorem shortTermWaterLevel_def {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (t : ℕ) :
    shortTermWaterLevel n B t = waterFillLevel (shortTermRemaining n B t) B := by rfl

/-- Definitional unfolding of `shortTermWaterFill`. -/
theorem shortTermWaterFill_def {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (t : ℕ) :
    shortTermWaterFill n B t = continuousWaterFill (shortTermRemaining n B t) B := by rfl

/-- Coordinatewise unfolding of `shortTermWaterFill`. -/
@[simp, grind =]
theorem shortTermWaterFill_apply {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (t : ℕ) (j : Fin f) :
    shortTermWaterFill n B t j =
      min (shortTermWaterLevel n B t) (shortTermRemaining n B t j) :=
  continuousWaterFill_def (shortTermRemaining n B t) B j

/-- `shortTermRemaining n B t` equals `remainingCapacity n (shortTermWaterFill n B) t`. -/
theorem shortTermRemaining_eq_remainingCapacity {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (t : ℕ)
    (j : Fin f) :
    shortTermRemaining n B t j = remainingCapacity n (shortTermWaterFill n B) t j := by
  induction t with
  | zero => simp
  | succ t ih => rw [shortTermRemaining_succ, ← shortTermWaterFill_def, ih, remainingCapacity_succ]

/-- For $0 \le n_j$, $0 \le B$, and $tB \le \sum_j n_j$, `shortTermRemaining n B τ` is
nonnegative and sums to $\sum_j n_j - \tau B$ for all $\tau \le t$. -/
theorem shortTermRemaining_nonneg_and_sum {f : ℕ} {n : Fin f → ℝ} {B : ℝ} {t : ℕ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB : 0 ≤ B)
    (hTB : (t : ℝ) * B ≤ ∑ j : Fin f, n j) {τ : ℕ} (hτ : τ ≤ t) :
    (∀ j : Fin f, 0 ≤ shortTermRemaining n B τ j) ∧
      ∑ j : Fin f, shortTermRemaining n B τ j = ∑ j : Fin f, n j - (τ : ℝ) * B := by
  induction τ with
  | zero => simp [hn]
  | succ τ ih =>
    rcases ih (by omega) with ⟨hnn, hsum⟩
    have hτ1 : ((τ + 1 : ℕ) : ℝ) * B ≤ (t : ℝ) * B :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hτ) hB
    have hFeas := (isContinuousAllocationFeasible_iff _ _ _).mp
      (isContinuousAllocationFeasible_continuousWaterFill hnn hB
        (by rw [hsum]; push_cast at hτ1; linarith))
    exact ⟨fun j ↦ by rw [shortTermRemaining_succ]; linarith [(hFeas.2 j).2],
      by simp_rw [shortTermRemaining_succ, Finset.sum_sub_distrib, hFeas.1, hsum]; push_cast; ring⟩

/-- Each short-term water-filling round `τ < t` is capacity- and budget-feasible
(`main.tex:369-373`). -/
theorem isContinuousAllocationFeasible_shortTermWaterFill {f : ℕ} {n : Fin f → ℝ} {B : ℝ}
    {t : ℕ} (hn : ∀ j : Fin f, 0 ≤ n j) (hB : 0 ≤ B)
    (hTB : (t : ℝ) * B ≤ ∑ j : Fin f, n j) {τ : ℕ} (hτ : τ < t) :
    IsContinuousAllocationFeasible (shortTermRemaining n B τ) B (shortTermWaterFill n B τ) := by
  rcases shortTermRemaining_nonneg_and_sum hn hB hTB hτ.le with ⟨hnn, hsum⟩
  have hτ1 : ((τ + 1 : ℕ) : ℝ) * B ≤ (t : ℝ) * B :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hτ) hB
  exact isContinuousAllocationFeasible_continuousWaterFill hnn hB
    (by rw [hsum]; push_cast at hτ1; linarith)

/-- **Equivalence of cumulative short-term and long-term continuous water-filling
(`main.tex:363-373`)**: for $0 \le n_j$, $0 \le B$, and $tB \le \sum_j n_j$,
$\sum_{\tau < t} \mathrm{shortTermWaterFill}\,n\,B\,\tau\,j =
\mathrm{longTermWaterFill}\,n\,B\,t\,j$. -/
theorem shortTerm_cumulative_eq_longTermWaterFill {f : ℕ} {n : Fin f → ℝ} {B : ℝ} {t : ℕ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB : 0 ≤ B)
    (hTB : (t : ℝ) * B ≤ ∑ j : Fin f, n j) (j : Fin f) :
    ∑ τ ∈ Finset.range t, shortTermWaterFill n B τ j = longTermWaterFill n B t j := by
  have hθ : ∀ τ < t, 0 ≤ shortTermWaterLevel n B τ := fun _ _ ↦ waterFillLevel_nonneg _ B
  have hStep : ∀ τ < t, ∀ i : Fin f, shortTermWaterFill n B τ i =
      min (shortTermWaterLevel n B τ) (remainingCapacity n (shortTermWaterFill n B) τ i) :=
    fun τ _ i ↦ by rw [shortTermWaterFill_apply, ← shortTermRemaining_eq_remainingCapacity]
  have hSum := shortTerm_cumulative_sum_eq_mul_budget_lt hn (shortTermWaterLevel n B)
    (shortTermWaterFill n B) B t hθ hStep
    (fun τ hτ ↦ ((isContinuousAllocationFeasible_iff _ _ _).mp
      (isContinuousAllocationFeasible_shortTermWaterFill hn hB hTB hτ)).1)
  rw [shortTerm_cumulative_eq_waterFillAtLevel_lt hn _ _ t hθ hStep le_rfl j]
  exact continuousWaterFill_eq_of_sum_eq
    (Finset.sum_nonneg fun τ hτ ↦ hθ τ (Finset.mem_range.mp hτ)) hn hSum j

end MultiRoundWaterFilling

section CandidateMessageSelection

/-- Candidate message validity: $\sum_j A_j = B$ and $0 \le A_j \le n_j$ (`main.tex:377`). -/
def IsValidCandidate {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (A : Fin f → ℝ) : Prop :=
  IsContinuousAllocationFeasible n B A

/-- Definitional unfolding of `IsValidCandidate`. -/
theorem isValidCandidate_iff {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (A : Fin f → ℝ) :
    IsValidCandidate n B A ↔ (∑ j : Fin f, A j = B) ∧ ∀ j : Fin f, 0 ≤ A j ∧ A j ≤ n j := by
  rw [IsValidCandidate, isContinuousAllocationFeasible_iff]

/-- Cumulative allocation $\sum_{m \in \mathcal{S}} \mathcal{A}^{(m)}$ of subset $\mathcal{S}$
(`main.tex:382`). -/
def subsetCumulativeAlloc {f M : ℕ} (pool : Fin M → Fin f → ℝ) (S : Finset (Fin M))
    (j : Fin f) : ℝ := ∑ m ∈ S, pool m j

/-- Definitional unfolding of `subsetCumulativeAlloc`. -/
theorem subsetCumulativeAlloc_def {f M : ℕ} (pool : Fin M → Fin f → ℝ) (S : Finset (Fin M))
    (j : Fin f) : subsetCumulativeAlloc pool S j = ∑ m ∈ S, pool m j := by rfl

/-- Feasibility of a $T'$-subset $\mathcal{S} \subseteq \mathcal{M}$ respecting capacities $n$
(`main.tex:382-386`). -/
def IsFeasibleCandidateSubset {f M : ℕ} (n : Fin f → ℝ) (pool : Fin M → Fin f → ℝ)
    (T' : ℕ) (S : Finset (Fin M)) : Prop :=
  S.card = T' ∧ ∀ j : Fin f, 0 ≤ subsetCumulativeAlloc pool S j ∧
    subsetCumulativeAlloc pool S j ≤ n j

/-- Definitional unfolding of `IsFeasibleCandidateSubset`. -/
theorem isFeasibleCandidateSubset_iff {f M : ℕ} (n : Fin f → ℝ) (pool : Fin M → Fin f → ℝ)
    (T' : ℕ) (S : Finset (Fin M)) :
    IsFeasibleCandidateSubset n pool T' S ↔ S.card = T' ∧
      ∀ j : Fin f, 0 ≤ subsetCumulativeAlloc pool S j ∧ subsetCumulativeAlloc pool S j ≤ n j :=
  Iff.rfl

/-- $\ell_\infty$ deviation $\max_{j=1,\dots,f} |x_j - y_j|$ (Eqs. 20, 24, 25). -/
def linfDeviation {f : ℕ} [NeZero f] (x y : Fin f → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin f ↦ |x j - y j|)

/-- Definitional unfolding of `linfDeviation`. -/
theorem linfDeviation_def {f : ℕ} [NeZero f] (x y : Fin f → ℝ) :
    linfDeviation x y = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin f ↦ |x j - y j|) :=
  by rfl

/-- Each coordinate deviation is bounded above by `linfDeviation`. -/
theorem coord_le_linfDeviation {f : ℕ} [NeZero f] (x y : Fin f → ℝ) (j : Fin f) :
    |x j - y j| ≤ linfDeviation x y :=
  Finset.le_sup' (fun i : Fin f ↦ |x i - y i|) (Finset.mem_univ j)

/-- Characterization of `linfDeviation x y ≤ c` as coordinatewise bounds `|x j - y j| ≤ c`. -/
theorem linfDeviation_le_iff {f : ℕ} [NeZero f] (x y : Fin f → ℝ) (c : ℝ) :
    linfDeviation x y ≤ c ↔ ∀ j : Fin f, |x j - y j| ≤ c := by
  rw [linfDeviation_def, Finset.sup'_le_iff]; simp

/-- **Eq. (23) (Approximate Long-Term Optimization subset selection, `main.tex:381-386`)**:
`S` is feasible of cardinality `T'` and minimizes
`linfDeviation (subsetCumulativeAlloc pool S) (longTermWaterFill n B T')`. -/
def IsLongTermOptimalSubset {f M : ℕ} [NeZero f] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) (T' : ℕ) (S : Finset (Fin M)) : Prop :=
  IsFeasibleCandidateSubset n pool T' S ∧
    ∀ S' : Finset (Fin M), IsFeasibleCandidateSubset n pool T' S' →
      linfDeviation (subsetCumulativeAlloc pool S) (longTermWaterFill n B T') ≤
        linfDeviation (subsetCumulativeAlloc pool S') (longTermWaterFill n B T')

/-- Definitional unfolding of `IsLongTermOptimalSubset`. -/
theorem isLongTermOptimalSubset_iff {f M : ℕ} [NeZero f] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) (T' : ℕ) (S : Finset (Fin M)) :
    IsLongTermOptimalSubset n B pool T' S ↔ IsFeasibleCandidateSubset n pool T' S ∧
      ∀ S' : Finset (Fin M), IsFeasibleCandidateSubset n pool T' S' →
        linfDeviation (subsetCumulativeAlloc pool S) (longTermWaterFill n B T') ≤
          linfDeviation (subsetCumulativeAlloc pool S') (longTermWaterFill n B T') := Iff.rfl

/-- Existence of an optimal long-term subset $\mathcal{S}^*$ whenever a feasible $T'$-subset
exists (`main.tex:381-386`). -/
theorem exists_isLongTermOptimalSubset {f M : ℕ} [NeZero f] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) (T' : ℕ)
    (hFeas : ∃ S₀ : Finset (Fin M), IsFeasibleCandidateSubset n pool T' S₀) :
    ∃ S : Finset (Fin M), IsLongTermOptimalSubset n B pool T' S := by
  classical
  rcases hFeas with ⟨S₀, hS₀⟩
  rcases Finset.exists_min_image
    (Finset.univ.filter fun S : Finset (Fin M) ↦ IsFeasibleCandidateSubset n pool T' S)
    (fun S ↦ linfDeviation (subsetCumulativeAlloc pool S) (longTermWaterFill n B T'))
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀⟩⟩ with ⟨SStar, hMem, hMin⟩
  exact ⟨SStar, (Finset.mem_filter.mp hMem).2,
    fun S' hS' ↦ hMin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'⟩)⟩

/-- Cumulative allocation $\mathbf{N}^{(t)} = \sum_{\tau < t} \mathcal{A}^{(\sigma(\tau))}$
(`main.tex:388-389`). -/
def scheduleCumulativeAlloc {f M : ℕ} (pool : Fin M → Fin f → ℝ) (σ : ℕ → Fin M) (t : ℕ)
    (j : Fin f) : ℝ := ∑ τ ∈ Finset.range t, pool (σ τ) j

/-- Definitional unfolding of `scheduleCumulativeAlloc`. -/
theorem scheduleCumulativeAlloc_def {f M : ℕ} (pool : Fin M → Fin f → ℝ) (σ : ℕ → Fin M)
    (t : ℕ) (j : Fin f) : scheduleCumulativeAlloc pool σ t j = ∑ τ ∈ Finset.range t, pool (σ τ) j :=
  by rfl

/-- One-step recurrence for `scheduleCumulativeAlloc`. -/
theorem scheduleCumulativeAlloc_succ {f M : ℕ} (pool : Fin M → Fin f → ℝ) (σ : ℕ → Fin M)
    (t : ℕ) (j : Fin f) :
    scheduleCumulativeAlloc pool σ (t + 1) j = scheduleCumulativeAlloc pool σ t j + pool (σ t) j :=
  by rw [scheduleCumulativeAlloc_def, Finset.sum_range_succ, ← scheduleCumulativeAlloc_def]

/-- **Section VII.b (Greedy Short-Term Step at Round $t+1$, `main.tex:388-389`)**:
$\sigma(t)$ is unused before $t$, preserves capacities $n$, and minimizes
$\|\mathbf{N}^{(t)} + \mathcal{A}^{(m)} - \mathrm{WF}^{(t+1)}\|_\infty$ over available feasible
candidates $m$. -/
def IsGreedyShortTermStep {f M : ℕ} [NeZero f] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) (σ : ℕ → Fin M) (t : ℕ) : Prop :=
  σ t ∉ (Finset.range t).image σ ∧
    (∀ j : Fin f, scheduleCumulativeAlloc pool σ (t + 1) j ≤ n j) ∧
    ∀ m : Fin M, m ∉ (Finset.range t).image σ →
      (∀ j : Fin f, scheduleCumulativeAlloc pool σ t j + pool m j ≤ n j) →
      linfDeviation (scheduleCumulativeAlloc pool σ (t + 1)) (longTermWaterFill n B (t + 1)) ≤
        linfDeviation (fun j ↦ scheduleCumulativeAlloc pool σ t j + pool m j)
          (longTermWaterFill n B (t + 1))

/-- Definitional unfolding of `IsGreedyShortTermStep`. -/
theorem isGreedyShortTermStep_iff {f M : ℕ} [NeZero f] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) (σ : ℕ → Fin M) (t : ℕ) :
    IsGreedyShortTermStep n B pool σ t ↔ σ t ∉ (Finset.range t).image σ ∧
      (∀ j : Fin f, scheduleCumulativeAlloc pool σ (t + 1) j ≤ n j) ∧
      ∀ m : Fin M, m ∉ (Finset.range t).image σ →
        (∀ j : Fin f, scheduleCumulativeAlloc pool σ t j + pool m j ≤ n j) →
        linfDeviation (scheduleCumulativeAlloc pool σ (t + 1)) (longTermWaterFill n B (t + 1)) ≤
          linfDeviation (fun j ↦ scheduleCumulativeAlloc pool σ t j + pool m j)
            (longTermWaterFill n B (t + 1)) := Iff.rfl

private lemma isGreedyShortTermStep_congr {f M : ℕ} [NeZero f] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) {σ₁ σ₂ : ℕ → Fin M} {t : ℕ} (hEq : ∀ τ ≤ t, σ₁ τ = σ₂ τ) :
    IsGreedyShortTermStep n B pool σ₁ t ↔ IsGreedyShortTermStep n B pool σ₂ t := by
  have hImg : (Finset.range t).image σ₁ = (Finset.range t).image σ₂ :=
    Finset.image_congr fun τ hτ ↦ hEq τ (Finset.mem_range.mp hτ).le
  have hT : scheduleCumulativeAlloc pool σ₁ t = scheduleCumulativeAlloc pool σ₂ t :=
    funext fun _ ↦ Finset.sum_congr rfl fun τ hτ ↦ by rw [hEq τ (Finset.mem_range.mp hτ).le]
  have hS : scheduleCumulativeAlloc pool σ₁ (t + 1) = scheduleCumulativeAlloc pool σ₂ (t + 1) :=
    funext fun _ ↦ Finset.sum_congr rfl fun τ hτ ↦
      by rw [hEq τ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ))]
  simp only [isGreedyShortTermStep_iff, hEq t le_rfl, hImg, hT, hS]

/-- Given `σ₀` and `t`, if some unused `m₀` preserves capacities, updating `σ₀` at `t` with a
minimizing available candidate yields `IsGreedyShortTermStep` (`main.tex:388-389`). -/
theorem exists_isGreedyShortTermStep {f M : ℕ} [NeZero f] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) (σ₀ : ℕ → Fin M) (t : ℕ)
    (hFeas : ∃ m₀ : Fin M, m₀ ∉ (Finset.range t).image σ₀ ∧
      ∀ j : Fin f, scheduleCumulativeAlloc pool σ₀ t j + pool m₀ j ≤ n j) :
    ∃ mStar : Fin M, IsGreedyShortTermStep n B pool (Function.update σ₀ t mStar) t := by
  classical
  rcases hFeas with ⟨m₀, hm₀⟩
  rcases Finset.exists_min_image
    (Finset.univ.filter fun m : Fin M ↦ m ∉ (Finset.range t).image σ₀ ∧
      ∀ j : Fin f, scheduleCumulativeAlloc pool σ₀ t j + pool m j ≤ n j)
    (fun m ↦ linfDeviation
      (fun j ↦ scheduleCumulativeAlloc pool σ₀ t j + pool m j) (longTermWaterFill n B (t + 1)))
    ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩ with ⟨mStar, hmMem, hmMin⟩
  have hmAv := (Finset.mem_filter.mp hmMem).2
  have hImg : (Finset.range t).image (Function.update σ₀ t mStar) = (Finset.range t).image σ₀ :=
    Finset.image_congr fun τ hτ ↦ Function.update_of_ne (Finset.mem_range.mp hτ).ne _ σ₀
  have hT : scheduleCumulativeAlloc pool (Function.update σ₀ t mStar) t =
      scheduleCumulativeAlloc pool σ₀ t := funext fun _ ↦
    Finset.sum_congr rfl fun τ hτ ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hτ).ne]
  have hS : scheduleCumulativeAlloc pool (Function.update σ₀ t mStar) (t + 1) =
      fun j ↦ scheduleCumulativeAlloc pool σ₀ t j + pool mStar j :=
    funext fun j ↦ by rw [scheduleCumulativeAlloc_succ, hT, Function.update_self]
  refine ⟨mStar, by simpa [hImg] using hmAv.1, fun j ↦ by rw [hS]; exact hmAv.2 j,
    fun m hmAvail hmCap ↦ ?_⟩
  rw [hImg] at hmAvail; rw [hT] at hmCap ⊢; rw [hS]
  exact hmMin m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmAvail, hmCap⟩)

/-- **Existence of a greedy short-term schedule (`main.tex:388-389`)**:
whenever every round `t < T'` and capacity-feasible prefix admits an unused feasible candidate,
there exists `σ` satisfying `IsGreedyShortTermStep n B pool σ t` for all `t < T'`. -/
theorem exists_greedySchedule {f M : ℕ} [NeZero f] [NeZero M] (n : Fin f → ℝ) (B : ℝ)
    (pool : Fin M → Fin f → ℝ) (T' : ℕ) (hn : ∀ j : Fin f, 0 ≤ n j)
    (hStep : ∀ (t : ℕ), t < T' → ∀ (σ₀ : ℕ → Fin M),
      (∀ j : Fin f, scheduleCumulativeAlloc pool σ₀ t j ≤ n j) →
      ∃ m₀ : Fin M, m₀ ∉ (Finset.range t).image σ₀ ∧
        ∀ j : Fin f, scheduleCumulativeAlloc pool σ₀ t j + pool m₀ j ≤ n j) :
    ∃ σ : ℕ → Fin M, ∀ t < T', IsGreedyShortTermStep n B pool σ t := by
  have hInd : ∀ k ≤ T', ∃ σ : ℕ → Fin M, (∀ t < k, IsGreedyShortTermStep n B pool σ t) ∧
      (∀ j : Fin f, scheduleCumulativeAlloc pool σ k j ≤ n j) := by
    intro k hk; induction k with
    | zero => exact ⟨fun _ ↦ ⟨0, NeZero.pos M⟩, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim,
        fun j ↦ by simpa [scheduleCumulativeAlloc_def] using hn j⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨σ₀, hG₀, hCap₀⟩
      rcases exists_isGreedyShortTermStep n B pool σ₀ k (hStep k hk σ₀ hCap₀) with ⟨mStar, hmStar⟩
      refine ⟨Function.update σ₀ k mStar, fun t ht ↦ ?_, hmStar.2.1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact (isGreedyShortTermStep_congr n B pool fun τ hτ ↦
          Function.update_of_ne (by omega) _ σ₀).mpr (hG₀ t hlt)
      · exact hmStar
  exact (hInd T' le_rfl).imp fun _ h ↦ h.1

end CandidateMessageSelection

section ConvergenceAnalysis

/-- **Characterization of componentwise rounding by strict $\ell_\infty < 1$ deviation**:
`IsRoundedAllocation x B N ↔ (∑ j, N j = B) ∧ linfDeviation (fun j ↦ (N j : ℝ)) x < 1`. -/
theorem isRoundedAllocation_iff_linfDeviation_lt_one {f : ℕ} [NeZero f]
    (x : Fin f → ℝ) (B : ℤ) (N : Fin f → ℤ) :
    IsRoundedAllocation x B N ↔
      (∑ j : Fin f, N j = B) ∧ linfDeviation (fun j ↦ (N j : ℝ)) x < 1 := by
  rw [isRoundedAllocation_iff, linfDeviation_def, Finset.sup'_lt_iff]
  refine and_congr_right fun _ ↦ ?_; simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun j ↦ ⟨fun ⟨hfl, hcl⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [abs_lt]; exact ⟨by linarith [Int.sub_one_lt_floor (x j), (Int.cast_le (R := ℝ)).mpr hfl],
      by linarith [Int.ceil_lt_add_one (x j), (Int.cast_le (R := ℝ)).mpr hcl]⟩
  · rw [abs_lt] at hlt
    have h1 := Int.floor_lt.mpr (show x j < ((N j + 1 : ℤ) : ℝ) by push_cast; linarith)
    have h2 := Int.lt_ceil.mpr (show ((N j - 1 : ℤ) : ℝ) < x j by push_cast; linarith)
    exact ⟨by omega, by omega⟩

private lemma floor_min_intCast (θ : ℝ) (m : ℤ) : ⌊min θ (m : ℝ)⌋ = min ⌊θ⌋ m := by
  rcases le_total θ (m : ℝ) with h | h
  · rw [min_eq_left h, min_eq_left (by simpa using Int.floor_mono h)]
  · rw [min_eq_right h, Int.floor_intCast, min_eq_right (by simpa using Int.floor_mono h)]

private lemma exists_int_between_sum :
    ∀ (f : ℕ) (low high : Fin f → ℤ) (B : ℤ), (∀ j : Fin f, low j ≤ high j) →
      ∑ j : Fin f, low j ≤ B → B ≤ ∑ j : Fin f, high j →
      ∃ nInt : Fin f → ℤ, (∑ j : Fin f, nInt j = B) ∧
        ∀ j : Fin f, low j ≤ nInt j ∧ nInt j ≤ high j
  | 0, _, _, B, _, hLow, hHigh => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hLow hHigh
    exact ⟨Fin.elim0, by simp [le_antisymm hHigh hLow], fun j ↦ Fin.elim0 j⟩
  | f + 1, low, high, B, hle, hLow, hHigh => by
    rw [Fin.sum_univ_castSucc] at hLow hHigh
    let S_lo := ∑ j : Fin f, low j.castSucc
    let xLast : ℤ := min (high (Fin.last f)) (B - S_lo)
    have hSumLe : S_lo ≤ ∑ j : Fin f, high j.castSucc :=
      Finset.sum_le_sum fun j _ ↦ hle j.castSucc
    have hB'_high : B - xLast ≤ ∑ j : Fin f, high j.castSucc := by
      rcases min_cases (high (Fin.last f)) (B - S_lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp [xLast] <;>
        linarith
    have hB'_low : S_lo ≤ B - xLast := by linarith [min_le_right (high (Fin.last f)) (B - S_lo)]
    rcases exists_int_between_sum f (fun j ↦ low j.castSucc) (fun j ↦ high j.castSucc)
      (B - xLast) (fun j ↦ hle j.castSucc) hB'_low hB'_high with ⟨nInt', hSum', hBounds'⟩
    refine ⟨Fin.snoc nInt' xLast, ?_, Fin.lastCases ?_ fun i ↦ ?_⟩
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; linarith
    · simpa only [Fin.snoc_last] using ⟨le_min (hle (Fin.last f)) (by linarith), min_le_left _ _⟩
    · simpa only [Fin.snoc_castSucc] using hBounds' i

/-- **Existence of a rounding-preserving feasible integer increment (`main.tex:397-405`)**:
any capacity-feasible rounding `N` of `longTermWaterFill n B t` can be extended by a feasible
integer round allocation `A` so `N + A` respects capacities and rounds
`longTermWaterFill n B (t + 1)`. -/
theorem exists_roundedWaterFill_increment {f : ℕ} (n : Fin f → ℕ) (B t : ℕ)
    (hTB : (t + 1) * B ≤ ∑ j : Fin f, n j) (N : Fin f → ℕ)
    (hSumN : ∑ j : Fin f, N j = t * B) (hCapN : ∀ j : Fin f, N j ≤ n j)
    (hRound : IsRoundedAllocation (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) t)
      (t * B : ℤ) (fun j ↦ (N j : ℤ))) :
    ∃ A : Fin f → ℕ,
      IsIntegerAllocationFeasible n B A ∧ (∀ j : Fin f, N j + A j ≤ n j) ∧
      IsRoundedAllocation (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) (t + 1))
        ((t + 1) * B : ℤ) (fun j ↦ ((N j + A j : ℕ) : ℤ)) := by
  let nR : Fin f → ℝ := fun j ↦ (n j : ℝ)
  have hn_nn : ∀ j : Fin f, 0 ≤ nR j := fun j ↦ Nat.cast_nonneg _
  have htB_le : (t : ℝ) * (B : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (B : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ t)) (Nat.cast_nonneg B)
  have hsB_le : ((t + 1 : ℕ) : ℝ) * B ≤ ∑ j, nR j := by dsimp only [nR]; exact_mod_cast hTB
  have hθ_mono := waterFillLevel_mono_budget hn_nn (by positivity) htB_le hsB_le
  have hFeasS := isContinuousAllocationFeasible_longTermWaterFill (T := t + 1) hn_nn
    (Nat.cast_nonneg B) hsB_le
  rw [isRoundedAllocation_iff] at hRound
  rw [isContinuousAllocationFeasible_iff] at hFeasS
  let low : Fin f → ℤ := fun j ↦ max (N j : ℤ) ⌊longTermWaterFill nR (B : ℝ) (t + 1) j⌋
  let high : Fin f → ℤ := fun j ↦ ⌈longTermWaterFill nR (B : ℝ) (t + 1) j⌉
  have hle : ∀ j : Fin f, low j ≤ high j := fun j ↦ max_le (le_trans (hRound.2 j).2
    (Int.ceil_mono (continuousWaterFill_mono_budget hn_nn (by positivity) htB_le hsB_le j)))
    (Int.floor_le_ceil _)
  have hSumR : ∑ j : Fin f, longTermWaterFill nR (B : ℝ) (t + 1) j = (((t + 1) * B : ℤ) : ℝ) := by
    rw [hFeasS.1]; push_cast; ring
  have hHigh : ((t + 1) * B : ℤ) ≤ ∑ j : Fin f, high j := by
    rw [← Int.cast_le (R := ℝ), Int.cast_sum]
    exact hSumR ▸ Finset.sum_le_sum fun j _ ↦ Int.le_ceil _
  have hLow : ∑ j : Fin f, low j ≤ ((t + 1) * B : ℤ) := by
    by_cases hAll : ∀ j : Fin f, (N j : ℤ) ≤ ⌊longTermWaterFill nR (B : ℝ) (t + 1) j⌋
    · rw [← Int.cast_le (R := ℝ), Int.cast_sum]
      exact (Finset.sum_le_sum fun j _ ↦ by
        dsimp only [low]; rw [max_eq_right (hAll j)]; exact Int.floor_le _).trans_eq hSumR
    · push Not at hAll; rcases hAll with ⟨j₀, hj₀⟩
      have hθs_lt : longTermWaterFillLevel nR (B : ℝ) (t + 1) < nR j₀ := by_contra fun hNot ↦ by
        have hFl : ⌊longTermWaterFill nR (B : ℝ) (t + 1) j₀⌋ = (n j₀ : ℤ) := by
          rw [longTermWaterFill_def, min_eq_right (not_lt.mp hNot)]; exact Int.floor_natCast (n j₀)
        have := Int.ofNat_le.mpr (hCapN j₀); omega
      have hFl_eq : ⌊longTermWaterFillLevel nR (B : ℝ) (t + 1)⌋ =
          ⌊longTermWaterFillLevel nR (B : ℝ) t⌋ := by
        have hWFs : longTermWaterFill nR (B : ℝ) (t + 1) j₀ =
            longTermWaterFillLevel nR (B : ℝ) (t + 1) := by
          rw [longTermWaterFill_def]; exact min_eq_left hθs_lt.le
        have hWFt : longTermWaterFill nR (B : ℝ) t j₀ =
            longTermWaterFillLevel nR (B : ℝ) t := by
          rw [longTermWaterFill_def]; exact min_eq_left (le_trans hθ_mono hθs_lt.le)
        have hFl_mono : ⌊longTermWaterFillLevel nR (B : ℝ) t⌋ ≤
            ⌊longTermWaterFillLevel nR (B : ℝ) (t + 1)⌋ := Int.floor_mono hθ_mono
        have hN_le_ceil : (N j₀ : ℤ) ≤ ⌈longTermWaterFillLevel nR (B : ℝ) t⌉ := by
          have hR := (hRound.2 j₀).2; dsimp only [nR] at hWFt; rwa [hWFt] at hR
        have := Int.ceil_le_floor_add_one (longTermWaterFillLevel nR (B : ℝ) t)
        have : ⌊longTermWaterFillLevel nR (B : ℝ) (t + 1)⌋ < (N j₀ : ℤ) := by
          dsimp only [nR] at hWFs; rwa [hWFs] at hj₀
        omega
      have hAllN : ∀ j : Fin f, ⌊longTermWaterFill nR (B : ℝ) (t + 1) j⌋ ≤ (N j : ℤ) := fun j ↦ by
        have hR := (hRound.2 j).1; dsimp only [nR] at hR ⊢; rw [longTermWaterFill_def] at hR ⊢
        rw [← Int.cast_natCast (n j), floor_min_intCast] at hR ⊢; rwa [hFl_eq]
      have hSumZ : ∑ j : Fin f, (N j : ℤ) = (t * B : ℤ) := by exact_mod_cast hSumN
      rw [Finset.sum_congr rfl fun j _ ↦ max_eq_left (hAllN j), hSumZ]
      exact_mod_cast Nat.mul_le_mul_right B (Nat.le_succ t)
  rcases exists_int_between_sum f low high ((t + 1) * B : ℤ) hle hLow hHigh with ⟨M, hSumM, hBM⟩
  let A : Fin f → ℕ := fun j ↦ (M j - (N j : ℤ)).toNat
  have hMA : ∀ j : Fin f, ((N j + A j : ℕ) : ℤ) = M j := fun j ↦ by
    have := Int.toNat_of_nonneg (sub_nonneg.mpr (le_trans (le_max_left _ _) (hBM j).1))
    push_cast; linarith
  have hCapAdd : ∀ j : Fin f, N j + A j ≤ n j := fun j ↦
    Int.ofNat_le.mp <| (hMA j).symm ▸
      le_trans (hBM j).2 (Int.ceil_le.mpr (by simpa [nR] using (hFeasS.2 j).2))
  have hSumA : ∑ j : Fin f, A j = B := Nat.cast_injective (R := ℤ) <| by
    have h1 := (Finset.sum_congr rfl fun j _ ↦ hMA j).trans hSumM
    have h2 : ∑ j : Fin f, (N j : ℤ) = (t * B : ℤ) := by exact_mod_cast hSumN
    simp_rw [Nat.cast_add, Finset.sum_add_distrib] at h1; rw [Nat.cast_sum]; linarith
  refine ⟨A, (isIntegerAllocationFeasible_iff _ _ _).mpr
      ⟨hSumA, fun j ↦ le_trans (Nat.le_add_left _ _) (hCapAdd j)⟩, hCapAdd,
    (isRoundedAllocation_iff _ _ _).mpr
      ⟨by rw [Finset.sum_congr rfl fun j _ ↦ hMA j, hSumM],
        fun j ↦ by
          rw [hMA j]
          exact ⟨le_trans (le_max_right _ _) (hBM j).1, (hBM j).2⟩⟩⟩

/-- Candidate pool validity: every `pool m` equals the real cast of an integer-feasible
single-round allocation (`main.tex:377`). -/
def IsIntegerPool {f M : ℕ} (n : Fin f → ℕ) (B : ℕ) (pool : Fin M → Fin f → ℝ) : Prop :=
  ∀ m : Fin M, ∃ A : Fin f → ℕ,
    (∀ j : Fin f, pool m j = (A j : ℝ)) ∧ IsIntegerAllocationFeasible n B A

/-- Definitional unfolding of `IsIntegerPool`. -/
theorem isIntegerPool_iff {f M : ℕ} (n : Fin f → ℕ) (B : ℕ) (pool : Fin M → Fin f → ℝ) :
    IsIntegerPool n B pool ↔ ∀ m : Fin M, ∃ A : Fin f → ℕ,
      (∀ j : Fin f, pool m j = (A j : ℝ)) ∧ IsIntegerAllocationFeasible n B A := Iff.rfl

/-- Pool completeness: every integer-feasible allocation `A` appears at least `T'` times in
`pool`. -/
noncomputable def IsCompleteIntegerPool {f M : ℕ} (n : Fin f → ℕ) (B T' : ℕ)
    (pool : Fin M → Fin f → ℝ) : Prop := by
  classical
  exact ∀ A : Fin f → ℕ, IsIntegerAllocationFeasible n B A →
    T' ≤ (Finset.univ.filter fun m : Fin M ↦ ∀ j : Fin f, pool m j = (A j : ℝ)).card

/-- Characterization of `IsCompleteIntegerPool` independent of decidability on `ℝ` equality. -/
theorem isCompleteIntegerPool_iff {f M : ℕ} (n : Fin f → ℕ) (B T' : ℕ)
    (pool : Fin M → Fin f → ℝ)
    [∀ (A : Fin f → ℕ) (m : Fin M), Decidable (∀ j : Fin f, pool m j = (A j : ℝ))] :
    IsCompleteIntegerPool n B T' pool ↔ ∀ A : Fin f → ℕ, IsIntegerAllocationFeasible n B A →
      T' ≤ (Finset.univ.filter fun m : Fin M ↦ ∀ j : Fin f, pool m j = (A j : ℝ)).card := by
  classical
  exact forall₂_congr fun A _ ↦ by rw [Finset.filter_congr_decidable]

/-- From `IsCompleteIntegerPool`, any feasible `A` has an unused copy `m ∉ used` if
`used.card < T'`. -/
theorem isCompleteIntegerPool_exists_mem {f M : ℕ} {n : Fin f → ℕ} {B T' : ℕ}
    {pool : Fin M → Fin f → ℝ} (hComp : IsCompleteIntegerPool n B T' pool)
    {A : Fin f → ℕ} (hA : IsIntegerAllocationFeasible n B A)
    (used : Finset (Fin M)) (hUsed : used.card < T') :
    ∃ m : Fin M, m ∉ used ∧ ∀ j : Fin f, pool m j = (A j : ℝ) := by
  classical
  have hNotSub : ¬ (Finset.univ.filter fun m : Fin M ↦ ∀ j : Fin f, pool m j = (A j : ℝ)) ⊆
      used := fun hSub ↦ (Nat.not_lt_of_ge (Finset.card_le_card hSub))
    (lt_of_lt_of_le hUsed (hComp A hA))
  rcases Finset.not_subset.mp hNotSub with ⟨m, hmS, hmNot⟩
  exact ⟨m, hmNot, (Finset.mem_filter.mp hmS).2⟩

/-- **Existence of complete integer candidate pools** for arbitrary `f`, `n`, `B`, `T'`. -/
theorem exists_completeIntegerPool (f : ℕ) (n : Fin f → ℕ) (B T' : ℕ) :
    ∃ (M : ℕ) (pool : Fin M → Fin f → ℝ),
      IsIntegerPool n B pool ∧ IsCompleteIntegerPool n B T' pool := by
  let Feas := {A : ∀ j : Fin f, Fin (n j + 1) // ∑ j : Fin f, (A j : ℕ) = B}
  let M : ℕ := Fintype.card (Feas × Fin T')
  let e : Fin M ≃ Feas × Fin T' := (Fintype.equivFin (Feas × Fin T')).symm
  let pool : Fin M → Fin f → ℝ := fun m j ↦ (((e m).1.1 j : ℕ) : ℝ)
  refine ⟨M, pool, fun m ↦ ⟨fun j ↦ ((e m).1.1 j : ℕ), fun _ ↦ rfl,
    (isIntegerAllocationFeasible_iff _ _ _).mpr
      ⟨(e m).1.2, fun j ↦ Nat.lt_succ_iff.mp ((e m).1.1 j).isLt⟩⟩, ?_⟩
  classical
  intro A hA
  rw [isIntegerAllocationFeasible_iff] at hA
  let fInj : Fin T' → Fin M := fun k ↦
    e.symm (⟨fun j ↦ ⟨A j, Nat.lt_succ_of_le (hA.2 j)⟩, hA.1⟩, k)
  have hInj : Function.Injective fInj := fun _ _ h ↦ (Prod.ext_iff.mp (e.symm.injective h)).2
  calc T' = (Finset.univ : Finset (Fin T')).card := (Finset.card_fin T').symm
    _ = (Finset.univ.image fInj).card := (Finset.card_image_of_injective _ hInj).symm
    _ ≤ _ := Finset.card_le_card fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by simp [pool, fInj]⟩

private lemma integerPool_schedule_decomp {f M : ℕ} {n : Fin f → ℕ} {B : ℕ}
    {pool : Fin M → Fin f → ℝ} (hInt : IsIntegerPool n B pool) (σ : ℕ → Fin M) (t : ℕ) :
    ∃ N : Fin f → ℕ, (∀ j : Fin f, scheduleCumulativeAlloc pool σ t j = (N j : ℝ)) ∧
      ∑ j : Fin f, N j = t * B := by
  classical
  let Aof : Fin M → Fin f → ℕ := fun m ↦ Classical.choose (hInt m)
  have hAof (m : Fin M) := Classical.choose_spec (hInt m)
  refine ⟨fun j ↦ ∑ τ ∈ Finset.range t, Aof (σ τ) j, fun j ↦ by
      simp only [scheduleCumulativeAlloc_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ (hAof (σ τ)).1 j,
    by rw [Finset.sum_comm, Finset.sum_congr rfl fun τ _ ↦
           ((isIntegerAllocationFeasible_iff _ _ _).mp (hAof (σ τ)).2).1,
         Finset.sum_const, Finset.card_range, smul_eq_mul]⟩

/-- **Existence of a greedy short-term schedule for a complete integer pool (`main.tex:388-389`)**:
when `[NeZero f]`, `[NeZero M]`, $T' B \le \sum_j n_j$, `IsIntegerPool n B pool`, and
`IsCompleteIntegerPool n B T' pool`, there exists `σ` satisfying `IsGreedyShortTermStep` for
`t < T'`. -/
theorem exists_greedySchedule_of_completeIntegerPool {f M : ℕ} [NeZero f] [NeZero M]
    (n : Fin f → ℕ) (B T' : ℕ) (hTB : T' * B ≤ ∑ j : Fin f, n j)
    (pool : Fin M → Fin f → ℝ) (hInt : IsIntegerPool n B pool)
    (hComp : IsCompleteIntegerPool n B T' pool) :
    ∃ σ : ℕ → Fin M, ∀ t < T', IsGreedyShortTermStep (fun j ↦ (n j : ℝ)) (B : ℝ) pool σ t := by
  refine exists_greedySchedule (fun j ↦ (n j : ℝ)) (B : ℝ) pool T'
    (fun j ↦ Nat.cast_nonneg (n j)) fun t ht σ₀ hCap ↦ ?_
  rcases integerPool_schedule_decomp hInt σ₀ t with ⟨N, hNEq, hNSum⟩
  have hNCap : ∀ j : Fin f, N j ≤ n j := fun j ↦ Nat.cast_le.mp (by rw [← hNEq j]; exact hCap j)
  let r : Fin f → ℕ := fun j ↦ n j - N j
  have hrSum : B ≤ ∑ j : Fin f, r j := by
    have hEqSum : ∑ j : Fin f, r j + ∑ j : Fin f, N j = ∑ j : Fin f, n j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hNCap j)
    have ht1 := Nat.mul_le_mul_right B ht; rw [Nat.succ_mul] at ht1; omega
  rcases exists_lemma1_waterFill_rounding r B hrSum with ⟨A, hA_feas, -, -, -⟩
  rw [isIntegerAllocationFeasible_iff] at hA_feas
  have hNA_cap : ∀ j : Fin f, N j + A j ≤ n j := fun j ↦ by
    have := hA_feas.2 j; have := hNCap j; dsimp only [r] at *; omega
  rcases isCompleteIntegerPool_exists_mem hComp
      ((isIntegerAllocationFeasible_iff _ _ _).mpr
        ⟨hA_feas.1, fun j ↦ le_trans (Nat.le_add_left _ _) (hNA_cap j)⟩)
      ((Finset.range t).image σ₀)
      (lt_of_le_of_lt Finset.card_image_le (by simpa [Finset.card_range] using ht)) with
    ⟨m₀, hm₀Avail, hm₀Eq⟩
  exact ⟨m₀, hm₀Avail, fun j ↦ by rw [hNEq j, hm₀Eq j]; exact_mod_cast hNA_cap j⟩

/-- Every integer $z \in \mathbb{Z}$ is at distance at least $1/2$ from $(2k + 1) / 2$. -/
theorem half_le_abs_int_sub_half_odd (z k : ℤ) :
    (1 / 2 : ℝ) ≤ |(z : ℝ) - ((2 * k + 1 : ℤ) : ℝ) / 2| := by
  have hOneR : (1 : ℝ) ≤ |(2 : ℝ) * (z : ℝ) - ((2 * k + 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : 2 * z - (2 * k + 1) ≠ 0)
  rw [show (z : ℝ) - ((2 * k + 1 : ℤ) : ℝ) / 2 =
    ((2 : ℝ) * (z : ℝ) - ((2 * k + 1 : ℤ) : ℝ)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma longTermWaterFill_fin2_eq_symmetric {n : Fin 2 → ℝ} {B : ℝ} {t : ℕ}
    (hB : 0 ≤ B) (hn0 : (t : ℝ) * B / 2 ≤ n 0) (hn1 : (t : ℝ) * B / 2 ≤ n 1) :
    longTermWaterFill n B t = symmetricAllocation 2 ((t : ℝ) * B) := by
  have hθ_nn : 0 ≤ (t : ℝ) * B / 2 := by positivity
  have hθ_le : ∀ j : Fin 2, (t : ℝ) * B / 2 ≤ n j := fun j ↦ by fin_cases j <;> assumption
  have hSum : ∑ j : Fin 2, min ((t : ℝ) * B / 2) (n j) = (t : ℝ) * B := by
    simp only [Fin.sum_univ_two, min_eq_left (hθ_le 0), min_eq_left (hθ_le 1)]; ring
  ext j; rw [longTermWaterFill, ← continuousWaterFill_eq_of_sum_eq hθ_nn
    (fun i ↦ le_trans hθ_nn (hθ_le i)) hSum j, min_eq_left (hθ_le j), symmetricAllocation_def]
  simp

/-- **Counterexample 1 to the literal unnormalized statement of Lemma 2 (`main.tex:397-405`,
Eq. 24)**: for $f = 2$, $B = 1$, $n_0, n_1 \ge 2k + 1$, and $T' = 2k + 1$, every integer vector
$N$ satisfies $\max_j |N_j - \mathrm{WF}_j^{(2k+1)}| \ge 1/2$. -/
theorem lemma2_unnormalized_integer_counterexample (k : ℕ) (n : Fin 2 → ℕ)
    (hn0 : 2 * k + 1 ≤ n 0) (hn1 : 2 * k + 1 ≤ n 1) (N : Fin 2 → ℤ) :
    (1 / 2 : ℝ) ≤ linfDeviation (fun j : Fin 2 ↦ (N j : ℝ))
      (longTermWaterFill (fun j : Fin 2 ↦ (n j : ℝ)) 1 (2 * k + 1)) := by
  have h0 : ((2 * k + 1 : ℕ) : ℝ) * 1 / 2 ≤ (n 0 : ℝ) := by
    linarith [show ((2 * k + 1 : ℕ) : ℝ) ≤ (n 0 : ℝ) by exact_mod_cast hn0]
  have h1 : ((2 * k + 1 : ℕ) : ℝ) * 1 / 2 ≤ (n 1 : ℝ) := by
    linarith [show ((2 * k + 1 : ℕ) : ℝ) ≤ (n 1 : ℝ) by exact_mod_cast hn1]
  rw [longTermWaterFill_fin2_eq_symmetric (by norm_num) h0 h1, mul_one]
  refine le_trans ?_ (coord_le_linfDeviation _ _ (0 : Fin 2))
  rw [symmetricAllocation_def,
    show ((2 * k + 1 : ℕ) : ℝ) = ((2 * (k : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring]
  simpa using half_le_abs_int_sub_half_odd (N 0) (k : ℤ)

/-- **Counterexample 2 to the literal unnormalized statement of Lemma 2 without pool diversity
(`main.tex:397-405`, Eq. 24)**: if `pool m = ![B, 0]` for all `m : Fin M` with $1 \le T' \le M$
and $T'B \le n_0, n_1$, every candidate is valid, `t ↦ t % M` is greedy for $t < T'$, yet
every schedule $\tau$ has deviation $T'B / 2$ from `longTermWaterFill n B T'`. -/
theorem lemma2_arbitrary_pool_counterexample {M : ℕ} [NeZero M] (B : ℝ) (hB : 0 ≤ B)
    (T' : ℕ) (hT' : 1 ≤ T') (hTM : T' ≤ M) (n : Fin 2 → ℝ)
    (hn0 : (T' : ℝ) * B ≤ n 0) (hn1 : (T' : ℝ) * B ≤ n 1) :
    let pool : Fin M → Fin 2 → ℝ := fun (_ : Fin M) (j : Fin 2) ↦ if j = 0 then B else 0
    let σ : ℕ → Fin M := fun t ↦ ⟨t % M, Nat.mod_lt _ (NeZero.pos M)⟩
    (∀ m : Fin M, IsValidCandidate n B (pool m)) ∧
      (∀ t < T', IsGreedyShortTermStep n B pool σ t) ∧
      ∀ τ : ℕ → Fin M,
        linfDeviation (scheduleCumulativeAlloc pool τ T') (longTermWaterFill n B T') =
          (T' : ℝ) * B / 2 := by
  intro pool σ
  have hB_le_n0 : B ≤ n 0 := le_trans (le_mul_of_one_le_left hB (by exact_mod_cast hT')) hn0
  have hTB_nn : 0 ≤ (T' : ℝ) * B := mul_nonneg (Nat.cast_nonneg T') hB
  have hWF : longTermWaterFill n B T' = symmetricAllocation 2 ((T' : ℝ) * B) :=
    longTermWaterFill_fin2_eq_symmetric hB (by linarith) (by linarith)
  refine ⟨fun _ ↦ (isValidCandidate_iff _ _ _).mpr ⟨by simp [pool], fun j ↦ by
      fin_cases j <;> simp [pool, hB, hB_le_n0, le_trans hTB_nn hn1]⟩,
    fun t ht ↦ ⟨?_, fun j ↦ ?_, fun m _ _ ↦ ?_⟩, fun τ ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro τ hτ hEq; have hVal := congrArg Fin.val hEq
    simp only [σ, Nat.mod_eq_of_lt (by omega : τ < M),
      Nat.mod_eq_of_lt (by omega : t < M)] at hVal; omega
  · have ht1 : ((t : ℝ) + 1) * B ≤ n 0 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hB).trans hn0
    fin_cases j <;> simp [scheduleCumulativeAlloc, pool, ht1, le_trans hTB_nn hn1]
  · rw [show (fun j ↦ scheduleCumulativeAlloc pool σ t j + pool m j) =
      scheduleCumulativeAlloc pool σ (t + 1) from by ext j; rw [scheduleCumulativeAlloc_succ]]
  · rw [hWF]
    have hHalf_nn : 0 ≤ (T' : ℝ) * B / 2 := by positivity
    have h0 : |scheduleCumulativeAlloc pool τ T' 0 -
        symmetricAllocation 2 ((T' : ℝ) * B) 0| = (T' : ℝ) * B / 2 := by
      simp only [scheduleCumulativeAlloc, pool, ↓reduceIte, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, symmetricAllocation_def, Nat.cast_ofNat]
      rw [show (T' : ℝ) * B - (T' : ℝ) * B / 2 = (T' : ℝ) * B / 2 by ring, abs_of_nonneg hHalf_nn]
    refine le_antisymm ((linfDeviation_le_iff _ _ _).mpr fun j ↦ ?_)
      (h0 ▸ coord_le_linfDeviation _ _ (0 : Fin 2))
    fin_cases j
    · exact h0.le
    · simp only [scheduleCumulativeAlloc, pool, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Finset.sum_const_zero, symmetricAllocation_def, Nat.cast_ofNat, zero_sub,
        abs_neg, abs_of_nonneg hHalf_nn, le_rfl]

/-- **Lemma 2 (Short-Term Unnormalized Cumulative Deviation Bound, `main.tex:397-405`, Eq. 24
repaired)**: for any complete integer pool and greedy schedule over $T'$ rounds with
$T'B \le \sum_j n_j$, the cumulative deviation stays strictly below $1 \le f$ for all $t \le T'$. -/
theorem lemma2_shortTerm_cumulative_bound {f M : ℕ} [NeZero f] (n : Fin f → ℕ) (B T' : ℕ)
    (hTB : T' * B ≤ ∑ j : Fin f, n j) (pool : Fin M → Fin f → ℝ)
    (hInt : IsIntegerPool n B pool) (hComp : IsCompleteIntegerPool n B T' pool)
    (σ : ℕ → Fin M)
    (hGreedy : ∀ t < T', IsGreedyShortTermStep (fun j ↦ (n j : ℝ)) (B : ℝ) pool σ t) :
    ∀ t ≤ T',
      linfDeviation (scheduleCumulativeAlloc pool σ t)
          (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) t) < 1 ∧
        linfDeviation (scheduleCumulativeAlloc pool σ t)
          (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) t) ≤ 1 ∧
        linfDeviation (scheduleCumulativeAlloc pool σ t)
          (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) t) ≤ (f : ℝ) := by
  let nR : Fin f → ℝ := fun j ↦ (n j : ℝ)
  have hMain : ∀ t ≤ T', (∀ j : Fin f, scheduleCumulativeAlloc pool σ t j ≤ nR j) ∧
      linfDeviation (scheduleCumulativeAlloc pool σ t) (longTermWaterFill nR (B : ℝ) t) < 1 := by
    intro t ht; induction t with
    | zero =>
      have hFeas0 := (isContinuousAllocationFeasible_iff _ _ _).mp
        (isContinuousAllocationFeasible_longTermWaterFill (T := 0)
          (fun j ↦ Nat.cast_nonneg (n j)) (Nat.cast_nonneg B)
          (by simp only [CharP.cast_eq_zero, zero_mul]; positivity))
      have hWF0 : ∀ j : Fin f, longTermWaterFill nR (B : ℝ) 0 j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hFeas0.2 i).1).mp
          (by simpa using hFeas0.1) j (Finset.mem_univ j)
      refine ⟨fun j ↦ by simp [nR, scheduleCumulativeAlloc_def], ?_⟩
      rw [linfDeviation_def, Finset.sup'_lt_iff]; intro j _
      simp only [scheduleCumulativeAlloc_def, Finset.range_zero, Finset.sum_empty, hWF0 j,
        sub_zero, abs_zero, zero_lt_one]
    | succ t ih =>
      rcases ih (Nat.le_of_succ_le ht) with ⟨hCapT, hLtT⟩
      rcases integerPool_schedule_decomp hInt σ t with ⟨N, hNEq, hNSum⟩
      have hNCap : ∀ j : Fin f, N j ≤ n j := fun j ↦ Nat.cast_le.mp (hNEq j ▸ hCapT j)
      have hRoundT := (isRoundedAllocation_iff_linfDeviation_lt_one
        (longTermWaterFill nR (B : ℝ) t) (t * B : ℤ) (fun j ↦ (N j : ℤ))).mpr
        ⟨by exact_mod_cast hNSum, (funext fun j ↦ (hNEq j).symm) ▸ hLtT⟩
      rcases exists_roundedWaterFill_increment n B t (le_trans (Nat.mul_le_mul_right B ht) hTB)
        N hNSum hNCap hRoundT with ⟨A, hA_feas, hNA_cap, hRoundNext⟩
      rcases isCompleteIntegerPool_exists_mem hComp hA_feas ((Finset.range t).image σ)
          (lt_of_le_of_lt Finset.card_image_le (by simpa [Finset.card_range] using ht)) with
        ⟨mStar, hmStar_avail, hmStar_eq⟩
      have hRoundLt := ((isRoundedAllocation_iff_linfDeviation_lt_one
        (longTermWaterFill nR (B : ℝ) (t + 1)) ((t + 1) * B : ℤ)
        (fun j ↦ ((N j + A j : ℕ) : ℤ))).mp hRoundNext).2
      have hEqVec : (fun j : Fin f ↦ scheduleCumulativeAlloc pool σ t j + pool mStar j) =
          fun j ↦ (((N j + A j : ℕ) : ℤ) : ℝ) := by
        ext j; rw [hNEq j, hmStar_eq j]; push_cast; ring
      exact ⟨(hGreedy t ht).2.1, lt_of_le_of_lt ((hGreedy t ht).2.2 mStar hmStar_avail fun j ↦ by
        rw [hNEq j, hmStar_eq j]; dsimp only [nR]; exact_mod_cast hNA_cap j) (hEqVec ▸ hRoundLt)⟩
  intro t ht; have hLt := (hMain t ht).2
  exact ⟨hLt, hLt.le, le_trans hLt.le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne f)))⟩

/-- **Lemma 2 (Short-Term Per-Round Normalized Convergence Rate, `main.tex:397-405`, Eq. 24
repaired)**: for `1 ≤ T'`,
$\max_j |N_j^{(T')} / T' - \mathrm{WF}_j^{(T')} / T'| \le 1 / T' \le f / T'$. -/
theorem lemma2_shortTerm_normalized_rate {f M : ℕ} [NeZero f] (n : Fin f → ℕ) (B T' : ℕ)
    (hT' : 1 ≤ T') (hTB : T' * B ≤ ∑ j : Fin f, n j) (pool : Fin M → Fin f → ℝ)
    (hInt : IsIntegerPool n B pool) (hComp : IsCompleteIntegerPool n B T' pool)
    (σ : ℕ → Fin M)
    (hGreedy : ∀ t < T', IsGreedyShortTermStep (fun j ↦ (n j : ℝ)) (B : ℝ) pool σ t) :
    linfDeviation (fun j ↦ scheduleCumulativeAlloc pool σ T' j / (T' : ℝ))
        (fun j ↦ longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) T' j / (T' : ℝ)) ≤
      1 / (T' : ℝ) ∧
    linfDeviation (fun j ↦ scheduleCumulativeAlloc pool σ T' j / (T' : ℝ))
        (fun j ↦ longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) T' j / (T' : ℝ)) ≤
      (f : ℝ) / (T' : ℝ) := by
  have hCum := lemma2_shortTerm_cumulative_bound n B T' hTB pool hInt hComp σ hGreedy T' le_rfl
  have hT_pos : (0 : ℝ) < (T' : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩ <;> rw [linfDeviation_le_iff] <;> intro j <;>
    rw [← sub_div, abs_div, abs_of_pos hT_pos]
  · exact div_le_div_of_nonneg_right (le_trans (coord_le_linfDeviation _ _ j) hCum.2.1) hT_pos.le
  · exact div_le_div_of_nonneg_right (le_trans (coord_le_linfDeviation _ _ j) hCum.2.2) hT_pos.le

/-- **Finite-Capacity Box Bound for Feasible Subsets**:
for any feasible $T'$-subset $\mathcal{S}$ and $0 \le n_j \le C_{\max}$, the $\ell_\infty$
deviation is $\le C_{\max}$. When candidates satisfy `IsValidCandidate` with $B > 0$, feasibility
forces $(T' \cdot B) / f \le C_{\max}$ (`cmax_ge_mul_budget_div_of_isFeasibleCandidateSubset`), so
this box-diameter bound grows at least linearly in $T'$ rather than establishing an $\mathcal{O}(1)$
convergence rate as $T' \to \infty$; see `lemma3_longTerm_optimal_bound_of_complete` for the
$T'$-independent $< 1$ bound under pool completeness. -/
theorem lemma3_longTerm_uniform_bound {f M : ℕ} [NeZero f]
    {n : Fin f → ℝ} {B Cmax : ℝ} {pool : Fin M → Fin f → ℝ} {T' : ℕ}
    {S : Finset (Fin M)} (hFeas : IsFeasibleCandidateSubset n pool T' S)
    (hn : ∀ j : Fin f, 0 ≤ n j) (hCmax : ∀ j : Fin f, n j ≤ Cmax) :
    linfDeviation (subsetCumulativeAlloc pool S) (longTermWaterFill n B T') ≤ Cmax := by
  rw [linfDeviation_le_iff]; intro j; have hN := hFeas.2 j; have hCap := hCmax j
  have hWF := waterFillAtLevel_bounds (waterFillLevel_nonneg n ((T' : ℝ) * B)) hn j
  rw [waterFillAtLevel_def, ← longTermWaterFillLevel_def, ← longTermWaterFill_def] at hWF
  rw [abs_le]; constructor <;> linarith

/-- Specialization of the finite-capacity box bound `lemma3_longTerm_uniform_bound` to
`IsLongTermOptimalSubset`. -/
theorem lemma3_longTerm_optimal_uniform_bound {f M : ℕ} [NeZero f]
    {n : Fin f → ℝ} {B Cmax : ℝ} {pool : Fin M → Fin f → ℝ} {T' : ℕ}
    {SStar : Finset (Fin M)} (hOpt : IsLongTermOptimalSubset n B pool T' SStar)
    (hn : ∀ j : Fin f, 0 ≤ n j) (hCmax : ∀ j : Fin f, n j ≤ Cmax) :
    linfDeviation (subsetCumulativeAlloc pool SStar) (longTermWaterFill n B T') ≤ Cmax :=
  lemma3_longTerm_uniform_bound hOpt.1 hn hCmax

/-- **Linear Lower Bound on Capacity Bound $C_{\max}$ in $T'$**:
whenever candidates satisfy `IsValidCandidate n B (pool m)` (`main.tex:377`), feasibility of any
$T'$-subset `S` forces `T' * B = ∑ j, subsetCumulativeAlloc pool S j ≤ ∑ j, n j ≤ f * Cmax`, so
`(T' : ℝ) * B / (f : ℝ) ≤ Cmax`. Hence `Cmax` cannot remain $\mathcal{O}(1)$ as $T' \to \infty$
for fixed $f \ge 1$ and $B > 0$. -/
theorem cmax_ge_mul_budget_div_of_isFeasibleCandidateSubset {f M : ℕ} [NeZero f]
    {n : Fin f → ℝ} {B Cmax : ℝ} {pool : Fin M → Fin f → ℝ} {T' : ℕ}
    {S : Finset (Fin M)} (hValid : ∀ m : Fin M, IsValidCandidate n B (pool m))
    (hFeas : IsFeasibleCandidateSubset n pool T' S) (hCmax : ∀ j : Fin f, n j ≤ Cmax) :
    (T' : ℝ) * B / (f : ℝ) ≤ Cmax := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (NeZero.pos f)
  have hSumEq : ∑ j : Fin f, subsetCumulativeAlloc pool S j = (T' : ℝ) * B := by
    simp only [subsetCumulativeAlloc]
    rw [Finset.sum_comm,
      Finset.sum_congr rfl fun m _ ↦ ((isValidCandidate_iff n B (pool m)).mp (hValid m)).1,
      Finset.sum_const, hFeas.1, nsmul_eq_mul]
  have hSumLe : ∑ j : Fin f, subsetCumulativeAlloc pool S j ≤ (f : ℝ) * Cmax :=
    (Finset.sum_le_sum fun j _ ↦ (hFeas.2 j).2.trans (hCmax j)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  exact (div_le_iff₀ hf_pos).mpr (by linarith)

/-- **Optimal Subset Dominance (`main.tex:381-386`)**:
$\mathcal{S}^*$ achieves deviation at most that of every feasible $T'$-subset $\mathcal{S}'$. -/
theorem lemma3_longTerm_optimal_le_feasible {f M : ℕ} [NeZero f]
    {n : Fin f → ℝ} {B : ℝ} {pool : Fin M → Fin f → ℝ} {T' : ℕ} {SStar S' : Finset (Fin M)}
    (hOpt : IsLongTermOptimalSubset n B pool T' SStar)
    (hFeas' : IsFeasibleCandidateSubset n pool T' S') :
    linfDeviation (subsetCumulativeAlloc pool SStar) (longTermWaterFill n B T') ≤
      linfDeviation (subsetCumulativeAlloc pool S') (longTermWaterFill n B T') := hOpt.2 S' hFeas'

/-- **Counterexample to literal Lemma 3 without pool diversity (`main.tex:407-414`, Eq. 25)**:
if `pool m = ![B, 0]` for all `m : Fin M` with $1 \le T' \le M$ and $T' B \le n_0, n_1$, every
candidate is valid, an optimal long-term $T'$-subset `SStar` exists, and every feasible
$T'$-subset (in particular `SStar`) incurs deviation $T' B / 2$ from `longTermWaterFill n B T'`,
which grows linearly in $T'$ whenever $B > 0$. -/
theorem lemma3_arbitrary_pool_counterexample {M : ℕ} (B : ℝ) (hB : 0 ≤ B)
    (T' : ℕ) (hT' : 1 ≤ T') (hTM : T' ≤ M) (n : Fin 2 → ℝ)
    (hn0 : (T' : ℝ) * B ≤ n 0) (hn1 : (T' : ℝ) * B ≤ n 1) :
    let pool : Fin M → Fin 2 → ℝ := fun (_ : Fin M) (j : Fin 2) ↦ if j = 0 then B else 0
    (∀ m : Fin M, IsValidCandidate n B (pool m)) ∧
      (∃ SStar : Finset (Fin M), IsLongTermOptimalSubset n B pool T' SStar ∧
        linfDeviation (subsetCumulativeAlloc pool SStar) (longTermWaterFill n B T') =
          (T' : ℝ) * B / 2) ∧
      ∀ S : Finset (Fin M), IsFeasibleCandidateSubset n pool T' S →
        linfDeviation (subsetCumulativeAlloc pool S) (longTermWaterFill n B T') =
          (T' : ℝ) * B / 2 := by
  intro pool
  have hB_le_n0 : B ≤ n 0 := le_trans (le_mul_of_one_le_left hB (by exact_mod_cast hT')) hn0
  have hTB_nn : 0 ≤ (T' : ℝ) * B := mul_nonneg (Nat.cast_nonneg T') hB
  have hWF : longTermWaterFill n B T' = symmetricAllocation 2 ((T' : ℝ) * B) :=
    longTermWaterFill_fin2_eq_symmetric hB (by linarith) (by linarith)
  have hValid : ∀ m : Fin M, IsValidCandidate n B (pool m) := fun _ ↦
    (isValidCandidate_iff _ _ _).mpr ⟨by simp [pool], fun j ↦ by
      fin_cases j <;> simp [pool, hB, hB_le_n0, le_trans hTB_nn hn1]⟩
  have hErr : ∀ S : Finset (Fin M), IsFeasibleCandidateSubset n pool T' S →
      linfDeviation (subsetCumulativeAlloc pool S) (longTermWaterFill n B T') =
        (T' : ℝ) * B / 2 := by
    intro S hS
    rw [hWF]
    have hHalf_nn : 0 ≤ (T' : ℝ) * B / 2 := by positivity
    have h0 : |subsetCumulativeAlloc pool S 0 - symmetricAllocation 2 ((T' : ℝ) * B) 0| =
        (T' : ℝ) * B / 2 := by
      simp only [subsetCumulativeAlloc, pool, ↓reduceIte, Finset.sum_const, hS.1, nsmul_eq_mul,
        symmetricAllocation_def, Nat.cast_ofNat]
      rw [show (T' : ℝ) * B - (T' : ℝ) * B / 2 = (T' : ℝ) * B / 2 by ring, abs_of_nonneg hHalf_nn]
    refine le_antisymm ((linfDeviation_le_iff _ _ _).mpr fun j ↦ ?_)
      (h0 ▸ coord_le_linfDeviation _ _ (0 : Fin 2))
    fin_cases j
    · exact h0.le
    · simp only [subsetCumulativeAlloc, pool, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Finset.sum_const_zero, symmetricAllocation_def, Nat.cast_ofNat, zero_sub,
        abs_neg, abs_of_nonneg hHalf_nn, le_rfl]
  let fInj : Fin T' → Fin M := fun i ↦ ⟨i.1, by omega⟩
  have hInj : Function.Injective fInj := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hS₀_card : (Finset.univ.image fInj).card = T' := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
  have hS₀_feas : IsFeasibleCandidateSubset n pool T' (Finset.univ.image fInj) := by
    refine ⟨hS₀_card, fun j ↦ ?_⟩
    fin_cases j
    · simp only [subsetCumulativeAlloc, pool, Finset.sum_const, hS₀_card, nsmul_eq_mul]
      exact ⟨hTB_nn, hn0⟩
    · simp only [subsetCumulativeAlloc, pool, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Finset.sum_const_zero]
      exact ⟨le_rfl, le_trans hTB_nn hn1⟩
  rcases exists_isLongTermOptimalSubset n B pool T' ⟨_, hS₀_feas⟩ with ⟨SStar, hOpt⟩
  exact ⟨hValid, ⟨SStar, hOpt, hErr SStar hOpt.1⟩, hErr⟩

/-- **Lemma 3 (Repaired $T'$-Independent $\mathcal{O}(1)$ Convergence Bound under Complete Pool,
`main.tex:407-414`, Eq. 25)**: for any `n : Fin f → ℕ`, `B T' : ℕ` with `T' * B ≤ ∑ j, n j`,
and complete integer candidate pool `pool`, every optimal long-term $T'$-subset `SStar` satisfies
the $T'$- and capacity-independent bound
`linfDeviation (subsetCumulativeAlloc pool SStar) (longTermWaterFill n B T') < 1` (and `≤ 1`). -/
theorem lemma3_longTerm_optimal_bound_of_complete {f M : ℕ} [NeZero f]
    (n : Fin f → ℕ) (B T' : ℕ) (hTB : T' * B ≤ ∑ j : Fin f, n j)
    (pool : Fin M → Fin f → ℝ) (hInt : IsIntegerPool n B pool)
    (hComp : IsCompleteIntegerPool n B T' pool) {SStar : Finset (Fin M)}
    (hOpt : IsLongTermOptimalSubset (fun j ↦ (n j : ℝ)) (B : ℝ) pool T' SStar) :
    linfDeviation (subsetCumulativeAlloc pool SStar)
        (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) T') < 1 ∧
      linfDeviation (subsetCumulativeAlloc pool SStar)
        (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) T') ≤ 1 := by
  rcases Nat.eq_zero_or_pos T' with rfl | hT'_pos
  · have hS : SStar = ∅ := Finset.card_eq_zero.mp hOpt.1.1
    have hZero : subsetCumulativeAlloc pool SStar = 0 := by ext j; simp [subsetCumulativeAlloc, hS]
    have hFeas0 := (isContinuousAllocationFeasible_iff _ _ _).mp
      (isContinuousAllocationFeasible_longTermWaterFill (T := 0)
        (fun j ↦ Nat.cast_nonneg (n j)) (Nat.cast_nonneg B)
        (by simp only [CharP.cast_eq_zero, zero_mul]; exact Finset.sum_nonneg fun j _ ↦
          Nat.cast_nonneg _))
    have hWF0 : longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) 0 = 0 := funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hFeas0.2 i).1).mp
        (by simpa using hFeas0.1) j (Finset.mem_univ j)
    have hLt : linfDeviation (subsetCumulativeAlloc pool SStar)
        (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) 0) < 1 := by
      rw [hZero, hWF0, linfDeviation_def, Finset.sup'_lt_iff]; intro j _; simp
    exact ⟨hLt, hLt.le⟩
  · have hS_ne : SStar.Nonempty := Finset.card_pos.mp (hOpt.1.1.symm ▸ hT'_pos)
    rcases @exists_greedySchedule_of_completeIntegerPool f M _
        ⟨fun hM ↦ by subst hM; exact Fin.elim0 hS_ne.choose⟩
        n B T' hTB pool hInt hComp with ⟨σ, hGreedy⟩
    have hInj : Set.InjOn σ (Finset.range T' : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact False.elim ((hGreedy t₂ (Finset.mem_range.mp ht₂)).1
          (Finset.mem_image.mpr ⟨t₁, Finset.mem_range.mpr hlt, hEq⟩))
      · rfl
      · exact False.elim ((hGreedy t₁ (Finset.mem_range.mp ht₁)).1
          (Finset.mem_image.mpr ⟨t₂, Finset.mem_range.mpr hgt, hEq.symm⟩))
    let S' : Finset (Fin M) := (Finset.range T').image σ
    have hS'_card : S'.card = T' := by rw [Finset.card_image_of_injOn hInj, Finset.card_range]
    have hS'_alloc : subsetCumulativeAlloc pool S' = scheduleCumulativeAlloc pool σ T' := by
      ext j; simp only [subsetCumulativeAlloc, scheduleCumulativeAlloc, S']
      exact Finset.sum_image fun x hx y hy hxy ↦ hInj hx hy hxy
    have hS'_nonneg : ∀ j : Fin f, 0 ≤ subsetCumulativeAlloc pool S' j := fun j ↦
      Finset.sum_nonneg fun m _ ↦ by
        rcases hInt m with ⟨A, hA, _⟩; rw [hA j]; exact Nat.cast_nonneg _
    have hS'_cap : ∀ j : Fin f, subsetCumulativeAlloc pool S' j ≤ (n j : ℝ) := fun j ↦ by
      rw [hS'_alloc, show T' = (T' - 1) + 1 by omega]
      exact (hGreedy (T' - 1) (by omega)).2.1 j
    have hS'_feas : IsFeasibleCandidateSubset (fun j ↦ (n j : ℝ)) pool T' S' :=
      ⟨hS'_card, fun j ↦ ⟨hS'_nonneg j, hS'_cap j⟩⟩
    have hLem2 := (lemma2_shortTerm_cumulative_bound n B T' hTB pool hInt hComp σ hGreedy T'
      le_rfl).1
    have hLt : linfDeviation (subsetCumulativeAlloc pool SStar)
        (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) T') < 1 :=
      lt_of_le_of_lt (hOpt.2 S' hS'_feas) (hS'_alloc ▸ hLem2)
    exact ⟨hLt, hLt.le⟩

/-- Existence of an optimal long-term $T'$-subset satisfying the $T'$-independent `< 1` bound for
any complete integer pool with `T' * B ≤ ∑ j, n j` (`main.tex:381-386, 407-414`, Eqs. 23, 25). -/
theorem exists_lemma3_longTerm_optimal_of_complete {f M : ℕ} [NeZero f]
    (n : Fin f → ℕ) (B T' : ℕ) (hTB : T' * B ≤ ∑ j : Fin f, n j)
    (pool : Fin M → Fin f → ℝ) (hInt : IsIntegerPool n B pool)
    (hComp : IsCompleteIntegerPool n B T' pool) :
    ∃ SStar : Finset (Fin M),
      IsLongTermOptimalSubset (fun j ↦ (n j : ℝ)) (B : ℝ) pool T' SStar ∧
        linfDeviation (subsetCumulativeAlloc pool SStar)
          (longTermWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ) T') < 1 := by
  rcases Nat.eq_zero_or_pos T' with rfl | hT'_pos
  · have hFeas0 : IsFeasibleCandidateSubset (fun j ↦ (n j : ℝ)) pool 0 (∅ : Finset (Fin M)) :=
      ⟨Finset.card_empty, fun j ↦ by simp [subsetCumulativeAlloc]⟩
    rcases exists_isLongTermOptimalSubset (fun j ↦ (n j : ℝ)) (B : ℝ) pool 0 ⟨∅, hFeas0⟩ with
      ⟨SStar, hOpt⟩
    exact ⟨SStar, hOpt, (lemma3_longTerm_optimal_bound_of_complete n B 0 hTB pool hInt hComp
      hOpt).1⟩
  · have hB_sum : B ≤ ∑ j : Fin f, n j := by
      calc B = 1 * B := (one_mul B).symm
        _ ≤ T' * B := Nat.mul_le_mul_right B hT'_pos
        _ ≤ ∑ j : Fin f, n j := hTB
    rcases exists_lemma1_waterFill_rounding n B hB_sum with ⟨A, hA_feas, -, -, -⟩
    have hM_ne : M ≠ 0 := by
      classical
      exact Nat.ne_of_gt <| lt_of_lt_of_le hT'_pos
        (le_trans (hComp A hA_feas) (by simpa using Finset.card_le_univ (α := Fin M) _))
    rcases @exists_greedySchedule_of_completeIntegerPool f M _ ⟨hM_ne⟩ n B T' hTB pool hInt hComp
      with ⟨σ, hGreedy⟩
    have hInj : Set.InjOn σ (Finset.range T' : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact False.elim ((hGreedy t₂ (Finset.mem_range.mp ht₂)).1
          (Finset.mem_image.mpr ⟨t₁, Finset.mem_range.mpr hlt, hEq⟩))
      · rfl
      · exact False.elim ((hGreedy t₁ (Finset.mem_range.mp ht₁)).1
          (Finset.mem_image.mpr ⟨t₂, Finset.mem_range.mpr hgt, hEq.symm⟩))
    let S₀ : Finset (Fin M) := (Finset.range T').image σ
    have hS₀_card : S₀.card = T' := by rw [Finset.card_image_of_injOn hInj, Finset.card_range]
    have hS₀_alloc : subsetCumulativeAlloc pool S₀ = scheduleCumulativeAlloc pool σ T' := by
      ext j; simp only [subsetCumulativeAlloc, scheduleCumulativeAlloc, S₀]
      exact Finset.sum_image fun x hx y hy hxy ↦ hInj hx hy hxy
    have hS₀_feas : IsFeasibleCandidateSubset (fun j ↦ (n j : ℝ)) pool T' S₀ :=
      ⟨hS₀_card, fun j ↦ ⟨Finset.sum_nonneg fun m _ ↦ by
          rcases hInt m with ⟨A', hA', _⟩; rw [hA' j]; exact Nat.cast_nonneg _,
        by rw [hS₀_alloc, show T' = (T' - 1) + 1 by omega]
           exact (hGreedy (T' - 1) (by omega)).2.1 j⟩⟩
    rcases exists_isLongTermOptimalSubset (fun j ↦ (n j : ℝ)) (B : ℝ) pool T' ⟨S₀, hS₀_feas⟩ with
      ⟨SStar, hOpt⟩
    exact ⟨SStar, hOpt, (lemma3_longTerm_optimal_bound_of_complete n B T' hTB pool hInt hComp
      hOpt).1⟩

/-- **Lemma 3 (Granularity Lower Bound, `main.tex:414`)**:
for any integer pool, every subset incurs at least the fractional distance to $\mathbb{Z}$ at
$j_0$. -/
theorem lemma3_longTerm_granularity_lower_bound {f M : ℕ} [NeZero f]
    (n : Fin f → ℝ) (B : ℝ) (T' : ℕ) (intPool : Fin M → Fin f → ℤ)
    (S : Finset (Fin M)) (j₀ : Fin f) :
    min (longTermWaterFill n B T' j₀ - (⌊longTermWaterFill n B T' j₀⌋ : ℝ))
        ((⌈longTermWaterFill n B T' j₀⌉ : ℝ) - longTermWaterFill n B T' j₀) ≤
      linfDeviation (subsetCumulativeAlloc (fun m j ↦ (intPool m j : ℝ)) S)
        (longTermWaterFill n B T') := by
  refine le_trans ?_ (coord_le_linfDeviation _ _ j₀)
  set w : ℝ := longTermWaterFill n B T' j₀; let N : ℤ := ∑ m ∈ S, intPool m j₀
  rw [show subsetCumulativeAlloc (fun m j ↦ (intPool m j : ℝ)) S j₀ = (N : ℝ) by
    simp [subsetCumulativeAlloc, N]]
  rcases le_or_gt N ⌊w⌋ with hLe | hGt
  · have : (N : ℝ) ≤ (⌊w⌋ : ℝ) := Int.cast_le.mpr hLe
    rw [abs_of_nonpos (by linarith [Int.floor_le w])]
    exact le_trans (min_le_left _ _) (by linarith)
  · have : (⌈w⌉ : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr
      (le_trans (Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one w).le)) hGt)
    rw [abs_of_nonneg (by linarith [Int.le_ceil w])]
    exact le_trans (min_le_right _ _) (by linarith)

/-- **Witness of the $\Omega(1)$ granularity floor in Lemma 3 (`main.tex:407-414`, Eq. 25)**:
for `T' = 2 * k + 1`, `M = 2 * T'`, `n = ![T', T']`, and unit-basis `pool`, an optimal subset
`SStar` exists and satisfies `linfDeviation ≥ 1 / 2`. -/
theorem lemma3_longTerm_granularity_witness (k : ℕ) :
    let T' : ℕ := 2 * k + 1
    let M : ℕ := 2 * T'
    let n : Fin 2 → ℝ := ![(T' : ℝ), (T' : ℝ)]
    let pool : Fin M → Fin 2 → ℝ := fun m ↦ if m.1 < T' then ![1, 0] else ![0, 1]
    (∀ m : Fin M, IsValidCandidate n 1 (pool m)) ∧
      ∃ SStar : Finset (Fin M), IsLongTermOptimalSubset n 1 pool T' SStar ∧
        (1 / 2 : ℝ) ≤
          linfDeviation (subsetCumulativeAlloc pool SStar) (longTermWaterFill n 1 T') := by
  intro T' M n pool
  have hT'_le : (1 : ℝ) ≤ (T' : ℝ) := by exact_mod_cast (by omega : 1 ≤ T')
  have hValid : ∀ m : Fin M, IsValidCandidate n 1 (pool m) := fun m ↦
    (isValidCandidate_iff n 1 (pool m)).mpr <| by
      by_cases hm : m.1 < T' <;> refine ⟨by simp [pool, hm, Fin.sum_univ_two], fun j ↦ ?_⟩ <;>
        fin_cases j <;> simp [pool, hm, n, hT'_le]
  let fInj : Fin T' → Fin M := fun i ↦ ⟨i.1, by omega⟩
  have hInj : Function.Injective fInj := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hS₀_feas : IsFeasibleCandidateSubset n pool T' (Finset.univ.image fInj) := by
    refine ⟨by rw [Finset.card_image_of_injective _ hInj, Finset.card_fin], fun j ↦ ?_⟩
    fin_cases j <;> simp [subsetCumulativeAlloc, Finset.sum_image (fun x _ y _ h ↦ hInj h),
      pool, fInj, n]
  rcases exists_isLongTermOptimalSubset n 1 pool T' ⟨_, hS₀_feas⟩ with ⟨SStar, hOpt⟩
  let intPool : Fin M → Fin 2 → ℤ := fun m ↦ if m.1 < T' then ![1, 0] else ![0, 1]
  have hPool_eq : pool = fun m j ↦ (intPool m j : ℝ) := by
    ext m j; by_cases hm : m.1 < T' <;> fin_cases j <;> simp [pool, intPool, hm]
  have hWF_half : longTermWaterFill n 1 T' 0 = (k : ℝ) + 1 / 2 := by
    rw [longTermWaterFill_fin2_eq_symmetric (n := n) (B := 1) (t := T') (by norm_num)
      (by simp [n]) (by simp [n]), symmetricAllocation_def]; dsimp only [T']; push_cast; ring
  have hFl : ⌊longTermWaterFill n 1 T' 0⌋ = (k : ℤ) :=
    hWF_half ▸ Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hCl : ⌈longTermWaterFill n 1 T' 0⌉ = (k : ℤ) + 1 :=
    hWF_half ▸ Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hBound := lemma3_longTerm_granularity_lower_bound n 1 T' intPool SStar 0
  rw [← hPool_eq, hFl, hCl, hWF_half] at hBound
  exact ⟨hValid, SStar, hOpt,
    le_trans (le_min (by push_cast; linarith) (by push_cast; linarith)) hBound⟩

end ConvergenceAnalysis

section IntendedDomainNonVacuity

private lemma witness_realizedAttributive (x : ℕ) :
    let R : Fin 1 → ℕ → ℕ → Prop :=
      fun _ x y ↦ (x % 3 = 0 ∧ y % 3 = 0) ∨ (x % 3 = 1 ∧ y % 3 = 2)
    realizedAttributive R x =
      if x % 3 = 0 then
        fun q : QSentenceIndex (Fin 1) ↦ decide (q 0 = (true, true) ∨ q 0 = (false, false))
      else if x % 3 = 1 then
        fun q : QSentenceIndex (Fin 1) ↦ decide (q 0 = (true, false) ∨ q 0 = (false, false))
      else
        fun q : QSentenceIndex (Fin 1) ↦ decide (q 0 = (false, true) ∨ q 0 = (false, false)) := by
  intro R; ext q; rw [Bool.eq_iff_iff, (signedLiteral_iff_eq_true _ _).mp
    ((attributiveConstituent_iff _ _ _).mp (attributiveConstituent_realizedAttributive R x) q)]
  have hQ : ∀ a b : ℕ, qSentence R q a b ↔
      signedLiteral (q 0).1 (R 0 a b) ∧ signedLiteral (q 0).2 (R 0 b a) :=
    fun a b ↦ by
      rw [qSentence_iff]; exact ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim i 0 ▸ h⟩
  simp_rw [hQ]; rcases hq : q 0 with ⟨c, d⟩
  have hq' : ∀ p : Bool × Bool, q 0 = p ↔ (c = p.1 ∧ d = p.2) := fun ⟨u, v⟩ ↦ by
    rw [hq, Prod.mk.injEq]
  let sf := @signedLiteral_false; let st := @signedLiteral_true
  split_ifs with h0 h1
  · simp only [decide_eq_true_eq, hq', h0, true_and, zero_ne_one, false_and, or_false, and_true,
      OfNat.zero_ne_ofNat, and_false, R]
    cases c <;> cases d <;> try (simp; done)
    · exact iff_of_true ⟨1, (sf _).mpr (by omega), (sf _).mpr (by omega)⟩ (Or.inr ⟨rfl, rfl⟩)
    · exact iff_of_true ⟨0, (st _).mpr (by omega), (st _).mpr (by omega)⟩ (Or.inl ⟨rfl, rfl⟩)
  · simp only [decide_eq_true_eq, hq', h1, one_ne_zero, false_and, true_and, false_or, and_false,
      OfNat.one_ne_ofNat, or_self, exists_and_right, R]
    cases c <;> cases d <;> try (simp; done)
    · exact iff_of_true ⟨⟨0, (sf _).mpr (by omega)⟩, (sf _).mpr id⟩ (Or.inr ⟨rfl, rfl⟩)
    · exact iff_of_true ⟨⟨2, (st _).mpr (by omega)⟩, (sf _).mpr id⟩ (Or.inl ⟨rfl, rfl⟩)
  · have h2 : x % 3 = 2 := by omega
    simp only [decide_eq_true_eq, hq', h2, OfNat.ofNat_ne_zero, false_and, OfNat.ofNat_ne_one,
      or_self, and_false, and_true, false_or, exists_and_left, R]
    cases c <;> cases d <;> try (simp; done)
    · exact iff_of_true ⟨(sf _).mpr id, ⟨0, (sf _).mpr (by omega)⟩⟩ (Or.inr ⟨rfl, rfl⟩)
    · exact iff_of_true ⟨(sf _).mpr id, ⟨1, (st _).mpr (by omega)⟩⟩ (Or.inl ⟨rfl, rfl⟩)

/-- **Intended-domain joint non-vacuity witness**:
end-to-end infinite FOL world `R` over `ℕ` (equipped with the uniform two-world probability
measure `μ` supported on distinct worlds `{R, R'}`) and 12-entity observation list `obs` jointly
satisfying Sections III–VIII and Appendix C (world constituent realization, `entityTypeCount`,
`inductiveLogicalProb` constituent normalization and Theorem 1 decomposition, SCLD and MAP
selection over FOL sentences, positive Hintikka/Stirling posteriors, single- and multi-round
water-filling equivalence, `BoxProjection.boxSimplexProj`, Remark 5 failure, Lemma 1 rounding,
`exists_completeIntegerPool`, `exists_greedySchedule_of_completeIntegerPool`, Lemma 2, and
Lemma 3). -/
theorem intended_domain_pipeline_nonvacuity :
    let R : Fin 1 → ℕ → ℕ → Prop :=
      fun _ x y ↦ (x % 3 = 0 ∧ y % 3 = 0) ∨ (x % 3 = 1 ∧ y % 3 = 2)
    let R' : Fin 1 → ℕ → ℕ → Prop := fun _ _ _ ↦ False
    let _ : MeasurableSpace (Fin 1 → ℕ → ℕ → Prop) := ⊤
    let _ := Classical.decEq (binaryRelLanguage (Fin 1)).Sentence
    let μ : MeasureTheory.Measure (Fin 1 → ℕ → ℕ → Prop) :=
      (1 / 2 : ENNReal) • (MeasureTheory.Measure.count.restrict {R, R'})
    let obs : List ℕ := [0, 3, 1, 4, 7, 10, 13, 2, 5, 8, 11, 14]
    let nNat : Fin 3 → ℕ := ![2, 5, 5]
    let nReal : Fin 3 → ℝ := fun j ↦ (nNat j : ℝ)
    Infinite ℕ ∧ relSentenceRealize R (constituentSentence (worldConstituent R)) ∧
    constituentWidth (worldConstituent R) = 3 ∧
    (∃ zTypes : Fin 3 → AttributiveIndex (Fin 1),
      Function.Injective zTypes ∧ Finset.univ.image zTypes = worldConstituent R ∧
      (∀ j : Fin 3, entityTypeCount R obs (zTypes j) = nNat j)) ∧
    (∑ C : ConstituentIndex (Fin 1),
      inductiveLogicalProb μ (constituentSentence C)
        (constituentSentence (worldConstituent R)) = 1) ∧
    (inductiveLogicalProb μ (constituentSentence (worldConstituent R)) ⊤ =
      ∑ C ∈ entailingConstituents (E := ℕ) (constituentSentence (worldConstituent R)),
        inductiveLogicalProb μ (constituentSentence C) ⊤) ∧
    (∃ φStar : (binaryRelLanguage (Fin 1)).Sentence,
      IsSCLDOptimalMessage {constituentSentence (worldConstituent R), ⊤} ∅ (fun _ ↦ 1) 4
        (fun φ ↦ contInfo μ φ (⊤ ⊓ FirstOrder.Language.BoundedFormula.listInf [])) φStar) ∧
    (∃ hStar : (binaryRelLanguage (Fin 1)).Sentence,
      IsMAPHypothesis {constituentSentence (worldConstituent R), ⊤}
        (fun h ↦ inductiveLogicalProb μ h
          (FirstOrder.Language.BoundedFormula.listInf
            [constituentSentence (worldConstituent R)])) hStar) ∧
    (∀ w ∈ Finset.Icc 3 5, 0 < hintikkaPosterior 5 2 1 nNat w) ∧
    (∀ w ∈ Finset.Icc 3 5, 0 < approxPosterior 5 2 1 nReal w) ∧
    IsContinuousAllocationFeasible nReal 4 (continuousWaterFill nReal 4) ∧
    IsContinuousAllocationFeasible nReal 8 (longTermWaterFill nReal 4 2) ∧
    (∀ j : Fin 3, ∑ τ ∈ Finset.range 2, shortTermWaterFill nReal 4 τ j =
      longTermWaterFill nReal 4 2 j) ∧
    WithLp.toLp 2 (continuousWaterFill nReal 4) =
      BoxProjection.boxSimplexProj 0 nReal 4 (WithLp.toLp 2 (symmetricAllocation 3 4)) ∧
    WithLp.toLp 2 (longTermWaterFill nReal 4 2) =
      BoxProjection.boxSimplexProj 0 nReal 8 (WithLp.toLp 2 (symmetricAllocation 3 8)) ∧
    ¬ IsContinuousAllocationFeasible nReal 8 (symmetricAllocation 3 8) ∧
    (∃ nInt : Fin 3 → ℕ, IsIntegerAllocationFeasible nNat 4 nInt ∧
      IsRoundedAllocation (continuousWaterFill nReal 4) 4 (fun j ↦ (nInt j : ℤ)) ∧
      linfDeviation (fun j ↦ (nInt j : ℝ)) (continuousWaterFill nReal 4) ≤ 1 ∧
      (∑ j : Fin 3, |(nInt j : ℝ) - continuousWaterFill nReal 4 j|) ≤ 3) ∧
    (∃ (M : ℕ) (pool : Fin M → Fin 3 → ℝ),
      IsIntegerPool nNat 4 pool ∧ IsCompleteIntegerPool nNat 4 2 pool ∧
      (∃ σ : ℕ → Fin M, (∀ t < 2, IsGreedyShortTermStep nReal 4 pool σ t) ∧
        (∀ t ≤ 2,
          linfDeviation (scheduleCumulativeAlloc pool σ t) (longTermWaterFill nReal 4 t) < 1) ∧
        linfDeviation (fun j ↦ scheduleCumulativeAlloc pool σ 2 j / 2)
          (fun j ↦ longTermWaterFill nReal 4 2 j / 2) ≤ 1 / 2) ∧
      (∃ SStar : Finset (Fin M), IsLongTermOptimalSubset nReal 4 pool 2 SStar ∧
        linfDeviation (subsetCumulativeAlloc pool SStar) (longTermWaterFill nReal 4 2) < 1)) := by
  intro R R' _ _ μ obs nNat nReal
  let mkZ (p : Bool × Bool) : AttributiveIndex (Fin 1) :=
    fun q ↦ decide (q 0 = p ∨ q 0 = (false, false))
  let zTypes : Fin 3 → AttributiveIndex (Fin 1) :=
    ![mkZ (true, true), mkZ (true, false), mkZ (false, true)]
  have hzInj : Function.Injective zTypes := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h1 := congrFun h (fun _ ↦ (true, true))
      have h2 := congrFun h (fun _ ↦ (true, false))
      simp [zTypes, mkZ] at h1 h2
  have hImgWC : Finset.univ.image zTypes = worldConstituent R := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_worldConstituent_iff,
      attributiveConstituent_iff_eq_realizedAttributive]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩; fin_cases j <;> [exact ⟨0, (witness_realizedAttributive 0).symm⟩;
        exact ⟨1, (witness_realizedAttributive 1).symm⟩;
        exact ⟨2, (witness_realizedAttributive 2).symm⟩]
    · rintro ⟨x, rfl⟩; have hAtt := witness_realizedAttributive x
      rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with hx0 | hx1 | hx2
      · exact ⟨0, by simpa [zTypes, mkZ, hx0] using hAtt.symm⟩
      · exact ⟨1, by simpa [zTypes, mkZ, hx1, (by omega : x % 3 ≠ 0)] using hAtt.symm⟩
      · exact ⟨2, by simpa [zTypes, mkZ, hx2, (by omega : x % 3 ≠ 0),
          (by omega : x % 3 ≠ 1)] using hAtt.symm⟩
  have hWidth : constituentWidth (worldConstituent R) = 3 := by
    rw [constituentWidth_def, ← hImgWC, Finset.card_image_of_injective _ hzInj, Finset.card_fin]
  have hCounts : ∀ j : Fin 3, entityTypeCount R obs (zTypes j) = nNat j := fun j ↦ by
    classical
    have hMod : ∀ x : ℕ, attributiveConstituent R (zTypes j) x ↔ x % 3 = j.1 := fun x ↦ by
      rw [attributiveConstituent_iff_eq_realizedAttributive, witness_realizedAttributive x]
      split_ifs with hx0 hx1
      · change zTypes j = zTypes 0 ↔ _; rw [hzInj.eq_iff]; fin_cases j <;> simp [hx0]
      · change zTypes j = zTypes 1 ↔ _; rw [hzInj.eq_iff]; fin_cases j <;> simp [hx1]
      · change zTypes j = zTypes 2 ↔ _; rw [hzInj.eq_iff]; fin_cases j <;> simp <;> omega
    rw [entityTypeCount_def,
      confirmingCount_congr (q := fun x : ℕ ↦ x % 3 = j.1) fun x _ ↦ hMod x,
      confirmingCount_eq_countP]
    fin_cases j <;> simp [obs, nNat]
  have hn_pos : ∀ j : Fin 3, 0 < nReal j := fun j ↦ by fin_cases j <;> simp [nReal, nNat]
  have hn_nn : ∀ j : Fin 3, 0 ≤ nReal j := fun j ↦ (hn_pos j).le
  have hSumCap : ∑ j : Fin 3, nReal j = 12 := by simp [Fin.sum_univ_three, nReal, nNat]; norm_num
  rcases exists_completeIntegerPool 3 nNat 4 2 with ⟨M, pool, hInt, hComp⟩
  have hM_ne : M ≠ 0 := by
    classical
    have hA0 : IsIntegerAllocationFeasible nNat 4 ![0, 2, 2] :=
      (isIntegerAllocationFeasible_iff nNat 4 ![0, 2, 2]).mpr
        ⟨by simp [Fin.sum_univ_three], fun j ↦ by fin_cases j <;> simp [nNat]⟩
    exact Nat.ne_of_gt <| lt_of_lt_of_le (by omega)
      (le_trans (hComp _ hA0) (by simpa using Finset.card_le_univ (α := Fin M) _))
  have hTB_nat : 2 * 4 ≤ ∑ j : Fin 3, nNat j := by simp [Fin.sum_univ_three, nNat]
  rcases @exists_greedySchedule_of_completeIntegerPool 3 M _ ⟨hM_ne⟩ nNat 4 2 hTB_nat
    pool hInt hComp with ⟨σ, hGreedy⟩
  have hLem2_cum := lemma2_shortTerm_cumulative_bound nNat 4 2 hTB_nat pool hInt hComp σ hGreedy
  have hNe01 : σ 1 ≠ σ 0 := fun hEq ↦ (hGreedy 1 (by omega)).1 (by simp [hEq])
  have hS₀_feas : IsFeasibleCandidateSubset nReal pool 2 {σ 0, σ 1} := by
    refine ⟨Finset.card_pair hNe01.symm, fun j ↦ ?_⟩
    rw [show subsetCumulativeAlloc pool {σ 0, σ 1} j = scheduleCumulativeAlloc pool σ 2 j by
      simp [subsetCumulativeAlloc_def, scheduleCumulativeAlloc_def, Finset.sum_pair hNe01.symm,
        Finset.sum_range_succ]]
    rcases integerPool_schedule_decomp hInt σ 2 with ⟨N, hNEq, _⟩
    exact ⟨by rw [hNEq j]; exact Nat.cast_nonneg _, (hGreedy 1 (by omega)).2.1 j⟩
  rcases exists_isLongTermOptimalSubset nReal 4 pool 2 ⟨_, hS₀_feas⟩ with ⟨SStar, hOpt⟩
  have hReal : relSentenceRealize R (constituentSentence (worldConstituent R)) :=
    (relSentenceRealize_constituentSentence R _).mpr (constituentHolds_worldConstituent R)
  have hNeR : R ∉ ({R'} : Set _) := fun h ↦ by
    have : R 0 0 0 := Or.inl ⟨rfl, rfl⟩
    rw [Set.mem_singleton_iff.mp h] at this; exact this
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [Set.insert_eq, MeasureTheory.measure_union (Set.disjoint_singleton_left.mpr hNeR)
        MeasurableSet.of_discrete, MeasureTheory.Measure.count_singleton,
      MeasureTheory.Measure.count_singleton, one_div, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hProbNe : sentenceProb μ (constituentSentence (worldConstituent R)) ≠ 0 := by
    rw [sentenceProb_def, MeasureTheory.Measure.real_def]
    have hSub : ({R} : Set _) ∩ {R, R'} = {R} := Set.inter_eq_left.mpr (by simp)
    have hSing : (1 / 2 : ENNReal) ≤ μ {R} := by
      simp only [μ, smul_apply, smul_eq_mul,
        MeasureTheory.Measure.restrict_apply MeasurableSet.of_discrete, hSub,
        MeasureTheory.Measure.count_singleton, mul_one, le_rfl]
    have hGe : (1 / 2 : ENNReal) ≤
        μ (sentenceEvent (constituentSentence (worldConstituent R))) :=
      le_trans hSing (MeasureTheory.measure_mono
        (Set.singleton_subset_iff.mpr ((mem_sentenceEvent_iff _ _).mpr hReal)))
    exact ENNReal.toReal_ne_zero.mpr
      ⟨ne_of_gt (lt_of_lt_of_le (by norm_num) hGe), MeasureTheory.measure_ne_top μ _⟩
  refine ⟨inferInstance, hReal, hWidth, ⟨zTypes, hzInj, hImgWC, hCounts⟩,
      sum_inductiveLogicalProb_constituent_eq_one μ (constituentSentence (worldConstituent R))
        (fun _ ↦ trivial) trivial hProbNe,
      inductiveLogicalProb_eq_sum_entailingConstituents μ
        (.constituent (worldConstituent R)) ⊤ (fun _ ↦ trivial) trivial,
      exists_isSCLDOptimalMessage _
        (((Set.finite_singleton _).insert _).sdiff.inter_of_left _)
        ⟨⊤, ⟨by simp, Set.notMem_empty _⟩, by norm_num⟩,
      exists_isMAPHypothesis_inductiveLogicalProb μ (Finset.insert_nonempty _ _) _,
      fun w hw ↦ hintikkaPosterior_pos (by omega) (by omega) (Finset.mem_Icc.mp hw).1
        (by norm_num) (by norm_num) nNat,
      fun w hw ↦ approxPosterior_pos (by omega) (by omega)
        (by have := (Finset.mem_Icc.mp hw).1; omega) (by norm_num) (by norm_num) hn_pos,
      isContinuousAllocationFeasible_continuousWaterFill (B := 4) hn_nn (by norm_num) (by linarith),
      (show ((2 : ℕ) : ℝ) * 4 = 8 by norm_num) ▸
        isContinuousAllocationFeasible_longTermWaterFill hn_nn (by norm_num)
          (by norm_num [hSumCap]),
      shortTerm_cumulative_eq_longTermWaterFill (t := 2) (B := 4) hn_nn (by norm_num)
        (by norm_num [hSumCap]),
      continuousWaterFill_eq_boxSimplexProj_symmetricAllocation (by omega : 1 ≤ 3)
        hn_nn (by norm_num : (0 : ℝ) ≤ 4) (by linarith),
      by rw [longTermWaterFill, show ((2 : ℕ) : ℝ) * 4 = 8 by norm_num]
         exact continuousWaterFill_eq_boxSimplexProj_symmetricAllocation (by omega : 1 ≤ 3)
           hn_nn (by norm_num : (0 : ℝ) ≤ 8) (by linarith),
      ?_, exists_lemma1_waterFill_rounding nNat 4 (by simp [Fin.sum_univ_three, nNat]),
      ⟨M, pool, hInt, hComp, ⟨σ, hGreedy, fun t ht ↦ (hLem2_cum t ht).1, by simpa using
        (lemma2_shortTerm_normalized_rate nNat 4 2 (by omega) hTB_nat
          pool hInt hComp σ hGreedy).1⟩,
        ⟨SStar, hOpt,
          (lemma3_longTerm_optimal_bound_of_complete nNat 4 2 hTB_nat pool hInt hComp hOpt).1⟩⟩⟩
  rw [isContinuousAllocationFeasible_symmetricAllocation_iff (by omega) (by norm_num)]
  intro hAll; have h0 := hAll 0
  simp only [nReal, nNat, Matrix.cons_val_zero] at h0; norm_num at h0

end IntendedDomainNonVacuity

end Papers.arxiv_2508_21755

end
