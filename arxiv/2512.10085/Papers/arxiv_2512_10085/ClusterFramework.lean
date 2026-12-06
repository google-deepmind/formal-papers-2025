module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Abadi, "Large Deviation inequalities for sums of positive correlated variables with
clustering", arXiv:2512.10085, https://arxiv.org/abs/2512.10085. Original paper copyright (c) 2025
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Cluster Framework, $\Psi(q)$-Processes, and MGF Bounds

Canonical measure-theoretic formalization of the stationary sequence-space framework, cluster
decomposition, $\Psi(q)$-correlation condition, recursive moment-generating function (MGF)
inequality, and exponential/MGF polynomial upper and lower bounds from Miguel Abadi,
*Large Deviation inequalities for sums of positive correlated variables with clustering*
(`arXiv:2512.10085v1`).

## Main declarations

- **Shift dynamics and event counting**:
  - `Papers.arxiv_2512_10085.leftShift`, `Papers.arxiv_2512_10085.measurable_leftShift`,
    `Papers.arxiv_2512_10085.leftShift_iterate`.
  - `Papers.arxiv_2512_10085.indEvent`, `Papers.arxiv_2512_10085.measurable_indEvent`.
  - `Papers.arxiv_2512_10085.IsCluster`, `Papers.arxiv_2512_10085.countRange`,
    `Papers.arxiv_2512_10085.countPrefix`,
    `Papers.arxiv_2512_10085.countPrefix_zero`, `Papers.arxiv_2512_10085.countPrefix_succ`,
    `Papers.arxiv_2512_10085.countRange_leftShift`,
    `Papers.arxiv_2512_10085.countRange_mono_left`,
    `Papers.arxiv_2512_10085.countRange_le_countPrefix`,
    `Papers.arxiv_2512_10085.measurable_countRange`,
    `Papers.arxiv_2512_10085.measurable_countPrefix`, `Papers.arxiv_2512_10085.countPrefix_le`.
- **First-cluster stopping time and decomposition**:
  - `Papers.arxiv_2512_10085.HasFiniteCluster`, `Papers.arxiv_2512_10085.clusterEnd`,
    `Papers.arxiv_2512_10085.measurable_clusterEnd`, `Papers.arxiv_2512_10085.clusterEnd_spec`,
    `Papers.arxiv_2512_10085.residualClusterSize`,
    `Papers.arxiv_2512_10085.measurable_residualClusterSize`,
    `Papers.arxiv_2512_10085.countRange_one_eq_residual_add_tail`,
    `Papers.arxiv_2512_10085.countRange_one_le_residual_add_tail`.
- **Conditional MGF, parameters, and $\Psi(q)$-processes**:
  - `Papers.arxiv_2512_10085.residualMGF`, `Papers.arxiv_2512_10085.residualMGF_eq_mgf`,
    `Papers.arxiv_2512_10085.meanResidualCluster`, `Papers.arxiv_2512_10085.thetaParam`,
    `Papers.arxiv_2512_10085.kappaZero`, `Papers.arxiv_2512_10085.kappaOne`.
  - `Papers.arxiv_2512_10085.IsPsiProcessLiteral`, `Papers.arxiv_2512_10085.IsPsiProcess`,
    `Papers.arxiv_2512_10085.cond_exp_countRange_le_of_isPsiProcess`,
    `Papers.arxiv_2512_10085.exp_countPrefix_succ`,
    `Papers.arxiv_2512_10085.exp_countPrefix_recurrence`.
- **MGF polynomial upper and lower bounds**:
  - `Papers.arxiv_2512_10085.exp_sub_one_le_quad`, `Papers.arxiv_2512_10085.exp_mul_le_quad`,
    `Papers.arxiv_2512_10085.exp_mul_le_linear`.
  - `Papers.arxiv_2512_10085.lemma_quartic_a`, `Papers.arxiv_2512_10085.lemma_quartic_b`,
    `Papers.arxiv_2512_10085.lemma_cubic`, `Papers.arxiv_2512_10085.remark_lower_bounds`.
  - `Papers.arxiv_2512_10085.one_half_lt_thetaParam`,
    `Papers.arxiv_2512_10085.meanResidualCluster_nonneg`,
    `Papers.arxiv_2512_10085.kappaZero_nonneg`,
    `Papers.arxiv_2512_10085.meanResidualCluster_le_kappaOne`,
    `Papers.arxiv_2512_10085.kappaOne_eq_integral`,
    `Papers.arxiv_2512_10085.mu1_add_kappaZero_mul_le_kappaOne`.

## Source correspondence

- Section 2.1 (`Framework`, Eq. (1)): `leftShift`, `indEvent`, `IsCluster`,
  `countRange`, `countPrefix`.
- Section 2.2 (`The problem`): `HasFiniteCluster`, `clusterEnd`, `residualClusterSize`,
  `residualMGF`, `IsPsiProcessLiteral`, `IsPsiProcess`.
- Section 3.1 (`Theorems`): `meanResidualCluster`, `thetaParam`, `kappaZero`, `kappaOne`,
  `one_half_lt_thetaParam`.
- Section 4.1 (`Moment generating function`), Lemma 1, Remark 5 after Lemma 1, and Lemma 2:
  `lemma_quartic_a`, `lemma_quartic_b`, `remark_lower_bounds`, `lemma_cubic`.
- Section 4.2 (`Large deviations`), Eq. (10) and recursive MGF inequality:
  `exp_countPrefix_succ`, `countRange_one_le_residual_add_tail`,
  `cond_exp_countRange_le_of_isPsiProcess`, `exp_countPrefix_recurrence`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Set Real
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2512_10085

/-! ### Shift dynamics, indicators, clusters, and counting functions -/

section Dynamics

variable {α : Type*}

/-- Left shift $\sigma : \mathcal{A}^{\mathbb{N}} \to \mathcal{A}^{\mathbb{N}}$ given by
$(\sigma(w))_j = w_{j+1}$. -/
@[expose, nolint defsWithUnderscore]
def leftShift (w : ℕ → α) : ℕ → α := fun j ↦ w (j + 1)

lemma leftShift_def (w : ℕ → α) (j : ℕ) : leftShift w j = w (j + 1) := rfl

@[simp]
lemma leftShift_apply (w : ℕ → α) (j : ℕ) : leftShift w j = w (j + 1) := rfl

@[simp]
lemma leftShift_iterate (k : ℕ) (w : ℕ → α) (j : ℕ) :
    (leftShift^[k] w) j = w (j + k) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, leftShift_apply]; simp only [Nat.add_assoc]

lemma measurable_leftShift [MeasurableSpace α] :
    Measurable (leftShift : (ℕ → α) → (ℕ → α)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (j + 1)

/-- Indicator $I_j(w) = \mathbf{1}_{\sigma^{-j}(A)}(w) \in \{0, 1\}$ of event `A` at time `j`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def indEvent (A : Set (ℕ → α)) (j : ℕ) (w : ℕ → α) : ℕ := by
  classical exact if leftShift^[j] w ∈ A then 1 else 0

lemma indEvent_def (A : Set (ℕ → α)) (j : ℕ) (w : ℕ → α) :
    indEvent A j w = by classical exact if leftShift^[j] w ∈ A then 1 else 0 := rfl

@[simp]
lemma indEvent_eq_one_iff {A : Set (ℕ → α)} {j : ℕ} {w : ℕ → α} :
    indEvent A j w = 1 ↔ leftShift^[j] w ∈ A := by
  classical simp [indEvent]

@[simp]
lemma indEvent_eq_zero_iff {A : Set (ℕ → α)} {j : ℕ} {w : ℕ → α} :
    indEvent A j w = 0 ↔ leftShift^[j] w ∉ A := by
  classical simp [indEvent]

@[simp]
lemma indEvent_zero (A : Set (ℕ → α)) (w : ℕ → α) :
    indEvent A 0 w = by classical exact if w ∈ A then 1 else 0 := by
  classical rfl

@[simp]
lemma indEvent_leftShift (A : Set (ℕ → α)) (j : ℕ) (w : ℕ → α) :
    indEvent A j (leftShift w) = indEvent A (j + 1) w := by
  classical simp only [indEvent, Function.iterate_succ_apply]; rfl

lemma indEvent_leftShift_iterate (A : Set (ℕ → α)) (k j : ℕ) (w : ℕ → α) :
    indEvent A j (leftShift^[k] w) = indEvent A (j + k) w := by
  classical simp [indEvent, ← Function.iterate_add_apply]

lemma indEvent_le_one (A : Set (ℕ → α)) (j : ℕ) (w : ℕ → α) : indEvent A j w ≤ 1 := by
  classical unfold indEvent; split_ifs <;> omega

lemma measurable_indEvent [MeasurableSpace α] {A : Set (ℕ → α)} (hA : MeasurableSet A) (j : ℕ) :
    Measurable (indEvent A j) := by
  classical
  exact measurable_const.ite (hA.preimage (measurable_leftShift.iterate j)) measurable_const

/-- Predicate expressing that `w` has a $q$-cluster of occurrences of `A` between times `m` and
`m'`: `m ≤ m'`, occurrences at `m` and `m'`, a $q$-gap of zeros before `m` (within `ℕ`) and after
`m'`, and every occurrence $j_0 \in [m, m')$ has a subsequent occurrence $j_1 \in (j_0, m']$
within distance $q$. -/
@[expose, nolint defsWithUnderscore]
def IsCluster (A : Set (ℕ → α)) (q m m' : ℕ) (w : ℕ → α) : Prop :=
  m ≤ m' ∧
    indEvent A m w = 1 ∧
    indEvent A m' w = 1 ∧
    (∀ j : ℕ, m - q ≤ j → j < m → indEvent A j w = 0) ∧
    (∀ j ∈ Finset.Icc (m' + 1) (m' + q), indEvent A j w = 0) ∧
    (∀ j₀ ∈ Finset.Ico m m', indEvent A j₀ w = 1 →
      ∃ j₁ ∈ Finset.Ioc j₀ m', j₁ - j₀ ≤ q ∧ indEvent A j₁ w = 1)

lemma isCluster_iff (A : Set (ℕ → α)) (q m m' : ℕ) (w : ℕ → α) :
    IsCluster A q m m' w ↔
      m ≤ m' ∧ indEvent A m w = 1 ∧ indEvent A m' w = 1 ∧
      (∀ j : ℕ, m - q ≤ j → j < m → indEvent A j w = 0) ∧
      (∀ j ∈ Finset.Icc (m' + 1) (m' + q), indEvent A j w = 0) ∧
      (∀ j₀ ∈ Finset.Ico m m', indEvent A j₀ w = 1 →
        ∃ j₁ ∈ Finset.Ioc j₀ m', j₁ - j₀ ≤ q ∧ indEvent A j₁ w = 1) :=
  Iff.rfl

/-- Number of occurrences $N_m^{m'}(w) = \sum_{j=m}^{m'} I_j(w)$ of `A` in $[m, m']$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def countRange (A : Set (ℕ → α)) (m m' : ℕ) (w : ℕ → α) : ℕ :=
  ∑ j ∈ Finset.Icc m m', indEvent A j w

lemma countRange_def (A : Set (ℕ → α)) (m m' : ℕ) (w : ℕ → α) :
    countRange A m m' w = ∑ j ∈ Finset.Icc m m', indEvent A j w := rfl

/-- Prefix count $N_n(w) = \sum_{j=0}^{n-1} I_j(w)$ of occurrences of `A` over `n` steps. -/
@[expose, nolint defsWithUnderscore]
noncomputable def countPrefix (A : Set (ℕ → α)) (n : ℕ) (w : ℕ → α) : ℕ :=
  ∑ j ∈ Finset.range n, indEvent A j w

lemma countPrefix_def (A : Set (ℕ → α)) (n : ℕ) (w : ℕ → α) :
    countPrefix A n w = ∑ j ∈ Finset.range n, indEvent A j w := rfl

@[simp]
lemma countPrefix_zero (A : Set (ℕ → α)) (w : ℕ → α) : countPrefix A 0 w = 0 := by
  simp [countPrefix]

private lemma sum_range_shift_eq_Icc (f : ℕ → ℕ) (a n : ℕ) (han : 1 ≤ a ∨ 1 ≤ n) :
    ∑ k ∈ Finset.range n, f (k + a) = ∑ j ∈ Finset.Icc a (a + n - 1), f j := by
  rcases n with _ | n
  · rcases han with ha | hn
    · rw [Finset.range_zero, Finset.sum_empty, add_zero, Finset.Icc_eq_empty_of_lt (by omega),
        Finset.sum_empty]
    · omega
  · refine Finset.sum_bij (fun k _ ↦ k + a) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - a, by simp only [Finset.mem_range]; omega, by omega⟩

lemma countPrefix_succ (A : Set (ℕ → α)) (n : ℕ) (w : ℕ → α) :
    countPrefix A (n + 1) w = indEvent A 0 w + countRange A 1 n w := by
  unfold countPrefix countRange
  rw [Finset.sum_range_succ', sum_range_shift_eq_Icc (fun j ↦ indEvent A j w) 1 n (Or.inl le_rfl)]
  simp only [Nat.add_comm 1 n, Nat.add_sub_cancel, add_comm]

lemma countRange_eq_zero_of_gt (A : Set (ℕ → α)) {m m' : ℕ} (h : m' < m) (w : ℕ → α) :
    countRange A m m' w = 0 := by
  unfold countRange; rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

lemma countRange_leftShift (A : Set (ℕ → α)) (m m' : ℕ) (w : ℕ → α) :
    countRange A m m' (leftShift w) = countRange A (m + 1) (m' + 1) w := by
  unfold countRange
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    (fun j _ ↦ indEvent_leftShift A j w)
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩

lemma countRange_leftShift_iterate (A : Set (ℕ → α)) (k m m' : ℕ) (w : ℕ → α) :
    countRange A m m' (leftShift^[k] w) = countRange A (m + k) (m' + k) w := by
  induction k generalizing m m' with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', countRange_leftShift, ih]; congr 1 <;> omega

lemma countPrefix_leftShift (A : Set (ℕ → α)) (n : ℕ) (w : ℕ → α) :
    countPrefix A n (leftShift w) = countRange A 1 n w := by
  unfold countPrefix countRange
  simp_rw [indEvent_leftShift]
  rw [sum_range_shift_eq_Icc (fun j ↦ indEvent A j w) 1 n (Or.inl le_rfl)]
  simp only [Nat.add_comm 1 n, Nat.add_sub_cancel]

lemma countPrefix_leftShift_iterate (A : Set (ℕ → α)) (k n : ℕ) (w : ℕ → α) :
    countPrefix A n (leftShift^[k] w) = ∑ j ∈ Finset.range n, indEvent A (j + k) w := by
  unfold countPrefix; refine Finset.sum_congr rfl fun j _ ↦ indEvent_leftShift_iterate A k j w

lemma countRange_eq_countPrefix_leftShift (A : Set (ℕ → α)) {m m' : ℕ} (h : m ≤ m') (w : ℕ → α) :
    countRange A m m' w = countPrefix A (m' - m + 1) (leftShift^[m] w) := by
  rw [countPrefix_leftShift_iterate,
    sum_range_shift_eq_Icc (fun j ↦ indEvent A j w) m (m' - m + 1) (Or.inr (Nat.succ_pos _))]
  unfold countRange
  rw [show m + (m' - m + 1) - 1 = m' by omega]

lemma countRange_mono_left (A : Set (ℕ → α)) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (m' : ℕ) (w : ℕ → α) :
    countRange A m₂ m' w ≤ countRange A m₁ m' w := by
  unfold countRange
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj ⊢; omega

lemma countRange_mono_right (A : Set (ℕ → α)) (m : ℕ) {m₁' m₂' : ℕ} (hm : m₁' ≤ m₂')
    (w : ℕ → α) :
    countRange A m m₁' w ≤ countRange A m m₂' w := by
  unfold countRange
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj ⊢; omega

lemma countPrefix_mono (A : Set (ℕ → α)) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (w : ℕ → α) :
    countPrefix A n₁ w ≤ countPrefix A n₂ w := by
  unfold countPrefix; exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)

lemma countRange_le_countPrefix (A : Set (ℕ → α)) {m n : ℕ} (hmn : 1 ≤ m ∨ 1 ≤ n)
    (w : ℕ → α) :
    countRange A m (n - 1) w ≤ countPrefix A n w := by
  unfold countRange countPrefix
  rcases n with _ | n
  · rcases hmn with hm | hn
    · simp [Finset.Icc_eq_empty_of_lt (show 0 < m from hm)]
    · omega
  · refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    simp only [Finset.mem_Icc, Nat.add_sub_cancel] at hj; simp only [Finset.mem_range]; omega

lemma countRange_one_le_countPrefix (A : Set (ℕ → α)) (n : ℕ) (w : ℕ → α) :
    countRange A 1 (n - 1) w ≤ countPrefix A n w :=
  countRange_le_countPrefix A (Or.inl le_rfl) w

lemma countRange_le (A : Set (ℕ → α)) (m m' : ℕ) (w : ℕ → α) :
    countRange A m m' w ≤ (Finset.Icc m m').card := by
  calc
    countRange A m m' w ≤ ∑ _j ∈ Finset.Icc m m', (1 : ℕ) :=
      Finset.sum_le_sum fun j _ ↦ indEvent_le_one A j w
    _ = (Finset.Icc m m').card := by simp

lemma countPrefix_le (A : Set (ℕ → α)) (n : ℕ) (w : ℕ → α) : countPrefix A n w ≤ n := by
  calc
    countPrefix A n w ≤ ∑ _j ∈ Finset.range n, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ ↦ indEvent_le_one A j w
    _ = n := by simp

lemma measurable_countRange [MeasurableSpace α] {A : Set (ℕ → α)} (hA : MeasurableSet A)
    (m m' : ℕ) : Measurable (countRange A m m') :=
  Finset.measurable_sum _ fun j _ ↦ measurable_indEvent hA j

lemma measurable_countPrefix [MeasurableSpace α] {A : Set (ℕ → α)} (hA : MeasurableSet A)
    (n : ℕ) : Measurable (countPrefix A n) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_indEvent hA j

/-! ### First-cluster stopping time and decomposition -/

/-- Predicate that the first $q$-cluster terminates at some finite time $j_0 \in \mathbb{N}$:
$I_{j_0}(w) = 1$ and $I_j(w) = 0$ for all $j \in [j_0 + 1, j_0 + q]$. -/
@[expose, nolint defsWithUnderscore]
def HasFiniteCluster (A : Set (ℕ → α)) (q : ℕ) (w : ℕ → α) : Prop :=
  ∃ j₀ : ℕ, indEvent A j₀ w = 1 ∧ ∀ j ∈ Finset.Icc (j₀ + 1) (j₀ + q), indEvent A j w = 0

lemma hasFiniteCluster_iff (A : Set (ℕ → α)) (q : ℕ) (w : ℕ → α) :
    HasFiniteCluster A q w ↔
      ∃ j₀ : ℕ, indEvent A j₀ w = 1 ∧ ∀ j ∈ Finset.Icc (j₀ + 1) (j₀ + q), indEvent A j w = 0 :=
  Iff.rfl

private def isClusterEndAt (A : Set (ℕ → α)) (q j₀ : ℕ) (w : ℕ → α) : Prop :=
  indEvent A j₀ w = 1 ∧ ∀ j ∈ Finset.Icc (j₀ + 1) (j₀ + q), indEvent A j w = 0

/-- End $\tau(w) = \inf \{ j_0 \in \mathbb{N} \mid I_{j_0}(w) = 1 \wedge
\forall j \in [j_0+1, j_0+q], I_j(w) = 0 \}$ of the first $q$-cluster (defaulting to `0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def clusterEnd (A : Set (ℕ → α)) (q : ℕ) (w : ℕ → α) : ℕ := by
  classical exact if h : HasFiniteCluster A q w then Nat.find h else 0

lemma clusterEnd_def (A : Set (ℕ → α)) (q : ℕ) (w : ℕ → α) :
    clusterEnd A q w = by classical exact if h : HasFiniteCluster A q w then Nat.find h else 0 :=
  rfl

lemma clusterEnd_spec {A : Set (ℕ → α)} {q : ℕ} {w : ℕ → α} (h : HasFiniteCluster A q w) :
    indEvent A (clusterEnd A q w) w = 1 ∧
      (∀ j ∈ Finset.Icc (clusterEnd A q w + 1) (clusterEnd A q w + q), indEvent A j w = 0) ∧
      ∀ k < clusterEnd A q w,
        ¬ (indEvent A k w = 1 ∧ ∀ j ∈ Finset.Icc (k + 1) (k + q), indEvent A j w = 0) := by
  classical
  have hval : clusterEnd A q w = Nat.find h := by simp [clusterEnd, h]
  rw [hval]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk ↦ Nat.find_min h hk⟩

lemma clusterEnd_of_not_hasFiniteCluster {A : Set (ℕ → α)} {q : ℕ} {w : ℕ → α}
    (h : ¬ HasFiniteCluster A q w) : clusterEnd A q w = 0 := by
  classical simp [clusterEnd, h]

private lemma measurableSet_isClusterEndAt [MeasurableSpace α] {A : Set (ℕ → α)}
    (hA : MeasurableSet A) (q j₀ : ℕ) :
    MeasurableSet {w : ℕ → α | isClusterEndAt A q j₀ w} := by
  have h1 : MeasurableSet {w : ℕ → α | indEvent A j₀ w = 1} :=
    measurableSet_eq_fun (measurable_indEvent hA j₀) measurable_const
  have h2 : MeasurableSet {w : ℕ → α | ∀ j ∈ Finset.Icc (j₀ + 1) (j₀ + q), indEvent A j w = 0} := by
    have : {w : ℕ → α | ∀ j ∈ Finset.Icc (j₀ + 1) (j₀ + q), indEvent A j w = 0} =
        ⋂ j ∈ Finset.Icc (j₀ + 1) (j₀ + q), {w : ℕ → α | indEvent A j w = 0} := by
      ext w; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_eq_fun (measurable_indEvent hA j) measurable_const
  exact h1.inter h2

lemma measurableSet_hasFiniteCluster [MeasurableSpace α] {A : Set (ℕ → α)} (hA : MeasurableSet A)
    (q : ℕ) : MeasurableSet {w : ℕ → α | HasFiniteCluster A q w} := by
  have : {w : ℕ → α | HasFiniteCluster A q w} =
      ⋃ j₀ : ℕ, {w : ℕ → α | isClusterEndAt A q j₀ w} := by
    ext w; simp [HasFiniteCluster, isClusterEndAt]
  rw [this]
  exact MeasurableSet.iUnion fun j₀ ↦ measurableSet_isClusterEndAt hA q j₀

lemma measurable_clusterEnd [MeasurableSpace α] {A : Set (ℕ → α)} (hA : MeasurableSet A) (q : ℕ) :
    Measurable (clusterEnd A q) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : clusterEnd A q ⁻¹' {k} =
      if k = 0 then
        {w : ℕ → α | isClusterEndAt A q 0 w} ∪ {w : ℕ → α | HasFiniteCluster A q w}ᶜ
      else
        {w : ℕ → α | isClusterEndAt A q k w} ∩
          ⋂ j < k, {w : ℕ → α | isClusterEndAt A q j w}ᶜ := by
    classical
    split_ifs with hk
    · subst hk; ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      by_cases hw : HasFiniteCluster A q w
      · constructor
        · intro h0; left; have hspec := clusterEnd_spec hw; rw [h0] at hspec
          exact ⟨hspec.1, hspec.2.1⟩
        · rintro (h0 | hnot)
          · have hspec := clusterEnd_spec hw; by_contra hne
            exact hspec.2.2 0 (Nat.pos_of_ne_zero hne) h0
          · exact False.elim (hnot hw)
      · simp [clusterEnd_of_not_hasFiniteCluster hw, hw]
    · ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro heq
        have hw : HasFiniteCluster A q w := by
          by_contra hnot; have := clusterEnd_of_not_hasFiniteCluster hnot; omega
        have hspec := clusterEnd_spec hw; rw [heq] at hspec
        exact ⟨⟨hspec.1, hspec.2.1⟩, fun j hj ↦ hspec.2.2 j hj⟩
      · rintro ⟨hk_end, hmin⟩
        have hspec := clusterEnd_spec ⟨k, hk_end.1, hk_end.2⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin (clusterEnd A q w) hlt ⟨hspec.1, hspec.2.1⟩
        · exact hspec.2.2 k hgt hk_end
  rw [hpre]
  split_ifs
  · exact (measurableSet_isClusterEndAt hA q 0).union (measurableSet_hasFiniteCluster hA q).compl
  · exact (measurableSet_isClusterEndAt hA q k).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_isClusterEndAt hA q j).compl)

/-- Residual cluster size $N_1^{\tau}(w)$: number of further occurrences of `A` in the first
cluster after time `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def residualClusterSize (A : Set (ℕ → α)) (q : ℕ) (w : ℕ → α) : ℕ :=
  countRange A 1 (clusterEnd A q w) w

lemma residualClusterSize_def (A : Set (ℕ → α)) (q : ℕ) (w : ℕ → α) :
    residualClusterSize A q w = countRange A 1 (clusterEnd A q w) w := rfl

lemma measurable_residualClusterSize [MeasurableSpace α] {A : Set (ℕ → α)} (hA : MeasurableSet A)
    (q : ℕ) : Measurable (residualClusterSize A q) := by
  refine measurable_to_countable' fun r ↦ ?_
  have hpre : residualClusterSize A q ⁻¹' {r} =
      ⋃ a : ℕ, ({w : ℕ → α | clusterEnd A q w = a} ∩ {w : ℕ → α | countRange A 1 a w = r}) := by
    ext w; simp [residualClusterSize]
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    (measurableSet_eq_fun (measurable_clusterEnd hA q) measurable_const).inter
      (measurableSet_eq_fun (measurable_countRange hA 1 a) measurable_const)

/-- Exact cluster decomposition $N_1^{n-1}(w) = N_1^{\tau(w)}(w) + N_{\tau(w)+q+1}^{n-1}(w)$
when the first cluster ends before time $n$. -/
lemma countRange_one_eq_residual_add_tail {A : Set (ℕ → α)} {q n : ℕ} {w : ℕ → α}
    (hfin : HasFiniteCluster A q w) (hlt : clusterEnd A q w < n) :
    countRange A 1 (n - 1) w =
      residualClusterSize A q w + countRange A (clusterEnd A q w + q + 1) (n - 1) w := by
  set τ := clusterEnd A q w with hτ_def
  have hgap : ∀ j ∈ Finset.Icc (τ + 1) (τ + q), indEvent A j w = 0 :=
    (clusterEnd_spec hfin).2.1
  unfold residualClusterSize countRange; rw [← hτ_def]
  have hdisj : Disjoint (Finset.Icc 1 τ) (Finset.Icc (τ + q + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
  rw [← Finset.sum_union hdisj]; symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj; simp only [Finset.mem_union, Finset.mem_Icc] at hj ⊢; omega
  · intro j hj hnot
    simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_union, Finset.mem_Icc, not_or] at hnot
    exact hgap j (by simp only [Finset.mem_Icc]; omega)

/-- Cluster decomposition inequality $N_1^{n-1}(w) \le N_1^{\tau(w)}(w) + N_{\tau(w)+q+1}^{n-1}(w)$
for every $n \in \mathbb{N}$ whenever the first cluster is finite. -/
lemma countRange_one_le_residual_add_tail {A : Set (ℕ → α)} {q : ℕ} {w : ℕ → α}
    (hfin : HasFiniteCluster A q w) (n : ℕ) :
    countRange A 1 (n - 1) w ≤
      residualClusterSize A q w + countRange A (clusterEnd A q w + q + 1) (n - 1) w := by
  by_cases hlt : clusterEnd A q w < n
  · exact (countRange_one_eq_residual_add_tail hfin hlt).le
  · exact (countRange_mono_right A 1 (by omega) w).trans (Nat.le_add_right _ _)

end Dynamics

/-! ### Conditional MGF, parameters, and $\Psi(q)$-processes -/

section MeasureAndPsi

variable {α : Type*} [MeasurableSpace α]

/-- Moment generating function $M(\lambda) = \mathbb{E}[e^{\lambda N_1^\tau} \mid I_0 = 1]$ of the
residual cluster size conditioned on `A`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def residualMGF (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ)
    (lam : ℝ) : ℝ :=
  ∫ w, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂(P[|A])

lemma residualMGF_def (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (lam : ℝ) :
    residualMGF P A q lam = ∫ w, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂(P[|A]) := rfl

/-- Connection between `residualMGF` and Mathlib's `ProbabilityTheory.mgf`. -/
lemma residualMGF_eq_mgf (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (lam : ℝ) :
    residualMGF P A q lam = mgf (fun w ↦ (residualClusterSize A q w : ℝ)) (P[|A]) lam := rfl

/-- Mean residual cluster size $\mu_1 = \mathbb{E}[N_1^\tau \mid I_0 = 1]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanResidualCluster (P : Measure (ℕ → α)) (A : Set (ℕ → α))
    (q : ℕ) : ℝ :=
  ∫ w, (residualClusterSize A q w : ℝ) ∂(P[|A])

lemma meanResidualCluster_def (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) :
    meanResidualCluster P A q = ∫ w, (residualClusterSize A q w : ℝ) ∂(P[|A]) := rfl

/-- Exponential quadratic bound parameter $\theta(\lambda_0) = (e^{\lambda_0} - 1 - \lambda_0) /
\lambda_0^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thetaParam (lam0 : ℝ) : ℝ :=
  (Real.exp lam0 - 1 - lam0) / lam0 ^ 2

lemma thetaParam_def (lam0 : ℝ) :
    thetaParam lam0 = (Real.exp lam0 - 1 - lam0) / lam0 ^ 2 := rfl

/-- Quadratic residual-MGF parameter
$\kappa_0(\lambda_0) = (M(\lambda_0) - 1 - \lambda_0 \mu_1) / \lambda_0^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kappaZero (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ)
    (lam0 : ℝ) : ℝ :=
  (residualMGF P A q lam0 - 1 - lam0 * meanResidualCluster P A q) / lam0 ^ 2

lemma kappaZero_def (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (lam0 : ℝ) :
    kappaZero P A q lam0 =
      (residualMGF P A q lam0 - 1 - lam0 * meanResidualCluster P A q) / lam0 ^ 2 := rfl

/-- Linear residual-MGF parameter $\kappa_1(\lambda_0) = (M(\lambda_0) - 1) / \lambda_0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kappaOne (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ)
    (lam0 : ℝ) : ℝ :=
  (residualMGF P A q lam0 - 1) / lam0

lemma kappaOne_def (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (lam0 : ℝ) :
    kappaOne P A q lam0 = (residualMGF P A q lam0 - 1) / lam0 := rfl

/-- Literal $\Psi(q)$-process inequality with random stopping time $\tau$ in the unconditional
tail probability. -/
@[expose, nolint defsWithUnderscore]
def IsPsiProcessLiteral (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ)
    (ψ : ℝ) : Prop :=
  0 < ψ ∧ ∀ (n r s : ℕ),
    P.real (A ∩ {w | residualClusterSize A q w = r} ∩
      {w | countRange A (clusterEnd A q w + q + 1) (n - 1) w = s}) ≤
    ψ * P.real (A ∩ {w | residualClusterSize A q w = r}) *
      P.real {w | countRange A (clusterEnd A q w + q + 1) (n - 1) w = s}

lemma isPsiProcessLiteral_iff (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ : ℝ) :
    IsPsiProcessLiteral P A q ψ ↔
      0 < ψ ∧ ∀ (n r s : ℕ),
        P.real (A ∩ {w | residualClusterSize A q w = r} ∩
          {w | countRange A (clusterEnd A q w + q + 1) (n - 1) w = s}) ≤
        ψ * P.real (A ∩ {w | residualClusterSize A q w = r}) *
          P.real {w | countRange A (clusterEnd A q w + q + 1) (n - 1) w = s} :=
  Iff.rfl

/-- Fixed-time $\Psi(q)$-process correlation bound, conditioning on the cluster end $\tau = a$
and residual count $N_1^a = r$ before the $q$-gap separating them from $N_{a+q+1}^{n-1} = s$. -/
@[expose, nolint defsWithUnderscore]
def IsPsiProcess (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ : ℝ) : Prop :=
  0 < ψ ∧ ∀ (n a r s : ℕ),
    P.real (A ∩ {w | clusterEnd A q w = a} ∩ {w | countRange A 1 a w = r} ∩
      {w | countRange A (a + q + 1) (n - 1) w = s}) ≤
    ψ * P.real (A ∩ {w | clusterEnd A q w = a} ∩ {w | countRange A 1 a w = r}) *
      P.real {w | countRange A (a + q + 1) (n - 1) w = s}

lemma isPsiProcess_iff (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ : ℝ) :
    IsPsiProcess P A q ψ ↔
      0 < ψ ∧ ∀ (n a r s : ℕ),
        P.real (A ∩ {w | clusterEnd A q w = a} ∩ {w | countRange A 1 a w = r} ∩
          {w | countRange A (a + q + 1) (n - 1) w = s}) ≤
        ψ * P.real (A ∩ {w | clusterEnd A q w = a} ∩ {w | countRange A 1 a w = r}) *
          P.real {w | countRange A (a + q + 1) (n - 1) w = s} :=
  Iff.rfl

private lemma measure_ne_zero_of_real_pos {P : Measure (ℕ → α)} {A : Set (ℕ → α)}
    (hApos : 0 < P.real A) : P A ≠ 0 := by
  intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hApos; exact lt_irrefl 0 hApos

private lemma isProbabilityMeasure_cond {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hApos : 0 < P.real A) : IsProbabilityMeasure (P[|A]) :=
  cond_isProbabilityMeasure (measure_ne_zero_of_real_pos hApos)

private lemma integral_cond_eq {P : Measure (ℕ → α)}
    {A : Set (ℕ → α)} (f : (ℕ → α) → ℝ) :
    ∫ w, f w ∂(P[|A]) = (P.real A)⁻¹ * ∫ w in A, f w ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, Measure.real,
    ENNReal.toReal_inv]

private lemma measurable_natCast_comp {f : (ℕ → α) → ℕ} (hf : Measurable f) :
    Measurable (fun w ↦ (f w : ℝ)) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hf

private lemma integrable_exp_nat_bounded {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    {f : (ℕ → α) → ℕ} (hf : Measurable f) (M : ℕ) (hbound : ∀ w, f w ≤ M) (lam : ℝ) :
    Integrable (fun w ↦ Real.exp (lam * (f w : ℝ))) P := by
  have hmeas : Measurable (fun w ↦ Real.exp (lam * (f w : ℝ))) :=
    (measurable_const.mul (measurable_natCast_comp hf)).exp
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|lam| * (M : ℝ)))
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  calc
    lam * (f w : ℝ) ≤ |lam| * (f w : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) (Nat.cast_nonneg _)
    _ ≤ |lam| * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hbound w)) (abs_nonneg lam)

private lemma integral_exp_countPrefix_shift {P : Measure (ℕ → α)}
    (hstat : MeasurePreserving leftShift P P) {A : Set (ℕ → α)} (hA : MeasurableSet A)
    (k n : ℕ) (lam : ℝ) :
    ∫ w, Real.exp (lam * (countPrefix A n (leftShift^[k] w) : ℝ)) ∂P =
      ∫ w, Real.exp (lam * (countPrefix A n w : ℝ)) ∂P := by
  have hk : MeasurePreserving (leftShift^[k]) P P := hstat.iterate k
  have hmeas : Measurable (fun w ↦ Real.exp (lam * (countPrefix A n w : ℝ))) :=
    (measurable_const.mul (measurable_natCast_comp (measurable_countPrefix hA n))).exp
  have hmap := integral_map (μ := P) hk.measurable.aemeasurable hmeas.aestronglyMeasurable
  rw [hk.map_eq] at hmap
  exact hmap.symm

private lemma integral_exp_countRange_tail_le {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P) {A : Set (ℕ → α)} (hA : MeasurableSet A)
    {q n a : ℕ} (hq : 1 ≤ q) (hn : q ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ w, Real.exp (lam * (countRange A (a + q + 1) (n - 1) w : ℝ)) ∂P ≤
      ∫ w, Real.exp (lam * (countPrefix A (n - q) w : ℝ)) ∂P := by
  have hint_prefix := integrable_exp_nat_bounded (P := P) (measurable_countPrefix hA (n - q))
    (n - q) (countPrefix_le A (n - q)) lam
  by_cases hlt : q + 1 ≤ n - 1
  · have hmono : ∀ w, Real.exp (lam * (countRange A (a + q + 1) (n - 1) w : ℝ)) ≤
        Real.exp (lam * (countPrefix A (n - q) (leftShift^[q + 1] w) : ℝ)) := fun w ↦ by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hlam)
      calc
        countRange A (a + q + 1) (n - 1) w ≤ countRange A (q + 1) (n - 1) w :=
          countRange_mono_left A (by omega) (n - 1) w
        _ = countPrefix A ((n - 1) - (q + 1) + 1) (leftShift^[q + 1] w) :=
          countRange_eq_countPrefix_leftShift A hlt w
        _ ≤ countPrefix A (n - q) (leftShift^[q + 1] w) :=
          countPrefix_mono A (by omega) (leftShift^[q + 1] w)
    have hint_lhs := integrable_exp_nat_bounded (P := P)
      (measurable_countRange hA (a + q + 1) (n - 1)) _ (countRange_le A _ _) lam
    have hint_rhs := integrable_exp_nat_bounded (P := P)
      ((measurable_countPrefix hA (n - q)).comp (measurable_leftShift.iterate (q + 1)))
      (n - q) (fun w ↦ countPrefix_le A (n - q) _) lam
    calc
      ∫ w, Real.exp (lam * (countRange A (a + q + 1) (n - 1) w : ℝ)) ∂P
          ≤ ∫ w, Real.exp (lam * (countPrefix A (n - q) (leftShift^[q + 1] w) : ℝ)) ∂P :=
        integral_mono hint_lhs hint_rhs hmono
      _ = ∫ w, Real.exp (lam * (countPrefix A (n - q) w : ℝ)) ∂P :=
        integral_exp_countPrefix_shift hstat hA (q + 1) (n - q) lam
  · have hzero : ∀ w, countRange A (a + q + 1) (n - 1) w = 0 := fun w ↦
      countRange_eq_zero_of_gt A (by omega) w
    simp_rw [hzero, Nat.cast_zero, mul_zero, Real.exp_zero]
    have h1 : (1 : ℝ) = ∫ _w, (1 : ℝ) ∂P := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    calc
      ∫ _w, (1 : ℝ) ∂P ≤ ∫ w, Real.exp (lam * (countPrefix A (n - q) w : ℝ)) ∂P :=
        integral_mono (integrable_const 1) hint_prefix fun w ↦
          Real.one_le_exp (mul_nonneg hlam (Nat.cast_nonneg _))

private lemma integral_set_nat_eq_sum {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    {S : Set (ℕ → α)} (hS : MeasurableSet S) {f : (ℕ → α) → ℕ} (hf : Measurable f)
    {M : ℕ} (hbound : ∀ w ∈ S, f w ≤ M) (g : ℕ → ℝ) :
    ∫ w in S, g (f w) ∂P = ∑ k ∈ Finset.range (M + 1), g k * P.real (S ∩ {w | f w = k}) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ)
      (fun k ↦ S ∩ {w | f w = k}) := fun _ _ _ _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro w hwi hwj; exact hij (hwi.2.symm.trans hwj.2)
  have hunion : S = ⋃ k ∈ Finset.range (M + 1), (S ∩ {w | f w = k}) := by
    ext w; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨fun hw ↦ ⟨f w, Nat.lt_succ_of_le (hbound w hw), hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
  have hmeas_piece : ∀ k ∈ Finset.range (M + 1), MeasurableSet (S ∩ {w | f w = k}) := fun k _ ↦
    hS.inter (measurableSet_eq_fun hf measurable_const)
  have hcongr : ∀ k, Set.EqOn (fun w ↦ g (f w)) (fun _ ↦ g k) (S ∩ {w | f w = k}) := by
    intro k w hw; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hw; simp [hw.2]
  have hint_piece : ∀ k ∈ Finset.range (M + 1),
      IntegrableOn (fun w ↦ g (f w)) (S ∩ {w | f w = k}) P := fun k hk ↦
    (integrableOn_const (C := g k) (hs := measure_ne_top P _)).congr_fun
      (fun w hw ↦ (hcongr k hw).symm) (hmeas_piece k hk)
  conv_lhs => rw [hunion]
  rw [integral_biUnion_finset _ hmeas_piece hdisj hint_piece]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [setIntegral_congr_fun (hmeas_piece k hk) (hcongr k), setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_set_add_exp_eq_sum {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    {S : Set (ℕ → α)} (hS : MeasurableSet S) {f₁ f₂ : (ℕ → α) → ℕ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {M₁ M₂ : ℕ}
    (hb₁ : ∀ w ∈ S, f₁ w ≤ M₁) (hb₂ : ∀ w ∈ S, f₂ w ≤ M₂) (lam : ℝ) :
    ∫ w in S, Real.exp (lam * ((f₁ w + f₂ w : ℕ) : ℝ)) ∂P =
      ∑ r ∈ Finset.range (M₁ + 1), ∑ s ∈ Finset.range (M₂ + 1),
        Real.exp (lam * (r : ℝ)) * Real.exp (lam * (s : ℝ)) *
          P.real (S ∩ {w | f₁ w = r} ∩ {w | f₂ w = s}) := by
  have hdisj₁ : Set.PairwiseDisjoint (↑(Finset.range (M₁ + 1)) : Set ℕ)
      (fun r ↦ S ∩ {w | f₁ w = r}) := fun _ _ _ _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro w hwi hwj; exact hij (hwi.2.symm.trans hwj.2)
  have hunion₁ : S = ⋃ r ∈ Finset.range (M₁ + 1), (S ∩ {w | f₁ w = r}) := by
    ext w; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨fun hw ↦ ⟨f₁ w, Nat.lt_succ_of_le (hb₁ w hw), hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
  have hmeas₁ : ∀ r ∈ Finset.range (M₁ + 1), MeasurableSet (S ∩ {w | f₁ w = r}) := fun r _ ↦
    hS.inter (measurableSet_eq_fun hf₁ measurable_const)
  have hint_all : IntegrableOn (fun w ↦ Real.exp (lam * ((f₁ w + f₂ w : ℕ) : ℝ))) S P := by
    have hmeas : Measurable (fun w ↦ Real.exp (lam * ((f₁ w + f₂ w : ℕ) : ℝ))) :=
      (measurable_const.mul (measurable_natCast_comp (hf₁.add hf₂))).exp
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (|lam| * ((M₁ + M₂ : ℕ) : ℝ))) ?_
    filter_upwards [ae_restrict_mem hS] with w hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    calc
      lam * ((f₁ w + f₂ w : ℕ) : ℝ) ≤ |lam| * ((f₁ w + f₂ w : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self lam) (Nat.cast_nonneg _)
      _ ≤ |lam| * ((M₁ + M₂ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add (hb₁ w hw) (hb₂ w hw)))
          (abs_nonneg lam)
  conv_lhs => rw [hunion₁]
  rw [integral_biUnion_finset _ hmeas₁ hdisj₁ (fun r _ ↦ hint_all.mono_set Set.inter_subset_left)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hcongr : Set.EqOn (fun w ↦ Real.exp (lam * ((f₁ w + f₂ w : ℕ) : ℝ)))
      (fun w ↦ Real.exp (lam * (r : ℝ)) * Real.exp (lam * (f₂ w : ℝ)))
      (S ∩ {w | f₁ w = r}) := by
    intro w hw; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hw; dsimp only
    rw [hw.2, Nat.cast_add, mul_add, Real.exp_add]
  rw [setIntegral_congr_fun (hmeas₁ r hr) hcongr,
    integral_set_nat_eq_sum (hmeas₁ r hr) hf₂ (fun w hw ↦ hb₂ w hw.1)
      (fun s ↦ Real.exp (lam * (r : ℝ)) * Real.exp (lam * (s : ℝ)))]

/-- MGF decoupling theorem under the fixed-time $\Psi(q)$-process condition: for $q \ge 1$,
$n \ge q$, and $\lambda \ge 0$,
$\mathbb{E}[e^{\lambda N_1^{n-1}} \mid A] \le \psi \cdot M(\lambda) \cdot
\mathbb{E}[e^{\lambda N_{n-q}}]$. -/
theorem cond_exp_countRange_le_of_isPsiProcess
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} (hq : 1 ≤ q) {ψ : ℝ} (hpsi : IsPsiProcess P A q ψ)
    (hfin : ∀ᵐ w ∂(P[|A]), HasFiniteCluster A q w)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hintM : Integrable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) (P[|A]))
    {n : ℕ} (hn : q ≤ n) :
    ∫ w, Real.exp (lam * (countRange A 1 (n - 1) w : ℝ)) ∂(P[|A]) ≤
      ψ * residualMGF P A q lam * ∫ w, Real.exp (lam * (countPrefix A (n - q) w : ℝ)) ∂P := by
  have _ : IsProbabilityMeasure (P[|A]) := isProbabilityMeasure_cond hApos
  set E_tail := ∫ w, Real.exp (lam * (countPrefix A (n - q) w : ℝ)) ∂P
  have hmeas_tail : Measurable (fun w ↦ countRange A (clusterEnd A q w + q + 1) (n - 1) w) := by
    refine measurable_to_countable' fun s ↦ ?_
    have hpre : (fun w ↦ countRange A (clusterEnd A q w + q + 1) (n - 1) w) ⁻¹' {s} =
        ⋃ a : ℕ, ({w | clusterEnd A q w = a} ∩
          {w | countRange A (a + q + 1) (n - 1) w = s}) := by ext w; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦
      (measurableSet_eq_fun (measurable_clusterEnd hA q) measurable_const).inter
        (measurableSet_eq_fun (measurable_countRange hA (a + q + 1) (n - 1)) measurable_const)
  have hmeas_sum : Measurable (fun w ↦ Real.exp (lam * ((residualClusterSize A q w +
      countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ))) :=
    (measurable_const.mul
      (measurable_natCast_comp ((measurable_residualClusterSize hA q).add hmeas_tail))).exp
  have hbound_sum : ∀ {μ : Measure (ℕ → α)},
      Integrable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) μ →
      Integrable (fun w ↦ Real.exp (lam * ((residualClusterSize A q w +
        countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ))) μ := by
    intro μ hμ
    refine (hμ.const_mul (Real.exp (lam * (n : ℝ)))).mono' hmeas_sum.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Nat.cast_add, mul_add, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((countRange_le_countPrefix A (Or.inl (by omega)) w).trans
        (countPrefix_le A n w))) hlam)) (Real.exp_nonneg _)
  have hstep1 :
      ∫ w, Real.exp (lam * (countRange A 1 (n - 1) w : ℝ)) ∂(P[|A]) ≤
        ∫ w, Real.exp (lam * ((residualClusterSize A q w +
          countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ)) ∂(P[|A]) := by
    refine integral_mono_ae
      (integrable_exp_nat_bounded (measurable_countRange hA 1 (n - 1)) _ (countRange_le A _ _) lam)
      (hbound_sum hintM) ?_
    filter_upwards [hfin] with w hw
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (countRange_one_le_residual_add_tail hw n)) hlam)
  have hmeas_end : ∀ a : ℕ, MeasurableSet (A ∩ {w | clusterEnd A q w = a}) := fun a ↦
    hA.inter (measurableSet_eq_fun (measurable_clusterEnd hA q) measurable_const)
  have hdisj_end : Pairwise (fun a b ↦ Disjoint (A ∩ {w | clusterEnd A q w = a})
      (A ∩ {w | clusterEnd A q w = b})) := fun a b hab ↦ by
    dsimp only; rw [Set.disjoint_left]; intro w hwa hwb; exact hab (hwa.2.symm.trans hwb.2)
  have hunion_end : A = ⋃ a : ℕ, (A ∩ {w | clusterEnd A q w = a}) := by ext w; simp
  have hintM_A : IntegrableOn (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) A P := by
    rw [ProbabilityTheory.cond] at hintM
    exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top P A))
      (ENNReal.inv_ne_top.mpr (measure_ne_zero_of_real_pos hApos))).mp hintM
  have hint_sum_A := hbound_sum hintM_A
  have hpiece : ∀ a : ℕ,
      ∫ w in A ∩ {w | clusterEnd A q w = a},
          Real.exp (lam * ((residualClusterSize A q w +
            countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ)) ∂P ≤
        ψ * E_tail *
          ∫ w in A ∩ {w | clusterEnd A q w = a},
            Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂P := by
    intro a
    set Sa := A ∩ {w | clusterEnd A q w = a} with hSa_def
    have hSa : MeasurableSet Sa := hmeas_end a
    have hcongr_lhs : Set.EqOn
        (fun w ↦ Real.exp (lam * ((residualClusterSize A q w +
          countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ)))
        (fun w ↦ Real.exp (lam * ((countRange A 1 a w +
          countRange A (a + q + 1) (n - 1) w : ℕ) : ℝ))) Sa := fun w hw ↦ by
      simp only [hSa_def, Set.mem_inter_iff, Set.mem_ofPred_eq] at hw
      simp [residualClusterSize, hw.2]
    have hcongr_rhs : Set.EqOn
        (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ)))
        (fun w ↦ Real.exp (lam * (countRange A 1 a w : ℝ))) Sa := fun w hw ↦ by
      simp only [hSa_def, Set.mem_inter_iff, Set.mem_ofPred_eq] at hw
      simp [residualClusterSize, hw.2]
    rw [setIntegral_congr_fun hSa hcongr_lhs, setIntegral_congr_fun hSa hcongr_rhs]
    have hb1 : ∀ w ∈ Sa, countRange A 1 a w ≤ a := fun w _ ↦
      (countRange_le A 1 a w).trans (by simp)
    have hb2 : ∀ w ∈ Sa, countRange A (a + q + 1) (n - 1) w ≤ n := fun w _ ↦
      (countRange_le_countPrefix A (Or.inl (by omega)) w).trans (countPrefix_le A n w)
    rw [integral_set_add_exp_eq_sum hSa (measurable_countRange hA 1 a)
      (measurable_countRange hA (a + q + 1) (n - 1)) hb1 hb2 lam,
      integral_set_nat_eq_sum hSa (measurable_countRange hA 1 a) hb1
        (fun r ↦ Real.exp (lam * (r : ℝ)))]
    have htail_le :
        ∑ s ∈ Finset.range (n + 1),
            Real.exp (lam * (s : ℝ)) *
              P.real {w | countRange A (a + q + 1) (n - 1) w = s} ≤ E_tail := by
      have h := integral_set_nat_eq_sum (P := P) MeasurableSet.univ
        (measurable_countRange hA (a + q + 1) (n - 1)) (M := n)
        (fun w _ ↦ (countRange_le_countPrefix A (Or.inl (by omega)) w).trans (countPrefix_le A n w))
        (fun s ↦ Real.exp (lam * (s : ℝ)))
      rw [setIntegral_univ] at h
      simp only [Set.univ_inter] at h
      rw [← h]
      exact integral_exp_countRange_tail_le hstat hA hq hn hlam
    calc
      ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (n + 1),
          Real.exp (lam * (r : ℝ)) * Real.exp (lam * (s : ℝ)) *
            P.real (Sa ∩ {w | countRange A 1 a w = r} ∩
              {w | countRange A (a + q + 1) (n - 1) w = s})
          ≤ ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (n + 1),
              Real.exp (lam * (r : ℝ)) * Real.exp (lam * (s : ℝ)) *
                (ψ * P.real (Sa ∩ {w | countRange A 1 a w = r}) *
                  P.real {w | countRange A (a + q + 1) (n - 1) w = s}) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hpsi.2 n a r s)
            (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = ψ * (∑ s ∈ Finset.range (n + 1),
            Real.exp (lam * (s : ℝ)) *
              P.real {w | countRange A (a + q + 1) (n - 1) w = s}) *
            (∑ r ∈ Finset.range (a + 1),
              Real.exp (lam * (r : ℝ)) * P.real (Sa ∩ {w | countRange A 1 a w = r})) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ψ * E_tail *
            (∑ r ∈ Finset.range (a + 1),
              Real.exp (lam * (r : ℝ)) * P.real (Sa ∩ {w | countRange A 1 a w = r})) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail_le hpsi.1.le)
          (Finset.sum_nonneg fun r _ ↦ mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  have hsum_lhs : HasSum
      (fun a : ℕ ↦ ∫ w in A ∩ {w | clusterEnd A q w = a},
        Real.exp (lam * ((residualClusterSize A q w +
          countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ)) ∂P)
      (∫ w in A, Real.exp (lam * ((residualClusterSize A q w +
          countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ)) ∂P) := by
    have h := hasSum_integral_iUnion hmeas_end hdisj_end (by rwa [← hunion_end])
    rwa [← hunion_end] at h
  have hsum_rhs : HasSum
      (fun a : ℕ ↦ ψ * E_tail * ∫ w in A ∩ {w | clusterEnd A q w = a},
        Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂P)
      (ψ * E_tail * ∫ w in A, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂P) := by
    have hintM_u : IntegrableOn (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ)))
        (⋃ a : ℕ, (A ∩ {w | clusterEnd A q w = a})) P := by rwa [← hunion_end]
    have h := hasSum_integral_iUnion hmeas_end hdisj_end hintM_u
    rw [← hunion_end] at h
    exact h.mul_left (ψ * E_tail)
  have hA_ineq := hasSum_le hpiece hsum_lhs hsum_rhs
  calc
    ∫ w, Real.exp (lam * (countRange A 1 (n - 1) w : ℝ)) ∂(P[|A])
        ≤ ∫ w, Real.exp (lam * ((residualClusterSize A q w +
            countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ)) ∂(P[|A]) := hstep1
    _ = (P.real A)⁻¹ * ∫ w in A, Real.exp (lam * ((residualClusterSize A q w +
          countRange A (clusterEnd A q w + q + 1) (n - 1) w : ℕ) : ℝ)) ∂P :=
      integral_cond_eq _
    _ ≤ (P.real A)⁻¹ *
          (ψ * E_tail * ∫ w in A, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂P) :=
      mul_le_mul_of_nonneg_left hA_ineq (inv_nonneg.mpr hApos.le)
    _ = ψ * residualMGF P A q lam * E_tail := by
      rw [← mul_assoc, mul_comm (P.real A)⁻¹ (ψ * E_tail), mul_assoc, ← integral_cond_eq,
        ← residualMGF_def]
      ring

/-- Conditioning identity (Eq. (10)): for every $n \in \mathbb{N}$ and $\lambda \in \mathbb{R}$,
$\mathbb{E}[e^{\lambda N_{n+1}}] = \mathbb{E}[e^{\lambda N_n}] +
\mathbb{P}(A)(e^\lambda - 1)\mathbb{E}[e^{\lambda N_1^n} \mid A]$. -/
theorem exp_countPrefix_succ
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    (n : ℕ) (lam : ℝ) :
    ∫ w, Real.exp (lam * (countPrefix A (n + 1) w : ℝ)) ∂P =
      ∫ w, Real.exp (lam * (countPrefix A n w : ℝ)) ∂P +
        P.real A * (Real.exp lam - 1) *
          ∫ w, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂(P[|A]) := by
  have hshift :
      ∫ w, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P =
        ∫ w, Real.exp (lam * (countPrefix A n w : ℝ)) ∂P := by
    simpa only [Function.iterate_one, countPrefix_leftShift] using
      integral_exp_countPrefix_shift hstat hA 1 n lam
  have hsplit :
      ∫ w, Real.exp (lam * (countPrefix A (n + 1) w : ℝ)) ∂P =
        (∫ w in A, Real.exp (lam * (countPrefix A (n + 1) w : ℝ)) ∂P) +
        (∫ w in Aᶜ, Real.exp (lam * (countPrefix A (n + 1) w : ℝ)) ∂P) :=
    (integral_add_compl hA (integrable_exp_nat_bounded (measurable_countPrefix hA (n + 1))
      (n + 1) (countPrefix_le A (n + 1)) lam)).symm
  have honA :
      ∫ w in A, Real.exp (lam * (countPrefix A (n + 1) w : ℝ)) ∂P =
        Real.exp lam * ∫ w in A, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P := by
    have hcongr : Set.EqOn
        (fun w ↦ Real.exp (lam * (countPrefix A (n + 1) w : ℝ)))
        (fun w ↦ Real.exp lam * Real.exp (lam * (countRange A 1 n w : ℝ))) A := fun w hw ↦ by
      dsimp only; rw [countPrefix_succ, (by simp [hw] : indEvent A 0 w = 1), Nat.cast_add,
        Nat.cast_one, mul_add, mul_one, Real.exp_add]
    rw [setIntegral_congr_fun hA hcongr, integral_const_mul]
  have honAc :
      ∫ w in Aᶜ, Real.exp (lam * (countPrefix A (n + 1) w : ℝ)) ∂P =
        ∫ w in Aᶜ, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P :=
    setIntegral_congr_fun hA.compl fun w hw ↦ by
      rw [countPrefix_succ, (by simp [show w ∉ A from hw] : indEvent A 0 w = 0), zero_add]
  have hrange_split :
      ∫ w, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P =
        (∫ w in A, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P) +
        (∫ w in Aᶜ, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P) :=
    (integral_add_compl hA (integrable_exp_nat_bounded (measurable_countRange hA 1 n) _
      (countRange_le A 1 n) lam)).symm
  have hcond_eq :
      P.real A * ∫ w, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂(P[|A]) =
        ∫ w in A, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P := by
    rw [integral_cond_eq, ← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul]
  rw [hsplit, honA, honAc, ← hshift, hrange_split]
  have hrearr :
      P.real A * (Real.exp lam - 1) *
          ∫ w, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂(P[|A]) =
        (Real.exp lam - 1) * ∫ w in A, Real.exp (lam * (countRange A 1 n w : ℝ)) ∂P := by
    rw [← hcond_eq]; ring
  rw [hrearr]; ring

/-- Recursive MGF inequality for a stationary $\Psi(q)$-process: for $q \ge 1$, $n \ge q$, and
$\lambda \ge 0$, setting $x_m = \mathbb{E}[e^{\lambda N_m}]$,
$x_n \le x_{n-1} + (\psi \cdot \mathbb{P}(A)) (e^\lambda - 1) M(\lambda) x_{n-q}$. -/
theorem exp_countPrefix_recurrence
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} (hq : 1 ≤ q) {ψ : ℝ} (hpsi : IsPsiProcess P A q ψ)
    (hfin : ∀ᵐ w ∂(P[|A]), HasFiniteCluster A q w)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hintM : Integrable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) (P[|A]))
    {n : ℕ} (hn : q ≤ n) :
    ∫ w, Real.exp (lam * (countPrefix A n w : ℝ)) ∂P ≤
      ∫ w, Real.exp (lam * (countPrefix A (n - 1) w : ℝ)) ∂P +
        (ψ * P.real A) * (Real.exp lam - 1) * residualMGF P A q lam *
          ∫ w, Real.exp (lam * (countPrefix A (n - q) w : ℝ)) ∂P := by
  have heq := exp_countPrefix_succ hstat hA hApos (n - 1) lam
  rw [Nat.sub_add_cancel (hq.trans hn)] at heq
  rw [heq]
  have hdec := cond_exp_countRange_le_of_isPsiProcess hstat hA hApos hq hpsi hfin hlam hintM hn
  have hmul := mul_le_mul_of_nonneg_left hdec
    (mul_nonneg hApos.le (sub_nonneg.mpr (Real.one_le_exp hlam)))
  linarith

end MeasureAndPsi

/-! ### Exponential and MGF polynomial bounds (Lemmas `quartic`, `cubic`, and Remark) -/

section MGFBounds

/-- Pointwise quadratic upper bound on $e^{\lambda x}$ for $\lambda \in [0, \lambda_0]$ and
$x \ge 0$:
$e^{\lambda x} \le 1 + \lambda x + \frac{e^{\lambda_0 x} - 1 - \lambda_0 x}{\lambda_0^2}
\lambda^2$. -/
theorem exp_mul_le_quad {lam0 lam x : ℝ} (hlam0 : 0 < lam0) (hlam : 0 ≤ lam)
    (hle : lam ≤ lam0) (hx : 0 ≤ x) :
    Real.exp (lam * x) ≤
      1 + lam * x + ((Real.exp (lam0 * x) - 1 - lam0 * x) / lam0 ^ 2) * lam ^ 2 := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  have hseries : ∀ t : ℝ, HasSum (fun k : ℕ ↦ t ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp t - 1 - t) := fun t ↦ by
    have hexp : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
      simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t)
    convert (hasSum_nat_add_iff' 2).mpr hexp using 1
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  have hterm : ∀ k : ℕ,
      lam0 ^ 2 * ((lam * x) ^ (k + 2) / ((k + 2).factorial : ℝ)) ≤
        lam ^ 2 * ((lam0 * x) ^ (k + 2) / ((k + 2).factorial : ℝ)) := fun k ↦ by
    rw [mul_div_assoc', mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_pos.mpr (Nat.factorial_pos _)).le
    have hpow : lam0 ^ 2 * (lam * x) ^ (k + 2) = lam0 ^ 2 * lam ^ 2 * x ^ (k + 2) * lam ^ k := by
      rw [mul_pow, pow_add, pow_add]; ring
    have hpow0 :
        lam ^ 2 * (lam0 * x) ^ (k + 2) = lam0 ^ 2 * lam ^ 2 * x ^ (k + 2) * lam0 ^ k := by
      rw [mul_pow, pow_add, pow_add]; ring
    rw [hpow, hpow0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_pos.le hle k) (by positivity)
  have hmain := hasSum_le hterm ((hseries (lam * x)).mul_left (lam0 ^ 2))
    ((hseries (lam0 * x)).mul_left (lam ^ 2))
  have hdiv :
      Real.exp (lam * x) - 1 - lam * x ≤
        ((Real.exp (lam0 * x) - 1 - lam0 * x) / lam0 ^ 2) * lam ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlam0)]; linarith
  linarith

/-- Pointwise quadratic upper bound on $e^\lambda - 1$ for $\lambda \in [0, \lambda_0]$:
$e^\lambda - 1 \le \lambda + \theta(\lambda_0) \lambda^2$. -/
theorem exp_sub_one_le_quad {lam0 lam : ℝ} (hlam0 : 0 < lam0) (hlam : 0 ≤ lam)
    (hle : lam ≤ lam0) :
    Real.exp lam - 1 ≤ lam + thetaParam lam0 * lam ^ 2 := by
  have h := exp_mul_le_quad hlam0 hlam hle zero_le_one
  simp only [mul_one] at h; rw [thetaParam_def]; linarith

/-- Pointwise linear upper bound on $e^{\lambda x}$ for $\lambda \in [0, \lambda_0]$ and $x \ge 0$:
$e^{\lambda x} \le 1 + \frac{e^{\lambda_0 x} - 1}{\lambda_0} \lambda$. -/
theorem exp_mul_le_linear {lam0 lam x : ℝ} (hlam0 : 0 < lam0) (hlam : 0 ≤ lam)
    (hle : lam ≤ lam0) (_hx : 0 ≤ x) :
    Real.exp (lam * x) ≤ 1 + ((Real.exp (lam0 * x) - 1) / lam0) * lam := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (lam0 * x))
    (sub_nonneg.mpr ((div_le_one hlam0).mpr hle)) (div_nonneg hlam hlam0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [show lam / lam0 * (lam0 * x) = lam * x by field_simp [hlam0.ne']] at hconv
  have hrhs : (1 - lam / lam0) + lam / lam0 * Real.exp (lam0 * x) =
      1 + ((Real.exp (lam0 * x) - 1) / lam0) * lam := by field_simp [hlam0.ne']; ring
  linarith

/-- First-order lower bound $1/2 < \theta(\lambda_0)$ for every $\lambda_0 > 0$. -/
theorem one_half_lt_thetaParam {lam0 : ℝ} (hlam0 : 0 < lam0) :
    (1 : ℝ) / 2 < thetaParam lam0 := by
  rw [thetaParam_def, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hlam0)]
  have h3 := Real.sum_le_exp_of_nonneg hlam0.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h3
  have hcube : 0 < lam0 ^ 3 / 6 := div_pos (pow_pos hlam0 3) (by norm_num)
  linarith

section ProbabilisticMGFBounds

variable {α : Type*} [MeasurableSpace α]

/-- Nonnegativity of the mean residual cluster size $\mu_1 \ge 0$. -/
lemma meanResidualCluster_nonneg (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) :
    0 ≤ meanResidualCluster P A q :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

private lemma integrable_residualClusterSize_of_exp {P : Measure (ℕ → α)}
    {A : Set (ℕ → α)} (hA : MeasurableSet A)
    {q : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    Integrable (fun w ↦ (residualClusterSize A q w : ℝ)) (P[|A]) := by
  refine (hint0.const_mul lam0⁻¹).mono'
    (measurable_natCast_comp (measurable_residualClusterSize hA q)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : lam0 * (residualClusterSize A q w : ℝ) ≤
      Real.exp (lam0 * (residualClusterSize A q w : ℝ)) := by
    linarith [Real.add_one_le_exp (lam0 * (residualClusterSize A q w : ℝ))]
  calc
    (residualClusterSize A q w : ℝ) = lam0⁻¹ * (lam0 * (residualClusterSize A q w : ℝ)) := by
      field_simp [hlam0.ne']
    _ ≤ lam0⁻¹ * Real.exp (lam0 * (residualClusterSize A q w : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlam0.le)

private lemma integrable_exp_residual_of_le {P : Measure (ℕ → α)}
    {A : Set (ℕ → α)} (hA : MeasurableSet A)
    {q : ℕ} {lam0 lam : ℝ} (hle : lam ≤ lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    Integrable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) (P[|A]) := by
  have hmeas : Measurable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) :=
    (measurable_const.mul (measurable_natCast_comp (measurable_residualClusterSize hA q))).exp
  refine hint0.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

/-- Lemma 1 (part a): for $\lambda_0 > 0$ and $\lambda \in [0, \lambda_0]$,
$e^\lambda - 1 \le \lambda + \theta(\lambda_0) \lambda^2$. -/
theorem lemma_quartic_a {lam0 lam : ℝ} (hlam0 : 0 < lam0) (hlam : 0 ≤ lam) (hle : lam ≤ lam0) :
    Real.exp lam - 1 ≤ lam + thetaParam lam0 * lam ^ 2 :=
  exp_sub_one_le_quad hlam0 hlam hle

/-- Lemma 1 (part b): for $\lambda_0 > 0$ and $\lambda \in [0, \lambda_0]$,
$M(\lambda) \le 1 + \mu_1 \lambda + \kappa_0(\lambda_0) \lambda^2$. -/
theorem lemma_quartic_b {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} {lam0 lam : ℝ} (hlam0 : 0 < lam0) (hlam : 0 ≤ lam) (hle : lam ≤ lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    residualMGF P A q lam ≤
      1 + meanResidualCluster P A q * lam + kappaZero P A q lam0 * lam ^ 2 := by
  have _ : IsProbabilityMeasure (P[|A]) := isProbabilityMeasure_cond hApos
  have hint_N := integrable_residualClusterSize_of_exp hA hlam0 hint0
  have hint_lam := integrable_exp_residual_of_le hA hle hint0
  have hint_c : Integrable (fun _ : ℕ → α ↦ (1 : ℝ)) (P[|A]) := integrable_const 1
  have h1 : Integrable (fun w ↦ 1 + lam * (residualClusterSize A q w : ℝ)) (P[|A]) :=
    hint_c.add (hint_N.const_mul lam)
  have h2 : Integrable (fun w ↦
      (Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1 -
        lam0 * (residualClusterSize A q w : ℝ)) / lam0 ^ 2) (P[|A]) :=
    ((hint0.sub hint_c).sub (hint_N.const_mul lam0)).div_const (lam0 ^ 2)
  have hmono :
      ∫ w, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂(P[|A]) ≤
        ∫ w, (1 + lam * (residualClusterSize A q w : ℝ) +
          ((Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1 -
            lam0 * (residualClusterSize A q w : ℝ)) / lam0 ^ 2) * lam ^ 2) ∂(P[|A]) :=
    integral_mono hint_lam (h1.add (h2.mul_const (lam ^ 2))) fun w ↦
      exp_mul_le_quad hlam0 hlam hle (Nat.cast_nonneg _)
  have hadd1 : ∫ w, (1 + lam * (residualClusterSize A q w : ℝ) +
      ((Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1 -
        lam0 * (residualClusterSize A q w : ℝ)) / lam0 ^ 2) * lam ^ 2) ∂(P[|A]) =
      (∫ w, (1 + lam * (residualClusterSize A q w : ℝ)) ∂(P[|A])) +
      (∫ w, ((Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1 -
        lam0 * (residualClusterSize A q w : ℝ)) / lam0 ^ 2) * lam ^ 2 ∂(P[|A])) :=
    integral_add h1 (h2.mul_const (lam ^ 2))
  have hadd2 : ∫ w, (1 + lam * (residualClusterSize A q w : ℝ)) ∂(P[|A]) =
      (∫ _w : ℕ → α, (1 : ℝ) ∂(P[|A])) + (∫ w, lam * (residualClusterSize A q w : ℝ) ∂(P[|A])) :=
    integral_add hint_c (hint_N.const_mul lam)
  have hsub1 : ∫ w, (Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1 -
      lam0 * (residualClusterSize A q w : ℝ)) ∂(P[|A]) =
      (∫ w, (Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1) ∂(P[|A])) -
      (∫ w, lam0 * (residualClusterSize A q w : ℝ) ∂(P[|A])) :=
    integral_sub (hint0.sub hint_c) (hint_N.const_mul lam0)
  have hsub2 : ∫ w, (Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1) ∂(P[|A]) =
      (∫ w, Real.exp (lam0 * (residualClusterSize A q w : ℝ)) ∂(P[|A])) -
      (∫ _w : ℕ → α, (1 : ℝ) ∂(P[|A])) := integral_sub hint0 hint_c
  rw [hadd1, hadd2, integral_mul_const, integral_div, hsub1, hsub2, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono
  rw [residualMGF_def, meanResidualCluster_def, kappaZero_def]
  calc
    ∫ w, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂(P[|A])
        ≤ 1 + lam * ∫ w, (residualClusterSize A q w : ℝ) ∂(P[|A]) +
            (∫ w, Real.exp (lam0 * (residualClusterSize A q w : ℝ)) ∂(P[|A]) - 1 -
              lam0 * ∫ w, (residualClusterSize A q w : ℝ) ∂(P[|A])) / lam0 ^ 2 * lam ^ 2 :=
      hmono
    _ = 1 + (∫ w, (residualClusterSize A q w : ℝ) ∂(P[|A])) * lam +
          (∫ w, Real.exp (lam0 * (residualClusterSize A q w : ℝ)) ∂(P[|A]) - 1 -
            lam0 * ∫ w, (residualClusterSize A q w : ℝ) ∂(P[|A])) / lam0 ^ 2 * lam ^ 2 := by
      ring

/-- Integral identity
$\kappa_1(\lambda_0) = \mathbb{E}[(e^{\lambda_0 N_1^\tau} - 1)/\lambda_0 \mid A]$. -/
theorem kappaOne_eq_integral {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hApos : 0 < P.real A) {q : ℕ} {lam0 : ℝ}
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    kappaOne P A q lam0 =
      ∫ w, (Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1) / lam0 ∂(P[|A]) := by
  have _ : IsProbabilityMeasure (P[|A]) := isProbabilityMeasure_cond hApos
  rw [integral_div, integral_sub hint0 (integrable_const 1),
    integral_const, probReal_univ, smul_eq_mul, mul_one, kappaOne_def, residualMGF_def]

/-- Lemma 2: for $\lambda_0 > 0$ and $\lambda \in [0, \lambda_0]$,
$M(\lambda) \le 1 + \kappa_1(\lambda_0) \lambda$. -/
theorem lemma_cubic {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} {lam0 lam : ℝ} (hlam0 : 0 < lam0) (hlam : 0 ≤ lam) (hle : lam ≤ lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    residualMGF P A q lam ≤ 1 + kappaOne P A q lam0 * lam := by
  have _ : IsProbabilityMeasure (P[|A]) := isProbabilityMeasure_cond hApos
  have hint_c : Integrable (fun _ : ℕ → α ↦ (1 : ℝ)) (P[|A]) := integrable_const 1
  have hmono :
      ∫ w, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂(P[|A]) ≤
        ∫ w, (1 + ((Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1) / lam0) * lam)
          ∂(P[|A]) :=
    integral_mono (integrable_exp_residual_of_le hA hle hint0)
      (hint_c.add (((hint0.sub hint_c).div_const lam0).mul_const lam))
      fun w ↦ exp_mul_le_linear hlam0 hlam hle (Nat.cast_nonneg _)
  have hadd : ∫ w, (1 + ((Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1) / lam0) * lam)
      ∂(P[|A]) = (∫ _w : ℕ → α, (1 : ℝ) ∂(P[|A])) +
      (∫ w, ((Real.exp (lam0 * (residualClusterSize A q w : ℝ)) - 1) / lam0) * lam ∂(P[|A])) :=
    integral_add hint_c (((hint0.sub hint_c).div_const lam0).mul_const lam)
  rw [hadd, integral_mul_const, integral_const, probReal_univ, smul_eq_mul, mul_one,
    ← kappaOne_eq_integral hApos hint0, ← residualMGF_def] at hmono
  exact hmono

/-- Nonnegativity of $\kappa_0(\lambda_0)$ for $\lambda_0 > 0$. -/
theorem kappaZero_nonneg {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    0 ≤ kappaZero P A q lam0 := by
  have _ : IsProbabilityMeasure (P[|A]) := isProbabilityMeasure_cond hApos
  have hint_N := integrable_residualClusterSize_of_exp hA hlam0 hint0
  have hmono :
      ∫ w, (1 + lam0 * (residualClusterSize A q w : ℝ)) ∂(P[|A]) ≤
        ∫ w, Real.exp (lam0 * (residualClusterSize A q w : ℝ)) ∂(P[|A]) :=
    integral_mono ((integrable_const 1).add (hint_N.const_mul lam0)) hint0 fun w ↦ by
      linarith [Real.add_one_le_exp (lam0 * (residualClusterSize A q w : ℝ))]
  rw [integral_add (integrable_const 1) (hint_N.const_mul lam0), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, mul_one, ← meanResidualCluster_def,
    ← residualMGF_def] at hmono
  rw [kappaZero_def]
  exact div_nonneg (by linarith) (sq_nonneg lam0)

/-- Remark 5 (after Lemma 1): opposite-direction Taylor lower bounds for $\lambda \ge 0$:
(a) $\lambda + \lambda^2 / 2 \le e^\lambda - 1$, and
(b) $1 + \mu_1 \lambda \le M(\lambda)$. -/
theorem remark_lower_bounds {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hint : Integrable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) (P[|A])) :
    lam + lam ^ 2 / 2 ≤ Real.exp lam - 1 ∧
      1 + meanResidualCluster P A q * lam ≤ residualMGF P A q lam := by
  have _ : IsProbabilityMeasure (P[|A]) := isProbabilityMeasure_cond hApos
  constructor
  · have h2 := Real.sum_le_exp_of_nonneg hlam 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h2
    linarith
  · rcases hlam.eq_or_lt with rfl | hlam_pos
    · simp [residualMGF, probReal_univ]
    · have hint_N := integrable_residualClusterSize_of_exp hA hlam_pos hint
      have hmono :
          ∫ w, (1 + (residualClusterSize A q w : ℝ) * lam) ∂(P[|A]) ≤
            ∫ w, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂(P[|A]) :=
        integral_mono ((integrable_const 1).add (hint_N.mul_const lam)) hint fun w ↦ by
          linarith [Real.add_one_le_exp (lam * (residualClusterSize A q w : ℝ))]
      rw [integral_add (integrable_const 1) (hint_N.mul_const lam), integral_mul_const,
        integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono
      exact hmono

/-- Comparison $\mu_1 \le \kappa_1(\lambda_0)$ for $\lambda_0 > 0$. -/
theorem meanResidualCluster_le_kappaOne {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    meanResidualCluster P A q ≤ kappaOne P A q lam0 := by
  have hlow := (remark_lower_bounds hA hApos hlam0.le hint0).2
  rw [kappaOne_def, le_div_iff₀ hlam0]
  linarith

/-- Comparison $\mu_1 + \kappa_0(\lambda_0) \lambda \le \kappa_1(\lambda_0)$ for
$\lambda \in [0, \lambda_0]$ and $\lambda_0 > 0$. -/
theorem mu1_add_kappaZero_mul_le_kappaOne {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} {lam0 lam : ℝ} (hlam0 : 0 < lam0) (hle : lam ≤ lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    meanResidualCluster P A q + kappaZero P A q lam0 * lam ≤ kappaOne P A q lam0 := by
  have hk0 : 0 ≤ kappaZero P A q lam0 := kappaZero_nonneg hA hApos hlam0 hint0
  have hid :
      meanResidualCluster P A q + kappaZero P A q lam0 * lam0 = kappaOne P A q lam0 := by
    rw [kappaZero_def, kappaOne_def]; field_simp [hlam0.ne']; ring
  calc
    meanResidualCluster P A q + kappaZero P A q lam0 * lam
        ≤ meanResidualCluster P A q + kappaZero P A q lam0 * lam0 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hle hk0) (meanResidualCluster P A q)
    _ = kappaOne P A q lam0 := hid

end ProbabilisticMGFBounds

end MGFBounds

end Papers.arxiv_2512_10085
