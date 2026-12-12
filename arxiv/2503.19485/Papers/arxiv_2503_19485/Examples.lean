/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_19485.Multiobjective

import Mathlib.Tactic

/-!
# Examples

* `tube`: a disturbed integrator with an error set `ℰ = [-1, 1]` which satisfies all assumptions of
  the main theorems, so that these are not vacuous.  Its domain `𝒟` is larger than its safe set `𝒮`.
* `waiting`: a system which satisfies Assumptions 1 to 5 as they are printed, with equality at one
  point of the inclusion `𝒮_f ⊆ 𝒳̄_{N-1}(0) ⊖ ℰ`.  For every `α_f > 0` there is a state outside of
  `𝒮` in which Algorithm 1 stays forever, and Algorithm 2 may stay there as well.  Therefore
  Theorems 1 and 2 fail without the strict inclusion `RobustProblem.StrictTerminal`.

In the second example the state `-r` can be moved to the state `r - r³`.  This decreases the
terminal CBF by `r³`, but the predicted state `r - r³` violates the last tightened state constraint
by the much larger amount `r - r³`.  It is cheaper to wait in `-r` and to plan the same move for the
last step of the horizon.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2503_19485

/-! ### An instance of the main theorems -/

/-- The terminal CBF `|z| - 1` of the integrator `z + v` with inputs `[-1, 1]`. -/
lemma isCBFWith_tube : IsCBFWith (fun z v : ℝ ↦ z + v + 0) (Icc (-1) 1) (fun z ↦ |z| - 1)
    (fun z ↦ |z| / 2) {z | |z| - 1 ≤ 1} := by
  have hD : {z : ℝ | |z| - 1 ≤ 1} = Icc (-2) 2 := by
    ext z
    change |z| - 1 ≤ 1 ↔ z ∈ Icc (-2) 2
    rw [mem_Icc, ← abs_le]
    constructor <;> intro h <;> linarith
  have hcont : Continuous fun z : ℝ ↦ |z| - 1 := continuous_abs.sub continuous_const
  have hDc : IsCompact {z : ℝ | |z| - 1 ≤ 1} := hD ▸ isCompact_Icc
  have key : ∀ z : ℝ, |z| - 1 ≤ 1 → ∀ a : ℝ, |z| / 2 - 1 ≤ a →
      nextInf (fun z v : ℝ ↦ z + v + 0) (Icc (-1) 1) (fun z ↦ |z| - 1) {z | |z| - 1 ≤ 1} z ≤
        (a : EReal) := by
    intro z hz a ha
    have h1 : |z + -z / 2 + 0| = |z| / 2 := by
      rw [show z + -z / 2 + 0 = z / 2 by ring, abs_div, abs_two]
    have h2 : |z| ≤ 2 := by linarith
    refine (iInf₂_le_of_le (-z / 2) ?_ (iInf_le _ ?_)).trans (EReal.coe_le_coe_iff.mpr ?_)
    · have := abs_le.mp h2
      exact ⟨by linarith, by linarith⟩
    · change |z + -z / 2 + 0| - 1 ≤ 1
      rw [h1]
      linarith
    · change |z + -z / 2 + 0| - 1 ≤ a
      rw [h1]
      exact ha
  refine ⟨hDc, hDc.of_isClosed_subset ?_ fun z hz ↦ hz.1, ⟨0, ?_, ?_⟩, hcont.continuousOn,
    (continuous_abs.div_const 2).continuousOn, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (isClosed_le hcont continuous_const).and (isClosed_le hcont continuous_const)
  · change |(0 : ℝ)| - 1 ≤ 1
    norm_num
  · norm_num
  · have : ¬ |z| - 1 ≤ 0 := fun h ↦ hz.2 ⟨hz.1, h⟩
    linarith
  · exact key z hz.1 _ (by linarith)
  · have h1 : |z| - 1 ≤ 0 := hz.2
    exact key z hz.1 0 (by linarith)

/-- The tightened input constraints `[-2, 2] ⊖ [-1, 1] = [-1, 1]`. -/
lemma pontryaginDiff_tube :
    pontryaginDiff (Icc (-2 : ℝ) 2) ((fun e ↦ -e) '' Icc (-1) 1) = Icc (-1) 1 := by
  ext v
  constructor
  · intro hv
    have h1 := hv 1 ⟨-1, ⟨le_rfl, by norm_num⟩, neg_neg 1⟩
    have h2 := hv (-1) ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
    exact ⟨by linarith [h2.1], by linarith [h1.2]⟩
  · rintro hv _ ⟨e, he, rfl⟩
    exact ⟨by linarith [hv.1, he.2], by linarith [hv.2, he.1]⟩

/-- The disturbed integrator `x + u + w` with disturbances `[-1, 1]`, inputs `[-2, 2]`, constraint
`|x| ≤ 4`, horizon `2`, and the error set `[-1, 1]` for the error feedback `κ(e) = -e`. -/
@[expose] noncomputable def tube : RobustProblem ℝ ℝ ℝ Unit where
  f x u w := x + u + w
  continuous_f := by fun_prop
  Ws := Icc (-1) 1
  isCompact_Ws := isCompact_Icc
  zero_mem_interior_Ws := by rw [interior_Icc]; constructor <;> norm_num
  Us := Icc (-2) 2
  isCompact_Us := isCompact_Icc
  c x _ := |x| - 4
  continuous_c := by fun_prop
  isCompact_soft ξ _ := by
    refine (isCompact_Icc (a := -(ξ () + 4)) (b := ξ () + 4)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun x hx ↦ abs_le.mp ?_
    have : |x| - 4 ≤ ξ () := hx ()
    linarith
  N := 2
  N_pos := two_pos
  Δ i := i
  Δ_zero := Nat.cast_zero
  Δ_strictMono := Nat.strictMono_cast
  E := Icc (-1) 1
  isCompact_E := isCompact_Icc
  nonempty_E := ⟨0, by constructor <;> norm_num⟩
  κ e := -e
  continuous_κ := continuous_neg
  rpi x z _ v _ w hw := by
    rw [show x + (v + -(x - z)) + w - (z + v + 0) = w by ring]
    exact hw
  hf z := |z| - 1
  continuous_hf := continuous_abs.sub continuous_const
  γf := 1
  γf_pos := one_pos
  isCBF_hf := by
    rw [pontryaginDiff_tube]
    exact ⟨_, isCBFWith_tube⟩
  terminal_subset z hz e he _ := by
    have h1 := abs_add_le z e
    have h2 : |e| ≤ 1 := abs_le.mpr he
    norm_num
    linarith

/-- The terminal set of `tube` satisfies the tightened constraints strictly. -/
lemma strictTerminal_tube : tube.StrictTerminal := fun z hz e he _ ↦ by
  have h0 : |z| - 1 ≤ 0 := hz
  have h1 := abs_add_le z e
  have h2 : |e| ≤ 1 := abs_le.mpr he
  change |z + e| - 4 < -((2 - 1 : ℕ) : ℝ)
  norm_num
  linarith

/-- The main theorems apply to `tube`, and the safe set does not exhaust the domain. -/
theorem tube_isRobustlyAsymptoticallyStable : ∃ α₀ > 0, ∀ αf ≥ α₀,
    IsRobustlyAsymptoticallyStable (tube.closedLoop αf) tube.Ws (tube.S αf) (tube.D αf) ∧
      (tube.D αf \ tube.S αf).Nonempty := by
  obtain ⟨α₀, hα₀, h⟩ := tube.exists_isRobustlyAsymptoticallyStable strictTerminal_tube
  refine ⟨α₀, hα₀, fun αf hαf ↦ ⟨(h αf hαf).1, ?_⟩⟩
  have hα : 0 < αf := hα₀.trans_le hαf
  obtain ⟨x₀, hx₀⟩ := (h αf hαf).1.nonempty
  have h1 : αf ≤ tube.h αf (αf + 4) := by
    have h2 : |αf + 4| - 4 ≤ tube.h αf (αf + 4) := tube.constraint_le_h hα.le _ ()
    rw [abs_of_pos (by linarith)] at h2
    linarith
  have h0 : tube.h αf x₀ ≤ 0 := hx₀
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (tube.continuous_h hα.le)
    ⟨x₀, h0.trans hα.le⟩ ⟨_, h1⟩
  refine ⟨x, ?_, fun hS ↦ ?_⟩
  · change tube.h αf x ≤ αf * 1
    rw [hx, mul_one]
  · have : tube.h αf x ≤ 0 := hS
    linarith

/-- The terminal control law `π_f(z) = -z / 2` of `tube` satisfies Assumption 5. -/
lemma isTerminalPolicy_tube : tube.IsTerminalPolicy (fun z ↦ |z| / 2) fun z ↦ -z / 2 := by
  intro z hz
  have hz' : |z| - 1 ≤ 1 := hz
  have h1 : |z + -z / 2 + 0| = |z| / 2 := by
    rw [show z + -z / 2 + 0 = z / 2 by ring, abs_div, abs_two]
  have h2 := abs_le.mp (show |z| ≤ 2 by linarith)
  have hV : tube.Vs = Icc (-1) 1 := pontryaginDiff_tube
  refine ⟨hV ▸ ⟨by linarith, by linarith⟩, fun _ ↦ ?_, fun hS ↦ ?_⟩
  · change |z + -z / 2 + 0| - 1 - (|z| - 1) ≤ -(|z| / 2)
    rw [h1]
    linarith
  · have h3 : |z| - 1 ≤ 0 := hS.2
    change |z + -z / 2 + 0| - 1 ≤ 0
    rw [h1]
    linarith [abs_nonneg z]

/-- Theorem 2 applies to `tube`: for every initial state in `𝒟` and all disturbances, Algorithm 2
has a run, and the states converge to `𝒮`. -/
theorem tube_exists_run_tendsto : ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ cα ∈ Ico (0 : ℝ) 1, ∀ x₀ ∈ tube.D αf,
    ∀ w : ℕ → ℝ, (∀ k, w k ∈ tube.Ws) → ∃ x zs vs ξ ξN, x 0 = x₀ ∧
      (∀ n, tube.IsRun αf cα (fun z ↦ -z / 2) x w zs vs ξ ξN n) ∧
      Tendsto (fun k ↦ infDist (x k) (tube.S αf)) atTop (𝓝 0) := by
  have H : IsCBFWith tube.nom tube.Vs tube.hf (fun z ↦ |z| / 2) {z | tube.hf z ≤ tube.γf} := by
    rw [show tube.Vs = Icc (-1) 1 from pontryaginDiff_tube]
    exact isCBFWith_tube
  obtain ⟨α₁, hα₁, hrun⟩ := tube.exists_run strictTerminal_tube H
  obtain ⟨α₂, -, hconv⟩ := tube.exists_convergence strictTerminal_tube H
  refine ⟨max α₁ α₂, hα₁.trans_le (le_max_left _ _), fun αf hαf cα hc x₀ hx₀ w hw ↦ ?_⟩
  obtain ⟨x, zs, vs, ξ, ξN, h0, hx⟩ :=
    hrun αf ((le_max_left _ _).trans hαf) _ isTerminalPolicy_tube cα hc x₀ hx₀ w hw
  obtain ⟨β, -, hβ⟩ := hconv αf ((le_max_right _ _).trans hαf) cα hc
  exact ⟨x, zs, vs, ξ, ξN, h0, hx,
    ((hβ _ isTerminalPolicy_tube x w zs vs ξ ξN (h0 ▸ hx₀)).2 hx).2⟩

/-! ### The inclusion as printed is not sufficient -/

/-- The terminal CBF `|z|` of the dynamics `z - 2 v z + v z³` with inputs `{0, 1}`. -/
lemma isCBFWith_waiting : IsCBFWith (fun z v : ℝ ↦ z - 2 * v * z + v * z ^ 3) {0, 1}
    (fun z ↦ |z|) (fun z ↦ |z| ^ 3) {z | |z| ≤ 1 / 2} := by
  have hD : {z : ℝ | |z| ≤ 1 / 2} = Icc (-(1 / 2)) (1 / 2) := by
    ext z
    exact abs_le (a := z) (b := 1 / 2)
  have hDc : IsCompact {z : ℝ | |z| ≤ 1 / 2} := hD ▸ isCompact_Icc
  have key : ∀ z : ℝ, |z| ≤ 1 / 2 → ∀ a : ℝ, |z| - |z| ^ 3 ≤ a →
      nextInf (fun z v : ℝ ↦ z - 2 * v * z + v * z ^ 3) {0, 1} (fun z ↦ |z|)
        {z | |z| ≤ 1 / 2} z ≤ (a : EReal) := by
    intro z hz a ha
    have h1 : |z - 2 * 1 * z + 1 * z ^ 3| = |z| - |z| ^ 3 := by
      have h2 : z - 2 * 1 * z + 1 * z ^ 3 = -(z * (1 - |z| ^ 2)) := by rw [sq_abs]; ring
      have h3 : 0 ≤ 1 - |z| ^ 2 := by nlinarith [abs_nonneg z]
      rw [h2, abs_neg, abs_mul, abs_of_nonneg h3]
      ring
    refine (iInf₂_le_of_le 1 (by simp) (iInf_le _ ?_)).trans (EReal.coe_le_coe_iff.mpr ?_)
    · change |z - 2 * 1 * z + 1 * z ^ 3| ≤ 1 / 2
      rw [h1]
      linarith [pow_nonneg (abs_nonneg z) 3]
    · change |z - 2 * 1 * z + 1 * z ^ 3| ≤ a
      rw [h1]
      exact ha
  refine ⟨hDc, hDc.of_isClosed_subset ?_ fun z hz ↦ hz.1, ⟨0, ?_, ?_⟩, continuous_abs.continuousOn,
    (continuous_abs.pow 3).continuousOn, fun z hz ↦ ?_, fun z hz ↦ key z hz.1 _ le_rfl,
    fun z hz ↦ ?_⟩
  · exact (isClosed_le continuous_abs continuous_const).and
      (isClosed_le continuous_abs continuous_const)
  · change |(0 : ℝ)| ≤ 1 / 2
    norm_num
  · norm_num
  · have : ¬ |z| ≤ 0 := fun h ↦ hz.2 ⟨hz.1, h⟩
    exact pow_pos (not_le.mp this) 3
  · have h1 : |z| ≤ 0 := hz.2
    exact key z hz.1 0 (by linarith [pow_nonneg (abs_nonneg z) 3])

/-- The system `x - 2 u x + u x³` with inputs `{0, 1}`, without influence of the disturbance, with
the constraint `max {x, |x| - 1} ≤ 1` and horizon `2`. -/
@[expose] noncomputable def waiting : RobustProblem ℝ ℝ ℝ Unit where
  f x u _ := x - 2 * u * x + u * x ^ 3
  continuous_f := by fun_prop
  Ws := Icc (-1) 1
  isCompact_Ws := isCompact_Icc
  zero_mem_interior_Ws := by rw [interior_Icc]; constructor <;> norm_num
  Us := {0, 1}
  isCompact_Us := (Set.toFinite _).isCompact
  c x _ := max x (|x| - 1) - 1
  continuous_c := by fun_prop
  isCompact_soft ξ _ := by
    refine (isCompact_Icc (a := -(ξ () + 2)) (b := ξ () + 2)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun x hx ↦ abs_le.mp ?_
    have h1 : max x (|x| - 1) - 1 ≤ ξ () := hx ()
    linarith [le_max_right x (|x| - 1)]
  N := 2
  N_pos := two_pos
  Δ i := i
  Δ_zero := Nat.cast_zero
  Δ_strictMono := Nat.strictMono_cast
  E := {0}
  isCompact_E := isCompact_singleton
  nonempty_E := singleton_nonempty 0
  κ _ := 0
  continuous_κ := continuous_const
  rpi x z hxz v _ w _ := by
    have h1 : x = z := sub_eq_zero.mp hxz
    rw [h1, add_zero]
    exact sub_self _
  hf z := |z|
  continuous_hf := continuous_abs
  γf := 1 / 2
  γf_pos := by norm_num
  isCBF_hf := by
    have : pontryaginDiff ({0, 1} : Set ℝ) ((fun _ ↦ 0) '' {(0 : ℝ)}) = {0, 1} := by
      ext v
      simp [pontryaginDiff]
    rw [this]
    exact ⟨_, isCBFWith_waiting⟩
  terminal_subset z hz e he _ := by
    have h1 : z = 0 := abs_nonpos_iff.mp hz
    have h2 : e = 0 := he
    norm_num [h1, h2]

lemma Vs_waiting : waiting.Vs = {0, 1} := by
  ext v
  simp [RobustProblem.Vs, pontryaginDiff, waiting]

lemma nom_waiting (z v : ℝ) : waiting.nom z v = z - 2 * v * z + v * z ^ 3 := rfl

lemma worst_waiting (z : ℝ) (j : Unit) : waiting.worst z j = max z (|z| - 1) - 1 := by
  simp [RobustProblem.worst, waiting]

lemma penalty_waiting (z t : ℝ) : waiting.penalty z t = max 0 (max z (|z| - 1) - 1 + t) := by
  rw [RobustProblem.penalty, EuclideanSpace.norm_eq]
  simp [worst_waiting, abs_of_nonneg]

/-- The constant terminal control law `π_f = 1` satisfies Assumption 5. -/
lemma isTerminalPolicy_waiting :
    waiting.IsTerminalPolicy (fun z ↦ |z| ^ 3) fun _ ↦ 1 := by
  intro z hz
  have hz' : |z| ≤ 1 / 2 := hz
  have h1 : |waiting.nom z 1| = |z| - |z| ^ 3 := by
    have h2 : waiting.nom z 1 = -(z * (1 - |z| ^ 2)) := by rw [nom_waiting, sq_abs]; ring
    have h3 : 0 ≤ 1 - |z| ^ 2 := by nlinarith [abs_nonneg z]
    rw [h2, abs_neg, abs_mul, abs_of_nonneg h3]
    ring
  refine ⟨by rw [Vs_waiting]; simp, fun _ ↦ ?_, fun hS ↦ ?_⟩
  · change |waiting.nom z 1| - |z| ≤ -|z| ^ 3
    rw [h1]
    linarith
  · have h2 : |z| ≤ 0 := hS.2
    change |waiting.nom z 1| ≤ 0
    rw [h1]
    linarith [pow_nonneg (abs_nonneg z) 3]

section Waiting
variable {αf r : ℝ}

/-- The cost of the two step problem, in terms of the predicted states. -/
lemma cost_waiting (z : ℝ) (vs : ℕ → ℝ) : waiting.cost αf z vs =
    αf * |waiting.nom (waiting.nom z (vs 0)) (vs 1)| + (max 0 (max z (|z| - 1) - 1) +
      max 0 (max (waiting.nom z (vs 0)) (|waiting.nom z (vs 0)| - 1))) := by
  have h1 : waiting.cost αf z vs = αf * max 0 |waiting.traj z vs 2| +
      ∑ i ∈ Finset.range 2, waiting.penalty (waiting.traj z vs i) i := rfl
  rw [h1, max_eq_right (abs_nonneg _), Finset.sum_range_succ, Finset.sum_range_one,
    penalty_waiting, penalty_waiting]
  simp [RobustProblem.traj]

lemma nom_neg_one (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    waiting.nom (-r) 1 = r - r ^ 3 ∧ 0 < r - r ^ 3 ∧ r - r ^ 3 ≤ 1 / 2 := by
  refine ⟨by rw [nom_waiting]; ring, ?_, by linarith [pow_pos hr 3]⟩
  have : 0 < r * (1 - r ^ 2) := mul_pos hr (by nlinarith)
  linarith

/-- If the system moves in the first step, then the cost exceeds the cost `α_f (r - r³)` of waiting.
-/
lemma lt_cost_waiting (hα : 0 < αf) (hr : 0 < r) (hr1 : r ≤ 1 / 2) (hαr : αf * r ^ 2 < 1)
    {vs : ℕ → ℝ} (h0 : vs 0 = 1) (h1 : vs 1 = 0 ∨ vs 1 = 1) :
    αf * (r - r ^ 3) < waiting.cost αf (-r) vs := by
  obtain ⟨hnom, hpos, hle⟩ := nom_neg_one hr hr1
  rw [cost_waiting, h0, hnom]
  set y := r - r ^ 3 with hy
  have hyr : y ≤ r := by linarith [pow_pos hr 3]
  have h2 : y ≤ max 0 (max y (|y| - 1)) := (le_max_left _ _).trans (le_max_right _ _)
  have h3 := le_max_left 0 (max (-r) (|-r| - 1) - 1)
  rcases h1 with h1 | h1
  · have h4 : waiting.nom y (vs 1) = y := by rw [h1, nom_waiting]; ring
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self y) hα.le]
  · have h4 : waiting.nom y (vs 1) = -(y - y ^ 3) := by rw [h1, nom_waiting]; ring
    have h5 : y - y ^ 3 ≤ |waiting.nom y (vs 1)| := by
      rw [h4, abs_neg]
      exact le_abs_self _
    have h6 : αf * y ^ 2 ≤ αf * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hyr 2) hα.le
    have h7 : αf * y ^ 3 < y := by
      calc αf * y ^ 3 = αf * y ^ 2 * y := by ring
        _ < 1 * y := mul_lt_mul_of_pos_right (by linarith) hpos
        _ = y := one_mul y
    nlinarith [mul_le_mul_of_nonneg_left h5 hα.le]

/-- The plan to wait for one step and to move afterwards. -/
lemma cost_wait (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    waiting.cost αf (-r) (fun i ↦ if i = 0 then 0 else 1) = αf * (r - r ^ 3) := by
  obtain ⟨hnom, hpos, -⟩ := nom_neg_one hr hr1
  have h1 : waiting.nom (-r) 0 = -r := by rw [nom_waiting]; ring
  have h2 : |-r| = r := by rw [abs_neg, abs_of_pos hr]
  have h3 : max (-r) (r - 1) ≤ 0 := max_le (by linarith) (by linarith)
  rw [cost_waiting]
  simp only [ite_true, one_ne_zero, ite_false]
  rw [h1, hnom, h2, abs_of_pos hpos, max_eq_left h3, max_eq_left (by linarith)]
  ring

lemma mem_inputSeqs_wait : (fun i ↦ if i = 0 then 0 else 1 : ℕ → ℝ) ∈ waiting.inputSeqs := by
  intro i _
  change (if i = 0 then (0 : ℝ) else 1) ∈ waiting.Vs
  rw [Vs_waiting]
  split_ifs <;> simp

/-- The optimal value in the state `-r` is the cost of waiting. -/
lemma h_waiting (hα : 0 < αf) (hr : 0 < r) (hr1 : r ≤ 1 / 2) (hαr : αf * r ^ 2 < 1) :
    waiting.h αf (-r) = αf * (r - r ^ 3) := by
  obtain ⟨hnom, hpos, -⟩ := nom_neg_one hr hr1
  refine le_antisymm ?_ ?_
  · have h1 := waiting.h_le_cost hα.le (x := -r) (e := 0) rfl mem_inputSeqs_wait
    rwa [sub_zero, cost_wait hr hr1] at h1
  · obtain ⟨e, he, vs, hvs, heq⟩ := waiting.exists_h_eq_cost hα.le (-r)
    have he' : e = 0 := he
    rw [heq, he', sub_zero]
    have hv : ∀ i, vs i = 0 ∨ vs i = 1 := fun i ↦ by
      have := hvs i (mem_univ i)
      rw [Vs_waiting] at this
      exact this
    rcases hv 0 with h0 | h0
    · have h1 : waiting.nom (-r) 0 = -r := by rw [nom_waiting]; ring
      have h2 : r - r ^ 3 ≤ |waiting.nom (-r) (vs 1)| := by
        rcases hv 1 with h | h
        · rw [h, h1, abs_neg, abs_of_pos hr]
          linarith [pow_pos hr 3]
        · rw [h, hnom]
          exact le_abs_self _
      rw [cost_waiting, h0, h1]
      have h3 := le_max_left 0 (max (-r) (|-r| - 1) - 1)
      have h4 := le_max_left 0 (max (-r) (|-r| - 1))
      linarith [mul_le_mul_of_nonneg_left h2 hα.le]
    · exact (lt_cost_waiting hα hr hr1 hαr h0 (hv 1)).le

/-- **Algorithm 1 does not leave the state `-r`**, for all disturbances and for every primary
objective. -/
theorem closedLoop_waiting (hα : 0 < αf) (hr : 0 < r) (hr1 : r ≤ 1 / 2) (hαr : αf * r ^ 2 < 1)
    (w : ℝ) : waiting.closedLoop αf (-r) w = {-r} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · rintro y ⟨ξ, ξN, ⟨-, hopt⟩, zs, vs, hfeas, rfl⟩
    obtain ⟨us, hus, heq⟩ := waiting.exists_mem_inputSeqs hfeas.2.2.1
    have hz : -r - zs 0 = 0 := hfeas.1
    have hz' : zs 0 = -r := (sub_eq_zero.mp hz).symm
    have hv : ∀ i, us i = 0 ∨ us i = 1 := fun i ↦ by
      have := hus i (mem_univ i)
      rw [Vs_waiting] at this
      exact this
    have h1 := waiting.cost_le_slackCost hα.le hfeas heq
    rw [hopt, h_waiting hα hr hr1 hαr, hz'] at h1
    have h2 : us 0 = 0 := (hv 0).resolve_right fun h ↦
      absurd (lt_cost_waiting hα hr hr1 hαr h (hv 1)) (not_lt.mpr h1)
    have h3 : vs 0 = 0 := (heq 0 waiting.N_pos).trans h2
    change -r - 2 * (vs 0 + 0) * -r + (vs 0 + 0) * (-r) ^ 3 = -r
    rw [h3]
    ring
  · have hfeas := waiting.isFeasible_traj (x := -r) (e := 0) rfl mem_inputSeqs_wait
    rw [sub_zero] at hfeas
    refine ⟨_, _, ⟨⟨_, _, hfeas⟩, ?_⟩, _, _, hfeas, ?_⟩
    · rw [h_waiting hα hr hr1 hαr, ← cost_wait hr hr1]
      rfl
    · change -r = -r - 2 * ((if 0 = 0 then 0 else 1) + 0) * -r +
        ((if 0 = 0 then 0 else 1) + 0) * (-r) ^ 3
      simp

end Waiting

/-- For every `α_f > 0` there is a state `-r` in `𝒟 ∖ 𝒮` in which it is optimal to wait. -/
lemma exists_waiting_state {αf : ℝ} (hα : 0 < αf) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ αf * r ^ 2 < 1 ∧
    -r ∈ waiting.D αf \ waiting.S αf := by
  obtain ⟨r, hr, hr1, hαr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ αf * r ^ 2 < 1 := by
    refine ⟨1 / (αf + 2), by positivity, ?_, ?_⟩
    · exact one_div_le_one_div_of_le two_pos (by linarith)
    · rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith
  obtain ⟨-, hpos, hle⟩ := nom_neg_one hr hr1
  refine ⟨r, hr, hr1, hαr, ?_, fun hS ↦ ?_⟩
  · change waiting.h αf (-r) ≤ αf * (1 / 2)
    rw [h_waiting hα hr hr1 hαr]
    exact mul_le_mul_of_nonneg_left hle hα.le
  · have h1 : waiting.h αf (-r) ≤ 0 := hS
    rw [h_waiting hα hr hr1 hαr] at h1
    linarith [mul_pos hα hpos]

/-- The distance of a constant sequence outside of the closed set `𝒮` does not tend to zero. -/
lemma not_tendsto_of_notMem {αf x : ℝ} (hα : 0 < αf) (hx : x ∉ waiting.S αf) :
    ¬ Tendsto (fun _ : ℕ ↦ infDist x (waiting.S αf)) atTop (𝓝 0) := by
  intro h
  have h1 := tendsto_nhds_unique h tendsto_const_nhds
  have hne : (waiting.S αf).Nonempty := by
    refine ⟨0, ?_⟩
    have h2 := waiting.h_le_cost hα.le (x := 0) (e := 0) rfl mem_inputSeqs_wait
    have h3 : waiting.cost αf (0 - 0) (fun i ↦ if i = 0 then 0 else 1) = 0 := by
      rw [cost_waiting]
      simp [nom_waiting]
    rw [h3] at h2
    exact h2
  exact hx (((waiting.isCompact_S hα.le).isClosed.mem_iff_infDist_zero hne).mpr h1.symm)

/-- **Theorem 1 fails with the inclusion as printed**: `waiting` satisfies Assumptions 1 to 4, but
for no `α_f > 0` is the set `𝒮` robustly asymptotically stable within `𝒟` under Algorithm 1. -/
theorem not_isRobustlyAsymptoticallyStable_waiting (αf : ℝ) (hα : 0 < αf) :
    ¬ IsRobustlyAsymptoticallyStable (waiting.closedLoop αf) waiting.Ws (waiting.S αf)
      (waiting.D αf) := by
  intro H
  obtain ⟨r, hr, hr1, hαr, hD, hS⟩ := exists_waiting_state hα
  refine not_tendsto_of_notMem hα hS (H.attractive (fun _ ↦ -r) (fun _ ↦ 0) (fun _ ↦
    ⟨waiting.zero_mem_Ws, ?_⟩) hD)
  rw [closedLoop_waiting hα hr hr1 hαr]
  rfl

/-- **Theorem 2 fails with the inclusion as printed**: `waiting` satisfies Assumptions 1 to 5, but
for all `α_f > 0` and `c_α ∈ [0, 1)` there is a run of Algorithm 2 which starts in `𝒟` and does not
converge to `𝒮`.  The inputs `(0, 1)` of this run are optimal for the primary objective
`|v_0| + |v_1 - 1|`. -/
theorem exists_run_not_tendsto_waiting (αf : ℝ) (hα : 0 < αf) (cα : ℝ) (hc : cα ∈ Ico (0 : ℝ) 1) :
    ∃ x w zs vs ξ ξN, x 0 ∈ waiting.D αf ∧
      (∀ n, waiting.IsRun αf cα (fun _ ↦ 1) x w zs vs ξ ξN n) ∧
      ¬ Tendsto (fun k ↦ infDist (x k) (waiting.S αf)) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr1, hαr, hD, hS⟩ := exists_waiting_state hα
  obtain ⟨hnom, hpos, hle⟩ := nom_neg_one hr hr1
  set vs : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1 with hvs
  have hfeas := waiting.isFeasible_traj (x := -r) (e := 0) rfl mem_inputSeqs_wait
  rw [sub_zero] at hfeas
  set zs := waiting.traj (-r) vs with hzs
  set ξ : ℕ → Unit → ℝ := fun i j ↦ max 0 (waiting.worst (zs i) j + waiting.Δ i) with hξ
  set ξN := max 0 (waiting.hf (zs waiting.N)) with hξN
  have hcost : waiting.slackCost αf ξ ξN = αf * (r - r ^ 3) := cost_wait hr hr1
  have hzN : zs waiting.N = r - r ^ 3 := by
    change waiting.nom (waiting.nom (-r) 0) 1 = r - r ^ 3
    have h1 : waiting.nom (-r) 0 = -r := by rw [nom_waiting]; ring
    rw [h1, hnom]
  -- the warmstart sequence is more expensive than the chosen solution
  have hws : αf * (r - r ^ 3) ≤
      waiting.slackCost αf (waiting.wsSlack zs ξ) (waiting.wsTerminal zs 1) := by
    set y := r - r ^ 3 with hy
    have h1 : y - y ^ 3 ≤ waiting.wsTerminal zs 1 := by
      have h2 : waiting.hf (waiting.nom (zs waiting.N) 1) = |y - y ^ 3| := by
        change |waiting.nom (zs waiting.N) 1| = _
        rw [hzN, nom_waiting, ← abs_neg]
        congr 1
        ring
      rw [RobustProblem.wsTerminal, h2]
      exact (le_abs_self _).trans (le_max_right _ _)
    have h2 : y ≤ ‖(WithLp.toLp 2 (waiting.wsSlack zs ξ 1) : EuclideanSpace ℝ Unit)‖ := by
      have h3 : waiting.wsSlack zs ξ 1 = fun j ↦ max 0 (waiting.worst y j + (1 : ℕ)) := by
        funext j
        rw [← hzN]
        exact ite_eq_right (by change ¬ 1 + 1 < 2; lia)
      rw [h3]
      change y ≤ waiting.penalty y (1 : ℕ)
      rw [penalty_waiting]
      have h4 := le_max_left y (|y| - 1)
      have h5 := le_max_right 0 (max y (|y| - 1) - 1 + ((1 : ℕ) : ℝ))
      push_cast at h5 ⊢
      linarith
    have h3 : waiting.slackCost αf (waiting.wsSlack zs ξ) (waiting.wsTerminal zs 1) =
        αf * waiting.wsTerminal zs 1 +
          (‖(WithLp.toLp 2 (waiting.wsSlack zs ξ 0) : EuclideanSpace ℝ Unit)‖ +
            ‖(WithLp.toLp 2 (waiting.wsSlack zs ξ 1) : EuclideanSpace ℝ Unit)‖) := by
      change _ + ∑ i ∈ Finset.range 2, _ = _
      rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h4 : αf * y ^ 3 ≤ y := by
      have h6 : αf * y ^ 2 ≤ αf * r ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hpos.le (by linarith [pow_pos hr 3]) 2) hα.le
      calc αf * y ^ 3 = αf * y ^ 2 * y := by ring
        _ ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith) hpos.le
        _ = y := one_mul y
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h1 hα.le,
      norm_nonneg (WithLp.toLp 2 (waiting.wsSlack zs ξ 0) : EuclideanSpace ℝ Unit)]
  refine ⟨fun _ ↦ -r, fun _ ↦ 0, fun _ ↦ zs, fun _ ↦ vs, fun _ ↦ ξ, fun _ ↦ ξN, hD, fun n ↦
    ⟨fun _ _ ↦ waiting.zero_mem_Ws, fun _ _ ↦ hfeas, ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩,
    not_tendsto_of_notMem hα hS⟩
  · rw [hcost, h_waiting hα hr hr1 hαr]
  · rw [RobustProblem.nextBound, hcost]
    nlinarith [mul_le_mul_of_nonneg_left hws (sub_nonneg.mpr hc.2.le)]
  · change -r = -r - 2 * ((if 0 = 0 then 0 else 1) + 0) * -r +
      ((if 0 = 0 then 0 else 1) + 0) * (-r) ^ 3
    simp

end Papers.arxiv_2503_19485
