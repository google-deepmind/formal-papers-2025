/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_19485.Robust

import Mathlib.Tactic

/-!
# The robust multiobjective predictive control barrier function

Section 5 of `arXiv:2503.19485v1`: Algorithm 2 and Theorem 2.

In (11) the slack variables are optimisation variables.  They are constrained by the value of the
warmstart sequence, but they need not be the smallest ones.  A run of Algorithm 2 therefore consists
of the states, the disturbances and the chosen solutions, including the slack variables.

## Main declarations

* `RobustProblem.IsTerminalPolicy`: Assumption 5.
* `RobustProblem.IsRun`: the runs of Algorithm 2 up to a given time.
* `RobustProblem.exists_recursive_feasibility`: the problem (11) has an optimal solution at every
  time.
* `RobustProblem.exists_convergence`: Theorem 2, with a uniform rate.
* `RobustProblem.exists_run`: Algorithm 2 has a run for every initial state and all disturbances.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2503_19485
namespace RobustProblem
variable {X U W ι : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U] [NormedAddCommGroup W]
  (P : RobustProblem X U W ι)

/-- **Assumption 5**: the terminal control law `π_f` satisfies the conditions (3) for the terminal
CBF `h_f`.  As in Assumption 4, the inputs `π_f(z)` satisfy the tightened constraints.  Continuity
of `π_f` is not needed. -/
@[expose] def IsTerminalPolicy (Δhf : X → ℝ) (π : X → U) : Prop :=
  ∀ z, P.hf z ≤ P.γf → π z ∈ safeInputs P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf} z

variable [Fintype ι]

/-- The right-hand side `h̃(ξ̃) + c_α (h̃(ξ) - h̃(ξ̃))` of the constraint (11g), where `ξ̃` is the
warmstart slack sequence of the solution `(𝐳, 𝐯, ξ)` from the previous time step. -/
@[expose] noncomputable def nextBound (αf cα : ℝ) (π : X → U) (zs : ℕ → X) (ξ : ℕ → ι → ℝ)
    (ξN : ℝ) : ℝ :=
  P.slackCost αf (P.wsSlack zs ξ) (P.wsTerminal zs (π (zs P.N))) +
    cα * (P.slackCost αf ξ ξN - P.slackCost αf (P.wsSlack zs ξ) (P.wsTerminal zs (π (zs P.N))))

/-- The sequences `(x, w, 𝐳, 𝐯, ξ)` are a run of **Algorithm 2** up to time `n`.  At each time
`k ≤ n` the solution `(𝐳_k, 𝐯_k, ξ_k)` is feasible for the problem (11), and its first
input is applied.

In the first step the constraint (11g) is `h̃(ξ_0) ≤ h(x_0)`, as the algorithm is initialised with
an optimal solution of (7).  The algorithm applies an optimal solution of (11) for a primary
objective `J` with a parameter `p_k`.  All results hold for every feasible solution, and therefore
for every choice of `J` and `p_k`. -/
structure IsRun (αf cα : ℝ) (π : X → U) (x : ℕ → X) (w : ℕ → W) (zs : ℕ → ℕ → X) (vs : ℕ → ℕ → U)
    (ξ : ℕ → ℕ → ι → ℝ) (ξN : ℕ → ℝ) (n : ℕ) : Prop where
  /-- The disturbances are in `𝒲`. -/
  disturbance : ∀ k ≤ n, w k ∈ P.Ws
  /-- The constraints (11b) to (11f). -/
  feasible : ∀ k ≤ n, P.IsFeasible (x k) (zs k) (vs k) (ξ k) (ξN k)
  /-- The constraint (11g) at time `0`. -/
  init : P.slackCost αf (ξ 0) (ξN 0) ≤ P.h αf (x 0)
  /-- The constraint (11g) at later times. -/
  bound : ∀ k < n, P.slackCost αf (ξ (k + 1)) (ξN (k + 1)) ≤
    P.nextBound αf cα π (zs k) (ξ k) (ξN k)
  /-- The dynamics (1) with the input `u_k = v_{0|k} + κ(x_k - z_{0|k})`. -/
  dynamics : ∀ k ≤ n, x (k + 1) = P.next (x k) (zs k) (vs k) (w k)

/-- The problem (11) has an optimal solution for every continuous primary objective `J`, whenever it
is feasible. -/
theorem exists_optimal_multiobjective {αf : ℝ} (hα : 0 ≤ αf) {J : (ℕ → X) → (ℕ → U) → ℝ}
    (hJ : Continuous fun p : (ℕ → X) × (ℕ → U) ↦ J p.1 p.2)
    (hJN : ∀ zs zs' vs vs', (∀ i ≤ P.N, zs i = zs' i) → (∀ i < P.N, vs i = vs' i) →
      J zs vs = J zs' vs') {x : X} {b : ℝ}
    (hfeas : ∃ zs vs ξ ξN, P.IsFeasible x zs vs ξ ξN ∧ P.slackCost αf ξ ξN ≤ b) :
    ∃ zs vs ξ ξN, P.IsFeasible x zs vs ξ ξN ∧ P.slackCost αf ξ ξN ≤ b ∧
      ∀ zs' vs' ξ' ξN', P.IsFeasible x zs' vs' ξ' ξN' → P.slackCost αf ξ' ξN' ≤ b →
        J zs vs ≤ J zs' vs' := by
  let K : Set (X × (ℕ → U)) := {p | P.cost αf (x - p.1) p.2 ≤ b}
  have hK : IsClosed K := isClosed_le ((P.continuous_cost αf).comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd)) continuous_const
  have hmem : ∀ zs vs ξ ξN, P.IsFeasible x zs vs ξ ξN → P.slackCost αf ξ ξN ≤ b →
      ∃ q ∈ P.decisions ∩ K, (∀ i ≤ P.N, zs i = P.traj (x - q.1) q.2 i) ∧
        ∀ i < P.N, vs i = q.2 i := fun zs vs ξ ξN h hb ↦ by
    obtain ⟨q, hq, h1, h2⟩ := P.exists_decision h
    refine ⟨q, ⟨hq, ?_⟩, h1, h2⟩
    have h3 := P.cost_le_slackCost hα h h2
    rw [h1 0 (Nat.zero_le _)] at h3
    exact h3.trans hb
  obtain ⟨zs₀, vs₀, ξ₀, ξN₀, h₀, hb₀⟩ := hfeas
  obtain ⟨q₀, hq₀, -⟩ := hmem _ _ _ _ h₀ hb₀
  obtain ⟨p, ⟨hp, hpK⟩, hmin⟩ := P.exists_min_objective hJ x hK ⟨q₀, hq₀⟩
  refine ⟨_, _, _, _, P.isFeasible_traj hp.1 hp.2, hpK, fun zs' vs' ξ' ξN' h' hb' ↦ ?_⟩
  obtain ⟨q, hq, h1, h2⟩ := hmem _ _ _ _ h' hb'
  rw [hJN zs' _ vs' _ h1 h2]
  exact hmin q hq

/-- The value of the chosen slack variables decreases along every run of Algorithm 2, and the
warmstart sequence satisfies the constraint (11g) in the next time step. -/
lemma exists_run_decrease (hstrict : P.StrictTerminal) {Δhf : X → ℝ}
    (H : IsCBFWith P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf}) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∃ ρ, IsClassK ρ ∧ ∀ π, P.IsTerminalPolicy Δhf π → ∀ cα ∈ Ico (0 : ℝ) 1,
      ∀ x zs vs ξ ξN, P.IsFeasible x zs vs ξ ξN → P.slackCost αf ξ ξN ≤ αf * P.γf →
        π (zs P.N) ∈ P.Vs ∧
        P.slackCost αf (P.wsSlack zs ξ) (P.wsTerminal zs (π (zs P.N))) ≤
          P.nextBound αf cα π zs ξ ξN ∧
        P.nextBound αf cα π zs ξ ξN ≤
          P.slackCost αf ξ ξN - (1 - cα) * ρ (P.slackCost αf ξ ξN) := by
  obtain ⟨α₀, hα₀, hws⟩ := P.exists_warmstart_decrease hstrict H
  refine ⟨α₀, hα₀, fun αf hαf ↦ ?_⟩
  obtain ⟨ρ, hρ, hdec⟩ := hws αf hαf
  refine ⟨ρ, hρ, fun π hπ cα hc x zs vs ξ ξN hfeas hcost ↦ ?_⟩
  obtain ⟨hDf, hle⟩ := hdec x zs vs ξ ξN hfeas hcost
  have h1 := hle _ (hπ _ hDf)
  have h2 := hρ.nonneg (P.slackCost_nonneg (hα₀.le.trans hαf) (ξ := ξ) hfeas.2.2.2.2.2)
  refine ⟨(hπ _ hDf).1, ?_, ?_⟩
  · rw [nextBound]
    exact le_add_of_nonneg_right (mul_nonneg hc.1 (by linarith))
  · rw [nextBound]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc.2.le)]

/-- The value of the slack variables stays below `α_f γ_f` along a run. -/
lemma IsRun.slackCost_le {P : RobustProblem X U W ι} {αf cα : ℝ} {π : X → U} {x : ℕ → X}
    {w : ℕ → W} {zs : ℕ → ℕ → X} {vs : ℕ → ℕ → U} {ξ : ℕ → ℕ → ι → ℝ} {ξN : ℕ → ℝ} {n : ℕ}
    (hrun : P.IsRun αf cα π x w zs vs ξ ξN n) (h0 : x 0 ∈ P.D αf)
    (hdec : ∀ k < n, P.slackCost αf (ξ k) (ξN k) ≤ αf * P.γf →
      P.nextBound αf cα π (zs k) (ξ k) (ξN k) ≤ P.slackCost αf (ξ k) (ξN k)) :
    ∀ k ≤ n, P.slackCost αf (ξ k) (ξN k) ≤ αf * P.γf := by
  intro k
  induction k with
  | zero => exact fun _ ↦ hrun.init.trans h0
  | succ k ih =>
    intro hk
    have h1 := ih (by lia)
    exact (hrun.bound k hk).trans ((hdec k hk h1).trans h1)

/-- **Theorem 2, recursive feasibility**: the problem (11) is feasible in the initial state, and
after every run up to time `n` it is feasible at time `n + 1`.  By `exists_optimal_multiobjective`
it then has an optimal solution. -/
theorem exists_recursive_feasibility (hstrict : P.StrictTerminal) {Δhf : X → ℝ}
    (H : IsCBFWith P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf}) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ π, P.IsTerminalPolicy Δhf π → ∀ cα ∈ Ico (0 : ℝ) 1,
      (∀ x, ∃ zs vs ξ ξN, P.IsFeasible x zs vs ξ ξN ∧ P.slackCost αf ξ ξN ≤ P.h αf x) ∧
      ∀ x w zs vs ξ ξN n, P.IsRun αf cα π x w zs vs ξ ξN n → x 0 ∈ P.D αf →
        ∃ zs' vs' ξ' ξN', P.IsFeasible (x (n + 1)) zs' vs' ξ' ξN' ∧
          P.slackCost αf ξ' ξN' ≤ P.nextBound αf cα π (zs n) (ξ n) (ξN n) := by
  obtain ⟨α₀, hα₀, hall⟩ := P.exists_run_decrease hstrict H
  refine ⟨α₀, hα₀, fun αf hαf π hπ cα hc ↦ ?_⟩
  have hα : 0 ≤ αf := hα₀.le.trans hαf
  obtain ⟨ρ, hρ, hdec⟩ := hall αf hαf
  refine ⟨fun x ↦ ?_, fun x w zs vs ξ ξN n hrun h0 ↦ ?_⟩
  · obtain ⟨zs, vs, ξ, ξN, hfeas, heq⟩ := (P.isLeast_h hα x).1
    exact ⟨zs, vs, ξ, ξN, hfeas, heq.ge⟩
  · have hle := hrun.slackCost_le h0 fun k hk hb ↦
      (hdec π hπ cα hc _ _ _ _ _ (hrun.feasible k hk.le) hb).2.2.trans (sub_le_self _
        (mul_nonneg (sub_nonneg.mpr hc.2.le) (hρ.nonneg
          (P.slackCost_nonneg hα (hrun.feasible k hk.le).2.2.2.2.2))))
    obtain ⟨hmem, hws, -⟩ :=
      hdec π hπ cα hc _ _ _ _ _ (hrun.feasible n le_rfl) (hle n le_rfl)
    rw [hrun.dynamics n le_rfl]
    exact ⟨_, _, _, _, P.isFeasible_warmstart (hrun.feasible n le_rfl) hmem
      (hrun.disturbance n le_rfl), hws⟩

/-- **Theorem 2, convergence**: suppose that the terminal safe set satisfies the tightened
constraints strictly, and that `α_f` is sufficiently large.  Then for all `c_α ∈ [0, 1)` there is a
class `𝒦ℒ` function `β` with `‖x(k)‖_𝒮 ≤ β(‖x(0)‖_𝒮, k)` for every run of Algorithm 2 which starts
in `𝒟`.  In particular the states converge to `𝒮 = {x | h(x) ≤ 0}`, and the chosen slack variables
converge to zero. -/
theorem exists_convergence (hstrict : P.StrictTerminal) {Δhf : X → ℝ}
    (H : IsCBFWith P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf}) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ cα ∈ Ico (0 : ℝ) 1, ∃ β, IsClassKL β ∧
      ∀ π, P.IsTerminalPolicy Δhf π → ∀ x w zs vs ξ ξN, x 0 ∈ P.D αf →
        (∀ n, P.IsRun αf cα π x w zs vs ξ ξN n →
          infDist (x n) (P.S αf) ≤ β (infDist (x 0) (P.S αf)) n) ∧
        ((∀ n, P.IsRun αf cα π x w zs vs ξ ξN n) →
          Tendsto (fun k ↦ P.slackCost αf (ξ k) (ξN k)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ infDist (x k) (P.S αf)) atTop (𝓝 0)) := by
  obtain ⟨α₁, hα₁, hall⟩ := P.exists_run_decrease hstrict H
  obtain ⟨α₂, -, hterm⟩ := P.exists_terminal_sets_subset hstrict
  refine ⟨max α₁ α₂, hα₁.trans_le (le_max_left _ _), fun αf hαf cα hc ↦ ?_⟩
  have hα : 0 ≤ αf := hα₁.le.trans ((le_max_left _ _).trans hαf)
  obtain ⟨ρ, hρ, hdec⟩ := hall αf ((le_max_left _ _).trans hαf)
  have hS : (P.S αf).Nonempty := by
    obtain ⟨z, hz⟩ := P.exists_hf_nonpos
    obtain ⟨e, he⟩ := P.nonempty_E
    exact ⟨z + e, (hterm αf ((le_max_right _ _).trans hαf)).1 z hz e he⟩
  have hρ' : IsClassK fun s ↦ (1 - cα) * ρ s := hρ.const_mul (sub_pos.mpr hc.2)
  obtain ⟨β, hβ, hdist⟩ := P.exists_dist_bound hα hS hρ'
  obtain ⟨β', hβ', hdecay⟩ := exists_decay_bound hρ' (αf * P.γf)
  refine ⟨β, hβ, fun π hπ x w zs vs ξ ξN h0 ↦ ?_⟩
  have hnn : ∀ n, P.IsRun αf cα π x w zs vs ξ ξN n → ∀ k ≤ n, 0 ≤ P.slackCost αf (ξ k) (ξN k) :=
    fun n hrun k hk ↦ P.slackCost_nonneg hα (hrun.feasible k hk).2.2.2.2.2
  have hle : ∀ n, P.IsRun αf cα π x w zs vs ξ ξN n →
      ∀ k ≤ n, P.slackCost αf (ξ k) (ξN k) ≤ αf * P.γf := fun n hrun ↦
    hrun.slackCost_le h0 fun k hk hb ↦
      (hdec π hπ cα hc _ _ _ _ _ (hrun.feasible k hk.le) hb).2.2.trans
        (sub_le_self _ (hρ'.nonneg (hnn n hrun k hk.le)))
  have hstep : ∀ n, P.IsRun αf cα π x w zs vs ξ ξN n → ∀ k < n,
      P.slackCost αf (ξ (k + 1)) (ξN (k + 1)) ≤ P.slackCost αf (ξ k) (ξN k) -
        (1 - cα) * ρ (P.slackCost αf (ξ k) (ξN k)) := fun n hrun k hk ↦
    (hrun.bound k hk).trans
      (hdec π hπ cα hc _ _ _ _ _ (hrun.feasible k hk.le) (hle n hrun k hk.le)).2.2
  have hbound : ∀ n, P.IsRun αf cα π x w zs vs ξ ξN n →
      infDist (x n) (P.S αf) ≤ β (infDist (x 0) (P.S αf)) n := fun n hrun ↦
    hdist x (fun k ↦ P.slackCost αf (ξ k) (ξN k)) n (fun k hk ↦
      ⟨P.h_le_slackCost hα (hrun.feasible k hk), hle n hrun k hk⟩) hrun.init (hstep n hrun)
  refine ⟨hbound, fun hrun ↦ ⟨?_, squeeze_zero (fun _ ↦ infDist_nonneg)
    (fun n ↦ hbound n (hrun n)) (hβ.tendsto _ infDist_nonneg)⟩⟩
  exact squeeze_zero (fun n ↦ hnn n (hrun n) n le_rfl)
    (fun n ↦ hdecay (fun k ↦ P.slackCost αf (ξ k) (ξN k)) n
      (fun k hk ↦ ⟨hnn n (hrun n) k hk, hle n (hrun n) k hk⟩) (hstep n (hrun n)))
    (hβ'.tendsto _ (hnn 0 (hrun 0) 0 le_rfl))

/-- Algorithm 2 has a run for every initial state in `𝒟` and for all disturbances in `𝒲`. -/
theorem exists_run (hstrict : P.StrictTerminal) {Δhf : X → ℝ}
    (H : IsCBFWith P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf}) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ π, P.IsTerminalPolicy Δhf π → ∀ cα ∈ Ico (0 : ℝ) 1, ∀ x₀ ∈ P.D αf,
      ∀ w : ℕ → W, (∀ k, w k ∈ P.Ws) → ∃ x zs vs ξ ξN, x 0 = x₀ ∧
        ∀ n, P.IsRun αf cα π x w zs vs ξ ξN n := by
  obtain ⟨α₀, hα₀, hall⟩ := P.exists_run_decrease hstrict H
  refine ⟨α₀, hα₀, fun αf hαf π hπ cα hc x₀ hx₀ w hw ↦ ?_⟩
  have hα : 0 ≤ αf := hα₀.le.trans hαf
  obtain ⟨ρ, hρ, hdec⟩ := hall αf hαf
  obtain ⟨zs₀, vs₀, ξ₀, ξN₀, hfeas₀, heq₀⟩ := (P.isLeast_h hα x₀).1
  -- always apply the warmstart sequence
  let T := X × (ℕ → X) × (ℕ → U) × (ℕ → ι → ℝ) × ℝ
  let step : ℕ → T → T := fun k s ↦ (P.next s.1 s.2.1 s.2.2.1 (w k),
    P.wsStates s.2.1 (π (s.2.1 P.N)), P.wsInputs s.2.2.1 (π (s.2.1 P.N)),
    P.wsSlack s.2.1 s.2.2.2.1, P.wsTerminal s.2.1 (π (s.2.1 P.N)))
  let s : ℕ → T := fun n ↦ Nat.rec (x₀, zs₀, vs₀, ξ₀, ξN₀) step n
  have hs : ∀ n, P.IsFeasible (s n).1 (s n).2.1 (s n).2.2.1 (s n).2.2.2.1 (s n).2.2.2.2 ∧
      P.slackCost αf (s n).2.2.2.1 (s n).2.2.2.2 ≤ αf * P.γf := by
    intro n
    induction n with
    | zero => exact ⟨hfeas₀, heq₀.ge.trans hx₀⟩
    | succ n ih =>
      obtain ⟨hmem, h1, h2⟩ := hdec π hπ cα hc _ _ _ _ _ ih.1 ih.2
      refine ⟨P.isFeasible_warmstart ih.1 hmem (hw n), (h1.trans h2).trans ((sub_le_self _ ?_).trans
        ih.2)⟩
      exact mul_nonneg (sub_nonneg.mpr hc.2.le)
        (hρ.nonneg (P.slackCost_nonneg hα ih.1.2.2.2.2.2))
  exact ⟨fun n ↦ (s n).1, fun n ↦ (s n).2.1, fun n ↦ (s n).2.2.1, fun n ↦ (s n).2.2.2.1,
    fun n ↦ (s n).2.2.2.2, rfl, fun n ↦ ⟨fun k _ ↦ hw k, fun k _ ↦ (hs k).1, heq₀.ge,
      fun k _ ↦ (hdec π hπ cα hc _ _ _ _ _ (hs k).1 (hs k).2).2.1, fun _ _ ↦ rfl⟩⟩

end RobustProblem

end Papers.arxiv_2503_19485
