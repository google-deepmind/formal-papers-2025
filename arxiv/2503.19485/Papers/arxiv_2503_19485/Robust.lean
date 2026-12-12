/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2503_19485.Warmstart

import Mathlib.Tactic

/-!
# Robust asymptotic stability of the robust predictive control algorithm

Section 4 of `arXiv:2503.19485v1`: Algorithm 1 and Theorem 1.

The paper cites the positivity and the continuity of the decrease of `h` along the closed loop.
Here the decrease is bounded below by a class `𝒦` function of `h`, see `exists_warmstart_decrease`.

## Main declarations

* `IsRobustlyAsymptoticallyStable`: robust asymptotic stability of a set.
* `RobustProblem.closedLoop`: the closed loop under Algorithm 1.
* `RobustProblem.exists_isRobustlyAsymptoticallyStable`: Theorem 1.
* `RobustProblem.exists_isCBF_h`: `h` is a nominal CBF according to Definition 1.
* `RobustProblem.exists_terminal_sets_subset`: `𝒮_f ⊕ ℰ ⊆ 𝒮` and `𝒟_f ⊕ ℰ ⊆ 𝒟`.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2503_19485

/-! ### Robust asymptotic stability -/

/-- `x` is a solution of `x(k+1) ∈ F(x(k), w(k))` with disturbances `w(k) ∈ 𝒲`. -/
@[expose] def IsSolution {X W : Type*} (F : X → W → Set X) (Ws : Set W) (x : ℕ → X) (w : ℕ → W) :
    Prop := ∀ k, w k ∈ Ws ∧ x (k + 1) ∈ F (x k) (w k)

/-- `𝒮` is robustly asymptotically stable within `𝒟` for `x(k+1) ∈ F(x(k), w(k))`.  The paper does
not state a definition; this is the property which its proof establishes for all disturbances in
`𝒲`.  The convergence `x(k) → 𝒮` is convergence of the distance `‖x(k)‖_𝒮` to `0`. -/
structure IsRobustlyAsymptoticallyStable {X W : Type*} [MetricSpace X] (F : X → W → Set X)
    (Ws : Set W) (S D : Set X) : Prop where
  /-- `𝒮` is compact. -/
  isCompact_set : IsCompact S
  /-- `𝒟` is compact. -/
  isCompact_domain : IsCompact D
  /-- `𝒮` is non-empty. -/
  nonempty : S.Nonempty
  /-- `𝒮 ⊆ 𝒟`. -/
  subset : S ⊆ D
  /-- `𝒮` is robustly positively invariant. -/
  invariant_set : ∀ x ∈ S, ∀ w ∈ Ws, F x w ⊆ S
  /-- `𝒟` is robustly positively invariant. -/
  invariant_domain : ∀ x ∈ D, ∀ w ∈ Ws, F x w ⊆ D
  /-- Stability. -/
  stable : ∀ ε > 0, ∃ δ > 0, ∀ x w, IsSolution F Ws x w → x 0 ∈ D → infDist (x 0) S < δ →
    ∀ k, infDist (x k) S < ε
  /-- Convergence from every state of `𝒟`. -/
  attractive : ∀ x w, IsSolution F Ws x w → x 0 ∈ D →
    Tendsto (fun k ↦ infDist (x k) S) atTop (𝓝 0)

/-- A class `𝒦` bound of one continuous function by another one on a compact set. -/
lemma exists_le_isClassK_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ x, 0 ≤ a x) (hab : ∀ x ∈ K, a x = 0 → b x ≤ 0) :
    ∃ σ, IsClassK σ ∧ ∀ x ∈ K, b x ≤ σ (a x) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hb.continuousOn
  obtain ⟨σ, hσ, hle⟩ := exists_le_isClassK (fun x : K ↦ a x) (fun x ↦ b x) (fun x ↦ ha0 x)
    (M := M) (fun x ↦ hM ⟨x, x.2, rfl⟩) fun ε hε ↦ by
      have hK' : IsCompact (K ∩ {x | ε ≤ b x}) := hK.inter_right (isClosed_le continuous_const hb)
      rcases (K ∩ {x | ε ≤ b x}).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun x _ ↦ not_lt.mp fun hlt ↦ ?_⟩
        have h1 : (x : X) ∈ K ∩ {x | ε ≤ b x} := ⟨x.2, hlt.le⟩
        rw [he] at h1
        exact h1.elim
      · obtain ⟨y, hy, hmin⟩ := hK'.exists_isMinOn hne ha.continuousOn
        have hy' : ε ≤ b y := hy.2
        have hpos : 0 < a y := lt_of_le_of_ne (ha0 y) fun h0 ↦ by linarith [hab y hy.1 h0.symm]
        refine ⟨a y / 2, half_pos hpos, fun z hz ↦ not_lt.mp fun hlt ↦ ?_⟩
        have : a y ≤ a z := hmin ⟨z.2, hlt.le⟩
        linarith
  exact ⟨σ, hσ, fun x hx ↦ hle ⟨x, hx⟩⟩

namespace RobustProblem
variable {X U W ι : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U] [NormedAddCommGroup W]
  [Fintype ι] (P : RobustProblem X U W ι)

/-! ### Algorithm 1 -/

/-- Optimal slack variables of the problem (7) in the state `x`. -/
@[expose] def IsOptimalSlack (αf : ℝ) (x : X) (ξ : ℕ → ι → ℝ) (ξN : ℝ) : Prop :=
  (∃ zs vs, P.IsFeasible x zs vs ξ ξN) ∧ P.slackCost αf ξ ξN = P.h αf x

/-- The closed loop under **Algorithm 1**.  First the optimal slack variables `ξ*` of (7) are
computed, and then a feasible solution `(𝐳, 𝐯)` of (8) with the slack variables `ξ*` is applied.

The algorithm applies an optimal solution of (8) for a primary objective `J` with a parameter `p_k`.
All results hold for every feasible solution, and therefore for every choice of `J` and `p_k`. -/
@[expose] def closedLoop (αf : ℝ) (x : X) (w : W) : Set X :=
  {y | ∃ ξ ξN, P.IsOptimalSlack αf x ξ ξN ∧
    ∃ zs vs, P.IsFeasible x zs vs ξ ξN ∧ y = P.next x zs vs w}

/-- **Feasibility** of (7) and (8) in every state. -/
theorem exists_isOptimalSlack {αf : ℝ} (hα : 0 ≤ αf) (x : X) :
    ∃ ξ ξN, P.IsOptimalSlack αf x ξ ξN := by
  obtain ⟨zs, vs, ξ, ξN, hfeas, heq⟩ := (P.isLeast_h hα x).1
  exact ⟨ξ, ξN, ⟨zs, vs, hfeas⟩, heq.symm⟩

lemma closedLoop_nonempty {αf : ℝ} (hα : 0 ≤ αf) (x : X) (w : W) :
    (P.closedLoop αf x w).Nonempty := by
  obtain ⟨ξ, ξN, hopt⟩ := P.exists_isOptimalSlack hα x
  obtain ⟨zs, vs, hfeas⟩ := hopt.1
  exact ⟨_, ξ, ξN, hopt, zs, vs, hfeas, rfl⟩

omit [Fintype ι] in
/-- A continuous primary objective which depends only on `z_0, …, z_N` and `v_0, …, v_{N-1}` attains
its minimum over a closed set of decisions. -/
lemma exists_min_objective {J : (ℕ → X) → (ℕ → U) → ℝ}
    (hJ : Continuous fun p : (ℕ → X) × (ℕ → U) ↦ J p.1 p.2) (x : X) {K : Set (X × (ℕ → U))}
    (hK : IsClosed K) (hne : (P.decisions ∩ K).Nonempty) : ∃ p ∈ P.decisions ∩ K,
      ∀ q ∈ P.decisions ∩ K, J (P.traj (x - p.1) p.2) p.2 ≤ J (P.traj (x - q.1) q.2) q.2 := by
  have hcont : Continuous fun p : X × (ℕ → U) ↦ J (P.traj (x - p.1) p.2) p.2 :=
    hJ.comp ((continuous_pi fun i ↦ (P.continuous_traj i).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).prodMk continuous_snd)
  obtain ⟨p, hp, hmin⟩ := (P.isCompact_decisions.inter_right hK).exists_isMinOn hne
    hcont.continuousOn
  exact ⟨p, hp, fun q hq ↦ hmin hq⟩

omit [Fintype ι] in
/-- Every feasible solution of (7) agrees up to time `N` with the trajectory of a decision. -/
lemma exists_decision {x : X} {zs : ℕ → X} {vs : ℕ → U} {ξ : ℕ → ι → ℝ} {ξN : ℝ}
    (hfeas : P.IsFeasible x zs vs ξ ξN) : ∃ q ∈ P.decisions,
      (∀ i ≤ P.N, zs i = P.traj (x - q.1) q.2 i) ∧ ∀ i < P.N, vs i = q.2 i := by
  obtain ⟨us, hus, heq⟩ := P.exists_mem_inputSeqs hfeas.2.2.1
  refine ⟨(x - zs 0, us), ⟨hfeas.1, hus⟩, ?_, heq⟩
  rw [sub_sub_cancel]
  exact P.eq_traj heq hfeas.2.1

omit [Fintype ι] in
/-- **The problem (8) has an optimal solution** for every continuous primary objective `J`, whenever
it is feasible. -/
theorem exists_optimal_objective {J : (ℕ → X) → (ℕ → U) → ℝ}
    (hJ : Continuous fun p : (ℕ → X) × (ℕ → U) ↦ J p.1 p.2)
    (hJN : ∀ zs zs' vs vs', (∀ i ≤ P.N, zs i = zs' i) → (∀ i < P.N, vs i = vs' i) →
      J zs vs = J zs' vs') {x : X} {ξ : ℕ → ι → ℝ} {ξN : ℝ}
    (hfeas : ∃ zs vs, P.IsFeasible x zs vs ξ ξN) : ∃ zs vs, P.IsFeasible x zs vs ξ ξN ∧
      ∀ zs' vs', P.IsFeasible x zs' vs' ξ ξN → J zs vs ≤ J zs' vs' := by
  let K : Set (X × (ℕ → U)) := {p | (∀ i < P.N, ∀ j,
    P.worst (P.traj (x - p.1) p.2 i) j ≤ ξ i j - P.Δ i) ∧ P.hf (P.traj (x - p.1) p.2 P.N) ≤ ξN}
  have htraj : ∀ i, Continuous fun p : X × (ℕ → U) ↦ P.traj (x - p.1) p.2 i := fun i ↦
    (P.continuous_traj i).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have hK : IsClosed K := by
    have : {p : X × (ℕ → U) | ∀ i < P.N, ∀ j,
        P.worst (P.traj (x - p.1) p.2 i) j ≤ ξ i j - P.Δ i} = ⋂ i, ⋂ (_ : i < P.N), ⋂ j,
          {p | P.worst (P.traj (x - p.1) p.2 i) j ≤ ξ i j - P.Δ i} := by ext; simp
    have h1 : IsClosed {p : X × (ℕ → U) | ∀ i < P.N, ∀ j,
        P.worst (P.traj (x - p.1) p.2 i) j ≤ ξ i j - P.Δ i} := by
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
        isClosed_le ((P.continuous_worst j).comp (htraj i)) continuous_const
    have h2 : IsClosed {p : X × (ℕ → U) | P.hf (P.traj (x - p.1) p.2 P.N) ≤ ξN} :=
      isClosed_le (P.continuous_hf.comp (htraj _)) continuous_const
    exact h1.and h2
  have hmem : ∀ zs vs, P.IsFeasible x zs vs ξ ξN → ∃ q ∈ P.decisions ∩ K,
      (∀ i ≤ P.N, zs i = P.traj (x - q.1) q.2 i) ∧ ∀ i < P.N, vs i = q.2 i := fun zs vs h ↦ by
    obtain ⟨q, hq, h1, h2⟩ := P.exists_decision h
    refine ⟨q, ⟨hq, fun i hi j ↦ ?_, ?_⟩, h1, h2⟩
    · rw [← h1 i hi.le]
      exact (P.mem_pontryaginDiff_iff _ _ _).mp (h.2.2.2.1 i hi).1 j
    · rw [← h1 _ le_rfl]
      exact h.2.2.2.2.1
  obtain ⟨zs₀, vs₀, h₀⟩ := hfeas
  obtain ⟨q₀, hq₀, -⟩ := hmem _ _ h₀
  obtain ⟨p, ⟨hp, hpK⟩, hmin⟩ := P.exists_min_objective hJ x hK ⟨q₀, hq₀⟩
  refine ⟨P.traj (x - p.1) p.2, p.2, ⟨(P.isFeasible_traj (x := x) hp.1 hp.2).1, fun _ _ ↦ rfl,
    fun i _ ↦ hp.2 i (mem_univ i), fun i hi ↦ ⟨(P.mem_pontryaginDiff_iff _ _ _).mpr (hpK.1 i hi),
      (h₀.2.2.2.1 i hi).2⟩, hpK.2, h₀.2.2.2.2.2⟩, fun zs' vs' h' ↦ ?_⟩
  obtain ⟨q, hq, h1, h2⟩ := hmem _ _ h'
  rw [hJN zs' _ vs' _ h1 h2]
  exact hmin q hq

/-! ### Theorem 1 -/

/-- The decrease of `h` along the closed loop, uniformly over all disturbances and all solutions
which Algorithm 1 may choose (part 3 of the proof of Theorem 1). -/
theorem exists_closedLoop_decrease (hstrict : P.StrictTerminal) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∃ ρ, IsClassK ρ ∧ ∀ x ∈ P.D αf, ∀ w ∈ P.Ws, ∀ y ∈ P.closedLoop αf x w,
      P.h αf y ≤ P.h αf x - ρ (P.h αf x) := by
  obtain ⟨Δhf, H⟩ := P.isCBF_hf'
  obtain ⟨α₀, hα₀, hws⟩ := P.exists_warmstart_decrease hstrict H
  refine ⟨α₀, hα₀, fun αf hαf ↦ ?_⟩
  obtain ⟨ρ, hρ, hdec⟩ := hws αf hαf
  refine ⟨ρ, hρ, fun x hx w hw y hy ↦ ?_⟩
  obtain ⟨ξ, ξN, ⟨-, hopt⟩, zs, vs, hfeas, rfl⟩ := hy
  obtain ⟨hDf, hle⟩ := hdec x zs vs ξ ξN hfeas (hopt ▸ hx)
  obtain ⟨vf, hvf, -⟩ := H.exists_safeInput P.continuous_nom P.isCompact_Vs hDf
  rw [← hopt]
  exact (P.h_le_slackCost (hα₀.le.trans hαf) (P.isFeasible_warmstart hfeas hvf.1 hw)).trans
    (hle vf hvf)

/-- The value of `h` around the terminal domain: `h(z + e) ≤ α_f max {0, h_f(z)}` for `z ∈ 𝒟_f` and
`e ∈ ℰ`. -/
lemma exists_h_le_terminal (hstrict : P.StrictTerminal) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ z, P.hf z ≤ P.γf → ∀ e ∈ P.E, P.h αf (z + e) ≤ αf * max 0 (P.hf z) := by
  obtain ⟨Δhf, H⟩ := P.isCBF_hf'
  obtain ⟨α, hα, α₀, hα₀, hterm⟩ := P.exists_terminal_decrease hstrict H
  refine ⟨α₀, hα₀, fun αf hαf z hz e he ↦ ?_⟩
  have hαpos : 0 < αf := hα₀.trans_le hαf
  have : Nonempty U := ⟨P.Vs_nonempty.choose⟩
  choose! π hπ hπ' using fun (y : X) (hy : P.hf y ≤ P.γf) ↦
    H.exists_safeInput P.continuous_nom P.isCompact_Vs hy
  let y : ℕ → X := fun i ↦ (fun y ↦ P.nom y (π y))^[i] z
  have hysucc : ∀ i, y (i + 1) = P.nom (y i) (π (y i)) := fun i ↦
    Function.iterate_succ_apply' _ _ _
  have hy : ∀ i, P.hf (y i) ≤ P.γf := fun i ↦ by
    induction i with
    | zero => exact hz
    | succ i ih => rw [hysucc]; exact hπ' _ ih
  have htraj : ∀ i, P.traj z (fun i ↦ π (y i)) i = y i := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih => rw [traj, ih, hysucc]
  have htel : ∀ n ≤ P.N, αf * max 0 (P.hf (y n)) +
      ∑ i ∈ Finset.range n, P.penalty (y i) (P.Δ i) ≤ αf * max 0 (P.hf z) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ by simp [y]
    | succ n ih =>
      intro hn
      have h1 := hterm αf hαf _ (hy n) _ (hπ _ (hy n))
      have h2 := P.penalty_mono (y n) (P.Δ_strictMono.monotone (show n ≤ P.N - 1 by lia))
      have h3 := mul_nonneg (half_pos hαpos).le (hα.nonneg (le_max_left 0 (P.hf (y n))))
      rw [Finset.sum_range_succ, hysucc]
      linarith [ih (by lia)]
  have h1 := P.h_le_cost hαpos.le (x := z + e) (vs := fun i ↦ π (y i)) he fun i _ ↦ (hπ _ (hy i)).1
  rw [add_sub_cancel_right, cost] at h1
  simp only [htraj] at h1
  exact h1.trans (htel P.N le_rfl)

/-- The predictive control barrier function enlarges the safe set and the domain of the terminal
CBF: `𝒮_f ⊕ ℰ ⊆ 𝒮` and `𝒟_f ⊕ ℰ ⊆ 𝒟`. -/
theorem exists_terminal_sets_subset (hstrict : P.StrictTerminal) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, (∀ z, P.hf z ≤ 0 → ∀ e ∈ P.E, z + e ∈ P.S αf) ∧
      ∀ z, P.hf z ≤ P.γf → ∀ e ∈ P.E, z + e ∈ P.D αf := by
  obtain ⟨α₀, hα₀, hle⟩ := P.exists_h_le_terminal hstrict
  refine ⟨α₀, hα₀, fun αf hαf ↦ ⟨fun z hz e he ↦ ?_, fun z hz e he ↦ ?_⟩⟩
  · have h1 := hle αf hαf z (hz.trans P.γf_pos.le) e he
    rw [max_eq_left hz, mul_zero] at h1
    exact h1
  · exact (hle αf hαf z hz e he).trans (mul_le_mul_of_nonneg_left (max_le P.γf_pos.le hz)
      (hα₀.le.trans hαf))

/-- If an upper bound `v` of `h` along a sequence of states decreases by `ρ(v)`, then the distance
to the safe set decays uniformly. -/
lemma exists_dist_bound {αf : ℝ} (hα : 0 ≤ αf) (hS : (P.S αf).Nonempty) {ρ : ℝ → ℝ}
    (hρ : IsClassK ρ) : ∃ β, IsClassKL β ∧ ∀ (x : ℕ → X) (v : ℕ → ℝ) (n : ℕ),
      (∀ k ≤ n, P.h αf (x k) ≤ v k ∧ v k ≤ αf * P.γf) → v 0 ≤ P.h αf (x 0) →
      (∀ k < n, v (k + 1) ≤ v k - ρ (v k)) →
        infDist (x n) (P.S αf) ≤ β (infDist (x 0) (P.S αf)) n := by
  have hcont := P.continuous_h hα
  obtain ⟨β, hβ, hdecay⟩ := exists_decay_bound hρ (αf * P.γf)
  obtain ⟨α₂, hα₂, hup⟩ := exists_le_isClassK_of_isCompact (P.isCompact_D hα)
    (a := fun x ↦ infDist x (P.S αf)) (b := P.h αf) (continuous_infDist_pt _) hcont
    (fun _ ↦ infDist_nonneg) fun x _ h0 ↦
      ((P.isCompact_S hα).isClosed.mem_iff_infDist_zero hS).mpr h0
  obtain ⟨η, hη, hlow⟩ := exists_le_isClassK_of_isCompact (P.isCompact_D hα)
    (a := P.h αf) (b := fun x ↦ infDist x (P.S αf)) hcont (continuous_infDist_pt _)
    (P.h_nonneg hα) fun x _ h0 ↦ (infDist_zero_of_mem (show x ∈ P.S αf from h0.le)).le
  refine ⟨_, hβ.comp hη hα₂, fun x v n hv h0 hdec ↦ ?_⟩
  have hnn : ∀ k ≤ n, 0 ≤ v k := fun k hk ↦ (P.h_nonneg hα _).trans (hv k hk).1
  have hD : ∀ k ≤ n, x k ∈ P.D αf := fun k hk ↦ (hv k hk).1.trans (hv k hk).2
  have h1 := hdecay v n (fun k hk ↦ ⟨hnn k hk, (hv k hk).2⟩) hdec
  have h2 : v 0 ≤ α₂ (infDist (x 0) (P.S αf)) := h0.trans (hup _ (hD 0 (Nat.zero_le n)))
  calc infDist (x n) (P.S αf) ≤ η (P.h αf (x n)) := hlow _ (hD n le_rfl)
    _ ≤ η (v n) := hη.mono (P.h_nonneg hα _) (hv n le_rfl).1
    _ ≤ η (β (v 0) n) := hη.mono (hnn n le_rfl) h1
    _ ≤ _ := hη.mono ((hβ.isClassK n).nonneg (hnn 0 (Nat.zero_le n)))
      ((hβ.isClassK n).mono (hnn 0 (Nat.zero_le n)) h2)

/-- **Theorem 1**: suppose that the terminal safe set satisfies the tightened constraints strictly,
and that `α_f` is sufficiently large.  Then `𝒮 = {x | h(x) ≤ 0}` is robustly asymptotically stable
within `𝒟 = {x | h(x) ≤ α_f γ_f}` under Algorithm 1.  Moreover `‖x(k)‖_𝒮 ≤ β(‖x(0)‖_𝒮, k)`, where
`β` is of class `𝒦ℒ` and does not depend on the disturbances nor on the solutions chosen by the
algorithm.

Recursive feasibility holds as (7) and (8) are feasible in every state, see `isLeast_h` and
`exists_isOptimalSlack`. -/
theorem exists_isRobustlyAsymptoticallyStable (hstrict : P.StrictTerminal) :
    ∃ α₀ > 0, ∀ αf ≥ α₀,
      IsRobustlyAsymptoticallyStable (P.closedLoop αf) P.Ws (P.S αf) (P.D αf) ∧
      ∃ β, IsClassKL β ∧ ∀ x w, IsSolution (P.closedLoop αf) P.Ws x w → x 0 ∈ P.D αf →
        ∀ k, infDist (x k) (P.S αf) ≤ β (infDist (x 0) (P.S αf)) k := by
  obtain ⟨α₁, hα₁, hdec⟩ := P.exists_closedLoop_decrease hstrict
  obtain ⟨α₂, -, hterm⟩ := P.exists_terminal_sets_subset hstrict
  refine ⟨max α₁ α₂, hα₁.trans_le (le_max_left _ _), fun αf hαf ↦ ?_⟩
  have hα : 0 < αf := (hα₁.trans_le (le_max_left _ _)).trans_le hαf
  obtain ⟨ρ, hρ, hstep⟩ := hdec αf ((le_max_left _ _).trans hαf)
  have hS : (P.S αf).Nonempty := by
    obtain ⟨z, hz⟩ := P.exists_hf_nonpos
    obtain ⟨e, he⟩ := P.nonempty_E
    exact ⟨z + e, (hterm αf ((le_max_right _ _).trans hαf)).1 z hz e he⟩
  have hmono : ∀ x ∈ P.D αf, ∀ w ∈ P.Ws, ∀ y ∈ P.closedLoop αf x w, P.h αf y ≤ P.h αf x :=
    fun x hx w hw y hy ↦
      (hstep x hx w hw y hy).trans (sub_le_self _ (hρ.nonneg (P.h_nonneg hα.le x)))
  have hinv : ∀ x ∈ P.D αf, ∀ w ∈ P.Ws, P.closedLoop αf x w ⊆ P.D αf := fun x hx w hw y hy ↦
    (hmono x hx w hw y hy).trans hx
  obtain ⟨β, hβ, hdist⟩ := P.exists_dist_bound hα.le hS hρ
  have hbound : ∀ x w, IsSolution (P.closedLoop αf) P.Ws x w → x 0 ∈ P.D αf →
      ∀ k, infDist (x k) (P.S αf) ≤ β (infDist (x 0) (P.S αf)) k := fun x w hx h0 k ↦ by
    have hmem : ∀ k, x k ∈ P.D αf := fun k ↦ by
      induction k with
      | zero => exact h0
      | succ k ih => exact hinv _ ih _ (hx k).1 (hx k).2
    exact hdist x (fun k ↦ P.h αf (x k)) k (fun j _ ↦ ⟨le_rfl, hmem j⟩) le_rfl
      fun j _ ↦ hstep _ (hmem j) _ (hx j).1 _ (hx j).2
  refine ⟨⟨P.isCompact_S hα.le, P.isCompact_D hα.le, hS, P.S_subset_D hα.le,
    fun x hx w hw y hy ↦ (hmono x (P.S_subset_D hα.le hx) w hw y hy).trans hx, hinv,
    fun ε hε ↦ ?_, fun x w hx h0 ↦ squeeze_zero (fun _ ↦ infDist_nonneg) (hbound x w hx h0)
      (hβ.tendsto _ infDist_nonneg)⟩, β, hβ, hbound⟩
  obtain ⟨δ, hδ, hsmall⟩ := (hβ.isClassK 0).exists_le hε
  exact ⟨δ, hδ, fun x w hx h0 hxδ k ↦ ((hbound x w hx h0 k).trans
    (hβ.antitone _ infDist_nonneg (Nat.zero_le k))).trans_lt (hsmall _ infDist_nonneg hxδ.le)⟩

/-- **`h` is a nominal CBF** according to Definition 1 with safe set `𝒮` and domain `𝒟`, as
announced at the beginning of the proof of Theorem 1.  For `ℰ = {0}`, `κ = 0` and dynamics without
influence of the disturbance, this is the result on the nominal PCBF (5) which the paper cites in
Section 3. -/
theorem exists_isCBF_h (hstrict : P.StrictTerminal) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, safeSet (P.h αf) (P.D αf) = P.S αf ∧
      IsCBF P.nom P.Us (P.h αf) (P.D αf) := by
  obtain ⟨α₁, hα₁, hdec⟩ := P.exists_closedLoop_decrease hstrict
  obtain ⟨α₂, -, hstab⟩ := P.exists_isRobustlyAsymptoticallyStable hstrict
  refine ⟨max α₁ α₂, hα₁.trans_le (le_max_left _ _), fun αf hαf ↦ ?_⟩
  have hα : 0 < αf := (hα₁.trans_le (le_max_left _ _)).trans_le hαf
  obtain ⟨ρ, hρ, hstep⟩ := hdec αf ((le_max_left _ _).trans hαf)
  have hSD := P.safeSet_h hα.le
  have hcont := P.continuous_h hα.le
  have hnn := P.h_nonneg hα.le
  have key : ∀ x ∈ P.D αf, ∃ u ∈ P.Us, P.nom x u ∈ P.D αf ∧
      P.h αf (P.nom x u) ≤ P.h αf x - ρ (P.h αf x) := fun x hx ↦ by
    obtain ⟨ξ, ξN, hopt⟩ := P.exists_isOptimalSlack hα.le x
    obtain ⟨zs, vs, hfeas⟩ := hopt.1
    have h1 := hstep x hx 0 P.zero_mem_Ws _ ⟨ξ, ξN, hopt, zs, vs, hfeas, rfl⟩
    exact ⟨vs 0 + P.κ (x - zs 0), P.applied_input_mem (hfeas.2.2.1 0 P.N_pos) hfeas.1,
      (h1.trans (sub_le_self _ (hρ.nonneg (hnn x)))).trans hx, h1⟩
  have hiff := nextInf_le_iff (h := P.h αf) P.continuous_nom P.isCompact_Us
    (P.isCompact_D hα.le).isClosed hcont.continuousOn
  refine ⟨hSD, fun x ↦ ρ (P.h αf x), P.isCompact_D hα.le, hSD ▸ P.isCompact_S hα.le,
    hSD ▸ (hstab αf ((le_max_right _ _).trans hαf)).1.nonempty, hcont.continuousOn,
    (hρ.continuousOn.comp_continuous hcont hnn).continuousOn, fun x hx ↦ ?_, fun x hx ↦
      (hiff x _).mpr (key x hx.1), fun x hx ↦ ?_⟩
  · exact hρ.pos (not_le.mp fun h ↦ hx.2 ⟨hx.1, h⟩)
  · obtain ⟨u, hu, hmem, hle⟩ := key x hx.1
    exact (hiff x _).mpr ⟨u, hu, hmem,
      (hle.trans (sub_le_self _ (hρ.nonneg (hnn x)))).trans hx.2⟩

end RobustProblem

end Papers.arxiv_2503_19485
