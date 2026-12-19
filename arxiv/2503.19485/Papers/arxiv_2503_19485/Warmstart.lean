/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_19485.Problem

import Mathlib.Tactic

/-!
# The warmstart sequence

The candidate solution (9) and the warmstart sequence (10) of `arXiv:2503.19485v1`.  Both shift a
feasible solution by one time step and append a terminal input.  This file proves part 2 of the
proof of Theorem 1, that the shifted solution is feasible for every disturbance, and that its value
decreases at a uniform rate.

Two misprints in (9) and (10) are corrected.  The slack variable `ξ̃_i` for `i ≤ N - 2` is computed
from `ξ_{i+1}` and not from `ξ_i`.  The slack variable `ξ̃_{N-1}` uses the worst case of `c_x` over
the error set `ℰ`, because the state constraints are tightened by `ℰ`.

## Main declarations

* `RobustProblem.StrictTerminal`: the assumption on the terminal set which replaces
  `𝒮_f ⊆ 𝒳̄_{N-1}(0) ⊖ ℰ`.
* `RobustProblem.isFeasible_warmstart`: the warmstart sequence is feasible.
* `RobustProblem.exists_warmstart_decrease`: the decrease of the value of the slack variables.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2503_19485
namespace RobustProblem
variable {X U W ι : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U] [NormedAddCommGroup W]
  (P : RobustProblem X U W ι)

/-- The strict form `c_x(z + e) < -Δ_{N-1}` for `z ∈ 𝒮_f` and `e ∈ ℰ` of the inclusion
`𝒮_f ⊆ 𝒳̄_{N-1}(0) ⊖ ℰ` in Assumption 4.  With the inclusion itself the main theorems fail, see
`Examples.lean`. -/
@[expose] def StrictTerminal : Prop :=
  ∀ z, P.hf z ≤ 0 → ∀ e ∈ P.E, ∀ j, P.c (z + e) j < -P.Δ (P.N - 1)

/-- The warmstart states `(z_1, …, z_N, f(z_N, v_f, 0))`. -/
@[expose] def wsStates (zs : ℕ → X) (vf : U) (i : ℕ) : X :=
  if i < P.N then zs (i + 1) else P.nom (zs P.N) vf

/-- The warmstart inputs `(v_1, …, v_{N-1}, v_f)`. -/
@[expose] def wsInputs (vs : ℕ → U) (vf : U) (i : ℕ) : U := if i + 1 < P.N then vs (i + 1) else vf

/-- The warmstart slack variables `ξ̃_i` for `i < N`, as functions of `z_N` and `ξ`. -/
@[expose] noncomputable def wsSlack (zs : ℕ → X) (ξ : ℕ → ι → ℝ) (i : ℕ) (j : ι) : ℝ :=
  if i + 1 < P.N then max 0 (ξ (i + 1) j + (P.Δ i - P.Δ (i + 1)))
  else max 0 (P.worst (zs P.N) j + P.Δ (P.N - 1))

/-- The terminal warmstart slack variable `ξ̃_N`. -/
@[expose] noncomputable def wsTerminal (zs : ℕ → X) (vf : U) : ℝ :=
  max 0 (P.hf (P.nom (zs P.N) vf))

/-- The next state `f(x, v_0 + κ(x - z_0), w)` if a nominal solution `(𝐳, 𝐯)` is applied. -/
@[expose] def next (x : X) (zs : ℕ → X) (vs : ℕ → U) (w : W) : X :=
  P.f x (vs 0 + P.κ (x - zs 0)) w

/-- **Part 2 of the proof of Theorem 1**: for every disturbance, the warmstart sequence is feasible
in the next state. -/
theorem isFeasible_warmstart {x : X} {zs : ℕ → X} {vs : ℕ → U} {ξ : ℕ → ι → ℝ} {ξN : ℝ}
    (hfeas : P.IsFeasible x zs vs ξ ξN) {vf : U} (hvf : vf ∈ P.Vs) {w : W} (hw : w ∈ P.Ws) :
    P.IsFeasible (P.next x zs vs w) (P.wsStates zs vf) (P.wsInputs vs vf) (P.wsSlack zs ξ)
      (P.wsTerminal zs vf) := by
  obtain ⟨h0, hdyn, hvs, hξ, -, -⟩ := hfeas
  have hN := P.N_pos
  refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ⟨?_, fun j ↦ ?_⟩, ?_, le_max_left _ _⟩
  · rw [wsStates, ite_eq_left hN, hdyn 0 hN]
    exact P.rpi x (zs 0) h0 (vs 0) (hvs 0 hN) w hw
  · have h1 : P.wsStates zs vf i = zs (i + 1) := ite_eq_left hi
    rw [h1, wsStates, wsInputs]
    split_ifs with h
    · exact hdyn (i + 1) h
    · have h2 : i + 1 = P.N := by lia
      rw [h2]
  · rw [wsInputs]
    split_ifs with h
    · exact hvs (i + 1) h
    · exact hvf
  · have h1 : P.wsStates zs vf i = zs (i + 1) := ite_eq_left hi
    rw [h1]
    refine (P.mem_pontryaginDiff_iff _ _ _).mpr fun j ↦ ?_
    rw [wsSlack]
    split_ifs with h
    · have h2 := (P.mem_pontryaginDiff_iff _ _ _).mp (hξ (i + 1) h).1 j
      linarith [le_max_right 0 (ξ (i + 1) j + (P.Δ i - P.Δ (i + 1)))]
    · have h2 : i + 1 = P.N := by lia
      have h3 : P.N - 1 = i := by lia
      rw [h2, h3]
      linarith [le_max_right 0 (P.worst (zs P.N) j + P.Δ i)]
  · rw [wsSlack]
    split_ifs <;> exact le_max_left _ _
  · have h1 : P.wsStates zs vf P.N = P.nom (zs P.N) vf := ite_eq_right (lt_irrefl _)
    rw [h1]
    exact le_max_right _ _

section Decrease
variable [Fintype ι]

/-- The decrease of the terminal CBF outweighs the slack of the terminal state, if `α_f` is
sufficiently large. -/
lemma exists_terminal_decrease (hstrict : P.StrictTerminal) {Δhf : X → ℝ}
    (H : IsCBFWith P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf}) :
    ∃ α, IsClassK α ∧ ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ z, P.hf z ≤ P.γf →
      ∀ v ∈ safeInputs P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf} z,
        P.penalty z (P.Δ (P.N - 1)) + αf * max 0 (P.hf (P.nom z v)) ≤
          αf * max 0 (P.hf z) - αf / 2 * α (max 0 (P.hf z)) := by
  obtain ⟨α, hα, hdec⟩ := H.exists_decrease
  set V : Set X := {z | ∀ j, P.worst z j < -P.Δ (P.N - 1)} with hV
  have hVopen : IsOpen V := by
    have : V = ⋂ j, {z | P.worst z j < -P.Δ (P.N - 1)} := by ext; simp [hV]
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (P.continuous_worst j) continuous_const
  have hSV : ∀ z, P.hf z ≤ 0 → z ∈ V := fun z hz j ↦ by
    have hc : Continuous fun e ↦ P.c (z + e) j :=
      (P.continuous_pair j).comp (continuous_const.prodMk continuous_id)
    obtain ⟨e, he, heq⟩ := (P.isCompact_E.image hc).sSup_mem (P.nonempty_E.image _)
    change P.c (z + e) j = P.worst z j at heq
    rw [← heq]
    exact hstrict z hz e he j
  have hK : IsCompact ({z | P.hf z ≤ P.γf} \ V) := H.isCompact_domain.diff hVopen
  obtain ⟨α₀, hα₀, hbig⟩ : ∃ α₀ > 0, ∀ z ∈ {z | P.hf z ≤ P.γf} \ V,
      P.penalty z (P.Δ (P.N - 1)) ≤ α₀ / 2 * α (max 0 (P.hf z)) := by
    rcases ({z | P.hf z ≤ P.γf} \ V).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz ↦ by rw [he] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne P.continuous_hf.continuousOn
      obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne
        (P.continuous_penalty (P.Δ (P.N - 1))).continuousOn
      have hpos : 0 < P.hf z₀ := not_le.mp fun h ↦ hz₀.2 (hSV z₀ h)
      have hm := hα.pos hpos
      have hp := P.penalty_nonneg z₁ (P.Δ (P.N - 1))
      refine ⟨2 * (P.penalty z₁ (P.Δ (P.N - 1)) + 1) / α (P.hf z₀), by positivity, fun z hz ↦ ?_⟩
      have h1 : P.penalty z (P.Δ (P.N - 1)) ≤ P.penalty z₁ (P.Δ (P.N - 1)) := hmax hz
      have h2 : α (P.hf z₀) ≤ α (max 0 (P.hf z)) :=
        hα.mono hpos.le ((hmin hz).trans (le_max_right _ _))
      calc P.penalty z (P.Δ (P.N - 1)) ≤ P.penalty z₁ (P.Δ (P.N - 1)) + 1 := by linarith
        _ = 2 * (P.penalty z₁ (P.Δ (P.N - 1)) + 1) / α (P.hf z₀) / 2 * α (P.hf z₀) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine ⟨α, hα, α₀, hα₀, fun αf hαf z hz v hv ↦ ?_⟩
  have hαpos : 0 < αf := hα₀.trans_le hαf
  have h1 := mul_le_mul_of_nonneg_left (hdec z hz v hv) hαpos.le
  have h2 := hα.nonneg (le_max_left 0 (P.hf z))
  by_cases hzV : z ∈ V
  · rw [P.penalty_eq_zero fun j ↦ by linarith [hzV j]]
    nlinarith
  · have h3 := hbig z ⟨hz, hzV⟩
    have h4 := mul_le_mul_of_nonneg_right hαf h2
    nlinarith

/-- A constraint tightening by `δ` reduces a non-negative vector of norm at most `M` at least by the
factor `1 - min {1, δ / M}`. -/
lemma norm_shrink_le {ξ : ι → ℝ} (hξ : ∀ j, 0 ≤ ξ j) {M δ θ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ)
    (hnorm : ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ ι)‖ ≤ M) (hθ1 : θ ≤ 1) (hθ : θ ≤ δ / M) :
    ‖(WithLp.toLp 2 (fun j ↦ max 0 (ξ j - δ)) : EuclideanSpace ℝ ι)‖ ≤
      (1 - θ) * ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ ι)‖ := by
  have h1 : ‖(WithLp.toLp 2 (fun j ↦ (1 - θ) * ξ j) : EuclideanSpace ℝ ι)‖ =
      (1 - θ) * ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ ι)‖ := by
    have : (WithLp.toLp 2 (fun j ↦ (1 - θ) * ξ j) : EuclideanSpace ℝ ι) =
        (1 - θ) • WithLp.toLp 2 ξ := rfl
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
  rw [← h1]
  refine norm_toLp_le (fun _ ↦ le_max_left _ _) fun j ↦
    max_le (mul_nonneg (by linarith) (hξ j)) ?_
  have h2 : ξ j ≤ M := ((le_abs_self _).trans
    (PiLp.norm_apply_le (WithLp.toLp 2 ξ : EuclideanSpace ℝ ι) j)).trans hnorm
  have h3 : θ * ξ j ≤ δ := by
    calc θ * ξ j ≤ δ / M * ξ j := mul_le_mul_of_nonneg_right hθ (hξ j)
      _ ≤ δ / M * M := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ := div_mul_cancel₀ _ hM.ne'
  linarith

/-- **The decrease of the warmstart sequence.**  If the terminal set satisfies the constraints
strictly and `α_f` is sufficiently large, then the value `h̃` of the slack variables decreases by at
least `ρ(h̃(ξ))`, where `ρ` is of class `𝒦`.  The rate is uniform over all feasible solutions with
value at most `α_f γ_f`, which need not be optimal, and over all safe terminal inputs. -/
theorem exists_warmstart_decrease (hstrict : P.StrictTerminal) {Δhf : X → ℝ}
    (H : IsCBFWith P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf}) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∃ ρ, IsClassK ρ ∧ ∀ x zs vs ξ ξN, P.IsFeasible x zs vs ξ ξN →
      P.slackCost αf ξ ξN ≤ αf * P.γf → P.hf (zs P.N) ≤ P.γf ∧
      ∀ vf ∈ safeInputs P.nom P.Vs P.hf Δhf {z | P.hf z ≤ P.γf} (zs P.N),
        P.slackCost αf (P.wsSlack zs ξ) (P.wsTerminal zs vf) ≤
          P.slackCost αf ξ ξN - ρ (P.slackCost αf ξ ξN) := by
  obtain ⟨α, hα, α₀, hα₀, hterm⟩ := P.exists_terminal_decrease hstrict H
  refine ⟨α₀, hα₀, fun αf hαf ↦ ?_⟩
  have hαpos : 0 < αf := hα₀.trans_le hαf
  have hM : 0 < αf * P.γf := mul_pos hαpos P.γf_pos
  have hΔ : ∀ i, 0 < P.Δ (i + 1) - P.Δ i := fun i ↦
    sub_pos.mpr (P.Δ_strictMono (Nat.lt_succ_self i))
  -- the factor by which the slack variables of the state constraints are reduced
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ i < P.N, θ ≤ (P.Δ (i + 1) - P.Δ i) / (αf * P.γf) := by
    obtain ⟨k, -, hk⟩ := (Finset.range P.N).exists_min_image
      (fun i ↦ (P.Δ (i + 1) - P.Δ i) / (αf * P.γf)) ⟨0, Finset.mem_range.mpr P.N_pos⟩
    exact ⟨min 1 ((P.Δ (k + 1) - P.Δ k) / (αf * P.γf)), lt_min one_pos (div_pos (hΔ k) hM),
      min_le_left _ _, fun i hi ↦ (min_le_right _ _).trans (hk i (Finset.mem_range.mpr hi))⟩
  -- the rate, in terms of the sum `A` of the slacks, the terminal slack `r` and `t = max {0, h_f}`
  obtain ⟨ρ, hρ, hrate⟩ := exists_isClassK_le
    (fun p : {p : ℝ × ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1} ↦ αf * p.1.2.1 + p.1.1)
    (fun p ↦ θ * p.1.1 + αf * (p.1.2.1 - p.1.2.2) + αf / 2 * α p.1.2.2)
    (fun p ↦ add_nonneg (mul_nonneg hαpos.le (p.2.2.1.trans p.2.2.2)) p.2.1)
    (fun p ↦ add_nonneg (add_nonneg (mul_nonneg hθ0.le p.2.1)
      (mul_nonneg hαpos.le (sub_nonneg.mpr p.2.2.2)))
        (mul_nonneg (half_pos hαpos).le (hα.nonneg p.2.2.1))) fun ε hε ↦ by
      have hε' : 0 < ε / (3 * αf) := by positivity
      refine ⟨min (θ * (ε / 3)) (min (ε / 3) (αf / 2 * α (ε / (3 * αf)))),
        lt_min (by positivity) (lt_min (by positivity) (mul_pos (half_pos hαpos) (hα.pos hε'))), ?_⟩
      rintro ⟨⟨A, r, t⟩, hA, ht, htr⟩ hsum
      dsimp only at hA ht htr hsum ⊢
      have h1 : 0 ≤ θ * A := mul_nonneg hθ0.le hA
      have h2 : 0 ≤ αf * (r - t) := mul_nonneg hαpos.le (sub_nonneg.mpr htr)
      have h3 : 0 ≤ αf / 2 * α t := mul_nonneg (half_pos hαpos).le (hα.nonneg ht)
      by_cases hA' : ε / 3 ≤ A
      · refine (min_le_left _ _).trans ?_
        linarith [mul_le_mul_of_nonneg_left hA' hθ0.le]
      by_cases hr : ε / 3 ≤ αf * (r - t)
      · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
        linarith
      · have ht' : ε / (3 * αf) ≤ t := by
          rw [div_le_iff₀ (by positivity)]
          rw [not_le] at hA' hr
          linarith
        refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
        linarith [mul_le_mul_of_nonneg_left (hα.mono hε'.le ht') (half_pos hαpos).le]
  refine ⟨ρ, hρ, fun x zs vs ξ ξN hfeas hcost ↦ ?_⟩
  obtain ⟨-, -, -, hξ, hN, hN0⟩ := hfeas
  set A := ∑ i ∈ Finset.range P.N, ‖(WithLp.toLp 2 (ξ i) : EuclideanSpace ℝ ι)‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcost' : αf * ξN + A ≤ αf * P.γf := hcost
  have hDf : P.hf (zs P.N) ≤ P.γf :=
    hN.trans (le_of_mul_le_mul_left (by linarith : αf * ξN ≤ αf * P.γf) hαpos)
  refine ⟨hDf, fun vf hvf ↦ ?_⟩
  have ht := hterm αf hαf _ hDf vf hvf
  set t := max 0 (P.hf (zs P.N)) with htdef
  have htN : t ≤ ξN := max_le hN0 hN
  have hr := hrate ⟨(A, ξN, t), hA0, le_max_left _ _, htN⟩
  dsimp only at hr
  -- the slack variables of the state constraints
  have hsum : ∑ i ∈ Finset.range P.N,
      ‖(WithLp.toLp 2 (P.wsSlack zs ξ i) : EuclideanSpace ℝ ι)‖ ≤
        (1 - θ) * A + P.penalty (zs P.N) (P.Δ (P.N - 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, P.N = m + 1 := ⟨P.N - 1, by have := P.N_pos; lia⟩
    have hlast : P.wsSlack zs ξ m = fun j ↦ max 0 (P.worst (zs P.N) j + P.Δ (P.N - 1)) :=
      funext fun j ↦ ite_eq_right (by lia)
    have hshift : ∀ i ∈ Finset.range m,
        ‖(WithLp.toLp 2 (P.wsSlack zs ξ i) : EuclideanSpace ℝ ι)‖ ≤
          (1 - θ) * ‖(WithLp.toLp 2 (ξ (i + 1)) : EuclideanSpace ℝ ι)‖ := fun i hi ↦ by
      have hi' : i + 1 < P.N := by rw [hm]; exact Nat.succ_lt_succ (Finset.mem_range.mp hi)
      have h1 : P.wsSlack zs ξ i = fun j ↦ max 0 (ξ (i + 1) j - (P.Δ (i + 1) - P.Δ i)) :=
        funext fun j ↦ by rw [wsSlack, ite_eq_left hi']; congr 1; ring
      rw [h1]
      refine norm_shrink_le (hξ (i + 1) hi').2 hM (hΔ i).le ?_ hθ1 (hθ i (by lia))
      have h2 := Finset.single_le_sum
        (f := fun i ↦ ‖(WithLp.toLp 2 (ξ i) : EuclideanSpace ℝ ι)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hi')
      dsimp only at h2
      linarith [mul_nonneg hαpos.le hN0]
    have hA' : A = ∑ i ∈ Finset.range m, ‖(WithLp.toLp 2 (ξ (i + 1)) : EuclideanSpace ℝ ι)‖ +
        ‖(WithLp.toLp 2 (ξ 0) : EuclideanSpace ℝ ι)‖ := by rw [hA, hm, Finset.sum_range_succ']
    have h0 : 0 ≤ (1 - θ) * ‖(WithLp.toLp 2 (ξ 0) : EuclideanSpace ℝ ι)‖ :=
      mul_nonneg (by linarith) (norm_nonneg _)
    have h1 := Finset.sum_le_sum hshift
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ i ∈ Finset.range P.N, ‖(WithLp.toLp 2 (P.wsSlack zs ξ i) : EuclideanSpace ℝ ι)‖ =
        ∑ i ∈ Finset.range m, ‖(WithLp.toLp 2 (P.wsSlack zs ξ i) : EuclideanSpace ℝ ι)‖ +
          ‖(WithLp.toLp 2 (P.wsSlack zs ξ m) : EuclideanSpace ℝ ι)‖ := by
      rw [← Finset.sum_range_succ, ← hm]
    have h3 : ‖(WithLp.toLp 2 (P.wsSlack zs ξ m) : EuclideanSpace ℝ ι)‖ =
        P.penalty (zs P.N) (P.Δ (P.N - 1)) := by rw [hlast, penalty]
    rw [h2, h3, hA']
    linarith
  change αf * P.wsTerminal zs vf + _ ≤ (αf * ξN + A) - ρ (αf * ξN + A)
  rw [wsTerminal]
  linarith

end Decrease
end RobustProblem

end Papers.arxiv_2503_19485
