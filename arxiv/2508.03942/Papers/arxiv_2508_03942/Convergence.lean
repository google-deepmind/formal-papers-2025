module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.DriftReachability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Asymptotic Sliding Approximation for Non-Sliding Truncated Trajectories

Formalizes Theorem 5.1 (Eq. (63), `main.tex:989–996`)
of `arXiv:2508.03942` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Piecewise non-sliding truncated trajectories (`NonSlidingTruncatedTraj`)**: global trajectories
   `(x(t), y(t))` on `[0, ∞)` with strictly increasing switching times `0 = τ 0 < τ 1 < ... → +∞`
   partitioned into non-sliding segments along `F_+` (in `ℋ_+`) and `F_-` (in `ℋ_-`) with
   switching points on `ℋ₀` (including tangential grazing hits in `m > 1`).
2. **Global `O(1)` deviation & `O(1/t)` convergence (`Theorem 5.1`)**:
   uniform bounds `‖x(t) - x₀ - t • f_{rd,s}^0‖ ≤ C_x`, `‖y(t) - y₀‖ ≤ C_y`, and
   `‖t⁻¹ • (x(t) - x₀) - f_{rd,s}^0‖ ≤ C_x / t` depending only on `max ‖y₀‖ |H(x₀, y₀)|`.
3. **Non-vacuity (`nonSlidingTruncatedTraj_exists`)**: constructive realization of
   `NonSlidingTruncatedTraj` starting from any point in `ℋ₀⁺` in the repelling sliding regime.

## Main declarations

* `Papers.arxiv_2508_03942.LinearizedSlowFast.NonSlidingTruncatedTraj`: piecewise non-sliding
  trajectory structure for the truncated full system Eq. (37).
* `Papers.arxiv_2508_03942.LinearizedSlowFast.thm_convergence`: asymptotic sliding approximation
  Theorem 5.1.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.nonSlidingTruncatedTraj_exists`: explicit
  construction proving joint inhabitation of `NonSlidingTruncatedTraj` in the repelling regime.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.not_thm_convergence_normY_only`,
  `LinearizedSlowFast.thm_convergence_on_H0`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 5 (`main.tex:988–996`): Theorem 5.1,
  Eq. (63).

## Formalization notes

- In `main.tex:995` (Theorem 5.1), the `O(1/t)` bound is stated to depend only
  on `|y₀|`. Outside `ℋ₀`, initial states with `y₀ = 0` and large `switchFun x₀ 0 > 0` undergo an
  arbitrarily long `F_+` pre-segment before entering `ℋ₀⁺`, making any uniform `C_x` independent
  of `|H(x₀, y₀)|` impossible (`not_thm_convergence_normY_only`); restricting to `ℋ₀` recovers a
  strictly `‖y₀‖`-only bound (`thm_convergence_on_H0`). See `Papers/arxiv_2508_03942/README.md`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_03942

namespace LinearizedSlowFast

private lemma two_seg_smul_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c d : V) (s t u : ℝ) :
    c - a - (u - s) • d = (b - a - (t - s) • d) + (c - b - (u - t) • d) := by
  module

private lemma three_seg_smul_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c e d : V) (s t u : ℝ) :
    e - a - u • d =
      (b - a - s • d) + ((c - b) - (t - s) • d) + (e - c - (u - t) • d) := by
  module

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Non-sliding piecewise trajectories and Theorem 5.1 -/

/-- A non-sliding piecewise truncated trajectory `(x(t), y(t))` on `[0, ∞)` starting at
`(x₀, y₀)` partitioned by switching times `0 = τ 0 < τ 1 < τ 2 < ...` tending to `+∞` with
non-sliding flow segments along `F_+` (`side k = true`, `H > 0` on `(τ k, τ (k+1))`) and `F_-`
(`side k = false`, `H < 0` on `(τ k, τ (k+1))`) and switching points `(x (τ (k+1)), y (τ (k+1)))
∈ ℋ₀` (`main.tex:989–996`). Consecutive segments may remain on the same side (allowing tangential
grazing hits in `m > 1`). -/
structure NonSlidingTruncatedTraj (L : LinearizedSlowFast E F) (x₀ : E) (y₀ : F)
    (x : ℝ → E) (y : ℝ → F) where
  /-- Switching time sequence `τ : ℕ → ℝ`. -/
  τ : ℕ → ℝ
  /-- Branch indicator `side k = true` for `F_+` and `false` for `F_-` on `[τ k, τ (k+1)]`. -/
  side : ℕ → Bool
  /-- Initial time `τ 0 = 0`. -/
  τ_zero : τ 0 = 0
  /-- Strict monotonicity of switching times. -/
  τ_strictMono : StrictMono τ
  /-- Unboundedness of switching times (`τ k → +∞`). -/
  τ_tendsto : Tendsto τ atTop atTop
  /-- Initial condition `(x 0, y 0) = (x₀, y₀)`. -/
  init : x 0 = x₀ ∧ y 0 = y₀
  /-- Non-sliding flow law on each segment `[τ k, τ (k+1)]` and switching on `ℋ₀`. -/
  segment : ∀ k : ℕ,
    (∀ t ∈ Icc (τ k) (τ (k + 1)),
      if side k then
        x t = L.flowXPlus (t - τ k) (x (τ k)) ∧ y t = L.flowYPlus (t - τ k) (y (τ k))
      else
        x t = L.flowXMinus (t - τ k) (x (τ k)) ∧ y t = L.flowYMinus (t - τ k) (y (τ k))) ∧
    (∀ t ∈ Ioo (τ k) (τ (k + 1)),
      if side k then 0 < L.switchFun (x t) (y t) else L.switchFun (x t) (y t) < 0) ∧
    L.switchFun (x (τ (k + 1))) (y (τ (k + 1))) = 0

private lemma flowXPlus_add (L : LinearizedSlowFast E F) (s₁ s₂ : ℝ) (x : E) :
    L.flowXPlus s₂ (L.flowXPlus s₁ x) = L.flowXPlus (s₁ + s₂) x := by
  simp [L.flowXPlus_eq, add_smul, add_assoc]

private lemma flowXMinus_add (L : LinearizedSlowFast E F) (s₁ s₂ : ℝ) (x : E) :
    L.flowXMinus s₂ (L.flowXMinus s₁ x) = L.flowXMinus (s₁ + s₂) x := by
  simp [L.flowXMinus_eq, add_smul, add_assoc]

private lemma flowYPlus_add (L : LinearizedSlowFast E F) (s₁ s₂ : ℝ) (y : F) :
    L.flowYPlus s₂ (L.flowYPlus s₁ y) = L.flowYPlus (s₁ + s₂) y := by
  rw [L.flowYPlus_eq, L.flowYPlus_eq, L.flowYPlus_eq]
  simp only [add_sub_cancel_left]
  rw [add_comm s₁ s₂, ContinuousLinearMap.exp_add_smul_apply]

private lemma flowYMinus_add (L : LinearizedSlowFast E F) (s₁ s₂ : ℝ) (y : F) :
    L.flowYMinus s₂ (L.flowYMinus s₁ y) = L.flowYMinus (s₁ + s₂) y := by
  rw [L.flowYMinus_eq, L.flowYMinus_eq, L.flowYMinus_eq]
  simp only [add_sub_cancel_left]
  rw [add_comm s₁ s₂, ContinuousLinearMap.exp_add_smul_apply]

private lemma const_side_run_flow {L : LinearizedSlowFast E F} {x₀ : E} {y₀ : F}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingTruncatedTraj L x₀ y₀ x y)
    {a b : ℕ} (hab : a ≤ b) {s : Bool}
    (hs : ∀ k : ℕ, a ≤ k → k < b → traj.side k = s) :
    ∀ t ∈ Icc (traj.τ a) (traj.τ b),
      if s then
        x t = L.flowXPlus (t - traj.τ a) (x (traj.τ a)) ∧
          y t = L.flowYPlus (t - traj.τ a) (y (traj.τ a))
      else
        x t = L.flowXMinus (t - traj.τ a) (x (traj.τ a)) ∧
          y t = L.flowYMinus (t - traj.τ a) (y (traj.τ a)) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    intro t ht
    have hteq : t = traj.τ 0 := le_antisymm ht.2 ht.1
    subst hteq
    cases s <;> simp [L.flowXPlus_zero, L.flowYPlus_zero, L.flowXMinus_zero, L.flowYMinus_zero]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · intro t ht
      have hteq : t = traj.τ (b + 1) := le_antisymm ht.2 ht.1
      subst hteq
      cases s <;> simp [L.flowXPlus_zero, L.flowYPlus_zero, L.flowXMinus_zero, L.flowYMinus_zero]
    · have hab' : a ≤ b := Nat.lt_succ_iff.1 hlt
      have hs' : ∀ k : ℕ, a ≤ k → k < b → traj.side k = s := fun k hk1 hk2 ↦
        hs k hk1 (hk2.trans (Nat.lt_succ_self b))
      have hsb : traj.side b = s := hs b hab' (Nat.lt_succ_self b)
      have hbase := ih hab' hs' (traj.τ b) ⟨traj.τ_strictMono.monotone hab', le_rfl⟩
      intro t ht
      rcases le_or_gt t (traj.τ b) with hle | hgt
      · exact ih hab' hs' t ⟨ht.1, hle⟩
      · have hfl := (traj.segment b).1 t ⟨hgt.le, ht.2⟩
        rw [hsb] at hfl
        have hdt_sum : (traj.τ b - traj.τ a) + (t - traj.τ b) = t - traj.τ a := by ring
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbase hfl ⊢
          rw [hfl.1, hfl.2, hbase.1, hbase.2, L.flowXMinus_add, L.flowYMinus_add, hdt_sum]
          exact ⟨rfl, rfl⟩
        · simp only [↓reduceIte] at hbase hfl ⊢
          rw [hfl.1, hfl.2, hbase.1, hbase.2, L.flowXPlus_add, L.flowYPlus_add, hdt_sum]
          exact ⟨rfl, rfl⟩

private lemma exists_side_ne_after {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) (k : ℕ) :
    ∃ j : ℕ, k < j ∧ traj.side j ≠ traj.side k := by
  by_contra hnone
  push Not at hnone
  have hrep' := hrep; rw [L.isRepellingSlidingCase_def] at hrep'
  let a : ℕ := k + 1
  have ha_sw : L.switchFun (x (traj.τ a)) (y (traj.τ a)) = 0 := (traj.segment k).2.2
  have hrun : ∀ j : ℕ, a ≤ j → ∀ m : ℕ, a ≤ m → m < j → traj.side m = traj.side k :=
    fun j _ m hm _ ↦ hnone m (Nat.lt_of_succ_le hm)
  have ht_lim : Tendsto (fun j : ℕ ↦ traj.τ j - traj.τ a) atTop atTop :=
    tendsto_atTop_atTop.2 fun M ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 traj.τ_tendsto (M + traj.τ a)
      exact ⟨N, fun j hj ↦ by linarith [hN j hj]⟩
  cases hsk : traj.side k
  · have hzero : ∀ j : ℕ, a + 1 ≤ j →
        L.switchAlongMinus (traj.τ j - traj.τ a) (y (traj.τ a)) = 0 := by
      intro j hj
      have haj : a ≤ j := Nat.le_of_succ_le hj
      have hfl := const_side_run_flow traj haj (fun m hm1 hm2 ↦
        (hrun j haj m hm1 hm2).trans hsk) (traj.τ j)
        ⟨traj.τ_strictMono.monotone haj, le_rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hfl
      have hj_sw : L.switchFun (x (traj.τ j)) (y (traj.τ j)) = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [hm]; exact (traj.segment m).2.2
      rwa [hfl.1, hfl.2, L.switchFun_flowMinus_eq, ha_sw, zero_add] at hj_sw
    have hdiv_zero : Tendsto (fun j : ℕ ↦
        L.switchAlongMinus (traj.τ j - traj.τ a) (y (traj.τ a)) / (traj.τ j - traj.τ a))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨a + 1, fun j hj ↦ by
        dsimp only; rw [hzero j hj, zero_div]⟩)
    have hdiv_lim : Tendsto (fun j : ℕ ↦
        L.switchAlongMinus (traj.τ j - traj.τ a) (y (traj.τ a)) / (traj.τ j - traj.τ a))
        atTop (𝓝 (L.TMinus - L.SMinus)) :=
      (L.tendsto_switchAlongMinus_div (y (traj.τ a))).comp ht_lim
    linarith [tendsto_nhds_unique hdiv_zero hdiv_lim, hrep'.1]
  · have hzero : ∀ j : ℕ, a + 1 ≤ j →
        L.switchAlongPlus (traj.τ j - traj.τ a) (y (traj.τ a)) = 0 := by
      intro j hj
      have haj : a ≤ j := Nat.le_of_succ_le hj
      have hfl := const_side_run_flow traj haj (fun m hm1 hm2 ↦
        (hrun j haj m hm1 hm2).trans hsk) (traj.τ j)
        ⟨traj.τ_strictMono.monotone haj, le_rfl⟩
      simp only [↓reduceIte] at hfl
      have hj_sw : L.switchFun (x (traj.τ j)) (y (traj.τ j)) = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [hm]; exact (traj.segment m).2.2
      rwa [hfl.1, hfl.2, L.switchFun_flowPlus_eq, ha_sw, zero_add] at hj_sw
    have hdiv_zero : Tendsto (fun j : ℕ ↦
        L.switchAlongPlus (traj.τ j - traj.τ a) (y (traj.τ a)) / (traj.τ j - traj.τ a))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨a + 1, fun j hj ↦ by
        dsimp only; rw [hzero j hj, zero_div]⟩)
    have hdiv_lim : Tendsto (fun j : ℕ ↦
        L.switchAlongPlus (traj.τ j - traj.τ a) (y (traj.τ a)) / (traj.τ j - traj.τ a))
        atTop (𝓝 (L.TPlus - L.SPlus)) :=
      (L.tendsto_switchAlongPlus_div (y (traj.τ a))).comp ht_lim
    linarith [tendsto_nhds_unique hdiv_zero hdiv_lim, hrep'.2.2]

private noncomputable def stepRadius (K yslNorm r : ℝ) : ℝ :=
  r + yslNorm + K * (r + yslNorm)

private lemma stepRadius_le_self {K yslNorm r : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ yslNorm) (hr : 0 ≤ r) :
    r ≤ stepRadius K yslNorm r := by
  dsimp [stepRadius]
  have : 0 ≤ yslNorm + K * (r + yslNorm) := add_nonneg hy (mul_nonneg hK (add_nonneg hr hy))
  linarith

private lemma stepRadius_nonneg {K yslNorm r : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ yslNorm) (hr : 0 ≤ r) :
    0 ≤ stepRadius K yslNorm r :=
  hr.trans (stepRadius_le_self hK hy hr)

private noncomputable def sideFlipSeq {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) : ℕ → ℕ
  | 0 => 0
  | n + 1 => by
      classical
      exact Nat.find (exists_side_ne_after hrep traj (sideFlipSeq hrep traj n))

private lemma sideFlipSeq_zero {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) :
    sideFlipSeq hrep traj 0 = 0 := rfl

private lemma sideFlipSeq_step {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) (n : ℕ) :
    sideFlipSeq hrep traj n < sideFlipSeq hrep traj (n + 1) ∧
      traj.side (sideFlipSeq hrep traj (n + 1)) ≠ traj.side (sideFlipSeq hrep traj n) := by
  classical
  change sideFlipSeq hrep traj n <
      Nat.find (exists_side_ne_after hrep traj (sideFlipSeq hrep traj n)) ∧
    traj.side (Nat.find (exists_side_ne_after hrep traj (sideFlipSeq hrep traj n))) ≠
      traj.side (sideFlipSeq hrep traj n)
  exact Nat.find_spec (exists_side_ne_after hrep traj (sideFlipSeq hrep traj n))

private lemma sideFlipSeq_strictMono {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) :
    StrictMono (sideFlipSeq hrep traj) :=
  strictMono_nat_of_lt_succ fun n ↦ (sideFlipSeq_step hrep traj n).1

private lemma sideFlipSeq_run {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) (n k : ℕ)
    (hk1 : sideFlipSeq hrep traj n ≤ k) (hk2 : k < sideFlipSeq hrep traj (n + 1)) :
    traj.side k = traj.side (sideFlipSeq hrep traj n) := by
  classical
  rcases eq_or_lt_of_le hk1 with rfl | hlt
  · rfl
  · by_contra hne
    have hk2' : k < Nat.find (exists_side_ne_after hrep traj (sideFlipSeq hrep traj n)) := hk2
    exact Nat.find_min (exists_side_ne_after hrep traj (sideFlipSeq hrep traj n)) hk2' ⟨hlt, hne⟩

private lemma sideFlipSeq_flip {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) (n : ℕ) :
    traj.side (sideFlipSeq hrep traj (n + 1)) = !traj.side (sideFlipSeq hrep traj n) := by
  have hne := (sideFlipSeq_step hrep traj n).2
  cases h1 : traj.side (sideFlipSeq hrep traj n) <;>
    cases h2 : traj.side (sideFlipSeq hrep traj (n + 1)) <;> simp_all

private lemma sideFlipSeq_sw {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) (n : ℕ) :
    L.switchFun (x (traj.τ (sideFlipSeq hrep traj (n + 1))))
      (y (traj.τ (sideFlipSeq hrep traj (n + 1)))) = 0 := by
  have hpos : 0 < sideFlipSeq hrep traj (n + 1) :=
    lt_of_le_of_lt (Nat.zero_le _) (sideFlipSeq_step hrep traj n).1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm]
  exact (traj.segment m).2.2

private lemma sideFlipSeq_flow {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) (n : ℕ) :
    ∀ t ∈ Icc (traj.τ (sideFlipSeq hrep traj n)) (traj.τ (sideFlipSeq hrep traj (n + 1))),
      if traj.side (sideFlipSeq hrep traj n) then
        x t = L.flowXPlus (t - traj.τ (sideFlipSeq hrep traj n))
            (x (traj.τ (sideFlipSeq hrep traj n))) ∧
          y t = L.flowYPlus (t - traj.τ (sideFlipSeq hrep traj n))
            (y (traj.τ (sideFlipSeq hrep traj n)))
      else
        x t = L.flowXMinus (t - traj.τ (sideFlipSeq hrep traj n))
            (x (traj.τ (sideFlipSeq hrep traj n))) ∧
          y t = L.flowYMinus (t - traj.τ (sideFlipSeq hrep traj n))
            (y (traj.τ (sideFlipSeq hrep traj n))) :=
  const_side_run_flow traj (sideFlipSeq_step hrep traj n).1.le (sideFlipSeq_run hrep traj n)

private lemma sideFlipSeq_tau_tendsto {L : LinearizedSlowFast E F}
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) :
    Tendsto (fun n ↦ traj.τ (sideFlipSeq hrep traj n)) atTop atTop :=
  tendsto_atTop_mono
    (fun n ↦ traj.τ_strictMono.monotone ((sideFlipSeq_strictMono hrep traj).id_le n))
    traj.τ_tendsto

private lemma thm_convergence_aux {L : LinearizedSlowFast E F}
    {K yslNorm c_lo c_hi R₀ R R₁ R₂ B_y R_top B_seg M_x V_max C_x C_y : ℝ}
    {V : F → ℝ} {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F}
    (traj : NonSlidingTruncatedTraj L x₀ y₀ x y) (r : ℕ → ℕ)
    (hK : 0 < K) (hysl_nn : 0 ≤ yslNorm)
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hR : 0 ≤ R) (hR₁ : 0 ≤ R₁) (hBy : 0 ≤ B_y)
    (hR₂_le_By : R₂ ≤ B_y) (hR_top : 0 ≤ R_top) (hR₂_top : R₂ ≤ R_top)
    (hBy_top : B_y ≤ R_top) (hBy_step_top : stepRadius K yslNorm B_y ≤ R_top)
    (hB_seg : 0 ≤ B_seg) (hMx : 0 ≤ M_x) (hV_nn : 0 ≤ V_max)
    (hBy_eq : (max (c_hi * R₂) R₀) / c_lo = B_y)
    (hMx_eq : (‖L.hy₀.comp L.gyInv‖ * (2 * B_y) / L.hrdx₀ (L.fMinus₀ - L.fPlus₀)) *
      ‖L.fMinus₀ - L.fPlus₀‖ = M_x)
    (hCx_eq : 2 * B_seg * V_max + M_x + 2 * B_seg * V_max = C_x)
    (hCy_eq : stepRadius K yslNorm R_top + R = C_y)
    (hV_eq : ∀ v : F, c_lo * ‖v‖ ≤ V v ∧ V v ≤ c_hi * ‖v‖)
    (hV_pair : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ y : F,
      V (L.flowYPlus t₂ (L.flowYMinus t₁ y)) ≤ max (V y) R₀)
    (hy₀_norm : ‖y₀‖ ≤ R) (hH₀_norm : |L.switchFun x₀ y₀| ≤ R)
    (hr0 : r 0 = 0)
    (hr_strict : StrictMono r)
    (hr_flip : ∀ n : ℕ, traj.side (r (n + 1)) = !traj.side (r n))
    (hr_sw : ∀ n : ℕ, L.switchFun (x (traj.τ (r (n + 1)))) (y (traj.τ (r (n + 1)))) = 0)
    (hr_flow : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (traj.τ (r n)) (traj.τ (r (n + 1))) →
      if traj.side (r n) then
        x t = L.flowXPlus (t - traj.τ (r n)) (x (traj.τ (r n))) ∧
          y t = L.flowYPlus (t - traj.τ (r n)) (y (traj.τ (r n)))
      else
        x t = L.flowXMinus (t - traj.τ (r n)) (x (traj.τ (r n))) ∧
          y t = L.flowYMinus (t - traj.τ (r n)) (y (traj.τ (r n))))
    (hr_tau_tendsto : Tendsto (fun n ↦ traj.τ (r n)) atTop atTop)
    (hseg_y : ∀ (z : F) (rad : ℝ), 0 ≤ rad → ‖z‖ ≤ rad → ∀ s : ℝ, 0 ≤ s →
      ‖L.flowYPlus s z‖ ≤ stepRadius K yslNorm rad ∧
        ‖L.flowYMinus s z‖ ≤ stepRadius K yslNorm rad)
    (hseg_x : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (traj.τ (r n)) (traj.τ (r (n + 1))) →
      ‖x t - x (traj.τ (r n)) - (t - traj.τ (r n)) • L.frds₀‖ ≤
        (t - traj.τ (r n)) * V_max)
    (hdur_bound : ∀ (n : ℕ) (rad : ℝ), 0 ≤ rad → rad ≤ R_top →
      ‖y (traj.τ (r n))‖ ≤ rad →
      |L.switchFun (x (traj.τ (r n))) (y (traj.τ (r n)))| ≤ R →
      traj.τ (r (n + 1)) - traj.τ (r n) ≤ B_seg ∧
        ‖y (traj.τ (r (n + 1)))‖ ≤ stepRadius K yslNorm rad)
    (hR_step : R ≤ R₁) (hR₁_step : R₁ ≤ R₂)
    (hR₁_eq : stepRadius K yslNorm R = R₁) (hR₂_eq : stepRadius K yslNorm R₁ = R₂) :
    (∀ t : ℝ, 0 ≤ t → ‖x t - x₀ - t • L.frds₀‖ ≤ C_x ∧ ‖y t - y₀‖ ≤ C_y) ∧
      (∀ t : ℝ, 1 ≤ t → ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ C_x / t) := by
  have hr_tau_strict : StrictMono (fun n ↦ traj.τ (r n)) := traj.τ_strictMono.comp hr_strict
  have hr0_eq : traj.τ (r 0) = 0 := by rw [hr0, traj.τ_zero]
  have hy0_eq : x (traj.τ (r 0)) = x₀ ∧ y (traj.τ (r 0)) = y₀ := by rw [hr0_eq]; exact traj.init
  have hb0 := hdur_bound 0 R hR (hR_step.trans (hR₁_step.trans hR₂_top))
    (by rw [hy0_eq.2]; exact hy₀_norm) (by rw [hy0_eq.1, hy0_eq.2]; exact hH₀_norm)
  have hb1 := hdur_bound 1 R₁ hR₁ (hR₁_step.trans hR₂_top) (hR₁_eq ▸ hb0.2)
    (by rw [hr_sw 0, abs_zero]; exact hR)
  have hex_entry : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ 2 ∧ traj.side (r k₀) = false ∧
      L.switchFun (x (traj.τ (r k₀))) (y (traj.τ (r k₀))) = 0 ∧
      ‖y (traj.τ (r k₀))‖ ≤ R₂ ∧ traj.τ (r k₀) ≤ 2 * B_seg := by
    cases hs0 : traj.side (r 0)
    · have hs1 : traj.side (r 1) = true := by rw [hr_flip 0, hs0]; rfl
      have hs2 : traj.side (r 2) = false := by rw [hr_flip 1, hs1]; rfl
      exact ⟨2, by omega, le_rfl, hs2, hr_sw 1, hR₂_eq ▸ hb1.2,
        by linarith [hr0_eq, hb0.1, hb1.1]⟩
    · have hs1 : traj.side (r 1) = false := by rw [hr_flip 0, hs0]; rfl
      exact ⟨1, le_rfl, by omega, hs1, hr_sw 0, (hR₁_eq ▸ hb0.2).trans hR₁_step,
        by linarith [hr0_eq, hb0.1]⟩
  obtain ⟨k₀, hk₀_ge, hk₀_le, hk₀_side, hk₀_sw, hk₀_norm, hk₀_τ⟩ := hex_entry
  have hsteady_side : ∀ ℓ : ℕ, traj.side (r (k₀ + 2 * ℓ)) = false ∧
      traj.side (r (k₀ + 2 * ℓ + 1)) = true := by
    intro ℓ
    induction ℓ with
    | zero => exact ⟨hk₀_side, by rw [mul_zero, add_zero, hr_flip k₀, hk₀_side]; rfl⟩
    | succ ℓ ih =>
      have h1 : traj.side (r (k₀ + 2 * (ℓ + 1))) = false := by
        rw [show k₀ + 2 * (ℓ + 1) = (k₀ + 2 * ℓ + 1) + 1 by omega,
          hr_flip (k₀ + 2 * ℓ + 1), ih.2]; rfl
      exact ⟨h1, by rw [hr_flip (k₀ + 2 * (ℓ + 1)), h1]; rfl⟩
  have hy_steady_V : ∀ ℓ : ℕ, V (y (traj.τ (r (k₀ + 2 * ℓ)))) ≤ max (c_hi * R₂) R₀ := by
    intro ℓ
    induction ℓ with
    | zero =>
      simp only [mul_zero, add_zero]
      exact ((hV_eq _).2.trans (mul_le_mul_of_nonneg_left hk₀_norm hc_hi.le)).trans
        (le_max_left _ _)
    | succ ℓ ih =>
      let n : ℕ := k₀ + 2 * ℓ
      have hsn : traj.side (r n) = false := (hsteady_side ℓ).1
      have hsn1 : traj.side (r (n + 1)) = true := (hsteady_side ℓ).2
      have hfl1 := hr_flow n (traj.τ (r (n + 1)))
        (right_mem_Icc.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self n))))
      have hfl2 := hr_flow (n + 1) (traj.τ (r (n + 2)))
        (right_mem_Icc.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self (n + 1)))))
      simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hfl1
      simp only [hsn1, ↓reduceIte] at hfl2
      have hdt1 : 0 ≤ traj.τ (r (n + 1)) - traj.τ (r n) :=
        sub_nonneg.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self n)))
      have hdt2 : 0 ≤ traj.τ (r (n + 2)) - traj.τ (r (n + 1)) :=
        sub_nonneg.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self (n + 1))))
      rw [show k₀ + 2 * (ℓ + 1) = n + 2 by dsimp [n]; omega, hfl2.2, hfl1.2]
      exact (hV_pair _ _ hdt1 hdt2 _).trans (max_le ih (le_max_right _ _))
  have hy_steady_norm : ∀ ℓ : ℕ, ‖y (traj.τ (r (k₀ + 2 * ℓ)))‖ ≤ B_y := fun ℓ ↦ by
    rw [← hBy_eq]
    exact (le_div_iff₀' hc_lo).2 ((hV_eq _).1.trans (hy_steady_V ℓ))
  have hsteady_sw : ∀ ℓ : ℕ,
      L.switchFun (x (traj.τ (r (k₀ + 2 * ℓ)))) (y (traj.τ (r (k₀ + 2 * ℓ)))) = 0 := by
    intro ℓ
    rcases ℓ with _ | ℓ
    · simpa using hk₀_sw
    · rw [show k₀ + 2 * (ℓ + 1) = (k₀ + 2 * ℓ + 1) + 1 by omega]
      exact hr_sw (k₀ + 2 * ℓ + 1)
  have hsteady_drift_decomp : ∀ ℓ : ℕ, ∃ T_p T_m : ℝ, 0 ≤ T_p ∧ 0 ≤ T_m ∧
      T_p + T_m = traj.τ (r (k₀ + 2 * ℓ)) - traj.τ (r k₀) ∧
      x (traj.τ (r (k₀ + 2 * ℓ))) - x (traj.τ (r k₀)) = T_p • L.fPlus₀ + T_m • L.fMinus₀ := by
    intro ℓ
    induction ℓ with
    | zero => exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩
    | succ ℓ ih =>
      obtain ⟨Tp, Tm, hTp, hTm, hsum, hdx⟩ := ih
      let n : ℕ := k₀ + 2 * ℓ
      have hsn : traj.side (r n) = false := (hsteady_side ℓ).1
      have hsn1 : traj.side (r (n + 1)) = true := (hsteady_side ℓ).2
      have hfl1 := hr_flow n (traj.τ (r (n + 1)))
        (right_mem_Icc.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self n))))
      have hfl2 := hr_flow (n + 1) (traj.τ (r (n + 2)))
        (right_mem_Icc.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self (n + 1)))))
      simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hfl1
      simp only [hsn1, ↓reduceIte] at hfl2
      have hdt1 : 0 ≤ traj.τ (r (n + 1)) - traj.τ (r n) :=
        sub_nonneg.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self n)))
      have hdt2 : 0 ≤ traj.τ (r (n + 2)) - traj.τ (r (n + 1)) :=
        sub_nonneg.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self (n + 1))))
      refine ⟨Tp + (traj.τ (r (n + 2)) - traj.τ (r (n + 1))),
        Tm + (traj.τ (r (n + 1)) - traj.τ (r n)), by linarith, by linarith, ?_, ?_⟩
      · rw [show k₀ + 2 * (ℓ + 1) = n + 2 by dsimp [n]; omega]; linarith
      · rw [show k₀ + 2 * (ℓ + 1) = n + 2 by dsimp [n]; omega, hfl2.1, hfl1.1,
          L.flowXPlus_eq, L.flowXMinus_eq]
        calc
          x (traj.τ (r n)) + (traj.τ (r (n + 1)) - traj.τ (r n)) • L.fMinus₀ +
              (traj.τ (r (n + 2)) - traj.τ (r (n + 1))) • L.fPlus₀ - x (traj.τ (r k₀))
              = (x (traj.τ (r n)) - x (traj.τ (r k₀))) +
                  (traj.τ (r (n + 2)) - traj.τ (r (n + 1))) • L.fPlus₀ +
                  (traj.τ (r (n + 1)) - traj.τ (r n)) • L.fMinus₀ := by abel
          _ = (Tp • L.fPlus₀ + Tm • L.fMinus₀) +
                (traj.τ (r (n + 2)) - traj.τ (r (n + 1))) • L.fPlus₀ +
                (traj.τ (r (n + 1)) - traj.τ (r n)) • L.fMinus₀ := by rw [hdx]
          _ = (Tp + (traj.τ (r (n + 2)) - traj.τ (r (n + 1)))) • L.fPlus₀ +
                (Tm + (traj.τ (r (n + 1)) - traj.τ (r n))) • L.fMinus₀ := by
              rw [add_smul, add_smul]; abel
  have hdrift_steady : ∀ ℓ : ℕ,
      ‖(x (traj.τ (r (k₀ + 2 * ℓ))) - x (traj.τ (r k₀))) -
          (traj.τ (r (k₀ + 2 * ℓ)) - traj.τ (r k₀)) • L.frds₀‖ ≤ M_x := by
    intro ℓ
    obtain ⟨Tp, Tm, _, _, hsum, hdx⟩ := hsteady_drift_decomp ℓ
    let T : ℝ := traj.τ (r (k₀ + 2 * ℓ)) - traj.τ (r k₀)
    have hsw_diff : L.hrdx₀ (x (traj.τ (r (k₀ + 2 * ℓ))) - x (traj.τ (r k₀))) -
        L.hy₀ (L.gyInv (y (traj.τ (r (k₀ + 2 * ℓ))) - y (traj.τ (r k₀)))) = 0 := by
      have h1 := hsteady_sw ℓ
      have h2 := hk₀_sw
      simp only [switchFun_apply, map_sub] at h1 h2 ⊢
      linarith
    have hrd_dx : L.hrdx₀ (x (traj.τ (r (k₀ + 2 * ℓ))) - x (traj.τ (r k₀))) =
        T * L.hrdx₀ L.fPlus₀ + Tm * L.hrdx₀ (L.fMinus₀ - L.fPlus₀) := by
      rw [hdx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_sub,
        show Tp = T - Tm by dsimp [T]; linarith]
      ring
    have hdenom : L.hrdx₀ (L.fMinus₀ - L.fPlus₀) ≠ 0 := L.hrdx₀_sub_pos.ne'
    have hTm_id : Tm - T * L.alphaRd =
        L.hy₀ (L.gyInv (y (traj.τ (r (k₀ + 2 * ℓ))) - y (traj.τ (r k₀)))) /
          L.hrdx₀ (L.fMinus₀ - L.fPlus₀) := by
      rw [L.alphaRd_eq, eq_div_iff hdenom]
      have hsub : T * (-(L.hrdx₀ L.fPlus₀) / L.hrdx₀ (L.fMinus₀ - L.fPlus₀)) *
          L.hrdx₀ (L.fMinus₀ - L.fPlus₀) = -(T * L.hrdx₀ L.fPlus₀) := by
        field_simp [hdenom]
      rw [sub_mul, hsub]
      linarith [hsw_diff, hrd_dx]
    have hvec_id : (x (traj.τ (r (k₀ + 2 * ℓ))) - x (traj.τ (r k₀))) - T • L.frds₀ =
        (Tm - T * L.alphaRd) • (L.fMinus₀ - L.fPlus₀) := by
      rw [hdx, L.frds₀_eq, show Tp = T - Tm by dsimp [T]; linarith]
      module
    have hdy_norm : ‖y (traj.τ (r (k₀ + 2 * ℓ))) - y (traj.τ (r k₀))‖ ≤ 2 * B_y := by
      calc ‖y (traj.τ (r (k₀ + 2 * ℓ))) - y (traj.τ (r k₀))‖
          ≤ ‖y (traj.τ (r (k₀ + 2 * ℓ)))‖ + ‖y (traj.τ (r k₀))‖ := norm_sub_le _ _
        _ ≤ B_y + B_y := add_le_add (hy_steady_norm ℓ) (hk₀_norm.trans hR₂_le_By)
        _ = 2 * B_y := by ring
    have hhy_norm : |L.hy₀ (L.gyInv (y (traj.τ (r (k₀ + 2 * ℓ))) - y (traj.τ (r k₀))))| ≤
        ‖L.hy₀.comp L.gyInv‖ * (2 * B_y) := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm (L.hy₀.comp L.gyInv) _).trans
        (mul_le_mul_of_nonneg_left hdy_norm (norm_nonneg _))
    rw [hvec_id, norm_smul, Real.norm_eq_abs, hTm_id, abs_div,
      abs_of_pos L.hrdx₀_sub_pos, ← hMx_eq]
    gcongr
    exact L.hrdx₀_sub_pos.le
  have hprefix_bound : ∀ t : ℝ, 0 ≤ t → t ≤ traj.τ (r k₀) →
      ‖x t - x₀ - t • L.frds₀‖ ≤ 2 * B_seg * V_max ∧ ‖y t - y₀‖ ≤ C_y := by
    intro t ht0 htk₀
    have hex_j : ∃ j < k₀, t ∈ Icc (traj.τ (r j)) (traj.τ (r (j + 1))) := by
      by_cases h1 : t ≤ traj.τ (r 1)
      · exact ⟨0, hk₀_ge, ⟨by linarith [hr0_eq], h1⟩⟩
      · push Not at h1
        have hlt_k₀ : 1 < k₀ := hr_tau_strict.lt_iff_lt.1 (lt_of_lt_of_le h1 htk₀)
        have hk2 : k₀ = 2 := by omega
        exact ⟨1, hlt_k₀, ⟨h1.le, by simpa [hk2] using htk₀⟩⟩
    obtain ⟨j, hjk₀, htj⟩ := hex_j
    have hj1 : j = 0 ∨ j = 1 := by omega
    have hyj_norm : ‖y (traj.τ (r j))‖ ≤ R_top := by
      rcases hj1 with rfl | rfl
      · rw [hy0_eq.2]; exact hy₀_norm.trans (hR_step.trans (hR₁_step.trans hR₂_top))
      · exact (hR₁_eq ▸ hb0.2).trans (hR₁_step.trans hR₂_top)
    have hyt_norm : ‖y t‖ ≤ stepRadius K yslNorm R_top := by
      have hfl := hr_flow j t htj; have hdt : 0 ≤ t - traj.τ (r j) := sub_nonneg.2 htj.1
      cases hside : traj.side (r j)
      · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hfl
        rw [hfl.2]; exact (hseg_y _ R_top hR_top hyj_norm _ hdt).2
      · simp only [hside, ↓reduceIte] at hfl
        rw [hfl.2]; exact (hseg_y _ R_top hR_top hyj_norm _ hdt).1
    have hx_prefix : ∀ m ≤ k₀,
        ‖x (traj.τ (r m)) - x₀ - traj.τ (r m) • L.frds₀‖ ≤ traj.τ (r m) * V_max := by
      intro m; induction m with
      | zero => intro _; rw [hy0_eq.1, hr0_eq]; simp
      | succ m ih =>
        intro hm
        have hdecomp : x (traj.τ (r (m + 1))) - x₀ - traj.τ (r (m + 1)) • L.frds₀ =
            (x (traj.τ (r m)) - x₀ - traj.τ (r m) • L.frds₀) +
              (x (traj.τ (r (m + 1))) - x (traj.τ (r m)) -
                (traj.τ (r (m + 1)) - traj.τ (r m)) • L.frds₀) := by
          rw [sub_smul]; abel
        rw [hdecomp]
        have hadd := add_le_add (ih (Nat.le_of_succ_le hm))
          (hseg_x m (traj.τ (r (m + 1)))
            (right_mem_Icc.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self m)))))
        exact (norm_add_le _ _).trans (hadd.trans (le_of_eq (by ring)))
    have hdecomp_t : x t - x₀ - t • L.frds₀ =
        (x (traj.τ (r j)) - x₀ - traj.τ (r j) • L.frds₀) +
          (x t - x (traj.τ (r j)) - (t - traj.τ (r j)) • L.frds₀) := by
      rw [sub_smul]; abel
    have hxt : ‖x t - x₀ - t • L.frds₀‖ ≤ 2 * B_seg * V_max := by
      rw [hdecomp_t]
      have h1 : ‖(x (traj.τ (r j)) - x₀ - traj.τ (r j) • L.frds₀) +
            (x t - x (traj.τ (r j)) - (t - traj.τ (r j)) • L.frds₀)‖ ≤
          traj.τ (r j) * V_max + (t - traj.τ (r j)) * V_max :=
        (norm_add_le _ _).trans (add_le_add (hx_prefix j (Nat.le_of_lt hjk₀)) (hseg_x j t htj))
      have h2 : traj.τ (r j) * V_max + (t - traj.τ (r j)) * V_max = t * V_max := by ring
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right (htk₀.trans hk₀_τ) hV_nn)
    exact ⟨hxt, (norm_sub_le _ _).trans (by linarith [hCy_eq])⟩
  have hmain_t : ∀ t : ℝ, 0 ≤ t → ‖x t - x₀ - t • L.frds₀‖ ≤ C_x ∧ ‖y t - y₀‖ ≤ C_y := by
    intro t ht0
    by_cases htk₀ : t ≤ traj.τ (r k₀)
    · obtain ⟨hxt, hyt⟩ := hprefix_bound t ht0 htk₀
      have : 0 ≤ M_x + 2 * B_seg * V_max := by positivity
      exact ⟨by linarith [hCx_eq], hyt⟩
    · push Not at htk₀
      have hex_m : ∃ m : ℕ, t < traj.τ (r (k₀ + 2 * (m + 1))) := by
        obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hr_tau_tendsto (t + 1))
        refine ⟨N, by linarith [hN (k₀ + 2 * (N + 1)) (by omega)]⟩
      have hex_min : ∃ ℓ : ℕ,
          traj.τ (r (k₀ + 2 * ℓ)) ≤ t ∧ t < traj.τ (r (k₀ + 2 * (ℓ + 1))) := by
        obtain ⟨M, hM⟩ := hex_m
        induction M with
        | zero => exact ⟨0, le_of_lt htk₀, hM⟩
        | succ m ih =>
          by_cases htm : t < traj.τ (r (k₀ + 2 * (m + 1)))
          · exact ih htm
          · exact ⟨m + 1, not_lt.1 htm, hM⟩
      obtain ⟨ℓ, hlower, hupper⟩ := hex_min
      let n : ℕ := k₀ + 2 * ℓ
      have hlower' : traj.τ (r n) ≤ t := hlower
      have hy_n_norm : ‖y (traj.τ (r n))‖ ≤ B_y := hy_steady_norm ℓ
      have hsw_n : L.switchFun (x (traj.τ (r n))) (y (traj.τ (r n))) = 0 := hsteady_sw ℓ
      have hb_n := hdur_bound n B_y hBy hBy_top hy_n_norm (by rw [hsw_n, abs_zero]; exact hR)
      have hb_n1 := hdur_bound (n + 1) (stepRadius K yslNorm B_y)
        (stepRadius_nonneg (le_of_lt hK) hysl_nn hBy) hBy_step_top hb_n.2
        (by rw [hr_sw n, abs_zero]; exact hR)
      have hdrift_k :
          ‖(x (traj.τ (r n)) - x (traj.τ (r k₀))) -
              (traj.τ (r n) - traj.τ (r k₀)) • L.frds₀‖ ≤ M_x :=
        hdrift_steady ℓ
      have ht_lt_n2 : t < traj.τ (r (n + 2)) := by
        rwa [← show k₀ + 2 * (ℓ + 1) = n + 2 by dsimp [n]; omega]
      have hstep1_le : stepRadius K yslNorm B_y ≤ stepRadius K yslNorm R_top := by
        dsimp [stepRadius]
        nlinarith [le_of_lt hK, hBy_top]
      have htail : ‖x t - x (traj.τ (r n)) - (t - traj.τ (r n)) • L.frds₀‖ ≤
            2 * B_seg * V_max ∧
          ‖y t‖ ≤ stepRadius K yslNorm R_top := by
        by_cases htn1 : t ≤ traj.τ (r (n + 1))
        · have hfl := hr_flow n t ⟨hlower', htn1⟩
          have hsn : traj.side (r n) = false := (hsteady_side ℓ).1
          simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hfl
          have hyt : ‖y t‖ ≤ stepRadius K yslNorm R_top := by
            rw [hfl.2]
            exact ((hseg_y _ B_y hBy hy_n_norm _ (sub_nonneg.2 hlower')).2).trans hstep1_le
          have hdt_le : t - traj.τ (r n) ≤ 2 * B_seg := by linarith [hb_n.1]
          exact ⟨(hseg_x n t ⟨hlower', htn1⟩).trans (mul_le_mul_of_nonneg_right hdt_le hV_nn), hyt⟩
        · push Not at htn1
          have hdecomp_tail := two_seg_smul_decomp (x (traj.τ (r n))) (x (traj.τ (r (n + 1))))
            (x t) L.frds₀ (traj.τ (r n)) (traj.τ (r (n + 1))) t
          have hxt : ‖x t - x (traj.τ (r n)) - (t - traj.τ (r n)) • L.frds₀‖ ≤
              2 * B_seg * V_max := by
            rw [hdecomp_tail]
            have hseg1 := hseg_x n (traj.τ (r (n + 1)))
              (right_mem_Icc.2 (le_of_lt (hr_tau_strict (Nat.lt_succ_self n))))
            have hseg2 := hseg_x (n + 1) t ⟨le_of_lt htn1, le_of_lt ht_lt_n2⟩
            have h1 : ‖(x (traj.τ (r (n + 1))) - x (traj.τ (r n)) -
                  (traj.τ (r (n + 1)) - traj.τ (r n)) • L.frds₀) +
                  (x t - x (traj.τ (r (n + 1))) - (t - traj.τ (r (n + 1))) • L.frds₀)‖ ≤
                (t - traj.τ (r n)) * V_max :=
              ((norm_add_le _ _).trans (add_le_add hseg1 hseg2)).trans_eq
                (by rw [← add_mul, sub_add_sub_cancel'])
            have hdt_le : t - traj.τ (r n) ≤ 2 * B_seg := by
              linarith [hb_n.1, hb_n1.1, ht_lt_n2]
            exact h1.trans (mul_le_mul_of_nonneg_right hdt_le hV_nn)
          have hfl := hr_flow (n + 1) t ⟨le_of_lt htn1, le_of_lt ht_lt_n2⟩
          have hsn1 : traj.side (r (n + 1)) = true := (hsteady_side ℓ).2
          simp only [hsn1, ↓reduceIte] at hfl
          have hyt : ‖y t‖ ≤ stepRadius K yslNorm R_top := by
            rw [hfl.2]
            exact (hseg_y _ R_top hR_top (hb_n.2.trans hBy_step_top) _
              (sub_nonneg.2 (le_of_lt htn1))).1
          exact ⟨hxt, hyt⟩
      have hdecomp_all := three_seg_smul_decomp x₀ (x (traj.τ (r k₀))) (x (traj.τ (r n)))
        (x t) L.frds₀ (traj.τ (r k₀)) (traj.τ (r n)) t
      have htau_k₀_nn : 0 ≤ traj.τ (r k₀) := by
        calc (0 : ℝ) = traj.τ (r 0) := hr0_eq.symm
          _ ≤ traj.τ (r k₀) := hr_tau_strict.monotone (Nat.zero_le k₀)
      have hpref_k₀ := hprefix_bound (traj.τ (r k₀)) htau_k₀_nn le_rfl
      have hxt_all : ‖x t - x₀ - t • L.frds₀‖ ≤ C_x := by
        rw [hdecomp_all, ← hCx_eq]
        have h12 : ‖(x (traj.τ (r k₀)) - x₀ - traj.τ (r k₀) • L.frds₀) +
              ((x (traj.τ (r n)) - x (traj.τ (r k₀))) -
                (traj.τ (r n) - traj.τ (r k₀)) • L.frds₀)‖ ≤
            2 * B_seg * V_max + M_x :=
          (norm_add_le _ _).trans (add_le_add hpref_k₀.1 hdrift_k)
        exact (norm_add_le _ _).trans (add_le_add h12 htail.1)
      have hyt_all : ‖y t - y₀‖ ≤ C_y :=
        (norm_sub_le _ _).trans (by linarith [htail.2, hy₀_norm, hCy_eq])
      exact ⟨hxt_all, hyt_all⟩
  refine ⟨hmain_t, fun t ht1 ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hrewrite : t⁻¹ • (x t - x₀) - L.frds₀ = t⁻¹ • (x t - x₀ - t • L.frds₀) := by
    conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt ht_pos)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hmain_t t (le_of_lt ht_pos)).1 (inv_nonneg.2 (le_of_lt ht_pos))

/-- **Theorem 5.1 (`main.tex:989–996`)**: For
any `R ≥ 0`, there exist `C_x ≥ 0` and `C_y ≥ 0` such that every non-sliding piecewise truncated
trajectory `(x(t), y(t))` starting at `(x₀, y₀)` with `‖y₀‖ ≤ R` and `|L.switchFun x₀ y₀| ≤ R`
satisfies `‖x(t) - x₀ - t • f_{rd,s}^0‖ ≤ C_x` and `‖y(t) - y₀‖ ≤ C_y` for all `t ≥ 0`, and
`‖t⁻¹ • (x(t) - x₀) - f_{rd,s}^0‖ ≤ C_x / t` for all `t ≥ 1`. -/
theorem thm_convergence (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_x C_y : ℝ, 0 ≤ C_x ∧ 0 ≤ C_y ∧
      ∀ (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F),
        ‖y₀‖ ≤ R → |L.switchFun x₀ y₀| ≤ R → NonSlidingTruncatedTraj L x₀ y₀ x y →
        (∀ t : ℝ, 0 ≤ t → ‖x t - x₀ - t • L.frds₀‖ ≤ C_x ∧ ‖y t - y₀‖ ≤ C_y) ∧
        (∀ t : ℝ, 1 ≤ t → ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ C_x / t) := by
  have hrep' := hrep; rw [L.isRepellingSlidingCase_def] at hrep'
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  obtain ⟨c_lo, c_hi, R₀, hc_lo, hc_hi_ge, hR₀, V, hV_eq, hV_pair⟩ :=
    L.exists_flowY_pair_lyap_bound
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hc_hi_ge
  have hc₁ : 0 < L.TMinus - L.SMinus := sub_pos.2 hrep'.1
  have hc₂ : 0 < L.SPlus - L.TPlus := sub_pos.2 hrep'.2.2
  set yslNorm : ℝ := ‖L.yslMinus‖ + ‖L.yslPlus‖
  have hysl_nn : 0 ≤ yslNorm := by positivity
  have hstepR_ge : ∀ r : ℝ, 0 ≤ r → r ≤ stepRadius K yslNorm r := fun r hr ↦
    stepRadius_le_self (le_of_lt hK) hysl_nn hr
  set R₁ := stepRadius K yslNorm R
  set R₂ := stepRadius K yslNorm R₁
  have hR₁ : 0 ≤ R₁ := hR.trans (hstepR_ge R hR)
  have hR₂ : 0 ≤ R₂ := hR₁.trans (hstepR_ge R₁ hR₁)
  set B_y : ℝ := (max (c_hi * R₂) R₀) / c_lo
  have hBy : 0 ≤ B_y := by dsimp [B_y]; positivity
  have hR₂_le_By : R₂ ≤ B_y := by
    have hmul : c_lo * R₂ ≤ max (c_hi * R₂) R₀ :=
      (mul_le_mul_of_nonneg_right hc_hi_ge hR₂).trans (le_max_left _ _)
    exact (le_div_iff₀' hc_lo).2 hmul
  set R_top : ℝ := stepRadius K yslNorm (max R₂ B_y)
  have hmax_nn : 0 ≤ max R₂ B_y := hR₂.trans (le_max_left _ _)
  have hR_top : 0 ≤ R_top := stepRadius_nonneg (le_of_lt hK) hysl_nn hmax_nn
  have hR₂_top : R₂ ≤ R_top := (le_max_left _ _).trans (hstepR_ge _ hmax_nn)
  have hBy_top : B_y ≤ R_top := (le_max_right _ _).trans (hstepR_ge _ hmax_nn)
  have hBy_step_top : stepRadius K yslNorm B_y ≤ R_top := by
    dsimp [R_top, stepRadius]
    have : B_y ≤ max R₂ B_y := le_max_right _ _
    nlinarith [le_of_lt hK]
  set B_seg : ℝ := max 1 (max
    ((R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R_top + ‖L.yslPlus‖)) / (L.SPlus - L.TPlus))
    ((R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R_top + ‖L.yslMinus‖)) / (L.TMinus - L.SMinus)))
  have hB_seg : 0 ≤ B_seg := le_trans zero_le_one (le_max_left _ _)
  set M_x : ℝ := (‖L.hy₀.comp L.gyInv‖ * (2 * B_y) / L.hrdx₀ (L.fMinus₀ - L.fPlus₀)) *
    ‖L.fMinus₀ - L.fPlus₀‖
  have hMx : 0 ≤ M_x := by have := L.hrdx₀_sub_pos; dsimp [M_x]; positivity
  set V_max : ℝ := ‖L.fPlus₀‖ + ‖L.fMinus₀‖ + ‖L.frds₀‖
  set C_x : ℝ := 2 * B_seg * V_max + M_x + 2 * B_seg * V_max
  set C_y : ℝ := stepRadius K yslNorm R_top + R
  have hV_nn : 0 ≤ V_max := by dsimp [V_max]; positivity
  have hCy_nn : 0 ≤ C_y := add_nonneg (stepRadius_nonneg (le_of_lt hK) hysl_nn hR_top) hR
  refine ⟨C_x, C_y, by positivity, hCy_nn, fun x₀ y₀ x y hy₀_norm hH₀_norm traj ↦ ?_⟩
  let r : ℕ → ℕ := sideFlipSeq hrep traj
  have hr_strict : StrictMono r := sideFlipSeq_strictMono hrep traj
  have hr_flip : ∀ n : ℕ, traj.side (r (n + 1)) = !traj.side (r n) :=
    sideFlipSeq_flip hrep traj
  have hr_sw : ∀ n : ℕ, L.switchFun (x (traj.τ (r (n + 1)))) (y (traj.τ (r (n + 1)))) = 0 :=
    sideFlipSeq_sw hrep traj
  have hr_flow : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (traj.τ (r n)) (traj.τ (r (n + 1))) →
      if traj.side (r n) then
        x t = L.flowXPlus (t - traj.τ (r n)) (x (traj.τ (r n))) ∧
          y t = L.flowYPlus (t - traj.τ (r n)) (y (traj.τ (r n)))
      else
        x t = L.flowXMinus (t - traj.τ (r n)) (x (traj.τ (r n))) ∧
          y t = L.flowYMinus (t - traj.τ (r n)) (y (traj.τ (r n))) :=
    sideFlipSeq_flow hrep traj
  have hr_tau_strict : StrictMono (fun n ↦ traj.τ (r n)) := traj.τ_strictMono.comp hr_strict
  have hr_tau_tendsto : Tendsto (fun n ↦ traj.τ (r n)) atTop atTop :=
    sideFlipSeq_tau_tendsto hrep traj
  have hseg_y : ∀ (z : F) (rad : ℝ), 0 ≤ rad → ‖z‖ ≤ rad → ∀ s : ℝ, 0 ≤ s →
      ‖L.flowYPlus s z‖ ≤ stepRadius K yslNorm rad ∧
        ‖L.flowYMinus s z‖ ≤ stepRadius K yslNorm rad := by
    intro z rad hrad hz s hs
    have h1 := L.norm_flowY_le hK hα hdecay hs hz (ysl := L.yslPlus)
    have h2 := L.norm_flowY_le hK hα hdecay hs hz (ysl := L.yslMinus)
    have : 0 ≤ ‖L.yslMinus‖ + K * ‖L.yslMinus‖ := by positivity
    have : 0 ≤ ‖L.yslPlus‖ + K * ‖L.yslPlus‖ := by positivity
    rw [L.flowYPlus_eq, L.flowYMinus_eq]; dsimp [stepRadius, yslNorm]
    exact ⟨by nlinarith, by nlinarith⟩
  have hseg_x : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (traj.τ (r n)) (traj.τ (r (n + 1))) →
      ‖x t - x (traj.τ (r n)) - (t - traj.τ (r n)) • L.frds₀‖ ≤
        (t - traj.τ (r n)) * V_max := by
    intro n t ht
    have hfl := hr_flow n t ht; have hdt : 0 ≤ t - traj.τ (r n) := sub_nonneg.2 ht.1
    cases hside : traj.side (r n)
    · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hfl
      rw [hfl.1, L.flowXMinus_eq, add_sub_cancel_left]
      have hsub : ‖(t - traj.τ (r n)) • L.fMinus₀ - (t - traj.τ (r n)) • L.frds₀‖ ≤
          (t - traj.τ (r n)) * ‖L.fMinus₀‖ + (t - traj.τ (r n)) * ‖L.frds₀‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hdt])
      exact hsub.trans (by dsimp [V_max]; nlinarith [norm_nonneg L.fPlus₀])
    · simp only [hside, ↓reduceIte] at hfl
      rw [hfl.1, L.flowXPlus_eq, add_sub_cancel_left]
      have hsub : ‖(t - traj.τ (r n)) • L.fPlus₀ - (t - traj.τ (r n)) • L.frds₀‖ ≤
          (t - traj.τ (r n)) * ‖L.fPlus₀‖ + (t - traj.τ (r n)) * ‖L.frds₀‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hdt])
      exact hsub.trans (by dsimp [V_max]; nlinarith [norm_nonneg L.fMinus₀])
  have hdur_bound : ∀ (n : ℕ) (rad : ℝ), 0 ≤ rad → rad ≤ R_top →
      ‖y (traj.τ (r n))‖ ≤ rad →
      |L.switchFun (x (traj.τ (r n))) (y (traj.τ (r n)))| ≤ R →
      traj.τ (r (n + 1)) - traj.τ (r n) ≤ B_seg ∧
        ‖y (traj.τ (r (n + 1)))‖ ≤ stepRadius K yslNorm rad := by
    intro n rad hrad hrad_top hyn hHn
    have hdt : 0 < traj.τ (r (n + 1)) - traj.τ (r n) :=
      sub_pos.2 (hr_tau_strict (Nat.lt_succ_self n))
    have hfl := hr_flow n (traj.τ (r (n + 1))) (right_mem_Icc.2 (le_of_lt
      (hr_tau_strict (Nat.lt_succ_self n))))
    have hsw := hr_sw n
    cases hside : traj.side (r n)
    · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hfl
      have hy_next : ‖y (traj.τ (r (n + 1)))‖ ≤ stepRadius K yslNorm rad := by
        rw [hfl.2]; exact (hseg_y _ rad hrad hyn _ (le_of_lt hdt)).2
      rw [hfl.1, hfl.2, L.switchFun_flowMinus_eq, L.switchAlongMinus_eq,
        L.hrdx₀_fMinus₀_eq] at hsw
      have hrem := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
        (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt hdt))
        ((norm_sub_le _ _).trans (by linarith) :
          ‖y (traj.τ (r n)) - L.yslMinus‖ ≤ R_top + ‖L.yslMinus‖)
      have hdiv : traj.τ (r (n + 1)) - traj.τ (r n) ≤
          (R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R_top + ‖L.yslMinus‖)) /
            (L.TMinus - L.SMinus) :=
        (le_div_iff₀ hc₁).2 (by have := (abs_le.1 hHn).1; have := (abs_le.1 hrem).2; linarith)
      exact ⟨hdiv.trans ((le_max_right _ _).trans (le_max_right _ _)), hy_next⟩
    · simp only [hside, ↓reduceIte] at hfl
      have hy_next : ‖y (traj.τ (r (n + 1)))‖ ≤ stepRadius K yslNorm rad := by
        rw [hfl.2]; exact (hseg_y _ rad hrad hyn _ (le_of_lt hdt)).1
      rw [hfl.1, hfl.2, L.switchFun_flowPlus_eq, L.switchAlongPlus_eq, L.hrdx₀_fPlus₀_eq] at hsw
      have hrem := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
        (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt hdt))
        ((norm_sub_le _ _).trans (by linarith) :
          ‖y (traj.τ (r n)) - L.yslPlus‖ ≤ R_top + ‖L.yslPlus‖)
      have hdiv : traj.τ (r (n + 1)) - traj.τ (r n) ≤
          (R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R_top + ‖L.yslPlus‖)) /
            (L.SPlus - L.TPlus) :=
        (le_div_iff₀ hc₂).2 (by have := (abs_le.1 hHn).2; have := (abs_le.1 hrem).1; linarith)
      exact ⟨hdiv.trans ((le_max_left _ _).trans (le_max_right _ _)), hy_next⟩
  exact thm_convergence_aux traj r hK hysl_nn hc_lo hc_hi hR hR₁ hBy
    hR₂_le_By hR_top hR₂_top hBy_top hBy_step_top hB_seg hMx hV_nn
    rfl rfl rfl rfl hV_eq hV_pair hy₀_norm hH₀_norm rfl
    hr_strict hr_flip hr_sw hr_flow hr_tau_tendsto hseg_y hseg_x hdur_bound
    (hstepR_ge R hR) (hstepR_ge R₁ hR₁) rfl rfl

private lemma nonSlidingTruncatedTraj_exists_side_false (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F}
    (hH0 : L.switchFun x₀ y₀ = 0) (hy₀ : L.TPlus ≤ L.hy₀ y₀) :
    ∃ x : ℝ → E, ∃ y : ℝ → F,
      ∃ traj : NonSlidingTruncatedTraj L x₀ y₀ x y, traj.side 0 = false := by
  have hrep' := hrep; rw [L.isRepellingSlidingCase_def] at hrep'
  let p : ℕ → E × F := fun ℓ ↦ L.returnMap^[ℓ] (x₀, y₀)
  have hp_mem : ∀ ℓ : ℕ, L.switchFun (p ℓ).1 (p ℓ).2 = 0 ∧ L.TPlus ≤ L.hy₀ (p ℓ).2 := fun ℓ ↦
    (L.mapsTo_returnMap hrep).iterate ℓ ⟨hH0, hy₀⟩
  let q : ℕ → E × F := fun ℓ ↦
    (L.flowXMinus (L.returnTimeMinus (p ℓ).2) (p ℓ).1,
      L.flowYMinus (L.returnTimeMinus (p ℓ).2) (p ℓ).2)
  let segDur : ℕ → ℝ := fun k ↦
    if k % 2 = 0 then L.returnTimeMinus (p (k / 2)).2 else L.returnTimePlus (p (k / 2)).2
  let nodePt : ℕ → E × F := fun k ↦ if k % 2 = 0 then p (k / 2) else q (k / 2)
  let τ : ℕ → ℝ := Nat.rec 0 (fun k acc ↦ acc + segDur k)
  let side : ℕ → Bool := fun k ↦ k % 2 = 1
  have hq_mem : ∀ ℓ : ℕ, L.switchFun (q ℓ).1 (q ℓ).2 = 0 ∧ L.hy₀ (q ℓ).2 < L.TPlus := by
    intro ℓ
    have hgt : L.TMinus < L.hy₀ (p ℓ).2 := lt_of_lt_of_le hrep'.2.1 (hp_mem ℓ).2
    refine ⟨?_, ?_⟩
    · dsimp [q]
      rw [L.switchFun_flowMinus_eq, (hp_mem ℓ).1, zero_add, returnTimeMinus_apply]
      exact L.switchAlongMinus_tMinus hgt
    · dsimp [q]; rw [returnTimeMinus_apply]
      exact lt_of_le_of_lt (L.hy₀_flowYMinus_tMinus_le hgt) hrep'.2.1
  have hq_next : ∀ ℓ : ℕ,
      L.flowXPlus (L.returnTimePlus (p ℓ).2) (q ℓ).1 = (p (ℓ + 1)).1 ∧
      L.flowYPlus (L.returnTimePlus (p ℓ).2) (q ℓ).2 = (p (ℓ + 1)).2 := by
    intro ℓ
    have hsuc : p (ℓ + 1) = L.returnMap (p ℓ) :=
      Function.iterate_succ_apply' L.returnMap ℓ (x₀, y₀)
    dsimp only [q]
    rw [hsuc, returnMap_apply, returnMapX_apply, returnMapY_apply,
      L.flowXMinus_eq, L.flowXPlus_eq, add_assoc]
    exact ⟨rfl, rfl⟩
  have hdur_pos : ∀ k : ℕ, 0 < segDur k := by
    intro k; dsimp [segDur]; split_ifs
    · exact L.returnTimeMinus_pos hrep (hp_mem _).2
    · exact L.returnTimePlus_pos hrep (hp_mem _).2
  have hτ_strict : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change τ k < τ k + segDur k; linarith [hdur_pos k]
  obtain ⟨B_y, _, horb⟩ := L.exists_returnMapY_orbit_bound hrep (norm_nonneg y₀)
  obtain ⟨t_low, ht_low, hlow⟩ := L.exists_returnTime_lower_bound hrep (norm_nonneg y₀ |>.trans
    (show ‖y₀‖ ≤ B_y by simpa using horb y₀ hy₀ le_rfl 0))
  have hp2 : ∀ ℓ : ℕ, (p ℓ).2 = L.returnMapY^[ℓ] y₀ := fun ℓ ↦
    (L.iterate_returnMapX_eq x₀ y₀ ℓ).2
  have hdur_low : ∀ k : ℕ, t_low ≤ segDur k := by
    intro k; dsimp [segDur]
    have hy_mem : L.TPlus ≤ L.hy₀ (p (k / 2)).2 := (hp_mem _).2
    have hy_norm : ‖(p (k / 2)).2‖ ≤ B_y := by rw [hp2]; exact horb y₀ hy₀ le_rfl _
    split_ifs
    · exact (hlow _ hy_mem hy_norm).1
    · exact (hlow _ hy_mem hy_norm).2
  have hτ_ge : ∀ k : ℕ, (k : ℝ) * t_low ≤ τ k := by
    intro k; induction k with
    | zero => simp [τ]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      change τ k + segDur k ≥ _
      linarith [hdur_low k]
  have hτ_tendsto : Tendsto τ atTop atTop :=
    tendsto_atTop_mono hτ_ge (tendsto_natCast_atTop_atTop.atTop_mul_const ht_low)
  classical
  have hex_Ico : ∀ {t : ℝ}, 0 ≤ t → ∃ k : ℕ, t ∈ Ico (τ k) (τ (k + 1)) := by
    intro t ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hτ_tendsto (t + 1))
    have hltN : t < τ N := by linarith [hN N le_rfl]
    clear hN
    induction N with
    | zero => exfalso; change t < 0 at hltN; linarith
    | succ N ih =>
      rcases lt_or_ge t (τ N) with hlt | hge
      · exact ih hlt
      · exact ⟨N, hge, hltN⟩
  let idx (t : ℝ) : ℕ := if h : 0 ≤ t then Classical.choose (hex_Ico h) else 0
  have hidx_Ico : ∀ (t : ℝ) (ht : 0 ≤ t), t ∈ Ico (τ (idx t)) (τ (idx t + 1)) := fun t ht ↦ by
    have heq : idx t = Classical.choose (hex_Ico ht) := dite_eq_left ht
    rw [heq]; exact Classical.choose_spec (hex_Ico ht)
  have hidx_mem : ∀ (t : ℝ), 0 ≤ t → t ∈ Icc (τ (idx t)) (τ (idx t + 1)) := fun t ht ↦
    Ico_subset_Icc_self (hidx_Ico t ht)
  let x : ℝ → E := fun t ↦
    let k := idx t
    if k % 2 = 0 then L.flowXMinus (t - τ k) (nodePt k).1
    else L.flowXPlus (t - τ k) (nodePt k).1
  let y : ℝ → F := fun t ↦
    let k := idx t
    if k % 2 = 0 then L.flowYMinus (t - τ k) (nodePt k).2
    else L.flowYPlus (t - τ k) (nodePt k).2
  have hxy_node : ∀ k : ℕ, x (τ k) = (nodePt k).1 ∧ y (τ k) = (nodePt k).2 := by
    intro k
    have hmem_k := hidx_Ico (τ k)
      (by linarith [hτ_ge k, mul_nonneg (Nat.cast_nonneg k) (le_of_lt ht_low)])
    have hk_eq : idx (τ k) = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : idx (τ k) + 1 ≤ k := hlt
        have := hτ_strict.monotone hle
        linarith [hmem_k.2]
      · have := hτ_strict hgt
        linarith [hmem_k.1]
    dsimp [x, y]; rw [hk_eq, sub_self]
    split_ifs <;> simp
  refine ⟨x, y, {
    τ := τ
    side := side
    τ_zero := rfl
    τ_strictMono := hτ_strict
    τ_tendsto := hτ_tendsto
    init := by
      have h0 := hxy_node 0
      change x 0 = x₀ ∧ y 0 = y₀
      simpa [nodePt, p, show τ 0 = 0 from rfl] using h0
    segment := fun k ↦ ?_ }, rfl⟩
  have hseg_idx : ∀ t ∈ Ioo (τ k) (τ (k + 1)), idx t = k := by
    intro t ht
    have hmem_t := hidx_mem t
      (by linarith [hτ_ge k, mul_nonneg (Nat.cast_nonneg k) (le_of_lt ht_low), ht.1])
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : idx t + 1 ≤ k := hlt
      have := hτ_strict.monotone this; linarith [hmem_t.2, ht.1]
    · have : k + 1 ≤ idx t := hgt
      have := hτ_strict.monotone this; linarith [hmem_t.1, ht.2]
  have hnode_succ : ∀ k : ℕ,
      (if k % 2 = 0 then
        (L.flowXMinus (segDur k) (nodePt k).1, L.flowYMinus (segDur k) (nodePt k).2)
      else
        (L.flowXPlus (segDur k) (nodePt k).1, L.flowYPlus (segDur k) (nodePt k).2)) =
        nodePt (k + 1) := by
    intro j
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hj0 : j % 2 = 0 := by omega
      have hj1 : (j + 1) % 2 ≠ 0 := by omega
      have hd0 : j / 2 = m := by omega
      have hd1 : (j + 1) / 2 = m := by omega
      simp only [hj0, ↓reduceIte, segDur, nodePt, hj1, hd0, hd1, q]
    · have hj0 : j % 2 ≠ 0 := by omega
      have hj1 : (j + 1) % 2 = 0 := by omega
      have hd0 : j / 2 = m := by omega
      have hd1 : (j + 1) / 2 = m + 1 := by omega
      simp only [hj0, ↓reduceIte, segDur, nodePt, hj1, hd0, hd1]
      exact Prod.ext (hq_next m).1 (hq_next m).2
  have hxy_on_Icc : ∀ t ∈ Icc (τ k) (τ (k + 1)),
      if side k then
        x t = L.flowXPlus (t - τ k) (x (τ k)) ∧ y t = L.flowYPlus (t - τ k) (y (τ k))
      else
        x t = L.flowXMinus (t - τ k) (x (τ k)) ∧ y t = L.flowYMinus (t - τ k) (y (τ k)) := by
    intro t ht
    have hside_iff : side k = true ↔ k % 2 = 1 := by simp [side]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [sub_self]
      cases hsk : side k <;> simp [L.flowXPlus_zero, L.flowYPlus_zero,
        L.flowXMinus_zero, L.flowYMinus_zero]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · have hsucc := hnode_succ k
        have hd_eq : τ (k + 1) - τ k = segDur k := by change τ k + segDur k - τ k = segDur k; ring
        rw [hd_eq, (hxy_node k).1, (hxy_node k).2, (hxy_node (k + 1)).1, (hxy_node (k + 1)).2]
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have hsf : side k = false := by simp [side, hk0]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]; simp only [hk0, ↓reduceIte] at hsucc
          exact ⟨congrArg Prod.fst hsucc.symm, congrArg Prod.snd hsucc.symm⟩
        · have hst : side k = true := by simp [side, hk1]
          simp only [hst, ↓reduceIte]; simp only [hk1, Nat.one_ne_zero, ↓reduceIte] at hsucc
          exact ⟨congrArg Prod.fst hsucc.symm, congrArg Prod.snd hsucc.symm⟩
      · have hidx_k := hseg_idx t ⟨ht_gt, ht_lt⟩
        rw [(hxy_node k).1, (hxy_node k).2]
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have hsf : side k = false := by simp [side, hk0]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          dsimp [x, y]; rw [hidx_k]; simp [hk0]
        · have hst : side k = true := by simp [side, hk1]
          simp only [hst, ↓reduceIte]
          dsimp [x, y]; rw [hidx_k]; simp [hk1]
  refine ⟨hxy_on_Icc, fun t ht ↦ ?_, ?_⟩
  · have hfl := hxy_on_Icc t (Ioo_subset_Icc_self ht)
    have hidx_k := hseg_idx t ht
    have hdt_Ioo : t - τ k ∈ Ioo 0 (segDur k) := by
      have : τ (k + 1) = τ k + segDur k := rfl
      exact ⟨sub_pos.2 ht.1, by linarith [ht.2]⟩
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hsf : side k = false := by simp [side, hk0]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
      have hd_eq : segDur k = L.tMinus (p (k / 2)).2 := by simp [segDur, hk0]
      have hnd : nodePt k = p (k / 2) := by simp [nodePt, hk0]
      have hgt : L.TMinus < L.hy₀ (p (k / 2)).2 := lt_of_lt_of_le hrep'.2.1 (hp_mem _).2
      rw [hfl.1, hfl.2, (hxy_node k).1, (hxy_node k).2, hnd, L.switchFun_flowMinus_eq,
        (hp_mem _).1, zero_add]
      exact L.switchAlongMinus_neg_of_mem_Ioo hgt (hd_eq ▸ hdt_Ioo)
    · have hst : side k = true := by simp [side, hk1]
      simp only [hst, ↓reduceIte] at hfl ⊢
      have hd_eq : segDur k = L.tPlus (q (k / 2)).2 := by
        simp [segDur, hk1, q, returnTimePlus_apply, returnTimeMinus_apply]
      have hnd : nodePt k = q (k / 2) := by simp [nodePt, hk1]
      rw [hfl.1, hfl.2, (hxy_node k).1, (hxy_node k).2, hnd, L.switchFun_flowPlus_eq,
        (hq_mem _).1, zero_add]
      exact L.switchAlongPlus_pos_of_mem_Ioo (hq_mem _).2 (hd_eq ▸ hdt_Ioo)
  · rw [(hxy_node (k + 1)).1, (hxy_node (k + 1)).2]
    dsimp [nodePt]; split_ifs
    · exact (hp_mem _).1
    · exact (hq_mem _).1

/-- Non-vacuity witness for `NonSlidingTruncatedTraj`: every `(x₀, y₀) ∈ ℋ₀⁺` in the repelling
sliding regime admits a non-sliding piecewise truncated trajectory `(x(t), y(t))` built by
alternating `F_-` and `F_+` segments at the iterates of `returnMap`. -/
theorem nonSlidingTruncatedTraj_exists (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F}
    (hH0 : L.switchFun x₀ y₀ = 0) (hy₀ : L.TPlus ≤ L.hy₀ y₀) :
    ∃ x : ℝ → E, ∃ y : ℝ → F, Nonempty (NonSlidingTruncatedTraj L x₀ y₀ x y) := by
  obtain ⟨x, y, traj, _⟩ := L.nonSlidingTruncatedTraj_exists_side_false hrep hH0 hy₀
  exact ⟨x, y, ⟨traj⟩⟩

/-- Disproof of the literal `‖y₀‖`-only uniformity claim in Theorem 5.1 (`main.tex:995`): for
every repelling-sliding `LinearizedSlowFast E F` and every `R ≥ 0`, there exists **no** constant
`C_x ≥ 0` depending only on `‖y₀‖ ≤ R` such that every non-sliding truncated trajectory starting
with `‖y₀‖ ≤ R` satisfies `‖t⁻¹ • (x(t) - x₀) - f_{rd,s}^0‖ ≤ C_x / t` for large `t` (even
allowing an arbitrary trajectory-dependent transient threshold `T₀`). Indeed, starting at
`(x₀, 0)` with large `switchFun x₀ 0 > 0` forces an arbitrarily long `F_+` pre-segment before
entering `ℋ₀⁺`, creating a permanent `O(|H(x₀, 0)|)` slow-drift offset. -/
theorem not_thm_convergence_normY_only (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ¬ ∃ C_x : ℝ, 0 ≤ C_x ∧
      ∀ (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F),
        ‖y₀‖ ≤ R → NonSlidingTruncatedTraj L x₀ y₀ x y →
        ∃ T₀ : ℝ, ∀ t : ℝ, max 1 T₀ ≤ t →
          ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ C_x / t := by
  rintro ⟨C_x, hCx, hbd⟩
  have hdiff_ne : L.fPlus₀ - L.frds₀ ≠ 0 := by
    intro h0
    have := congrArg L.hrdx₀ h0
    rw [map_sub, L.hrdx₀_frds₀_eq_zero, sub_zero, map_zero] at this
    exact L.hrdx₀_fPlus₀_neg.ne this
  have hdiff_pos : 0 < ‖L.fPlus₀ - L.frds₀‖ := norm_pos_iff.2 hdiff_ne
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  let R_y : ℝ := ‖L.yslPlus‖ + K * ‖L.yslPlus‖
  have hRy : 0 ≤ R_y := by positivity
  have hy_bd : ∀ s : ℝ, 0 ≤ s → ‖L.flowYPlus s 0‖ ≤ R_y := fun s hs ↦ by
    rw [L.flowYPlus_eq]
    have h1 := L.norm_flowY_le hK hα hdecay hs (by simp : ‖(0 : F)‖ ≤ 0) (ysl := L.yslPlus)
    simpa [R_y] using h1
  obtain ⟨C_tail, _, hCtail, _, htail_bd⟩ := L.thm_convergence hrep hRy
  let B : ℝ := (C_x + C_tail + 1) / ‖L.fPlus₀ - L.frds₀‖
  have hB_pos : 0 < B := by positivity
  obtain ⟨x₀, _, t₁, ht₁_gt, ht₁_Ico, ht₁_sw, ht₁_H⟩ := L.exists_reach_time_gt_of_normY hrep B
  have ht₁_pos : 0 < t₁ := hB_pos.trans ht₁_gt
  let x₁ : E := L.flowXPlus t₁ x₀
  let y₁ : F := L.flowYPlus t₁ 0
  obtain ⟨x_tail, y_tail, traj_tail, hside0⟩ :=
    L.nonSlidingTruncatedTraj_exists_side_false hrep ht₁_sw ht₁_H
  let τ : ℕ → ℝ := fun k ↦ Nat.casesOn k 0 (fun m ↦ t₁ + traj_tail.τ m)
  let side : ℕ → Bool := fun k ↦ Nat.casesOn k true traj_tail.side
  let x : ℝ → E := fun t ↦ if t ≤ t₁ then L.flowXPlus t x₀ else x_tail (t - t₁)
  let y : ℝ → F := fun t ↦ if t ≤ t₁ then L.flowYPlus t 0 else y_tail (t - t₁)
  have htail_eq : ∀ u : ℝ, t₁ ≤ u → x u = x_tail (u - t₁) ∧ y u = y_tail (u - t₁) := by
    intro u hu
    dsimp [x, y]
    split_ifs with hle
    · obtain rfl := le_antisymm hle hu
      rw [sub_self]
      exact ⟨traj_tail.init.1.symm, traj_tail.init.2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hτ_ge : ∀ m : ℕ, t₁ ≤ t₁ + traj_tail.τ m := fun m ↦ by
    have h0 : (0 : ℝ) ≤ traj_tail.τ m := by
      rw [← traj_tail.τ_zero]; exact traj_tail.τ_strictMono.monotone (Nat.zero_le m)
    linarith
  let traj : NonSlidingTruncatedTraj L x₀ 0 x y := {
    τ := τ
    side := side
    τ_zero := rfl
    τ_strictMono := strictMono_nat_of_lt_succ fun k ↦ by
      cases k with
      | zero => change (0 : ℝ) < t₁ + traj_tail.τ 0; rw [traj_tail.τ_zero, add_zero]; exact ht₁_pos
      | succ m =>
        change t₁ + traj_tail.τ m < t₁ + traj_tail.τ (m + 1)
        linarith [traj_tail.τ_strictMono (Nat.lt_succ_self m)]
    τ_tendsto := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 traj_tail.τ_tendsto (M - t₁)
      refine ⟨N + 1, fun k hk ↦ ?_⟩
      cases k with
      | zero => omega
      | succ m =>
        change M ≤ t₁ + traj_tail.τ m
        linarith [hN m (Nat.succ_le_succ_iff.1 hk)]
    init := by
      dsimp [x, y]
      rw [ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim),
        ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim), L.flowXPlus_zero, L.flowYPlus_zero]
      exact ⟨rfl, rfl⟩
    segment := fun k ↦ by
      cases k with
      | zero =>
        have hτ0 : τ 0 = 0 := rfl
        have hτ1 : τ (0 + 1) = t₁ := by simp [τ, traj_tail.τ_zero]
        have hside0' : side 0 = true := rfl
        have hx0_eq : x 0 = x₀ := by
          dsimp [x]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim), L.flowXPlus_zero]
        have hy0_eq : y 0 = 0 := by
          dsimp [y]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim), L.flowYPlus_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [hside0', hτ0, hτ1]
          intro t ht
          simp only [↓reduceIte, sub_zero, hx0_eq, hy0_eq]
          dsimp [x, y]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht.2).elim),
            ite_eq_left_iff.2 (fun h ↦ (h ht.2).elim)]
          exact ⟨rfl, rfl⟩
        · rw [hside0', hτ0, hτ1]
          intro t ht
          simp only [↓reduceIte]
          dsimp [x, y]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht.2.le).elim),
            ite_eq_left_iff.2 (fun h ↦ (h ht.2.le).elim)]
          exact ht₁_Ico t ⟨ht.1.le, ht.2⟩
        · rw [hτ1]
          obtain ⟨hx1, hy1⟩ := htail_eq t₁ le_rfl
          rw [sub_self] at hx1 hy1
          rw [hx1, hy1, traj_tail.init.1, traj_tail.init.2]
          exact ht₁_sw
      | succ m =>
        have hm1 : t₁ ≤ τ (m + 1) := hτ_ge m
        have hnode := htail_eq (τ (m + 1)) hm1
        have hτ_sub : τ (m + 1) - t₁ = traj_tail.τ m := by dsimp [τ]; ring
        rw [hτ_sub] at hnode
        have hseg := traj_tail.segment m
        have hside_eq : side (m + 1) = traj_tail.side m := rfl
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
        · have ht_ge : t₁ ≤ t := hm1.trans ht.1
          have ht_tail := htail_eq t ht_ge
          have ht1 : τ (m + 1) ≤ t := ht.1
          have ht2 : t ≤ τ (m + 2) := ht.2
          have ht_Icc : t - t₁ ∈ Icc (traj_tail.τ m) (traj_tail.τ (m + 1)) :=
            ⟨by dsimp [τ] at ht1; linarith, by dsimp [τ] at ht2; linarith⟩
          have hfl := hseg.1 (t - t₁) ht_Icc
          have hdt : t - τ (m + 1) = (t - t₁) - traj_tail.τ m := by dsimp [τ]; ring
          rw [hside_eq, ht_tail.1, ht_tail.2, hnode.1, hnode.2, hdt]
          exact hfl
        · have ht_ge : t₁ ≤ t := hm1.trans ht.1.le
          have ht_tail := htail_eq t ht_ge
          have ht1 : τ (m + 1) < t := ht.1
          have ht2 : t < τ (m + 2) := ht.2
          have ht_Ioo : t - t₁ ∈ Ioo (traj_tail.τ m) (traj_tail.τ (m + 1)) :=
            ⟨by dsimp [τ] at ht1; linarith, by dsimp [τ] at ht2; linarith⟩
          rw [hside_eq, ht_tail.1, ht_tail.2]
          exact hseg.2.1 (t - t₁) ht_Ioo
        · have hsucc := htail_eq (τ (m + 2)) (hτ_ge (m + 1))
          have hτ_sub2 : τ (m + 2) - t₁ = traj_tail.τ (m + 1) := by dsimp [τ]; ring
          rw [hsucc.1, hsucc.2, hτ_sub2]
          exact hseg.2.2 }
  obtain ⟨T₀, hT₀⟩ := hbd x₀ 0 x y (by simpa using hR) traj
  let t : ℝ := max 1 (max T₀ (t₁ + 1))
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have ht_ge_T0 : max 1 T₀ ≤ t := max_le ht_ge1 ((le_max_left _ _).trans (le_max_right _ _))
  have ht_gt_t1 : t₁ < t := by
    have : t₁ + 1 ≤ t := (le_max_right T₀ (t₁ + 1)).trans (le_max_right 1 _)
    linarith
  have hx_bd : ‖x t - x₀ - t • L.frds₀‖ ≤ C_x := by
    have h1 := hT₀ t ht_ge_T0
    have hrewrite : x t - x₀ - t • L.frds₀ = t • (t⁻¹ • (x t - x₀) - L.frds₀) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    rw [hrewrite, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc
      t * ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ t * (C_x / t) :=
        mul_le_mul_of_nonneg_left h1 ht_pos.le
      _ = C_x := mul_div_cancel₀ _ ht_pos.ne'
  have hxt_tail : x t = x_tail (t - t₁) := (htail_eq t ht_gt_t1.le).1
  have htail_bd_t : ‖x_tail (t - t₁) - x₁ - (t - t₁) • L.frds₀‖ ≤ C_tail := by
    have hspec := (htail_bd x₁ y₁ x_tail y_tail (hy_bd t₁ ht₁_pos.le)
      (by rw [ht₁_sw, abs_zero]; exact hRy) traj_tail).1 (t - t₁) (by linarith)
    exact hspec.1
  have hx₁_eq : x₁ = x₀ + t₁ • L.fPlus₀ := L.flowXPlus_eq t₁ x₀
  have hdiff_id : t₁ • (L.fPlus₀ - L.frds₀) =
      (x t - x₀ - t • L.frds₀) - (x_tail (t - t₁) - x₁ - (t - t₁) • L.frds₀) := by
    rw [hxt_tail, hx₁_eq]; module
  have hnorm_le : t₁ * ‖L.fPlus₀ - L.frds₀‖ ≤ C_x + C_tail := by
    calc
      t₁ * ‖L.fPlus₀ - L.frds₀‖ = ‖t₁ • (L.fPlus₀ - L.frds₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht₁_pos.le]
      _ ≤ ‖x t - x₀ - t • L.frds₀‖ + ‖x_tail (t - t₁) - x₁ - (t - t₁) • L.frds₀‖ := by
        rw [hdiff_id]; exact norm_sub_le _ _
      _ ≤ C_x + C_tail := add_le_add hx_bd htail_bd_t
  have hnorm_gt : C_x + C_tail + 1 < t₁ * ‖L.fPlus₀ - L.frds₀‖ := by
    have hmul := mul_lt_mul_of_pos_right ht₁_gt hdiff_pos
    have hB_eq : B * ‖L.fPlus₀ - L.frds₀‖ = C_x + C_tail + 1 := by
      dsimp [B]; exact div_mul_cancel₀ _ hdiff_pos.ne'
    linarith
  linarith

/-- Specialization of Theorem 5.1 to initial points `(x₀, y₀) ∈ ℋ₀`:
when `L.switchFun x₀ y₀ = 0`, the constants `C_x, C_y` depend strictly on `‖y₀‖ ≤ R`. -/
theorem thm_convergence_on_H0 (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_x C_y : ℝ, 0 ≤ C_x ∧ 0 ≤ C_y ∧
      ∀ (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F),
        ‖y₀‖ ≤ R → L.switchFun x₀ y₀ = 0 → NonSlidingTruncatedTraj L x₀ y₀ x y →
        (∀ t : ℝ, 0 ≤ t → ‖x t - x₀ - t • L.frds₀‖ ≤ C_x ∧ ‖y t - y₀‖ ≤ C_y) ∧
        (∀ t : ℝ, 1 ≤ t → ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ C_x / t) := by
  obtain ⟨C_x, C_y, hCx, hCy, h⟩ := L.thm_convergence hrep hR
  exact ⟨C_x, C_y, hCx, hCy, fun x₀ y₀ x y hy hsw ↦
    h x₀ y₀ x y hy (by rw [hsw, abs_zero]; exact hR)⟩

end General

end LinearizedSlowFast

end Papers.arxiv_2508_03942
