module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Stella, Dario Bauso, Franco
   Blanchini, and Patrizio Colaneri, "Characterization of Invariance, Periodic Solutions and
   Optimization of Dynamic Financial Networks", arXiv:2501.12156 (v1),
   https://arxiv.org/abs/2501.12156. Original paper copyright (c) 2025 Leonardo Stella, Dario
   Bauso, Franco Blanchini, and Patrizio Colaneri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_12156.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dynamic Financial Networks: Periodic Solutions

This module formalizes Section V of the paper on periodic solutions and asymptotic behavior of
discrete-time dynamic financial networks with threshold failure costs.

We formalize periodic trajectories, the $h$-step lifted system $Z = \tilde{C} Z +
\mathbb{1}_h \otimes r - \tilde{B} \phi(Z)$, the impossibility of nontrivial periodic solutions of
period $2$, the $4$-dimensional counterexample exhibiting $8$ equilibrium points and an exact
stable periodic orbit of minimal period $8$, the notions of non-critical and separated vectors and
trajectories, and the asymptotic convergence of every non-critical trajectory to either an
equilibrium point or a periodic trajectory.

## Main declarations

* `Papers.arxiv_2501_12156.IsPeriodicTraj`,
  `Papers.arxiv_2501_12156.shiftedTraj_isPeriodicTraj_iff`: periodicity of a discrete-time
  trajectory with period $h$ and its fixed-point characterization $x(h) = x(0)$.
* `Papers.arxiv_2501_12156.LiftedState`, `Papers.arxiv_2501_12156.cyclicPred`,
  `Papers.arxiv_2501_12156.cyclicSucc`, `Papers.arxiv_2501_12156.liftedC`,
  `Papers.arxiv_2501_12156.liftedB`, `Papers.arxiv_2501_12156.IsLiftedPeriodicSolution`,
  `Papers.arxiv_2501_12156.isPeriodicTraj_iff_isLiftedPeriodicSolution`: the $h$-step lifted state
  space, cyclic block operators $\tilde{C}$ and $\tilde{B}$, the lifted periodic equation, and its
  equivalence with $h$-periodicity of `shiftedTraj`.
* `Papers.arxiv_2501_12156.theorem7_no_period_two`,
  `Papers.arxiv_2501_12156.isPeriodicTraj_two_iff_isEquilibriumX`: absence of periodic
  movements of minimal period $2$ in the shifted financial network dynamics.
* `Papers.arxiv_2501_12156.ex2C`, `Papers.arxiv_2501_12156.ex2UbarV`,
  `Papers.arxiv_2501_12156.ex2D`, `Papers.arxiv_2501_12156.ex2p`,
  `Papers.arxiv_2501_12156.ex2β`, `Papers.arxiv_2501_12156.ex2r`: parameters of the $4$-node
  counterexample network.
* `Papers.arxiv_2501_12156.ex2EqPos`, `Papers.arxiv_2501_12156.ex2EqNeg`,
  `Papers.arxiv_2501_12156.ex2EqA1`, `Papers.arxiv_2501_12156.ex2EqA2`,
  `Papers.arxiv_2501_12156.ex2EqB1`, `Papers.arxiv_2501_12156.ex2EqB2`,
  `Papers.arxiv_2501_12156.ex2EqC1`, `Papers.arxiv_2501_12156.ex2EqC2`,
  `Papers.arxiv_2501_12156.ex2_all_eight_equilibria`: the $8$ equilibrium points of the
  counterexample network.
* `Papers.arxiv_2501_12156.ex2CycleVec`, `Papers.arxiv_2501_12156.ex2_cycle_step`,
  `Papers.arxiv_2501_12156.ex2_traj_periodic_eight`: the exact $8$-cycle states $X_P$ and proof
  that the generated trajectory is periodic with minimal period $8$.
* `Papers.arxiv_2501_12156.IsNonCriticalVec`, `Papers.arxiv_2501_12156.IsNonCriticalTraj`,
  `Papers.arxiv_2501_12156.AreSeparatedVecs`, `Papers.arxiv_2501_12156.AreSeparatedTrajs`,
  `Papers.arxiv_2501_12156.not_areSeparatedVecs_of_l1Norm_sub_lt`,
  `Papers.arxiv_2501_12156.nonSeparated_diff_evolves_linearly`: non-critical and separated vectors
  and trajectories, sign preservation within $\ell_1$-balls, and linear evolution of non-separated
  trajectory differences.
* `Papers.arxiv_2501_12156.theorem8_nonCritical_converges_to_equilibrium_or_periodic`: every
  non-critical trajectory of the shifted dynamics converges exponentially to either an equilibrium
  point ($T = 1$) or a periodic trajectory ($T > 1$).

## Source correspondence

* Section V (Periodic Solutions, Eq. (12), lines 874–893):
  `Papers.arxiv_2501_12156.IsPeriodicTraj`,
  `Papers.arxiv_2501_12156.shiftedTraj_isPeriodicTraj_iff`,
  `Papers.arxiv_2501_12156.LiftedState`, `Papers.arxiv_2501_12156.liftedC`,
  `Papers.arxiv_2501_12156.liftedB`, `Papers.arxiv_2501_12156.IsLiftedPeriodicSolution`,
  `Papers.arxiv_2501_12156.isLiftedPeriodicSolution_liftedConst_iff`,
  `Papers.arxiv_2501_12156.isPeriodicTraj_iff_isLiftedPeriodicSolution`,
  `Papers.arxiv_2501_12156.lifted_sub_eq_liftedB_sub`.
* Section V (Theorem 7, lines 898–920):
  `Papers.arxiv_2501_12156.theorem7_no_period_two`,
  `Papers.arxiv_2501_12156.isPeriodicTraj_two_iff_isEquilibriumX`.
* Section V (Example 2, lines 961–1002):
  `Papers.arxiv_2501_12156.ex2C_isCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.ex2_driftVec_eq`,
  `Papers.arxiv_2501_12156.ex2_all_eight_equilibria`,
  `Papers.arxiv_2501_12156.ex2_cycle_step`,
  `Papers.arxiv_2501_12156.ex2_traj_periodic_eight`.
* Section V (Definitions 1–2, lines 1011–1019):
  `Papers.arxiv_2501_12156.IsNonCriticalVec`, `Papers.arxiv_2501_12156.IsNonCriticalTraj`,
  `Papers.arxiv_2501_12156.AreSeparatedVecs`, `Papers.arxiv_2501_12156.AreSeparatedTrajs`,
  `Papers.arxiv_2501_12156.areSeparatedVecs_iff_exists_diff_sign`,
  `Papers.arxiv_2501_12156.not_areSeparatedVecs_of_l1Norm_sub_lt`,
  `Papers.arxiv_2501_12156.nonSeparated_diff_evolves_linearly`.
* Section V (Theorem 8 [unlabelled theorem], lines 1021–1080):
  `Papers.arxiv_2501_12156.theorem8_nonCritical_converges_to_equilibrium_or_periodic`.

## Formalization Notes

* In Example 2 (lines 975 and 980–989), the paper reports $4$-decimal approximations
  $\alpha = 0.1220$, $\gamma = 1.0976$, $\delta = 0.5556$ for the equilibria and
  $(0.6754, 2.0942, 1.3678, 0.4597)$ for the period-$8$ trajectory matrix $X_P$. The exact rational
  solutions to the piecewise-affine fixed-point and period-$8$ cycle equations are
  $\alpha = 5/41$, $\gamma = 45/41$, $\delta = 5/9$, and
  $(a, b, c, d) = (595/881, 1845/881, 1205/881, 405/881)$, which round to the paper's $4$-decimal
  values.
-/

public section

namespace Papers.arxiv_2501_12156

open Matrix BigOperators

/-! ### Section V: Periodic Trajectories and the Lifted System -/

/-- A discrete-time trajectory $x : \mathbb{N} \to \mathbb{R}^n$ is periodic with period $h$ if
$x(t + h) = x(t)$ for all $t \in \mathbb{N}$. -/
def IsPeriodicTraj {n : ℕ} (h : ℕ) (x : ℕ → Fin n → ℝ) : Prop :=
  ∀ t, x (t + h) = x t

@[grind =]
theorem isPeriodicTraj_iff {n : ℕ} (h : ℕ) (x : ℕ → Fin n → ℝ) :
    IsPeriodicTraj h x ↔ ∀ t, x (t + h) = x t := by rfl

theorem IsPeriodicTraj.add_mul {n h : ℕ} {x : ℕ → Fin n → ℝ}
    (hx : IsPeriodicTraj h x) (t m : ℕ) : x (t + m * h) = x t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : t + (m + 1) * h = (t + m * h) + h := by ring
    rw [hstep, hx (t + m * h), ih]

theorem IsPeriodicTraj.mod_eq {n h : ℕ} {x : ℕ → Fin n → ℝ}
    (hx : IsPeriodicTraj h x) (t : ℕ) : x t = x (t % h) := by
  have hdiv : t = t % h + (t / h) * h := by
    have h := Nat.mod_add_div t h
    linarith
  conv_lhs => rw [hdiv]
  exact hx.add_mul (t % h) (t / h)

/-- Time-shift semigroup property of `shiftedTraj`: evolving for $t + s$ steps from $x_0$ coincides
with evolving for $t$ steps from `shiftedTraj C r β x₀ s`. -/
theorem shiftedTraj_add {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x₀ : Fin n → ℝ) (t s : ℕ) :
    shiftedTraj C r β x₀ (t + s) = shiftedTraj C r β (shiftedTraj C r β x₀ s) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_add, shiftedTraj_succ, shiftedTraj_succ, ih]

/-- A trajectory of the shifted state dynamics is periodic with period $h$ if and only if
$x(h) = x(0)$. -/
theorem shiftedTraj_isPeriodicTraj_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x₀ : Fin n → ℝ) (h : ℕ) :
    IsPeriodicTraj h (shiftedTraj C r β x₀) ↔ shiftedTraj C r β x₀ h = x₀ := by
  constructor
  · intro hp
    simpa using hp 0
  · intro hh t
    rw [shiftedTraj_add, hh]

/-- Period-$1$ trajectories of the shifted dynamics correspond exactly to equilibrium points. -/
theorem shiftedTraj_isPeriodicTraj_one_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x₀ : Fin n → ℝ) :
    IsPeriodicTraj 1 (shiftedTraj C r β x₀) ↔ IsEquilibriumX C r β x₀ := by
  rw [shiftedTraj_isPeriodicTraj_iff, shiftedTraj_succ, shiftedTraj_zero, isEquilibriumX_iff]

/-- An equity trajectory $V(t)$ is periodic with period $h$ if and only if the shifted trajectory
$x(t) = V(t) - \underline{V}$ is periodic with period $h$. -/
theorem equityTraj_isPeriodicTraj_iff_shiftedTraj {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V₀ : Fin n → ℝ) (h : ℕ) :
    IsPeriodicTraj h (equityTraj C D p β ubarV V₀) ↔
      IsPeriodicTraj h (shiftedTraj C (driftVec C D p ubarV) β (V₀ - ubarV)) := by
  simp only [isPeriodicTraj_iff]
  refine forall_congr' fun t ↦ ?_
  rw [← equityTraj_sub_ubarV, ← equityTraj_sub_ubarV, sub_left_inj]

/-- The lifted $h$-step state $Z = (X_0, X_1, \dots, X_{h-1}) \in (\mathbb{R}^n)^h$. -/
abbrev LiftedState (h n : ℕ) : Type := Fin h → Fin n → ℝ

/-- Cyclic predecessor index $(i + h - 1) \bmod h$ in `Fin h`. -/
def cyclicPred {h : ℕ} (i : Fin h) : Fin h :=
  ⟨(i.val + h - 1) % h, Nat.mod_lt _ i.pos⟩

/-- Cyclic successor index $(i + 1) \bmod h$ in `Fin h`. -/
def cyclicSucc {h : ℕ} (i : Fin h) : Fin h :=
  ⟨(i.val + 1) % h, Nat.mod_lt _ i.pos⟩

@[simp]
theorem cyclicPred_zero {h : ℕ} (hh : 0 < h) :
    cyclicPred (⟨0, hh⟩ : Fin h) = ⟨h - 1, Nat.sub_lt hh zero_lt_one⟩ := by
  ext
  simp only [cyclicPred, zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt hh zero_lt_one)

theorem cyclicPred_of_pos {h : ℕ} (i : Fin h) (hi : 0 < i.val) :
    cyclicPred i = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  ext
  simp only [cyclicPred]
  have hrew : i.val + h - 1 = (i.val - 1) + 1 * h := by omega
  rw [hrew, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)

@[simp]
theorem cyclicPred_cyclicSucc {h : ℕ} (i : Fin h) : cyclicPred (cyclicSucc i) = i := by
  ext
  simp only [cyclicPred, cyclicSucc]
  by_cases hi : i.val + 1 < h
  · rw [Nat.mod_eq_of_lt hi]
    have hrew : i.val + 1 + h - 1 = i.val + 1 * h := by omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = h := by omega
    rw [heq, Nat.mod_self, zero_add]
    have hlt : h - 1 < h := Nat.sub_lt i.pos zero_lt_one
    rw [Nat.mod_eq_of_lt hlt]
    omega

@[simp]
theorem cyclicSucc_cyclicPred {h : ℕ} (i : Fin h) : cyclicSucc (cyclicPred i) = i := by
  by_cases hi : 0 < i.val
  · rw [cyclicPred_of_pos i hi]
    ext
    simp only [cyclicSucc]
    have hrew : i.val - 1 + 1 = i.val := by omega
    rw [hrew, Nat.mod_eq_of_lt i.isLt]
  · have hh : 0 < h := i.pos
    have hz : i = ⟨0, hh⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
    rw [hz, cyclicPred_zero hh]
    ext
    simp only [cyclicSucc]
    have hrew : h - 1 + 1 = h := Nat.sub_add_cancel hh
    rw [hrew, Nat.mod_self]

/-- The lifted cyclic cross-holding operator $\tilde{C} Z$, whose $i$-th block component is
$C Z_{(i - 1) \bmod h}$. -/
def liftedC {h n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (Z : LiftedState h n) : LiftedState h n :=
  fun i ↦ C *ᵥ Z (cyclicPred i)

theorem liftedC_def {h n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (Z : LiftedState h n) :
    liftedC C Z = fun i ↦ C *ᵥ Z (cyclicPred i) := by rfl

@[simp, grind =]
theorem liftedC_apply {h n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (Z : LiftedState h n) (i : Fin h) :
    liftedC C Z i = C *ᵥ Z (cyclicPred i) := by rfl

/-- The lifted cyclic failure operator $\tilde{B} \phi(Z)$, whose $i$-th block component is
$B \phi(Z_{(i - 1) \bmod h})$. -/
noncomputable def liftedB {h n : ℕ} (β : Fin n → ℝ) (Z : LiftedState h n) : LiftedState h n :=
  fun i ↦ failureMatrix β *ᵥ phi (Z (cyclicPred i))

theorem liftedB_def {h n : ℕ} (β : Fin n → ℝ) (Z : LiftedState h n) :
    liftedB β Z = fun i ↦ failureMatrix β *ᵥ phi (Z (cyclicPred i)) := by rfl

@[simp, grind =]
theorem liftedB_apply {h n : ℕ} (β : Fin n → ℝ) (Z : LiftedState h n) (i : Fin h) :
    liftedB β Z i = failureMatrix β *ᵥ phi (Z (cyclicPred i)) := by rfl

/-- The constant lifted state $\bar{Z} = \mathbb{1}_h \otimes x$ repeating $x \in \mathbb{R}^n$ in
each of the $h$ block components. -/
def liftedConst {h n : ℕ} (x : Fin n → ℝ) : LiftedState h n :=
  fun _ ↦ x

@[simp, grind =]
theorem liftedConst_apply {h n : ℕ} (x : Fin n → ℝ) (i : Fin h) :
    liftedConst x i = x := by rfl

/-- A lifted state $Z \in (\mathbb{R}^n)^h$ satisfies the lifted periodic equation
$Z = \tilde{C} Z + \mathbb{1}_h \otimes r - \tilde{B} \phi(Z)$ if each block component satisfies
$Z_i = C Z_{(i - 1) \bmod h} + r - B \phi(Z_{(i - 1) \bmod h})$. -/
def IsLiftedPeriodicSolution {h n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (Z : LiftedState h n) : Prop :=
  ∀ i : Fin h, Z i = liftedC C Z i + r - liftedB β Z i

@[grind =]
theorem isLiftedPeriodicSolution_iff {h n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (Z : LiftedState h n) :
    IsLiftedPeriodicSolution C r β Z ↔
      ∀ i : Fin h, Z i = liftedC C Z i + r - liftedB β Z i := by rfl

theorem isLiftedPeriodicSolution_iff_shiftedStep {h n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (Z : LiftedState h n) :
    IsLiftedPeriodicSolution C r β Z ↔
      ∀ i : Fin h, Z i = shiftedStep C r β (Z (cyclicPred i)) := by
  simp only [isLiftedPeriodicSolution_iff, liftedC_apply, liftedB_apply, shiftedStep_def]

/-- A constant lifted vector $\bar{Z} = \mathbb{1}_h \otimes x$ (for $h \ge 1$) is a solution of the
lifted system if and only if $x$ is an equilibrium point of the shifted state dynamics. -/
theorem isLiftedPeriodicSolution_liftedConst_iff {h n : ℕ} (hh : 1 ≤ h)
    (C : Matrix (Fin n) (Fin n) ℝ) (r β x : Fin n → ℝ) :
    IsLiftedPeriodicSolution C r β (liftedConst (h := h) x) ↔ IsEquilibriumX C r β x := by
  rw [isLiftedPeriodicSolution_iff_shiftedStep, isEquilibriumX_iff]
  constructor
  · intro hZ
    simpa using (hZ ⟨0, hh⟩).symm
  · intro hx i
    simpa using hx.symm

/-- For $h \ge 1$, the trajectory `shiftedTraj C r β x₀` is periodic with period $h$ if and only if
its $h$-step window $Z_i = x(i)$ ($i \in \{0, \dots, h - 1\}$) is a solution of the lifted periodic
system $Z = \tilde{C} Z + \mathbb{1}_h \otimes r - \tilde{B} \phi(Z)$. -/
theorem isPeriodicTraj_iff_isLiftedPeriodicSolution {h n : ℕ} (hh : 1 ≤ h)
    (C : Matrix (Fin n) (Fin n) ℝ) (r β x₀ : Fin n → ℝ) :
    IsPeriodicTraj h (shiftedTraj C r β x₀) ↔
      IsLiftedPeriodicSolution C r β (fun i : Fin h ↦ shiftedTraj C r β x₀ i.val) := by
  rw [shiftedTraj_isPeriodicTraj_iff, isLiftedPeriodicSolution_iff_shiftedStep]
  constructor
  · intro hper i
    by_cases hi : 0 < i.val
    · rw [cyclicPred_of_pos i hi]
      dsimp
      have hval : i.val = (i.val - 1) + 1 := by omega
      conv_lhs => rw [hval, shiftedTraj_succ]
    · have hz : i = ⟨0, hh⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
      rw [hz, cyclicPred_zero hh]
      dsimp
      have hval : h = (h - 1) + 1 := by omega
      rw [← shiftedTraj_succ, ← hval, hper, shiftedTraj_zero]
  · intro hZ
    have h0 := hZ ⟨0, hh⟩
    rw [cyclicPred_zero hh] at h0
    dsimp at h0
    rw [shiftedTraj_zero] at h0
    have hval : h = (h - 1) + 1 := by omega
    rw [hval, shiftedTraj_succ]
    exact h0.symm

/-- If $Z$ and $\bar{Z}$ are both solutions of the lifted periodic equation
$Z = \tilde{C} Z + \mathbb{1}_h \otimes r - \tilde{B} \phi(Z)$, their difference satisfies
$(I - \tilde{C})(Z - \bar{Z}) = \tilde{B}(\phi(\bar{Z}) - \phi(Z))$ blockwise. -/
theorem lifted_sub_eq_liftedB_sub {h n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) {Z Zbar : LiftedState h n}
    (hZ : IsLiftedPeriodicSolution C r β Z) (hZbar : IsLiftedPeriodicSolution C r β Zbar)
    (i : Fin h) :
    (Z i - Zbar i) - liftedC C (fun j ↦ Z j - Zbar j) i =
      liftedB β Zbar i - liftedB β Z i := by
  have h1 := hZ i
  have h2 := hZbar i
  rw [liftedC_apply, mulVec_sub]
  ext k
  have hk1 := congr_fun h1 k
  have hk2 := congr_fun h2 k
  simp only [Pi.sub_apply, Pi.add_apply, liftedC_apply] at hk1 hk2 ⊢
  linarith

/-! ### Nonexistence of Period-2 Solutions -/

private lemma abs_le_abs_sub_mul_phi_sub {n : ℕ} {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (x y : Fin n → ℝ) (i : Fin n) :
    |x i - y i| ≤ |(x i - y i) - β i * (phi x i - phi y i)| := by
  have hβi : 0 ≤ β i := hβ i
  rw [phi_apply, phi_apply]
  split_ifs with hx hy
  · simp
  · have hxy : x i - y i < 0 := by linarith
    have hterm : (x i - y i) - β i * (1 - 0) < 0 := by linarith
    rw [abs_of_neg hxy, abs_of_neg hterm]
    linarith
  · have hxy : 0 ≤ x i - y i := by linarith
    have hterm : 0 ≤ (x i - y i) - β i * (0 - 1) := by linarith
    rw [abs_of_nonneg hxy, abs_of_nonneg hterm]
    linarith
  · simp

/-- The shifted financial network dynamics does not admit periodic solutions of minimal period $2$:
if $C$ is a cross-holding matrix, $\beta \ge 0$, and $x(2) = x(0)$, then $x(1) = x(0)$ (so $x(0)$ is
an equilibrium point). -/
theorem theorem7_no_period_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    {x₀ : Fin n → ℝ} (h2 : shiftedTraj C r β x₀ 2 = x₀) :
    shiftedTraj C r β x₀ 1 = x₀ := by
  let x₁ := shiftedTraj C r β x₀ 1
  have hx₁ : x₁ = shiftedStep C r β x₀ := by
    dsimp [x₁]
    rw [shiftedTraj_succ, shiftedTraj_zero]
  have hx₀ : x₀ = shiftedStep C r β x₁ := by
    rw [← h2, shiftedTraj_succ]
  let ξ : Fin n → ℝ := x₀ - x₁
  let ζ : Fin n → ℝ := phi x₀ - phi x₁
  have hξ_eq : ∀ i, ξ i - β i * ζ i = -(C *ᵥ ξ) i := fun i ↦ by
    have h0i := congr_fun hx₀ i
    have h1i := congr_fun hx₁ i
    rw [shiftedStep_apply] at h0i h1i
    have hmul : (C *ᵥ x₀) i - (C *ᵥ x₁) i = (C *ᵥ ξ) i := by
      rw [← Pi.sub_apply, ← mulVec_sub]
    dsimp [ξ, ζ]
    linarith
  have habs_le : ∀ i, |ξ i| ≤ |(C *ᵥ ξ) i| := fun i ↦ by
    calc
      |ξ i| ≤ |ξ i - β i * ζ i| := abs_le_abs_sub_mul_phi_sub hβ x₀ x₁ i
      _ = |-(C *ᵥ ξ) i| := by rw [hξ_eq i]
      _ = |(C *ᵥ ξ) i| := abs_neg _
  have hnorm_le : l1Norm ξ ≤ l1Norm (C *ᵥ ξ) := by
    rw [l1Norm_def, l1Norm_def]
    exact Finset.sum_le_sum fun i _ ↦ habs_le i
  have hξ_zero : ξ = 0 := by
    by_contra hne
    exact not_lt_of_ge hnorm_le (l1Norm_mulVec_lt hC hne)
  exact (sub_eq_zero.mp hξ_zero).symm

/-- For a cross-holding matrix $C$ and $\beta \ge 0$, a trajectory of the shifted dynamics is
periodic with period $2$ if and only if its initial state is an equilibrium point. -/
theorem isPeriodicTraj_two_iff_isEquilibriumX {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (x₀ : Fin n → ℝ) :
    IsPeriodicTraj 2 (shiftedTraj C r β x₀) ↔ IsEquilibriumX C r β x₀ := by
  rw [shiftedTraj_isPeriodicTraj_iff, isEquilibriumX_iff]
  constructor
  · intro h2
    have h1 := theorem7_no_period_two hC r hβ h2
    rwa [shiftedTraj_succ, shiftedTraj_zero] at h1
  · intro heq
    rw [shiftedTraj_succ, shiftedTraj_succ, shiftedTraj_zero, heq, heq]

/-! ### Counterexample with 8 Equilibria and a Stable Period-8 Trajectory -/

/-- The $4 \times 4$ cyclic cross-holding matrix $C$ of the period-$8$ counterexample network, with
off-diagonal cyclic weights $4/5 = 0.8$. -/
noncomputable def ex2C : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, (4 / 5 : ℝ)],
              ![(4 / 5 : ℝ), 0, 0, 0],
              ![0, (4 / 5 : ℝ), 0, 0],
              ![0, 0, (4 / 5 : ℝ), 0]]

/-- The threshold vector $\underline{V} = 7.5 \mathbb{1}_4$ of the counterexample network. -/
noncomputable def ex2UbarV : Fin 4 → ℝ := (15 / 2 : ℝ) • oneVec 4

/-- The input matrix $D = 0.5 I_4$ of the counterexample network. -/
noncomputable def ex2D : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • 1

/-- The external return vector $p = 5 \mathbb{1}_4$ of the counterexample network. -/
def ex2p : Fin 4 → ℝ := 5 • oneVec 4

/-- The failure penalty vector $\beta = 2 \mathbb{1}_4$ (so $B = 2 I_4$) of the counterexample
network. -/
def ex2β : Fin 4 → ℝ := 2 • oneVec 4

/-- The shifted drift vector $r = \mathbb{1}_4$ of the counterexample network. -/
def ex2r : Fin 4 → ℝ := oneVec 4

/-- The matrix `ex2C` is a valid cross-holding matrix. -/
theorem ex2C_isCrossHoldingMatrix : IsCrossHoldingMatrix ex2C := by
  rw [isCrossHoldingMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ex2C]
  · fin_cases i <;> norm_num [ex2C]
  · fin_cases j <;> simp [Fin.sum_univ_four, ex2C] <;> norm_num

/-- The drift vector $(C - I_4)\underline{V} + D p$ of the counterexample network equals
$\mathbb{1}_4$. -/
theorem ex2_driftVec_eq : driftVec ex2C ex2D ex2p ex2UbarV = oneVec 4 := by
  ext i
  fin_cases i <;>
    simp [driftVec_apply, ex2C, ex2D, ex2p, ex2UbarV, mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- The counterexample parameters satisfy the positivity condition $D p - \beta \ge 0$. -/
theorem ex2_positivity_cond : 0 ≤ ex2D *ᵥ ex2p - ex2β := by
  intro i
  fin_cases i <;>
    simp [ex2D, ex2p, ex2β, mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- Exact rational parameter $\alpha = 5/41 \approx 0.1220$ for the mixed-orthant equilibria of the
counterexample network. -/
noncomputable def ex2Alpha : ℝ := 5 / 41

/-- Exact rational parameter $\gamma = 45/41 \approx 1.0976$ for the mixed-orthant equilibria of the
counterexample network. -/
noncomputable def ex2Gamma : ℝ := 45 / 41

/-- Exact rational parameter $\delta = 5/9 \approx 0.5556$ for the alternating-orthant equilibria of
the counterexample network. -/
noncomputable def ex2Delta : ℝ := 5 / 9

/-- The positive-orthant equilibrium $\bar{x}^{[0]} = 5 \mathbb{1}_4$. -/
def ex2EqPos : Fin 4 → ℝ := 5 • oneVec 4

/-- The negative-orthant equilibrium $\bar{x}^{[15]} = -5 \mathbb{1}_4$. -/
def ex2EqNeg : Fin 4 → ℝ := (-5 : ℝ) • oneVec 4

/-- The equilibrium $[\alpha, \gamma, -\alpha, -\gamma]^\top$. -/
noncomputable def ex2EqA1 : Fin 4 → ℝ := ![ex2Alpha, ex2Gamma, -ex2Alpha, -ex2Gamma]

/-- The equilibrium $[-\alpha, -\gamma, \alpha, \gamma]^\top$. -/
noncomputable def ex2EqA2 : Fin 4 → ℝ := -ex2EqA1

/-- The equilibrium $[\delta, -\delta, \delta, -\delta]^\top$. -/
noncomputable def ex2EqB1 : Fin 4 → ℝ := ![ex2Delta, -ex2Delta, ex2Delta, -ex2Delta]

/-- The equilibrium $[-\delta, \delta, -\delta, \delta]^\top$. -/
noncomputable def ex2EqB2 : Fin 4 → ℝ := -ex2EqB1

/-- The equilibrium $[\gamma, -\alpha, -\gamma, \alpha]^\top$. -/
noncomputable def ex2EqC1 : Fin 4 → ℝ := ![ex2Gamma, -ex2Alpha, -ex2Gamma, ex2Alpha]

/-- The equilibrium $[-\gamma, \alpha, \gamma, -\alpha]^\top$. -/
noncomputable def ex2EqC2 : Fin 4 → ℝ := -ex2EqC1

theorem ex2EqPos_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqPos := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqPos, mulVec, dotProduct,
      Fin.sum_univ_four] <;>
    norm_num

theorem ex2EqNeg_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqNeg := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqNeg, mulVec, dotProduct,
      Fin.sum_univ_four] <;>
    norm_num

theorem ex2EqA1_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqA1 := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqA1, ex2Alpha, ex2Gamma, mulVec,
      dotProduct, Fin.sum_univ_four] <;>
    norm_num

theorem ex2EqA2_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqA2 := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqA2, ex2EqA1, ex2Alpha, ex2Gamma,
      mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

theorem ex2EqB1_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqB1 := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqB1, ex2Delta, mulVec, dotProduct,
      Fin.sum_univ_four] <;>
    norm_num

theorem ex2EqB2_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqB2 := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqB2, ex2EqB1, ex2Delta, mulVec,
      dotProduct, Fin.sum_univ_four] <;>
    norm_num

theorem ex2EqC1_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqC1 := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqC1, ex2Alpha, ex2Gamma, mulVec,
      dotProduct, Fin.sum_univ_four] <;>
    norm_num

theorem ex2EqC2_isEquilibriumX : IsEquilibriumX ex2C ex2r ex2β ex2EqC2 := by
  rw [isEquilibriumX_iff]
  ext i
  fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2EqC2, ex2EqC1, ex2Alpha, ex2Gamma,
      mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- All $8$ candidate equilibrium vectors of the counterexample network are genuine equilibrium
points of `shiftedStep ex2C ex2r ex2β`. -/
theorem ex2_all_eight_equilibria :
    IsEquilibriumX ex2C ex2r ex2β ex2EqPos ∧
    IsEquilibriumX ex2C ex2r ex2β ex2EqNeg ∧
    IsEquilibriumX ex2C ex2r ex2β ex2EqA1 ∧
    IsEquilibriumX ex2C ex2r ex2β ex2EqA2 ∧
    IsEquilibriumX ex2C ex2r ex2β ex2EqB1 ∧
    IsEquilibriumX ex2C ex2r ex2β ex2EqB2 ∧
    IsEquilibriumX ex2C ex2r ex2β ex2EqC1 ∧
    IsEquilibriumX ex2C ex2r ex2β ex2EqC2 :=
  ⟨ex2EqPos_isEquilibriumX, ex2EqNeg_isEquilibriumX, ex2EqA1_isEquilibriumX,
    ex2EqA2_isEquilibriumX, ex2EqB1_isEquilibriumX, ex2EqB2_isEquilibriumX,
    ex2EqC1_isEquilibriumX, ex2EqC2_isEquilibriumX⟩

/-- Exact rational coordinate $a = 595/881 \approx 0.6754$ of the period-$8$ trajectory $X_P$. -/
noncomputable def ex2a : ℝ := 595 / 881

/-- Exact rational coordinate $b = 1845/881 \approx 2.0942$ of the period-$8$ trajectory $X_P$. -/
noncomputable def ex2b : ℝ := 1845 / 881

/-- Exact rational coordinate $c = 1205/881 \approx 1.3678$ of the period-$8$ trajectory $X_P$. -/
noncomputable def ex2c : ℝ := 1205 / 881

/-- Exact rational coordinate $d = 405/881 \approx 0.4597$ of the period-$8$ trajectory $X_P$. -/
noncomputable def ex2d : ℝ := 405 / 881

/-- The $8$ states $x(0), \dots, x(7)$ forming the rows of the period-$8$ orbit matrix $X_P$. -/
noncomputable def ex2CycleVec : Fin 8 → Fin 4 → ℝ
  | 0 => ![ex2a, -ex2c, -ex2a, ex2c]
  | 1 => ![ex2b, -ex2d, -ex2b, ex2d]
  | 2 => ![ex2c, ex2a, -ex2c, -ex2a]
  | 3 => ![ex2d, ex2b, -ex2d, -ex2b]
  | 4 => ![-ex2a, ex2c, ex2a, -ex2c]
  | 5 => ![-ex2b, ex2d, ex2b, -ex2d]
  | 6 => ![-ex2c, -ex2a, ex2c, ex2a]
  | 7 => ![-ex2d, -ex2b, ex2d, ex2b]

/-- Each row $k \in \{0, \dots, 7\}$ of $X_P$ maps under `shiftedStep ex2C ex2r ex2β` to row
$(k + 1) \bmod 8$. -/
theorem ex2_cycle_step (k : Fin 8) :
    shiftedStep ex2C ex2r ex2β (ex2CycleVec k) =
      ex2CycleVec ⟨(k.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases k <;>
    ext i <;>
    fin_cases i <;>
    simp [shiftedStep_apply, phi_apply, ex2C, ex2r, ex2β, ex2CycleVec, ex2a, ex2b, ex2c, ex2d,
      mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- Along the trajectory starting from `ex2CycleVec 0`, the state at time $t$ is
`ex2CycleVec (t mod 8)`. -/
theorem ex2_shiftedTraj_eq_cycleVec (t : ℕ) :
    shiftedTraj ex2C ex2r ex2β (ex2CycleVec 0) t =
      ex2CycleVec ⟨t % 8, Nat.mod_lt _ (by decide)⟩ := by
  induction t with
  | zero => rw [shiftedTraj_zero]; rfl
  | succ t ih =>
    rw [shiftedTraj_succ, ih, ex2_cycle_step]
    congr 1
    ext
    simp [Nat.add_mod]

private lemma ex2CycleVec_ne_zero (k : Fin 8) (hk : k ≠ 0) :
    ex2CycleVec k ≠ ex2CycleVec 0 := by
  intro heq
  have h0 := congr_fun heq 0
  fin_cases k
  · exact hk rfl
  all_goals
    norm_num [ex2CycleVec, ex2a, ex2b, ex2c, ex2d] at h0

/-- The trajectory starting from `ex2CycleVec 0` is periodic with minimal period $8$. -/
theorem ex2_traj_periodic_eight :
    (∀ t, shiftedTraj ex2C ex2r ex2β (ex2CycleVec 0) t =
      ex2CycleVec ⟨t % 8, Nat.mod_lt _ (by decide)⟩) ∧
    IsPeriodicTraj 8 (shiftedTraj ex2C ex2r ex2β (ex2CycleVec 0)) ∧
    (∀ h, 0 < h → h < 8 →
      shiftedTraj ex2C ex2r ex2β (ex2CycleVec 0) h ≠ ex2CycleVec 0) := by
  refine ⟨ex2_shiftedTraj_eq_cycleVec, ?_, ?_⟩
  · rw [shiftedTraj_isPeriodicTraj_iff, ex2_shiftedTraj_eq_cycleVec]
    rfl
  · intro h hh0 hh8 heq
    rw [ex2_shiftedTraj_eq_cycleVec] at heq
    have hfin : (⟨h % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨h, hh8⟩ := by
      ext; exact Nat.mod_eq_of_lt hh8
    rw [hfin] at heq
    have hk0 : (⟨h, hh8⟩ : Fin 8) ≠ 0 := by
      intro hk
      exact hh0.ne' (congr_arg Fin.val hk)
    exact ex2CycleVec_ne_zero ⟨h, hh8⟩ hk0 heq

/-! ### Non-Critical and Separated Vectors and Trajectories -/

/-- A vector $x \in \mathbb{R}^n$ is non-critical with threshold $\rho$ if $|x_k| \ge \rho$ for all
components $k$. -/
def IsNonCriticalVec {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k, ρ ≤ |x k|

@[grind =]
theorem isNonCriticalVec_iff {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) :
    IsNonCriticalVec ρ x ↔ ∀ k, ρ ≤ |x k| := by rfl

theorem IsNonCriticalVec.ne_zero {n : ℕ} {ρ : ℝ} {x : Fin n → ℝ}
    (hρ : 0 < ρ) (hx : IsNonCriticalVec ρ x) (k : Fin n) : x k ≠ 0 := by
  intro h0
  have hle := hx k
  rw [h0, abs_zero] at hle
  linarith

/-- A trajectory $x : \mathbb{N} \to \mathbb{R}^n$ is non-critical if there exists $\rho > 0$ such
that $|x_k(t)| \ge \rho$ for all $t \in \mathbb{N}$ and all components $k$. -/
def IsNonCriticalTraj {n : ℕ} (x : ℕ → Fin n → ℝ) : Prop :=
  ∃ ρ > 0, ∀ t, IsNonCriticalVec ρ (x t)

@[grind =]
theorem isNonCriticalTraj_iff {n : ℕ} (x : ℕ → Fin n → ℝ) :
    IsNonCriticalTraj x ↔ ∃ ρ > 0, ∀ t, IsNonCriticalVec ρ (x t) := by rfl

/-- Two vectors $x, x' \in \mathbb{R}^n$ are separated if they have different failure indicators
$\phi(x) \ne \phi(x')$, i.e., at least one component has different sign relative to the threshold
$0$. -/
def AreSeparatedVecs {n : ℕ} (x x' : Fin n → ℝ) : Prop :=
  phi x ≠ phi x'

@[grind =]
theorem areSeparatedVecs_iff {n : ℕ} (x x' : Fin n → ℝ) :
    AreSeparatedVecs x x' ↔ phi x ≠ phi x' := by rfl

@[simp]
theorem not_areSeparatedVecs_iff {n : ℕ} (x x' : Fin n → ℝ) :
    ¬ AreSeparatedVecs x x' ↔ phi x = phi x' := not_ne_iff

/-- Two vectors $x, x' \in \mathbb{R}^n$ are separated if and only if there exists a coordinate $k$
where one is strictly negative and the other is nonnegative. -/
theorem areSeparatedVecs_iff_exists_diff_sign {n : ℕ} (x x' : Fin n → ℝ) :
    AreSeparatedVecs x x' ↔ ∃ k, (x k < 0 ∧ 0 ≤ x' k) ∨ (0 ≤ x k ∧ x' k < 0) := by
  rw [areSeparatedVecs_iff, ne_eq, funext_iff, not_forall]
  refine exists_congr fun k ↦ ?_
  rw [phi_apply, phi_apply]
  by_cases hx : x k < 0 <;> by_cases hx' : x' k < 0
  · simp [hx, hx', not_le.mpr hx']
  · simp [hx, hx', not_lt.mp hx']
  · simp [hx, hx', not_lt.mp hx]
  · simp [hx, hx', not_lt.mp hx, not_lt.mp hx']

/-- Two trajectories $x, x' : \mathbb{N} \to \mathbb{R}^n$ are separated if there exists a time $t$
at which $x(t)$ and $x'(t)$ are separated. -/
def AreSeparatedTrajs {n : ℕ} (x x' : ℕ → Fin n → ℝ) : Prop :=
  ∃ t, AreSeparatedVecs (x t) (x' t)

@[grind =]
theorem areSeparatedTrajs_iff {n : ℕ} (x x' : ℕ → Fin n → ℝ) :
    AreSeparatedTrajs x x' ↔ ∃ t, AreSeparatedVecs (x t) (x' t) := by rfl

@[simp]
theorem not_areSeparatedTrajs_iff {n : ℕ} (x x' : ℕ → Fin n → ℝ) :
    ¬ AreSeparatedTrajs x x' ↔ ∀ t, phi (x t) = phi (x' t) := by
  simp [AreSeparatedTrajs, AreSeparatedVecs]

/-- If $x$ is non-critical with threshold $\rho$ and $\|x' - x\|_1 < \rho$, then $x$ and $x'$ are
non-separated ($\phi(x) = \phi(x')$). -/
theorem not_areSeparatedVecs_of_l1Norm_sub_lt {n : ℕ} {ρ : ℝ} {x x' : Fin n → ℝ}
    (hx : IsNonCriticalVec ρ x) (hlt : l1Norm (x' - x) < ρ) :
    ¬ AreSeparatedVecs x x' := by
  rw [not_areSeparatedVecs_iff]
  ext k
  have hk_nc : ρ ≤ |x k| := hx k
  have hk_diff : |x' k - x k| < ρ :=
    lt_of_le_of_lt (abs_apply_le_l1Norm (x' - x) k) hlt
  rw [phi_apply, phi_apply]
  by_cases hxk : x k < 0
  · have habs : |x k| = -x k := abs_of_neg hxk
    have hle : x' k - x k ≤ |x' k - x k| := le_abs_self _
    have hx'k : x' k < 0 := by linarith
    split_ifs; rfl
  · have hxk_nonneg : 0 ≤ x k := not_lt.mp hxk
    have habs : |x k| = x k := abs_of_nonneg hxk_nonneg
    have hle : x k - x' k ≤ |x' k - x k| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hx'k : ¬ x' k < 0 := by linarith
    split_ifs; rfl

/-- If both $x$ and $x'$ are non-critical with threshold $\rho$ and $\|x - x'\|_1 < 2\rho$, then $x$
and $x'$ are non-separated ($\phi(x) = \phi(x')$). -/
theorem not_areSeparatedVecs_of_l1Norm_sub_lt_two_mul {n : ℕ} {ρ : ℝ} {x x' : Fin n → ℝ}
    (hx : IsNonCriticalVec ρ x) (hx' : IsNonCriticalVec ρ x')
    (hlt : l1Norm (x - x') < 2 * ρ) :
    ¬ AreSeparatedVecs x x' := by
  intro hsep
  rcases (areSeparatedVecs_iff_exists_diff_sign x x').mp hsep with ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hxk : |x k| = -x k := abs_of_neg h1
    have hx'k : |x' k| = x' k := abs_of_nonneg h2
    have hdiff : 2 * ρ ≤ |x k - x' k| := by
      have hnc1 := hx k
      have hnc2 := hx' k
      rw [abs_of_neg (by linarith : x k - x' k < 0)]
      linarith
    have hle := abs_apply_le_l1Norm (x - x') k
    rw [Pi.sub_apply] at hle
    linarith
  · have hxk : |x k| = x k := abs_of_nonneg h1
    have hx'k : |x' k| = -x' k := abs_of_neg h2
    have hdiff : 2 * ρ ≤ |x k - x' k| := by
      have hnc1 := hx k
      have hnc2 := hx' k
      rw [abs_of_pos (by linarith : 0 < x k - x' k)]
      linarith
    have hle := abs_apply_le_l1Norm (x - x') k
    rw [Pi.sub_apply] at hle
    linarith

/-- Whenever two states $x, x'$ are non-separated ($\phi(x) = \phi(x')$), their one-step difference
evolves linearly under $C$: `shiftedStep C r β x - shiftedStep C r β x' = C *ᵥ (x - x')`. -/
theorem shiftedStep_sub_of_phi_eq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) {x x' : Fin n → ℝ} (hphi : phi x = phi x') :
    shiftedStep C r β x - shiftedStep C r β x' = C *ᵥ (x - x') := by
  rw [shiftedStep_def, shiftedStep_def, hphi, mulVec_sub]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- If two trajectories of the shifted dynamics are non-separated, their difference
$z(t) = x(t) - x'(t)$ evolves as $z(t) = C^t (x(0) - x'(0))$ and contracts exponentially in the
$\ell_1$ norm. -/
theorem nonSeparated_diff_evolves_linearly {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (r β x₀ x₀' : Fin n → ℝ)
    (hsep : ¬ AreSeparatedTrajs (shiftedTraj C r β x₀) (shiftedTraj C r β x₀')) :
    (∀ t, shiftedTraj C r β x₀ t - shiftedTraj C r β x₀' t = (C ^ t) *ᵥ (x₀ - x₀')) ∧
    (∀ t, l1Norm (shiftedTraj C r β x₀ t - shiftedTraj C r β x₀' t) ≤
      contractionRate C ^ t * l1Norm (x₀ - x₀')) := by
  rw [not_areSeparatedTrajs_iff] at hsep
  have hlin : ∀ t, shiftedTraj C r β x₀ t - shiftedTraj C r β x₀' t = (C ^ t) *ᵥ (x₀ - x₀') := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [shiftedTraj_succ, shiftedTraj_succ, shiftedStep_sub_of_phi_eq C r β (hsep t),
        ih, pow_succ', ← mulVec_mulVec]
  refine ⟨hlin, fun t ↦ ?_⟩
  rw [hlin t]
  exact l1Norm_pow_mulVec_le hC (x₀ - x₀') t

/-! ### Convergence of Non-Critical Trajectories to Equilibria or Periodic Orbits -/

private lemma l1Norm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    l1Norm (x - y) ≤ l1Norm x + l1Norm y := by
  rw [sub_eq_add_neg, ← l1Norm_neg y]
  exact l1Norm_add_le x (-y)

private lemma l1Norm_failureMatrix_mulVec_phi_le {n : ℕ} {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (x : Fin n → ℝ) :
    l1Norm (failureMatrix β *ᵥ phi x) ≤ l1Norm β := by
  rw [l1Norm_def, l1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [failureMatrix_mulVec_apply, abs_mul, abs_of_nonneg (phi_apply_nonneg x i),
    abs_of_nonneg (hβ i)]
  exact le_trans (mul_le_mul_of_nonneg_left (phi_apply_le_one x i) (hβ i)) (mul_one (β i)).le

/-- Every trajectory of the shifted dynamics with a cross-holding matrix $C$ and $\beta \ge 0$ is
uniformly bounded in the $\ell_1$ norm. -/
theorem shiftedTraj_l1Norm_bounded {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (x₀ : Fin n → ℝ) :
    ∃ B > 0, ∀ t, l1Norm (shiftedTraj C r β x₀ t) ≤ B := by
  let q := contractionRate C
  have hq_nonneg : 0 ≤ q := contractionRate_nonneg hC.nonneg
  have hq_lt : q < 1 := contractionRate_lt_one hC
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  let K := l1Norm r + l1Norm β
  have hK_nonneg : 0 ≤ K := add_nonneg (l1Norm_nonneg r) (l1Norm_nonneg β)
  let B := l1Norm x₀ + K / (1 - q) + 1
  have hB_pos : 0 < B := by
    have hx₀ : 0 ≤ l1Norm x₀ := l1Norm_nonneg x₀
    have hdiv : 0 ≤ K / (1 - q) := div_nonneg hK_nonneg h1q.le
    linarith
  refine ⟨B, hB_pos, fun t ↦ ?_⟩
  induction t with
  | zero =>
    rw [shiftedTraj_zero]
    have hdiv : 0 ≤ K / (1 - q) := div_nonneg hK_nonneg h1q.le
    linarith
  | succ t ih =>
    rw [shiftedTraj_succ, shiftedStep_def, add_sub_assoc]
    have hstep1 :
        l1Norm (C *ᵥ shiftedTraj C r β x₀ t + (r - failureMatrix β *ᵥ phi (shiftedTraj C r β x₀ t)))
          ≤ q * B + K := by
      calc
        l1Norm (C *ᵥ shiftedTraj C r β x₀ t + (r - failureMatrix β *ᵥ phi (shiftedTraj C r β x₀ t)))
          ≤ l1Norm (C *ᵥ shiftedTraj C r β x₀ t) +
              l1Norm (r - failureMatrix β *ᵥ phi (shiftedTraj C r β x₀ t)) :=
          l1Norm_add_le _ _
        _ ≤ q * l1Norm (shiftedTraj C r β x₀ t) +
              (l1Norm r + l1Norm (failureMatrix β *ᵥ phi (shiftedTraj C r β x₀ t))) :=
          add_le_add (l1Norm_mulVec_le hC.nonneg _) (l1Norm_sub_le _ _)
        _ ≤ q * B + (l1Norm r + l1Norm β) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq_nonneg)
            (add_le_add_right (l1Norm_failureMatrix_mulVec_phi_le hβ _) _)
    have hstep2 : q * B + K ≤ B := by
      have hrew : B - (q * B + K) = (1 - q) * (l1Norm x₀ + 1) + ((1 - q) * (K / (1 - q)) - K) := by
        dsimp [B]
        ring
      have hcancel : (1 - q) * (K / (1 - q)) = K := mul_div_cancel₀ K h1q.ne'
      have hpos1 : 0 ≤ (1 - q) * (l1Norm x₀ + 1) :=
        mul_nonneg h1q.le (add_nonneg (l1Norm_nonneg x₀) zero_le_one)
      linarith
    exact le_trans hstep1 hstep2

/-- For any $\ell_1$-bounded sequence $x : \mathbb{N} \to \mathbb{R}^n$ and any $\delta > 0$, there
exist a time $t_0 \in \mathbb{N}$ and a positive shift $T \ge 1$ such that
$\|x(t_0 + T) - x(t_0)\|_1 < \delta$. -/
private lemma exists_l1Norm_sub_lt_of_bounded {n : ℕ} {x : ℕ → Fin n → ℝ}
    {B : ℝ} (hx : ∀ t, l1Norm (x t) ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ T, 1 ≤ T ∧ l1Norm (x (t₀ + T) - x t₀) < δ := by
  let η : ℝ := δ / (n + 1 : ℝ)
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hη_pos : 0 < η := div_pos hδ hn1
  let M : ℕ := Nat.floor (2 * B / η) + 1
  have hcoord_nonneg : ∀ t (i : Fin n), 0 ≤ (x t i + B) / η := fun t i ↦ by
    have habs : |x t i| ≤ B := le_trans (abs_apply_le_l1Norm (x t) i) (hx t)
    have hlow : -B ≤ x t i := neg_le_of_abs_le habs
    exact div_nonneg (by linarith) hη_pos.le
  have hcoord_le : ∀ t (i : Fin n), (x t i + B) / η ≤ 2 * B / η := fun t i ↦ by
    have habs : |x t i| ≤ B := le_trans (abs_apply_le_l1Norm (x t) i) (hx t)
    have hhigh : x t i ≤ B := le_of_abs_le habs
    exact div_le_div_of_nonneg_right (by linarith) hη_pos.le
  let grid : ℕ → Fin n → Fin M := fun t i ↦
    ⟨Nat.floor ((x t i + B) / η),
      Nat.lt_succ_of_le (Nat.floor_mono (hcoord_le t i))⟩
  obtain ⟨t₁, t₂, hne, hgrid⟩ := Finite.exists_ne_map_eq_of_infinite grid
  have hclose : ∀ {a b : ℕ}, grid a = grid b → l1Norm (x a - x b) < δ := by
    intro a b hab
    have hcomp : ∀ i : Fin n, |x a i - x b i| ≤ η := fun i ↦ by
      have hfloor_eq :
          (Nat.floor ((x a i + B) / η) : ℝ) = (Nat.floor ((x b i + B) / η) : ℝ) := by
        exact_mod_cast congr_arg Fin.val (congr_fun hab i)
      have ha_low : (Nat.floor ((x a i + B) / η) : ℝ) ≤ (x a i + B) / η :=
        Nat.floor_le (hcoord_nonneg a i)
      have ha_high : (x a i + B) / η < (Nat.floor ((x a i + B) / η) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hb_low : (Nat.floor ((x b i + B) / η) : ℝ) ≤ (x b i + B) / η :=
        Nat.floor_le (hcoord_nonneg b i)
      have hb_high : (x b i + B) / η < (Nat.floor ((x b i + B) / η) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiff_div : |(x a i + B) / η - (x b i + B) / η| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hrew : (x a i + B) / η - (x b i + B) / η = (x a i - x b i) / η := by ring
      rw [hrew, abs_div, abs_of_pos hη_pos, div_le_iff₀ hη_pos, one_mul] at hdiff_div
      exact hdiff_div
    calc
      l1Norm (x a - x b) = ∑ i : Fin n, |x a i - x b i| := by rw [l1Norm_def]; rfl
      _ ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (n : ℝ) * η := by simp
      _ < ((n : ℝ) + 1) * η := mul_lt_mul_of_pos_right (lt_add_one (n : ℝ)) hη_pos
      _ = δ := mul_div_cancel₀ δ hn1.ne'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨t₁, t₂ - t₁, by omega, ?_⟩
    have hadd : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le hlt.le
    rw [hadd]
    exact hclose hgrid.symm
  · refine ⟨t₂, t₁ - t₂, by omega, ?_⟩
    have hadd : t₂ + (t₁ - t₂) = t₁ := Nat.add_sub_of_le hgt.le
    rw [hadd]
    exact hclose hgrid

private lemma mulVec_one_sub_pow_surjective {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {T : ℕ} (hT : 1 ≤ T) :
    Function.Surjective (1 - C ^ T).mulVec := by
  have hinj : Function.Injective (Matrix.toLin' (1 - C ^ T)) := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hfix : (C ^ T) *ᵥ (x - y) = x - y := by
      have h0 : (1 - C ^ T) *ᵥ (x - y) = 0 := by
        change Matrix.toLin' (1 - C ^ T) (x - y) = 0
        rw [map_sub, hxy, sub_self]
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at h0
      exact h0.symm
    have hq_nonneg : 0 ≤ contractionRate C := contractionRate_nonneg hC.nonneg
    have hq_lt : contractionRate C < 1 := contractionRate_lt_one hC
    have hqT_lt : contractionRate C ^ T < 1 :=
      pow_lt_one₀ hq_nonneg hq_lt (by omega)
    have hnorm_le := l1Norm_pow_mulVec_le hC.nonneg (x - y) T
    rw [hfix] at hnorm_le
    have hnorm_lt : contractionRate C ^ T * l1Norm (x - y) < 1 * l1Norm (x - y) :=
      mul_lt_mul_of_pos_right hqT_lt (l1Norm_pos_of_ne_zero hsub)
    rw [one_mul] at hnorm_lt
    exact not_lt_of_ge hnorm_le hnorm_lt
  exact LinearMap.injective_iff_surjective.mp hinj

/-- Any non-critical trajectory $x(t)$ of the shifted financial network dynamics converges
exponentially to either an equilibrium point ($T = 1$) or a periodic trajectory ($T > 1$): there
exist a periodic initial state $\bar{x} \in \mathbb{R}^n$, a positive period $T \ge 1$, and a time
$t_0 \in \mathbb{N}$ such that the trajectory starting from $\bar{x}$ has period $T$, is
non-separated from $x(t_0 + s)$ for all $s \ge 0$, satisfies
$x(t_0 + s) - \bar{x}(s) = C^s (x(t_0) - \bar{x}) \to 0$ as $s \to \infty$, and setting
$\bar{x}_0 := \bar{x}((T - t_0 \bmod T) \bmod T)$ gives $x(t) - \bar{x}_0(t) \to 0$ as
$t \to \infty$. -/
theorem theorem8_nonCritical_converges_to_equilibrium_or_periodic {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β) {x₀ : Fin n → ℝ}
    (hnc : IsNonCriticalTraj (shiftedTraj C r β x₀)) :
    ∃ (xBar : Fin n → ℝ) (T : ℕ),
      1 ≤ T ∧
      IsPeriodicTraj T (shiftedTraj C r β xBar) ∧
      (∃ t₀ : ℕ,
        (∀ s, phi (shiftedTraj C r β x₀ (t₀ + s)) = phi (shiftedTraj C r β xBar s)) ∧
        (∀ s, shiftedTraj C r β x₀ (t₀ + s) - shiftedTraj C r β xBar s =
          (C ^ s) *ᵥ (shiftedTraj C r β x₀ t₀ - xBar)) ∧
        Filter.Tendsto (fun s ↦ shiftedTraj C r β x₀ (t₀ + s) - shiftedTraj C r β xBar s)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun t ↦ shiftedTraj C r β x₀ t -
            shiftedTraj C r β (shiftedTraj C r β xBar ((T - t₀ % T) % T)) t)
          Filter.atTop (nhds 0)) := by
  let x := shiftedTraj C r β x₀
  rcases (isNonCriticalTraj_iff x).mp hnc with ⟨ρ, hρ_pos, hρ⟩
  let q := contractionRate C
  have hq_nonneg : 0 ≤ q := contractionRate_nonneg hC.nonneg
  have hq_lt : q < 1 := contractionRate_lt_one hC
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  obtain ⟨B, _, hB⟩ := shiftedTraj_l1Norm_bounded hC r hβ x₀
  obtain ⟨t₀, T, hT_pos, hd_lt⟩ :=
    exists_l1Norm_sub_lt_of_bounded hB (mul_pos h1q_pos hρ_pos)
  let d := x (t₀ + T) - x t₀
  have hq_pow_le_one : ∀ s : ℕ, q ^ s ≤ 1 := fun s ↦
    pow_le_one₀ hq_nonneg hq_lt.le
  have h1q_le_one : 1 - q ≤ 1 := by linarith
  have hd_lt_ρ : l1Norm d < ρ := by
    calc
      l1Norm d < (1 - q) * ρ := hd_lt
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right h1q_le_one hρ_pos.le
      _ = ρ := one_mul ρ
  have hshift_diff : ∀ s : ℕ, x (t₀ + T + s) - x (t₀ + s) = (C ^ s) *ᵥ d := by
    intro s
    induction s with
    | zero => simp [d]
    | succ s ih =>
      have hnorm_s : l1Norm (x (t₀ + T + s) - x (t₀ + s)) < ρ := by
        rw [ih]
        calc
          l1Norm ((C ^ s) *ᵥ d) ≤ q ^ s * l1Norm d := l1Norm_pow_mulVec_le hC.nonneg d s
          _ ≤ 1 * l1Norm d := mul_le_mul_of_nonneg_right (hq_pow_le_one s) (l1Norm_nonneg d)
          _ = l1Norm d := one_mul _
          _ < ρ := hd_lt_ρ
      have hphi_s : phi (x (t₀ + s)) = phi (x (t₀ + T + s)) :=
        (not_areSeparatedVecs_iff _ _).mp
          (not_areSeparatedVecs_of_l1Norm_sub_lt (hρ (t₀ + s)) hnorm_s)
      have hstep :
          x (t₀ + T + (s + 1)) - x (t₀ + (s + 1)) =
            shiftedStep C r β (x (t₀ + T + s)) - shiftedStep C r β (x (t₀ + s)) := by
        simp only [x, ← Nat.add_assoc, shiftedTraj_succ]
      rw [hstep, shiftedStep_sub_of_phi_eq C r β hphi_s.symm, ih, pow_succ', ← mulVec_mulVec]
  obtain ⟨w, hw⟩ := mulVec_one_sub_pow_surjective hC hT_pos d
  have hw_eq : w - (C ^ T) *ᵥ w = d := by
    rwa [sub_mulVec, one_mulVec] at hw
  have hqT_le_q : q ^ T ≤ q := by
    calc
      q ^ T ≤ q ^ 1 := pow_le_pow_of_le_one hq_nonneg hq_lt.le hT_pos
      _ = q := pow_one q
  have hw_norm_lt : l1Norm w < ρ := by
    have hw_sum : w = d + (C ^ T) *ᵥ w := eq_add_of_sub_eq hw_eq
    have hle1 : l1Norm w ≤ l1Norm d + l1Norm ((C ^ T) *ᵥ w) := by
      conv_lhs => rw [hw_sum]
      exact l1Norm_add_le d ((C ^ T) *ᵥ w)
    have hle2 : l1Norm ((C ^ T) *ᵥ w) ≤ q * l1Norm w := by
      calc
        l1Norm ((C ^ T) *ᵥ w) ≤ q ^ T * l1Norm w := l1Norm_pow_mulVec_le hC.nonneg w T
        _ ≤ q * l1Norm w := mul_le_mul_of_nonneg_right hqT_le_q (l1Norm_nonneg w)
    have h1qw : (1 - q) * l1Norm w < (1 - q) * ρ := by linarith
    exact lt_of_mul_lt_mul_left h1qw h1q_pos.le
  let y : ℕ → Fin n → ℝ := fun s ↦ x (t₀ + s) + (C ^ s) *ᵥ w
  have hy_phi : ∀ s, phi (x (t₀ + s)) = phi (y s) := fun s ↦ by
    apply (not_areSeparatedVecs_iff _ _).mp
    apply not_areSeparatedVecs_of_l1Norm_sub_lt (hρ (t₀ + s))
    have hsub : y s - x (t₀ + s) = (C ^ s) *ᵥ w := add_sub_cancel_left _ _
    rw [hsub]
    calc
      l1Norm ((C ^ s) *ᵥ w) ≤ q ^ s * l1Norm w := l1Norm_pow_mulVec_le hC.nonneg w s
      _ ≤ 1 * l1Norm w := mul_le_mul_of_nonneg_right (hq_pow_le_one s) (l1Norm_nonneg w)
      _ = l1Norm w := one_mul _
      _ < ρ := hw_norm_lt
  have hy_step : ∀ s, y (s + 1) = shiftedStep C r β (y s) := fun s ↦ by
    dsimp [y]
    rw [shiftedStep_def, ← hy_phi s, mulVec_add, pow_succ', ← mulVec_mulVec]
    have hx_step : x (t₀ + (s + 1)) = shiftedStep C r β (x (t₀ + s)) := by
      simp only [x, ← Nat.add_assoc, shiftedTraj_succ]
    rw [hx_step, shiftedStep_def]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  let xBar : Fin n → ℝ := y 0
  have hy_traj : ∀ s, shiftedTraj C r β xBar s = y s := by
    intro s
    induction s with
    | zero => rw [shiftedTraj_zero]
    | succ s ih => rw [shiftedTraj_succ, ih, hy_step s]
  have hy_per : ∀ s, y (s + T) = y s := fun s ↦ by
    have hds := hshift_diff s
    have hrew : t₀ + T + s = t₀ + (s + T) := by omega
    rw [hrew, ← hw_eq, mulVec_sub, mulVec_mulVec, ← pow_add] at hds
    dsimp [y]
    ext i
    have hi := congr_fun hds i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  have hxBar_per : IsPeriodicTraj T (shiftedTraj C r β xBar) := by
    intro s
    rw [hy_traj (s + T), hy_traj s, hy_per s]
  have hdiff_s : ∀ s, x (t₀ + s) - shiftedTraj C r β xBar s = (C ^ s) *ᵥ (x t₀ - xBar) := by
    intro s
    rw [hy_traj s]
    have h0 : x t₀ - xBar = -w := by
      dsimp [xBar, y]
      rw [pow_zero, one_mulVec, sub_add_cancel_left]
    dsimp [y]
    rw [h0, mulVec_neg, sub_add_cancel_left]
  have htendsto_Cpow : ∀ v : Fin n → ℝ,
      Filter.Tendsto (fun s ↦ (C ^ s) *ᵥ v) Filter.atTop (nhds 0) := fun v ↦ by
    rw [tendsto_pi_nhds]
    intro i
    have hzero : Filter.Tendsto (fun s ↦ q ^ s * l1Norm v) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).mul_const (l1Norm v)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hzero.neg) hzero
      (fun s ↦ neg_le_of_abs_le
        (le_trans (abs_apply_le_l1Norm ((C ^ s) *ᵥ v) i) (l1Norm_pow_mulVec_le hC.nonneg v s)))
      (fun s ↦ le_of_abs_le
        (le_trans (abs_apply_le_l1Norm ((C ^ s) *ᵥ v) i) (l1Norm_pow_mulVec_le hC.nonneg v s)))
  have htendsto_shift :
      Filter.Tendsto (fun s ↦ x (t₀ + s) - shiftedTraj C r β xBar s) Filter.atTop (nhds 0) := by
    simp_rw [hdiff_s]
    exact htendsto_Cpow (x t₀ - xBar)
  let k₀ : ℕ := (T - t₀ % T) % T
  have hk₀_add : (t₀ + k₀) % T = 0 := by
    dsimp [k₀]
    rw [Nat.add_mod t₀, Nat.mod_mod, ← Nat.add_mod]
    have hdiv : t₀ % T + T * (t₀ / T) = t₀ := Nat.mod_add_div t₀ T
    have hlt : t₀ % T < T := Nat.mod_lt t₀ (by omega)
    have hrew : t₀ + (T - t₀ % T) = T + T * (t₀ / T) := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_self]
  have halign : ∀ s,
      shiftedTraj C r β (shiftedTraj C r β xBar k₀) (t₀ + s) = shiftedTraj C r β xBar s := by
    intro s
    rw [← shiftedTraj_add]
    have hdiv : t₀ + s + k₀ = s + ((t₀ + k₀) / T) * T := by
      have hmod0 : (t₀ + k₀) % T + T * ((t₀ + k₀) / T) = t₀ + k₀ := Nat.mod_add_div (t₀ + k₀) T
      rw [hk₀_add, zero_add] at hmod0
      linarith
    rw [hdiv]
    exact hxBar_per.add_mul s ((t₀ + k₀) / T)
  have htendsto_unshifted :
      Filter.Tendsto
        (fun t ↦ x t - shiftedTraj C r β (shiftedTraj C r β xBar k₀) t)
        Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat t₀]
    have heq_fn :
        (fun s ↦ x (s + t₀) - shiftedTraj C r β (shiftedTraj C r β xBar k₀) (s + t₀)) =
          (fun s ↦ x (t₀ + s) - shiftedTraj C r β xBar s) := by
      ext s
      rw [Nat.add_comm s t₀, halign s]
    rw [heq_fn]
    exact htendsto_shift
  exact ⟨xBar, T, hT_pos, hxBar_per, t₀,
    fun s ↦ by rw [hy_traj s]; exact hy_phi s,
    hdiff_s, htendsto_shift, htendsto_unshifted⟩

attribute [nolint defsWithUnderscore]
  IsPeriodicTraj LiftedState cyclicPred cyclicSucc liftedC liftedB liftedConst
  IsLiftedPeriodicSolution ex2C ex2UbarV ex2D ex2p ex2β ex2r ex2Alpha ex2Gamma ex2Delta ex2EqPos
  ex2EqNeg ex2EqA1 ex2EqA2 ex2EqB1 ex2EqB2 ex2EqC1 ex2EqC2 ex2a ex2b ex2c ex2d ex2CycleVec
  IsNonCriticalVec IsNonCriticalTraj AreSeparatedVecs AreSeparatedTrajs

end Papers.arxiv_2501_12156
