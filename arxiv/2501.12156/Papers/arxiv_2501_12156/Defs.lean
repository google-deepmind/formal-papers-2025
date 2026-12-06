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

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dynamic Financial Networks: Definitions and Preliminary Results

This module formalizes the notation, problem formulation, and preliminary results for discrete-time
dynamic financial networks with threshold failure costs.

We define the componentwise failure indicator $\phi : \mathbb{R}^n \to \{0, 1\}^n$, the $2^n$
binary orthant characteristic vectors $\phi^{[k]}$, the orthant sign matrices
$J^{[k]} = \mathrm{diag}(\mathbb{1}_n - 2\phi^{[k]})$, the orthants $\mathcal{X}^k$, Metzler and
cross-holding matrices, the equity dynamics
$V(t + 1) = C V(t) + D p - B \phi(V(t) - \underline{V})$, the shifted state dynamics
$x(t + 1) = C x(t) + r - B \phi(x(t))$, monotonicity, positivity conditions, Schur contraction in
the $\ell_1$ norm, nonnegativity of $(I_n - C)^{-1}$, orthant equilibria $\overline{V}^{[k]}$ and
$\overline{x}^{[k]}$, local asymptotic stability, and existence/uniqueness criteria for positive
and negative equilibria.

## Main declarations

* `Papers.arxiv_2501_12156.zeroVec`, `Papers.arxiv_2501_12156.oneVec`: the all-zeros and
  all-ones vectors $\mathbb{0}_n, \mathbb{1}_n \in \mathbb{R}^n$.
* `Papers.arxiv_2501_12156.phi`: failure indicator $\phi(x)_i = 1$ if $x_i < 0$ and $0$ if
  $x_i \ge 0$.
* `Papers.arxiv_2501_12156.phiVec`: binary characteristic vector $\phi^{[k]} \in \{0, 1\}^n$ of
  orthant index $k \in \{0, \dots, 2^n - 1\}$.
* `Papers.arxiv_2501_12156.signDiag`: diagonal sign matrix
  $J^{[k]} = \mathrm{diag}(\mathbb{1}_n - 2\phi^{[k]})$.
* `Papers.arxiv_2501_12156.closedOrthant`, `Papers.arxiv_2501_12156.openOrthant`,
  `Papers.arxiv_2501_12156.switchOrthant`: the closed orthant
  $\mathcal{X}^k = \{x \mid J^{[k]} x \ge 0\}$, its open interior $\{x \mid J^{[k]} x > 0\}$, and
  the exact switching regime $\{x \mid \phi(x) = \phi^{[k]}\}$.
* `Matrix.IsMetzler` (from `PaperLib.LinearAlgebra.Matrix.Metzler`): Metzler matrix predicate
  ($M_{ij} \ge 0$ for $i \ne j$).
* `Papers.arxiv_2501_12156.IsCrossHoldingMatrix`: cross-holding matrix predicate ($C_{ij} \ge 0$,
  $C_{ii} = 0$, and column sums $\sum_i C_{ij} < 1$).
* `Papers.arxiv_2501_12156.failureMatrix`: diagonal failure-cost matrix
  $B = \mathrm{diag}(\beta)$.
* `Papers.arxiv_2501_12156.equityStep`, `Papers.arxiv_2501_12156.equityTraj`: one-step map and
  trajectory of the equity value dynamical system.
* `Papers.arxiv_2501_12156.driftVec`, `Papers.arxiv_2501_12156.shiftedStep`,
  `Papers.arxiv_2501_12156.shiftedTraj`: drift vector $r = (C - I_n)\underline{V} + Dp$ and
  shifted state dynamical system.
* `Papers.arxiv_2501_12156.lemma1_positivity_iff`,
  `Papers.arxiv_2501_12156.lemma1_positivity_uniform_iff`: necessary and sufficient condition
  $Dp - \beta \ge 0$ for nonnegativity of equity trajectories.
* `Papers.arxiv_2501_12156.l1Norm`, `Papers.arxiv_2501_12156.contractionRate`: $\ell_1$ Lyapunov
  norm $\|x\|_1 = \sum_i |x_i|$ and column-sum contraction factor of $C$.
* `Papers.arxiv_2501_12156.orthantEquilibriumV`, `Papers.arxiv_2501_12156.orthantEquilibriumX`:
  candidate orthant equilibrium points $\overline{V}^{[k]}$ and $\overline{x}^{[k]}$.
* `Papers.arxiv_2501_12156.lemma2_locally_asymptotically_stable`: local asymptotic stability of
  any equilibrium $\overline{x}^{[k]}$ in the interior of $\mathcal{X}^k$.
* `Papers.arxiv_2501_12156.lemma3_unique_in_orthant`,
  `Papers.arxiv_2501_12156.lemma3_item1_exists_nonneg_equilibrium_iff`,
  `Papers.arxiv_2501_12156.lemma3_item2_unique_nonneg_equilibrium`,
  `Papers.arxiv_2501_12156.lemma3_item3_exists_neg_equilibrium_iff`,
  `Papers.arxiv_2501_12156.lemma3_item4_unique_neg_equilibrium`: uniqueness within each orthant
  and characterization of nonnegative and strictly negative equilibria.

## Source correspondence

* Notation (lines 524–529): `Papers.arxiv_2501_12156.zeroVec`, `Papers.arxiv_2501_12156.oneVec`,
  `Papers.arxiv_2501_12156.phi`, `Papers.arxiv_2501_12156.phiVec`,
  `Papers.arxiv_2501_12156.signDiag`, `Papers.arxiv_2501_12156.closedOrthant`,
  `Papers.arxiv_2501_12156.openOrthant`, `Papers.arxiv_2501_12156.switchOrthant`,
  `Matrix.IsMetzler`.
* Section II (Problem Formulation, Eqs. (1) and (2), lines 541–559):
  `Papers.arxiv_2501_12156.IsCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.failureMatrix`, `Papers.arxiv_2501_12156.equityStep`,
  `Papers.arxiv_2501_12156.equityTraj`, `Papers.arxiv_2501_12156.driftVec`,
  `Papers.arxiv_2501_12156.shiftedStep`, `Papers.arxiv_2501_12156.shiftedTraj`,
  `Papers.arxiv_2501_12156.equityTraj_sub_ubarV`, `Papers.arxiv_2501_12156.shiftedTraj_mono`.
* Section III (Preliminary Results, Lemma 1, Eq. (3), lines 567–572):
  `Papers.arxiv_2501_12156.equityTraj_nonneg_of_sub_beta_nonneg`,
  `Papers.arxiv_2501_12156.lemma1_positivity_iff`,
  `Papers.arxiv_2501_12156.lemma1_positivity_uniform_iff`,
  `Papers.arxiv_2501_12156.erratum_lemma1_counterexample`.
* Section III (Preliminary Results, Eqs. (4)–(5), lines 574–590):
  `Papers.arxiv_2501_12156.phiVec_two_zero`,
  `Papers.arxiv_2501_12156.phiVec_two_one`, `Papers.arxiv_2501_12156.phiVec_two_two`,
  `Papers.arxiv_2501_12156.phiVec_two_three`, `Papers.arxiv_2501_12156.orthantEquilibriumV`,
  `Papers.arxiv_2501_12156.orthantEquilibriumX`,
  `Papers.arxiv_2501_12156.shiftedStep_sub_orthantEquilibriumX`,
  `Papers.arxiv_2501_12156.shiftedTraj_sub_orthantEquilibriumX_of_forall_mem`.
* Section III (Preliminary Results, Lemma 2, lines 595–597):
  `Papers.arxiv_2501_12156.lemma2_locally_asymptotically_stable`.
* Section III (Preliminary Results, Lemma 3, lines 613–632):
  `Papers.arxiv_2501_12156.lemma3_unique_in_orthant`,
  `Papers.arxiv_2501_12156.lemma3_item1_exists_nonneg_equilibrium_iff`,
  `Papers.arxiv_2501_12156.lemma3_item2_unique_nonneg_equilibrium`,
  `Papers.arxiv_2501_12156.lemma3_item3_exists_neg_equilibrium_iff`,
  `Papers.arxiv_2501_12156.lemma3_item4_unique_neg_equilibrium`.

## Formalization Notes

* In Section II (problem formulation), $C$ is assumed nonnegative and nonsingular with
  $C_{ii} = 0$ and $\mathbb{1}_n^\top C < \mathbb{1}_n^\top$. Because invertibility of $I_n - C$
  and all results in Sections III–VI depend only on $C_{ij} \ge 0$, $C_{ii} = 0$, and
  $\mathbb{1}_n^\top C < \mathbb{1}_n^\top$, `IsCrossHoldingMatrix` omits the unused condition
  $C.\mathrm{det} \ne 0$ (strictly strengthening the theorems), while all explicit witnesses
  (`erratum_lemma1_counterexample`, `erratum_theorem3_boundary_counterexample`, and
  `nonvacuity_financial_network_witness`) explicitly verify $C.\mathrm{det} \ne 0$.
* In Section III (positivity characterization for $V(t) \ge 0$), the necessity direction
  ($V(t) \ge 0$ for all $t \ge 0$ and $V(0) \ge 0$ implies $Dp - \beta \ge 0$) requires that the
  initial state $V(0) = 0$ trigger the failure indicator
  $\phi(V(0) - \underline{V}) = \mathbb{1}_n$, which holds whenever the threshold vector satisfies
  $\underline{V} > 0$ (or when positivity is required uniformly across threshold vectors
  $\underline{V}$). Both forms are formalized in `Papers.arxiv_2501_12156.lemma1_positivity_iff`
  and `Papers.arxiv_2501_12156.lemma1_positivity_uniform_iff`.
* In Section III (existence and uniqueness of equilibria in orthants $0$ and $2^n - 1$), the source
  writes $\mathcal{X}^k := \{x \in \mathbb{R}^n \mid J^{[k]} x \ge 0\}$ for the closed orthant while
  using strict negativity $x_i < 0$ for failure ($\phi(x)_i = 1$). Consequently, the all-healthy
  switching regime $\{x \mid \phi(x) = \phi^{[0]}\}$ coincides with the closed nonnegative orthant
  $\mathcal{X}^0 = \{x \mid x \ge 0\}$, whereas the all-failing switching regime
  $\{x \mid \phi(x) = \phi^{[2^n - 1]}\}$ coincides with the open negative orthant
  $\mathrm{int}(\mathcal{X}^{2^n - 1}) = \{x \mid x < 0\}$. Additionally, the uniqueness comparison
  in points 2 and 4 uses $\beta \ge 0$ (from Section II).
-/

public section

namespace Papers.arxiv_2501_12156

open Matrix BigOperators

/-! ### Notation: Vectors, Failure Indicator, Binary Orthants, and Metzler Matrices -/

/-- The $n$-dimensional all-zeros vector $\mathbb{0}_n \in \mathbb{R}^n$. -/
def zeroVec (n : ℕ) : Fin n → ℝ := 0

theorem zeroVec_def (n : ℕ) : zeroVec n = 0 := by rfl

@[simp, grind =]
theorem zeroVec_apply (n : ℕ) (i : Fin n) : zeroVec n i = 0 := by rfl

/-- The $n$-dimensional all-ones vector $\mathbb{1}_n \in \mathbb{R}^n$. -/
def oneVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

theorem oneVec_def (n : ℕ) : oneVec n = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem oneVec_apply (n : ℕ) (i : Fin n) : oneVec n i = 1 := by rfl

theorem zero_le_oneVec (n : ℕ) : (0 : Fin n → ℝ) ≤ oneVec n := fun _ ↦ zero_le_one

/-- The componentwise failure indicator $\phi : \mathbb{R}^n \to \mathbb{R}^n$ defined by
$\phi(x)_i = 1$ if $x_i < 0$ and $\phi(x)_i = 0$ otherwise. -/
noncomputable def phi {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if x i < 0 then 1 else 0

theorem phi_def {n : ℕ} (x : Fin n → ℝ) : phi x = fun i ↦ if x i < 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem phi_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    phi x i = if x i < 0 then 1 else 0 := by rfl

theorem phi_apply_eq_zero_or_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    phi x i = 0 ∨ phi x i = 1 := by
  rw [phi_apply]; split_ifs <;> simp

theorem phi_apply_nonneg {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : 0 ≤ phi x i := by
  rw [phi_apply]; split_ifs <;> norm_num

theorem phi_apply_le_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : phi x i ≤ 1 := by
  rw [phi_apply]; split_ifs <;> norm_num

theorem phi_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ phi x := fun i ↦ phi_apply_nonneg x i

theorem phi_le_oneVec {n : ℕ} (x : Fin n → ℝ) : phi x ≤ oneVec n := fun i ↦ phi_apply_le_one x i

@[simp, grind =]
theorem phi_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : phi x = 0 ↔ 0 ≤ x := by
  constructor
  · intro h i
    have hi : phi x i = 0 := congr_fun h i
    rw [phi_apply] at hi
    split_ifs at hi with hlt
    · exact absurd hi one_ne_zero
    · exact not_lt.mp hlt
  · intro h
    ext i
    rw [phi_apply, Pi.zero_apply]
    have hi : ¬ x i < 0 := not_lt_of_ge (h i)
    split_ifs; rfl

@[simp, grind =]
theorem phi_eq_oneVec_iff {n : ℕ} (x : Fin n → ℝ) : phi x = oneVec n ↔ ∀ i, x i < 0 := by
  constructor
  · intro h i
    have hi : phi x i = 1 := congr_fun h i
    rw [phi_apply] at hi
    split_ifs at hi with hlt
    · exact hlt
    · exact absurd hi zero_ne_one
  · intro h
    ext i
    rw [phi_apply, oneVec_apply]
    have hi : x i < 0 := h i
    split_ifs; rfl

/-- The failure indicator $\phi$ is antitone: if $y \le x$ componentwise, then
$\phi(x) \le \phi(y)$. -/
theorem phi_antitone {n : ℕ} {x y : Fin n → ℝ} (hyx : y ≤ x) : phi x ≤ phi y := by
  intro i
  rw [phi_apply, phi_apply]
  split_ifs with hxi hyi
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (hyx i) hxi) hyi
  · exact zero_le_one
  · exact le_rfl

/-- The characteristic vector $\phi^{[k]} \in \{0, 1\}^n$ representing the $n$-bit binary expansion
of $k \in \{0, 1, \dots, 2^n - 1\}$, ordered from most significant bit ($i = 0$) to least
significant bit ($i = n - 1$). -/
def phiVec (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if (k / 2 ^ (n - 1 - i.val)) % 2 = 1 then 1 else 0

theorem phiVec_def (n k : ℕ) :
    phiVec n k = fun i ↦ if (k / 2 ^ (n - 1 - i.val)) % 2 = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem phiVec_apply (n k : ℕ) (i : Fin n) :
    phiVec n k i = if (k / 2 ^ (n - 1 - i.val)) % 2 = 1 then 1 else 0 := by rfl

theorem phiVec_apply_eq_zero_or_one (n k : ℕ) (i : Fin n) :
    phiVec n k i = 0 ∨ phiVec n k i = 1 := by
  rw [phiVec_apply]; split_ifs <;> simp

theorem phiVec_apply_nonneg (n k : ℕ) (i : Fin n) : 0 ≤ phiVec n k i := by
  rw [phiVec_apply]; split_ifs <;> norm_num

theorem phiVec_apply_le_one (n k : ℕ) (i : Fin n) : phiVec n k i ≤ 1 := by
  rw [phiVec_apply]; split_ifs <;> norm_num

theorem phiVec_nonneg (n k : ℕ) : 0 ≤ phiVec n k := fun i ↦ phiVec_apply_nonneg n k i

theorem phiVec_le_oneVec (n k : ℕ) : phiVec n k ≤ oneVec n := fun i ↦ phiVec_apply_le_one n k i

@[simp]
theorem phiVec_zero (n : ℕ) : phiVec n 0 = 0 := by ext i; simp [phiVec_apply]

private lemma two_pow_sub_one_div_two_pow_mod_two {n m : ℕ} (hm : m < n) :
    ((2 ^ n - 1) / 2 ^ m) % 2 = 1 := by
  have hpow : 2 ^ n = 2 ^ m * 2 ^ ((n - m - 1) + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpos1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpos2 : 1 ≤ 2 ^ ((n - m - 1) + 1) := Nat.one_le_two_pow
  have hdecomp : 2 ^ n - 1 = (2 ^ m - 1) + 2 ^ m * (2 ^ ((n - m - 1) + 1) - 1) := by
    zify [hpos1, hpos2, Nat.one_le_two_pow (n := n)] at hpow ⊢; linarith
  rw [hdecomp, Nat.add_mul_div_left _ _ (by positivity)]
  have hlt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (by positivity) zero_lt_one
  rw [Nat.div_eq_of_lt hlt, zero_add]
  have heven : 2 ^ ((n - m - 1) + 1) = 2 * 2 ^ (n - m - 1) := by rw [pow_succ, mul_comm]
  have hpos3 : 1 ≤ 2 ^ (n - m - 1) := Nat.one_le_two_pow
  have hodd : 2 * 2 ^ (n - m - 1) - 1 = 1 + 2 * (2 ^ (n - m - 1) - 1) := by omega
  rw [heven, hodd, Nat.add_mul_mod_self_left]

/-- The last orthant characteristic vector $\phi^{[2^n - 1]}$ is the all-ones vector
$\mathbb{1}_n$. -/
@[simp]
theorem phiVec_two_pow_sub_one (n : ℕ) : phiVec n (2 ^ n - 1) = oneVec n := by
  ext i
  rw [phiVec_apply, oneVec_apply]
  have hm : n - 1 - i.val < n := by omega
  have hmod := two_pow_sub_one_div_two_pow_mod_two hm
  split_ifs; rfl

/-- For $n = 2$, $\phi^{[0]} = [0, 0]^\top$. -/
theorem phiVec_two_zero : phiVec 2 0 = ![0, 0] := by ext i; fin_cases i <;> norm_num [phiVec_apply]

/-- For $n = 2$, $\phi^{[1]} = [0, 1]^\top$. -/
theorem phiVec_two_one : phiVec 2 1 = ![0, 1] := by ext i; fin_cases i <;> norm_num [phiVec_apply]

/-- For $n = 2$, $\phi^{[2]} = [1, 0]^\top$. -/
theorem phiVec_two_two : phiVec 2 2 = ![1, 0] := by ext i; fin_cases i <;> norm_num [phiVec_apply]

/-- For $n = 2$, $\phi^{[3]} = [1, 1]^\top = \mathbb{1}_2$. -/
theorem phiVec_two_three : phiVec 2 3 = ![1, 1] := by ext i; fin_cases i <;> norm_num [phiVec_apply]

/-- For every vector $x \in \mathbb{R}^n$, the indicator vector $\phi(x)$ coincides with one of the
$2^n$ binary characteristic vectors $\phi^{[k]}$ for some $k < 2^n$. -/
theorem exists_lt_two_pow_phi_eq_phiVec {n : ℕ} (x : Fin n → ℝ) :
    ∃ k < 2 ^ n, phi x = phiVec n k := by
  induction n with
  | zero => exact ⟨0, by norm_num, by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k₀, hk₀, hphi₀⟩ := ih (fun i : Fin n ↦ x i.castSucc)
    by_cases hlast : x (Fin.last n) < 0
    · refine ⟨1 + 2 * k₀, by omega, ?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · rw [phi_apply, phiVec_apply, Fin.val_last]
        have hsub : n + 1 - 1 - n = 0 := by omega
        rw [hsub, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
        have h1 : (1 : ℕ) % 2 = 1 := rfl
        split_ifs; rfl
      · intro j
        have hj := congr_fun hphi₀ j
        rw [phi_apply, phiVec_apply] at hj
        rw [phi_apply, phiVec_apply, Fin.val_castSucc]
        have hsub : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
        rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ zero_lt_two]
        have hdiv : (1 : ℕ) / 2 = 0 := rfl
        rw [hdiv, zero_add]
        exact hj
    · refine ⟨2 * k₀, by omega, ?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · rw [phi_apply, phiVec_apply, Fin.val_last]
        have hsub : n + 1 - 1 - n = 0 := by omega
        rw [hsub, pow_zero, Nat.div_one, Nat.mul_mod_right]
        have h0 : ¬ ((0 : ℕ) = 1) := Nat.zero_ne_one
        split_ifs <;> first | rfl | contradiction
      · intro j
        have hj := congr_fun hphi₀ j
        rw [phi_apply, phiVec_apply] at hj
        rw [phi_apply, phiVec_apply, Fin.val_castSucc]
        have hsub : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
        rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ zero_lt_two]
        exact hj

/-- The diagonal orthant sign matrix $J^{[k]} := \mathrm{diag}(\mathbb{1}_n - 2\phi^{[k]})$. -/
def signDiag (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (oneVec n - (2 : ℝ) • phiVec n k)

theorem signDiag_def (n k : ℕ) :
    signDiag n k = Matrix.diagonal (oneVec n - (2 : ℝ) • phiVec n k) := by rfl

@[simp, grind =]
theorem signDiag_apply_same (n k : ℕ) (i : Fin n) :
    signDiag n k i i = 1 - 2 * phiVec n k i := by simp [signDiag]

@[simp, grind =]
theorem signDiag_mulVec_apply (n k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (signDiag n k *ᵥ x) i = (1 - 2 * phiVec n k i) * x i := by simp [signDiag, mulVec_diagonal]

@[simp]
theorem signDiag_zero (n : ℕ) : signDiag n 0 = 1 := by simp [signDiag, oneVec_def]

theorem signDiag_two_pow_sub_one (n : ℕ) : signDiag n (2 ^ n - 1) = -1 := by
  ext i j
  rw [signDiag_def, phiVec_two_pow_sub_one]
  by_cases hij : i = j
  · subst hij; simp [oneVec_apply]; ring
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

@[simp]
theorem signDiag_mul_self (n k : ℕ) : signDiag n k * signDiag n k = 1 := by
  rw [signDiag_def, Matrix.diagonal_mul_diagonal]
  suffices h : (fun i ↦ (oneVec n - (2 : ℝ) • phiVec n k) i *
      (oneVec n - (2 : ℝ) • phiVec n k) i) = fun _ ↦ 1 by
    rw [h, Matrix.diagonal_one]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, oneVec_apply]
  rcases phiVec_apply_eq_zero_or_one n k i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> ring

/-- The $k$-th closed orthant $\mathcal{X}^k := \{x \in \mathbb{R}^n \mid J^{[k]} x \ge 0\}$. -/
def closedOrthant (n k : ℕ) : Set (Fin n → ℝ) := {x | 0 ≤ signDiag n k *ᵥ x}

@[simp, grind =]
theorem mem_closedOrthant_iff {n k : ℕ} {x : Fin n → ℝ} :
    x ∈ closedOrthant n k ↔ 0 ≤ signDiag n k *ᵥ x := by rfl

/-- The $k$-th open orthant
$\mathrm{int}(\mathcal{X}^k) = \{x \in \mathbb{R}^n \mid J^{[k]} x > 0\}$. -/
def openOrthant (n k : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < (signDiag n k *ᵥ x) i}

@[simp, grind =]
theorem mem_openOrthant_iff {n k : ℕ} {x : Fin n → ℝ} :
    x ∈ openOrthant n k ↔ ∀ i, 0 < (signDiag n k *ᵥ x) i := by rfl

/-- The $k$-th switching regime $\{x \in \mathbb{R}^n \mid \phi(x) = \phi^{[k]}\}$ where the
piecewise-affine dynamics operates with constant failure indicator $\phi^{[k]}$. -/
def switchOrthant (n k : ℕ) : Set (Fin n → ℝ) := {x | phi x = phiVec n k}

@[simp, grind =]
theorem mem_switchOrthant_iff {n k : ℕ} {x : Fin n → ℝ} :
    x ∈ switchOrthant n k ↔ phi x = phiVec n k := by rfl

theorem closedOrthant_zero_eq (n : ℕ) : closedOrthant n 0 = {x | 0 ≤ x} := by
  ext x; simp [closedOrthant]

/-- For $k = 0$, the switching regime $\{x \mid \phi(x) = \phi^{[0]}\}$ coincides with the closed
nonnegative orthant $\mathcal{X}^0 = \{x \mid x \ge 0\}$. -/
theorem switchOrthant_zero_eq_closedOrthant_zero (n : ℕ) :
    switchOrthant n 0 = closedOrthant n 0 := by ext x; simp

theorem openOrthant_two_pow_sub_one_eq (n : ℕ) :
    openOrthant n (2 ^ n - 1) = {x | ∀ i, x i < 0} := by
  ext x
  simp only [openOrthant, Set.mem_ofPred_eq, signDiag_two_pow_sub_one, neg_mulVec, one_mulVec,
    Pi.neg_apply, Left.neg_pos_iff]

/-- For $k = 2^n - 1$, the switching regime $\{x \mid \phi(x) = \phi^{[2^n - 1]}\}$ coincides with
the open strictly negative orthant $\mathrm{int}(\mathcal{X}^{2^n - 1}) = \{x \mid x < 0\}$. -/
theorem switchOrthant_two_pow_sub_one_eq_openOrthant (n : ℕ) :
    switchOrthant n (2 ^ n - 1) = openOrthant n (2 ^ n - 1) := by
  ext x; simp [openOrthant_two_pow_sub_one_eq]

/-- The open orthant $\mathrm{int}(\mathcal{X}^k)$ is contained in the $k$-th switching regime
$\{x \mid \phi(x) = \phi^{[k]}\}$. -/
theorem openOrthant_subset_switchOrthant (n k : ℕ) : openOrthant n k ⊆ switchOrthant n k := by
  intro x hx
  rw [mem_switchOrthant_iff]
  ext i
  have hxi := hx i
  rw [signDiag_mulVec_apply] at hxi
  rw [phi_apply]
  rcases phiVec_apply_eq_zero_or_one n k i with h0 | h1
  · rw [h0] at hxi ⊢
    have hpos : ¬ x i < 0 := by linarith
    split_ifs; rfl
  · rw [h1] at hxi ⊢
    have hneg : x i < 0 := by linarith
    split_ifs; rfl

/-- The $k$-th switching regime $\{x \mid \phi(x) = \phi^{[k]}\}$ is contained in the closed
orthant $\mathcal{X}^k = \{x \mid J^{[k]} x \ge 0\}$. -/
theorem switchOrthant_subset_closedOrthant (n k : ℕ) : switchOrthant n k ⊆ closedOrthant n k := by
  intro x hx i
  rw [mem_switchOrthant_iff] at hx
  have hxi := congr_fun hx i
  rw [phi_apply] at hxi
  rw [Pi.zero_apply, signDiag_mulVec_apply, ← hxi]
  split_ifs with hlt <;> linarith

/-! ### Section II: Problem Formulation -/

/-- A square matrix $C \in \mathbb{R}^{n \times n}$ is a cross-holding matrix if all entries are
nonnegative ($C_{ij} \ge 0$), all diagonal entries vanish ($C_{ii} = 0$), and every column sum is
strictly less than $1$ ($\sum_i C_{ij} < 1$, i.e., $\mathbb{1}_n^\top C < \mathbb{1}_n^\top$). -/
def IsCrossHoldingMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j) ∧ (∀ i, C i i = 0) ∧ (∀ j, ∑ i, C i j < 1)

@[grind =]
theorem isCrossHoldingMatrix_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsCrossHoldingMatrix C ↔
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, C i i = 0) ∧ (∀ j, ∑ i, C i j < 1) := by rfl

theorem IsCrossHoldingMatrix.nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i j : Fin n) : 0 ≤ C i j := hC.1 i j

theorem IsCrossHoldingMatrix.diag_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i : Fin n) : C i i = 0 := hC.2.1 i

theorem IsCrossHoldingMatrix.colSum_lt_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (j : Fin n) : ∑ i, C i j < 1 := hC.2.2 j

theorem IsCrossHoldingMatrix.isMetzler {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : C.IsMetzler := fun i j _ ↦ hC.nonneg i j

/-- The diagonal failure-cost matrix $B = \mathrm{diag}(\beta) \in \mathbb{R}^{n \times n}$. -/
def failureMatrix {n : ℕ} (β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal β

theorem failureMatrix_def {n : ℕ} (β : Fin n → ℝ) : failureMatrix β = Matrix.diagonal β := by rfl

@[simp, grind =]
theorem failureMatrix_mulVec_apply {n : ℕ} (β v : Fin n → ℝ) (i : Fin n) :
    (failureMatrix β *ᵥ v) i = β i * v i := by simp [failureMatrix, mulVec_diagonal]

@[simp]
theorem failureMatrix_mulVec_oneVec {n : ℕ} (β : Fin n → ℝ) :
    failureMatrix β *ᵥ oneVec n = β := by ext i; simp

theorem failureMatrix_mulVec_phi_nonneg {n : ℕ} {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (x : Fin n → ℝ) : 0 ≤ failureMatrix β *ᵥ phi x := fun i ↦ by
  rw [Pi.zero_apply, failureMatrix_mulVec_apply]
  exact mul_nonneg (hβ i) (phi_apply_nonneg x i)

theorem failureMatrix_mulVec_phi_le {n : ℕ} {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (x : Fin n → ℝ) : failureMatrix β *ᵥ phi x ≤ β := fun i ↦ by
  rw [failureMatrix_mulVec_apply]
  exact le_trans (mul_le_mul_of_nonneg_left (phi_apply_le_one x i) (hβ i)) (mul_one (β i)).le

theorem failureMatrix_mulVec_phiVec_nonneg {n : ℕ} {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (k : ℕ) : 0 ≤ failureMatrix β *ᵥ phiVec n k := fun i ↦ by
  rw [Pi.zero_apply, failureMatrix_mulVec_apply]
  exact mul_nonneg (hβ i) (phiVec_apply_nonneg n k i)

theorem failureMatrix_mulVec_phiVec_le {n : ℕ} {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (k : ℕ) : failureMatrix β *ᵥ phiVec n k ≤ β := fun i ↦ by
  rw [failureMatrix_mulVec_apply]
  exact le_trans (mul_le_mul_of_nonneg_left (phiVec_apply_le_one n k i) (hβ i)) (mul_one (β i)).le

/-- One-step update map of the equity dynamics
$V(t + 1) = C V(t) + D p - B \phi(V(t) - \underline{V})$. -/
noncomputable def equityStep {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V : Fin n → ℝ) : Fin n → ℝ :=
  C *ᵥ V + D *ᵥ p - failureMatrix β *ᵥ phi (V - ubarV)

theorem equityStep_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V : Fin n → ℝ) :
    equityStep C D p β ubarV V = C *ᵥ V + D *ᵥ p - failureMatrix β *ᵥ phi (V - ubarV) := by rfl

@[simp, grind =]
theorem equityStep_apply {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V : Fin n → ℝ) (i : Fin n) :
    equityStep C D p β ubarV V i =
      (C *ᵥ V) i + (D *ᵥ p) i - β i * phi (V - ubarV) i := by simp [equityStep]

/-- Trajectory $V(t)$ of the discrete-time equity dynamics starting from $V(0) = V_0$. -/
noncomputable def equityTraj {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => V₀
  | t + 1 => equityStep C D p β ubarV (equityTraj C D p β ubarV V₀ t)

@[simp, grind =]
theorem equityTraj_zero {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V₀ : Fin n → ℝ) :
    equityTraj C D p β ubarV V₀ 0 = V₀ := by rfl

@[simp, grind =]
theorem equityTraj_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V₀ : Fin n → ℝ) (t : ℕ) :
    equityTraj C D p β ubarV V₀ (t + 1) =
      equityStep C D p β ubarV (equityTraj C D p β ubarV V₀ t) := by rfl

/-- The constant drift vector $r := (C - I_n)\underline{V} + D p$ of the shifted state dynamics. -/
def driftVec {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) : Fin n → ℝ :=
  (C - 1) *ᵥ ubarV + D *ᵥ p

theorem driftVec_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) :
    driftVec C D p ubarV = (C - 1) *ᵥ ubarV + D *ᵥ p := by rfl

@[simp, grind =]
theorem driftVec_apply {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) (i : Fin n) :
    driftVec C D p ubarV i = (C *ᵥ ubarV) i - ubarV i + (D *ᵥ p) i := by
  simp [driftVec, sub_mulVec]

/-- One-step update map of the shifted state dynamics $x(t + 1) = C x(t) + r - B \phi(x(t))$. -/
noncomputable def shiftedStep {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x : Fin n → ℝ) : Fin n → ℝ :=
  C *ᵥ x + r - failureMatrix β *ᵥ phi x

theorem shiftedStep_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r β x : Fin n → ℝ) :
    shiftedStep C r β x = C *ᵥ x + r - failureMatrix β *ᵥ phi x := by rfl

@[simp, grind =]
theorem shiftedStep_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x : Fin n → ℝ) (i : Fin n) :
    shiftedStep C r β x i = (C *ᵥ x) i + r i - β i * phi x i := by simp [shiftedStep]

/-- Trajectory $x(t)$ of the shifted state dynamics starting from $x(0) = x_0$. -/
noncomputable def shiftedTraj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => shiftedStep C r β (shiftedTraj C r β x₀ t)

@[simp, grind =]
theorem shiftedTraj_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r β x₀ : Fin n → ℝ) :
    shiftedTraj C r β x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem shiftedTraj_succ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r β x₀ : Fin n → ℝ) (t : ℕ) :
    shiftedTraj C r β x₀ (t + 1) = shiftedStep C r β (shiftedTraj C r β x₀ t) := by rfl

/-- The one-step equity update shifted by $\underline{V}$ equals the one-step shifted update with
drift $r = (C - I_n)\underline{V} + D p$. -/
theorem equityStep_sub_ubarV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V : Fin n → ℝ) :
    equityStep C D p β ubarV V - ubarV =
      shiftedStep C (driftVec C D p ubarV) β (V - ubarV) := by
  ext i
  simp only [Pi.sub_apply, equityStep_apply, shiftedStep_apply, driftVec_apply, mulVec_sub]
  ring

/-- The shifted equity trajectory $x(t) = V(t) - \underline{V}$ satisfies the shifted state
dynamics with drift $r = (C - I_n)\underline{V} + D p$ for all $t \in \mathbb{N}$. -/
theorem equityTraj_sub_ubarV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V₀ : Fin n → ℝ) (t : ℕ) :
    equityTraj C D p β ubarV V₀ t - ubarV =
      shiftedTraj C (driftVec C D p ubarV) β (V₀ - ubarV) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [equityTraj_succ, shiftedTraj_succ, equityStep_sub_ubarV, ih]

theorem mulVec_mono_of_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {x y : Fin n → ℝ} (hxy : x ≤ y) : C *ᵥ x ≤ C *ᵥ y := fun i ↦ by
  simp only [mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hC i j)

/-- The shifted state update map is order-preserving (monotone) when $C$ and $\beta$ are
nonnegative. -/
theorem shiftedStep_mono {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    {x y : Fin n → ℝ} (hxy : x ≤ y) : shiftedStep C r β x ≤ shiftedStep C r β y := fun i ↦ by
  rw [shiftedStep_apply, shiftedStep_apply]
  have hCxy : (C *ᵥ x) i ≤ (C *ᵥ y) i := mulVec_mono_of_nonneg hC hxy i
  have hphi : β i * phi y i ≤ β i * phi x i :=
    mul_le_mul_of_nonneg_left (phi_antitone hxy i) (hβ i)
  linarith

/-- The shifted state dynamical system is monotone: if $x''(0) \le x'(0)$, then
$x''(t) \le x'(t)$ for all $t \ge 0$. -/
theorem shiftedTraj_mono {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    {x₀ y₀ : Fin n → ℝ} (hxy : x₀ ≤ y₀) (t : ℕ) :
    shiftedTraj C r β x₀ t ≤ shiftedTraj C r β y₀ t := by
  induction t with
  | zero => exact hxy
  | succ t ih => exact shiftedStep_mono hC r hβ ih

/-- The equity update map is order-preserving (monotone) when $C$ and $\beta$ are nonnegative. -/
theorem equityStep_mono {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    {β : Fin n → ℝ} (hβ : 0 ≤ β) (ubarV : Fin n → ℝ) {V₁ V₂ : Fin n → ℝ} (hV : V₁ ≤ V₂) :
    equityStep C D p β ubarV V₁ ≤ equityStep C D p β ubarV V₂ := fun i ↦ by
  have hshift := shiftedStep_mono hC (driftVec C D p ubarV) hβ
    (show V₁ - ubarV ≤ V₂ - ubarV from sub_le_sub_right hV ubarV) i
  have h1 := congr_fun (equityStep_sub_ubarV C D p β ubarV V₁) i
  have h2 := congr_fun (equityStep_sub_ubarV C D p β ubarV V₂) i
  rw [Pi.sub_apply] at h1 h2
  linarith

/-- The equity dynamical system is monotone: if $V''(0) \le V'(0)$, then $V''(t) \le V'(t)$ for all
$t \ge 0$. -/
theorem equityTraj_mono {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    {β : Fin n → ℝ} (hβ : 0 ≤ β) (ubarV : Fin n → ℝ) {V₁ V₂ : Fin n → ℝ} (hV : V₁ ≤ V₂)
    (t : ℕ) : equityTraj C D p β ubarV V₁ t ≤ equityTraj C D p β ubarV V₂ t := by
  induction t with
  | zero => exact hV
  | succ t ih => exact equityStep_mono hC D p hβ ubarV ih

/-! ### Section III: Preliminary Results -/

/-- If $C \ge 0$, $\beta \ge 0$, and $D p - \beta \ge 0$, then every trajectory of the equity
system starting from $V(0) \ge 0$ satisfies $V(t) \ge 0$ for all $t \ge 0$. -/
theorem equityTraj_nonneg_of_sub_beta_nonneg {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    {β : Fin n → ℝ} (hβ : 0 ≤ β) (ubarV : Fin n → ℝ) (hDp : 0 ≤ D *ᵥ p - β)
    {V₀ : Fin n → ℝ} (hV₀ : 0 ≤ V₀) (t : ℕ) : 0 ≤ equityTraj C D p β ubarV V₀ t := by
  induction t with
  | zero => exact hV₀
  | succ t ih =>
    intro i
    rw [Pi.zero_apply, equityTraj_succ, equityStep_apply]
    have hCV : 0 ≤ (C *ᵥ equityTraj C D p β ubarV V₀ t) i := by
      simpa using mulVec_mono_of_nonneg hC ih i
    have hBphi : β i * phi (equityTraj C D p β ubarV V₀ t - ubarV) i ≤ β i := by
      simpa using failureMatrix_mulVec_phi_le hβ (equityTraj C D p β ubarV V₀ t - ubarV) i
    have hDpi : 0 ≤ (D *ᵥ p) i - β i := hDp i
    linarith

/-- For a threshold vector $\underline{V} > 0$ and nonnegative $C, \beta$, the equity trajectory
satisfies $V(t) \ge 0$ for all $t \ge 0$ and all initial conditions $V(0) \ge 0$ if and only if
$D p - \beta \ge 0$. -/
theorem lemma1_positivity_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    {β : Fin n → ℝ} (hβ : 0 ≤ β) {ubarV : Fin n → ℝ} (hubarV : ∀ i, 0 < ubarV i) :
    (∀ V₀, 0 ≤ V₀ → ∀ t, 0 ≤ equityTraj C D p β ubarV V₀ t) ↔ 0 ≤ D *ᵥ p - β := by
  constructor
  · intro h i
    have h1 := h 0 le_rfl 1 i
    rw [equityTraj_succ, equityTraj_zero, equityStep_apply] at h1
    have hphi : phi ((0 : Fin n → ℝ) - ubarV) i = 1 := by
      rw [phi_apply]
      have hneg : ((0 : Fin n → ℝ) - ubarV) i < 0 := by simp [hubarV i]
      split_ifs; rfl
    rw [hphi, mul_one, mulVec_zero, Pi.zero_apply, zero_add] at h1
    exact h1
  · exact fun hDp V₀ hV₀ t ↦ equityTraj_nonneg_of_sub_beta_nonneg hC D p hβ ubarV hDp hV₀ t

/-- For nonnegative $C$ and $\beta$, the equity trajectory satisfies $V(t) \ge 0$ for all $t \ge 0$,
all initial conditions $V(0) \ge 0$, and all threshold vectors $\underline{V}$ if and only if
$D p - \beta \ge 0$. -/
theorem lemma1_positivity_uniform_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    {β : Fin n → ℝ} (hβ : 0 ≤ β) :
    (∀ ubarV V₀, 0 ≤ V₀ → ∀ t, 0 ≤ equityTraj C D p β ubarV V₀ t) ↔ 0 ≤ D *ᵥ p - β := by
  refine ⟨fun h ↦ (lemma1_positivity_iff hC D p hβ (ubarV := oneVec n)
    (fun _ ↦ zero_lt_one)).mp (h (oneVec n)),
    fun hDp ubarV V₀ hV₀ t ↦ equityTraj_nonneg_of_sub_beta_nonneg hC D p hβ ubarV hDp hV₀ t⟩

/-- Counterexample for Section III Lemma 1 necessity when the threshold positivity assumption
$\underline{V} > 0$ is omitted: for $n = m = 2$, $C = \frac{1}{2}\begin{bmatrix}0 & 1 \\
1 & 0\end{bmatrix}$ ($\det C = -\frac{1}{4} \ne 0$),
$D = \frac{1}{4}\begin{bmatrix}1 & 1 \\ 1 & 1\end{bmatrix} > 0$, $p = \mathbb{1}_2$,
$\beta = \mathbb{1}_2$, and $\underline{V} = 0$, every trajectory starting from $V_0 \ge 0$
remains nonnegative for all $t \in \mathbb{N}$ even though $(Dp - \beta)_i = -\frac{1}{2} < 0$. -/
theorem erratum_lemma1_counterexample :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (p β ubarV : Fin 2 → ℝ),
      IsCrossHoldingMatrix C ∧ C.det ≠ 0 ∧
      (∀ i j, 0 < D i j) ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < β i) ∧ 0 ≤ ubarV ∧
      (∀ V₀, 0 ≤ V₀ → ∀ t, 0 ≤ equityTraj C D p β ubarV V₀ t) ∧
      (∀ i, (D *ᵥ p - β) i < 0) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 / 4 : ℝ), (1 / 4 : ℝ)], ![(1 / 4 : ℝ), (1 / 4 : ℝ)]]
  let p : Fin 2 → ℝ := oneVec 2
  let β : Fin 2 → ℝ := oneVec 2
  let ubarV : Fin 2 → ℝ := 0
  have hC : IsCrossHoldingMatrix C := by
    rw [isCrossHoldingMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [C]
    · fin_cases i <;> norm_num [C]
    · fin_cases j <;> norm_num [C, Fin.sum_univ_two]
  have hdet : C.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [C]
  have hD : ∀ i j, 0 < D i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [D]
  have hDp_eq : ∀ i, (D *ᵥ p) i = 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [D, p, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have htraj : ∀ V₀, 0 ≤ V₀ → ∀ t, 0 ≤ equityTraj C D p β ubarV V₀ t := by
    intro V₀ hV₀ t
    induction t with
    | zero => exact hV₀
    | succ t ih =>
      intro i
      rw [Pi.zero_apply, equityTraj_succ, equityStep_apply]
      have hphi : phi (equityTraj C D p β ubarV V₀ t - ubarV) i = 0 := by
        rw [phi_apply]
        have hnonneg : ¬ (equityTraj C D p β ubarV V₀ t - ubarV) i < 0 := by
          simp only [Pi.sub_apply, ubarV, Pi.zero_apply, sub_zero]
          exact not_lt.mpr (ih i)
        split_ifs; rfl
      have hCV : 0 ≤ (C *ᵥ equityTraj C D p β ubarV V₀ t) i := by
        simpa using mulVec_mono_of_nonneg hC.nonneg ih i
      have hDp : 0 ≤ (D *ᵥ p) i := by rw [hDp_eq i]; norm_num
      rw [hphi, mul_zero, sub_zero]
      exact add_nonneg hCV hDp
  refine ⟨C, D, p, β, ubarV, hC, hdet, hD, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, le_rfl,
    htraj, fun i ↦ ?_⟩
  simp only [Pi.sub_apply, hDp_eq i, β, oneVec_apply]
  norm_num

/-! ### $\ell_1$ Lyapunov Norm, Schur Contraction, and $(I_n - C)^{-1}$ -/

/-- The $\ell_1$ norm $\|x\|_1 = \mathbb{1}_n^\top |x| = \sum_{i=1}^n |x_i|$ on $\mathbb{R}^n$. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, |x i|

theorem l1Norm_def {n : ℕ} (x : Fin n → ℝ) : l1Norm x = ∑ i, |x i| := by rfl

@[simp]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℝ) = 0 := by simp [l1Norm]

theorem l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

theorem abs_apply_le_l1Norm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ l1Norm x :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

@[simp]
theorem l1Norm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : l1Norm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp
    (le_antisymm (h ▸ abs_apply_le_l1Norm x i) (abs_nonneg (x i))), ?_⟩
  rintro rfl; exact l1Norm_zero n

theorem l1Norm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < l1Norm x :=
  lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm ((l1Norm_eq_zero_iff x).not.mpr hx))

@[simp]
theorem l1Norm_neg {n : ℕ} (x : Fin n → ℝ) : l1Norm (-x) = l1Norm x := by simp [l1Norm]

theorem l1Norm_add_le {n : ℕ} (x y : Fin n → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- The $j$-th column sum $(\mathbb{1}_n^\top C)_j = \sum_{i=1}^n C_{ij}$ of a square matrix $C$. -/
def colSum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ := ∑ i, C i j

theorem colSum_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colSum C j = ∑ i, C i j := by rfl

private instance instDecidableNonemptyFin (n : ℕ) : Decidable (Nonempty (Fin n)) :=
  decidable_of_iff (0 < n) Fin.pos_iff_nonempty

/-- The maximum column sum $\max_j \sum_i C_{ij}$ (or $0$ when $n = 0$), which serves as the
$\ell_1$ contraction factor of a cross-holding matrix $C$. -/
noncomputable def contractionRate {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if _ : Nonempty (Fin n) then Finset.univ.sup' Finset.univ_nonempty (colSum C) else 0

theorem colSum_le_contractionRate {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colSum C j ≤ contractionRate C := by
  have hne : Nonempty (Fin n) := ⟨j⟩
  rw [contractionRate]; split_ifs
  exact Finset.le_sup' (colSum C) (Finset.mem_univ j)

theorem contractionRate_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) : 0 ≤ contractionRate C := by
  by_cases hne : Nonempty (Fin n)
  · obtain ⟨j⟩ := hne
    exact le_trans (Finset.sum_nonneg fun i _ ↦ hC i j) (colSum_le_contractionRate C j)
  · rw [contractionRate]; split_ifs; exact le_rfl

theorem contractionRate_lt_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : contractionRate C < 1 := by
  by_cases hne : Nonempty (Fin n)
  · rw [contractionRate]; split_ifs
    rw [Finset.sup'_lt_iff]
    exact fun j _ ↦ hC.colSum_lt_one j
  · rw [contractionRate]; split_ifs; exact zero_lt_one

/-- For any nonnegative matrix $C$, multiplication by $C$ satisfies
$\|C x\|_1 \le \mathrm{contractionRate}(C) \|x\|_1$. -/
theorem l1Norm_mulVec_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (x : Fin n → ℝ) :
    l1Norm (C *ᵥ x) ≤ contractionRate C * l1Norm x := by
  calc
    l1Norm (C *ᵥ x) = ∑ i, |∑ j, C i j * x j| := by rfl
    _ ≤ ∑ i, ∑ j, |C i j * x j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, C i j * |x j| :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hC i j)]
    _ = ∑ j, colSum C j * |x j| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, colSum_def]
    _ ≤ ∑ j, contractionRate C * |x j| :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (colSum_le_contractionRate C j) (abs_nonneg (x j))
    _ = contractionRate C * l1Norm x := by rw [← Finset.mul_sum, l1Norm_def]

/-- For a cross-holding matrix $C$, $\|C x\|_1 < \|x\|_1$ for every nonzero vector $x \ne 0$. -/
theorem l1Norm_mulVec_lt {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {x : Fin n → ℝ} (hx : x ≠ 0) :
    l1Norm (C *ᵥ x) < l1Norm x := by
  calc
    l1Norm (C *ᵥ x) ≤ contractionRate C * l1Norm x := l1Norm_mulVec_le hC.nonneg x
    _ < 1 * l1Norm x :=
      mul_lt_mul_of_pos_right (contractionRate_lt_one hC) (l1Norm_pos_of_ne_zero hx)
    _ = l1Norm x := one_mul _

/-- Iterated multiplication by a nonnegative matrix $C$ satisfies
$\|C^t x\|_1 \le \mathrm{contractionRate}(C)^t \|x\|_1$. -/
theorem l1Norm_pow_mulVec_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (x : Fin n → ℝ) (t : ℕ) :
    l1Norm ((C ^ t) *ᵥ x) ≤ contractionRate C ^ t * l1Norm x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    exact le_trans (l1Norm_mulVec_le hC ((C ^ t) *ᵥ x))
      (mul_le_mul_of_nonneg_left ih (contractionRate_nonneg hC))

/-- Every cross-holding matrix $C$ ($C_{ij} \ge 0$, $C_{ii} = 0$, $\mathbb{1}_n^\top C <
\mathbb{1}_n^\top$) is Schur-stable ($C^t \to 0$ as $t \to \infty$, matching Section III). -/
theorem IsCrossHoldingMatrix.isSchurStable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : C.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hzero : Filter.Tendsto (fun t : ℕ ↦ contractionRate C ^ t * l1Norm (Pi.single j (1 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (contractionRate_nonneg hC.nonneg)
      (contractionRate_lt_one hC)).mul_const (l1Norm (Pi.single j (1 : ℝ)))
  have hbound : ∀ t : ℕ, |(C ^ t) i j| ≤ contractionRate C ^ t * l1Norm (Pi.single j (1 : ℝ)) := by
    intro t
    have hcol : (C ^ t) i j = ((C ^ t) *ᵥ Pi.single j (1 : ℝ)) i := by
      simp [Matrix.mulVec_single]
    rw [hcol]
    exact le_trans (abs_apply_le_l1Norm ((C ^ t) *ᵥ Pi.single j (1 : ℝ)) i)
      (l1Norm_pow_mulVec_le hC.nonneg (Pi.single j (1 : ℝ)) t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hzero.neg) hzero
    (fun t ↦ neg_le_of_abs_le (hbound t)) (fun t ↦ le_of_abs_le (hbound t))

/-- Multiplication by $I_n - C$ is injective when $C$ is a cross-holding matrix. -/
theorem mulVec_one_sub_injective {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : Function.Injective (1 - C).mulVec := by
  intro x y hxy
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hfix : C *ᵥ (x - y) = x - y := by
    have h0 : (1 - C) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  have hlt := l1Norm_mulVec_lt hC hsub
  rw [hfix] at hlt
  exact lt_irrefl _ hlt

/-- For a cross-holding matrix $C$, if $(I_n - C) x \ge 0$, then $x \ge 0$. -/
theorem nonneg_of_one_sub_mulVec_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {x : Fin n → ℝ} (hx : 0 ≤ (1 - C) *ᵥ x) : 0 ≤ x := by
  let z : Fin n → ℝ := fun i ↦ max (-x i) 0
  have hz_nonneg : 0 ≤ z := fun i ↦ le_max_right (-x i) 0
  have hneg_le : -x ≤ z := fun i ↦ le_max_left (-x i) 0
  have hz_le_Cz : z ≤ C *ᵥ z := fun i ↦ by
    have hxi : 0 ≤ x i - (C *ᵥ x) i := by
      have h := hx i
      rwa [Pi.zero_apply, sub_mulVec, one_mulVec, Pi.sub_apply] at h
    have h1 : -x i ≤ (C *ᵥ z) i := by
      calc
        -x i ≤ -(C *ᵥ x) i := by linarith
        _ = (C *ᵥ (-x)) i := by rw [mulVec_neg, Pi.neg_apply]
        _ ≤ (C *ᵥ z) i := mulVec_mono_of_nonneg hC.nonneg hneg_le i
    have h2 : 0 ≤ (C *ᵥ z) i := by simpa using mulVec_mono_of_nonneg hC.nonneg hz_nonneg i
    exact max_le h1 h2
  have hnorm : l1Norm z ≤ l1Norm (C *ᵥ z) := by
    rw [l1Norm_def, l1Norm_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_of_nonneg (hz_nonneg i)]
    exact le_trans (hz_le_Cz i) (le_abs_self _)
  have hz_zero : z = 0 := by
    by_contra hne
    exact not_lt_of_ge hnorm (l1Norm_mulVec_lt hC hne)
  intro i
  exact neg_nonpos.mp (le_trans (hneg_le i) (congr_fun hz_zero i).le)

/-- For a cross-holding matrix $C$, if $(I_n - C) x \ge 0$, then $(I_n - C) x \le x$. -/
theorem one_sub_mulVec_le_of_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {x : Fin n → ℝ} (hx : 0 ≤ (1 - C) *ᵥ x) :
    (1 - C) *ᵥ x ≤ x := fun i ↦ by
  have hCx : 0 ≤ (C *ᵥ x) i := by
    simpa using mulVec_mono_of_nonneg hC.nonneg (nonneg_of_one_sub_mulVec_nonneg hC hx) i
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linarith

/-- For a cross-holding matrix $C$, the matrix $I_n - C$ is invertible (`IsUnit`). -/
theorem isUnit_one_sub_of_isCrossHoldingMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : IsUnit (1 - C) := by
  have hinj : Function.Injective (Matrix.toLin' (1 - C)) := mulVec_one_sub_injective hC
  have hsurj : Function.Surjective (Matrix.toLin' (1 - C)) :=
    LinearMap.injective_iff_surjective.mp hinj
  choose g hg using fun j : Fin n ↦ hsurj (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j)
  refine isUnit_iff_exists_inv.mpr ⟨fun i j ↦ g j i, ?_⟩
  ext i j
  exact congr_fun (hg j) i

theorem isUnit_det_one_sub_of_isCrossHoldingMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : IsUnit (1 - C).det :=
  (isUnit_iff_isUnit_det (1 - C)).mp (isUnit_one_sub_of_isCrossHoldingMatrix hC)

@[simp]
theorem one_sub_mul_inv_one_sub {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : (1 - C) * (1 - C)⁻¹ = 1 :=
  mul_nonsing_inv (1 - C) (isUnit_det_one_sub_of_isCrossHoldingMatrix hC)

@[simp]
theorem inv_one_sub_mul_one_sub {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : (1 - C)⁻¹ * (1 - C) = 1 :=
  nonsing_inv_mul (1 - C) (isUnit_det_one_sub_of_isCrossHoldingMatrix hC)

theorem one_sub_mulVec_inv_one_sub {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (v : Fin n → ℝ) :
    (1 - C) *ᵥ ((1 - C)⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, one_sub_mul_inv_one_sub hC, one_mulVec]

theorem inv_one_sub_mulVec_one_sub {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (v : Fin n → ℝ) :
    (1 - C)⁻¹ *ᵥ ((1 - C) *ᵥ v) = v := by
  rw [mulVec_mulVec, inv_one_sub_mul_one_sub hC, one_mulVec]

/-- For a cross-holding matrix $C$ and $v \ge 0$, we have $(I_n - C)^{-1} v \ge 0$. -/
theorem inv_one_sub_mulVec_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {v : Fin n → ℝ} (hv : 0 ≤ v) :
    0 ≤ (1 - C)⁻¹ *ᵥ v := by
  apply nonneg_of_one_sub_mulVec_nonneg hC
  rwa [one_sub_mulVec_inv_one_sub hC]

/-- For a cross-holding matrix $C$ and $v \ge 0$, we have $v \le (I_n - C)^{-1} v$. -/
theorem le_inv_one_sub_mulVec_of_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {v : Fin n → ℝ} (hv : 0 ≤ v) :
    v ≤ (1 - C)⁻¹ *ᵥ v := by
  have h := one_sub_mulVec_le_of_nonneg hC (x := (1 - C)⁻¹ *ᵥ v)
    (by rwa [one_sub_mulVec_inv_one_sub hC])
  rwa [one_sub_mulVec_inv_one_sub hC] at h

/-- Multiplication by $(I_n - C)^{-1}$ is order-preserving (monotone) when $C$ is a cross-holding
matrix. -/
theorem inv_one_sub_mulVec_mono {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {u v : Fin n → ℝ} (huv : u ≤ v) :
    (1 - C)⁻¹ *ᵥ u ≤ (1 - C)⁻¹ *ᵥ v := by
  have hsub : 0 ≤ (1 - C)⁻¹ *ᵥ (v - u) := inv_one_sub_mulVec_nonneg hC (sub_nonneg.mpr huv)
  rw [mulVec_sub] at hsub
  exact sub_nonneg.mp hsub

/-- For a cross-holding matrix $C$ and strictly positive $v > 0$, $(I_n - C)^{-1} v > 0$. -/
theorem inv_one_sub_mulVec_pos_of_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (i : Fin n) :
    0 < ((1 - C)⁻¹ *ᵥ v) i :=
  lt_of_lt_of_le (hv i) (le_inv_one_sub_mulVec_of_nonneg hC (fun j ↦ le_of_lt (hv j)) i)

/-- For a cross-holding matrix $C$ and strictly negative $v < 0$, $(I_n - C)^{-1} v < 0$. -/
theorem inv_one_sub_mulVec_neg_of_neg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {v : Fin n → ℝ} (hv : ∀ i, v i < 0) (i : Fin n) :
    ((1 - C)⁻¹ *ᵥ v) i < 0 := by
  have hpos : 0 < ((1 - C)⁻¹ *ᵥ (-v)) i :=
    inv_one_sub_mulVec_pos_of_pos hC (fun j ↦ neg_pos.mpr (hv j)) i
  rwa [mulVec_neg, Pi.neg_apply, neg_pos] at hpos

/-! ### Equilibria and Error Dynamics -/

/-- A vector $V \in \mathbb{R}^n$ is an equilibrium point of the equity dynamics if
$C V + D p - B \phi(V - \underline{V}) = V$. -/
def IsEquilibriumV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V : Fin n → ℝ) : Prop :=
  equityStep C D p β ubarV V = V

@[simp, grind =]
theorem isEquilibriumV_iff {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V : Fin n → ℝ) :
    IsEquilibriumV C D p β ubarV V ↔ equityStep C D p β ubarV V = V := by rfl

/-- A vector $x \in \mathbb{R}^n$ is an equilibrium point of the shifted dynamics if
$C x + r - B \phi(x) = x$. -/
def IsEquilibriumX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r β x : Fin n → ℝ) : Prop :=
  shiftedStep C r β x = x

@[simp, grind =]
theorem isEquilibriumX_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r β x : Fin n → ℝ) :
    IsEquilibriumX C r β x ↔ shiftedStep C r β x = x := by rfl

/-- A state $V$ is an equilibrium of the equity dynamics if and only if $x = V - \underline{V}$ is
an equilibrium of the shifted dynamics with drift $r = (C - I_n)\underline{V} + D p$. -/
theorem isEquilibriumV_iff_isEquilibriumX {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V : Fin n → ℝ) :
    IsEquilibriumV C D p β ubarV V ↔
      IsEquilibriumX C (driftVec C D p ubarV) β (V - ubarV) := by
  rw [isEquilibriumV_iff, isEquilibriumX_iff, ← equityStep_sub_ubarV, sub_left_inj]

theorem one_sub_mulVec_of_isEquilibriumX {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {r β x : Fin n → ℝ} (hx : IsEquilibriumX C r β x) :
    (1 - C) *ᵥ x = r - failureMatrix β *ᵥ phi x := by
  rw [isEquilibriumX_iff, shiftedStep_def] at hx
  rw [sub_mulVec, one_mulVec]
  ext i
  have hi := congr_fun hx i
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  linarith

/-- The candidate equilibrium $\overline{V}^{[k]} := (I_n - C)^{-1}(D p - B \phi^{[k]})$ of the
equity dynamics associated with orthant $k$. -/
noncomputable def orthantEquilibriumV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (1 - C)⁻¹ *ᵥ (D *ᵥ p - failureMatrix β *ᵥ phiVec n k)

theorem orthantEquilibriumV_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ) :
    orthantEquilibriumV C D p β k =
      (1 - C)⁻¹ *ᵥ (D *ᵥ p - failureMatrix β *ᵥ phiVec n k) := by rfl

/-- The candidate equilibrium $\overline{x}^{[k]} := (I_n - C)^{-1}(r - B \phi^{[k]})$ of the
shifted state dynamics associated with orthant $k$. -/
noncomputable def orthantEquilibriumX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (1 - C)⁻¹ *ᵥ (r - failureMatrix β *ᵥ phiVec n k)

theorem orthantEquilibriumX_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) :
    orthantEquilibriumX C r β k =
      (1 - C)⁻¹ *ᵥ (r - failureMatrix β *ᵥ phiVec n k) := by rfl

@[simp]
theorem one_sub_mulVec_orthantEquilibriumV {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β : Fin n → ℝ) (k : ℕ) :
    (1 - C) *ᵥ orthantEquilibriumV C D p β k = D *ᵥ p - failureMatrix β *ᵥ phiVec n k :=
  one_sub_mulVec_inv_one_sub hC _

@[simp]
theorem one_sub_mulVec_orthantEquilibriumX {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) (k : ℕ) :
    (1 - C) *ᵥ orthantEquilibriumX C r β k = r - failureMatrix β *ᵥ phiVec n k :=
  one_sub_mulVec_inv_one_sub hC _

/-- The candidate equity equilibrium $\overline{V}^{[k]}$ and shifted equilibrium
$\overline{x}^{[k]}$ are related by $\overline{V}^{[k]} - \underline{V} = \overline{x}^{[k]}$ when
$r = (C - I_n)\underline{V} + D p$. -/
theorem orthantEquilibriumV_sub_ubarV_eq_orthantEquilibriumX {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) (k : ℕ) :
    orthantEquilibriumV C D p β k - ubarV =
      orthantEquilibriumX C (driftVec C D p ubarV) β k := by
  apply mulVec_one_sub_injective hC
  rw [mulVec_sub, one_sub_mulVec_orthantEquilibriumV hC, one_sub_mulVec_orthantEquilibriumX hC]
  ext i
  simp only [Pi.sub_apply, driftVec_apply, sub_mulVec, one_mulVec]
  ring

/-- For a state $x$ in the $k$-th switching regime $\{x \mid \phi(x) = \phi^{[k]}\}$, $x$ is an
equilibrium of the shifted dynamics if and only if $x = \overline{x}^{[k]}$. -/
theorem isEquilibriumX_iff_eq_orthantEquilibriumX {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) {k : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ switchOrthant n k) :
    IsEquilibriumX C r β x ↔ x = orthantEquilibriumX C r β k := by
  rw [mem_switchOrthant_iff] at hx
  constructor
  · intro h
    apply mulVec_one_sub_injective hC
    rw [one_sub_mulVec_of_isEquilibriumX h, hx, one_sub_mulVec_orthantEquilibriumX hC]
  · rintro rfl
    rw [isEquilibriumX_iff, shiftedStep_def, hx]
    have h := one_sub_mulVec_orthantEquilibriumX hC r β k
    rw [sub_mulVec, one_mulVec] at h
    ext i
    have hi := congr_fun h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith

/-- Within the $k$-th switching regime $\{x \mid \phi(x) = \phi^{[k]}\}$, the error
$Y^{[k]} = x - \overline{x}^{[k]}$ evolves according to the linear dynamics
$Y^{[k]}(t + 1) = C Y^{[k]}(t)$. -/
theorem shiftedStep_sub_orthantEquilibriumX {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) {k : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ switchOrthant n k) :
    shiftedStep C r β x - orthantEquilibriumX C r β k =
      C *ᵥ (x - orthantEquilibriumX C r β k) := by
  rw [mem_switchOrthant_iff] at hx
  have hbar := one_sub_mulVec_orthantEquilibriumX hC r β k
  rw [sub_mulVec, one_mulVec] at hbar
  rw [shiftedStep_def, hx, mulVec_sub]
  ext i
  have hi := congr_fun hbar i
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  linarith

/-- If a trajectory $x(s)$ remains in the $k$-th switching regime for all $0 \le s < t$, then
$x(t) - \overline{x}^{[k]} = C^t (x(0) - \overline{x}^{[k]})$. -/
theorem shiftedTraj_sub_orthantEquilibriumX_of_forall_mem {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β x₀ : Fin n → ℝ) {k t : ℕ}
    (hmem : ∀ s < t, shiftedTraj C r β x₀ s ∈ switchOrthant n k) :
    shiftedTraj C r β x₀ t - orthantEquilibriumX C r β k =
      (C ^ t) *ᵥ (x₀ - orthantEquilibriumX C r β k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [shiftedTraj_succ,
      shiftedStep_sub_orthantEquilibriumX hC r β (hmem t (Nat.lt_succ_self t)),
      ih (fun s hs ↦ hmem s (Nat.lt_succ_of_lt hs)), pow_succ', ← mulVec_mulVec]

/-! ### Local Asymptotic Stability of Interior Equilibria -/

private lemma mem_openOrthant_of_l1Norm_sub_lt {n k : ℕ} {xbar y : Fin n → ℝ}
    (hxbar : xbar ∈ openOrthant n k) {i : Fin n}
    (hlt : l1Norm (y - xbar) < (signDiag n k *ᵥ xbar) i) :
    0 < (signDiag n k *ᵥ y) i := by
  have hdiff : |(signDiag n k *ᵥ y) i - (signDiag n k *ᵥ xbar) i| ≤ l1Norm (y - xbar) := by
    rw [signDiag_mulVec_apply, signDiag_mulVec_apply, ← mul_sub, abs_mul]
    have habs : |1 - 2 * phiVec n k i| = 1 := by
      rcases phiVec_apply_eq_zero_or_one n k i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    rw [habs, one_mul]
    exact abs_apply_le_l1Norm (y - xbar) i
  have hle : (signDiag n k *ᵥ xbar) i - (signDiag n k *ᵥ y) i ≤ l1Norm (y - xbar) := by
    rw [abs_sub_comm] at hdiff
    exact le_trans (le_abs_self _) hdiff
  have hpos := hxbar i
  linarith

/-- Any equilibrium $\overline{x}^{[k]}$ in the open interior of $\mathcal{X}^k$ is locally
asymptotically stable: there exists $\delta > 0$ such that every trajectory starting within
$\ell_1$-distance $\delta$ of $\overline{x}^{[k]}$ remains in the open orthant
$\mathrm{int}(\mathcal{X}^k)$, contracts exponentially in the $\ell_1$ Lyapunov norm, and converges
to $\overline{x}^{[k]}$ as $t \to \infty$. -/
theorem lemma2_locally_asymptotically_stable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) (k : ℕ)
    (hxbar : orthantEquilibriumX C r β k ∈ openOrthant n k) :
    ∃ δ > 0, ∀ x₀, l1Norm (x₀ - orthantEquilibriumX C r β k) < δ →
      (∀ t, shiftedTraj C r β x₀ t ∈ openOrthant n k) ∧
      (∀ t, l1Norm (shiftedTraj C r β x₀ t - orthantEquilibriumX C r β k) ≤
        contractionRate C ^ t * l1Norm (x₀ - orthantEquilibriumX C r β k)) ∧
      Filter.Tendsto (fun t ↦ shiftedTraj C r β x₀ t) Filter.atTop
        (nhds (orthantEquilibriumX C r β k)) := by
  let xbar := orthantEquilibriumX C r β k
  by_cases hne : Nonempty (Fin n)
  · let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (signDiag n k *ᵥ xbar) i)
    have hδ_pos : 0 < δ := by
      dsimp [δ]; rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hxbar i
    have hδ_le : ∀ i, δ ≤ (signDiag n k *ᵥ xbar) i := fun i ↦
      Finset.inf'_le _ (Finset.mem_univ i)
    refine ⟨δ, hδ_pos, fun x₀ hx₀ ↦ ?_⟩
    have hopen_of_le : ∀ {y : Fin n → ℝ} {t : ℕ},
        l1Norm (y - xbar) ≤ contractionRate C ^ t * l1Norm (x₀ - xbar) →
        y ∈ openOrthant n k := by
      intro y t hy i
      have hpow : contractionRate C ^ t ≤ 1 :=
        pow_le_one₀ (contractionRate_nonneg hC.nonneg) (le_of_lt (contractionRate_lt_one hC))
      have hlt : l1Norm (y - xbar) < δ := by
        calc
          l1Norm (y - xbar) ≤ contractionRate C ^ t * l1Norm (x₀ - xbar) := hy
          _ ≤ 1 * l1Norm (x₀ - xbar) :=
            mul_le_mul_of_nonneg_right hpow (l1Norm_nonneg (x₀ - xbar))
          _ = l1Norm (x₀ - xbar) := one_mul _
          _ < δ := hx₀
      exact mem_openOrthant_of_l1Norm_sub_lt hxbar (lt_of_lt_of_le hlt (hδ_le i))
    have hbound : ∀ t,
        l1Norm (shiftedTraj C r β x₀ t - xbar) ≤
          contractionRate C ^ t * l1Norm (x₀ - xbar) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hmem_switch : shiftedTraj C r β x₀ t ∈ switchOrthant n k :=
          openOrthant_subset_switchOrthant n k (hopen_of_le ih)
        rw [shiftedTraj_succ, shiftedStep_sub_orthantEquilibriumX hC r β hmem_switch,
          pow_succ', mul_assoc]
        exact le_trans (l1Norm_mulVec_le hC.nonneg _)
          (mul_le_mul_of_nonneg_left ih (contractionRate_nonneg hC.nonneg))
    refine ⟨fun t ↦ hopen_of_le (hbound t), hbound, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    have hzero : Filter.Tendsto (fun t ↦ contractionRate C ^ t * l1Norm (x₀ - xbar))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (contractionRate_nonneg hC.nonneg)
        (contractionRate_lt_one hC)).mul_const (l1Norm (x₀ - xbar))
    have hsub_zero : Filter.Tendsto (fun t ↦ shiftedTraj C r β x₀ t i - xbar i)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hzero.neg) hzero
        (fun t ↦ neg_le_of_abs_le
          (le_trans (abs_apply_le_l1Norm (shiftedTraj C r β x₀ t - xbar) i) (hbound t)))
        (fun t ↦ le_of_abs_le
          (le_trans (abs_apply_le_l1Norm (shiftedTraj C r β x₀ t - xbar) i) (hbound t)))
    simpa using hsub_zero.add_const (xbar i)
  · have hEmpty : IsEmpty (Fin n) := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, fun x₀ _ ↦ ⟨fun _ i ↦ hEmpty.elim i, fun t ↦ ?_,
      tendsto_pi_nhds.mpr fun i ↦ hEmpty.elim i⟩⟩
    have h1 : l1Norm (shiftedTraj C r β x₀ t - xbar) = 0 := by simp [l1Norm]
    have h2 : l1Norm (x₀ - xbar) = 0 := by simp [l1Norm]
    rw [h1, h2, mul_zero]

/-- Explicit Lyapunov-stability and local-attractivity formulation of Section III Lemma 2 for
any equilibrium $\overline{x}$ in the open interior of $\mathcal{X}^k$. -/
theorem lemma2_locally_asymptotically_stable_of_isEquilibriumX {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ)
    {k : ℕ} {xbar : Fin n → ℝ} (heq : IsEquilibriumX C r β xbar)
    (hxbar : xbar ∈ openOrthant n k) :
    (∀ ε > 0, ∃ δ > 0, ∀ x₀, l1Norm (x₀ - xbar) < δ →
      ∀ t, l1Norm (shiftedTraj C r β x₀ t - xbar) < ε) ∧
    (∃ δ > 0, ∀ x₀, l1Norm (x₀ - xbar) < δ →
      Filter.Tendsto (fun t ↦ shiftedTraj C r β x₀ t) Filter.atTop (nhds xbar)) := by
  have hxbar_eq : xbar = orthantEquilibriumX C r β k :=
    (isEquilibriumX_iff_eq_orthantEquilibriumX hC r β
      (openOrthant_subset_switchOrthant n k hxbar)).mp heq
  subst hxbar_eq
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := lemma2_locally_asymptotically_stable hC r β k hxbar
  refine ⟨fun ε hε ↦ ⟨min δ₀ ε, lt_min hδ₀_pos hε, fun x₀ hx₀ t ↦ ?_⟩,
    ⟨δ₀, hδ₀_pos, fun x₀ hx₀ ↦ (hδ₀ x₀ hx₀).2.2⟩⟩
  have hle := (hδ₀ x₀ (lt_of_lt_of_le hx₀ (min_le_left _ _))).2.1 t
  have hpow : contractionRate C ^ t ≤ 1 :=
    pow_le_one₀ (contractionRate_nonneg hC.nonneg) (contractionRate_lt_one hC).le
  calc
    l1Norm (shiftedTraj C r β x₀ t - orthantEquilibriumX C r β k)
        ≤ contractionRate C ^ t * l1Norm (x₀ - orthantEquilibriumX C r β k) := hle
    _ ≤ 1 * l1Norm (x₀ - orthantEquilibriumX C r β k) :=
        mul_le_mul_of_nonneg_right hpow (l1Norm_nonneg _)
    _ = l1Norm (x₀ - orthantEquilibriumX C r β k) := one_mul _
    _ < min δ₀ ε := hx₀
    _ ≤ ε := min_le_right _ _

/-! ### Existence and Uniqueness of Equilibria in Orthants -/

/-- In each switching regime $\{x \mid \phi(x) = \phi^{[k]}\}$, there exists at most one
equilibrium of the shifted state dynamics. -/
theorem lemma3_unique_in_orthant {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {r β : Fin n → ℝ} {k : ℕ} {x₁ x₂ : Fin n → ℝ}
    (hx₁ : x₁ ∈ switchOrthant n k) (hx₂ : x₂ ∈ switchOrthant n k)
    (heq₁ : IsEquilibriumX C r β x₁) (heq₂ : IsEquilibriumX C r β x₂) : x₁ = x₂ := by
  rw [(isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hx₁).mp heq₁,
    (isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hx₂).mp heq₂]

/-- In each open orthant $\mathrm{int}(\mathcal{X}^k)$, there exists at most one equilibrium of the
shifted state dynamics. -/
theorem lemma3_unique_in_openOrthant {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {r β : Fin n → ℝ} {k : ℕ} {x₁ x₂ : Fin n → ℝ}
    (hx₁ : x₁ ∈ openOrthant n k) (hx₂ : x₂ ∈ openOrthant n k)
    (heq₁ : IsEquilibriumX C r β x₁) (heq₂ : IsEquilibriumX C r β x₂) : x₁ = x₂ :=
  lemma3_unique_in_orthant hC (openOrthant_subset_switchOrthant n k hx₁)
    (openOrthant_subset_switchOrthant n k hx₂) heq₁ heq₂

/-- There exists a nonnegative equilibrium point $\bar{x} \ge 0$ of the shifted dynamics if and
only if $(I_n - C)^{-1} r \ge 0$. -/
theorem lemma3_item1_exists_nonneg_equilibrium_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) :
    (∃ x, 0 ≤ x ∧ IsEquilibriumX C r β x) ↔ 0 ≤ (1 - C)⁻¹ *ᵥ r := by
  have horth0 : orthantEquilibriumX C r β 0 = (1 - C)⁻¹ *ᵥ r := by simp [orthantEquilibriumX]
  constructor
  · rintro ⟨x, hx, heq⟩
    have hmem : x ∈ switchOrthant n 0 := by
      rwa [mem_switchOrthant_iff, phiVec_zero, phi_eq_zero_iff]
    rwa [(isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hmem).mp heq, horth0] at hx
  · intro hr
    have hmem : (1 - C)⁻¹ *ᵥ r ∈ switchOrthant n 0 := by
      rwa [mem_switchOrthant_iff, phiVec_zero, phi_eq_zero_iff]
    exact ⟨(1 - C)⁻¹ *ᵥ r, hr,
      (isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hmem).mpr horth0.symm⟩

/-- If $\beta \ge 0$ and $(I_n - C)^{-1}(r - \beta) \ge 0$, then $(I_n - C)^{-1} r \ge 0$ is an
equilibrium point of the shifted dynamics and is the unique equilibrium across all of
$\mathbb{R}^n$. -/
theorem lemma3_item2_unique_nonneg_equilibrium {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (hcond : 0 ≤ (1 - C)⁻¹ *ᵥ (r - β)) :
    0 ≤ (1 - C)⁻¹ *ᵥ r ∧
      IsEquilibriumX C r β ((1 - C)⁻¹ *ᵥ r) ∧
      ∀ x, IsEquilibriumX C r β x → x = (1 - C)⁻¹ *ᵥ r := by
  have hr_nonneg : 0 ≤ (1 - C)⁻¹ *ᵥ r :=
    le_trans hcond (inv_one_sub_mulVec_mono hC (sub_le_self r hβ))
  have horth0 : orthantEquilibriumX C r β 0 = (1 - C)⁻¹ *ᵥ r := by simp [orthantEquilibriumX]
  have hmem0 : (1 - C)⁻¹ *ᵥ r ∈ switchOrthant n 0 := by
    rwa [mem_switchOrthant_iff, phiVec_zero, phi_eq_zero_iff]
  refine ⟨hr_nonneg, (isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hmem0).mpr horth0.symm,
    fun x hx ↦ ?_⟩
  have hle : r - β ≤ (1 - C) *ᵥ x := by
    rw [one_sub_mulVec_of_isEquilibriumX hx]
    exact sub_le_sub_left (failureMatrix_mulVec_phi_le hβ x) r
  have hx_nonneg : 0 ≤ x := by
    have hmono := inv_one_sub_mulVec_mono hC hle
    rw [inv_one_sub_mulVec_one_sub hC] at hmono
    exact le_trans hcond hmono
  have hx_mem : x ∈ switchOrthant n 0 := by
    rwa [mem_switchOrthant_iff, phiVec_zero, phi_eq_zero_iff]
  rw [(isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hx_mem).mp hx, horth0]

/-- There exists a strictly negative equilibrium point $\bar{x} < 0$ of the shifted dynamics if and
only if $(I_n - C)^{-1}(r - \beta) < 0$. -/
theorem lemma3_item3_exists_neg_equilibrium_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) :
    (∃ x, (∀ i, x i < 0) ∧ IsEquilibriumX C r β x) ↔
      ∀ i, ((1 - C)⁻¹ *ᵥ (r - β)) i < 0 := by
  have horth : orthantEquilibriumX C r β (2 ^ n - 1) = (1 - C)⁻¹ *ᵥ (r - β) := by
    simp [orthantEquilibriumX]
  constructor
  · rintro ⟨x, hx, heq⟩
    have hmem : x ∈ switchOrthant n (2 ^ n - 1) := by
      rwa [mem_switchOrthant_iff, phiVec_two_pow_sub_one, phi_eq_oneVec_iff]
    rwa [(isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hmem).mp heq, horth] at hx
  · intro hr
    have hmem : (1 - C)⁻¹ *ᵥ (r - β) ∈ switchOrthant n (2 ^ n - 1) := by
      rwa [mem_switchOrthant_iff, phiVec_two_pow_sub_one, phi_eq_oneVec_iff]
    exact ⟨(1 - C)⁻¹ *ᵥ (r - β), hr,
      (isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hmem).mpr horth.symm⟩

/-- If $\beta \ge 0$ and $(I_n - C)^{-1} r < 0$, then $(I_n - C)^{-1}(r - \beta) < 0$ is an
equilibrium point of the shifted dynamics and is the unique equilibrium across all of
$\mathbb{R}^n$. -/
theorem lemma3_item4_unique_neg_equilibrium {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    (hcond : ∀ i, ((1 - C)⁻¹ *ᵥ r) i < 0) :
    (∀ i, ((1 - C)⁻¹ *ᵥ (r - β)) i < 0) ∧
      IsEquilibriumX C r β ((1 - C)⁻¹ *ᵥ (r - β)) ∧
      ∀ x, IsEquilibriumX C r β x → x = (1 - C)⁻¹ *ᵥ (r - β) := by
  have hr_le : (1 - C)⁻¹ *ᵥ (r - β) ≤ (1 - C)⁻¹ *ᵥ r :=
    inv_one_sub_mulVec_mono hC (sub_le_self r hβ)
  have hr_neg : ∀ i, ((1 - C)⁻¹ *ᵥ (r - β)) i < 0 := fun i ↦ lt_of_le_of_lt (hr_le i) (hcond i)
  have horth : orthantEquilibriumX C r β (2 ^ n - 1) = (1 - C)⁻¹ *ᵥ (r - β) := by
    simp [orthantEquilibriumX]
  have hmem : (1 - C)⁻¹ *ᵥ (r - β) ∈ switchOrthant n (2 ^ n - 1) := by
    rwa [mem_switchOrthant_iff, phiVec_two_pow_sub_one, phi_eq_oneVec_iff]
  refine ⟨hr_neg, (isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hmem).mpr horth.symm,
    fun x hx ↦ ?_⟩
  have hle : (1 - C) *ᵥ x ≤ r := by
    rw [one_sub_mulVec_of_isEquilibriumX hx]
    exact sub_le_self r (failureMatrix_mulVec_phi_nonneg hβ x)
  have hx_neg : ∀ i, x i < 0 := by
    have hmono := inv_one_sub_mulVec_mono hC hle
    rw [inv_one_sub_mulVec_one_sub hC] at hmono
    exact fun i ↦ lt_of_le_of_lt (hmono i) (hcond i)
  have hx_mem : x ∈ switchOrthant n (2 ^ n - 1) := by
    rwa [mem_switchOrthant_iff, phiVec_two_pow_sub_one, phi_eq_oneVec_iff]
  rw [(isEquilibriumX_iff_eq_orthantEquilibriumX hC r β hx_mem).mp hx, horth]

attribute [nolint defsWithUnderscore]
  zeroVec oneVec phi phiVec signDiag closedOrthant openOrthant switchOrthant
  IsCrossHoldingMatrix failureMatrix equityStep equityTraj driftVec shiftedStep shiftedTraj
  l1Norm colSum contractionRate IsEquilibriumV IsEquilibriumX orthantEquilibriumV
  orthantEquilibriumX

end Papers.arxiv_2501_12156
