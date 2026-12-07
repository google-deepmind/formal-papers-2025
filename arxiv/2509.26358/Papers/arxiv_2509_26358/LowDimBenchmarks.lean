module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang,
   "HANN: Homotopy auxiliary neural network for solving nonlinear algebraic equations",
   arXiv:2509.26358 (v2), https://arxiv.org/abs/2509.26358. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-Dimensional Transcendental Benchmark Systems

This module formalizes and proves under standard Lean axioms the exact root-counting,
simplicity, homotopy boundary, symmetry, regularity, and periodic family characterizations for the
one-dimensional and two-dimensional nonlinear transcendental benchmark equations studied in
Ling-Zhe Zai, Lei-Lei Guo, and Zhi-Yong Zhang, *"HANN: Homotopy auxiliary neural network for
solving nonlinear algebraic equations"*, arXiv:2509.26358v2.

## Main declarations

* `Papers.arxiv_2509_26358.singleEqF`, `Papers.arxiv_2509_26358.singleEqDomain`,
  `Papers.arxiv_2509_26358.singleEqSys`, `Papers.arxiv_2509_26358.singleEqHomotopy`:
  the scalar benchmark equation $f(x) = 1/x - \sin x + 1$ on $(-40, 0)$, its one-dimensional
  Euclidean wrapper, and its auxiliary homotopy model.
* `Papers.arxiv_2509_26358.finite_singleEq_solutions`,
  `Papers.arxiv_2509_26358.ncard_singleEq_solutions_eq_thirteen`,
  `Papers.arxiv_2509_26358.deriv_singleEqF_ne_zero_of_root`,
  `Papers.arxiv_2509_26358.isolated_singleEqF_of_root`:
  finiteness, exact cardinality `13`, simplicity (`f'(r) ≠ 0`), and topological isolation of all
  roots of $1/x - \sin x + 1 = 0$ in $(-40, 0)$.
* `Papers.arxiv_2509_26358.equidistantMidpoint`, `Papers.arxiv_2509_26358.withinThreshold`:
  equidistant sub-interval midpoint initialization and absolute-difference clustering predicate.
* `Papers.arxiv_2509_26358.absValueSys`, `Papers.arxiv_2509_26358.absValueBox`,
  `Papers.arxiv_2509_26358.absSolPos`, `Papers.arxiv_2509_26358.absSolNeg`,
  `Papers.arxiv_2509_26358.absValueHomotopy`:
  the two-dimensional system involving $|x - y|$ on $[-15, 15]^2$, its exact root pair
  $(\pm 1/2, \mp 1/2)$, homotopy endpoints, diagonal equidistance, and diagonal
  non-differentiability (`not_differentiableAt_absValueSys_snd_of_diag`).
* `Papers.arxiv_2509_26358.trigKinematicsSys`, `Papers.arxiv_2509_26358.trigKinematicsBox`,
  `Papers.arxiv_2509_26358.trigScalarAux`:
  the inverse-kinematics trigonometric system on $[-5, 5]^2$, diagonal $\pi$-periodicity,
  sum-difference trigonometric reduction, exact two-root theorem for the auxiliary scalar equation,
  exact box root count `5` (`ncard_trigKinematicsSys_in_box_eq_five`), and global infinitude of
  solutions (`infinite_trigKinematicsSys_solutions`).

## Source correspondence

* Subsection 3.1 (`HANN0723.tex`, lines 205–278, equations `\label{exa-1}` and
  `\label{exa-1-homo}`): `singleEqF`, `singleEqDomain`, `singleEqSys`, `singleEqHomotopy`,
  `equidistantMidpoint`, `withinThreshold`, `finite_singleEq_solutions`,
  `ncard_singleEq_solutions_eq_thirteen`, `deriv_singleEqF_ne_zero_of_root`.
* Subsection 3.2.1 (`HANN0723.tex`, lines 281–360, equations `\label{example-2}` and
  `\label{example-2-homo}`): `absValueSys`, `absValueBox`, `absSolPos`, `absSolNeg`,
  `absValueHomotopy`, `absValueSys_eq_zero_iff`, `ncard_absValueSys_solutions_eq_two`,
  `dist_absSolPos_eq_dist_absSolNeg_of_diag`, `not_differentiableAt_absValueSys_snd_of_diag`.
* Subsection 3.2.2 (`HANN0723.tex`, lines 381–448, equation `\label{example-3}`):
  `trigKinematicsSys`, `trigKinematicsBox`, `trigKinematicsSys_periodic_diag`,
  `trigKinematicsSys_eq_zero_iff`, `trigScalarAux`, `ncard_trigKinematicsSys_in_box_eq_five`,
  `infinite_trigKinematicsSys_solutions`.

## Formalization Notes

None in Subsections 3.1–3.2 (the sign difference $(t - 1)$ vs $(1 - t)$ between equation
`\label{h-model}` and equations `\label{exa-1-homo}` / `\label{example-2-homo}` is analyzed in
`Methods.lean`).
-/

public section

namespace Papers.arxiv_2509_26358

/-! ### Single Transcendental Equation on `(-40, 0)` -/

/-- The scalar benchmark function $f(x) = 1/x - \sin x + 1$. -/
noncomputable def singleEqF (x : ℝ) : ℝ :=
  1 / x - Real.sin x + 1

/-- Unfolding identity for `singleEqF`. -/
@[grind =]
theorem singleEqF_def (x : ℝ) : singleEqF x = 1 / x - Real.sin x + 1 := by rfl

/-- Evaluation formula for `singleEqF`. -/
@[grind =]
theorem singleEqF_apply (x : ℝ) : singleEqF x = 1 / x - Real.sin x + 1 := by rfl

/-- The open interval $(-40, 0)$ on which $f(x) = 1/x - \sin x + 1$ is nonsingular and studied. -/
def singleEqDomain : Set ℝ := Set.Ioo (-40) 0

/-- Unfolding identity for `singleEqDomain`. -/
theorem singleEqDomain_def : singleEqDomain = Set.Ioo (-40) 0 := by rfl

/-- Membership characterization for `singleEqDomain`. -/
@[simp, grind =]
theorem mem_singleEqDomain_iff {x : ℝ} : x ∈ singleEqDomain ↔ -40 < x ∧ x < 0 := by rfl

/-- Every point of `singleEqDomain` is nonzero, guarding division in `singleEqF`. -/
theorem ne_zero_of_mem_singleEqDomain {x : ℝ} (hx : x ∈ singleEqDomain) : x ≠ 0 :=
  ne_of_lt hx.2

/-- One-dimensional Euclidean system wrapper for `singleEqF`. -/
noncomputable def singleEqSys (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (singleEqF (x.ofLp 0))

/-- Unfolding identity for `singleEqSys`. -/
theorem singleEqSys_def (x : EuclideanSpace ℝ (Fin 1)) :
    singleEqSys x = EuclideanSpace.single 0 (singleEqF (x.ofLp 0)) := by rfl

/-- Coordinate evaluation of `singleEqSys` at `0 : Fin 1`. -/
@[simp, grind =]
theorem singleEqSys_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    (singleEqSys x).ofLp 0 = singleEqF (x.ofLp 0) := by simp [singleEqSys]

/-- Zero-locus equivalence between `singleEqSys` and `singleEqF`. -/
@[simp, grind =]
theorem singleEqSys_eq_zero_iff (x : EuclideanSpace ℝ (Fin 1)) :
    singleEqSys x = 0 ↔ singleEqF (x.ofLp 0) = 0 := by
  refine ⟨fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h,
    fun h ↦ ?_⟩
  ext i; fin_cases i; simp [singleEqSys, h]

/-- Auxiliary homotopy
$H(x, t) = t(1/x - \sin x + 1) + \gamma(1 - t)(1/x - \sin x - 1/x_0 + \sin x_0)$ for the single
transcendental benchmark equation. -/
noncomputable def singleEqHomotopy (x₀ γ x t : ℝ) : ℝ :=
  t * (1 / x - Real.sin x + 1) + γ * (1 - t) * (1 / x - Real.sin x - 1 / x₀ + Real.sin x₀)

/-- Unfolding identity for `singleEqHomotopy`. -/
theorem singleEqHomotopy_def (x₀ γ x t : ℝ) :
    singleEqHomotopy x₀ γ x t =
      t * (1 / x - Real.sin x + 1) +
        γ * (1 - t) * (1 / x - Real.sin x - 1 / x₀ + Real.sin x₀) := by
  rfl

/-- Starting expression of `singleEqHomotopy` at $t = 0$. -/
theorem singleEqHomotopy_zero (x₀ γ x : ℝ) :
    singleEqHomotopy x₀ γ x 0 = γ * (1 / x - Real.sin x - 1 / x₀ + Real.sin x₀) := by
  simp [singleEqHomotopy]

/-- Starting condition $H(x_0, 0) = 0$ for `singleEqHomotopy`. -/
@[simp, grind =]
theorem singleEqHomotopy_at_zero (x₀ γ : ℝ) : singleEqHomotopy x₀ γ x₀ 0 = 0 := by
  unfold singleEqHomotopy
  ring

/-- Target endpoint $H(x, 1) = f(x)$ for `singleEqHomotopy`. -/
@[simp, grind =]
theorem singleEqHomotopy_at_one (x₀ γ x : ℝ) : singleEqHomotopy x₀ γ x 1 = singleEqF x := by
  simp [singleEqHomotopy, singleEqF]

/-- Midpoint of the $j$-th sub-interval ($0 \le j < M$) when partitioning $(a, b)$ into $M$
equidistant sub-intervals. -/
noncomputable def equidistantMidpoint (a b : ℝ) (M j : ℕ) : ℝ :=
  a + ((j : ℝ) + 1 / 2) * ((b - a) / (M : ℝ))

/-- Unfolding identity for `equidistantMidpoint`. -/
theorem equidistantMidpoint_def (a b : ℝ) (M j : ℕ) :
    equidistantMidpoint a b M j = a + ((j : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)) := by
  rfl

/-- Every equidistant sub-interval midpoint lies strictly inside $(a, b)$ when $a < b$ and
$j < M$. -/
theorem equidistantMidpoint_mem_Ioo {a b : ℝ} {M j : ℕ} (hab : a < b) (hj : j < M) :
    equidistantMidpoint a b M j ∈ Set.Ioo a b := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hjle : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hstep : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) hMpos
  refine ⟨?_, ?_⟩ <;> unfold equidistantMidpoint
  · linarith [mul_pos (show (0 : ℝ) < (j : ℝ) + 1 / 2 by positivity) hstep]
  · have hlt := mul_lt_mul_of_pos_right (show (j : ℝ) + 1 / 2 < (M : ℝ) by linarith) hstep
    linarith [mul_div_cancel₀ (b - a) hMpos.ne']

/-- Every equidistant midpoint of $(-40, 0)$ lies in `singleEqDomain`. -/
theorem equidistantMidpoint_mem_singleEqDomain {M j : ℕ} (hj : j < M) :
    equidistantMidpoint (-40) 0 M j ∈ singleEqDomain :=
  equidistantMidpoint_mem_Ioo (by norm_num) hj

/-- Threshold proximity relation $|x - y| < \tau$ used to cluster learned approximations of the
same isolated root. -/
def withinThreshold (τ x y : ℝ) : Prop :=
  |x - y| < τ

/-- Unfolding identity for `withinThreshold`. -/
theorem withinThreshold_def (τ x y : ℝ) : withinThreshold τ x y = (|x - y| < τ) := by
  rfl

/-- Equivalence characterization of `withinThreshold`. -/
@[simp, grind =]
theorem withinThreshold_iff {τ x y : ℝ} : withinThreshold τ x y ↔ |x - y| < τ := by
  rfl

/-- Reflexivity of `withinThreshold` for positive threshold $\tau > 0$. -/
theorem withinThreshold_refl {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : withinThreshold τ x x := by
  simpa [withinThreshold] using hτ

/-- Symmetry of `withinThreshold`. -/
theorem withinThreshold_symm {τ x y : ℝ} : withinThreshold τ x y ↔ withinThreshold τ y x := by
  simp [withinThreshold, abs_sub_comm]

/-! #### Derivative and Root-Counting Blueprint for `singleEqF` -/

/-- Derivative of `singleEqF` at any nonzero $x \in \mathbb{R}$. -/
theorem hasDerivAt_singleEqF {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt singleEqF (-1 / x ^ 2 - Real.cos x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have h2 : HasDerivAt singleEqF (-(x ^ 2)⁻¹ - Real.cos x + 0) x :=
    HasDerivAt.add (HasDerivAt.sub h1 (Real.hasDerivAt_sin x)) (hasDerivAt_const x (1 : ℝ))
  convert h2 using 1
  ring

/-- Formula for `deriv singleEqF x` when $x \neq 0$. -/
theorem deriv_singleEqF {x : ℝ} (hx : x ≠ 0) :
    deriv singleEqF x = -1 / x ^ 2 - Real.cos x :=
  (hasDerivAt_singleEqF hx).deriv

private theorem continuousOn_singleEqF_of_notMem {s : Set ℝ} (hs : (0 : ℝ) ∉ s) :
    ContinuousOn singleEqF s := fun _ hx ↦
  (hasDerivAt_singleEqF fun h ↦ hs (h ▸ hx)).continuousAt.continuousWithinAt

private noncomputable def singleEqFDeriv (x : ℝ) : ℝ :=
  -1 / x ^ 2 - Real.cos x

private theorem hasDerivAt_singleEqFDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt singleEqFDeriv (2 / x ^ 3 + Real.sin x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ -1 / y ^ 2) (-(-(2 * x ^ (2 - 1)) / (x ^ 2) ^ 2)) x := by
    have h0 := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).neg
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [neg_div, one_div])
  have hsub : HasDerivAt singleEqFDeriv
      (-(-(2 * x ^ (2 - 1)) / (x ^ 2) ^ 2) - -Real.sin x) x :=
    HasDerivAt.sub hpow (Real.hasDerivAt_cos x)
  convert hsub using 1
  field_simp [hx]
  ring

private noncomputable def cycA (k : ℕ) : ℝ := -(4 * (k : ℝ) + 1) * (Real.pi / 2)
private noncomputable def cycB (k : ℕ) : ℝ := -(4 * (k : ℝ) - 1) * (Real.pi / 2)
private noncomputable def cycM (k : ℕ) : ℝ := cycB k + Real.pi / 3
private noncomputable def cycC (k : ℕ) : ℝ := -(2 * (k : ℝ) - 1) * Real.pi
private noncomputable def cycD (k : ℕ) : ℝ := -(4 * (k : ℝ) - 3) * (Real.pi / 2)

private theorem pi_bounds_aux : -13 * Real.pi < -40 ∧ -40 < -25 * (Real.pi / 2) :=
  ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

private theorem cyc_endpoints_order (k : ℕ) :
    cycA k < cycB k ∧ cycB k < cycM k ∧ cycM k < cycC k ∧ cycC k < cycD k := by
  have hpi := Real.pi_pos
  unfold cycM cycA cycB cycC cycD
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem cycD_succ (k : ℕ) : cycD (k + 1) = cycA k := by
  unfold cycD cycA; push_cast; ring

private theorem cycD_le_neg_pi_div_two {k : ℕ} (hk : 1 ≤ k) : cycD k ≤ -(Real.pi / 2) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  unfold cycD; nlinarith [Real.pi_pos]

private theorem cycC_le_neg_pi {k : ℕ} (hk : 1 ≤ k) : cycC k ≤ -Real.pi := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  unfold cycC; nlinarith [Real.pi_pos]

private theorem cycM_lt_neg_three {k : ℕ} (hk : 1 ≤ k) : cycM k < -3 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  unfold cycM cycB; nlinarith [Real.pi_gt_d4]

private theorem cycA_lt_neg_one {k : ℕ} (hk : 1 ≤ k) : cycA k < -1 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  unfold cycA; nlinarith [Real.pi_gt_d4]

private theorem one_add_inv_pos_of_lt_neg_one {x : ℝ} (hx : x < -1) : 0 < 1 + 1 / x := by
  have hx0 : x < 0 := by linarith
  have hxeq : 1 + 1 / x = (x + 1) / x := by field_simp [hx0.ne]
  rw [hxeq]
  exact div_pos_of_neg_of_neg (by linarith) hx0

private theorem inv_gt_neg_third_of_lt_neg_three {x : ℝ} (hx : x < -3) : -1 / 3 < 1 / x := by
  have hx0 : x < 0 := by linarith
  have hpos : 0 < (x + 3) / (3 * x) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have heq : 1 / x - (-1 / 3) = (x + 3) / (3 * x) := by field_simp [hx0.ne]; ring
  linarith

private theorem singleEqF_pos_on_left_tail {x : ℝ}
    (hx : x ∈ Set.Ioc (-40) (-25 * (Real.pi / 2))) : 0 < singleEqF x := by
  have h13 : -13 * Real.pi < -40 := pi_bounds_aux.1
  set θ : ℝ := x + (7 : ℤ) * (2 * Real.pi)
  have hθ_lo : 0 ≤ θ - Real.pi := by
    change 0 ≤ x + (7 : ℤ) * (2 * Real.pi) - Real.pi; push_cast; linarith [hx.1]
  have hθ_hi : θ - Real.pi ≤ Real.pi := by
    change x + (7 : ℤ) * (2 * Real.pi) - Real.pi ≤ Real.pi
    push_cast; linarith [hx.2, Real.pi_pos]
  have hsin_θ : Real.sin x = -Real.sin (θ - Real.pi) := by
    calc
      Real.sin x = Real.sin θ := (Real.sin_add_int_mul_two_pi x 7).symm
      _ = Real.sin ((θ - Real.pi) + Real.pi) := congrArg Real.sin (by ring)
      _ = -Real.sin (θ - Real.pi) := Real.sin_add_pi (θ - Real.pi)
  have hsin_nonpos : Real.sin x ≤ 0 := by
    rw [hsin_θ]
    linarith [Real.sin_nonneg_of_mem_Icc ⟨hθ_lo, hθ_hi⟩]
  have hinv : 0 < 1 + 1 / x := one_add_inv_pos_of_lt_neg_one (by linarith [hx.2, Real.pi_gt_d4])
  unfold singleEqF
  linarith

private theorem sin_shift_cyc (x : ℝ) (k : ℕ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  exact_mod_cast Real.sin_add_int_mul_two_pi x (k : ℤ)

private theorem cos_shift_cyc (x : ℝ) (k : ℕ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  exact_mod_cast Real.cos_add_int_mul_two_pi x (k : ℤ)

private theorem singleEqF_cycA_pos {k : ℕ} (hk : 1 ≤ k) : 0 < singleEqF (cycA k) := by
  have hsin : Real.sin (cycA k) = -1 := by
    rw [← sin_shift_cyc (cycA k) k]
    have harg : cycA k + (k : ℝ) * (2 * Real.pi) = -(Real.pi / 2) := by unfold cycA; ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  have hinv : 0 < 1 + 1 / cycA k := one_add_inv_pos_of_lt_neg_one (cycA_lt_neg_one hk)
  unfold singleEqF
  linarith

private theorem singleEqF_cycB_neg {k : ℕ} (hk : 1 ≤ k) : singleEqF (cycB k) < 0 := by
  have hsin : Real.sin (cycB k) = 1 := by
    rw [← sin_shift_cyc (cycB k) k]
    have harg : cycB k + (k : ℝ) * (2 * Real.pi) = Real.pi / 2 := by unfold cycB; ring
    rw [harg, Real.sin_pi_div_two]
  have hb_neg : cycB k < 0 := by
    linarith [(cyc_endpoints_order k).2.1, cycM_lt_neg_three hk]
  have hinv : 1 / cycB k < 0 := one_div_neg.mpr hb_neg
  unfold singleEqF
  linarith

private theorem singleEqF_cycM_pos {k : ℕ} (hk : 1 ≤ k) : 0 < singleEqF (cycM k) := by
  have hsin : Real.sin (cycM k) = 1 / 2 := by
    rw [← sin_shift_cyc (cycM k) k]
    have harg : cycM k + (k : ℝ) * (2 * Real.pi) = Real.pi - Real.pi / 6 := by
      unfold cycM cycB; ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hinv : -1 / 3 < 1 / cycM k := inv_gt_neg_third_of_lt_neg_three (cycM_lt_neg_three hk)
  unfold singleEqF
  linarith

private theorem deriv_neg_on_cycAB {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (cycA k) (cycB k)) : deriv singleEqF x < 0 := by
  have hx0 : x < 0 := by linarith [hx.2, (cyc_endpoints_order k).2.1, cycM_lt_neg_three hk]
  rw [deriv_singleEqF hx0.ne]
  have hcos : 0 ≤ Real.cos x := by
    rw [← cos_shift_cyc x k]
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have ha : cycA k + (k : ℝ) * (2 * Real.pi) = -(Real.pi / 2) := by unfold cycA; ring
      linarith [hx.1]
    · have hb : cycB k + (k : ℝ) * (2 * Real.pi) = Real.pi / 2 := by unfold cycB; ring
      linarith [hx.2]
  have hsq : -1 / x ^ 2 < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos (div_pos zero_lt_one (sq_pos_of_ne_zero hx0.ne))
  linarith

private theorem unique_root_cycAB {k : ℕ} (hk : 1 ≤ k) :
    ∃ r ∈ Set.Ioo (cycA k) (cycB k),
      {x ∈ Set.Icc (cycA k) (cycB k) | singleEqF x = 0} = {r} ∧ deriv singleEqF r ≠ 0 := by
  have hab : cycA k < cycB k := (cyc_endpoints_order k).1
  have h0not : (0 : ℝ) ∉ Set.Icc (cycA k) (cycB k) := fun h0 ↦ by
    linarith [h0.2, (cyc_endpoints_order k).2.1, cycM_lt_neg_three hk]
  have hcont := continuousOn_singleEqF_of_notMem h0not
  have hanti : StrictAntiOn singleEqF (Set.Icc (cycA k) (cycB k)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun _ hx ↦
      deriv_neg_on_cycAB hk (interior_subset hx)
  have hfa := singleEqF_cycA_pos hk
  have hfb := singleEqF_cycB_neg hk
  obtain ⟨r, hr_mem, hr_zero⟩ :=
    intermediate_value_Icc' hab.le hcont ⟨hfb.le, hfa.le⟩
  have hra : cycA k ≠ r := fun h ↦ by rw [h] at hfa; linarith
  have hrb : r ≠ cycB k := fun h ↦ by rw [h] at hr_zero; linarith
  refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hra, lt_of_le_of_ne hr_mem.2 hrb⟩, ?_,
    (deriv_neg_on_cycAB hk hr_mem).ne⟩
  ext x
  simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx_mem, hx_zero⟩ ↦ hanti.injOn hx_mem hr_mem (hx_zero.trans hr_zero.symm),
    fun hx ↦ hx ▸ ⟨hr_mem, hr_zero⟩⟩

private theorem strictMonoOn_deriv_cycBM {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (deriv singleEqF) (Set.Icc (cycB k) (cycM k)) := by
  have hneg : ∀ x ∈ Set.Icc (cycB k) (cycM k), x < -3 := fun x hx ↦
    lt_of_le_of_lt hx.2 (cycM_lt_neg_three hk)
  have hcont : ContinuousOn singleEqFDeriv (Set.Icc (cycB k) (cycM k)) := fun x hx ↦
    (hasDerivAt_singleEqFDeriv (by linarith [hneg x hx])).continuousAt.continuousWithinAt
  have hmono_aux : StrictMonoOn singleEqFDeriv (Set.Icc (cycB k) (cycM k)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx_int ↦ ?_
    have hx : x ∈ Set.Icc (cycB k) (cycM k) := interior_subset hx_int
    have hx3 : x < -3 := hneg x hx
    have hx0 : x ≠ 0 := by linarith
    rw [(hasDerivAt_singleEqFDeriv hx0).deriv]
    have hcube : x ^ 3 < -27 := by nlinarith [sq_nonneg x]
    have hrat : -1 / 2 < 2 / x ^ 3 := by
      have hpos : 0 < (x ^ 3 + 4) / (2 * x ^ 3) :=
        div_pos_of_neg_of_neg (by linarith) (by linarith)
      have heq : 2 / x ^ 3 - (-1 / 2) = (x ^ 3 + 4) / (2 * x ^ 3) := by
        field_simp [pow_ne_zero 3 hx0]; ring
      linarith
    have hsin : 1 / 2 ≤ Real.sin x := by
      rw [← sin_shift_cyc x k]
      set θ : ℝ := x + (k : ℝ) * (2 * Real.pi)
      have hθ1 : Real.pi / 2 ≤ θ := by
        have hb : cycB k + (k : ℝ) * (2 * Real.pi) = Real.pi / 2 := by unfold cycB; ring
        linarith [hx.1]
      have hθ2 : θ ≤ 5 * Real.pi / 6 := by
        have hm : cycM k + (k : ℝ) * (2 * Real.pi) = 5 * Real.pi / 6 := by
          unfold cycM cycB; ring
        linarith [hx.2]
      rw [← Real.sin_pi_sub θ, ← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith)
    linarith
  exact hmono_aux.congr fun x hx ↦ (deriv_singleEqF (by linarith [hneg x hx])).symm

private theorem deriv_pos_of_root_cycBM {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (cycB k) (cycM k)) (hroot : singleEqF r = 0) :
    0 < deriv singleEqF r := by
  have h0not : (0 : ℝ) ∉ Set.Icc (cycB k) r := fun h0 ↦ by
    linarith [h0.2, hr.2, cycM_lt_neg_three hk]
  have hdiff : DifferentiableOn ℝ singleEqF (Set.Ioo (cycB k) r) := fun x hx ↦
    (hasDerivAt_singleEqF (by linarith [hx.2, hr.2, cycM_lt_neg_three hk])
      ).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_deriv_eq_slope singleEqF hr.1 (continuousOn_singleEqF_of_notMem h0not) hdiff
  have hξ_pos : 0 < deriv singleEqF ξ := by
    rw [hslope, hroot]
    exact div_pos (by linarith [singleEqF_cycB_neg hk]) (sub_pos.mpr hr.1)
  exact hξ_pos.trans (strictMonoOn_deriv_cycBM hk ⟨hξ.1.le, (hξ.2.trans hr.2).le⟩
    ⟨hr.1.le, hr.2.le⟩ hξ.2)

private theorem unique_root_cycBM {k : ℕ} (hk : 1 ≤ k) :
    ∃ r ∈ Set.Ioo (cycB k) (cycM k),
      {x ∈ Set.Icc (cycB k) (cycM k) | singleEqF x = 0} = {r} ∧ deriv singleEqF r ≠ 0 := by
  have hbm : cycB k < cycM k := (cyc_endpoints_order k).2.1
  have h0not : (0 : ℝ) ∉ Set.Icc (cycB k) (cycM k) := fun h0 ↦ by
    linarith [h0.2, cycM_lt_neg_three hk]
  have hcont := continuousOn_singleEqF_of_notMem h0not
  have hfb := singleEqF_cycB_neg hk
  have hfm := singleEqF_cycM_pos hk
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc hbm.le hcont ⟨hfb.le, hfm.le⟩
  have mem_oo : ∀ {y : ℝ}, y ∈ Set.Icc (cycB k) (cycM k) → singleEqF y = 0 →
      y ∈ Set.Ioo (cycB k) (cycM k) := fun {y} hy hy0 ↦
    ⟨lt_of_le_of_ne hy.1 (fun h ↦ by rw [h] at hfb; linarith),
     lt_of_le_of_ne hy.2 (fun h ↦ by rw [h] at hy0; linarith)⟩
  have hr_oo := mem_oo hr_mem hr_zero
  have hr_deriv := deriv_pos_of_root_cycBM hk hr_oo hr_zero
  have no_two : ∀ {u v : ℝ}, u ∈ Set.Icc (cycB k) (cycM k) → v ∈ Set.Icc (cycB k) (cycM k) →
      singleEqF u = 0 → singleEqF v = 0 → u < v → False := by
    intro u v hu hv hu0 hv0 huv
    have hu_deriv := deriv_pos_of_root_cycBM hk (mem_oo hu hu0) hu0
    have hsub := Set.Icc_subset_Icc hu.1 hv.2
    have hdiff : DifferentiableOn ℝ singleEqF (Set.Ioo u v) := fun z hz ↦
      (hasDerivAt_singleEqF (by linarith [hz.2, hv.2, cycM_lt_neg_three hk])
        ).differentiableAt.differentiableWithinAt
    obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope singleEqF huv (hcont.mono hsub) hdiff
    have hz0 : deriv singleEqF z = 0 := by rw [hslope, hu0, hv0, sub_zero, zero_div]
    linarith [strictMonoOn_deriv_cycBM hk hu (hsub ⟨hz.1.le, hz.2.le⟩) hz.1]
  refine ⟨r, hr_oo, ?_, hr_deriv.ne'⟩
  ext x
  simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx_mem, hx_zero⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hr_mem, hr_zero⟩⟩
  rcases lt_trichotomy x r with hlt | heq | hgt
  · exact False.elim (no_two hx_mem hr_mem hx_zero hr_zero hlt)
  · exact heq
  · exact False.elim (no_two hr_mem hx_mem hr_zero hx_zero hgt)

private theorem singleEqF_pos_on_cycMC {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (cycM k) (cycC k)) : 0 < singleEqF x := by
  have hx3 : x < -3 := by linarith [hx.2, cycC_le_neg_pi hk, Real.pi_gt_d4]
  have hinv : -1 / 3 < 1 / x := inv_gt_neg_third_of_lt_neg_three hx3
  have hsin : Real.sin x ≤ 1 / 2 := by
    rw [← sin_shift_cyc x k]
    set θ : ℝ := x + (k : ℝ) * (2 * Real.pi)
    have hθ1 : 5 * Real.pi / 6 ≤ θ := by
      have hm : cycM k + (k : ℝ) * (2 * Real.pi) = 5 * Real.pi / 6 := by unfold cycM cycB; ring
      linarith [hx.1]
    have hθ2 : θ ≤ Real.pi := by
      have hc : cycC k + (k : ℝ) * (2 * Real.pi) = Real.pi := by unfold cycC; ring
      linarith [hx.2]
    rw [← Real.sin_pi_sub θ, ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith)
  unfold singleEqF
  linarith

private theorem singleEqF_pos_on_cycCD {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (cycC k) (cycD k)) : 0 < singleEqF x := by
  have hx1 : x < -1 := by linarith [hx.2, cycD_le_neg_pi_div_two hk, Real.pi_gt_d4]
  have hinv : 0 < 1 + 1 / x := one_add_inv_pos_of_lt_neg_one hx1
  have hsin : Real.sin x ≤ 0 := by
    rw [← sin_shift_cyc x k]
    set θ : ℝ := x + (k : ℝ) * (2 * Real.pi)
    have hθ1 : Real.pi ≤ θ := by
      have hc : cycC k + (k : ℝ) * (2 * Real.pi) = Real.pi := by unfold cycC; ring
      linarith [hx.1]
    have hθ2 : θ ≤ 3 * Real.pi / 2 := by
      have hd : cycD k + (k : ℝ) * (2 * Real.pi) = 3 * Real.pi / 2 := by unfold cycD; ring
      linarith [hx.2]
    have hsin_eq : Real.sin θ = -Real.sin (θ - Real.pi) := by
      calc
        Real.sin θ = Real.sin ((θ - Real.pi) + Real.pi) := congrArg Real.sin (by ring)
        _ = -Real.sin (θ - Real.pi) := Real.sin_add_pi (θ - Real.pi)
    rw [hsin_eq]
    linarith [Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi)
      ⟨by linarith, by linarith [Real.pi_pos]⟩]
  unfold singleEqF
  linarith

private theorem two_roots_on_cycle {k : ℕ} (hk : 1 ≤ k) :
    ∃ r₁ r₂, r₁ ≠ r₂ ∧
      {x ∈ Set.Ioo (cycA k) (cycD k) | singleEqF x = 0} = {r₁, r₂} ∧
      deriv singleEqF r₁ ≠ 0 ∧ deriv singleEqF r₂ ≠ 0 := by
  obtain ⟨r₁, hr₁_oo, hr₁_set, hr₁_deriv⟩ := unique_root_cycAB hk
  obtain ⟨r₂, hr₂_oo, hr₂_set, hr₂_deriv⟩ := unique_root_cycBM hk
  have hord := cyc_endpoints_order k
  have hne : r₁ ≠ r₂ := ne_of_lt (hr₁_oo.2.trans hr₂_oo.1)
  have hr₁_zero : singleEqF r₁ = 0 := by
    have h : r₁ ∈ {y ∈ Set.Icc (cycA k) (cycB k) | singleEqF y = 0} := by
      rw [hr₁_set]; exact Set.mem_singleton r₁
    exact h.2
  have hr₂_zero : singleEqF r₂ = 0 := by
    have h : r₂ ∈ {y ∈ Set.Icc (cycB k) (cycM k) | singleEqF y = 0} := by
      rw [hr₂_set]; exact Set.mem_singleton r₂
    exact h.2
  refine ⟨r₁, r₂, hne, ?_, hr₁_deriv, hr₂_deriv⟩
  ext x
  simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_oo, hx_zero⟩
    rcases le_total x (cycB k) with hxb | hbx
    · left
      have hx_ab : x ∈ {y ∈ Set.Icc (cycA k) (cycB k) | singleEqF y = 0} :=
        ⟨⟨hx_oo.1.le, hxb⟩, hx_zero⟩
      rwa [hr₁_set, Set.mem_singleton_iff] at hx_ab
    · rcases le_total x (cycM k) with hxm | hmx
      · right
        have hx_bm : x ∈ {y ∈ Set.Icc (cycB k) (cycM k) | singleEqF y = 0} :=
          ⟨⟨hbx, hxm⟩, hx_zero⟩
        rwa [hr₂_set, Set.mem_singleton_iff] at hx_bm
      · rcases le_total x (cycC k) with hxc | hcx
        · exfalso; linarith [singleEqF_pos_on_cycMC hk ⟨hmx, hxc⟩]
        · exfalso; linarith [singleEqF_pos_on_cycCD hk ⟨hcx, hx_oo.2.le⟩]
  · rintro (hx | hx) <;> subst x
    · exact ⟨⟨hr₁_oo.1, hr₁_oo.2.trans (hord.2.1.trans (hord.2.2.1.trans hord.2.2.2))⟩, hr₁_zero⟩
    · exact ⟨⟨hord.1.trans hr₂_oo.1, hr₂_oo.2.trans (hord.2.2.1.trans hord.2.2.2)⟩, hr₂_zero⟩

private theorem singleEqF_neg_pi_div_two_pos : 0 < singleEqF (-(Real.pi / 2)) := by
  unfold singleEqF
  rw [Real.sin_neg, Real.sin_pi_div_two]
  have hdiv : 2 / Real.pi < 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have heq : 1 / -(Real.pi / 2) = -(2 / Real.pi) := by field_simp [Real.pi_pos.ne']
  linarith

private theorem unique_root_rightmost :
    ∃ r ∈ Set.Ioo (-(Real.pi / 2)) 0,
      {x ∈ Set.Ico (-(Real.pi / 2)) 0 | singleEqF x = 0} = {r} ∧ deriv singleEqF r ≠ 0 := by
  have hderiv_neg : ∀ x ∈ Set.Ico (-(Real.pi / 2)) 0, deriv singleEqF x < 0 := fun x hx ↦ by
    rw [deriv_singleEqF hx.2.ne]
    have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨hx.1, hx.2.le.trans (by positivity)⟩
    have hsq : -1 / x ^ 2 < 0 := by
      rw [neg_div]; exact neg_neg_of_pos (div_pos zero_lt_one (sq_pos_of_ne_zero hx.2.ne))
    linarith
  have hcont := continuousOn_singleEqF_of_notMem (s := Set.Ico (-(Real.pi / 2)) 0) fun h ↦ h.2.false
  have hanti : StrictAntiOn singleEqF (Set.Ico (-(Real.pi / 2)) 0) :=
    strictAntiOn_of_deriv_neg (convex_Ico _ _) hcont fun x hx ↦ hderiv_neg x (interior_subset hx)
  have hleft_lt : -(Real.pi / 2) < -1 / 3 := by linarith [Real.pi_gt_three]
  have hf_left := singleEqF_neg_pi_div_two_pos
  have hf_third : singleEqF (-1 / 3) < 0 := by
    unfold singleEqF
    have hsin : Real.sin (-1 / 3) = -Real.sin (1 / 3) := by
      rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, Real.sin_neg]
    norm_num [hsin]
    linarith [Real.sin_le_one (1 / 3)]
  have hsub : Set.Icc (-(Real.pi / 2)) (-1 / 3) ⊆ Set.Ico (-(Real.pi / 2)) 0 :=
    fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨r, hr_sub, hr_zero⟩ :=
    intermediate_value_Icc' hleft_lt.le (hcont.mono hsub) ⟨hf_third.le, hf_left.le⟩
  have hr_ico := hsub hr_sub
  have hr_ne : -(Real.pi / 2) ≠ r := fun h ↦ by rw [h] at hf_left; linarith
  refine ⟨r, ⟨lt_of_le_of_ne hr_ico.1 hr_ne, hr_ico.2⟩, ?_, (hderiv_neg r hr_ico).ne⟩
  ext x
  simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx_mem, hx_zero⟩ ↦ hanti.injOn hx_mem hr_ico (hx_zero.trans hr_zero.symm),
    fun hx ↦ hx ▸ ⟨hr_ico, hr_zero⟩⟩

private def singleEqSlice (i : Fin 7) : Set ℝ :=
  if i.val = 0 then
    {x ∈ Set.Ioo (-(Real.pi / 2)) 0 | singleEqF x = 0}
  else
    {x ∈ Set.Ioo (cycA i.val) (cycD i.val) | singleEqF x = 0}

private theorem singleEqSlice_zero_eq :
    ∃ r ∈ Set.Ioo (-(Real.pi / 2)) 0,
      singleEqSlice 0 = {r} ∧ deriv singleEqF r ≠ 0 := by
  obtain ⟨r, hr_oo, hr_set, hr_deriv⟩ := unique_root_rightmost
  have hr_zero : singleEqF r = 0 := by
    have h : r ∈ {y ∈ Set.Ico (-(Real.pi / 2)) 0 | singleEqF y = 0} := by
      rw [hr_set]; exact Set.mem_singleton r
    exact h.2
  refine ⟨r, hr_oo, ?_, hr_deriv⟩
  ext x
  simp only [singleEqSlice, Fin.val_zero, ↓reduceIte, Set.mem_sep_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx_oo, hx_zero⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hr_oo, hr_zero⟩⟩
  have hx_in : x ∈ {y ∈ Set.Ico (-(Real.pi / 2)) 0 | singleEqF y = 0} :=
    ⟨⟨hx_oo.1.le, hx_oo.2⟩, hx_zero⟩
  rwa [hr_set, Set.mem_singleton_iff] at hx_in

private theorem singleEqSlice_finite (i : Fin 7) : (singleEqSlice i).Finite := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    obtain ⟨r, _, hset, _⟩ := singleEqSlice_zero_eq
    rw [hi0, hset]
    exact Set.finite_singleton r
  · obtain ⟨r₁, r₂, _, hset, _, _⟩ := two_roots_on_cycle (Nat.one_le_iff_ne_zero.mpr hi)
    simp only [singleEqSlice, hi, ↓reduceIte, hset]
    exact (Set.finite_singleton r₂).insert r₁

private theorem singleEqSlice_ncard_zero : (singleEqSlice 0).ncard = 1 := by
  obtain ⟨r, _, hset, _⟩ := singleEqSlice_zero_eq
  rw [hset, Set.ncard_singleton]

private theorem singleEqSlice_ncard_succ (j : Fin 6) : (singleEqSlice j.succ).ncard = 2 := by
  have hk : 1 ≤ (j.succ).val := Nat.succ_le_succ (Nat.zero_le j.val)
  obtain ⟨r₁, r₂, hne, hset, _, _⟩ := two_roots_on_cycle hk
  simp only [singleEqSlice, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte] at hset ⊢
  rw [hset, Set.ncard_pair hne]

private theorem singleEqSlice_pairwiseDisjoint :
    Pairwise (fun i j ↦ Disjoint (singleEqSlice i) (singleEqSlice j)) := by
  have hlt_disj : ∀ {i j : Fin 7}, i < j → Disjoint (singleEqSlice i) (singleEqSlice j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hj_pos : 1 ≤ j.val := Nat.one_le_of_lt hij
    have hj_ne : j.val ≠ 0 := Nat.ne_of_gt hj_pos
    simp only [singleEqSlice, hj_ne, ↓reduceIte, Set.mem_sep_iff] at hxj
    by_cases hi : i.val = 0
    · simp only [singleEqSlice, hi, ↓reduceIte, Set.mem_sep_iff] at hxi
      linarith [hxj.1.2, cycD_le_neg_pi_div_two hj_pos, hxi.1.1]
    · simp only [singleEqSlice, hi, ↓reduceIte, Set.mem_sep_iff] at hxi
      have hij_nat : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      have hle : cycD j.val ≤ cycA i.val := by unfold cycD cycA; nlinarith [Real.pi_pos]
      linarith [hxj.1.2, hxi.1.1]
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact hlt_disj hlt
  · exact absurd heq hij
  · exact (hlt_disj hgt).symm

private theorem singleEq_solutions_eq_iUnion :
    {x ∈ Set.Ioo (-40 : ℝ) 0 | singleEqF x = 0} = ⋃ i : Fin 7, singleEqSlice i := by
  ext x
  simp only [Set.mem_sep_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hx_dom, hx_zero⟩
    have hx_gt_a6 : cycA 6 < x := by
      by_contra hle
      push Not at hle
      have h25 : cycA 6 = -25 * (Real.pi / 2) := by unfold cycA; ring
      rw [h25] at hle
      linarith [singleEqF_pos_on_left_tail ⟨hx_dom.1, hle⟩]
    have hne_a : ∀ {k : ℕ}, 1 ≤ k → x ≠ cycA k := fun {k} hk h ↦ by
      have hp := singleEqF_cycA_pos hk; rw [← h] at hp; linarith
    have hne_d1 : x ≠ -(Real.pi / 2) := fun h ↦ by
      have hp := singleEqF_neg_pi_div_two_pos; rw [← h] at hp; linarith
    rcases lt_or_gt_of_ne hne_d1 with hx_lt_d1 | hx_gt_d1
    · have hd1 : cycD 1 = -(Real.pi / 2) := by unfold cycD; ring
      rcases lt_or_gt_of_ne (hne_a (k := 1) le_rfl) with hx1 | hx1
      · rcases lt_or_gt_of_ne (hne_a (k := 2) (by decide)) with hx2 | hx2
        · rcases lt_or_gt_of_ne (hne_a (k := 3) (by decide)) with hx3 | hx3
          · rcases lt_or_gt_of_ne (hne_a (k := 4) (by decide)) with hx4 | hx4
            · rcases lt_or_gt_of_ne (hne_a (k := 5) (by decide)) with hx5 | hx5
              · exact ⟨⟨6, by decide⟩, by
                  simp [singleEqSlice, hx_gt_a6, cycD_succ 5, hx5, hx_zero]⟩
              · exact ⟨⟨5, by decide⟩, by
                  simp [singleEqSlice, hx5, cycD_succ 4, hx4, hx_zero]⟩
            · exact ⟨⟨4, by decide⟩, by
                simp [singleEqSlice, hx4, cycD_succ 3, hx3, hx_zero]⟩
          · exact ⟨⟨3, by decide⟩, by
              simp [singleEqSlice, hx3, cycD_succ 2, hx2, hx_zero]⟩
        · exact ⟨⟨2, by decide⟩, by
            simp [singleEqSlice, hx2, cycD_succ 1, hx1, hx_zero]⟩
      · exact ⟨⟨1, by decide⟩, by simp [singleEqSlice, hx1, hd1, hx_lt_d1, hx_zero]⟩
    · exact ⟨0, by simp [singleEqSlice, hx_gt_d1, hx_dom.2, hx_zero]⟩
  · rintro ⟨i, hi_mem⟩
    by_cases hi : i.val = 0
    · simp only [singleEqSlice, hi, ↓reduceIte, Set.mem_sep_iff] at hi_mem
      exact ⟨⟨by linarith [hi_mem.1.1, Real.pi_lt_d4], hi_mem.1.2⟩, hi_mem.2⟩
    · simp only [singleEqSlice, hi, ↓reduceIte, Set.mem_sep_iff] at hi_mem
      have hk1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
      have hk6 : (i.val : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have ha_ge : -25 * (Real.pi / 2) ≤ cycA i.val := by unfold cycA; nlinarith [Real.pi_pos]
      exact ⟨⟨by linarith [pi_bounds_aux.2, hi_mem.1.1],
        by linarith [hi_mem.1.2, cycD_le_neg_pi_div_two hk1, Real.pi_pos]⟩, hi_mem.2⟩

/-- The solution set of $1/x - \sin x + 1 = 0$ on $(-40, 0)$ is finite. -/
theorem finite_singleEq_solutions : {x ∈ Set.Ioo (-40 : ℝ) 0 | singleEqF x = 0}.Finite := by
  rw [singleEq_solutions_eq_iUnion]
  exact Set.finite_iUnion singleEqSlice_finite

/-- The benchmark equation $1/x - \sin x + 1 = 0$ has exactly $13$ solutions in $(-40, 0)$. -/
theorem ncard_singleEq_solutions_eq_thirteen :
    {x ∈ Set.Ioo (-40 : ℝ) 0 | singleEqF x = 0}.ncard = 13 := by
  rw [singleEq_solutions_eq_iUnion,
    Set.ncard_iUnion_of_finite singleEqSlice_finite singleEqSlice_pairwiseDisjoint,
    finsum_eq_sum_of_fintype, Fin.sum_univ_succ, singleEqSlice_ncard_zero]
  simp [singleEqSlice_ncard_succ]

/-- The benchmark equation $1/x - \sin x + 1 = 0$ has exactly $13$ solutions in `singleEqDomain`. -/
theorem ncard_singleEqDomain_solutions_eq_thirteen :
    {x ∈ singleEqDomain | singleEqF x = 0}.ncard = 13 :=
  ncard_singleEq_solutions_eq_thirteen

/-- Every root of $1/x - \sin x + 1 = 0$ in $(-40, 0)$ is simple (`f'(r) ≠ 0`). -/
theorem deriv_singleEqF_ne_zero_of_root {r : ℝ} (hr : r ∈ Set.Ioo (-40 : ℝ) 0)
    (hroot : singleEqF r = 0) : deriv singleEqF r ≠ 0 := by
  have hmem : r ∈ ⋃ i : Fin 7, singleEqSlice i := singleEq_solutions_eq_iUnion ▸ ⟨hr, hroot⟩
  rcases Set.mem_iUnion.mp hmem with ⟨i, hi_mem⟩
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    rw [hi0] at hi_mem
    obtain ⟨r₀, _, hset, hderiv⟩ := singleEqSlice_zero_eq
    rw [hset, Set.mem_singleton_iff] at hi_mem
    exact hi_mem ▸ hderiv
  · simp only [singleEqSlice, hi, ↓reduceIte] at hi_mem
    obtain ⟨r₁, r₂, _, hset, hd₁, hd₂⟩ := two_roots_on_cycle (Nat.one_le_iff_ne_zero.mpr hi)
    rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem
    rcases hi_mem with rfl | rfl <;> assumption

/-- Every root of $1/x - \sin x + 1 = 0$ in $(-40, 0)$ is topologically isolated in $\mathbb{R}$. -/
theorem isolated_singleEqF_of_root {r : ℝ} (hr : r ∈ Set.Ioo (-40 : ℝ) 0)
    (hroot : singleEqF r = 0) :
    ∃ ε > 0, ∀ y, |y - r| < ε → singleEqF y = 0 → y = r := by
  have hd_ne : deriv singleEqF r ≠ 0 := deriv_singleEqF_ne_zero_of_root hr hroot
  have hd : HasDerivAt singleEqF (deriv singleEqF r) r :=
    (hasDerivAt_singleEqF hr.2.ne).differentiableAt.hasDerivAt
  have hev : ∀ᶠ y in nhds r, y ≠ r → slope singleEqF r y ≠ 0 :=
    eventually_nhdsWithin_iff.mp (hd.tendsto_slope.eventually (eventually_ne_nhds hd_ne))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun y hy hy0 ↦ ?_⟩
  by_contra hyr
  have hy_dist : dist y r < ε := by rwa [Real.dist_eq]
  exact hball hy_dist hyr (by simp [slope_def_field, hy0, hroot])

/-! ### Two-Dimensional Transcendental System Involving Absolute Value -/

/-- Two-dimensional benchmark system $F(x, y) = (x^2 - y^2, 1 - |x - y|)$. -/
noncomputable def absValueSys (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2, 1 - |p.ofLp 0 - p.ofLp 1|]

/-- Unfolding identity for `absValueSys`. -/
theorem absValueSys_def (p : EuclideanSpace ℝ (Fin 2)) :
    absValueSys p = !₂[(p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2, 1 - |p.ofLp 0 - p.ofLp 1|] := by rfl

/-- First coordinate of `absValueSys`. -/
@[simp, grind =]
theorem absValueSys_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (absValueSys p).ofLp 0 = (p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2 := by rfl

/-- Second coordinate of `absValueSys`. -/
@[simp, grind =]
theorem absValueSys_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    (absValueSys p).ofLp 1 = 1 - |p.ofLp 0 - p.ofLp 1| := by rfl

/-- Search domain $[-15, 15]^2$ in $\mathbb{R}^2$ for `absValueSys`. -/
def absValueBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | ∀ i, p.ofLp i ∈ Set.Icc (-15 : ℝ) 15}

/-- Unfolding identity for `absValueBox`. -/
theorem absValueBox_def :
    absValueBox = {p : EuclideanSpace ℝ (Fin 2) | ∀ i, p.ofLp i ∈ Set.Icc (-15 : ℝ) 15} := by rfl

/-- Membership characterization for `absValueBox`. -/
@[simp, grind =]
theorem mem_absValueBox_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ absValueBox ↔ ∀ i, p.ofLp i ∈ Set.Icc (-15 : ℝ) 15 := by rfl

/-- Exact solution $(1/2, -1/2)$ of `absValueSys`. -/
noncomputable def absSolPos : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), (-1 / 2 : ℝ)]

/-- Exact solution $(-1/2, 1/2)$ of `absValueSys`. -/
noncomputable def absSolNeg : EuclideanSpace ℝ (Fin 2) := !₂[(-1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- First coordinate of `absSolPos`. -/
@[simp, grind =]
theorem absSolPos_zero : absSolPos.ofLp 0 = 1 / 2 := by rfl

/-- Second coordinate of `absSolPos`. -/
@[simp, grind =]
theorem absSolPos_one : absSolPos.ofLp 1 = -1 / 2 := by rfl

/-- First coordinate of `absSolNeg`. -/
@[simp, grind =]
theorem absSolNeg_zero : absSolNeg.ofLp 0 = -1 / 2 := by rfl

/-- Second coordinate of `absSolNeg`. -/
@[simp, grind =]
theorem absSolNeg_one : absSolNeg.ofLp 1 = 1 / 2 := by rfl

/-- Auxiliary homotopy model for `absValueSys` with initial point $p_0$ and convergence-control
parameter $\gamma$. -/
noncomputable def absValueHomotopy (p₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t * ((p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2) +
       γ * (1 - t) * ((p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2 - (p₀.ofLp 0) ^ 2 + (p₀.ofLp 1) ^ 2),
     t * (1 - |p.ofLp 0 - p.ofLp 1|) +
       γ * (1 - t) * (|p₀.ofLp 0 - p₀.ofLp 1| - |p.ofLp 0 - p.ofLp 1|)]

/-- Unfolding identity for `absValueHomotopy`. -/
theorem absValueHomotopy_def (p₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    absValueHomotopy p₀ γ p t =
      !₂[t * ((p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2) +
           γ * (1 - t) * ((p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2 - (p₀.ofLp 0) ^ 2 + (p₀.ofLp 1) ^ 2),
         t * (1 - |p.ofLp 0 - p.ofLp 1|) +
           γ * (1 - t) * (|p₀.ofLp 0 - p₀.ofLp 1| - |p.ofLp 0 - p.ofLp 1|)] := by rfl

/-- Starting condition $H(p_0, 0) = 0$ for `absValueHomotopy`. -/
@[simp, grind =]
theorem absValueHomotopy_at_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) :
    absValueHomotopy p₀ γ p₀ 0 = 0 := by
  ext i
  fin_cases i
  · change 0 * ((p₀.ofLp 0) ^ 2 - (p₀.ofLp 1) ^ 2) +
      γ * (1 - 0) * ((p₀.ofLp 0) ^ 2 - (p₀.ofLp 1) ^ 2 - (p₀.ofLp 0) ^ 2 + (p₀.ofLp 1) ^ 2) = 0
    ring
  · change 0 * (1 - |p₀.ofLp 0 - p₀.ofLp 1|) +
      γ * (1 - 0) * (|p₀.ofLp 0 - p₀.ofLp 1| - |p₀.ofLp 0 - p₀.ofLp 1|) = 0
    ring

/-- Target endpoint $H(p, 1) = F(p)$ for `absValueHomotopy`. -/
@[simp, grind =]
theorem absValueHomotopy_at_one (p₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    absValueHomotopy p₀ γ p 1 = absValueSys p := by
  ext i
  fin_cases i <;> simp [absValueHomotopy, absValueSys]

/-- The two exact solutions `absSolPos` and `absSolNeg` are distinct. -/
theorem absSolPos_ne_absSolNeg : absSolPos ≠ absSolNeg := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) h
  norm_num [absSolPos, absSolNeg] at h0

/-- `absSolPos` lies in `absValueBox` $[-15, 15]^2$. -/
theorem absSolPos_mem_absValueBox : absSolPos ∈ absValueBox := by
  intro i; fin_cases i <;> norm_num [absSolPos]

/-- `absSolNeg` lies in `absValueBox` $[-15, 15]^2$. -/
theorem absSolNeg_mem_absValueBox : absSolNeg ∈ absValueBox := by
  intro i; fin_cases i <;> norm_num [absSolNeg]

/-- Exact solution characterization: `absValueSys p = 0` holds if and only if `p = (1/2, -1/2)`
or `p = (-1/2, 1/2)`. -/
@[simp, grind =]
theorem absValueSys_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    absValueSys p = 0 ↔ p = absSolPos ∨ p = absSolNeg := by
  constructor
  · intro h
    have h0 : (p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2 = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
    have h1 : 1 - |p.ofLp 0 - p.ofLp 1| = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 1) h
    have habs : |p.ofLp 0 - p.ofLp 1| = 1 := by linarith
    have hfac : (p.ofLp 0 - p.ofLp 1) * (p.ofLp 0 + p.ofLp 1) = 0 := by linarith
    rcases eq_or_eq_neg_of_abs_eq habs with hdiff | hdiff
    · left
      have hsum : p.ofLp 0 + p.ofLp 1 = 0 := by nlinarith
      ext i; fin_cases i
      · change p.ofLp 0 = 1 / 2; linarith
      · change p.ofLp 1 = -1 / 2; linarith
    · right
      have hsum : p.ofLp 0 + p.ofLp 1 = 0 := by nlinarith
      ext i; fin_cases i
      · change p.ofLp 0 = -1 / 2; linarith
      · change p.ofLp 1 = 1 / 2; linarith
  · rintro (rfl | rfl) <;> (ext i; fin_cases i <;> norm_num [absValueSys, absSolPos, absSolNeg])

/-- Global solution set of `absValueSys` on $\mathbb{R}^2$. -/
theorem absValueSys_solutions_univ_eq :
    {p : EuclideanSpace ℝ (Fin 2) | absValueSys p = 0} = {absSolPos, absSolNeg} := by
  ext p; simp [absValueSys_eq_zero_iff]

/-- Solution set of `absValueSys` inside `absValueBox` $[-15, 15]^2$. -/
theorem absValueSys_solutions_in_box_eq :
    {p ∈ absValueBox | absValueSys p = 0} = {absSolPos, absSolNeg} := by
  ext p
  simp only [Set.mem_sep_iff, absValueSys_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨And.right, fun h ↦ ⟨h.elim (fun e ↦ e ▸ absSolPos_mem_absValueBox)
    (fun e ↦ e ▸ absSolNeg_mem_absValueBox), h⟩⟩

/-- Finiteness of the solution set of `absValueSys` in `absValueBox`. -/
theorem finite_absValueSys_solutions : {p ∈ absValueBox | absValueSys p = 0}.Finite := by
  rw [absValueSys_solutions_in_box_eq]
  exact (Set.finite_singleton absSolNeg).insert absSolPos

/-- Exact root count on $[-15, 15]^2$: `absValueSys` has exactly $2$ solutions in `absValueBox`. -/
theorem ncard_absValueSys_solutions_eq_two :
    {p ∈ absValueBox | absValueSys p = 0}.ncard = 2 := by
  rw [absValueSys_solutions_in_box_eq, Set.ncard_pair absSolPos_ne_absSolNeg]

/-- Exact global root count on $\mathbb{R}^2$: `absValueSys` has exactly $2$ solutions globally. -/
theorem ncard_absValueSys_univ_eq_two :
    {p : EuclideanSpace ℝ (Fin 2) | absValueSys p = 0}.ncard = 2 := by
  rw [absValueSys_solutions_univ_eq, Set.ncard_pair absSolPos_ne_absSolNeg]

/-- Every point $(c, c)$ on the diagonal $x = y$ is equidistant from the two exact solutions
$(1/2, -1/2)$ and $(-1/2, 1/2)$. -/
theorem dist_absSolPos_eq_dist_absSolNeg_of_diag {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p.ofLp 0 = p.ofLp 1) :
    dist p absSolPos = dist p absSolNeg := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, absSolPos_zero, absSolPos_one, absSolNeg_zero, absSolNeg_one]
  rw [hp]; ring

/-- The second coordinate $p \mapsto 1 - |p_0 - p_1|$ of `absValueSys` is not Fréchet
differentiable at any diagonal point $(c, c)$. -/
theorem not_differentiableAt_absValueSys_snd_of_diag {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p.ofLp 0 = p.ofLp 1) :
    ¬ DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (absValueSys q).ofLp 1) p := by
  intro hdiff
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), (0 : ℝ)]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ p + s • v
  have hγ_zero : γ 0 = p := by simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ 0 := (differentiableAt_id.smul_const v).const_add p
  have hcomp : DifferentiableAt ℝ
      ((fun q : EuclideanSpace ℝ (Fin 2) ↦ (absValueSys q).ofLp 1) ∘ γ) 0 := by
    rw [← hγ_zero] at hdiff; exact hdiff.comp 0 hγ_diff
  have hcomp_eq : ((fun q : EuclideanSpace ℝ (Fin 2) ↦ (absValueSys q).ofLp 1) ∘ γ) =
      fun s : ℝ ↦ 1 - |s| := by
    ext s; simp [Function.comp_apply, absValueSys_apply_one, γ, v, hp]
  rw [hcomp_eq] at hcomp
  have habs : DifferentiableAt ℝ (fun s : ℝ ↦ 1 - (1 - |s|)) 0 :=
    (differentiableAt_const (1 : ℝ)).sub hcomp
  have habs' : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by convert habs using 1; ext s; ring
  exact not_differentiableAt_abs_zero habs'

/-! ### Inverse-Kinematics Trigonometric System -/

/-- Two-dimensional inverse-kinematics trigonometric system
$F(x_1, x_2) = (2(x_2 - x_1) + \sin(2 x_2) - \sin(2 x_1) - 6/5,\;
\cos(2 x_1) - \cos(2 x_2) - 2/5)$. -/
noncomputable def trigKinematicsSys (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * (p.ofLp 1 - p.ofLp 0) + Real.sin (2 * p.ofLp 1) - Real.sin (2 * p.ofLp 0) - 6 / 5,
     Real.cos (2 * p.ofLp 0) - Real.cos (2 * p.ofLp 1) - 2 / 5]

/-- Unfolding identity for `trigKinematicsSys`. -/
theorem trigKinematicsSys_def (p : EuclideanSpace ℝ (Fin 2)) :
    trigKinematicsSys p =
      !₂[2 * (p.ofLp 1 - p.ofLp 0) + Real.sin (2 * p.ofLp 1) - Real.sin (2 * p.ofLp 0) - 6 / 5,
         Real.cos (2 * p.ofLp 0) - Real.cos (2 * p.ofLp 1) - 2 / 5] := by rfl

/-- First coordinate of `trigKinematicsSys`. -/
@[simp, grind =]
theorem trigKinematicsSys_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (trigKinematicsSys p).ofLp 0 =
      2 * (p.ofLp 1 - p.ofLp 0) + Real.sin (2 * p.ofLp 1) - Real.sin (2 * p.ofLp 0) - 6 / 5 := by
  rfl

/-- Second coordinate of `trigKinematicsSys`. -/
@[simp, grind =]
theorem trigKinematicsSys_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    (trigKinematicsSys p).ofLp 1 =
      Real.cos (2 * p.ofLp 0) - Real.cos (2 * p.ofLp 1) - 2 / 5 := by rfl

/-- Search domain $[-5, 5]^2$ in $\mathbb{R}^2$ for `trigKinematicsSys`. -/
def trigKinematicsBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | ∀ i, p.ofLp i ∈ Set.Icc (-5 : ℝ) 5}

/-- Unfolding identity for `trigKinematicsBox`. -/
theorem trigKinematicsBox_def :
    trigKinematicsBox = {p : EuclideanSpace ℝ (Fin 2) | ∀ i, p.ofLp i ∈ Set.Icc (-5 : ℝ) 5} := by
  rfl

/-- Membership characterization for `trigKinematicsBox`. -/
@[simp, grind =]
theorem mem_trigKinematicsBox_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ trigKinematicsBox ↔ ∀ i, p.ofLp i ∈ Set.Icc (-5 : ℝ) 5 := by rfl

/-- Diagonal $\pi$-periodicity: translating both coordinates by $k\pi$ ($k \in \mathbb{Z}$) leaves
`trigKinematicsSys` invariant. -/
theorem trigKinematicsSys_periodic_diag (p : EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    trigKinematicsSys (!₂[p.ofLp 0 + (k : ℝ) * Real.pi, p.ofLp 1 + (k : ℝ) * Real.pi]) =
      trigKinematicsSys p := by
  have hsin : ∀ x : ℝ, Real.sin (2 * (x + (k : ℝ) * Real.pi)) = Real.sin (2 * x) := fun x ↦ by
    rw [show 2 * (x + (k : ℝ) * Real.pi) = 2 * x + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  have hcos : ∀ x : ℝ, Real.cos (2 * (x + (k : ℝ) * Real.pi)) = Real.cos (2 * x) := fun x ↦ by
    rw [show 2 * (x + (k : ℝ) * Real.pi) = 2 * x + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  ext i
  fin_cases i
  · change 2 * ((p.ofLp 1 + (k : ℝ) * Real.pi) - (p.ofLp 0 + (k : ℝ) * Real.pi)) +
        Real.sin (2 * (p.ofLp 1 + (k : ℝ) * Real.pi)) -
        Real.sin (2 * (p.ofLp 0 + (k : ℝ) * Real.pi)) - 6 / 5 =
      2 * (p.ofLp 1 - p.ofLp 0) + Real.sin (2 * p.ofLp 1) - Real.sin (2 * p.ofLp 0) - 6 / 5
    rw [hsin, hsin]; ring
  · change Real.cos (2 * (p.ofLp 0 + (k : ℝ) * Real.pi)) -
        Real.cos (2 * (p.ofLp 1 + (k : ℝ) * Real.pi)) - 2 / 5 =
      Real.cos (2 * p.ofLp 0) - Real.cos (2 * p.ofLp 1) - 2 / 5
    rw [hcos, hcos]

/-- Vector-addition form of diagonal $\pi$-periodicity for `trigKinematicsSys`. -/
theorem trigKinematicsSys_add_diag_pi (p : EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    trigKinematicsSys (p + !₂[(k : ℝ) * Real.pi, (k : ℝ) * Real.pi]) = trigKinematicsSys p := by
  have heq : p + !₂[(k : ℝ) * Real.pi, (k : ℝ) * Real.pi] =
      !₂[p.ofLp 0 + (k : ℝ) * Real.pi, p.ofLp 1 + (k : ℝ) * Real.pi] := by
    ext i; fin_cases i <;> rfl
  rw [heq, trigKinematicsSys_periodic_diag]

/-- Sum-difference $(u, v) = (x_2 - x_1, x_1 + x_2)$ characterization of zeros of
`trigKinematicsSys`. -/
theorem trigKinematicsSys_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    trigKinematicsSys p = 0 ↔
      Real.sin (p.ofLp 1 - p.ofLp 0) * Real.cos (p.ofLp 0 + p.ofLp 1) =
        3 / 5 - (p.ofLp 1 - p.ofLp 0) ∧
      Real.sin (p.ofLp 1 - p.ofLp 0) * Real.sin (p.ofLp 0 + p.ofLp 1) = 1 / 5 := by
  have hvec : trigKinematicsSys p = 0 ↔
      (trigKinematicsSys p).ofLp 0 = 0 ∧ (trigKinematicsSys p).ofLp 1 = 0 :=
    ⟨fun h ↦ ⟨by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h,
              by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 1) h⟩,
     fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  rw [hvec, trigKinematicsSys_apply_zero, trigKinematicsSys_apply_one]
  have hsin_id : Real.sin (2 * p.ofLp 1) - Real.sin (2 * p.ofLp 0) =
      2 * (Real.sin (p.ofLp 1 - p.ofLp 0) * Real.cos (p.ofLp 0 + p.ofLp 1)) := by
    rw [Real.sin_sub_sin,
      show (2 * p.ofLp 1 - 2 * p.ofLp 0) / 2 = p.ofLp 1 - p.ofLp 0 by ring,
      show (2 * p.ofLp 1 + 2 * p.ofLp 0) / 2 = p.ofLp 0 + p.ofLp 1 by ring]
    ring
  have hcos_id : Real.cos (2 * p.ofLp 0) - Real.cos (2 * p.ofLp 1) =
      2 * (Real.sin (p.ofLp 1 - p.ofLp 0) * Real.sin (p.ofLp 0 + p.ofLp 1)) := by
    rw [Real.cos_sub_cos,
      show (2 * p.ofLp 0 + 2 * p.ofLp 1) / 2 = p.ofLp 0 + p.ofLp 1 by ring,
      show (2 * p.ofLp 0 - 2 * p.ofLp 1) / 2 = -(p.ofLp 1 - p.ofLp 0) by ring, Real.sin_neg]
    ring
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! #### Auxiliary Scalar Function `trigScalarAux` and Exact Two-Root Theorem -/

/-- Auxiliary scalar function $g(u) = (u - 3/5)^2 + 1/25 - \sin^2 u$ governing the angle
difference $u = x_2 - x_1$ of solutions to `trigKinematicsSys`. -/
noncomputable def trigScalarAux (u : ℝ) : ℝ :=
  (u - 3 / 5) ^ 2 + 1 / 25 - Real.sin u ^ 2

/-- Unfolding identity for `trigScalarAux`. -/
@[grind =]
theorem trigScalarAux_def (u : ℝ) :
    trigScalarAux u = (u - 3 / 5) ^ 2 + 1 / 25 - Real.sin u ^ 2 := by rfl

/-- Evaluation formula for `trigScalarAux`. -/
@[grind =]
theorem trigScalarAux_apply (u : ℝ) :
    trigScalarAux u = (u - 3 / 5) ^ 2 + 1 / 25 - Real.sin u ^ 2 := by rfl

/-- Every root $p$ of `trigKinematicsSys` satisfies `trigScalarAux (p_1 - p_0) = 0`. -/
theorem trigScalarAux_eq_zero_of_root {p : EuclideanSpace ℝ (Fin 2)}
    (hp : trigKinematicsSys p = 0) :
    trigScalarAux (p.ofLp 1 - p.ofLp 0) = 0 := by
  obtain ⟨hcos, hsin⟩ := (trigKinematicsSys_eq_zero_iff p).mp hp
  unfold trigScalarAux
  have hpyth := Real.sin_sq_add_cos_sq (p.ofLp 0 + p.ofLp 1)
  calc
    (p.ofLp 1 - p.ofLp 0 - 3 / 5) ^ 2 + 1 / 25 - Real.sin (p.ofLp 1 - p.ofLp 0) ^ 2
      = (3 / 5 - (p.ofLp 1 - p.ofLp 0)) ^ 2 + (1 / 5) ^ 2 -
          Real.sin (p.ofLp 1 - p.ofLp 0) ^ 2 *
            (Real.sin (p.ofLp 0 + p.ofLp 1) ^ 2 + Real.cos (p.ofLp 0 + p.ofLp 1) ^ 2) := by
        rw [hpyth]; ring
    _ = 0 := by rw [← hcos, ← hsin]; ring

/-- Derivative of `trigScalarAux` at any $u \in \mathbb{R}$. -/
theorem hasDerivAt_trigScalarAux (u : ℝ) :
    HasDerivAt trigScalarAux (2 * (u - 3 / 5) - Real.sin (2 * u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - 3 / 5) ^ 2 + 1 / 25)
      (2 * (u - 3 / 5) ^ (2 - 1) * 1 + 0) u :=
    (((hasDerivAt_id u).sub_const (3 / 5)).pow 2).add (hasDerivAt_const u (1 / 25 : ℝ))
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2) (2 * Real.sin u ^ (2 - 1) * Real.cos u) u :=
    (Real.hasDerivAt_sin u).pow 2
  have h3 : HasDerivAt trigScalarAux
      ((2 * (u - 3 / 5) ^ (2 - 1) * 1 + 0) - 2 * Real.sin u ^ (2 - 1) * Real.cos u) u :=
    HasDerivAt.sub h1 h2
  convert h3 using 1
  rw [Real.sin_two_mul]
  ring

/-- Formula for `deriv trigScalarAux u`. -/
@[simp, grind =]
theorem deriv_trigScalarAux (u : ℝ) :
    deriv trigScalarAux u = 2 * (u - 3 / 5) - Real.sin (2 * u) :=
  (hasDerivAt_trigScalarAux u).deriv

/-- The derivative $u \mapsto 2(u - 3/5) - \sin(2u)$ of `trigScalarAux` is strictly increasing on
all of $\mathbb{R}$. -/
theorem strictMono_deriv_trigScalarAux :
    StrictMono (fun u : ℝ ↦ 2 * (u - 3 / 5) - Real.sin (2 * u)) := by
  intro a b hab
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hsin_diff : Real.sin (2 * b) - Real.sin (2 * a) =
      2 * Real.sin (b - a) * Real.cos (b + a) := by
    rw [Real.sin_sub_sin,
      show (2 * b - 2 * a) / 2 = b - a by ring,
      show (2 * b + 2 * a) / 2 = b + a by ring]
  have habs_sin : |Real.sin (b - a)| < b - a := by
    simpa [abs_of_pos hsub_pos] using Real.abs_sin_lt_abs hsub_pos.ne'
  have hprod : Real.sin (b - a) * Real.cos (b + a) ≤ |Real.sin (b - a)| * |Real.cos (b + a)| := by
    rw [← abs_mul]; exact le_abs_self _
  have hle1 : |Real.sin (b - a)| * |Real.cos (b + a)| ≤ |Real.sin (b - a)| * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (b + a)) (abs_nonneg _)
  linarith

/-- Sign of `trigScalarAux` at $0$: `trigScalarAux 0 > 0`. -/
theorem trigScalarAux_zero_pos : 0 < trigScalarAux 0 := by
  unfold trigScalarAux; norm_num

/-- Sign of `trigScalarAux` at $\pi / 6$: `trigScalarAux (\pi / 6) < 0`. -/
theorem trigScalarAux_pi_div_six_neg : trigScalarAux (Real.pi / 6) < 0 := by
  unfold trigScalarAux
  rw [Real.sin_pi_div_six]
  nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]

/-- Sign of `trigScalarAux` at $\pi / 2$: `trigScalarAux (\pi / 2) < 0`. -/
theorem trigScalarAux_pi_div_two_neg : trigScalarAux (Real.pi / 2) < 0 := by
  unfold trigScalarAux
  rw [Real.sin_pi_div_two]
  nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]

/-- Sign of `trigScalarAux` at $2\pi / 3$: `trigScalarAux (2\pi / 3) > 0`. -/
theorem trigScalarAux_two_pi_div_three_pos : 0 < trigScalarAux (2 * Real.pi / 3) := by
  unfold trigScalarAux
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sq_sin_pi_div_three]
  nlinarith [Real.pi_gt_d4]

private theorem not_three_roots_trigScalarAux {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : trigScalarAux a = 0) (hb : trigScalarAux b = 0) (hc : trigScalarAux c = 0) : False := by
  have hdiff : Differentiable ℝ trigScalarAux := fun x ↦
    (hasDerivAt_trigScalarAux x).differentiableAt
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_deriv_eq_slope trigScalarAux hab
    hdiff.continuous.continuousOn hdiff.differentiableOn
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_deriv_eq_slope trigScalarAux hbc
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hd₁ : deriv trigScalarAux ξ₁ = 0 := by rw [hsl₁, ha, hb, sub_zero, zero_div]
  have hd₂ : deriv trigScalarAux ξ₂ = 0 := by rw [hsl₂, hb, hc, sub_zero, zero_div]
  rw [deriv_trigScalarAux] at hd₁ hd₂
  linarith [strictMono_deriv_trigScalarAux (hξ₁.2.trans hξ₂.1)]

/-- The auxiliary scalar equation `trigScalarAux u = 0` has **exactly two** real roots: one in
$(0, \pi/6)$ and one in $(\pi/2, 2\pi/3)$. -/
theorem exists_trigScalarAux_roots :
    ∃ u₁ ∈ Set.Ioo 0 (Real.pi / 6),
      ∃ u₂ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3),
        {u : ℝ | trigScalarAux u = 0} = {u₁, u₂} := by
  have hdiff : Differentiable ℝ trigScalarAux := fun x ↦
    (hasDerivAt_trigScalarAux x).differentiableAt
  have hcont : Continuous trigScalarAux := hdiff.continuous
  have h06 : (0 : ℝ) < Real.pi / 6 := by positivity
  have h23 : Real.pi / 2 < 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  obtain ⟨u₁, hu₁_cc, hu₁_zero⟩ := intermediate_value_Icc' h06.le hcont.continuousOn
    ⟨trigScalarAux_pi_div_six_neg.le, trigScalarAux_zero_pos.le⟩
  obtain ⟨u₂, hu₂_cc, hu₂_zero⟩ := intermediate_value_Icc h23.le hcont.continuousOn
    ⟨trigScalarAux_pi_div_two_neg.le, trigScalarAux_two_pi_div_three_pos.le⟩
  have hu₁_oo : u₁ ∈ Set.Ioo 0 (Real.pi / 6) :=
    ⟨lt_of_le_of_ne hu₁_cc.1 (fun h ↦ by
       have hp := trigScalarAux_zero_pos; rw [h] at hp; linarith),
     lt_of_le_of_ne hu₁_cc.2 (fun h ↦ by
       have hn := trigScalarAux_pi_div_six_neg; rw [← h] at hn; linarith)⟩
  have hu₂_oo : u₂ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨lt_of_le_of_ne hu₂_cc.1 (fun h ↦ by
       have hn := trigScalarAux_pi_div_two_neg; rw [h] at hn; linarith),
     lt_of_le_of_ne hu₂_cc.2 (fun h ↦ by
       have hp := trigScalarAux_two_pi_div_three_pos; rw [← h] at hp; linarith)⟩
  have hu₁₂ : u₁ < u₂ := by linarith [hu₁_oo.2, hu₂_oo.1, Real.pi_pos]
  refine ⟨u₁, hu₁_oo, u₂, hu₂_oo, ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hu_zero ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with h1 | h1
    · exact not_three_roots_trigScalarAux h1 hu₁₂ hu_zero hu₁_zero hu₂_zero
    · rcases lt_or_gt_of_ne hne.2 with h2 | h2
      · exact not_three_roots_trigScalarAux h1 h2 hu₁_zero hu_zero hu₂_zero
      · exact not_three_roots_trigScalarAux hu₁₂ h2 hu₁_zero hu₂_zero hu_zero
  · rintro (rfl | rfl) <;> assumption

/-- Exact root count for `trigScalarAux`: `{u : ℝ | trigScalarAux u = 0}` has cardinality `2`. -/
theorem ncard_trigScalarAux_roots_eq_two :
    {u : ℝ | trigScalarAux u = 0}.ncard = 2 := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hset⟩ := exists_trigScalarAux_roots
  rw [hset, Set.ncard_pair (ne_of_lt (by linarith [hu₁.2, hu₂.1, Real.pi_pos]))]

/-! #### Periodic Solution Lattice and Exact Box Root Count `5` -/

private noncomputable def trigSolPt (u v : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(v - u) / 2 + (k : ℝ) * Real.pi, (v + u) / 2 + (k : ℝ) * Real.pi]

private theorem trigSolPt_injective (u v : ℝ) : Function.Injective (trigSolPt u v) := by
  intro k₁ k₂ h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) h
  change (v - u) / 2 + (k₁ : ℝ) * Real.pi = (v - u) / 2 + (k₂ : ℝ) * Real.pi at h0
  exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero (by linarith))

private theorem trigSolPt_diff (u v : ℝ) (k : ℤ) :
    (trigSolPt u v k).ofLp 1 - (trigSolPt u v k).ofLp 0 = u := by
  change ((v + u) / 2 + (k : ℝ) * Real.pi) - ((v - u) / 2 + (k : ℝ) * Real.pi) = u
  ring

private theorem trigAngleSum_iff_of_root {u : ℝ} (hu_pos : 0 < u) (hu_pi : u < Real.pi)
    (hu_root : trigScalarAux u = 0) (v : ℝ) :
    (Real.sin u * Real.cos v = 3 / 5 - u ∧ Real.sin u * Real.sin v = 1 / 5) ↔
      ∃ k : ℤ, v = Real.arccos ((3 / 5 - u) / Real.sin u) + 2 * (k : ℝ) * Real.pi := by
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_pi
  set c : ℝ := (3 / 5 - u) / Real.sin u
  set s : ℝ := (1 / 5) / Real.sin u
  have hs_pos : 0 < s := div_pos (by norm_num) hsin_pos
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have haux : (u - 3 / 5) ^ 2 + 1 / 25 = Real.sin u ^ 2 := by
      unfold trigScalarAux at hu_root; linarith
    dsimp [c, s]; field_simp [hsin_pos.ne']; linarith
  have hc_lt1 : c < 1 := by nlinarith [sq_pos_of_pos hs_pos]
  have hc_gt_neg1 : -1 < c := by nlinarith [sq_pos_of_pos hs_pos]
  set v₀ : ℝ := Real.arccos c
  have hv₀_cos : Real.cos v₀ = c := Real.cos_arccos hc_gt_neg1.le hc_lt1.le
  have hv₀_sin : Real.sin v₀ = s := by
    dsimp [v₀]
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs_pos.le]
  constructor
  · rintro ⟨hcos, hsin⟩
    have hcv : Real.cos v = Real.cos v₀ := by
      rw [hv₀_cos]; dsimp [c]; rw [eq_div_iff hsin_pos.ne', mul_comm]; exact hcos
    have hsv : Real.sin v = s := by
      dsimp [s]; rw [eq_div_iff hsin_pos.ne', mul_comm]; exact hsin
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcv.symm
    · exact ⟨k, by linarith⟩
    · exfalso
      have hsin_neg : Real.sin v = -s := by
        rw [show v = -v₀ + k * (2 * Real.pi) by linarith,
          Real.sin_add_int_mul_two_pi, Real.sin_neg, hv₀_sin]
      linarith
  · rintro ⟨k, rfl⟩
    rw [show v₀ + 2 * (k : ℝ) * Real.pi = v₀ + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hv₀_cos, hv₀_sin]
    exact ⟨mul_div_cancel₀ _ hsin_pos.ne', mul_div_cancel₀ _ hsin_pos.ne'⟩

private theorem trigSolPt_is_root {u : ℝ} (hu_pos : 0 < u) (hu_pi : u < Real.pi)
    (hu_root : trigScalarAux u = 0) (k : ℤ) :
    trigKinematicsSys (trigSolPt u (Real.arccos ((3 / 5 - u) / Real.sin u)) k) = 0 := by
  set v₀ := Real.arccos ((3 / 5 - u) / Real.sin u)
  rw [trigKinematicsSys_eq_zero_iff, trigSolPt_diff]
  have hsum : (trigSolPt u v₀ k).ofLp 0 + (trigSolPt u v₀ k).ofLp 1 =
      v₀ + 2 * (k : ℝ) * Real.pi := by
    change ((v₀ - u) / 2 + (k : ℝ) * Real.pi) + ((v₀ + u) / 2 + (k : ℝ) * Real.pi) =
      v₀ + 2 * (k : ℝ) * Real.pi
    ring
  rw [hsum]
  exact (trigAngleSum_iff_of_root hu_pos hu_pi hu_root (v₀ + 2 * (k : ℝ) * Real.pi)).mpr ⟨k, rfl⟩

private theorem branch1_mem_box_iff {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ioo 0 (Real.pi / 6))
    (hu₁_root : trigScalarAux u₁ = 0) (k : ℤ) :
    trigSolPt u₁ (Real.arccos ((3 / 5 - u₁) / Real.sin u₁)) k ∈ trigKinematicsBox ↔
      k ∈ ({-1, 0, 1} : Set ℤ) := by
  have hu₁_pi : u₁ < Real.pi := by linarith [hu₁.2, Real.pi_pos]
  have hsin_pos : 0 < Real.sin u₁ := Real.sin_pos_of_pos_of_lt_pi hu₁.1 hu₁_pi
  set c₁ : ℝ := (3 / 5 - u₁) / Real.sin u₁
  have hc₁_pos : 0 < c₁ := div_pos (by linarith [hu₁.2, Real.pi_lt_d4]) hsin_pos
  have hc₁_lt1 : c₁ < 1 := by
    have haux : (u₁ - 3 / 5) ^ 2 + 1 / 25 = Real.sin u₁ ^ 2 := by
      unfold trigScalarAux at hu₁_root; linarith
    have hsq : c₁ ^ 2 + ((1 / 5) / Real.sin u₁) ^ 2 = 1 := by
      dsimp [c₁]; field_simp [hsin_pos.ne']; linarith
    nlinarith [sq_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 5) hsin_pos)]
  set v₁ : ℝ := Real.arccos c₁
  have hv₁_pos : 0 < v₁ := Real.arccos_pos.mpr hc₁_lt1
  have hv₁_hi : v₁ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc₁_pos
  rw [mem_trigKinematicsBox_iff, Fin.forall_fin_two]
  change ((v₁ - u₁) / 2 + (k : ℝ) * Real.pi ∈ Set.Icc (-5 : ℝ) 5 ∧
          (v₁ + u₁) / 2 + (k : ℝ) * Real.pi ∈ Set.Icc (-5 : ℝ) 5) ↔ k ∈ ({-1, 0, 1} : Set ℤ)
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx1_lo, _⟩, ⟨_, hx2_hi⟩⟩
    have hk_le1 : k ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [hu₁.1, hv₁_pos, Real.pi_gt_d4]
    have hk_ge_neg1 : -1 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk_neg2 : (k : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hu₁.1, hv₁_hi, Real.pi_gt_d4]
    omega
  · rintro (rfl | rfl | rfl) <;>
    · push_cast
      exact ⟨⟨by linarith [hu₁.1, hu₁.2, hv₁_pos, hv₁_hi, Real.pi_gt_d4, Real.pi_lt_d4],
              by linarith [hu₁.1, hu₁.2, hv₁_pos, hv₁_hi, Real.pi_gt_d4, Real.pi_lt_d4]⟩,
             ⟨by linarith [hu₁.1, hu₁.2, hv₁_pos, hv₁_hi, Real.pi_gt_d4, Real.pi_lt_d4],
              by linarith [hu₁.1, hu₁.2, hv₁_pos, hv₁_hi, Real.pi_gt_d4, Real.pi_lt_d4]⟩⟩

private theorem branch2_mem_box_iff {u₂ : ℝ}
    (hu₂ : u₂ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3))
    (hu₂_root : trigScalarAux u₂ = 0) (k : ℤ) :
    trigSolPt u₂ (Real.arccos ((3 / 5 - u₂) / Real.sin u₂)) k ∈ trigKinematicsBox ↔
      k ∈ ({-1, 0} : Set ℤ) := by
  have hu₂_pos : 0 < u₂ := by linarith [hu₂.1, Real.pi_pos]
  have hu₂_pi : u₂ < Real.pi := by linarith [hu₂.2, Real.pi_pos]
  have hsin_pos : 0 < Real.sin u₂ := Real.sin_pos_of_pos_of_lt_pi hu₂_pos hu₂_pi
  set c₂ : ℝ := (3 / 5 - u₂) / Real.sin u₂
  have hc₂_gt_neg1 : -1 < c₂ := by
    have haux : (u₂ - 3 / 5) ^ 2 + 1 / 25 = Real.sin u₂ ^ 2 := by
      unfold trigScalarAux at hu₂_root; linarith
    have hsq : c₂ ^ 2 + ((1 / 5) / Real.sin u₂) ^ 2 = 1 := by
      dsimp [c₂]; field_simp [hsin_pos.ne']; linarith
    nlinarith [sq_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 5) hsin_pos)]
  have hc₂_le_num : c₂ ≤ 3 / 5 - u₂ := by
    dsimp [c₂]; rw [div_le_iff₀ hsin_pos]
    nlinarith [Real.sin_le_one u₂, show 3 / 5 - u₂ < 0 by linarith [hu₂.1, Real.pi_gt_d4]]
  have hcos_5pi6 : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]; ring
  have hsqrt3_lt : Real.sqrt 3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc₂_lt_cos : c₂ < Real.cos (5 * Real.pi / 6) := by
    rw [hcos_5pi6]; linarith [hu₂.1, Real.pi_gt_d4]
  set v₂ : ℝ := Real.arccos c₂
  have hv₂_lo : 5 * Real.pi / 6 < v₂ := by
    rw [← Real.arccos_cos (x := 5 * Real.pi / 6) (by positivity) (by linarith [Real.pi_pos])]
    exact Real.arccos_lt_arccos hc₂_gt_neg1.le hc₂_lt_cos (Real.cos_le_one _)
  have hv₂_hi : v₂ < Real.pi := Real.arccos_lt_pi.mpr hc₂_gt_neg1
  rw [mem_trigKinematicsBox_iff, Fin.forall_fin_two]
  change ((v₂ - u₂) / 2 + (k : ℝ) * Real.pi ∈ Set.Icc (-5 : ℝ) 5 ∧
          (v₂ + u₂) / 2 + (k : ℝ) * Real.pi ∈ Set.Icc (-5 : ℝ) 5) ↔ k ∈ ({-1, 0} : Set ℤ)
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx1_lo, _⟩, ⟨_, hx2_hi⟩⟩
    have hk_le0 : k ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [hu₂.1, hv₂_lo, Real.pi_gt_d4]
    have hk_ge_neg1 : -1 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk_neg2 : (k : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hu₂.1, hv₂_hi, Real.pi_gt_d4]
    omega
  · rintro (rfl | rfl) <;>
    · push_cast
      exact ⟨⟨by linarith [hu₂.1, hu₂.2, hv₂_lo, hv₂_hi, Real.pi_gt_d4, Real.pi_lt_d4],
              by linarith [hu₂.1, hu₂.2, hv₂_lo, hv₂_hi, Real.pi_gt_d4, Real.pi_lt_d4]⟩,
             ⟨by linarith [hu₂.1, hu₂.2, hv₂_lo, hv₂_hi, Real.pi_gt_d4, Real.pi_lt_d4],
              by linarith [hu₂.1, hu₂.2, hv₂_lo, hv₂_hi, Real.pi_gt_d4, Real.pi_lt_d4]⟩⟩

private theorem trigKinematicsSys_solutions_eq_union :
    ∃ u₁ ∈ Set.Ioo 0 (Real.pi / 6),
      ∃ u₂ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3),
        trigScalarAux u₁ = 0 ∧ trigScalarAux u₂ = 0 ∧
        {p : EuclideanSpace ℝ (Fin 2) | trigKinematicsSys p = 0} =
          Set.range (trigSolPt u₁ (Real.arccos ((3 / 5 - u₁) / Real.sin u₁))) ∪
          Set.range (trigSolPt u₂ (Real.arccos ((3 / 5 - u₂) / Real.sin u₂))) := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hroots⟩ := exists_trigScalarAux_roots
  have hu₁_root : trigScalarAux u₁ = 0 := by
    have : u₁ ∈ ({u₁, u₂} : Set ℝ) := Set.mem_insert u₁ _
    rwa [← hroots] at this
  have hu₂_root : trigScalarAux u₂ = 0 := by
    have : u₂ ∈ ({u₁, u₂} : Set ℝ) := Set.mem_insert_of_mem u₁ rfl
    rwa [← hroots] at this
  refine ⟨u₁, hu₁, u₂, hu₂, hu₁_root, hu₂_root, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range]
  constructor
  · intro hp
    have hu_mem : p.ofLp 1 - p.ofLp 0 ∈ ({u₁, u₂} : Set ℝ) :=
      hroots ▸ trigScalarAux_eq_zero_of_root hp
    obtain ⟨hcos, hsin⟩ := (trigKinematicsSys_eq_zero_iff p).mp hp
    rcases hu_mem with hu_eq | hu_eq
    · left
      rw [hu_eq] at hcos hsin
      obtain ⟨k, hk⟩ := (trigAngleSum_iff_of_root hu₁.1 (by linarith [hu₁.2, Real.pi_pos])
        hu₁_root (p.ofLp 0 + p.ofLp 1)).mp ⟨hcos, hsin⟩
      refine ⟨k, ?_⟩
      ext i; fin_cases i
      · change (Real.arccos ((3 / 5 - u₁) / Real.sin u₁) - u₁) / 2 + (k : ℝ) * Real.pi = p.ofLp 0
        linarith [hu_eq, hk]
      · change (Real.arccos ((3 / 5 - u₁) / Real.sin u₁) + u₁) / 2 + (k : ℝ) * Real.pi = p.ofLp 1
        linarith [hu_eq, hk]
    · right
      have hu_eq' : p.ofLp 1 - p.ofLp 0 = u₂ := hu_eq
      rw [hu_eq'] at hcos hsin
      obtain ⟨k, hk⟩ := (trigAngleSum_iff_of_root (by linarith [hu₂.1, Real.pi_pos])
        (by linarith [hu₂.2, Real.pi_pos]) hu₂_root (p.ofLp 0 + p.ofLp 1)).mp ⟨hcos, hsin⟩
      refine ⟨k, ?_⟩
      ext i; fin_cases i
      · change (Real.arccos ((3 / 5 - u₂) / Real.sin u₂) - u₂) / 2 + (k : ℝ) * Real.pi = p.ofLp 0
        linarith [hu_eq', hk]
      · change (Real.arccos ((3 / 5 - u₂) / Real.sin u₂) + u₂) / 2 + (k : ℝ) * Real.pi = p.ofLp 1
        linarith [hu_eq', hk]
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact trigSolPt_is_root hu₁.1 (by linarith [hu₁.2, Real.pi_pos]) hu₁_root k
    · exact trigSolPt_is_root (by linarith [hu₂.1, Real.pi_pos])
        (by linarith [hu₂.2, Real.pi_pos]) hu₂_root k

/-- Global infinitude: `trigKinematicsSys` admits infinitely many solutions in $\mathbb{R}^2$. -/
theorem infinite_trigKinematicsSys_solutions :
    {p : EuclideanSpace ℝ (Fin 2) | trigKinematicsSys p = 0}.Infinite := by
  obtain ⟨u₁, _, _, _, _, _, hunion⟩ := trigKinematicsSys_solutions_eq_union
  rw [hunion]
  exact (Set.infinite_range_of_injective (trigSolPt_injective u₁ _)).mono Set.subset_union_left

private theorem trigKinematicsSys_box_solutions_decomp :
    ∃ (f₁ f₂ : ℤ → EuclideanSpace ℝ (Fin 2)),
      Function.Injective f₁ ∧ Function.Injective f₂ ∧
      Disjoint (f₁ '' ({-1, 0, 1} : Set ℤ)) (f₂ '' ({-1, 0} : Set ℤ)) ∧
      {p ∈ trigKinematicsBox | trigKinematicsSys p = 0} =
        f₁ '' ({-1, 0, 1} : Set ℤ) ∪ f₂ '' ({-1, 0} : Set ℤ) := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁_root, hu₂_root, hunion⟩ := trigKinematicsSys_solutions_eq_union
  set v₁ := Real.arccos ((3 / 5 - u₁) / Real.sin u₁)
  set v₂ := Real.arccos ((3 / 5 - u₂) / Real.sin u₂)
  have hu_ne : u₁ ≠ u₂ := ne_of_lt (by linarith [hu₁.2, hu₂.1, Real.pi_pos])
  refine ⟨trigSolPt u₁ v₁, trigSolPt u₂ v₂, trigSolPt_injective u₁ v₁, trigSolPt_injective u₂ v₂,
    ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro p ⟨k₁, _, rfl⟩ ⟨k₂, _, heq⟩
    have hd := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 1 - q.ofLp 0) heq
    rw [trigSolPt_diff, trigSolPt_diff] at hd
    exact hu_ne hd.symm
  · ext p
    simp only [Set.mem_sep_iff, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hp_box, hp_zero⟩
      have hp_mem : p ∈ Set.range (trigSolPt u₁ v₁) ∪ Set.range (trigSolPt u₂ v₂) :=
        hunion ▸ hp_zero
      rcases hp_mem with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨k, (branch1_mem_box_iff hu₁ hu₁_root k).mp hp_box, rfl⟩
      · exact Or.inr ⟨k, (branch2_mem_box_iff hu₂ hu₂_root k).mp hp_box, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨(branch1_mem_box_iff hu₁ hu₁_root k).mpr hk,
          trigSolPt_is_root hu₁.1 (by linarith [hu₁.2, Real.pi_pos]) hu₁_root k⟩
      · exact ⟨(branch2_mem_box_iff hu₂ hu₂_root k).mpr hk,
          trigSolPt_is_root (by linarith [hu₂.1, Real.pi_pos])
            (by linarith [hu₂.2, Real.pi_pos]) hu₂_root k⟩

/-- The solution set of `trigKinematicsSys` inside $[-5, 5]^2$ is finite. -/
theorem finite_trigKinematicsSys_in_box :
    {p ∈ trigKinematicsBox | trigKinematicsSys p = 0}.Finite := by
  obtain ⟨f₁, f₂, _, _, _, hset⟩ := trigKinematicsSys_box_solutions_decomp
  rw [hset]
  exact ((Set.toFinite ({-1, 0, 1} : Set ℤ)).image f₁).union
    ((Set.toFinite ({-1, 0} : Set ℤ)).image f₂)

/-- Exact box root count: `trigKinematicsSys` has **exactly $5$** solutions inside $[-5, 5]^2$. -/
theorem ncard_trigKinematicsSys_in_box_eq_five :
    {p ∈ trigKinematicsBox | trigKinematicsSys p = 0}.ncard = 5 := by
  obtain ⟨f₁, f₂, hinj₁, hinj₂, hdisj, hset⟩ := trigKinematicsSys_box_solutions_decomp
  have hfin₁ : (f₁ '' ({-1, 0, 1} : Set ℤ)).Finite :=
    (Set.toFinite ({-1, 0, 1} : Set ℤ)).image f₁
  have hfin₂ : (f₂ '' ({-1, 0} : Set ℤ)).Finite :=
    (Set.toFinite ({-1, 0} : Set ℤ)).image f₂
  have hc₁ : ({-1, 0, 1} : Set ℤ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]
  have hc₂ : ({-1, 0} : Set ℤ).ncard = 2 := Set.ncard_pair (by decide)
  rw [hset, Set.ncard_union_eq hdisj hfin₁ hfin₂,
    Set.ncard_image_of_injective _ hinj₁, Set.ncard_image_of_injective _ hinj₂, hc₁, hc₂]

end Papers.arxiv_2509_26358

end
