module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Aviv Gibali, Cuijie Zhang,
   Yuchao Tang, "Nonlinear three-operator splitting algorithms with momentum for monotone
   inclusions", arXiv:2511.14050, https://arxiv.org/abs/2511.14050. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weighted Metric Geometry, Operator Classes, and Core Lemmas

Section 2 and early Section 3 preliminaries from
*Nonlinear three-operator splitting algorithms with momentum for monotone inclusions*
(`arXiv:2511.14050v1`):

1. **Metric operator inverse geometry**: for a strongly monotone self-adjoint continuous linear
   operator $S \in \mathcal{P}(\mathcal{H})$ modeled via `MonotoneOperator.IsMetricOperator`,
   properties of $S^{-1}$ (`metricInv`), `IsMetricOperator` bounds for $S^{-1}$, isometric
   identities $\|S u\|_{S^{-1}} = \|u\|_S$ and $\|S^{-1} x\|_S = \|x\|_{S^{-1}}$, weighted
   Cauchy–Schwarz $|\langle x, u \rangle| \le \|x\|_{S^{-1}} \|u\|_S$, and the three-point
   $S$-identity.
2. **Weighted Lipschitz, cocoercivity, and strong monotonicity**: `IsMetricLipschitz`,
   `IsMetricCocoercive`, `IsSetMetricStronglyMonotone`, and `IsMetricOperatorStronglyMonotone`.
3. **Section 2 lemmas & Section 3 standing assumptions (Assumption 3.1, Prop. 3.1)**:
   Morin's three-point cocoercivity lemma (Lemma 2.1), weak-strong demiclosedness
   (Lemma 2.2, delegating to `IsMaximalMonotone.mem_of_tendsto_toWeakSpace_of_tendsto`),
   weighted Opial weak convergence without Fejér monotonicity (Lemma 2.3),
   `ThreeOperatorAssumption`, `MomentumKernelAssumption`, Proposition 3.1 (kernel Lipschitzness,
   maximal monotonicity, and strong monotonicity), and existence/uniqueness of the warped
   resolvent $(M_k + A)^{-1}$.

## Source correspondence

- `momentum.tex:158-174`: `metricInv`, `isMetricOperator_metricInv`,
  `abs_inner_le_metricNormInv`, `two_mul_inner_metric_sub_eq`.
- `momentum.tex:210-225`: `IsMetricLipschitz`, `IsMetricCocoercive`.
- `momentum.tex:226-231` (Lemma 2.1): `IsMetricCocoercive.three_point_le`.
- `momentum.tex:233-235` (Lemma 2.2):
  `IsMaximalMonotone.mem_of_tendsto_toWeakSpace_of_tendsto`.
- `momentum.tex:236-244` (Lemma 2.3):
  `existsUnique_mem_and_tendsto_toWeakSpace_metricOpial`.
- `momentum.tex:249-271` (Assumption 3.1, Prop. 3.1): `ThreeOperatorAssumption`,
  `MomentumKernelAssumption`, `MomentumKernelAssumption.isMetricLipschitz_kernel`,
  `MomentumKernelAssumption.isMaximalMonotone_kernel`,
  `MomentumKernelAssumption.isMetricOperatorStronglyMonotone_kernel`,
  `existsUnique_add_kernel_mem`.

## Formalization Notes

None in this module (Section 3.1–3.3 convergence discrepancies are documented in `Errata.lean`
and `README.md#formalization-notes`).
-/

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_14050

open MonotoneOperator

public section

section MetricIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point $S$-metric identity:
$2 \langle S(x - y), y - z \rangle = \|x - z\|_S^2 - \|x - y\|_S^2 - \|y - z\|_S^2$. -/
theorem two_mul_inner_metric_sub_eq {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x y z : H) :
    2 * ⟪S (x - y), y - z⟫_ℝ =
      metricNorm S (x - z) ^ 2 - metricNorm S (x - y) ^ 2 - metricNorm S (y - z) ^ 2 := by
  have hxz : x - z = (x - y) + (y - z) := by abel
  rw [hxz, metricNorm_add_sq hS, hS.inner_symm]
  ring

/-- A set-valued operator $A : H \to 2^H$ is *$\rho$-strongly monotone w.r.t. $S$* if
$\langle u - v, x - y \rangle \ge \rho \|x - y\|_S^2$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$.
-/
@[nolint defsWithUnderscore, expose]
def IsSetMetricStronglyMonotone {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (_hS : IsMetricOperator S lMin lMax) (ρ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ

theorem isSetMetricStronglyMonotone_def {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (ρ : ℝ) (A : H → Set H) :
    IsSetMetricStronglyMonotone hS ρ A =
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ := rfl

@[simp, grind =]
theorem isSetMetricStronglyMonotone_iff {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {ρ : ℝ} {A : H → Set H} :
    IsSetMetricStronglyMonotone hS ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ :=
  Iff.rfl

/-- A single-valued operator $T : H \to H$ is *$\rho$-strongly monotone w.r.t. $S$* if
$\langle Tx - Ty, x - y \rangle \ge \rho \|x - y\|_S^2$ for all $x, y \in H$. -/
@[nolint defsWithUnderscore, expose]
def IsMetricOperatorStronglyMonotone {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (_hS : IsMetricOperator S lMin lMax) (ρ : ℝ) (T : H → H) : Prop :=
  ∀ x y : H, ρ * metricNorm S (x - y) ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ

theorem isMetricOperatorStronglyMonotone_def {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (ρ : ℝ) (T : H → H) :
    IsMetricOperatorStronglyMonotone hS ρ T =
      ∀ x y : H, ρ * metricNorm S (x - y) ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := rfl

@[simp, grind =]
theorem isMetricOperatorStronglyMonotone_iff {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {ρ : ℝ} {T : H → H} :
    IsMetricOperatorStronglyMonotone hS ρ T ↔
      ∀ x y : H, ρ * metricNorm S (x - y) ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := Iff.rfl

/-- Converting $S$-metric strong monotonicity of $T : H \to H$ to Euclidean strong monotonicity
with constant $\rho \cdot l_{\min}$. -/
theorem IsMetricOperatorStronglyMonotone.isStronglyMonotoneOperator {S : H →L[ℝ] H}
    {lMin lMax : ℝ} {hS : IsMetricOperator S lMin lMax} {ρ : ℝ} {T : H → H}
    (hT : IsMetricOperatorStronglyMonotone hS ρ T) (hρ : 0 ≤ ρ) :
    IsStronglyMonotoneOperator (ρ * lMin) T := by
  intro x y
  have h1 : lMin * ‖x - y‖ ^ 2 ≤ metricNorm S (x - y) ^ 2 := by
    rw [metricNorm_sq hS]
    exact hS.lower_le (x - y)
  have h2 := mul_le_mul_of_nonneg_left h1 hρ
  rw [← mul_assoc] at h2
  calc ρ * lMin * ‖x - y‖ ^ 2 ≤ ρ * metricNorm S (x - y) ^ 2 := h2
    _ ≤ ⟪T x - T y, x - y⟫_ℝ := hT x y

end MetricIdentity

section MetricInverseGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Continuous linear inverse $S^{-1}$ of a metric operator $S \in \mathcal{P}(\mathcal{H})$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def metricInv {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) : H →L[ℝ] H :=
  hS.toContinuousLinearEquiv.symm.toContinuousLinearMap

/-- Definitional unfolding of `metricInv`. -/
theorem metricInv_def {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) :
    metricInv hS = hS.toContinuousLinearEquiv.symm.toContinuousLinearMap := rfl

@[simp]
theorem apply_metricInv {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x : H) :
    S (metricInv hS x) = x :=
  hS.toContinuousLinearEquiv.apply_symm_apply x

@[simp]
theorem metricInv_apply {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x : H) :
    metricInv hS (S x) = x :=
  hS.toContinuousLinearEquiv.symm_apply_apply x

theorem metricInv_isSymmetric {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) :
    (metricInv hS).toLinearMap.IsSymmetric := by
  intro x y
  calc ⟪metricInv hS x, y⟫_ℝ
      = ⟪metricInv hS x, S (metricInv hS y)⟫_ℝ := by rw [apply_metricInv hS y]
    _ = ⟪S (metricInv hS x), metricInv hS y⟫_ℝ := (hS.inner_symm _ _).symm
    _ = ⟪x, metricInv hS y⟫_ℝ := by rw [apply_metricInv hS x]

theorem metricInv_inner_symm {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x y : H) :
    ⟪metricInv hS x, y⟫_ℝ = ⟪x, metricInv hS y⟫_ℝ :=
  metricInv_isSymmetric hS x y

theorem metricInv_inner_comm {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x y : H) :
    ⟪y, metricInv hS x⟫_ℝ = ⟪x, metricInv hS y⟫_ℝ := by
  rw [real_inner_comm, metricInv_inner_symm hS]

private lemma metricInv_upper_bound {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x : H) :
    ⟪x, metricInv hS x⟫_ℝ ≤ lMin⁻¹ * ‖x‖ ^ 2 := by
  set y := metricInv hS x
  have hxy : S y = x := apply_metricInv hS x
  have hlow : lMin * ‖y‖ ^ 2 ≤ ⟪y, x⟫_ℝ := by simpa [hxy] using hS.lower_le y
  have hcs : ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have hy_le : ‖y‖ ≤ lMin⁻¹ * ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · rw [← hy0]; exact mul_nonneg (inv_nonneg.mpr hS.pos_lower.le) (norm_nonneg x)
    · have hmul : lMin * ‖y‖ ≤ ‖x‖ := le_of_mul_le_mul_right (by nlinarith) hy_pos
      exact (le_inv_mul_iff₀ hS.pos_lower).mpr hmul
  calc ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm y x
    _ ≤ ‖y‖ * ‖x‖ := hcs
    _ ≤ (lMin⁻¹ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hy_le (norm_nonneg x)
    _ = lMin⁻¹ * ‖x‖ ^ 2 := by ring

private lemma metricInv_lower_bound {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {u : ℝ} (hu_pos : 0 < u)
    (hS_upper : ∀ z : H, ⟪z, S z⟫_ℝ ≤ u * ‖z‖ ^ 2) (x : H) :
    u⁻¹ * ‖x‖ ^ 2 ≤ ⟪x, metricInv hS x⟫_ℝ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · set y := metricInv hS x
    have hxy : S y = x := apply_metricInv hS x
    have hinner : ‖x‖ ^ 2 = ⟪x, S y⟫_ℝ := by rw [hxy, real_inner_self_eq_norm_sq]
    have hcs : ‖x‖ ^ 2 ≤ metricNorm S x * metricNorm S y := by
      rw [hinner]
      exact (le_abs_self _).trans (abs_inner_metric_le hS x y)
    have hMx : metricNorm S x ≤ Real.sqrt u * ‖x‖ := by
      rw [metricNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hu_pos.le]
      exact Real.sqrt_le_sqrt (hS_upper x)
    have hsq : ‖x‖ ^ 4 ≤ (u * ‖x‖ ^ 2) * ⟪y, S y⟫_ℝ := by
      have h1 : ‖x‖ ^ 2 ≤ (Real.sqrt u * ‖x‖) * metricNorm S y :=
        hcs.trans (mul_le_mul_of_nonneg_right hMx (metricNorm_nonneg S y))
      have hpow := pow_le_pow_left₀ (sq_nonneg ‖x‖) h1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hu_pos.le, metricNorm_sq hS] at hpow
      nlinarith
    have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hdiv : ‖x‖ ^ 2 ≤ u * ⟪y, S y⟫_ℝ := by
      have h4 : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ (u * ⟪y, S y⟫_ℝ) * ‖x‖ ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h4 hx2_pos
    have hinv : u⁻¹ * ‖x‖ ^ 2 ≤ ⟪y, S y⟫_ℝ := (inv_mul_le_iff₀ hu_pos).mpr hdiv
    simpa [y, hxy, real_inner_comm] using hinv

/-- $S^{-1}$ is a metric operator with spectral bounds `(lMax⁻¹, lMin⁻¹)` whenever `0 < lMax`. -/
theorem isMetricOperator_metricInv {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (hlMax : 0 < lMax) :
    IsMetricOperator (metricInv hS) lMax⁻¹ lMin⁻¹ :=
  ⟨metricInv_isSymmetric hS, inv_pos.mpr hlMax,
    metricInv_lower_bound hS hlMax hS.le_upper, metricInv_upper_bound hS⟩

/-- Unconditional metric-operator instance for $S^{-1}$ using `max lMax 1`. -/
theorem isMetricOperator_metricInv_uncond {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) :
    IsMetricOperator (metricInv hS) (max lMax 1)⁻¹ lMin⁻¹ :=
  ⟨metricInv_isSymmetric hS, inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
    metricInv_lower_bound hS (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      fun z ↦ (hS.le_upper z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    metricInv_upper_bound hS⟩

/-- $\|S u\|_{S^{-1}} = \|u\|_S$. -/
@[simp]
theorem metricNorm_metricInv_apply {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (u : H) :
    metricNorm (metricInv hS) (S u) = metricNorm S u := by
  rw [metricNorm_def, metricNorm_def, metricInv_apply, real_inner_comm]

/-- $\|S^{-1} x\|_S = \|x\|_{S^{-1}}$. -/
@[simp]
theorem metricNorm_apply_metricInv {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x : H) :
    metricNorm S (metricInv hS x) = metricNorm (metricInv hS) x := by
  rw [metricNorm_def, metricNorm_def, apply_metricInv, real_inner_comm]

/-- Generalized Cauchy–Schwarz inequality $|\langle x, u \rangle| \le \|x\|_{S^{-1}} \|u\|_S$. -/
theorem abs_inner_le_metricNormInv {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x u : H) :
    |⟪x, u⟫_ℝ| ≤ metricNorm (metricInv hS) x * metricNorm S u := by
  have h1 : ⟪x, u⟫_ℝ = ⟪metricInv hS x, S u⟫_ℝ := by
    calc ⟪x, u⟫_ℝ = ⟪S (metricInv hS x), u⟫_ℝ := by rw [apply_metricInv]
      _ = ⟪metricInv hS x, S u⟫_ℝ := hS.inner_symm (metricInv hS x) u
  rw [h1, ← metricNorm_apply_metricInv hS x]
  exact abs_inner_metric_le hS (metricInv hS x) u

/-- Asymmetric Cauchy–Schwarz bound $|\langle u, x \rangle| \le \|x\|_{S^{-1}} \|u\|_S$. -/
theorem abs_inner_le_metricNormInv_symm {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (u x : H) :
    |⟪u, x⟫_ℝ| ≤ metricNorm (metricInv hS) x * metricNorm S u := by
  rw [real_inner_comm]
  exact abs_inner_le_metricNormInv hS x u

/-- Two-norm Young inequality in the weighted pairing:
$2 \langle x, u \rangle \le \varepsilon \|x\|_{S^{-1}}^2 + \varepsilon^{-1} \|u\|_S^2$. -/
theorem two_mul_inner_le_weighted {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {ε : ℝ} (hε : 0 < ε) (x u : H) :
    2 * ⟪x, u⟫_ℝ ≤ ε * metricNorm (metricInv hS) x ^ 2 + ε⁻¹ * metricNorm S u ^ 2 := by
  have hcs := (le_abs_self ⟪x, u⟫_ℝ).trans (abs_inner_le_metricNormInv hS x u)
  set a := metricNorm (metricInv hS) x
  set b := metricNorm S u
  have hsq : 0 ≤ (Real.sqrt ε * a - Real.sqrt ε⁻¹ * b) ^ 2 := sq_nonneg _
  have hr : Real.sqrt ε * Real.sqrt ε⁻¹ = 1 := by
    rw [← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
  have hid : (Real.sqrt ε * a - Real.sqrt ε⁻¹ * b) ^ 2 =
      ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * (a * b) := by
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt (inv_pos.mpr hε).le]
    have hcross : 2 * (Real.sqrt ε * a) * (Real.sqrt ε⁻¹ * b) =
        2 * (Real.sqrt ε * Real.sqrt ε⁻¹) * (a * b) := by ring
    rw [hcross, hr]
    ring
  linarith

/-- Dual three-point $S^{-1}$-metric identity:
$2 \langle x - y, S^{-1}(y - z) \rangle = \|x - z\|_{S^{-1}}^2 - \|x - y\|_{S^{-1}}^2 -
\|y - z\|_{S^{-1}}^2$. -/
theorem two_mul_inner_metricInv_sub_eq {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (x y z : H) :
    2 * ⟪x - y, metricInv hS (y - z)⟫_ℝ =
      metricNorm (metricInv hS) (x - z) ^ 2 - metricNorm (metricInv hS) (x - y) ^ 2 -
        metricNorm (metricInv hS) (y - z) ^ 2 := by
  have hSinv := isMetricOperator_metricInv_uncond hS
  have hxz : x - z = (x - y) + (y - z) := by abel
  rw [hxz, metricNorm_add_sq hSinv]
  ring

end MetricInverseGeometry

section WeightedOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A single-valued operator $T : H \to H$ is *$L$-Lipschitz continuous w.r.t. $S$* if
$\|Tx - Ty\|_{S^{-1}} \le L \|x - y\|_S$ for all $x, y \in H$. -/
@[nolint defsWithUnderscore, expose]
def IsMetricLipschitz {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (L : ℝ) (T : H → H) : Prop :=
  ∀ x y : H, metricNorm (metricInv hS) (T x - T y) ≤ L * metricNorm S (x - y)

theorem isMetricLipschitz_def {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (L : ℝ) (T : H → H) :
    IsMetricLipschitz hS L T =
      ∀ x y : H, metricNorm (metricInv hS) (T x - T y) ≤ L * metricNorm S (x - y) := rfl

@[simp, grind =]
theorem isMetricLipschitz_iff {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {L : ℝ} {T : H → H} :
    IsMetricLipschitz hS L T ↔
      ∀ x y : H, metricNorm (metricInv hS) (T x - T y) ≤ L * metricNorm S (x - y) := Iff.rfl

/-- An operator $T : H \to H$ that is $L$-Lipschitz w.r.t. $S$ is Lipschitz continuous in the
ambient Hilbert norm. -/
theorem IsMetricLipschitz.lipschitzWith {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {L : ℝ} {T : H → H}
    (hT : IsMetricLipschitz hS L T) (hL : 0 ≤ L) :
    ∃ K : ℝ≥0, LipschitzWith K T := by
  have hSinv := isMetricOperator_metricInv_uncond hS
  set c : ℝ := Real.sqrt (max lMax 1) * L * Real.sqrt (max lMax 1)
  have hc : 0 ≤ c := by positivity
  refine ⟨⟨c, hc⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : Real.sqrt (max lMax 1)⁻¹ * ‖T x - T y‖ ≤
      metricNorm (metricInv hS) (T x - T y) :=
    sqrt_lower_mul_norm_le_metricNorm hSinv (T x - T y)
  have h2 : metricNorm S (x - y) ≤ Real.sqrt (max lMax 1) * ‖x - y‖ :=
    (metricNorm_le_sqrt_upper_mul_norm hS (x - y)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_max_left _ _)) (norm_nonneg _))
  have hm_pos : 0 < Real.sqrt (max lMax 1) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hmul : ‖T x - T y‖ ≤ Real.sqrt (max lMax 1) * metricNorm (metricInv hS) (T x - T y) := by
    have h1' := mul_le_mul_of_nonneg_left h1 hm_pos.le
    rw [← mul_assoc, Real.sqrt_inv, mul_inv_cancel₀ hm_pos.ne', one_mul] at h1'
    exact h1'
  calc ‖T x - T y‖
      ≤ Real.sqrt (max lMax 1) * metricNorm (metricInv hS) (T x - T y) := hmul
    _ ≤ Real.sqrt (max lMax 1) * (L * metricNorm S (x - y)) :=
        mul_le_mul_of_nonneg_left (hT x y) hm_pos.le
    _ ≤ Real.sqrt (max lMax 1) * (L * (Real.sqrt (max lMax 1) * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hL) hm_pos.le
    _ = c * ‖x - y‖ := by ring

/-- A single-valued operator $C : H \to H$ is *$\beta^{-1}$-cocoercive w.r.t. $S$* if
$\langle Cx - Cy, x - y \rangle \ge \beta^{-1} \|Cx - Cy\|_{S^{-1}}^2$ for all $x, y \in H$. -/
@[nolint defsWithUnderscore, expose]
def IsMetricCocoercive {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (β : ℝ) (C : H → H) : Prop :=
  ∀ x y : H, β⁻¹ * metricNorm (metricInv hS) (C x - C y) ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ

theorem isMetricCocoercive_def {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (β : ℝ) (C : H → H) :
    IsMetricCocoercive hS β C =
      ∀ x y : H, β⁻¹ * metricNorm (metricInv hS) (C x - C y) ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ := rfl

@[simp, grind =]
theorem isMetricCocoercive_iff {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {β : ℝ} {C : H → H} :
    IsMetricCocoercive hS β C ↔
      ∀ x y : H, β⁻¹ * metricNorm (metricInv hS) (C x - C y) ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ :=
  Iff.rfl

/-- Every $\beta^{-1}$-cocoercive operator w.r.t. $S$ ($\beta > 0$) is monotone. -/
theorem IsMetricCocoercive.isMonotoneOperator {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {β : ℝ} (hβ : 0 < β) {C : H → H}
    (hC : IsMetricCocoercive hS β C) :
    IsMonotoneOperator C := by
  intro x y
  have hnn : 0 ≤ β⁻¹ * metricNorm (metricInv hS) (C x - C y) ^ 2 := by positivity
  exact hnn.trans (hC x y)

/-- Every $\beta^{-1}$-cocoercive operator w.r.t. $S$ ($\beta > 0$) is $\beta$-Lipschitz w.r.t.
$S$. -/
theorem IsMetricCocoercive.isMetricLipschitz {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {β : ℝ} (hβ : 0 < β) {C : H → H}
    (hC : IsMetricCocoercive hS β C) :
    IsMetricLipschitz hS β C := by
  intro x y
  have h1 : β⁻¹ * metricNorm (metricInv hS) (C x - C y) ^ 2 ≤
      metricNorm (metricInv hS) (C x - C y) * metricNorm S (x - y) :=
    (hC x y).trans ((le_abs_self _).trans (abs_inner_le_metricNormInv hS (C x - C y) (x - y)))
  rcases eq_or_lt_of_le (metricNorm_nonneg (metricInv hS) (C x - C y)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hβ.le (metricNorm_nonneg S _)
  · have h2 : β⁻¹ * metricNorm (metricInv hS) (C x - C y) ≤ metricNorm S (x - y) :=
      le_of_mul_le_mul_right (by nlinarith) hpos
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h3
    exact h3

/-- **Lemma 2.1 (`momentum.tex:226-231`, Morin et al.)**: if $C$ is $\beta^{-1}$-cocoercive
w.r.t. $S$ ($\beta > 0$), then $\langle Cx - Cy, z - y \rangle \ge -\frac{\beta}{4}\|z - x\|_S^2$
for all $x, y, z \in \mathcal{H}$. -/
theorem IsMetricCocoercive.three_point_le {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {β : ℝ} (hβ : 0 < β) {C : H → H}
    (hC : IsMetricCocoercive hS β C) (x y z : H) :
    -(β / 4) * metricNorm S (z - x) ^ 2 ≤ ⟪C x - C y, z - y⟫_ℝ := by
  have hsplit : ⟪C x - C y, z - y⟫_ℝ = ⟪C x - C y, x - y⟫_ℝ + ⟪C x - C y, z - x⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hcs : -⟪C x - C y, z - x⟫_ℝ ≤ metricNorm (metricInv hS) (C x - C y) * metricNorm S (z - x) :=
    (neg_le_abs _).trans (abs_inner_le_metricNormInv hS (C x - C y) (z - x))
  have hcoc : β⁻¹ * metricNorm (metricInv hS) (C x - C y) ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ := hC x y
  set a := metricNorm (metricInv hS) (C x - C y)
  set b := metricNorm S (z - x)
  have hsq : 0 ≤ (1 / Real.sqrt β * a - Real.sqrt β / 2 * b) ^ 2 := sq_nonneg _
  have hmul : (1 / Real.sqrt β) * (Real.sqrt β / 2) = 1 / 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr hβ]
  have hid : (1 / Real.sqrt β * a - Real.sqrt β / 2 * b) ^ 2 =
      β⁻¹ * a ^ 2 + (β / 4) * b ^ 2 - a * b := by
    rw [sub_sq, mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt hβ.le, div_pow,
      Real.sq_sqrt hβ.le]
    have hmid : 2 * ((Real.sqrt β)⁻¹ * a) * (Real.sqrt β / 2 * b) =
        2 * ((1 / Real.sqrt β) * (Real.sqrt β / 2)) * (a * b) := by
      rw [one_div]; ring
    rw [hmid, hmul]
    ring
  linarith

end WeightedOperators

section OpialWeighted

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Uniqueness of weak cluster points in $D$ when $\|x_k - z\|_S$ converges for every $z \in D$. -/
theorem eq_of_tendsto_subseq_toWeakSpace_of_exists_tendsto_metricNorm
    {S : H →L[ℝ] H} {lMin lMax : ℝ} (hS : IsMetricOperator S lMin lMax)
    {D : Set H} {x : ℕ → H}
    (hdist : ∀ z ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k - z)) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {z₁ z₂ : H}
    (hz₁ : z₁ ∈ D) (hz₂ : z₂ ∈ D)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hdist z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hdist z₂ hz₂
  have hdiff : Tendsto (fun k ↦ metricNorm S (x k - z₁) ^ 2 - metricNorm S (x k - z₂) ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid : ∀ w : H, metricNorm S (w - z₁) ^ 2 - metricNorm S (w - z₂) ^ 2 =
      metricNorm S z₁ ^ 2 - metricNorm S z₂ ^ 2 - 2 * ⟪S (z₁ - z₂), w⟫_ℝ := fun w ↦ by
    have h1 : ⟪w, S z₁⟫_ℝ = ⟪S z₁, w⟫_ℝ := real_inner_comm (S z₁) w
    have h2 : ⟪w, S z₂⟫_ℝ = ⟪S z₂, w⟫_ℝ := real_inner_comm (S z₂) w
    rw [metricNorm_sub_sq hS w z₁, metricNorm_sub_sq hS w z₂, h1, h2, map_sub, inner_sub_left]
    ring
  have hφ_in : Tendsto (fun k ↦ ⟪S (z₁ - z₂), x (φ k)⟫_ℝ) atTop (𝓝 ⟪S (z₁ - z₂), z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (S (z₁ - z₂)))
  have hψ_in : Tendsto (fun k ↦ ⟪S (z₁ - z₂), x (ψ k)⟫_ℝ) atTop (𝓝 ⟪S (z₁ - z₂), z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (S (z₁ - z₂)))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 =
      metricNorm S z₁ ^ 2 - metricNorm S z₂ ^ 2 - 2 * ⟪S (z₁ - z₂), z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 =
      metricNorm S z₁ ^ 2 - metricNorm S z₂ ^ 2 - 2 * ⟪S (z₁ - z₂), z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, S (z₁ - z₂)⟫_ℝ = 0 := by
    have hi : ⟪S (z₁ - z₂), z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    rwa [hS.inner_symm] at hi
  rw [← metricNorm_sq hS] at hzero
  exact sub_eq_zero.mp ((metricNorm_eq_zero_iff hS).mp (sq_eq_zero_iff.mp hzero))

/-- **Lemma 2.3 (`momentum.tex:236-244`, weighted Opial lemma without Fejér monotonicity)**:
let $D \subseteq H$ be nonempty, and assume that for every $z \in D$, $\lim_k \|x_k - z\|_S$
exists, and every weak sequential cluster point of $\{x_k\}$ lies in $D$. Then $\{x_k\}$
converges weakly to a unique $x^* \in D$. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_metricOpial
    {S : H →L[ℝ] H} {lMin lMax : ℝ} (hS : IsMetricOperator S lMin lMax)
    {D : Set H} {x : ℕ → H} (hD : D.Nonempty)
    (hdist : ∀ z ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k - z)) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ D) :
    ∃! xStar : H, xStar ∈ D ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hD
  obtain ⟨l₀, hl₀⟩ := hdist z₀ hz₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hl₀)
  have hbdd : Bornology.IsBounded (Set.range x) := by
    have hsqrt : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hS.pos_lower
    refine isBounded_iff_forall_norm_le.mpr ⟨C / Real.sqrt lMin + ‖z₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hm : metricNorm S (x k - z₀) ≤ C := by
      simpa [Real.norm_of_nonneg (metricNorm_nonneg S _)] using
        hC (metricNorm S (x k - z₀)) (mem_range_self k)
    have hn : ‖x k - z₀‖ ≤ C / Real.sqrt lMin := by
      have hs := (sqrt_lower_mul_norm_le_metricNorm hS (x k - z₀)).trans hm
      exact (le_div_iff₀' hsqrt).mpr hs
    linarith [norm_le_norm_sub_add (x k) z₀]
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_eq := eq_of_tendsto_subseq_toWeakSpace_of_exists_tendsto_metricNorm hS hdist hψ hφ₀
      (hcluster _ hψ z hlim_z) hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  exact ⟨xStar, ⟨hxStar_mem, hfull⟩, fun y ⟨_, hy⟩ ↦
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hfull)⟩

end OpialWeighted

section Section3AssumptionsAndProp31

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Assumption 3.1 (i)–(iv) (`momentum.tex:249-268`, operator hypotheses)**:
$A : H \to 2^H$ maximally monotone, $B : H \to H$ monotone and $\mu$-Lipschitz w.r.t. $S$,
$C : H \to H$ $\beta^{-1}$-cocoercive w.r.t. $S$ ($\beta > 0$), and
$\mathrm{zer}(A + B + C) \ne \emptyset$. -/
structure ThreeOperatorAssumption
    {S : H →L[ℝ] H} {lMin lMax : ℝ} (hS : IsMetricOperator S lMin lMax)
    (A : H → Set H) (B C : H → H) (μ β : ℝ) : Prop where
  maximalMonotone_A : IsMaximalMonotone A
  monotone_B : IsMonotoneOperator B
  mu_nonneg : 0 ≤ μ
  lipschitz_B : IsMetricLipschitz hS μ B
  beta_pos : 0 < β
  cocoercive_C : IsMetricCocoercive hS β C
  nonempty_zer : (zeroSet (opAdd A (ofFun fun x ↦ B x + C x))).Nonempty

/-- **Assumption 3.1 (v) (`momentum.tex:266`, kernel hypotheses)**:
$\gamma_k M_k - S$ is $L_k$-Lipschitz w.r.t. $S$ with $L_k \in [0, 1)$ and
$\gamma_k \ge \gamma > 0$. -/
structure MomentumKernelAssumption
    {S : H →L[ℝ] H} {lMin lMax : ℝ} (hS : IsMetricOperator S lMin lMax)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (L : ℕ → ℝ) (γ : ℝ) : Prop where
  gamma_pos : 0 < γ
  gamma_ge : ∀ k, γ ≤ γSeq k
  L_nonneg : ∀ k, 0 ≤ L k
  L_lt_one : ∀ k, L k < 1
  lipschitz_kernel : ∀ k, IsMetricLipschitz hS (L k) (fun x ↦ γSeq k • M k x - S x)

/-- Maximal monotonicity of $A + B + C$ under `ThreeOperatorAssumption`. -/
theorem ThreeOperatorAssumption.maximalMonotone_sum
    {S : H →L[ℝ] H} {lMin lMax : ℝ} {hS : IsMetricOperator S lMin lMax}
    {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (h : ThreeOperatorAssumption hS A B C μ β) :
    IsMaximalMonotone (opAdd A (ofFun fun x ↦ B x + C x)) := by
  have hBC_mono : IsMonotoneOperator (fun x ↦ B x + C x) := fun x y ↦ by
    rw [show (B x + C x) - (B y + C y) = (B x - B y) + (C x - C y) by abel, inner_add_left]
    exact add_nonneg (h.monotone_B x y) (h.cocoercive_C.isMonotoneOperator h.beta_pos x y)
  have hBC_lipS : IsMetricLipschitz hS (μ + β) (fun x ↦ B x + C x) := by
    intro x y
    have hSinv := isMetricOperator_metricInv_uncond hS
    calc metricNorm (metricInv hS) ((B x + C x) - (B y + C y))
        = metricNorm (metricInv hS) ((B x - B y) + (C x - C y)) := by
          congr 1; abel
      _ ≤ metricNorm (metricInv hS) (B x - B y) + metricNorm (metricInv hS) (C x - C y) :=
          metricNorm_add_le hSinv _ _
      _ ≤ μ * metricNorm S (x - y) + β * metricNorm S (x - y) :=
          add_le_add (h.lipschitz_B x y) ((h.cocoercive_C.isMetricLipschitz h.beta_pos) x y)
      _ = (μ + β) * metricNorm S (x - y) := by ring
  obtain ⟨K, hK⟩ := hBC_lipS.lipschitzWith (add_nonneg h.mu_nonneg h.beta_pos.le)
  exact h.maximalMonotone_A.add_ofFun_of_lipschitzWith hBC_mono hK

/-- **Proposition 3.1 (1/3)**: under `MomentumKernelAssumption`, each $M_k$ is
$(2/\gamma)$-Lipschitz w.r.t. $S$. -/
theorem MomentumKernelAssumption.isMetricLipschitz_kernel
    {S : H →L[ℝ] H} {lMin lMax : ℝ} {hS : IsMetricOperator S lMin lMax}
    {M : ℕ → H → H} {γSeq : ℕ → ℝ} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M γSeq L γ) (k : ℕ) :
    IsMetricLipschitz hS (2 / γ) (M k) := by
  intro x y
  have hgk_pos : 0 < γSeq k := hM.gamma_pos.trans_le (hM.gamma_ge k)
  have hSinv := isMetricOperator_metricInv_uncond hS
  have htri : metricNorm (metricInv hS) (γSeq k • (M k x - M k y)) ≤
      (L k + 1) * metricNorm S (x - y) := by
    have heq : γSeq k • (M k x - M k y) =
        ((γSeq k • M k x - S x) - (γSeq k • M k y - S y)) + S (x - y) := by
      rw [map_sub, smul_sub]; abel
    rw [heq]
    calc metricNorm (metricInv hS)
          (((γSeq k • M k x - S x) - (γSeq k • M k y - S y)) + S (x - y))
        ≤ metricNorm (metricInv hS) ((γSeq k • M k x - S x) - (γSeq k • M k y - S y)) +
            metricNorm (metricInv hS) (S (x - y)) := metricNorm_add_le hSinv _ _
      _ ≤ L k * metricNorm S (x - y) + metricNorm S (x - y) := by
          rw [metricNorm_metricInv_apply]
          exact add_le_add (hM.lipschitz_kernel k x y) le_rfl
      _ = (L k + 1) * metricNorm S (x - y) := by ring
  rw [metricNorm_smul, abs_of_pos hgk_pos] at htri
  have hL2 : L k + 1 ≤ 2 := by linarith [hM.L_lt_one k]
  have hscale : (L k + 1) / γSeq k ≤ 2 / γ :=
    div_le_div₀ (by norm_num) hL2 hM.gamma_pos (hM.gamma_ge k)
  calc metricNorm (metricInv hS) (M k x - M k y)
      ≤ ((L k + 1) / γSeq k) * metricNorm S (x - y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hgk_pos]; exact htri
    _ ≤ (2 / γ) * metricNorm S (x - y) :=
        mul_le_mul_of_nonneg_right hscale (metricNorm_nonneg S _)

/-- **Proposition 3.1 (2/3)**: under `MomentumKernelAssumption`, each $M_k$ is
$\frac{1 - L_k}{\gamma_k}$-strongly monotone w.r.t. $S$ (with $\frac{1 - L_k}{\gamma_k} > 0$). -/
theorem MomentumKernelAssumption.isMetricOperatorStronglyMonotone_kernel
    {S : H →L[ℝ] H} {lMin lMax : ℝ} {hS : IsMetricOperator S lMin lMax}
    {M : ℕ → H → H} {γSeq : ℕ → ℝ} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M γSeq L γ) (k : ℕ) :
    IsMetricOperatorStronglyMonotone hS ((1 - L k) / γSeq k) (M k) := by
  intro x y
  have hgk_pos : 0 < γSeq k := hM.gamma_pos.trans_le (hM.gamma_ge k)
  have heq : γSeq k • (M k x - M k y) =
      S (x - y) + ((γSeq k • M k x - S x) - (γSeq k • M k y - S y)) := by
    rw [map_sub, smul_sub]; abel
  have hinner : γSeq k * ⟪M k x - M k y, x - y⟫_ℝ =
      metricNorm S (x - y) ^ 2 +
        ⟪(γSeq k • M k x - S x) - (γSeq k • M k y - S y), x - y⟫_ℝ := by
    calc γSeq k * ⟪M k x - M k y, x - y⟫_ℝ
        = ⟪γSeq k • (M k x - M k y), x - y⟫_ℝ := (real_inner_smul_left _ _ _).symm
      _ = ⟪S (x - y), x - y⟫_ℝ +
            ⟪(γSeq k • M k x - S x) - (γSeq k • M k y - S y), x - y⟫_ℝ := by
          rw [heq, inner_add_left]
      _ = metricNorm S (x - y) ^ 2 +
            ⟪(γSeq k • M k x - S x) - (γSeq k • M k y - S y), x - y⟫_ℝ := by
          rw [metricNorm_sq hS, real_inner_comm]
  have hcs : -⟪(γSeq k • M k x - S x) - (γSeq k • M k y - S y), x - y⟫_ℝ ≤
      L k * metricNorm S (x - y) ^ 2 := by
    calc -⟪(γSeq k • M k x - S x) - (γSeq k • M k y - S y), x - y⟫_ℝ
        ≤ |⟪(γSeq k • M k x - S x) - (γSeq k • M k y - S y), x - y⟫_ℝ| := neg_le_abs _
      _ ≤ metricNorm (metricInv hS) ((γSeq k • M k x - S x) - (γSeq k • M k y - S y)) *
            metricNorm S (x - y) := abs_inner_le_metricNormInv hS _ _
      _ ≤ (L k * metricNorm S (x - y)) * metricNorm S (x - y) :=
          mul_le_mul_of_nonneg_right (hM.lipschitz_kernel k x y) (metricNorm_nonneg S _)
      _ = L k * metricNorm S (x - y) ^ 2 := by ring
  have hmul : (1 - L k) * metricNorm S (x - y) ^ 2 ≤ γSeq k * ⟪M k x - M k y, x - y⟫_ℝ := by
    linarith
  calc ((1 - L k) / γSeq k) * metricNorm S (x - y) ^ 2
      = ((1 - L k) * metricNorm S (x - y) ^ 2) / γSeq k := by ring
    _ ≤ (γSeq k * ⟪M k x - M k y, x - y⟫_ℝ) / γSeq k :=
        div_le_div_of_nonneg_right hmul hgk_pos.le
    _ = ⟪M k x - M k y, x - y⟫_ℝ := by field_simp [hgk_pos.ne']

/-- **Proposition 3.1 (3/3)**: under `MomentumKernelAssumption`, each $M_k$ is maximally
monotone. -/
theorem MomentumKernelAssumption.isMaximalMonotone_kernel
    {S : H →L[ℝ] H} {lMin lMax : ℝ} {hS : IsMetricOperator S lMin lMax}
    {M : ℕ → H → H} {γSeq : ℕ → ℝ} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M γSeq L γ) (k : ℕ) :
    IsMaximalMonotone (ofFun (M k)) := by
  have hgk_pos : 0 < γSeq k := hM.gamma_pos.trans_le (hM.gamma_ge k)
  have hc_nonneg : 0 ≤ (1 - L k) / γSeq k := div_nonneg (by linarith [hM.L_lt_one k]) hgk_pos.le
  have hmono : IsMonotoneOperator (M k) :=
    ((hM.isMetricOperatorStronglyMonotone_kernel k).isStronglyMonotoneOperator
      hc_nonneg).isMonotoneOperator (mul_nonneg hc_nonneg hS.pos_lower.le)
  obtain ⟨K, hK⟩ := (hM.isMetricLipschitz_kernel k).lipschitzWith
    (div_nonneg (by norm_num) hM.gamma_pos.le)
  exact isMaximalMonotone_ofFun_of_continuous hmono hK.continuous

/-- **Well-definedness of the warped resolvent $(M_k + A)^{-1}$**:
for any maximally monotone $A$ and any kernel $M_k$ satisfying `MomentumKernelAssumption`,
every $y \in H$ has a unique $x \in H$ satisfying $y \in (M_k + A)(x)$. -/
theorem existsUnique_add_kernel_mem
    {S : H →L[ℝ] H} {lMin lMax : ℝ} {hS : IsMetricOperator S lMin lMax}
    {A : H → Set H} (hA : IsMaximalMonotone A)
    {M : ℕ → H → H} {γSeq : ℕ → ℝ} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M γSeq L γ) (k : ℕ) (y : H) :
    ∃! x : H, y - M k x ∈ A x := by
  have hgk_pos : 0 < γSeq k := hM.gamma_pos.trans_le (hM.gamma_ge k)
  set c : ℝ := ((1 - L k) / γSeq k) * lMin
  have hc_pos : 0 < c := mul_pos (div_pos (sub_pos.mpr (hM.L_lt_one k)) hgk_pos) hS.pos_lower
  have hstrong : IsStronglyMonotoneOperator c (M k) :=
    (hM.isMetricOperatorStronglyMonotone_kernel k).isStronglyMonotoneOperator
      (div_nonneg (sub_pos.mpr (hM.L_lt_one k)).le hgk_pos.le)
  let G : H → H := fun x ↦ M k x - c • x
  have hG_mono : IsMonotoneOperator G := fun u v ↦ by
    have hsm := hstrong u v
    rw [show G u - G v = (M k u - M k v) - c • (u - v) by simp only [G, smul_sub]; abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨KM, hKM⟩ := (hM.isMetricLipschitz_kernel k).lipschitzWith
    (div_nonneg (by norm_num) hM.gamma_pos.le)
  have hG_lip : LipschitzWith ⟨(KM : ℝ) + c, add_nonneg KM.coe_nonneg hc_pos.le⟩ G := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hMuv : ‖M k u - M k v‖ ≤ (KM : ℝ) * ‖u - v‖ := by
      simpa [dist_eq_norm] using hKM.dist_le_mul u v
    calc ‖G u - G v‖ = ‖(M k u - M k v) - c • (u - v)‖ := by simp only [G, smul_sub]; abel_nf
      _ ≤ ‖M k u - M k v‖ + ‖c • (u - v)‖ := norm_sub_le _ _
      _ = ‖M k u - M k v‖ + c * ‖u - v‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      _ ≤ ((KM : ℝ) + c) * ‖u - v‖ := by linarith
  have hAG_max : IsMaximalMonotone (opAdd A (ofFun G)) :=
    hA.add_ofFun_of_lipschitzWith hG_mono hG_lip
  obtain ⟨x, hx, huniq⟩ := hAG_max.existsUnique_resolvent_eq (inv_pos.mpr hc_pos) (c⁻¹ • y)
  have hiff : ∀ x' : H, y - M k x' ∈ A x' ↔
      ∃ u ∈ opAdd A (ofFun G) x', x' + c⁻¹ • u = c⁻¹ • y := fun x' ↦ by
    constructor
    · intro hmem
      refine ⟨(y - M k x') + G x', ⟨y - M k x', hmem, G x', rfl, rfl⟩, ?_⟩
      simp only [G, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      abel
    · rintro ⟨_, ⟨a, ha, _, rfl, rfl⟩, heq⟩
      have heq' := congr_arg (fun z : H ↦ c • z) heq
      simp only [smul_add, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, G] at heq'
      have ha_eq : a = y - M k x' := by
        calc a = (c • x' + (a + (M k x' - c • x'))) - M k x' := by abel
          _ = y - M k x' := by rw [heq']
      rwa [ha_eq] at ha
  exact ⟨x, (hiff x).mpr hx, fun x' hx' ↦ huniq x' ((hiff x').mp hx')⟩

end Section3AssumptionsAndProp31

section SequenceHelpers

/-- Predecessor indexing helper matching $x_{-1}, x_0, x_1, \dots$ while keeping `ℕ` indexing. -/
@[nolint defsWithUnderscore, expose]
def seqPrev {α : Type*} (xPrev₀ : α) (x : ℕ → α) : ℕ → α
  | 0 => xPrev₀
  | k + 1 => x k

@[simp]
theorem seqPrev_zero {α : Type*} (xPrev₀ : α) (x : ℕ → α) :
    seqPrev xPrev₀ x 0 = xPrev₀ := rfl

@[simp]
theorem seqPrev_succ {α : Type*} (xPrev₀ : α) (x : ℕ → α) (k : ℕ) :
    seqPrev xPrev₀ x (k + 1) = x k := rfl

/-- Telescoping Lyapunov descent from a base index `k₀`: yields boundedness, summability and
convergence to zero of the descent terms, and existence of the Lyapunov limit. -/
theorem lyapunov_descent_summable_and_tendsto
    {V d : ℕ → ℝ} {k₀ : ℕ}
    (hV : ∀ k, k₀ ≤ k → 0 ≤ V k) (hd : ∀ k, k₀ ≤ k → 0 ≤ d k)
    (hdesc : ∀ k, k₀ ≤ k → V (k + 1) + d k ≤ V k) :
    (∀ k, k₀ ≤ k → V k ≤ V k₀) ∧ Summable d ∧ Tendsto d atTop (𝓝 0) ∧
      ∃ l ≥ 0, Tendsto V atTop (𝓝 l) := by
  have hshift := quasi_fejer_additive
    (u := fun m ↦ V (m + k₀)) (b := fun m ↦ d (m + k₀)) (ε := fun _ ↦ 0)
    (fun m ↦ hV _ (Nat.le_add_left k₀ m))
    (fun m ↦ hd _ (Nat.le_add_left k₀ m))
    (fun _ ↦ le_rfl)
    (fun m ↦ by
      have hm := hdesc (m + k₀) (Nat.le_add_left k₀ m)
      rw [show m + 1 + k₀ = m + k₀ + 1 by omega]
      linarith)
    summable_zero
  have hbd : ∀ k, k₀ ≤ k → V k ≤ V k₀ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : k₀ ≤ m + k₀ := Nat.le_add_left k₀ m
      have hstep := hdesc (m + k₀) hm
      have hd0 := hd (m + k₀) hm
      have hVm := ih hm
      rw [show m + 1 + k₀ = m + k₀ + 1 by omega]
      linarith
  have hd_sum : Summable d := (summable_nat_add_iff k₀).mp hshift.1
  have hd_lim : Tendsto d atTop (𝓝 0) := hd_sum.tendsto_atTop_zero
  obtain ⟨l, hl0, hl⟩ := hshift.2.2
  have hl' : Tendsto V atTop (𝓝 l) := (tendsto_add_atTop_iff_nat k₀).mp hl
  exact ⟨hbd, hd_sum, hd_lim, l, hl0, hl'⟩

/-- Global $R$-linear convergence from a contraction of a coercive weighted Lyapunov sequence
starting at index `k₀`. -/
theorem rlinear_of_lyapunov_contraction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {x : ℕ → H} {xStar : H} {V : ℕ → ℝ} {k₀ : ℕ}
    {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hlower : ∀ k, k₀ ≤ k → c * metricNorm S (x k - xStar) ^ 2 ≤ V k)
    (hstep : ∀ k, k₀ ≤ k → (1 + t) * V (k + 1) ≤ V k) :
    ∃ K ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k, ‖x k - xStar‖ ≤ K * r ^ k := by
  set r : ℝ := 1 / Real.sqrt (1 + t)
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_gt : 1 < 1 + t := by linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + t) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by simpa using h1t_gt)
  have hr_pos : 0 < r := one_div_pos.mpr (zero_lt_one.trans hsqrt_gt)
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (zero_lt_one.trans hsqrt_gt)]
    exact hsqrt_gt
  have hr_sq : r ^ 2 = (1 + t)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt h1t_pos.le, one_div]
  have hVk_bound : ∀ m : ℕ, V (m + k₀) ≤ V k₀ * (1 + t)⁻¹ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hstep (m + k₀) (Nat.le_add_left k₀ m)
      have hdiv : V (m + k₀ + 1) ≤ V (m + k₀) * (1 + t)⁻¹ := by
        rw [← le_div_iff₀' h1t_pos] at hm
        simpa [div_eq_mul_inv] using hm
      calc V (m + 1 + k₀) = V (m + k₀ + 1) := by ring_nf
        _ ≤ V (m + k₀) * (1 + t)⁻¹ := hdiv
        _ ≤ (V k₀ * (1 + t)⁻¹ ^ m) * (1 + t)⁻¹ :=
            mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr h1t_pos.le)
        _ = V k₀ * (1 + t)⁻¹ ^ (m + 1) := by rw [pow_succ, mul_assoc]
  have hVk₀_nn : 0 ≤ V k₀ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hlower k₀ le_rfl)
  set Ctail : ℝ := Real.sqrt (V k₀ / (c * lMin)) / r ^ k₀
  have hCtail_nn : 0 ≤ Ctail := by positivity
  let initRatio : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ / r ^ k
  set Cinit : ℝ := (Finset.range (k₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩
    initRatio
  refine ⟨max Ctail Cinit, le_max_of_le_left hCtail_nn, r, ⟨hr_pos, hr_lt⟩, fun k ↦ ?_⟩
  by_cases hk : k₀ ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm_low : c * lMin * ‖x (m + k₀) - xStar‖ ^ 2 ≤ V (m + k₀) := by
      have hl : lMin * ‖x (m + k₀) - xStar‖ ^ 2 ≤ metricNorm S (x (m + k₀) - xStar) ^ 2 := by
        rw [metricNorm_sq hS]; exact hS.lower_le _
      calc c * lMin * ‖x (m + k₀) - xStar‖ ^ 2
          = c * (lMin * ‖x (m + k₀) - xStar‖ ^ 2) := by ring
        _ ≤ c * metricNorm S (x (m + k₀) - xStar) ^ 2 := mul_le_mul_of_nonneg_left hl hc.le
        _ ≤ V (m + k₀) := hlower (m + k₀) (Nat.le_add_left k₀ m)
    have hcl_pos : 0 < c * lMin := mul_pos hc hS.pos_lower
    have hnorm_sq : ‖x (m + k₀) - xStar‖ ^ 2 ≤ (V k₀ / (c * lMin)) * (r ^ m) ^ 2 := by
      have h1 := (le_div_iff₀' hcl_pos).mpr (hm_low.trans (hVk_bound m))
      have hrm : (1 + t)⁻¹ ^ m = (r ^ m) ^ 2 := by
        rw [← hr_sq, ← pow_mul, mul_comm 2 m, pow_mul]
      rw [mul_div_right_comm, hrm] at h1
      exact h1
    have hsqrt_le : ‖x (m + k₀) - xStar‖ ≤ Real.sqrt (V k₀ / (c * lMin)) * r ^ m := by
      calc ‖x (m + k₀) - xStar‖
          = Real.sqrt (‖x (m + k₀) - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((V k₀ / (c * lMin)) * (r ^ m) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
        _ = Real.sqrt (V k₀ / (c * lMin)) * Real.sqrt ((r ^ m) ^ 2) :=
            Real.sqrt_mul (div_nonneg hVk₀_nn hcl_pos.le) _
        _ = Real.sqrt (V k₀ / (c * lMin)) * r ^ m := by
            rw [Real.sqrt_sq (pow_nonneg hr_pos.le m)]
    have hrk₀_pos : 0 < r ^ k₀ := pow_pos hr_pos k₀
    have htail : Real.sqrt (V k₀ / (c * lMin)) * r ^ m = Ctail * r ^ (m + k₀) := by
      dsimp only [Ctail]
      rw [pow_add]
      field_simp [hrk₀_pos.ne']
    exact (hsqrt_le.trans_eq htail).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le _))
  · have hmem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
    have hle : initRatio k ≤ Cinit := Finset.le_sup' initRatio hmem
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hk_le : ‖x k - xStar‖ ≤ Cinit * r ^ k := (div_le_iff₀ hrk_pos).mp hle
    exact hk_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrk_pos.le)

end SequenceHelpers

end

end Papers.arxiv_2511_14050
