module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v1), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.StarTriangleIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Zify
import TauCeti.Data.Fin.Basic

/-!
# Basic Definitions, Conformal Covariance, Ordered Triples, and Triangle Prefactors

This module formalizes the foundational definitions and basic theorems of Sections 2 and 2.1 (and
triangle prefactors of Section 3.1) of Alkalaev and Mandrygin (`arXiv:2507.01904v2`):

1. Squared Euclidean distances `sqDist`, the $n$-point parametric conformal integral
   `conformalIntegral`, the conformality constraint `IsConformalWeights`, and exact agreement
   with `SpecialFunctions.starTriangleIntegral` at $n = 3$.
2. Permutation reindexing `permConfig` and cyclic shift `cycShift` (`finRotate`), symmetric-group
   invariance `conformalIntegral_permConfig`, and Euclidean conformal covariance of
   `conformalIntegral` under translations, linear isometries, positive dilations, and unit-sphere
   Euclidean inversion `EuclideanSpace.inversion`.
3. Ordered index triples `OrderedTriple`, the full set `orderedTripleSet` ($R_n$) with
   cardinality $\binom{n}{3} = n(n-1)(n-2)/6$, the cyclic action `cycAction` by $\mathbb{Z}_n$,
   canonical minimal-sum orbit representatives `masterTripleSet` ($T_n$), avoidance of the last
   vertex $n$ for $n \ge 4$, orbit lengths, and the cardinality formula for $|T_n|$.
4. Dual conformal weights `dualWeight`, closed cyclic arcs `cycArcClosed`, cyclic interval sums
   `cycIntervalSum` ($|\mathbf{a}_{i,j}|$), dual sums `cycIntervalDualSum`
   ($|\mathbf{a}_{i,j}|'$), and the Gamma triangle-factor `triangleFactor`
   ($S_n^{\langle ijk\rangle}$) with cyclic equivariance and its $n = 3$ star-triangle
   specialization.

## Main declarations

* `Papers.arxiv_2507_01904.sqDist`, `Papers.arxiv_2507_01904.conformalIntegral`,
  `Papers.arxiv_2507_01904.IsConformalWeights`,
  `Papers.arxiv_2507_01904.conformalIntegral_three_eq_starTriangleIntegral`.
* `Papers.arxiv_2507_01904.permConfig`, `Papers.arxiv_2507_01904.cycShift`,
  `Papers.arxiv_2507_01904.conformalIntegral_permConfig`,
  `Papers.arxiv_2507_01904.conformalIntegral_add`,
  `Papers.arxiv_2507_01904.conformalIntegral_linearIsometry`,
  `Papers.arxiv_2507_01904.conformalIntegral_smul`,
  `Papers.arxiv_2507_01904.conformalIntegral_inversion`.
* `Papers.arxiv_2507_01904.OrderedTriple`, `Papers.arxiv_2507_01904.orderedTripleSet`,
  `Papers.arxiv_2507_01904.card_orderedTripleSet`,
  `Papers.arxiv_2507_01904.cycAction`, `Papers.arxiv_2507_01904.masterTripleSet`,
  `Papers.arxiv_2507_01904.masterTripleSet_k_lt_pred`,
  `Papers.arxiv_2507_01904.card_orbit_cycAction_of_not_three_dvd`,
  `Papers.arxiv_2507_01904.card_orbit_cycAction_equilateral`,
  `Papers.arxiv_2507_01904.card_masterTripleSet_of_not_three_dvd`,
  `Papers.arxiv_2507_01904.card_masterTripleSet_of_three_dvd`.
* `Papers.arxiv_2507_01904.dualWeight`, `Papers.arxiv_2507_01904.cycArcClosed`,
  `Papers.arxiv_2507_01904.cycIntervalSum`, `Papers.arxiv_2507_01904.cycIntervalDualSum`,
  `Papers.arxiv_2507_01904.triangleFactor`,
  `Papers.arxiv_2507_01904.triangleFactor_three`.

## Source correspondence

* `Arxiv_1.tex`:
  - Eq. `\eqref{indef}`, `\eqref{confcond}`: `sqDist`, `conformalIntegral`, `IsConformalWeights`.
  - Eq. `\eqref{in_transform}`: `conformalIntegral_add`, `conformalIntegral_linearIsometry`,
    `conformalIntegral_smul`, `conformalIntegral_inversion`.
  - Eq. `\eqref{s_invariant}`: `permConfig`, `cycShift`, `conformalIntegral_permConfig`.
  - Eq. `\eqref{Rn}`, `\eqref{num_basis}`: `OrderedTriple`, `orderedTripleSet`,
    `card_orderedTripleSet`.
  - Eq. `\eqref{2.9}`, `\eqref{cord}`: `cycAction`, `masterTripleSet`,
    `masterTripleSet_k_lt_pred`, `card_orbit_cycAction_of_not_three_dvd`,
    `card_orbit_cycAction_of_three_dvd_ne`, `card_orbit_cycAction_equilateral`,
    `card_masterTripleSet_of_not_three_dvd`, `card_masterTripleSet_of_three_dvd`.
  - Eq. `\eqref{angle}`, `\eqref{notations_params}`, `\eqref{star_n}`, `\eqref{star-triangle}`:
    `dualWeight`, `cycArcClosed`, `cycIntervalSum`, `cycIntervalDualSum`, `triangleFactor`,
    `triangleFactor_three`.
-/

public section

namespace Papers.arxiv_2507_01904

open Filter MeasureTheory

/-! ### 1. Squared Distances, Conformal Integral, and Conformality Condition -/

section ConformalIntegral

/-- Squared Euclidean distance $X_{ij} = \|x_i - x_j\|^2$ between the $i$-th and $j$-th external
points in $\mathbb{R}^D$. -/
noncomputable def sqDist {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (i j : Fin n) : ℝ :=
  ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `sqDist`. -/
theorem sqDist_def {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    sqDist x = fun i j ↦ ‖x i - x j‖ ^ 2 := by
  with_unfolding_all rfl

@[simp]
theorem sqDist_apply {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (i j : Fin n) :
    sqDist x i j = ‖x i - x j‖ ^ 2 := by
  with_unfolding_all rfl

/-- Vanishing of the diagonal squared distance $X_{ii} = 0$. -/
theorem sqDist_self {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (i : Fin n) :
    sqDist x i i = 0 := by
  simp [sqDist_apply]

/-- Symmetry $X_{ij} = X_{ji}$ of squared Euclidean distances. -/
theorem sqDist_comm {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (i j : Fin n) :
    sqDist x i j = sqDist x j i := by
  simp [sqDist_apply, norm_sub_rev]

/-- Nonnegativity $0 \le X_{ij}$ of squared Euclidean distances. -/
theorem sqDist_nonneg {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (i j : Fin n) :
    0 ≤ sqDist x i j := by
  rw [sqDist_apply]
  exact sq_nonneg _

/-- Positivity $0 < X_{ij}$ when $x_i \ne x_j$. -/
theorem sqDist_pos_of_ne {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)} {i j : Fin n}
    (h : x i ≠ x j) : 0 < sqDist x i j := by
  rw [sqDist_apply]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))

/-- The $n$-point one-loop parametric conformal integral in $D$ Euclidean dimensions,
$I_n^{\mathbf{a}}(\mathbf{x}) = \pi^{-D/2} \int_{\mathbb{R}^D}
\prod_{i=0}^{n-1} (\|x_0 - x_i\|^2)^{-a_i} \, \mathrm{d}x_0$. -/
noncomputable def conformalIntegral (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ x₀ : EuclideanSpace ℝ (Fin D),
    (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i)

/-- Definitional unfolding of `conformalIntegral`. -/
theorem conformalIntegral_def (D n : ℕ) (a : Fin n → ℝ) :
    conformalIntegral D n a = fun x ↦
      ∫ x₀ : EuclideanSpace ℝ (Fin D),
        (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i) := by
  with_unfolding_all rfl

/-- Evaluation formula for `conformalIntegral`. -/
@[simp]
theorem conformalIntegral_apply (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    conformalIntegral D n a x =
      ∫ x₀ : EuclideanSpace ℝ (Fin D),
        (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i) := by
  with_unfolding_all rfl

/-- The conformality constraint $\sum_{i=0}^{n-1} a_i = D$ on propagator exponents. -/
def IsConformalWeights {D n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, a i = (D : ℝ)

/-- Definitional characterization of `IsConformalWeights`. -/
theorem isConformalWeights_def {D n : ℕ} (a : Fin n → ℝ) :
    IsConformalWeights (D := D) a = (∑ i : Fin n, a i = (D : ℝ)) := by
  with_unfolding_all rfl

@[simp]
theorem isConformalWeights_iff {D n : ℕ} (a : Fin n → ℝ) :
    IsConformalWeights (D := D) a ↔ ∑ i : Fin n, a i = (D : ℝ) := by
  rfl

/-- At $n = 3$, `conformalIntegral` coincides with `SpecialFunctions.starTriangleIntegral`. -/
theorem conformalIntegral_three_eq_starTriangleIntegral (D : ℕ) (a : Fin 3 → ℝ)
    (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    conformalIntegral D 3 a x = SpecialFunctions.starTriangleIntegral D a x := by
  rw [conformalIntegral_apply, SpecialFunctions.starTriangleIntegral_def]

end ConformalIntegral

/-! ### 2. Permutation Action and Euclidean Conformal Covariance -/

section PermAndCovariance

/-- Permutation action $\mathrm{R}(\pi)$ reindexing a tuple $f : \mathrm{Fin}\,n \to \alpha$ by
$i \mapsto f(\pi(i))$, matching $x_i \mapsto x_{\pi(i)}$, $a_i \mapsto a_{\pi(i)}$. -/
def permConfig {n : ℕ} {α : Type*} (π : Equiv.Perm (Fin n)) (f : Fin n → α) : Fin n → α :=
  fun i ↦ f (π i)

/-- Definitional unfolding of `permConfig`. -/
theorem permConfig_def {n : ℕ} {α : Type*} (π : Equiv.Perm (Fin n)) (f : Fin n → α) :
    permConfig π f = fun i ↦ f (π i) := by
  with_unfolding_all rfl

@[simp]
theorem permConfig_apply {n : ℕ} {α : Type*} (π : Equiv.Perm (Fin n)) (f : Fin n → α)
    (i : Fin n) : permConfig π f i = f (π i) := by
  rfl

@[simp]
theorem permConfig_one {n : ℕ} {α : Type*} (f : Fin n → α) :
    permConfig (1 : Equiv.Perm (Fin n)) f = f := by
  rfl

/-- Composition law $\mathrm{R}(\pi \sigma)(f) = \mathrm{R}(\sigma)(\mathrm{R}(\pi)(f))$. -/
theorem permConfig_mul {n : ℕ} {α : Type*} (π σ : Equiv.Perm (Fin n)) (f : Fin n → α) :
    permConfig (π * σ) f = permConfig σ (permConfig π f) := by
  rfl

/-- Longest cyclic shift $C_n = (1\,2\,\dots\,n)$ on `Fin n`, sending $i \mapsto i + 1$. -/
def cycShift (n : ℕ) : Equiv.Perm (Fin n) :=
  finRotate n

/-- Definitional unfolding of `cycShift`. -/
theorem cycShift_def (n : ℕ) : cycShift n = finRotate n := by
  with_unfolding_all rfl

@[simp]
theorem cycShift_apply {n : ℕ} [NeZero n] (i : Fin n) : cycShift n i = i + 1 := by
  rw [cycShift_def]
  exact finRotate_apply i

@[simp]
theorem cycShift_symm_apply {n : ℕ} [NeZero n] (i : Fin n) :
    (cycShift n).symm i = i - 1 := by
  rw [cycShift_def]
  exact finRotate_symm_apply i

/-- Value modulo `n` of an iterated power of `cycShift n`. -/
@[simp]
theorem val_cycShift_pow {n : ℕ} (m : ℕ) (i : Fin n) :
    ((cycShift n ^ m) i : ℕ) = (i + m) % n := by
  rw [cycShift_def]
  exact Fin.coe_finRotate_pow m i

/-- Iterated power of `cycShift n` adds `m` modulo `n`. -/
theorem cycShift_pow_apply {n : ℕ} [NeZero n] (m : ℕ) (i : Fin n) :
    (cycShift n ^ m) i = i + Fin.ofNat n m := by
  apply Fin.ext
  rw [val_cycShift_pow, Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast, Nat.add_mod_mod]

/-- Cyclic shift raises to the identity on the $n$-th power. -/
@[simp]
theorem cycShift_pow_self (n : ℕ) : cycShift n ^ n = 1 := by
  rcases n with _ | n
  · ext i; exact i.elim0
  · ext i
    rw [val_cycShift_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rfl

/-- Permutation invariance of the $n$-point conformal integral for any $\pi \in \mathcal{S}_n$. -/
theorem conformalIntegral_permConfig (D n : ℕ) (π : Equiv.Perm (Fin n)) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    conformalIntegral D n (permConfig π a) (permConfig π x) = conformalIntegral D n a x := by
  rw [conformalIntegral_apply, conformalIntegral_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  refine congr_arg ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * ·) ?_
  exact Finset.prod_equiv π (fun _ ↦ by simp) fun i _ ↦ by simp [permConfig_apply]

/-- Translation invariance of `conformalIntegral`. -/
theorem conformalIntegral_add (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    conformalIntegral D n a (fun i ↦ x i + v) = conformalIntegral D n a x := by
  rw [conformalIntegral_apply, conformalIntegral_apply]
  rw [← integral_add_right_eq_self
    (fun x₀ : EuclideanSpace ℝ (Fin D) ↦
      (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i)) (-v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  refine congr_arg ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * ·) ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_add_eq_sub_sub, show x₀ - x i - v = x₀ + -v - x i by abel]

/-- Orthogonal invariance of `conformalIntegral` under any linear isometry equivalence
$U \in O(D)$. -/
theorem conformalIntegral_linearIsometry (D n : ℕ) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    conformalIntegral D n a (fun i ↦ U (x i)) = conformalIntegral D n a x := by
  rw [conformalIntegral_apply, conformalIntegral_apply]
  have hmp : MeasurePreserving U.toMeasurableEquiv volume volume := by
    simpa [LinearIsometryEquiv.coe_toMeasurableEquiv] using U.measurePreserving
  rw [← hmp.integral_comp'
    (fun y ↦ (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖y - U (x i)‖ ^ 2) ^ (-a i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [LinearIsometryEquiv.coe_toMeasurableEquiv]
  refine congr_arg ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * ·) ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← map_sub, U.norm_map]

/-- Dilation covariance of `conformalIntegral` under $x_i \mapsto c x_i$ for $c > 0$ and
conformal weights $\sum_i a_i = D$. -/
theorem conformalIntegral_smul {D n : ℕ} {a : Fin n → ℝ} (ha : IsConformalWeights (D := D) a)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc : 0 < c) :
    conformalIntegral D n a (fun i ↦ c • x i) =
      (∏ i : Fin n, c ^ (-a i)) * conformalIntegral D n a x := by
  rw [conformalIntegral_apply, conformalIntegral_apply, ← integral_const_mul]
  have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin D) ↦
      (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖y - c • x i‖ ^ 2) ^ (-a i))
    c (hR := hc.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
  have hc_pow_ne : c ^ D ≠ 0 := pow_ne_zero D hc.ne'
  have hmul := congrArg (fun r ↦ c ^ D * r) hscale
  rw [← mul_assoc, mul_inv_cancel₀ hc_pow_ne, one_mul] at hmul
  rw [← hmul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  have hprod : ∏ i : Fin n, (‖c • x₀ - c • x i‖ ^ 2) ^ (-a i) =
      (∏ i : Fin n, (c ^ 2) ^ (-a i)) * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
      Real.mul_rpow (sq_nonneg c) (sq_nonneg _)]
  have hpow2 : (∏ i : Fin n, (c ^ 2) ^ (-a i)) = c ^ (-2 * (D : ℝ)) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    rw [← Real.rpow_sum_of_pos hc2, Finset.sum_neg_distrib,
      (isConformalWeights_iff a).mp ha, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hpowD : (c ^ D : ℝ) * c ^ (-2 * (D : ℝ)) = ∏ i : Fin n, c ^ (-a i) := by
    rw [← Real.rpow_natCast c D, ← Real.rpow_add hc, ← Real.rpow_sum_of_pos hc,
      Finset.sum_neg_distrib, (isConformalWeights_iff a).mp ha]
    congr 1
    ring
  rw [hprod, hpow2]
  calc
    c ^ D * ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
        (c ^ (-2 * (D : ℝ)) * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i)))
      = (c ^ D * c ^ (-2 * (D : ℝ))) *
          ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i)) := by ring
    _ = (∏ i : Fin n, c ^ (-a i)) *
          ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖x₀ - x i‖ ^ 2) ^ (-a i)) := by
      rw [hpowD]

/-- Covariance of `conformalIntegral` under unit-sphere Euclidean inversion
$x_i \mapsto I(x_i) = \|x_i\|^{-2} x_i$ for $0 < D$, nonzero points $x_i \ne 0$, and conformal
weights $\sum_i a_i = D$. -/
theorem conformalIntegral_inversion {D n : ℕ} (hD : 0 < D) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) :
    conformalIntegral D n a (fun i ↦ EuclideanSpace.inversion (x i)) =
      (∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) * conformalIntegral D n a x := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  rw [conformalIntegral_apply, conformalIntegral_apply,
    EuclideanSpace.integral_inversion_eq hD, ← integral_const_mul]
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin D), z ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
  dsimp only
  have hnz : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hprod : ∏ i : Fin n, (‖EuclideanSpace.inversion z - EuclideanSpace.inversion (x i)‖ ^ 2) ^
        (-a i) =
      (∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) *
        (∏ i : Fin n, (‖z‖ ^ 2) ^ a i) *
        ∏ i : Fin n, (‖z - x i‖ ^ 2) ^ (-a i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxi_pos : 0 < ‖x i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hx i))
    rw [EuclideanSpace.norm_inversion_sub_inversion_sq hz (hx i),
      Real.div_rpow (sq_nonneg _) (mul_nonneg hnz.le hxi_pos.le),
      Real.mul_rpow hnz.le hxi_pos.le, div_eq_mul_inv, mul_inv_rev,
      ← Real.rpow_neg hnz.le, ← Real.rpow_neg hxi_pos.le, neg_neg]
    ring
  have hjac : ((‖z‖ ^ 2)⁻¹ ^ D) * ∏ i : Fin n, (‖z‖ ^ 2) ^ a i = 1 := by
    rw [inv_pow, ← Real.rpow_natCast (‖z‖ ^ 2) D, ← Real.rpow_neg hnz.le,
      ← Real.rpow_sum_of_pos hnz, ← Real.rpow_add hnz,
      (isConformalWeights_iff a).mp ha, neg_add_cancel, Real.rpow_zero]
  rw [hprod]
  calc
    (‖z‖ ^ 2)⁻¹ ^ D * ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
        ((∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) *
          (∏ i : Fin n, (‖z‖ ^ 2) ^ a i) *
          ∏ i : Fin n, (‖z - x i‖ ^ 2) ^ (-a i)))
      = ((‖z‖ ^ 2)⁻¹ ^ D * ∏ i : Fin n, (‖z‖ ^ 2) ^ a i) *
          ((∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) *
            ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖z - x i‖ ^ 2) ^ (-a i))) := by ring
    _ = (∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) *
          ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin n, (‖z - x i‖ ^ 2) ^ (-a i)) := by
      rw [hjac, one_mul]

end PermAndCovariance

/-! ### 3. Ordered Index Triples $R_n$, Cyclic Orbits, and Canonical Representatives $T_n$ -/

section OrderedTriples

/-- Strictly ordered index triple $\langle i, j, k \rangle$ with $0 \le i < j < k < n$
(representing 1-based vertex labels $i+1 < j+1 < k+1$). -/
@[ext]
structure OrderedTriple (n : ℕ) where
  /-- First vertex index. -/
  i : Fin n
  /-- Second vertex index. -/
  j : Fin n
  /-- Third vertex index. -/
  k : Fin n
  /-- Strict ordering between the first and second indices. -/
  hij : i < j
  /-- Strict ordering between the second and third indices. -/
  hjk : j < k
  deriving DecidableEq

namespace OrderedTriple

/-- Strict ordering `t.i < t.k` by transitivity. -/
theorem hik {n : ℕ} (t : OrderedTriple n) : t.i < t.k :=
  t.hij.trans t.hjk

/-- Key map into `Fin n × Fin n × Fin n` for `LinearOrder` and `Fintype`. -/
def toProd {n : ℕ} (t : OrderedTriple n) : Fin n × Fin n × Fin n :=
  (t.i, t.j, t.k)

/-- Injectivity of `OrderedTriple.toProd`. -/
theorem toProd_injective (n : ℕ) : Function.Injective (toProd (n := n)) := by
  intro t₁ t₂ h
  cases t₁; cases t₂
  simp only [toProd, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Lexicographic linear order on `OrderedTriple n`. -/
instance instLinearOrder (n : ℕ) : LinearOrder (OrderedTriple n) :=
  LinearOrder.lift' (fun t : OrderedTriple n ↦ toLex (t.i, toLex (t.j, t.k))) fun t₁ t₂ h ↦
    toProd_injective n (by
      have h' := Equiv.injective toLex h
      exact Prod.ext (congrArg Prod.fst h') (Equiv.injective toLex (congrArg Prod.snd h')))

@[simp]
theorem lt_iff {n : ℕ} {t₁ t₂ : OrderedTriple n} :
    t₁ < t₂ ↔ t₁.i < t₂.i ∨ (t₁.i = t₂.i ∧ (t₁.j < t₂.j ∨ t₁.j = t₂.j ∧ t₁.k < t₂.k)) := by
  change toLex (t₁.i, toLex (t₁.j, t₁.k)) < toLex (t₂.i, toLex (t₂.j, t₂.k)) ↔ _
  simp [Prod.Lex.toLex_lt_toLex]

/-- Canonical equivalence with the finite subtype of strictly increasing triples in
`Fin n × Fin n × Fin n`. -/
def equivSubtype (n : ℕ) :
    OrderedTriple n ≃ {p : Fin n × Fin n × Fin n // p.1 < p.2.1 ∧ p.2.1 < p.2.2} where
  toFun t := ⟨(t.i, t.j, t.k), t.hij, t.hjk⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, _, _⟩; rfl

/-- Finite type instance on `OrderedTriple n`. -/
instance instFintype (n : ℕ) : Fintype (OrderedTriple n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- 1-based vertex label sum $(i+1) + (j+1) + (k+1) = i + j + k + 3$. -/
def sumVal {n : ℕ} (t : OrderedTriple n) : ℕ :=
  (t.i : ℕ) + 1 + ((t.j : ℕ) + 1) + ((t.k : ℕ) + 1)

theorem sumVal_def {n : ℕ} (t : OrderedTriple n) :
    t.sumVal = (t.i : ℕ) + 1 + ((t.j : ℕ) + 1) + ((t.k : ℕ) + 1) := by
  with_unfolding_all rfl

/-- Underlying 3-element vertex subset $\{i, j, k\} \subseteq \mathrm{Fin}\,n$. -/
def toFinset {n : ℕ} (t : OrderedTriple n) : Finset (Fin n) :=
  {t.i, t.j, t.k}

theorem toFinset_def {n : ℕ} (t : OrderedTriple n) : t.toFinset = {t.i, t.j, t.k} := by
  with_unfolding_all rfl

@[simp]
theorem mem_toFinset {n : ℕ} (t : OrderedTriple n) (a : Fin n) :
    a ∈ t.toFinset ↔ a = t.i ∨ a = t.j ∨ a = t.k := by
  simp [toFinset_def]

@[simp]
theorem card_toFinset {n : ℕ} (t : OrderedTriple n) : t.toFinset.card = 3 := by
  rw [toFinset_def, Finset.card_triple_eq_three_iff]
  exact ⟨t.hij.ne, t.hik.ne, t.hjk.ne⟩

/-- Injectivity of `OrderedTriple.toFinset`. -/
theorem toFinset_injective (n : ℕ) : Function.Injective (toFinset (n := n)) := by
  intro t₁ t₂ h
  have hord : ∀ (t : OrderedTriple n) (s : Finset (Fin n)) (hs : s.card = 3),
      t.toFinset = s → ![t.i, t.j, t.k] = s.orderEmbOfFin hs := fun t s hs hts ↦
    Finset.orderEmbOfFin_unique hs (fun p ↦ by fin_cases p <;> simp [← hts]) fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide) | exact t.hij | exact t.hik | exact t.hjk
  have hf := (hord t₁ _ t₁.card_toFinset rfl).trans (hord t₂ _ t₁.card_toFinset h.symm).symm
  exact OrderedTriple.ext (congrFun hf 0) (congrFun hf 1) (congrFun hf 2)

/-- Reconstruct an `OrderedTriple n` from any 3-element subset of `Fin n`. -/
def ofFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) : OrderedTriple n where
  i := s.orderEmbOfFin hs 0
  j := s.orderEmbOfFin hs 1
  k := s.orderEmbOfFin hs 2
  hij := (s.orderEmbOfFin hs).strictMono (by decide)
  hjk := (s.orderEmbOfFin hs).strictMono (by decide)

@[simp]
theorem toFinset_ofFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) :
    (ofFinset s hs).toFinset = s := by
  ext x
  rw [mem_toFinset]
  constructor
  · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s hs _
  · intro hx
    rw [← Finset.image_orderEmbOfFin_univ s hs, Finset.mem_image] at hx
    rcases hx with ⟨a, _, ha⟩
    fin_cases a <;> simp [ofFinset, ← ha]

@[simp]
theorem ofFinset_toFinset {n : ℕ} (t : OrderedTriple n) :
    ofFinset t.toFinset t.card_toFinset = t :=
  toFinset_injective n (toFinset_ofFinset t.toFinset t.card_toFinset)

/-- Equivalence between `OrderedTriple n` and the 3-element powerset of `Fin n`. -/
def equivPowersetCard (n : ℕ) :
    OrderedTriple n ≃ ((Finset.univ : Finset (Fin n)).powersetCard 3) where
  toFun t := ⟨t.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, t.card_toFinset⟩⟩
  invFun s := ofFinset s.1 (Finset.mem_powersetCard.mp s.2).2
  left_inv t := ofFinset_toFinset t
  right_inv s := Subtype.ext (toFinset_ofFinset s.1 _)

/-- Equivalence `Fintype.card (OrderedTriple n) = n.choose 3`. -/
theorem card_eq_choose (n : ℕ) : Fintype.card (OrderedTriple n) = n.choose 3 := by
  rw [Fintype.card_congr (equivPowersetCard n), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

end OrderedTriple

/-- The set $R_n = \{\langle i, j, k \rangle \mid 1 \le i < j < k \le n\}$ of all ordered
index triples. -/
def orderedTripleSet (n : ℕ) : Finset (OrderedTriple n) :=
  Finset.univ

theorem orderedTripleSet_def (n : ℕ) : orderedTripleSet n = Finset.univ := by
  with_unfolding_all rfl

@[simp]
theorem mem_orderedTripleSet {n : ℕ} (t : OrderedTriple n) : t ∈ orderedTripleSet n := by
  rw [orderedTripleSet_def]
  exact Finset.mem_univ t

/-- Cardinality formula $|R_n| = \binom{n}{3} = \frac{n(n-1)(n-2)}{6}$. -/
theorem card_orderedTripleSet (n : ℕ) :
    (orderedTripleSet n).card = n * (n - 1) * (n - 2) / 6 := by
  rw [orderedTripleSet_def, Finset.card_univ, OrderedTriple.card_eq_choose,
    Nat.choose_eq_descFactorial_div_factorial]
  have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  rw [hdesc]
  rfl

/-- Cyclic shift action of $m \in \mathbb{N}$ on `OrderedTriple n`: shifts the 3-element subset
by `(cycShift n ^ m)` and sorts back into an ordered triple. -/
def cycAction {n : ℕ} (m : ℕ) (t : OrderedTriple n) : OrderedTriple n :=
  OrderedTriple.ofFinset (t.toFinset.image (cycShift n ^ m))
    (by
      rw [Finset.card_image_of_injective _ (cycShift n ^ m).injective, t.card_toFinset])

theorem cycAction_def {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    cycAction m t = OrderedTriple.ofFinset (t.toFinset.image (cycShift n ^ m))
      (by
        rw [Finset.card_image_of_injective _ (cycShift n ^ m).injective, t.card_toFinset]) := by
  with_unfolding_all rfl

@[simp]
theorem cycAction_toFinset {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    (cycAction m t).toFinset = t.toFinset.image (cycShift n ^ m) := by
  rw [cycAction_def]
  exact OrderedTriple.toFinset_ofFinset _ _

@[simp]
theorem cycAction_zero {n : ℕ} (t : OrderedTriple n) : cycAction 0 t = t := by
  apply OrderedTriple.toFinset_injective
  simp

/-- Additive law for the iterated cyclic action `cycAction`. -/
theorem cycAction_add {n : ℕ} (m₁ m₂ : ℕ) (t : OrderedTriple n) :
    cycAction (m₁ + m₂) t = cycAction m₁ (cycAction m₂ t) := by
  apply OrderedTriple.toFinset_injective
  rw [cycAction_toFinset, cycAction_toFinset, cycAction_toFinset, Finset.image_image]
  refine Finset.image_congr fun x _ ↦ ?_
  change (cycShift n ^ (m₁ + m₂)) x = (cycShift n ^ m₁) ((cycShift n ^ m₂) x)
  rw [pow_add, Equiv.Perm.mul_apply]

@[simp]
theorem cycAction_self {n : ℕ} (t : OrderedTriple n) : cycAction n t = t := by
  apply OrderedTriple.toFinset_injective
  simp

private theorem cycAction_mod {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    cycAction m t = cycAction (m % n) t := by
  apply OrderedTriple.toFinset_injective
  rw [cycAction_toFinset, cycAction_toFinset]
  refine Finset.image_congr fun x _ ↦ ?_
  apply Fin.ext
  rw [val_cycShift_pow, val_cycShift_pow, Nat.add_mod_mod]

/-- Periodic `ZMod n` group action on `OrderedTriple n` induced by `cycAction`. -/
instance instMulActionZMod {n : ℕ} : MulAction (Multiplicative (ZMod n)) (OrderedTriple n) where
  smul g t := cycAction (Multiplicative.toAdd g).val t
  one_smul t := by
    change cycAction (0 : ZMod n).val t = t
    rw [ZMod.val_zero, cycAction_zero]
  mul_smul g₁ g₂ t := by
    rcases n with _ | n
    · exact t.i.elim0
    · change cycAction (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val t =
        cycAction (Multiplicative.toAdd g₁).val (cycAction (Multiplicative.toAdd g₂).val t)
      rw [← cycAction_add, ZMod.val_add]
      exact (cycAction_mod _ t).symm

private theorem zmod_smul_eq_cycAction {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    (Multiplicative.ofAdd (m : ZMod n)) • t = cycAction m t := by
  rcases n with _ | n
  · exact t.i.elim0
  · change cycAction (m : ZMod (n + 1)).val t = cycAction m t
    rw [ZMod.val_natCast]
    exact (cycAction_mod m t).symm

private theorem mem_orbit_iff_exists_cycAction {n : ℕ} (t s : OrderedTriple n) :
    s ∈ MulAction.orbit (Multiplicative (ZMod n)) t ↔ ∃ m < n, cycAction m t = s := by
  rcases n with _ | n
  · exact t.i.elim0
  · constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _, rfl⟩
    · rintro ⟨m, _, rfl⟩
      exact ⟨Multiplicative.ofAdd (m : ZMod (n + 1)), zmod_smul_eq_cycAction m t⟩

/-- Total preorder key `(t.sumVal, t)` used to select the canonical representative of each cyclic
orbit: smallest sum $i+j+k$, breaking ties lexicographically. -/
private def orbitMinKey {n : ℕ} (t : OrderedTriple n) : ℕ ×ₗ OrderedTriple n :=
  toLex (t.sumVal, t)

private theorem orbitMinKey_injective (n : ℕ) : Function.Injective (orbitMinKey (n := n)) := by
  intro t₁ t₂ h
  have h' := Equiv.injective toLex h
  exact congrArg Prod.snd h'

/-- Predicate characterizing canonical master triples: `t` minimizes `(s.sumVal, s)` over its
$\mathbb{Z}_n$-orbit. -/
def IsMasterTriple {n : ℕ} (t : OrderedTriple n) : Prop :=
  ∀ m : ℕ, t.sumVal < (cycAction m t).sumVal ∨
    (t.sumVal = (cycAction m t).sumVal ∧ t ≤ cycAction m t)

theorem isMasterTriple_def {n : ℕ} (t : OrderedTriple n) :
    IsMasterTriple t = (∀ m : ℕ, t.sumVal < (cycAction m t).sumVal ∨
      (t.sumVal = (cycAction m t).sumVal ∧ t ≤ cycAction m t)) := by
  with_unfolding_all rfl

@[simp]
theorem isMasterTriple_iff {n : ℕ} (t : OrderedTriple n) :
    IsMasterTriple t ↔ ∀ m : ℕ, t.sumVal < (cycAction m t).sumVal ∨
      (t.sumVal = (cycAction m t).sumVal ∧ t ≤ cycAction m t) := by
  rfl

private theorem isMasterTriple_iff_orbitMinKey {n : ℕ} (t : OrderedTriple n) :
    IsMasterTriple t ↔ ∀ m : ℕ, orbitMinKey t ≤ orbitMinKey (cycAction m t) := by
  rw [isMasterTriple_iff]
  refine forall_congr' fun m ↦ ?_
  change _ ↔ toLex ((t.sumVal, t) : ℕ × OrderedTriple n) ≤
    toLex (((cycAction m t).sumVal, cycAction m t) : ℕ × OrderedTriple n)
  rw [Prod.Lex.toLex_le_toLex]

private theorem isMasterTriple_iff_lt {n : ℕ} (t : OrderedTriple n) :
    IsMasterTriple t ↔ ∀ m < n, orbitMinKey t ≤ orbitMinKey (cycAction m t) := by
  rw [isMasterTriple_iff_orbitMinKey]
  rcases n with _ | n
  · exact t.i.elim0
  · constructor
    · intro h m _; exact h m
    · intro h m
      rw [cycAction_mod m t]
      exact h _ (Nat.mod_lt m (Nat.succ_pos n))

/-- Decidability instance for `IsMasterTriple`. -/
instance instDecidablePredIsMasterTriple (n : ℕ) :
    DecidablePred (IsMasterTriple (n := n)) := fun t ↦
  decidable_of_iff (∀ m < n, t.sumVal < (cycAction m t).sumVal ∨
      (t.sumVal = (cycAction m t).sumVal ∧ t ≤ cycAction m t))
    (by
      have h : (∀ m < n, t.sumVal < (cycAction m t).sumVal ∨
          (t.sumVal = (cycAction m t).sumVal ∧ t ≤ cycAction m t)) ↔
          ∀ m < n, orbitMinKey t ≤ orbitMinKey (cycAction m t) := by
        refine forall_congr' fun m ↦ forall_congr' fun _ ↦ ?_
        change _ ↔ toLex ((t.sumVal, t) : ℕ × OrderedTriple n) ≤
          toLex (((cycAction m t).sumVal, cycAction m t) : ℕ × OrderedTriple n)
        rw [Prod.Lex.toLex_le_toLex]
      exact h.trans (isMasterTriple_iff_lt t).symm)

/-- Canonical set $T_n \subset R_n$ of minimal-sum $\mathbb{Z}_n$-orbit representatives. -/
def masterTripleSet (n : ℕ) : Finset (OrderedTriple n) :=
  (orderedTripleSet n).filter (IsMasterTriple (n := n))

theorem masterTripleSet_def (n : ℕ) :
    masterTripleSet n = (orderedTripleSet n).filter (IsMasterTriple (n := n)) := by
  with_unfolding_all rfl

@[simp]
theorem mem_masterTripleSet {n : ℕ} (t : OrderedTriple n) :
    t ∈ masterTripleSet n ↔ IsMasterTriple t := by
  simp [masterTripleSet_def]

/-- Every $\mathbb{Z}_n$-orbit contains a unique representative in `masterTripleSet n`. -/
theorem existsUnique_mem_masterTripleSet_of_orbit {n : ℕ} (t : OrderedTriple n) :
    ∃! s ∈ masterTripleSet n, s ∈ MulAction.orbit (Multiplicative (ZMod n)) t := by
  rcases n with _ | n
  · exact t.i.elim0
  · let orb : Finset (OrderedTriple (n + 1)) :=
      (Finset.range (n + 1)).image (fun m ↦ cycAction m t)
    have horb_ne : orb.Nonempty := ⟨cycAction 0 t, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩
    obtain ⟨s, hs_orb, hs_min⟩ := Finset.exists_min_image orb orbitMinKey horb_ne
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hs_orb
    have hs_mem : cycAction m₀ t ∈ MulAction.orbit (Multiplicative (ZMod (n + 1))) t :=
      (mem_orbit_iff_exists_cycAction t _).mpr ⟨m₀, Finset.mem_range.mp hm₀, rfl⟩
    have hs_master : cycAction m₀ t ∈ masterTripleSet (n + 1) := by
      rw [mem_masterTripleSet, isMasterTriple_iff_lt]
      intro k hk
      have hk_orb : cycAction k (cycAction m₀ t) ∈ orb := by
        rw [← cycAction_add, cycAction_mod]
        exact Finset.mem_image.mpr
          ⟨(k + m₀) % (n + 1), Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos n)), rfl⟩
      exact hs_min _ hk_orb
    refine ⟨cycAction m₀ t, ⟨hs_master, hs_mem⟩, ?_⟩
    rintro u ⟨hu_master, hu_orb⟩
    obtain ⟨m₁, hm₁, rfl⟩ := (mem_orbit_iff_exists_cycAction t u).mp hu_orb
    have hm₀_orb : cycAction m₀ t ∈ MulAction.orbit (Multiplicative (ZMod (n + 1)))
        (cycAction m₁ t) := by
      have horb_eq := MulAction.orbit_eq_iff.mpr hu_orb
      rw [horb_eq]
      exact hs_mem
    obtain ⟨k, _, hk⟩ := (mem_orbit_iff_exists_cycAction _ _).mp hm₀_orb
    have hle1 : orbitMinKey (cycAction m₀ t) ≤ orbitMinKey (cycAction m₁ t) :=
      hs_min _ (Finset.mem_image.mpr ⟨m₁, Finset.mem_range.mpr hm₁, rfl⟩)
    have hle2 : orbitMinKey (cycAction m₁ t) ≤ orbitMinKey (cycAction m₀ t) := by
      rw [← hk]
      exact (isMasterTriple_iff_orbitMinKey _).mp ((mem_masterTripleSet _).mp hu_master) k
    exact orbitMinKey_injective _ (le_antisymm hle2 hle1)

/-- Key property of $T_n$ for $n \ge 4$: every master triple avoids the last index $n - 1$, i.e.
in 1-based labels $i, j, k \ne n$. -/
theorem masterTripleSet_k_lt_pred {n : ℕ} (hn : 4 ≤ n) {t : OrderedTriple n}
    (ht : t ∈ masterTripleSet n) : (t.k : ℕ) + 1 < n := by
  by_contra hnot
  have hk_eq : (t.k : ℕ) + 1 = n := by omega
  have hn_pos : 0 < n := by omega
  have hk_last : t.k = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
  have hi_ne : (t.i : ℕ) + 1 < n := by
    have := Nat.lt_of_lt_of_le t.hij (Nat.le_of_lt t.hjk)
    omega
  have hj_ne : (t.j : ℕ) + 1 < n := by
    have := t.hjk
    omega
  let i' : Fin n := ⟨(t.i : ℕ) + 1, hi_ne⟩
  let j' : Fin n := ⟨(t.j : ℕ) + 1, hj_ne⟩
  let k' : Fin n := ⟨0, hn_pos⟩
  have hki : k' ≠ i' := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [k', i'] at hv
  have hkj : k' ≠ j' := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [k', j'] at hv
  have hij' : i' ≠ j' := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [i', j'] at hv
    exact t.hij.ne (Fin.ext (Nat.succ.inj hv))
  have hs_eq : (cycAction 1 t).toFinset = {k', i', j'} := by
    rw [cycAction_toFinset, OrderedTriple.toFinset_def, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton]
    have hsi : (cycShift n ^ 1) t.i = i' := by
      apply Fin.ext
      rw [val_cycShift_pow, Nat.mod_eq_of_lt hi_ne]
    have hsj : (cycShift n ^ 1) t.j = j' := by
      apply Fin.ext
      rw [val_cycShift_pow, Nat.mod_eq_of_lt hj_ne]
    have hsk : (cycShift n ^ 1) t.k = k' := by
      apply Fin.ext
      rw [val_cycShift_pow, hk_last]
      simp [k', Nat.sub_add_cancel hn_pos]
    rw [hsi, hsj, hsk]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hs_sum : (cycAction 1 t).sumVal = t.sumVal + 2 - (n - 1) := by
    have hsum_fin : ∑ x ∈ (cycAction 1 t).toFinset, ((x : ℕ) + 1) = (cycAction 1 t).sumVal := by
      rw [OrderedTriple.toFinset_def, OrderedTriple.sumVal_def]
      rw [Finset.sum_insert (by simp [(cycAction 1 t).hij.ne, (cycAction 1 t).hik.ne]),
        Finset.sum_insert (by simp [(cycAction 1 t).hjk.ne]), Finset.sum_singleton]
      ring
    have hsum_rhs : ∑ x ∈ ({k', i', j'} : Finset (Fin n)), ((x : ℕ) + 1) =
        t.sumVal + 2 - (n - 1) := by
      rw [Finset.sum_insert (by simp [hki, hkj]), Finset.sum_insert (by simp [hij']),
        Finset.sum_singleton]
      simp only [k', i', j', OrderedTriple.sumVal_def]
      omega
    rw [← hsum_fin, hs_eq, hsum_rhs]
  have hmaster := (mem_masterTripleSet t).mp ht
  have hle := (isMasterTriple_iff t).mp hmaster 1
  have hij_nat : (t.i : ℕ) < (t.j : ℕ) := t.hij
  have hjk_nat : (t.j : ℕ) < (t.k : ℕ) := t.hjk
  have hsum_val : t.sumVal = (t.i : ℕ) + 1 + ((t.j : ℕ) + 1) + ((t.k : ℕ) + 1) :=
    t.sumVal_def
  rcases hle with hlt | ⟨heq, _⟩ <;> omega

/-- At $n = 3$, `masterTripleSet 3` consists solely of `⟨0, 1, 2⟩`. -/
theorem masterTripleSet_three :
    masterTripleSet 3 = {⟨0, 1, 2, by decide, by decide⟩} := by
  have hsub : Subsingleton (OrderedTriple 3) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [OrderedTriple.card_eq_choose]; norm_num)
  ext t
  simp only [mem_masterTripleSet, Finset.mem_singleton]
  constructor
  · intro _
    exact Subsingleton.elim t ⟨0, 1, 2, by decide, by decide⟩
  · rintro rfl
    rw [isMasterTriple_iff]
    intro m
    rw [Subsingleton.elim (cycAction m ⟨0, 1, 2, by decide, by decide⟩)
      ⟨0, 1, 2, by decide, by decide⟩]
    exact Or.inr ⟨rfl, le_rfl⟩

/-- An `OrderedTriple n` is equilateral when $3 \mid n$ and its three elements are spaced by
$n / 3$ modulo $n$. -/
def IsEquilateral {n : ℕ} (t : OrderedTriple n) : Prop :=
  3 ∣ n ∧ (t.j : ℕ) = (t.i : ℕ) + n / 3 ∧ (t.k : ℕ) = (t.i : ℕ) + 2 * (n / 3)

theorem isEquilateral_def {n : ℕ} (t : OrderedTriple n) :
    IsEquilateral t =
      (3 ∣ n ∧ (t.j : ℕ) = (t.i : ℕ) + n / 3 ∧ (t.k : ℕ) = (t.i : ℕ) + 2 * (n / 3)) := by
  with_unfolding_all rfl

@[simp]
theorem isEquilateral_iff {n : ℕ} (t : OrderedTriple n) :
    IsEquilateral t ↔
      3 ∣ n ∧ (t.j : ℕ) = (t.i : ℕ) + n / 3 ∧ (t.k : ℕ) = (t.i : ℕ) + 2 * (n / 3) := by
  rfl

private theorem cycShift_pow_ne_self {n m : ℕ} (hm0 : 0 < m) (hm : m < n) (x : Fin n) :
    (cycShift n ^ m) x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_cycShift_pow] at hv
  have hx := x.isLt
  rcases lt_or_ge ((x : ℕ) + m) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem mod_add_eq_of_lt_lt {n a m b : ℕ} (ha : a < n) (hm : m < n)
    (hmod : (a + m) % n = b) : (b < a ∧ a + m = b + n) ∨ (a ≤ b ∧ a + m = b) := by
  rcases lt_or_ge (a + m) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod; right; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; left; omega

private theorem cycAction_eq_self_iff {n m : ℕ} (hm : m < n) (t : OrderedTriple n) :
    cycAction m t = t ↔ m = 0 ∨ (IsEquilateral t ∧ (m = n / 3 ∨ m = 2 * (n / 3))) := by
  have hni := t.i.isLt; have hnj := t.j.isLt; have hnk := t.k.isLt
  have hij : (t.i : ℕ) < (t.j : ℕ) := t.hij
  have hjk : (t.j : ℕ) < (t.k : ℕ) := t.hjk
  constructor
  · intro h
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmem : ∀ x ∈ t.toFinset, (cycShift n ^ m) x ∈ t.toFinset := fun x hx ↦ by
        have hx' : (cycShift n ^ m) x ∈ t.toFinset.image (cycShift n ^ m) :=
          Finset.mem_image_of_mem _ hx
        rwa [← cycAction_toFinset m t, h] at hx'
      have hmi := (OrderedTriple.mem_toFinset t _).mp (hmem t.i (by simp))
      have hmj := (OrderedTriple.mem_toFinset t _).mp (hmem t.j (by simp))
      have hmk := (OrderedTriple.mem_toFinset t _).mp (hmem t.k (by simp))
      have hne_i := cycShift_pow_ne_self hm_pos hm t.i
      have hne_j := cycShift_pow_ne_self hm_pos hm t.j
      have hne_k := cycShift_pow_ne_self hm_pos hm t.k
      have hinj := (cycShift n ^ m).injective
      rcases hmi with hi | hi | hi <;> rcases hmj with hj | hj | hj <;>
        rcases hmk with hk | hk | hk
      all_goals first
        | exact absurd hi hne_i | exact absurd hj hne_j | exact absurd hk hne_k
        | exact absurd (hinj (hi.trans hj.symm)) t.hij.ne
        | exact absurd (hinj (hi.trans hk.symm)) t.hik.ne
        | exact absurd (hinj (hj.trans hk.symm)) t.hjk.ne
        | (have hvi' : ((t.i : ℕ) + m) % n = (t.j : ℕ) := by rw [← val_cycShift_pow m t.i, hi]
           have hvj' : ((t.j : ℕ) + m) % n = (t.k : ℕ) := by rw [← val_cycShift_pow m t.j, hj]
           have hvk' : ((t.k : ℕ) + m) % n = (t.i : ℕ) := by rw [← val_cycShift_pow m t.k, hk]
           rcases mod_add_eq_of_lt_lt hni hm hvi' with ⟨_, _⟩ | ⟨_, h1⟩
           · omega
           · rcases mod_add_eq_of_lt_lt hnj hm hvj' with ⟨_, _⟩ | ⟨_, h2⟩
             · omega
             · rcases mod_add_eq_of_lt_lt hnk hm hvk' with ⟨_, h3⟩ | ⟨_, _⟩
               · exact ⟨⟨⟨m, by omega⟩, by omega, by omega⟩, Or.inl (by omega)⟩
               · omega)
        | (have hvi' : ((t.i : ℕ) + m) % n = (t.k : ℕ) := by rw [← val_cycShift_pow m t.i, hi]
           have hvj' : ((t.j : ℕ) + m) % n = (t.i : ℕ) := by rw [← val_cycShift_pow m t.j, hj]
           have hvk' : ((t.k : ℕ) + m) % n = (t.j : ℕ) := by rw [← val_cycShift_pow m t.k, hk]
           rcases mod_add_eq_of_lt_lt hni hm hvi' with ⟨_, _⟩ | ⟨_, h1⟩
           · omega
           · rcases mod_add_eq_of_lt_lt hnk hm hvk' with ⟨_, h3⟩ | ⟨_, _⟩
             · rcases mod_add_eq_of_lt_lt hnj hm hvj' with ⟨_, h2⟩ | ⟨_, _⟩
               · exact ⟨⟨⟨n - m, by omega⟩, by omega, by omega⟩, Or.inr (by omega)⟩
               · omega
             · omega)
  · rintro (rfl | ⟨⟨⟨q, hq⟩, hj_eq, hk_eq⟩, hm'⟩)
    · exact cycAction_zero t
    · apply OrderedTriple.toFinset_injective
      rw [cycAction_toFinset]
      have hq_div : n / 3 = q := by omega
      rw [hq_div] at hj_eq hk_eq hm'
      have hset : ∀ a b c : Fin n, a ∈ t.toFinset → b ∈ t.toFinset → c ∈ t.toFinset →
          (cycShift n ^ m) t.i = a → (cycShift n ^ m) t.j = b → (cycShift n ^ m) t.k = c →
          t.toFinset.image (cycShift n ^ m) = t.toFinset := fun a b c ha hb hc h1 h2 h3 ↦ by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
          rw [OrderedTriple.mem_toFinset] at hx; rcases hx with rfl | rfl | rfl <;> simp_all
        · rw [Finset.card_image_of_injective _ (cycShift n ^ m).injective]
      rcases hm' with rfl | rfl
      · refine hset t.j t.k t.i (by simp) (by simp) (by simp)
          (Fin.ext (by rw [val_cycShift_pow, ← hj_eq, Nat.mod_eq_of_lt hnj]))
          (Fin.ext (by
            rw [val_cycShift_pow, hj_eq, show (t.i : ℕ) + m + m = (t.i : ℕ) + 2 * m by ring,
              ← hk_eq, Nat.mod_eq_of_lt hnk]))
          (Fin.ext (by
            rw [val_cycShift_pow, hk_eq, show (t.i : ℕ) + 2 * m + m = (t.i : ℕ) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hni]))
      · refine hset t.k t.i t.j (by simp) (by simp) (by simp)
          (Fin.ext (by rw [val_cycShift_pow, ← hk_eq, Nat.mod_eq_of_lt hnk]))
          (Fin.ext (by
            rw [val_cycShift_pow, hj_eq, show (t.i : ℕ) + q + 2 * q = (t.i : ℕ) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hni]))
          (Fin.ext (by
            rw [val_cycShift_pow, hk_eq,
              show (t.i : ℕ) + 2 * q + 2 * q = (t.i : ℕ) + q + n by omega,
              Nat.add_mod_right, ← hj_eq, Nat.mod_eq_of_lt hnj]))

private theorem stabilizer_card_of_not_equilateral {n : ℕ} (hn : 0 < n) {t : OrderedTriple n}
    (ht : ¬ IsEquilateral t) :
    Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) t) = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨1, fun g ↦ Subtype.ext ?_⟩
  rcases (cycAction_eq_self_iff (ZMod.val_lt _) t).mp g.2 with h0 | ⟨heq, _⟩
  · exact (ZMod.val_eq_zero _).mp h0
  · exact absurd heq ht

private theorem stabilizer_card_of_equilateral {n : ℕ} (hn : 3 ≤ n) {t : OrderedTriple n}
    (ht : IsEquilateral t) :
    Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) t) = 3 := by
  have : NeZero n := ⟨by omega⟩
  let q : ℕ := n / 3
  have h3 : 3 * q = n := Nat.mul_div_cancel' ht.1
  have hq0 : 0 < q := by omega
  let e : Fin 3 ≃ MulAction.stabilizer (Multiplicative (ZMod n)) t :=
    { toFun := fun k ↦
        ⟨Multiplicative.ofAdd ((k.1 * q : ℕ) : ZMod n), by
          change cycAction ((k.1 * q : ℕ) : ZMod n).val t = t
          have hkq_lt : k.1 * q < n := by fin_cases k <;> dsimp <;> omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkq_lt, cycAction_eq_self_iff hkq_lt]
          fin_cases k
          · exact Or.inl (by simp)
          · exact Or.inr ⟨ht, Or.inl (by simp [q])⟩
          · exact Or.inr ⟨ht, Or.inr (by simp [q])⟩⟩
      invFun := fun g ↦
        let v := (Multiplicative.toAdd g.1).val
        if v = 0 then 0 else if v = q then 1 else 2
      left_inv := fun k ↦ by
        fin_cases k
        · simp
        · simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : q < n), hq0.ne']
        · change (if (Multiplicative.toAdd (Multiplicative.ofAdd
              (((2 : Fin 3).1 * q : ℕ) : ZMod n))).val = 0 then 0
            else if (Multiplicative.toAdd (Multiplicative.ofAdd
              (((2 : Fin 3).1 * q : ℕ) : ZMod n))).val = q then 1 else 2) = (2 : Fin 3)
          rw [toAdd_ofAdd, ZMod.val_natCast, Fin.val_two,
            Nat.mod_eq_of_lt (by omega : 2 * q < n)]
          split_ifs <;> first | rfl | omega
      right_inv := fun g ↦ by
        apply Subtype.ext
        have hg : cycAction (Multiplicative.toAdd g.1).val t = t := g.2
        rcases (cycAction_eq_self_iff (ZMod.val_lt _) t).mp hg with h0 | ⟨_, hq | h2q⟩
        · simp only [h0, ↓reduceIte, Fin.val_zero, zero_mul, Nat.cast_zero]
          exact Equiv.injective Multiplicative.toAdd ((ZMod.val_eq_zero _).mp h0).symm
        · have hv : (Multiplicative.toAdd g.1).val = q := hq
          simp only [hv, hq0.ne', ↓reduceIte, Fin.val_one, one_mul]
          apply Equiv.injective Multiplicative.toAdd
          apply ZMod.val_injective
          rw [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : q < n), hv]
        · have hv : (Multiplicative.toAdd g.1).val = 2 * q := h2q
          simp only [hv, show 2 * q ≠ 0 by omega, show 2 * q ≠ q by omega, ↓reduceIte]
          apply Equiv.injective Multiplicative.toAdd
          apply ZMod.val_injective
          rw [toAdd_ofAdd, ZMod.val_natCast, Fin.val_two,
            Nat.mod_eq_of_lt (by omega : 2 * q < n), hv] }
  rw [← Nat.card_congr e, Nat.card_fin]

private theorem natCard_orbit_mul_stabilizer {n : ℕ} (hn : 0 < n) (t : OrderedTriple n) :
    Nat.card (MulAction.orbit (Multiplicative (ZMod n)) t) *
        Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) t) = n := by
  classical
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (G := Multiplicative (ZMod n)) t
  rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hmul

/-- When $3 \nmid n$, every $\mathbb{Z}_n$-orbit in `OrderedTriple n` has cardinality $n$. -/
theorem card_orbit_cycAction_of_not_three_dvd {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n)
    (t : OrderedTriple n) :
    Nat.card (MulAction.orbit (Multiplicative (ZMod n)) t) = n := by
  have hmul := natCard_orbit_mul_stabilizer hn t
  rwa [stabilizer_card_of_not_equilateral hn (fun h ↦ h3 h.1), mul_one] at hmul

/-- When $3 \mid n$, every non-equilateral $\mathbb{Z}_n$-orbit in `OrderedTriple n` has
cardinality $n$. -/
theorem card_orbit_cycAction_of_three_dvd_ne {n : ℕ} (hn : 0 < n) {t : OrderedTriple n}
    (hnot : ¬ IsEquilateral t) :
    Nat.card (MulAction.orbit (Multiplicative (ZMod n)) t) = n := by
  have hmul := natCard_orbit_mul_stabilizer hn t
  rwa [stabilizer_card_of_not_equilateral hn hnot, mul_one] at hmul

/-- When $3 \mid n$ and $3 \le n$, the unique equilateral $\mathbb{Z}_n$-orbit has cardinality
$n / 3$. -/
theorem card_orbit_cycAction_equilateral {n : ℕ} (hn : 3 ≤ n) {t : OrderedTriple n}
    (ht : IsEquilateral t) :
    Nat.card (MulAction.orbit (Multiplicative (ZMod n)) t) = n / 3 := by
  have hmul := natCard_orbit_mul_stabilizer (by omega) t
  rw [stabilizer_card_of_equilateral hn ht] at hmul
  omega

private def orbitFinset {n : ℕ} (s : OrderedTriple n) : Finset (OrderedTriple n) :=
  (Finset.range n).image (fun m ↦ cycAction m s)

private theorem mem_orbitFinset {n : ℕ} (s t : OrderedTriple n) :
    t ∈ orbitFinset s ↔ t ∈ MulAction.orbit (Multiplicative (ZMod n)) s := by
  rw [orbitFinset, Finset.mem_image, mem_orbit_iff_exists_cycAction]
  exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, Finset.mem_range.mp hm, h⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, Finset.mem_range.mpr hm, h⟩⟩

private theorem card_orbitFinset {n : ℕ} (s : OrderedTriple n) :
    (orbitFinset s).card = Nat.card (MulAction.orbit (Multiplicative (ZMod n)) s) := by
  classical
  have heq : orbitFinset s = (MulAction.orbit (Multiplicative (ZMod n)) s).toFinset := by
    ext t; rw [mem_orbitFinset, Set.mem_toFinset]
  rw [heq, Set.toFinset_card, Nat.card_eq_fintype_card]

private theorem orbitFinset_biUnion_eq_univ {n : ℕ} :
    (masterTripleSet n).biUnion (orbitFinset (n := n)) = Finset.univ := by
  ext t
  simp only [Finset.mem_biUnion, mem_orbitFinset, Finset.mem_univ, iff_true]
  obtain ⟨s, ⟨hs_mem, hs_orb⟩, _⟩ := existsUnique_mem_masterTripleSet_of_orbit t
  exact ⟨s, hs_mem, (MulAction.orbit_eq_iff.mpr hs_orb).symm ▸ MulAction.mem_orbit_self _⟩

private theorem orbitFinset_pairwiseDisjoint {n : ℕ} :
    ((masterTripleSet n : Set (OrderedTriple n))).PairwiseDisjoint (orbitFinset (n := n)) := by
  intro s₁ hs₁ s₂ hs₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [mem_orbitFinset] at ht₁ ht₂
  have horb1 : s₁ ∈ MulAction.orbit (Multiplicative (ZMod n)) t :=
    (MulAction.orbit_eq_iff.mpr ht₁).symm ▸ MulAction.mem_orbit_self _
  have horb2 : s₂ ∈ MulAction.orbit (Multiplicative (ZMod n)) t :=
    (MulAction.orbit_eq_iff.mpr ht₂).symm ▸ MulAction.mem_orbit_self _
  obtain ⟨u, _, hu⟩ := existsUnique_mem_masterTripleSet_of_orbit t
  exact hne ((hu s₁ ⟨hs₁, horb1⟩).trans (hu s₂ ⟨hs₂, horb2⟩).symm)

private theorem isEquilateral_cycAction {n m : ℕ} (t : OrderedTriple n) (ht : IsEquilateral t) :
    IsEquilateral (cycAction m t) := by
  rcases n with _ | n
  · exact t.i.elim0
  · have hn3 : 3 ≤ n + 1 := by
      rcases ht.1 with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq
      omega
    have hcard := card_orbit_cycAction_equilateral hn3 ht
    by_contra hnot
    have hcard' := card_orbit_cycAction_of_three_dvd_ne (Nat.succ_pos n) hnot
    have hmem : cycAction m t ∈ MulAction.orbit (Multiplicative (ZMod (n + 1))) t :=
      (mem_orbit_iff_exists_cycAction t _).mpr ⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n),
        (cycAction_mod m t).symm⟩
    rw [MulAction.orbit_eq_iff.mpr hmem] at hcard'
    omega

private theorem existsUnique_equilateral_masterTriple {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    ∃! s ∈ masterTripleSet n, IsEquilateral s := by
  let q : ℕ := n / 3
  have h3q : 3 * q = n := Nat.mul_div_cancel' h3
  let t₀ : OrderedTriple n := ⟨⟨0, by omega⟩, ⟨q, by omega⟩, ⟨2 * q, by omega⟩,
    by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
  have ht₀ : IsEquilateral t₀ := ⟨h3, by simp [t₀, q], by simp [t₀, q]⟩
  obtain ⟨s, ⟨hs_master, hs_orb⟩, _⟩ := existsUnique_mem_masterTripleSet_of_orbit t₀
  obtain ⟨m, _, rfl⟩ := (mem_orbit_iff_exists_cycAction t₀ s).mp hs_orb
  refine ⟨cycAction m t₀, ⟨hs_master, isEquilateral_cycAction t₀ ht₀⟩, ?_⟩
  rintro u ⟨hu_master, hu_eq⟩
  have hnk := u.k.isLt
  have hj_lt : (u.i : ℕ) + n / 3 < n := by have := hu_eq.2.1; have := hu_eq.2.2; omega
  have hk_lt : (u.i : ℕ) + 2 * (n / 3) < n := by have := hu_eq.2.2; omega
  have hu_t₀ : u = cycAction (u.i : ℕ) t₀ := by
    apply OrderedTriple.toFinset_injective
    rw [cycAction_toFinset]
    have hsi : (cycShift n ^ (u.i : ℕ)) t₀.i = u.i :=
      Fin.ext (by rw [val_cycShift_pow]; simp [t₀, Nat.mod_eq_of_lt u.i.isLt])
    have hsj : (cycShift n ^ (u.i : ℕ)) t₀.j = u.j :=
      Fin.ext (by
        rw [val_cycShift_pow, hu_eq.2.1]; dsimp [t₀, q]
        rw [add_comm (n / 3) (u.i : ℕ), Nat.mod_eq_of_lt hj_lt])
    have hsk : (cycShift n ^ (u.i : ℕ)) t₀.k = u.k :=
      Fin.ext (by
        rw [val_cycShift_pow, hu_eq.2.2]; dsimp [t₀, q]
        rw [add_comm (2 * (n / 3)) (u.i : ℕ), Nat.mod_eq_of_lt hk_lt])
    rw [OrderedTriple.toFinset_def, OrderedTriple.toFinset_def,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton, hsi, hsj, hsk]
  have hu_orb : u ∈ MulAction.orbit (Multiplicative (ZMod n)) t₀ := by
    rw [hu_t₀]
    exact (mem_orbit_iff_exists_cycAction t₀ _).mpr ⟨u.i, u.i.isLt, rfl⟩
  obtain ⟨_, _, hr_uniq⟩ := existsUnique_mem_masterTripleSet_of_orbit t₀
  exact (hr_uniq u ⟨hu_master, hu_orb⟩).trans (hr_uniq (cycAction m t₀) ⟨hs_master, hs_orb⟩).symm

/-- Cardinality of $T_n$ when $3 \nmid n$ (eq. `\eqref{cord}`):
$|T_n| = \frac{(n - 2)(n - 1)}{6}$. -/
theorem card_masterTripleSet_of_not_three_dvd {n : ℕ} (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    (masterTripleSet n).card = (n - 2) * (n - 1) / 6 := by
  have hsum : Fintype.card (OrderedTriple n) =
      ∑ s ∈ masterTripleSet n, (orbitFinset s).card := by
    rw [← Finset.card_univ, ← orbitFinset_biUnion_eq_univ,
      Finset.card_biUnion orbitFinset_pairwiseDisjoint]
  have hconst : ∀ s ∈ masterTripleSet n, (orbitFinset s).card = n := fun s _ ↦ by
    rw [card_orbitFinset]; exact card_orbit_cycAction_of_not_three_dvd (by omega) h3 s
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    ← Finset.card_univ, ← orderedTripleSet_def, card_orderedTripleSet] at hsum
  have hdiv : 6 ∣ n * ((n - 2) * (n - 1)) := by
    have hd : Nat.factorial 3 ∣ n.descFactorial 3 := Nat.factorial_dvd_descFactorial n 3
    rw [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one] at hd
    simpa [mul_comm, mul_assoc, mul_left_comm] using hd
  have h2 : 2 ∣ (n - 2) * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨(k - 1) * (n - 1), ?_⟩
      rw [show n - 2 = 2 * (k - 1) by omega]; ring
    · refine ⟨(n - 2) * k, ?_⟩
      rw [show n - 1 = 2 * k by omega]; ring
  have h3' : 3 ∣ (n - 2) * (n - 1) :=
    (Nat.Prime.dvd_mul Nat.prime_three).mp (dvd_trans (by decide : 3 ∣ 6) hdiv) |>.resolve_left h3
  obtain ⟨q, hq⟩ := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3'
  have heq : (masterTripleSet n).card * n = q * n := by
    have hmul : n * (n - 1) * (n - 2) = 6 * (q * n) := by
      calc n * (n - 1) * (n - 2) = (n - 2) * (n - 1) * n := by ring
        _ = 6 * (q * n) := by rw [hq]; ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 6)] at hsum
    exact hsum.symm
  rw [hq, Nat.mul_div_right _ (by decide : 0 < 6)]
  exact Nat.eq_of_mul_eq_mul_right (by omega) heq

/-- Cardinality of $T_n$ when $3 \mid n$ and $3 \le n$ (eq. `\eqref{cord}`):
$|T_n| = \frac{n(n - 3)}{6} + 1$. -/
theorem card_masterTripleSet_of_three_dvd {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    (masterTripleSet n).card = n * (n - 3) / 6 + 1 := by
  obtain ⟨s₀, ⟨hs₀_mem, hs₀_eq⟩, hs₀_uniq⟩ := existsUnique_equilateral_masterTriple hn h3
  have hsum : Fintype.card (OrderedTriple n) =
      ∑ s ∈ masterTripleSet n, (orbitFinset s).card := by
    rw [← Finset.card_univ, ← orbitFinset_biUnion_eq_univ,
      Finset.card_biUnion orbitFinset_pairwiseDisjoint]
  rw [← Finset.add_sum_erase _ _ hs₀_mem] at hsum
  have hcard_s₀ : (orbitFinset s₀).card = n / 3 := by
    rw [card_orbitFinset]; exact card_orbit_cycAction_equilateral hn hs₀_eq
  have hconst : ∀ s ∈ (masterTripleSet n).erase s₀, (orbitFinset s).card = n := fun s hs ↦ by
    have hnot : ¬ IsEquilateral s := fun heq ↦ Finset.ne_of_mem_erase hs
      (hs₀_uniq s ⟨Finset.mem_of_mem_erase hs, heq⟩)
    rw [card_orbitFinset]; exact card_orbit_cycAction_of_three_dvd_ne (by omega) hnot
  rw [hcard_s₀, Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hs₀_mem,
    smul_eq_mul, ← Finset.card_univ, ← orderedTripleSet_def, card_orderedTripleSet] at hsum
  rcases h3 with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  have h2 : 2 ∣ q * (q - 1) := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (q - 1), ?_⟩; rw [hk]; ring
    · refine ⟨q * k, ?_⟩; rw [show q - 1 = 2 * k by omega]; ring
  obtain ⟨m, hm⟩ := h2
  have hdiv_n : (3 * q) * (3 * q - 3) = 6 * (3 * m) := by
    rw [show 3 * q - 3 = 3 * (q - 1) by omega]
    calc 3 * q * (3 * (q - 1)) = 9 * (q * (q - 1)) := by ring
      _ = 6 * (3 * m) := by rw [hm]; ring
  have hmul_lhs : (3 * q) * (3 * q - 1) * (3 * q - 2) = 6 * (q + (3 * m) * (3 * q)) := by
    have h1 : (3 * q - 1) * (3 * q - 2) = 9 * (q * (q - 1)) + 2 := by
      zify [show 1 ≤ 3 * q by omega, show 2 ≤ 3 * q by omega, hq]; ring
    calc (3 * q) * (3 * q - 1) * (3 * q - 2)
        = (3 * q) * ((3 * q - 1) * (3 * q - 2)) := by ring
      _ = (3 * q) * (9 * (q * (q - 1)) + 2) := by rw [h1]
      _ = (3 * q) * (6 * (3 * m) + 2) := by rw [hm]; ring
      _ = 6 * (q + (3 * m) * (3 * q)) := by ring
  rw [hmul_lhs, Nat.mul_div_right _ (by decide : 0 < 6),
    Nat.mul_div_right _ (by decide : 0 < 3)] at hsum
  have hcard_pos : 1 ≤ (masterTripleSet (3 * q)).card := Finset.card_pos.mpr ⟨s₀, hs₀_mem⟩
  have heq : ((masterTripleSet (3 * q)).card - 1) * (3 * q) = (3 * m) * (3 * q) := by omega
  have hsub := Nat.eq_of_mul_eq_mul_right (by omega) heq
  rw [hdiv_n, Nat.mul_div_right _ (by decide : 0 < 6)]
  omega

end OrderedTriples

/-! ### 4. Dual Conformal Weights, Cyclic Interval Sums, and Triangle Prefactors -/

section TriangleFactor

/-- Dual conformal weight $a'_i = \frac{D}{2} - a_i$ (cf. eq. `\eqref{angle}`). -/
noncomputable def dualWeight (D : ℝ) (a_i : ℝ) : ℝ :=
  D / 2 - a_i

theorem dualWeight_def (D : ℝ) : dualWeight D = fun a_i ↦ D / 2 - a_i := by
  with_unfolding_all rfl

@[simp]
theorem dualWeight_apply (D a_i : ℝ) : dualWeight D a_i = D / 2 - a_i := by
  with_unfolding_all rfl

/-- Closed cyclic arc $\{i, i+1, \dots, j\} \subseteq \mathrm{Fin}\,n$ wrapping past $n - 1$ to
$0$ when $j < i$. -/
def cycArcClosed {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  if i ≤ j then Finset.Icc i j else Finset.Ici i ∪ Finset.Iic j

theorem cycArcClosed_def {n : ℕ} (i j : Fin n) :
    cycArcClosed i j = if i ≤ j then Finset.Icc i j else Finset.Ici i ∪ Finset.Iic j := by
  with_unfolding_all rfl

@[simp]
theorem cycArcClosed_of_le {n : ℕ} {i j : Fin n} (h : i ≤ j) :
    cycArcClosed i j = Finset.Icc i j := by
  rw [cycArcClosed_def]; split_ifs; rfl

@[simp]
theorem cycArcClosed_of_lt {n : ℕ} {i j : Fin n} (h : j < i) :
    cycArcClosed i j = Finset.Ici i ∪ Finset.Iic j := by
  rw [cycArcClosed_def]; split_ifs with hle
  · exact absurd (hle.trans_lt h) (lt_irrefl _)
  · rfl

/-- Singleton identity `[i, i]_{\mathrm{cyc}} = \{i\}` for a closed cyclic arc. -/
theorem cycArcClosed_self {n : ℕ} (i : Fin n) : cycArcClosed i i = {i} := by
  rw [cycArcClosed_of_le le_rfl, Finset.Icc_self]

/-- Disjointness of `[i, n - 1]` and `[0, j]` when `j < i`. -/
theorem disjoint_Ici_Iic_of_lt {n : ℕ} {i j : Fin n} (h : j < i) :
    Disjoint (Finset.Ici i) (Finset.Iic j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [Finset.mem_Ici] at hxi; rw [Finset.mem_Iic] at hxj
  exact absurd (hxi.trans hxj) (not_le.mpr h)

private theorem val_sub_fin_eq {n : ℕ} (a b : Fin n) :
    ((a - b : Fin n) : ℕ) =
      if (b : ℕ) ≤ (a : ℕ) then (a : ℕ) - (b : ℕ) else (a : ℕ) + n - (b : ℕ) := by
  have ha := a.isLt; have hb := b.isLt
  have h := Fin.intCast_val_sub_eq_sub_add_ite a b
  split_ifs with hba
  · have hle : b ≤ a := hba
    simp only [hle, ↓reduceIte] at h; omega
  · have hlt : ¬ b ≤ a := fun hle ↦ hba (hle : (b : ℕ) ≤ (a : ℕ))
    simp only [hlt, ↓reduceIte] at h; omega

private theorem val_sub_fin_of_le {n : ℕ} {a b : Fin n} (h : b ≤ a) :
    ((a - b : Fin n) : ℕ) = (a : ℕ) - (b : ℕ) := by
  rw [val_sub_fin_eq]; split_ifs with hle
  · rfl
  · exact absurd (h : (b : ℕ) ≤ (a : ℕ)) hle

private theorem val_sub_fin_of_lt {n : ℕ} {a b : Fin n} (h : a < b) :
    ((a - b : Fin n) : ℕ) = (a : ℕ) + n - (b : ℕ) := by
  rw [val_sub_fin_eq]; split_ifs with hle
  · exact absurd (hle : b ≤ a) (not_le.mpr h)
  · rfl

/-- Membership in `cycArcClosed i j` in terms of cyclic forward step distance from `i`. -/
theorem mem_cycArcClosed_iff {n : ℕ} (i j x : Fin n) :
    x ∈ cycArcClosed i j ↔ (x - i : Fin n).val ≤ (j - i : Fin n).val := by
  have hi := i.isLt; have hj := j.isLt; have hx := x.isLt
  rw [val_sub_fin_eq x i, val_sub_fin_eq j i]
  by_cases hij : i ≤ j
  · rw [cycArcClosed_of_le hij, Finset.mem_Icc]
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    split_ifs with hix
    · exact ⟨fun ⟨_, h2⟩ ↦ by omega, fun h ↦ ⟨hix, by omega⟩⟩
    · exact ⟨fun ⟨h1, _⟩ ↦ absurd h1 hix, fun h ↦ by omega⟩
  · have hji : j < i := lt_of_not_ge hij
    rw [cycArcClosed_of_lt hji, Finset.mem_union, Finset.mem_Ici, Finset.mem_Iic]
    have hji' : ¬ (i : ℕ) ≤ (j : ℕ) := not_le.mpr hji
    split_ifs with hix
    · exact ⟨fun _ ↦ by omega, fun _ ↦ Or.inl hix⟩
    · exact ⟨fun h ↦ by rcases h with h1 | h2 <;> omega, fun h ↦ Or.inr (by omega)⟩

/-- Cyclic shift equivariance of `cycArcClosed`:
`cycArcClosed (cycShift n ^ m i) (cycShift n ^ m j) = (cycArcClosed i j).image (cycShift n ^ m)`.
-/
@[simp]
theorem cycArcClosed_cycShift_pow {n : ℕ} (m : ℕ) (i j : Fin n) :
    cycArcClosed ((cycShift n ^ m) i) ((cycShift n ^ m) j) =
      (cycArcClosed i j).image (cycShift n ^ m) := by
  have : NeZero n := i.neZero
  ext y
  rw [mem_cycArcClosed_iff, Finset.mem_image]
  have hdiff : ∀ a b : Fin n, (cycShift n ^ m) a - (cycShift n ^ m) b = a - b := fun a b ↦ by
    rw [cycShift_pow_apply, cycShift_pow_apply]; abel
  constructor
  · intro hy
    refine ⟨(cycShift n ^ m).symm y, ?_, by simp⟩
    rw [mem_cycArcClosed_iff]
    have hy' : (cycShift n ^ m) ((cycShift n ^ m).symm y) - (cycShift n ^ m) i =
        (cycShift n ^ m).symm y - i := hdiff _ i
    rw [Equiv.apply_symm_apply] at hy'
    rw [hdiff j i] at hy
    rwa [← hy']
  · rintro ⟨x, hx, rfl⟩
    rw [mem_cycArcClosed_iff] at hx
    rwa [hdiff x i, hdiff j i]

/-- Cyclic interval weight sum $|\mathbf{a}_{i,j}| = \sum_{l \in [i, j]_{\mathrm{cyc}}} a_l$
(eq. `\eqref{notations_params}`). -/
def cycIntervalSum {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ l ∈ cycArcClosed i j, a l

theorem cycIntervalSum_def {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    cycIntervalSum a i j = ∑ l ∈ cycArcClosed i j, a l := by
  with_unfolding_all rfl

@[simp]
theorem cycIntervalSum_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    cycIntervalSum a i i = a i := by
  rw [cycIntervalSum_def, cycArcClosed_self, Finset.sum_singleton]

/-- Direct cyclic interval sum $\sum_{l=i}^{j} a_l$ when `i ≤ j`. -/
theorem cycIntervalSum_of_le {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (h : i ≤ j) :
    cycIntervalSum a i j = ∑ l ∈ Finset.Icc i j, a l := by
  rw [cycIntervalSum_def, cycArcClosed_of_le h]

/-- Wrapped cyclic interval sum $\sum_{l=i}^{n-1} a_l + \sum_{l=0}^{j} a_l$ when `j < i`. -/
theorem cycIntervalSum_of_lt {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (h : j < i) :
    cycIntervalSum a i j = (∑ l ∈ Finset.Ici i, a l) + (∑ l ∈ Finset.Iic j, a l) := by
  rw [cycIntervalSum_def, cycArcClosed_of_lt h, Finset.sum_union (disjoint_Ici_Iic_of_lt h)]

@[simp]
theorem cycIntervalSum_cycShift_pow {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (i j : Fin n) :
    cycIntervalSum a ((cycShift n ^ m) i) ((cycShift n ^ m) j) =
      cycIntervalSum (permConfig (cycShift n ^ m) a) i j := by
  rw [cycIntervalSum_def, cycArcClosed_cycShift_pow,
    Finset.sum_image (fun x _ y _ h ↦ (cycShift n ^ m).injective h), cycIntervalSum_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [permConfig_apply]

/-- Dual cyclic interval weight sum $|\mathbf{a}_{i,j}|' = \frac{D}{2} - |\mathbf{a}_{i,j}|$
(eq. `\eqref{notations_params}`). -/
noncomputable def cycIntervalDualSum {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  D / 2 - cycIntervalSum a i j

theorem cycIntervalDualSum_def {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (i j : Fin n) :
    cycIntervalDualSum D a i j = D / 2 - cycIntervalSum a i j := by
  with_unfolding_all rfl

@[simp]
theorem cycIntervalDualSum_apply {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (i j : Fin n) :
    cycIntervalDualSum D a i j = D / 2 - cycIntervalSum a i j := by
  with_unfolding_all rfl

/-- Cyclic shift equivariance of `cycIntervalDualSum`. -/
theorem cycIntervalDualSum_cycShift_pow {n : ℕ} (m : ℕ) (D : ℝ) (a : Fin n → ℝ)
    (i j : Fin n) :
    cycIntervalDualSum D a ((cycShift n ^ m) i) ((cycShift n ^ m) j) =
      cycIntervalDualSum D (permConfig (cycShift n ^ m) a) i j := by
  rw [cycIntervalDualSum_apply, cycIntervalDualSum_apply, cycIntervalSum_cycShift_pow]

/-- Gamma triangle-factor $S_n^{\langle ijk \rangle}(\mathbf{a})$ of eq. `\eqref{star_n}`:
$$\frac{\Gamma(-|\mathbf{a}_{i,j}|') \Gamma(-|\mathbf{a}_{j,k}|')
  \Gamma(-|\mathbf{a}_{k,i}|')}{\Gamma(a_i) \Gamma(a_j) \Gamma(a_k)}.$$ -/
noncomputable def triangleFactor {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (t : OrderedTriple n) : ℝ :=
  (Real.Gamma (-cycIntervalDualSum D a t.i t.j) *
      Real.Gamma (-cycIntervalDualSum D a t.j t.k) *
      Real.Gamma (-cycIntervalDualSum D a t.k t.i)) /
    (Real.Gamma (a t.i) * Real.Gamma (a t.j) * Real.Gamma (a t.k))

theorem triangleFactor_def {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (t : OrderedTriple n) :
    triangleFactor D a t =
      (Real.Gamma (-cycIntervalDualSum D a t.i t.j) *
          Real.Gamma (-cycIntervalDualSum D a t.j t.k) *
          Real.Gamma (-cycIntervalDualSum D a t.k t.i)) /
        (Real.Gamma (a t.i) * Real.Gamma (a t.j) * Real.Gamma (a t.k)) := by
  with_unfolding_all rfl

private theorem cycOrder_of_lt_lt {n : ℕ} {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    ((y - x : Fin n) : ℕ) < ((z - x : Fin n) : ℕ) ∧
      ((z - y : Fin n) : ℕ) < ((x - y : Fin n) : ℕ) ∧
      ((x - z : Fin n) : ℕ) < ((y - z : Fin n) : ℕ) := by
  have hxz : x < z := hxy.trans hyz
  have h1 : (x : ℕ) < (y : ℕ) := hxy
  have h2 : (y : ℕ) < (z : ℕ) := hyz
  have hzn := z.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [val_sub_fin_of_le hxy.le, val_sub_fin_of_le hxz.le]; omega
  · rw [val_sub_fin_of_le hyz.le, val_sub_fin_of_lt hxy]; omega
  · rw [val_sub_fin_of_lt hxz, val_sub_fin_of_lt hyz]; omega

/-- Cyclic shift equivariance of `triangleFactor`:
`triangleFactor D a (cycAction m t) = triangleFactor D (permConfig (cycShift n ^ m) a) t`. -/
theorem triangleFactor_cycAction {n : ℕ} (m : ℕ) (D : ℝ) (a : Fin n → ℝ)
    (t : OrderedTriple n) :
    triangleFactor D a (cycAction m t) = triangleFactor D (permConfig (cycShift n ^ m) a) t := by
  let g : Equiv.Perm (Fin n) := cycShift n ^ m
  have : NeZero n := t.i.neZero
  have hdiff : ∀ u v : Fin n, g u - g v = u - v := fun u v ↦ by
    simp only [g, cycShift_pow_apply]; abel
  have hgt := cycOrder_of_lt_lt t.hij t.hjk
  let s := cycAction m t
  have hgs := cycOrder_of_lt_lt s.hij s.hjk
  have hmem_s : ∀ w ∈ s.toFinset, w = g t.i ∨ w = g t.j ∨ w = g t.k := fun w hw ↦ by
    rw [cycAction_toFinset, Finset.mem_image] at hw
    rcases hw with ⟨y, hy, rfl⟩
    rw [OrderedTriple.mem_toFinset] at hy
    rcases hy with rfl | rfl | rfl <;> tauto
  have hcyc_tri : (s.i = g t.i ∧ s.j = g t.j ∧ s.k = g t.k) ∨
      (s.i = g t.j ∧ s.j = g t.k ∧ s.k = g t.i) ∨
      (s.i = g t.k ∧ s.j = g t.i ∧ s.k = g t.j) := by
    have hsi := hmem_s s.i (by simp); have hsj := hmem_s s.j (by simp)
    have hsk := hmem_s s.k (by simp)
    rcases hsi with hi | hi | hi <;> rcases hsj with hj | hj | hj <;>
      rcases hsk with hk | hk | hk
    all_goals first
      | exact absurd (hi.trans hj.symm) s.hij.ne
      | exact absurd (hi.trans hk.symm) s.hik.ne
      | exact absurd (hj.trans hk.symm) s.hjk.ne
      | exact Or.inl ⟨hi, hj, hk⟩
      | exact Or.inr (Or.inl ⟨hi, hj, hk⟩)
      | exact Or.inr (Or.inr ⟨hi, hj, hk⟩)
      | (exfalso
         have h1 := hgs.1; rw [hi, hj, hk, hdiff, hdiff] at h1
         have h2 := hgt.1; have h3 := hgt.2.1; have h4 := hgt.2.2; omega)
  have hlhs := triangleFactor_def D a s
  have hrhs := triangleFactor_def D (permConfig (cycShift n ^ m) a) t
  change triangleFactor D a s = _
  rw [hlhs, hrhs]
  rcases hcyc_tri with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · rw [hi, hj, hk]; simp only [g, cycIntervalDualSum_cycShift_pow, permConfig_apply]
  · rw [hi, hj, hk]; simp only [g, cycIntervalDualSum_cycShift_pow, permConfig_apply]; ring
  · rw [hi, hj, hk]; simp only [g, cycIntervalDualSum_cycShift_pow, permConfig_apply]; ring

/-- Specialization of `triangleFactor` at $n = 3$ under $a_0 + a_1 + a_2 = D$, reproducing the
star-triangle Gamma prefactor of eq. `\eqref{star-triangle}`. -/
theorem triangleFactor_three {D : ℕ} {a : Fin 3 → ℝ} (ha : IsConformalWeights (D := D) a) :
    triangleFactor (D : ℝ) a ⟨0, 1, 2, by decide, by decide⟩ =
      (Real.Gamma (dualWeight (D : ℝ) (a 0)) *
          Real.Gamma (dualWeight (D : ℝ) (a 1)) *
          Real.Gamma (dualWeight (D : ℝ) (a 2))) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) := by
  have hsum : a 0 + a 1 + a 2 = (D : ℝ) := by
    have ha' := (isConformalWeights_iff a).mp ha
    simpa [Fin.sum_univ_three, add_assoc] using ha'
  have h01 : -cycIntervalDualSum (D : ℝ) a 0 1 = dualWeight (D : ℝ) (a 2) := by
    rw [cycIntervalDualSum_apply, cycIntervalSum_of_le a (by decide : (0 : Fin 3) ≤ 1),
      show (Finset.Icc (0 : Fin 3) 1) = {0, 1} by decide, Finset.sum_pair (by decide),
      dualWeight_apply]
    linarith
  have h12 : -cycIntervalDualSum (D : ℝ) a 1 2 = dualWeight (D : ℝ) (a 0) := by
    rw [cycIntervalDualSum_apply, cycIntervalSum_of_le a (by decide : (1 : Fin 3) ≤ 2),
      show (Finset.Icc (1 : Fin 3) 2) = {1, 2} by decide, Finset.sum_pair (by decide),
      dualWeight_apply]
    linarith
  have h20 : -cycIntervalDualSum (D : ℝ) a 2 0 = dualWeight (D : ℝ) (a 1) := by
    rw [cycIntervalDualSum_apply, cycIntervalSum_of_lt a (by decide : (0 : Fin 3) < 2),
      show (Finset.Ici (2 : Fin 3)) = {2} by decide,
      show (Finset.Iic (0 : Fin 3)) = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton, dualWeight_apply]
    linarith
  rw [triangleFactor_def, h01, h12, h20]
  ring

end TriangleFactor

end Papers.arxiv_2507_01904
