module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Czaja, Stefanie Sonner, "A
   panoramic view of exponential attractors", arXiv:2506.10388,
   https://arxiv.org/abs/2506.10388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Module.BanachMazur

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric

/-!
# Banach–Mazur Covering, Isodiametric Packing, and Finite-Dimensional Operator Approximation

This module develops the finite-dimensional metric covering, volume-packing, and linear-operator
approximation estimates from Sections 6, 7, and 8 of Czaja and Sonner,
*A panoramic view of exponential attractors* (arXiv:2506.10388), uniformly over
`{𝕜 : Type*} [RCLike 𝕜]` (`ℝ` or `ℂ`).

## Main declarations

* `Papers.arxiv_2506_10388.rclikeRealDim`: the real dimension `Module.finrank ℝ 𝕜 * n` of an
  `n`-dimensional space over `𝕜` (`n` over `ℝ`, `2 * n` over `ℂ`), with
  `Papers.arxiv_2506_10388.rclikeRealDim_def`, `Papers.arxiv_2506_10388.rclikeRealDim_apply`,
  `Papers.arxiv_2506_10388.rclikeRealDim_real`, `Papers.arxiv_2506_10388.rclikeRealDim_complex`,
  `Papers.arxiv_2506_10388.rclikeRealDim_zero`,
  `Papers.arxiv_2506_10388.finrank_real_of_rclike`, and
  `Papers.arxiv_2506_10388.finrank_real_euclideanSpace_fin`.
* `Papers.arxiv_2506_10388.banachMazurDist_submodule_euclideanSpace_eq_one`,
  `Papers.arxiv_2506_10388.one_add_mul_banachMazurDist_submodule_pow_rclikeRealDim`,
  `Papers.arxiv_2506_10388.norm_starProjection_le_self`,
  `Papers.arxiv_2506_10388.norm_sq_eq_norm_sq_starProjection_add_sub`, and
  `Papers.arxiv_2506_10388.norm_sub_starProjection_le`: Banach–Mazur distance `1` to
  `EuclideanSpace 𝕜 (Fin n)` and `Submodule.starProjection` contractivity, Pythagorean identity, and
  best-approximation optimality for finite-dimensional subspaces of an inner product space (without
  completeness of the ambient space).
* `Papers.arxiv_2506_10388.card_le_of_diam_pairwise_separated_euclidean` and
  `Papers.arxiv_2506_10388.card_le_of_closedBall_pairwise_separated_euclidean`: Euclidean
  ball-packing and Bieberbach–Urysohn isodiametric cardinality bounds for pairwise separated
  `Finset`s in `EuclideanSpace 𝕜 (Fin n)`.
* `Papers.arxiv_2506_10388.card_le_of_diam_le_pairwise_separated_banachMazur`,
  `Papers.arxiv_2506_10388.card_le_of_closedBall_pairwise_separated_banachMazur`, and
  `Papers.arxiv_2506_10388.card_le_of_diam_pairwise_separated_banachMazur`: Banach–Mazur transfer
  of closed-ball and isodiametric `ε`-distinguishable cardinality bounds to arbitrary
  `n`-dimensional normed spaces over `𝕜`.
* `Papers.arxiv_2506_10388.banachMazurDist_euclideanSpace_le_sqrt`,
  `Papers.arxiv_2506_10388.one_add_two_mul_banachMazurDist_pow_le_sqrt`,
  `Papers.arxiv_2506_10388.exists_finset_openBall_cover_closedBall_banachMazur`, and
  `Papers.arxiv_2506_10388.exists_finset_openBall_cover_closedBall_sqrt`: open-ball covering
  bounds for closed balls in finite-dimensional normed spaces via Banach–Mazur distance and
  F. John's `√n` bound.
* `Papers.arxiv_2506_10388.unitBallApproxDefect` and
  `Papers.arxiv_2506_10388.approxSubspaceDim`: unit-ball finite-dimensional approximation defect
  and minimal approximating subspace dimension `ν_λ(L)` of a continuous linear operator
  `L : X →L[𝕜] X`, together with perturbation stability
  `Papers.arxiv_2506_10388.unitBallApproxDefect_le_add_two_mul_norm_sub`, total-boundedness /
  compact-operator existence
  `Papers.arxiv_2506_10388.exists_finiteDimensional_unitBallApproxDefect_lt` and
  `Papers.arxiv_2506_10388.exists_finiteDimensional_unitBallApproxDefect_lt_of_isCompactOperator`,
  attainment `Papers.arxiv_2506_10388.exists_submodule_finrank_eq_approxSubspaceDim`, and sharp
  identity witnesses `Papers.arxiv_2506_10388.unitBallApproxDefect_id_eq_one_of_ne_top`,
  `Papers.arxiv_2506_10388.approxSubspaceDim_id_eq_finrank`,
  `Papers.arxiv_2506_10388.approxSubspaceDim_id_pos`, and
  `Papers.arxiv_2506_10388.approxSubspaceDim_id_eq_zero_of_gt_half`.

## Source correspondence

Corresponds to `Czaja-Sonner.tex`:
* Section 6, F. John's bound (`\label{e:JOHN}`, line 980) and real dimension formula
  (`\label{e:ELL}`, lines 993–998): `Papers.arxiv_2506_10388.rclikeRealDim`,
  `Papers.arxiv_2506_10388.rclikeRealDim_real`, `Papers.arxiv_2506_10388.rclikeRealDim_complex`,
  `Papers.arxiv_2506_10388.banachMazurDist_euclideanSpace_le_sqrt`,
  `Papers.arxiv_2506_10388.one_add_two_mul_banachMazurDist_pow_le_sqrt`.
* Section 6, Hilbert subspace remarks and Corollary 6.6 (`\label{cor:6.6}`, lines 982, 1096–1106)
  and Section 7, orthogonal projection distance optimality (`\label{e:SMALLIMINUSP}`, line 1243):
  `Papers.arxiv_2506_10388.banachMazurDist_submodule_euclideanSpace_eq_one`,
  `Papers.arxiv_2506_10388.one_add_mul_banachMazurDist_submodule_pow_rclikeRealDim`,
  `Papers.arxiv_2506_10388.norm_starProjection_le_self`,
  `Papers.arxiv_2506_10388.norm_sq_eq_norm_sq_starProjection_add_sub`,
  `Papers.arxiv_2506_10388.norm_sub_starProjection_le`.
* Section 6, Proposition 6.3 (`\label{prop:SQ2QUASIBANACH}`, lines 986–1028):
  `Papers.arxiv_2506_10388.card_le_of_closedBall_pairwise_separated_euclidean`,
  `Papers.arxiv_2506_10388.card_le_of_closedBall_pairwise_separated_banachMazur`.
* Section 6, Proposition 6.4 (`\label{prop:QUASISQIMPROVEMENT}`, lines 1032–1080):
  `Papers.arxiv_2506_10388.card_le_of_diam_pairwise_separated_euclidean`,
  `Papers.arxiv_2506_10388.card_le_of_diam_le_pairwise_separated_banachMazur`,
  `Papers.arxiv_2506_10388.card_le_of_diam_pairwise_separated_banachMazur`.
* Section 8, Lemma 8.1 (`\label{lem:APPROXFINITE}`, lines 1329–1347) and minimal dimension
  `ν_λ` (`\label{e:SMALLLAM2}`, lines 1350–1358, and Step 2 lines 1425–1441):
  `Papers.arxiv_2506_10388.unitBallApproxDefect`,
  `Papers.arxiv_2506_10388.unitBallApproxDefect_lt_iff`,
  `Papers.arxiv_2506_10388.unitBallApproxDefect_le_add_two_mul_norm_sub`,
  `Papers.arxiv_2506_10388.exists_finiteDimensional_unitBallApproxDefect_lt`,
  `Papers.arxiv_2506_10388.exists_finiteDimensional_unitBallApproxDefect_lt_of_isCompactOperator`,
  `Papers.arxiv_2506_10388.approxSubspaceDim`,
  `Papers.arxiv_2506_10388.exists_submodule_finrank_eq_approxSubspaceDim`.
* Section 8, Lemma 8.2 (`\label{lem:FINITE}`, lines 1362–1388):
  `Papers.arxiv_2506_10388.exists_finset_openBall_cover_closedBall_banachMazur`,
  `Papers.arxiv_2506_10388.exists_finset_openBall_cover_closedBall_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Papers.arxiv_2506_10388

/-! ### Real dimension over `RCLike` and Hilbert subspace identities -/

section RCLikeRealDim

/-- The real vector-space dimension `Module.finrank ℝ 𝕜 * n` of an `n`-dimensional space over an
`RCLike` field `𝕜`, equal to `n` when `𝕜 = ℝ` and `2 * n` when `𝕜 = ℂ`. -/
noncomputable def rclikeRealDim (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : ℕ :=
  Module.finrank ℝ 𝕜 * n

/-- Uncurried defining formula for `rclikeRealDim`. -/
theorem rclikeRealDim_def (𝕜 : Type*) [RCLike 𝕜] :
    rclikeRealDim 𝕜 = fun n ↦ Module.finrank ℝ 𝕜 * n :=
  rfl

/-- Evaluation formula for `rclikeRealDim`. -/
@[grind =]
theorem rclikeRealDim_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    rclikeRealDim 𝕜 n = Module.finrank ℝ 𝕜 * n :=
  rfl

/-- Over `ℝ`, `rclikeRealDim ℝ n = n`. -/
@[simp, grind =]
theorem rclikeRealDim_real (n : ℕ) : rclikeRealDim ℝ n = n := by
  simp [rclikeRealDim_apply]

/-- Over `ℂ`, `rclikeRealDim ℂ n = 2 * n`. -/
@[simp, grind =]
theorem rclikeRealDim_complex (n : ℕ) : rclikeRealDim ℂ n = 2 * n := by
  simp [rclikeRealDim_apply]

/-- In dimension zero, `rclikeRealDim 𝕜 0 = 0`. -/
@[simp, grind =]
theorem rclikeRealDim_zero (𝕜 : Type*) [RCLike 𝕜] : rclikeRealDim 𝕜 0 = 0 := by
  simp [rclikeRealDim_apply]

/-- `rclikeRealDim 𝕜 n` is positive if and only if `n` is positive. -/
theorem rclikeRealDim_pos_iff (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} :
    0 < rclikeRealDim 𝕜 n ↔ 0 < n := by
  have hk : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  rw [rclikeRealDim_apply]
  exact ⟨fun h ↦ Nat.pos_of_mul_pos_left h, mul_pos hk⟩

/-- `rclikeRealDim 𝕜` is monotone in the `𝕜`-dimension `n`. -/
theorem rclikeRealDim_mono (𝕜 : Type*) [RCLike 𝕜] {m n : ℕ} (h : m ≤ n) :
    rclikeRealDim 𝕜 m ≤ rclikeRealDim 𝕜 n :=
  Nat.mul_le_mul_left _ h

/-- The real `finrank` of any `𝕜`-module `E` forming a scalar tower over `ℝ` equals
`rclikeRealDim 𝕜 (Module.finrank 𝕜 E)`. -/
theorem finrank_real_of_rclike (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [AddCommGroup E]
    [Module ℝ E] [Module 𝕜 E] [IsScalarTower ℝ 𝕜 E] :
    Module.finrank ℝ E = rclikeRealDim 𝕜 (Module.finrank 𝕜 E) := by
  rw [rclikeRealDim_apply, Module.finrank_mul_finrank ℝ 𝕜 E]

/-- The real `finrank` of `EuclideanSpace 𝕜 (Fin n)` equals `Metric.rclikeRealDim 𝕜 n`. -/
theorem finrank_real_euclideanSpace_fin (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace 𝕜 (Fin n)) = rclikeRealDim 𝕜 n := by
  have : IsScalarTower ℝ 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    ⟨fun r c x ↦ by simp [Algebra.smul_def, mul_smul]⟩
  rw [finrank_real_of_rclike 𝕜 (EuclideanSpace 𝕜 (Fin n)), finrank_euclideanSpace_fin]

end RCLikeRealDim

section HilbertSubspace

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- Every nonzero `n`-dimensional subspace `K` of an inner product space over `𝕜` has
multiplicative Banach–Mazur distance `1` from `EuclideanSpace 𝕜 (Fin n)`. -/
theorem banachMazurDist_submodule_euclideanSpace_eq_one (K : Submodule 𝕜 X) [FiniteDimensional 𝕜 K]
    {n : ℕ} (hn : Module.finrank 𝕜 K = n) (hn_pos : 0 < n) :
    TauCeti.banachMazurDist 𝕜 K (EuclideanSpace 𝕜 (Fin n)) = 1 := by
  subst hn
  have : Nontrivial K := Module.nontrivial_of_finrank_pos hn_pos
  exact (stdOrthonormalBasis 𝕜 K).repr.banachMazurDist_eq_one

/-- For any finite-dimensional subspace `K` of an inner product space with `Module.finrank 𝕜 K = n`
(including `n = 0`), the factor `TauCeti.banachMazurDist 𝕜 K (EuclideanSpace 𝕜 (Fin n))` drops out
of `(1 + c * d_BM) ^ rclikeRealDim 𝕜 n`. -/
theorem one_add_mul_banachMazurDist_submodule_pow_rclikeRealDim (K : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 K] {n : ℕ} (hn : Module.finrank 𝕜 K = n) (c : ℝ) :
    (1 + c * TauCeti.banachMazurDist 𝕜 K (EuclideanSpace 𝕜 (Fin n))) ^ rclikeRealDim 𝕜 n =
      (1 + c) ^ rclikeRealDim 𝕜 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · rw [banachMazurDist_submodule_euclideanSpace_eq_one K hn hn_pos, mul_one]

/-- The orthogonal projection `K.starProjection` onto a finite-dimensional subspace `K` of a
(not necessarily complete) inner product space is norm-nonincreasing. -/
theorem norm_starProjection_le_self (K : Submodule 𝕜 X) [FiniteDimensional 𝕜 K] (x : X) :
    ‖K.starProjection x‖ ≤ ‖x‖ :=
  K.norm_starProjection_apply_le x

/-- Pythagorean identity `‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 + ‖x - K.starProjection x‖ ^ 2` for a
finite-dimensional subspace `K` of an inner product space. -/
theorem norm_sq_eq_norm_sq_starProjection_add_sub (K : Submodule 𝕜 X) [FiniteDimensional 𝕜 K]
    (x : X) :
    ‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 + ‖x - K.starProjection x‖ ^ 2 := by
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection x K, K.starProjection_orthogonal_val x]

/-- Distance optimality of `K.starProjection`: for every `y ∈ K`, `‖x - K.starProjection x‖ ≤
‖x - y‖`. -/
theorem norm_sub_starProjection_le (K : Submodule 𝕜 X) [FiniteDimensional 𝕜 K] (x : X) {y : X}
    (hy : y ∈ K) :
    ‖x - K.starProjection x‖ ≤ ‖x - y‖ := by
  rw [K.starProjection_minimal x]
  exact ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨y, hy⟩ : K)

end HilbertSubspace

/-! ### Euclidean and Banach–Mazur packing bounds -/

section PackingBounds

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Bieberbach–Urysohn isodiametric packing bound in `EuclideanSpace 𝕜 (Fin n)`**: if `U` is a
`δ`-separated finite subset of a bounded set `Q ⊆ EuclideanSpace 𝕜 (Fin n)` of diameter at most `D`,
then `(U.card : ℝ) ≤ (1 + D / δ) ^ rclikeRealDim 𝕜 n`. -/
theorem card_le_of_diam_pairwise_separated_euclidean {n : ℕ} {D δ : ℝ}
    {Q : Set (EuclideanSpace 𝕜 (Fin n))} {U : Finset (EuclideanSpace 𝕜 (Fin n))}
    (hD : 0 ≤ D) (hδ : 0 < δ) (hQ_bdd : Bornology.IsBounded Q) (hQ_diam : diam Q ≤ D)
    (hUQ : (U : Set (EuclideanSpace 𝕜 (Fin n))) ⊆ Q)
    (hU_sep : (U : Set (EuclideanSpace 𝕜 (Fin n))).Pairwise (fun x y ↦ δ ≤ ‖x - y‖)) :
    (U.card : ℝ) ≤ (1 + D / δ) ^ rclikeRealDim 𝕜 n := by
  have hbase : 1 ≤ (1 + D / δ) ^ rclikeRealDim 𝕜 n :=
    one_le_pow₀ (by linarith [div_nonneg hD hδ.le])
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hsub : Subsingleton (EuclideanSpace 𝕜 (Fin 0)) := inferInstance
    have hcard : (U.card : ℝ) ≤ 1 := by
      exact_mod_cast Finset.card_le_one.2 fun a _ b _ ↦ hsub.elim a b
    exact hcard.trans hbase
  have : IsScalarTower ℝ 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    ⟨fun r c x ↦ by ext i; simp [Algebra.smul_def, mul_smul]⟩
  have : FiniteDimensional ℝ (EuclideanSpace 𝕜 (Fin n)) := Module.Finite.trans 𝕜 _
  have : Nontrivial (EuclideanSpace 𝕜 (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := 𝕜) (by simpa using hn_pos)
  borelize (EuclideanSpace 𝕜 (Fin n))
  set mu : Measure (EuclideanSpace 𝕜 (Fin n)) := Measure.addHaar
  set W : Set (EuclideanSpace 𝕜 (Fin n)) := ⋃ z ∈ U, ball z (δ / 2)
  have hW_bdd : Bornology.IsBounded W := by
    obtain ⟨R, hQR⟩ := hQ_bdd.subset_closedBall (0 : EuclideanSpace 𝕜 (Fin n))
    refine (isBounded_closedBall (x := (0 : EuclideanSpace 𝕜 (Fin n))) (r := R + δ / 2)).subset ?_
    intro u hu
    rcases mem_iUnion₂.1 hu with ⟨z, hzU, huz⟩
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hQR (hUQ hzU))
    have huz' : ‖u - z‖ < δ / 2 := by simpa [dist_eq_norm] using mem_ball.1 huz
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_insert' u z]
  have hW_diam : diam W ≤ D + δ := by
    refine diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
    rcases mem_iUnion₂.1 hu with ⟨x, hxU, hux⟩
    rcases mem_iUnion₂.1 hv with ⟨y, hyU, hvy⟩
    have hxy : dist x y ≤ D := (dist_le_diam_of_mem hQ_bdd (hUQ hxU) (hUQ hyU)).trans hQ_diam
    have hux' : dist u x ≤ δ / 2 := (mem_ball.1 hux).le
    have hvy' : dist y v ≤ δ / 2 := by rw [dist_comm]; exact (mem_ball.1 hvy).le
    calc dist u v ≤ dist u x + dist x y + dist y v := dist_triangle4 u x y v
      _ ≤ δ / 2 + D + δ / 2 := by linarith
      _ = D + δ := by ring
  have hdisj : (U : Set (EuclideanSpace 𝕜 (Fin n))).PairwiseDisjoint (fun z ↦ ball z (δ / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [hU_sep hx hy hxy]
  have hsum : mu W = ENNReal.ofReal ((U.card : ℝ) * (δ / 2) ^ rclikeRealDim 𝕜 n) *
      mu (ball 0 1) := by
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ isOpen_ball.measurableSet)]
    have hball (z : EuclideanSpace 𝕜 (Fin n)) :
        mu (ball z (δ / 2)) =
          ENNReal.ofReal ((δ / 2) ^ rclikeRealDim 𝕜 n) * mu (ball 0 1) := by
      rw [mu.addHaar_ball_of_pos z (half_pos hδ), finrank_real_euclideanSpace_fin]
    simp_rw [hball]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hiso : mu W ≤ ENNReal.ofReal (((D + δ) / 2) ^ rclikeRealDim 𝕜 n) * mu (ball 0 1) := by
    calc mu W ≤ ENNReal.ofReal ((diam W / 2) ^ Module.finrank ℝ (EuclideanSpace 𝕜 (Fin n))) *
          mu (ball 0 1) :=
        mu.addHaar_le_ofReal_diam_div_two_pow_mul_addHaar_ball hW_bdd
      _ ≤ ENNReal.ofReal (((D + δ) / 2) ^ rclikeRealDim 𝕜 n) * mu (ball 0 1) := by
        rw [finrank_real_euclideanSpace_fin]
        gcongr
  rw [hsum] at hiso
  have hreal : (U.card : ℝ) * (δ / 2) ^ rclikeRealDim 𝕜 n ≤
      ((D + δ) / 2) ^ rclikeRealDim 𝕜 n :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <|
      (ENNReal.mul_le_mul_iff_left (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne).1
        hiso
  have hrew : (D + δ) / 2 = (1 + D / δ) * (δ / 2) := by
    have : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  rw [hrew, mul_pow] at hreal
  exact le_of_mul_le_mul_right hreal (pow_pos (half_pos hδ) _)

/-- **Euclidean closed-ball packing bound**: if `U ⊆ EuclideanSpace 𝕜 (Fin n)` lies in the closed
ball of radius `r ≥ 0` and has pairwise distances at least `ε > 0`, then
`(U.card : ℝ) ≤ (1 + 2 * r / ε) ^ rclikeRealDim 𝕜 n`. -/
theorem card_le_of_closedBall_pairwise_separated_euclidean {n : ℕ} {r ε : ℝ}
    {U : Finset (EuclideanSpace 𝕜 (Fin n))} (hr : 0 ≤ r) (hε : 0 < ε)
    (hU_ball : ∀ x ∈ U, ‖x‖ ≤ r)
    (hU_sep : (U : Set (EuclideanSpace 𝕜 (Fin n))).Pairwise (fun x y ↦ ε ≤ ‖x - y‖)) :
    (U.card : ℝ) ≤ (1 + 2 * r / ε) ^ rclikeRealDim 𝕜 n :=
  card_le_of_diam_pairwise_separated_euclidean (by positivity : 0 ≤ 2 * r) hε
    isBounded_closedBall (diam_closedBall hr)
    (fun x hx ↦ mem_closedBall_zero_iff.2 (hU_ball x hx)) hU_sep

/-- **Banach–Mazur isodiametric packing bound (general diameter form)**: for an `n`-dimensional
normed space `X_n` over `𝕜`, a bounded set `Q ⊆ X_n` with `diam Q ≤ D`, and an `η`-separated finite
subset `U ⊆ Q`, we have
`(U.card : ℝ) ≤ (1 + D * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) / η) ^ rclikeRealDim 𝕜 n`. -/
theorem card_le_of_diam_le_pairwise_separated_banachMazur {X_n : Type*}
    [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) {D η : ℝ} {Q : Set X_n} {U : Finset X_n}
    (hD : 0 ≤ D) (hη : 0 < η) (hQ_bdd : Bornology.IsBounded Q) (hQ_diam : diam Q ≤ D)
    (hUQ : (U : Set X_n) ⊆ Q)
    (hU_sep : (U : Set X_n).Pairwise (fun x y ↦ η ≤ ‖x - y‖)) :
    (U.card : ℝ) ≤
      (1 + D * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / η) ^
        rclikeRealDim 𝕜 n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hsub : Subsingleton X_n := Module.finrank_zero_iff.1 hn
    have hcard : (U.card : ℝ) ≤ 1 := by
      exact_mod_cast Finset.card_le_one.2 fun a _ b _ ↦ hsub.elim a b
    simpa using hcard
  have : Nontrivial X_n := Module.nontrivial_of_finrank_pos (hn ▸ hn_pos)
  have hne : Nonempty (X_n ≃L[𝕜] EuclideanSpace 𝕜 (Fin n)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hn])⟩
  obtain ⟨Λ, hΛ⟩ := TauCeti.exists_norm_mul_norm_symm_eq_banachMazurDist hne
  have hbm_ge : 1 ≤ TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) :=
    TauCeti.one_le_banachMazurDist hne
  have hΛ_symm_pos : 0 < ‖(Λ.symm : EuclideanSpace 𝕜 (Fin n) →L[𝕜] X_n)‖ := by
    nlinarith [norm_nonneg (Λ : X_n →L[𝕜] EuclideanSpace 𝕜 (Fin n)),
      norm_nonneg (Λ.symm : EuclideanSpace 𝕜 (Fin n) →L[𝕜] X_n)]
  set a := ‖(Λ : X_n →L[𝕜] EuclideanSpace 𝕜 (Fin n))‖
  set b := ‖(Λ.symm : EuclideanSpace 𝕜 (Fin n) →L[𝕜] X_n)‖
  set V : Finset (EuclideanSpace 𝕜 (Fin n)) := U.image Λ
  have hV_card : V.card = U.card := Finset.card_image_of_injective U Λ.injective
  have hLQ_bdd : Bornology.IsBounded (Λ '' Q) :=
    (Λ : X_n →L[𝕜] EuclideanSpace 𝕜 (Fin n)).lipschitzWith.isBounded_image hQ_bdd
  have hLQ_diam : diam (Λ '' Q) ≤ D * a := by
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    calc dist (Λ x) (Λ y) = ‖(Λ : X_n →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (x - y)‖ := by
          rw [dist_eq_norm, ← map_sub]; rfl
      _ ≤ a * ‖x - y‖ := (Λ : X_n →L[𝕜] EuclideanSpace 𝕜 (Fin n)).le_opNorm (x - y)
      _ = a * dist x y := by rw [dist_eq_norm]
      _ ≤ a * D := by gcongr; exact (dist_le_diam_of_mem hQ_bdd hx hy).trans hQ_diam
      _ = D * a := mul_comm a D
  have hVQ : (V : Set (EuclideanSpace 𝕜 (Fin n))) ⊆ Λ '' Q := by
    rw [Finset.coe_image]
    exact image_mono hUQ
  have hV_sep : (V : Set (EuclideanSpace 𝕜 (Fin n))).Pairwise (fun u v ↦ η / b ≤ ‖u - v‖) := by
    intro u hu v hv huv
    rcases Finset.mem_image.1 hu with ⟨x, hxU, rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y, hyU, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg Λ h)
    have hsep_xy : η ≤ ‖x - y‖ := hU_sep hxU hyU hxy
    have hbound : ‖x - y‖ ≤ b * ‖Λ x - Λ y‖ := by
      calc ‖x - y‖ = ‖(Λ.symm : EuclideanSpace 𝕜 (Fin n) →L[𝕜] X_n) (Λ x - Λ y)‖ := by
            simp
        _ ≤ b * ‖Λ x - Λ y‖ :=
            (Λ.symm : EuclideanSpace 𝕜 (Fin n) →L[𝕜] X_n).le_opNorm (Λ x - Λ y)
    exact (div_le_iff₀' hΛ_symm_pos).2 (hsep_xy.trans hbound)
  have hcard_V := card_le_of_diam_pairwise_separated_euclidean (by positivity : 0 ≤ D * a)
    (div_pos hη hΛ_symm_pos) hLQ_bdd hLQ_diam hVQ hV_sep
  have hratio : (D * a) / (η / b) =
      D * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / η := by
    have hb_ne : b ≠ 0 := hΛ_symm_pos.ne'
    calc (D * a) / (η / b) = D * (a * b) / η := by field_simp
      _ = D * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / η := by rw [hΛ]
  rwa [hV_card, hratio] at hcard_V

/-- **Banach–Mazur closed-ball packing bound**: for an `n`-dimensional normed space `X_n` over `𝕜`,
any `ε`-separated finite subset `U` of the closed ball of radius `r ≥ 0` satisfies
`(U.card : ℝ) ≤ (1 + 2 * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) * r / ε) ^ rclikeRealDim 𝕜 n`. -/
theorem card_le_of_closedBall_pairwise_separated_banachMazur {X_n : Type*}
    [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) {r ε : ℝ} {U : Finset X_n} (hr : 0 ≤ r) (hε : 0 < ε)
    (hU_ball : ∀ x ∈ U, ‖x‖ ≤ r)
    (hU_sep : (U : Set X_n).Pairwise (fun x y ↦ ε ≤ ‖x - y‖)) :
    (U.card : ℝ) ≤
      (1 + 2 * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) * r / ε) ^
        rclikeRealDim 𝕜 n := by
  have h := card_le_of_diam_le_pairwise_separated_banachMazur hn (by positivity : 0 ≤ 2 * r) hε
    isBounded_closedBall (diam_closedBall hr)
    (fun x hx ↦ mem_closedBall_zero_iff.2 (hU_ball x hx)) hU_sep
  convert h using 2
  ring

/-- **Bieberbach–Urysohn isodiametric Banach–Mazur packing bound**: if `Q ⊆ X_n` is bounded with
`diam Q ≤ 2 * ε * κ` and `U ⊆ Q` has pairwise distances at least `σ * ε / μ`, then
`(U.card : ℝ) ≤ (1 + 2 * κ * μ * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem card_le_of_diam_pairwise_separated_banachMazur {X_n : Type*}
    [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) {ε σ μ κ : ℝ} {Q : Set X_n} {U : Finset X_n}
    (hε : 0 < ε) (hσ : 0 < σ) (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hQ_bdd : Bornology.IsBounded Q) (hQ_diam : diam Q ≤ 2 * ε * κ)
    (hUQ : (U : Set X_n) ⊆ Q)
    (hU_sep : (U : Set X_n).Pairwise (fun x y ↦ σ * ε / μ ≤ ‖x - y‖)) :
    (U.card : ℝ) ≤
      (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n := by
  have h := card_le_of_diam_le_pairwise_separated_banachMazur hn
    (by positivity : 0 ≤ 2 * ε * κ) (by positivity : 0 < σ * ε / μ)
    hQ_bdd hQ_diam hUQ hU_sep
  convert h using 2
  have hε_ne : ε ≠ 0 := hε.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp

end PackingBounds

/-! ### Open-ball covering of closed balls via Banach–Mazur and F. John's bound -/

section CoveringBounds

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **F. John's Banach–Mazur bound** in explicit dimension `n`: for any `n`-dimensional normed space
`X_n` over `𝕜`, `d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) ≤ √n`. -/
theorem banachMazurDist_euclideanSpace_le_sqrt {X_n : Type*}
    [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) :
    TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) ≤ Real.sqrt n := by
  subst hn
  exact TauCeti.banachMazurDist_euclideanSpace_le_sqrt_finrank

/-- Monotonicity of the Banach–Mazur covering factor under F. John's `√n` bound. -/
theorem one_add_two_mul_banachMazurDist_pow_le_sqrt {X_n : Type*}
    [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    (1 + 2 * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) * r / ε) ^
        rclikeRealDim 𝕜 n ≤
      (1 + 2 * Real.sqrt n * r / ε) ^ rclikeRealDim 𝕜 n := by
  have hbm_nonneg : 0 ≤ TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) :=
    TauCeti.banachMazurDist_nonneg
  have hbm_le : TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) ≤ Real.sqrt n :=
    banachMazurDist_euclideanSpace_le_sqrt hn
  gcongr

/-- **Open-ball covering of a closed ball via Banach–Mazur distance**: in an `n`-dimensional normed
space `X_n` over `𝕜`, for all `0 ≤ r` and `0 < ε`, the closed ball `closedBall 0 r` is covered by
open `ε`-balls centered at a finite subset `C ⊆ closedBall 0 r` of cardinality at most
`(1 + 2 * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) * r / ε) ^ rclikeRealDim 𝕜 n`. -/
theorem exists_finset_openBall_cover_closedBall_banachMazur {X_n : Type*}
    [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ C : Finset X_n,
      (C : Set X_n) ⊆ closedBall 0 r ∧
      closedBall (0 : X_n) r ⊆ (⋃ y ∈ C, ball y ε) ∧
      (C.card : ℝ) ≤
        (1 + 2 * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) * r / ε) ^
          rclikeRealDim 𝕜 n := by
  classical
  set B : ℝ :=
    (1 + 2 * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) * r / ε) ^ rclikeRealDim 𝕜 n
  set S : Set ℕ := {k : ℕ | ∃ U : Finset X_n, U.card = k ∧
    (U : Set X_n) ⊆ closedBall 0 r ∧ (U : Set X_n).Pairwise (fun x y ↦ ε ≤ ‖x - y‖)}
  have hS_ne : S.Nonempty := ⟨0, ∅, rfl, by simp, by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨⌊B⌋₊, ?_⟩
    rintro k ⟨U, rfl, hU_sub, hU_sep⟩
    refine Nat.le_floor ?_
    exact card_le_of_closedBall_pairwise_separated_banachMazur hn hr hε
      (fun x hx ↦ mem_closedBall_zero_iff.1 (hU_sub hx)) hU_sep
  obtain ⟨C, hC_card, hC_sub, hC_sep⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hC_le : (C.card : ℝ) ≤ B :=
    card_le_of_closedBall_pairwise_separated_banachMazur hn hr hε
      (fun x hx ↦ mem_closedBall_zero_iff.1 (hC_sub hx)) hC_sep
  refine ⟨C, hC_sub, fun x hx ↦ ?_, hC_le⟩
  by_contra hx_ncov
  have hsep_x : ∀ y ∈ C, ε ≤ ‖x - y‖ := by
    intro y hy
    have hxy : x ∉ ball y ε := fun hmem ↦ hx_ncov (mem_biUnion hy hmem)
    rw [mem_ball, not_lt, dist_eq_norm] at hxy
    exact hxy
  have hxC : x ∉ C := fun hx_in ↦ by
    have := hsep_x x hx_in
    rw [sub_self, norm_zero] at this
    linarith
  let C' : Finset X_n := insert x C
  have hC'_mem : sSup S + 1 ∈ S := by
    refine ⟨C', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxC, hC_card]
    · rw [Finset.coe_insert, insert_subset_iff]
      exact ⟨hx, hC_sub⟩
    · rw [Finset.coe_insert, pairwise_insert]
      exact ⟨hC_sep, fun y hy _ ↦ ⟨hsep_x y hy, by rw [norm_sub_rev]; exact hsep_x y hy⟩⟩
  exact (Nat.lt_succ_self (sSup S)).not_ge (le_csSup hS_bdd hC'_mem)

/-- **Open-ball covering of a closed ball via F. John's `√n` bound**: combining
`exists_finset_openBall_cover_closedBall_banachMazur` with F. John's theorem yields an open
`ε`-ball cover of `closedBall (0 : X_n) r` of size at most
`(1 + 2 * √n * r / ε) ^ rclikeRealDim 𝕜 n`. -/
theorem exists_finset_openBall_cover_closedBall_sqrt {X_n : Type*}
    [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ C : Finset X_n,
      (C : Set X_n) ⊆ closedBall 0 r ∧
      closedBall (0 : X_n) r ⊆ (⋃ y ∈ C, ball y ε) ∧
      (C.card : ℝ) ≤ (1 + 2 * Real.sqrt n * r / ε) ^ rclikeRealDim 𝕜 n := by
  obtain ⟨C, hC_sub, hC_cov, hC_card⟩ :=
    exists_finset_openBall_cover_closedBall_banachMazur hn hr hε
  exact ⟨C, hC_sub, hC_cov, hC_card.trans
    (one_add_two_mul_banachMazurDist_pow_le_sqrt hn hr hε.le)⟩

end CoveringBounds

/-! ### Finite-dimensional unit-ball approximation of continuous linear operators -/

section OperatorApproximation

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Unit-ball finite-dimensional approximation defect** of a bounded linear operator
`L : X →L[𝕜] X` relative to a subspace `F : Submodule 𝕜 X`:
`sup_{‖w‖ ≤ 1} inf_{z ∈ F, ‖z‖ ≤ 1} ‖L (w - z)‖`. Both index subtypes contain `0`, and the values
lie in `[0, ‖L‖]`, so neither `⨆` nor `⨅` ever hits a junk default. -/
noncomputable def unitBallApproxDefect (L : X →L[𝕜] X) (F : Submodule 𝕜 X) : ℝ :=
  ⨆ w : closedBall (0 : X) 1, ⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w.1 - z.1)‖

/-- Uncurried defining formula for `unitBallApproxDefect`. -/
theorem unitBallApproxDefect_def (L : X →L[𝕜] X) :
    unitBallApproxDefect L = fun F : Submodule 𝕜 X ↦
      ⨆ w : closedBall (0 : X) 1, ⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w.1 - z.1)‖ :=
  rfl

/-- Evaluation formula for `unitBallApproxDefect`. -/
@[grind =]
theorem unitBallApproxDefect_apply (L : X →L[𝕜] X) (F : Submodule 𝕜 X) :
    unitBallApproxDefect L F =
      ⨆ w : closedBall (0 : X) 1, ⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w.1 - z.1)‖ :=
  rfl

private lemma nonempty_closedUnitBall : Nonempty ↥(closedBall (0 : X) 1) :=
  ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

private lemma nonempty_inter_closedUnitBall (F : Submodule 𝕜 X) :
    Nonempty ↥((F : Set X) ∩ closedBall (0 : X) 1) :=
  ⟨⟨0, F.zero_mem, mem_closedBall_self zero_le_one⟩⟩

private lemma bddBelow_inner_norm (L : X →L[𝕜] X) (F : Submodule 𝕜 X)
    (w : closedBall (0 : X) 1) :
    BddBelow (range fun z : ↥((F : Set X) ∩ closedBall 0 1) ↦ ‖L (w.1 - z.1)‖) :=
  ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩

private lemma inner_ciInf_le_norm (L : X →L[𝕜] X) (F : Submodule 𝕜 X)
    (w : closedBall (0 : X) 1) :
    (⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w.1 - z.1)‖) ≤ ‖L‖ := by
  let z₀ : ↥((F : Set X) ∩ closedBall 0 1) := ⟨0, F.zero_mem, mem_closedBall_self zero_le_one⟩
  calc (⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w.1 - z.1)‖)
      ≤ ‖L (w.1 - z₀.1)‖ := ciInf_le (bddBelow_inner_norm L F w) z₀
    _ = ‖L w.1‖ := by simp [z₀]
    _ ≤ ‖L‖ * ‖w.1‖ := L.le_opNorm w.1
    _ ≤ ‖L‖ * 1 := by gcongr; exact mem_closedBall_zero_iff.1 w.2
    _ = ‖L‖ := mul_one _

private lemma bddAbove_outer_ciInf (L : X →L[𝕜] X) (F : Submodule 𝕜 X) :
    BddAbove (range fun w : closedBall (0 : X) 1 ↦
      ⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w.1 - z.1)‖) :=
  ⟨‖L‖, forall_mem_range.2 (inner_ciInf_le_norm L F)⟩

/-- `unitBallApproxDefect L F` is nonnegative. -/
theorem unitBallApproxDefect_nonneg (L : X →L[𝕜] X) (F : Submodule 𝕜 X) :
    0 ≤ unitBallApproxDefect L F := by
  let w₀ : closedBall (0 : X) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have := nonempty_inter_closedUnitBall F
  calc (0 : ℝ) ≤ ⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w₀.1 - z.1)‖ :=
        le_ciInf fun _ ↦ norm_nonneg _
    _ ≤ unitBallApproxDefect L F := le_ciSup (bddAbove_outer_ciInf L F) w₀

/-- `unitBallApproxDefect L F` is at most the operator norm `‖L‖` (witnessed by `z = 0`). -/
theorem unitBallApproxDefect_le_norm (L : X →L[𝕜] X) (F : Submodule 𝕜 X) :
    unitBallApproxDefect L F ≤ ‖L‖ := by
  have := nonempty_closedUnitBall (X := X)
  exact ciSup_le (inner_ciInf_le_norm L F)

/-- The zero operator has zero unit-ball approximation defect relative to any subspace `F`. -/
@[simp, grind =]
theorem unitBallApproxDefect_zero_left (F : Submodule 𝕜 X) :
    unitBallApproxDefect (0 : X →L[𝕜] X) F = 0 :=
  le_antisymm ((unitBallApproxDefect_le_norm 0 F).trans_eq norm_zero)
    (unitBallApproxDefect_nonneg 0 F)

/-- Relative to the full space `⊤`, every bounded operator has zero unit-ball approximation
defect. -/
@[simp, grind =]
theorem unitBallApproxDefect_top (L : X →L[𝕜] X) :
    unitBallApproxDefect L ⊤ = 0 := by
  refine le_antisymm ?_ (unitBallApproxDefect_nonneg L ⊤)
  have := nonempty_closedUnitBall (X := X)
  refine ciSup_le fun w ↦ ?_
  let z : ↥(((⊤ : Submodule 𝕜 X) : Set X) ∩ closedBall 0 1) := ⟨w.1, trivial, w.2⟩
  exact (ciInf_le (bddBelow_inner_norm L ⊤ w) z).trans_eq (by simp [z])

/-- Strict upper-bound characterization of `unitBallApproxDefect`:
`unitBallApproxDefect L F < c` holds if and only if there is a uniform margin `θ < c` such that
every `w` in the closed unit ball admits `z ∈ F` in the closed unit ball with `‖L (w - z)‖ ≤ θ`. -/
@[grind =]
theorem unitBallApproxDefect_lt_iff (L : X →L[𝕜] X) (F : Submodule 𝕜 X) (c : ℝ) :
    unitBallApproxDefect L F < c ↔
      ∃ θ < c, ∀ w : X, ‖w‖ ≤ 1 → ∃ z ∈ F, ‖z‖ ≤ 1 ∧ ‖L (w - z)‖ ≤ θ := by
  have := nonempty_closedUnitBall (X := X)
  have := nonempty_inter_closedUnitBall F
  constructor
  · intro hlt
    refine ⟨(unitBallApproxDefect L F + c) / 2, by linarith, fun w hw ↦ ?_⟩
    let w' : closedBall (0 : X) 1 := ⟨w, mem_closedBall_zero_iff.2 hw⟩
    have hw_lt : (⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w'.1 - z.1)‖) <
        (unitBallApproxDefect L F + c) / 2 := by
      have hle : (⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L (w'.1 - z.1)‖) ≤
          unitBallApproxDefect L F := le_ciSup (bddAbove_outer_ciInf L F) w'
      linarith
    obtain ⟨z, hz⟩ := (ciInf_lt_iff (bddBelow_inner_norm L F w')).1 hw_lt
    exact ⟨z.1, z.2.1, mem_closedBall_zero_iff.1 z.2.2, hz.le⟩
  · rintro ⟨θ, hθc, hθ⟩
    refine lt_of_le_of_lt (ciSup_le fun w ↦ ?_) hθc
    obtain ⟨z, hzF, hz1, hLz⟩ := hθ w.1 (mem_closedBall_zero_iff.1 w.2)
    let z' : ↥((F : Set X) ∩ closedBall 0 1) := ⟨z, hzF, mem_closedBall_zero_iff.2 hz1⟩
    exact (ciInf_le (bddBelow_inner_norm L F w) z').trans hLz

/-- Scaling form of `unitBallApproxDefect`: if `unitBallApproxDefect L F < c` and `0 < r`,
every `w` with `‖w‖ ≤ r` can be approximated by `z ∈ F` with `‖z‖ ≤ r` and `‖L (w - z)‖ < c * r`. -/
theorem exists_mem_norm_le_and_norm_sub_lt_of_unitBallApproxDefect_lt {L : X →L[𝕜] X}
    {F : Submodule 𝕜 X} {c r : ℝ} (h : unitBallApproxDefect L F < c) (hr : 0 < r) {w : X}
    (hw : ‖w‖ ≤ r) :
    ∃ z ∈ F, ‖z‖ ≤ r ∧ ‖L (w - z)‖ < c * r := by
  obtain ⟨θ, hθc, hθ⟩ := (unitBallApproxDefect_lt_iff L F c).1 h
  set w₀ : X := ((r⁻¹ : ℝ) : 𝕜) • w
  have hw₀ : ‖w₀‖ ≤ 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr)]
    exact (inv_mul_le_one₀ hr).2 hw
  obtain ⟨z₀, hz₀F, hz₀1, hLz₀⟩ := hθ w₀ hw₀
  refine ⟨(r : 𝕜) • z₀, F.smul_mem _ hz₀F, ?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    nlinarith [norm_nonneg z₀]
  · have hsub : w - (r : 𝕜) • z₀ = (r : 𝕜) • (w₀ - z₀) := by
      have hr_ne : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hr.ne'
      simp [w₀, smul_sub, smul_smul, mul_inv_cancel₀ hr_ne]
    rw [hsub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    nlinarith [norm_nonneg (L (w₀ - z₀))]

/-- **Perturbation stability of `unitBallApproxDefect`**:
`unitBallApproxDefect L₁ F ≤ unitBallApproxDefect L₂ F + 2 * ‖L₁ - L₂‖`. -/
theorem unitBallApproxDefect_le_add_two_mul_norm_sub (L₁ L₂ : X →L[𝕜] X) (F : Submodule 𝕜 X) :
    unitBallApproxDefect L₁ F ≤ unitBallApproxDefect L₂ F + 2 * ‖L₁ - L₂‖ := by
  have := nonempty_closedUnitBall (X := X)
  have := nonempty_inter_closedUnitBall F
  refine ciSup_le fun w ↦ ?_
  have hw_le : (⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L₁ (w.1 - z.1)‖) - 2 * ‖L₁ - L₂‖ ≤
      ⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L₂ (w.1 - z.1)‖ := by
    refine le_ciInf fun z ↦ sub_le_iff_le_add.2 ?_
    have h1 : (⨅ u : ↥((F : Set X) ∩ closedBall 0 1), ‖L₁ (w.1 - u.1)‖) ≤ ‖L₁ (w.1 - z.1)‖ :=
      ciInf_le (bddBelow_inner_norm L₁ F w) z
    have hnorm_wz : ‖w.1 - z.1‖ ≤ 2 := by
      have hw1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
      have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.2
      linarith [norm_sub_le w.1 z.1]
    have hdiff : ‖L₁ (w.1 - z.1)‖ ≤ ‖L₂ (w.1 - z.1)‖ + 2 * ‖L₁ - L₂‖ := by
      calc ‖L₁ (w.1 - z.1)‖ = ‖L₂ (w.1 - z.1) + (L₁ - L₂) (w.1 - z.1)‖ := by
            congr 1; simp
        _ ≤ ‖L₂ (w.1 - z.1)‖ + ‖(L₁ - L₂) (w.1 - z.1)‖ := norm_add_le _ _
        _ ≤ ‖L₂ (w.1 - z.1)‖ + ‖L₁ - L₂‖ * ‖w.1 - z.1‖ := by
            gcongr; exact (L₁ - L₂).le_opNorm _
        _ ≤ ‖L₂ (w.1 - z.1)‖ + ‖L₁ - L₂‖ * 2 := by gcongr
        _ = ‖L₂ (w.1 - z.1)‖ + 2 * ‖L₁ - L₂‖ := by ring
    exact h1.trans hdiff
  have hsup : (⨅ z : ↥((F : Set X) ∩ closedBall 0 1), ‖L₂ (w.1 - z.1)‖) ≤
      unitBallApproxDefect L₂ F := le_ciSup (bddAbove_outer_ciInf L₂ F) w
  linarith

/-- **Finite-dimensional approximation of totally-bounded-plus-contraction operators**: if
`K '' closedBall 0 1` is totally bounded and `‖C‖ < μ`, there exists a finite-dimensional subspace
`F` of `X` with `unitBallApproxDefect (K + C) F < 2 * μ`. -/
theorem exists_finiteDimensional_unitBallApproxDefect_lt {K C : X →L[𝕜] X} {μ : ℝ}
    (hK : TotallyBounded (K '' closedBall 0 1)) (hC : ‖C‖ < μ) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ unitBallApproxDefect (K + C) F < 2 * μ := by
  set δ : ℝ := (μ - ‖C‖) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := finite_approx_of_totallyBounded hK δ hδ
  have : Fintype t := ht_fin.fintype
  choose z hz_ball hzK using fun y : t ↦ ht_sub y.2
  let F : Submodule 𝕜 X := Submodule.span 𝕜 (range z)
  have hF_fd : FiniteDimensional 𝕜 F := FiniteDimensional.span_of_finite 𝕜 (finite_range z)
  refine ⟨F, hF_fd, (unitBallApproxDefect_lt_iff (K + C) F (2 * μ)).2 ?_⟩
  refine ⟨δ + 2 * ‖C‖, by dsimp [δ]; linarith, fun w hw ↦ ?_⟩
  have hKw : K w ∈ K '' closedBall 0 1 := ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩
  rcases mem_iUnion₂.1 (ht_cov hKw) with ⟨y, hy_t, hdist⟩
  let i : t := ⟨y, hy_t⟩
  have hK_le : ‖K (w - z i)‖ ≤ δ := by
    rw [map_sub, ← dist_eq_norm, hzK i]
    exact (mem_ball.1 hdist).le
  have hzi_norm : ‖z i‖ ≤ 1 := mem_closedBall_zero_iff.1 (hz_ball i)
  have hC_le : ‖C (w - z i)‖ ≤ 2 * ‖C‖ := by
    calc ‖C (w - z i)‖ ≤ ‖C‖ * ‖w - z i‖ := C.le_opNorm _
      _ ≤ ‖C‖ * (‖w‖ + ‖z i‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖C‖ * 2 := by gcongr; linarith
      _ = 2 * ‖C‖ := by ring
  refine ⟨z i, Submodule.subset_span (mem_range_self i), hzi_norm, ?_⟩
  calc ‖(K + C) (w - z i)‖ = ‖K (w - z i) + C (w - z i)‖ := rfl
    _ ≤ ‖K (w - z i)‖ + ‖C (w - z i)‖ := norm_add_le _ _
    _ ≤ δ + 2 * ‖C‖ := add_le_add hK_le hC_le

/-- **Compact-plus-contraction finite-dimensional approximation**: if `K : X →L[𝕜] X` is a compact
operator and `‖C‖ < μ`, there exists a finite-dimensional subspace `F` of `X` with
`unitBallApproxDefect (K + C) F < 2 * μ`. -/
theorem exists_finiteDimensional_unitBallApproxDefect_lt_of_isCompactOperator {K C : X →L[𝕜] X}
    {μ : ℝ} (hK : IsCompactOperator (K : X → X)) (hC : ‖C‖ < μ) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ unitBallApproxDefect (K + C) F < 2 * μ := by
  obtain ⟨M, hM_comp, hM_sub⟩ :=
    (hK : IsCompactOperator (K : X →ₗ[𝕜] X)).image_closedBall_subset_compact 1
  exact exists_finiteDimensional_unitBallApproxDefect_lt
    (TotallyBounded.subset hM_sub hM_comp.totallyBounded) hC

/-- **Minimal approximating subspace dimension `ν_λ(L)`**: the minimum `m : ℕ` for which `X` admits
a finite-dimensional subspace `F` of dimension `m` satisfying `unitBallApproxDefect L F < 2 * lam`.
Keeping `FiniteDimensional 𝕜 F` inside the comprehension excludes infinite-dimensional subspaces
whose `Module.finrank` takes the default value `0`. -/
noncomputable def approxSubspaceDim (L : X →L[𝕜] X) (lam : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ F : Submodule 𝕜 X,
    FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F = m ∧ unitBallApproxDefect L F < 2 * lam}

/-- Uncurried defining formula for `approxSubspaceDim`. -/
theorem approxSubspaceDim_def (L : X →L[𝕜] X) :
    approxSubspaceDim L = fun lam ↦
      sInf {m : ℕ | ∃ F : Submodule 𝕜 X,
        FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F = m ∧ unitBallApproxDefect L F < 2 * lam} :=
  rfl

/-- Evaluation formula for `approxSubspaceDim`. -/
@[grind =]
theorem approxSubspaceDim_apply (L : X →L[𝕜] X) (lam : ℝ) :
    approxSubspaceDim L lam =
      sInf {m : ℕ | ∃ F : Submodule 𝕜 X,
        FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F = m ∧ unitBallApproxDefect L F < 2 * lam} :=
  rfl

/-- Every finite-dimensional subspace `F` with `unitBallApproxDefect L F < 2 * lam` bounds
`approxSubspaceDim L lam` from above by `Module.finrank 𝕜 F`. -/
theorem approxSubspaceDim_le_of_unitBallApproxDefect_lt {L : X →L[𝕜] X} {lam : ℝ}
    (F : Submodule 𝕜 X) [FiniteDimensional 𝕜 F] (h : unitBallApproxDefect L F < 2 * lam) :
    approxSubspaceDim L lam ≤ Module.finrank 𝕜 F :=
  Nat.sInf_le ⟨F, inferInstance, rfl, h⟩

/-- Whenever some finite-dimensional subspace satisfies `unitBallApproxDefect L F < 2 * lam`, the
infimum defining `approxSubspaceDim L lam` is attained by a finite-dimensional subspace. -/
theorem exists_submodule_finrank_eq_approxSubspaceDim_of_exists {L : X →L[𝕜] X} {lam : ℝ}
    (hex : ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ unitBallApproxDefect L F < 2 * lam) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧
      Module.finrank 𝕜 F = approxSubspaceDim L lam ∧ unitBallApproxDefect L F < 2 * lam := by
  obtain ⟨F₀, hF₀_fd, hF₀_lt⟩ := hex
  exact Nat.sInf_mem (s := {m : ℕ | ∃ F : Submodule 𝕜 X,
    FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F = m ∧ unitBallApproxDefect L F < 2 * lam})
    ⟨Module.finrank 𝕜 F₀, F₀, hF₀_fd, rfl, hF₀_lt⟩

/-- **Attainment of `approxSubspaceDim`** for a compact-plus-contraction decomposition
`L = K + C` with `IsCompactOperator (K : X → X)` and `‖C‖ < lam`. -/
theorem exists_submodule_finrank_eq_approxSubspaceDim {L K C : X →L[𝕜] X} {lam : ℝ}
    (hL : L = K + C) (hK : IsCompactOperator (K : X → X)) (hC : ‖C‖ < lam) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧
      Module.finrank 𝕜 F = approxSubspaceDim L lam ∧ unitBallApproxDefect L F < 2 * lam := by
  subst hL
  exact exists_submodule_finrank_eq_approxSubspaceDim_of_exists
    (exists_finiteDimensional_unitBallApproxDefect_lt_of_isCompactOperator hK hC)

/-- For every `lam > 0`, the zero operator has minimal approximating subspace dimension `0`. -/
@[simp, grind =]
theorem approxSubspaceDim_zero {lam : ℝ} (hlam : 0 < lam) :
    approxSubspaceDim (0 : X →L[𝕜] X) lam = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  simpa using approxSubspaceDim_le_of_unitBallApproxDefect_lt (L := (0 : X →L[𝕜] X)) (lam := lam)
    (⊥ : Submodule 𝕜 X) (by simp [hlam])

/-! ### Non-vacuity and threshold-sharpness witnesses on the identity operator -/

/-- By Riesz's lemma, for any proper closed subspace `F ≠ ⊤` of `X`, the unit-ball approximation
defect of `ContinuousLinearMap.id 𝕜 X` relative to `F` is exactly `1`. -/
theorem unitBallApproxDefect_id_eq_one_of_ne_top {F : Submodule 𝕜 X}
    (hFc : IsClosed (F : Set X)) (hF : F ≠ ⊤) :
    unitBallApproxDefect (ContinuousLinearMap.id 𝕜 X) F = 1 := by
  have := nonempty_closedUnitBall (X := X)
  have := nonempty_inter_closedUnitBall F
  refine le_antisymm ?_ ?_
  · exact (unitBallApproxDefect_le_norm (ContinuousLinearMap.id 𝕜 X) F).trans
      ContinuousLinearMap.norm_id_le
  · refine le_of_forall_lt fun r hr ↦ ?_
    have hex_notMem : ∃ x : X, x ∉ F := by
      by_contra! hall
      exact hF (Submodule.eq_top_iff'.2 hall)
    have hr' : (r + 1) / 2 < 1 := by linarith
    obtain ⟨w₀, -, hw₀_norm, hw₀_dist⟩ := riesz_lemma_of_lt_one hFc hex_notMem hr'
    let w : closedBall (0 : X) 1 := ⟨w₀, mem_closedBall_zero_iff.2 hw₀_norm.le⟩
    have hr_le : (r + 1) / 2 ≤ ⨅ z : ↥((F : Set X) ∩ closedBall 0 1),
        ‖ContinuousLinearMap.id 𝕜 X (w.1 - z.1)‖ :=
      le_ciInf fun z ↦ hw₀_dist z.1 z.2.1
    have hsup : (⨅ z : ↥((F : Set X) ∩ closedBall 0 1),
        ‖ContinuousLinearMap.id 𝕜 X (w.1 - z.1)‖) ≤
        unitBallApproxDefect (ContinuousLinearMap.id 𝕜 X) F :=
      le_ciSup (bddAbove_outer_ciInf (ContinuousLinearMap.id 𝕜 X) F) w
    linarith

/-- On any finite-dimensional normed space `X` over `𝕜` and any `lam ∈ (0, 1 / 2)`, the minimal
approximating subspace dimension of the identity operator is `Module.finrank 𝕜 X`. -/
theorem approxSubspaceDim_id_eq_finrank [FiniteDimensional 𝕜 X] {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) (1 / 2)) :
    approxSubspaceDim (ContinuousLinearMap.id 𝕜 X) lam = Module.finrank 𝕜 X := by
  have htop_lt : unitBallApproxDefect (ContinuousLinearMap.id 𝕜 X) ⊤ < 2 * lam := by
    simp [hlam.1]
  obtain ⟨F, hF_fd, hF_rank, hF_lt⟩ :=
    exists_submodule_finrank_eq_approxSubspaceDim_of_exists ⟨⊤, inferInstance, htop_lt⟩
  have hF_top : F = ⊤ := by
    by_contra hF_ne
    have hF_closed : IsClosed (F : Set X) := F.isClosed_of_finiteDimensional
    rw [unitBallApproxDefect_id_eq_one_of_ne_top hF_closed hF_ne] at hF_lt
    linarith [hlam.2]
  rw [← hF_rank, hF_top, finrank_top]

/-- Non-vacuity witness: on any nontrivial finite-dimensional normed space `X` over `𝕜` and any
`lam ∈ (0, 1 / 2)`, `approxSubspaceDim (ContinuousLinearMap.id 𝕜 X) lam` is strictly positive. -/
theorem approxSubspaceDim_id_pos [FiniteDimensional 𝕜 X] [Nontrivial X] {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < approxSubspaceDim (ContinuousLinearMap.id 𝕜 X) lam := by
  rw [approxSubspaceDim_id_eq_finrank hlam]
  exact Module.finrank_pos

/-- Threshold-sharpness witness: whenever `1 / 2 < lam`, even on a nontrivial normed space `X` the
trivial subspace `⊥` suffices, so `approxSubspaceDim (ContinuousLinearMap.id 𝕜 X) lam = 0`. -/
theorem approxSubspaceDim_id_eq_zero_of_gt_half {lam : ℝ} (hlam : 1 / 2 < lam) :
    approxSubspaceDim (ContinuousLinearMap.id 𝕜 X) lam = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hbot_lt : unitBallApproxDefect (ContinuousLinearMap.id 𝕜 X) ⊥ < 2 * lam := by
    have hle : unitBallApproxDefect (ContinuousLinearMap.id 𝕜 X) ⊥ ≤ 1 :=
      (unitBallApproxDefect_le_norm (ContinuousLinearMap.id 𝕜 X) ⊥).trans
        ContinuousLinearMap.norm_id_le
    linarith
  simpa using approxSubspaceDim_le_of_unitBallApproxDefect_lt (⊥ : Submodule 𝕜 X) hbot_lt

end OperatorApproximation

end Papers.arxiv_2506_10388
