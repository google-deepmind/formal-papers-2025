module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2502_19381.Hyperangle

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Hyperplanes and Minimum-Volume Sections for the Nonnegative Orthant

Formalization in Lean with standard axioms of the first part of Section 3 of Mushkarov–Nikolov
(`arXiv:2502.19381`) for the nonnegative orthant $K = (\mathbb{R}_0^+)^n$ in $\mathbb{R}^n$:

1. **Basis bridge and stationary point set**: `stdBasis`, `linearIndependent_stdBasis`,
   `hyperangleCone_stdBasis_eq`, and `stationaryPointSet_nonnegOrthant_eq_interior` ($S = K^\circ$
   for $n \ge 2$).
2. **The irrational root equation**: `orthantHalfParam`, `orthantRootFn`, continuity and strict
   monotonicity on $[-\min_i b_i^2, +\infty)$, boundary values $f_A(0) = 1/2$ and
   $f_A(+\infty) = (1 - n)/2$, existence and uniqueness of the positive root $\lambda_A$, and ray
   intercepts $c_i = b_i + \sqrt{b_i^2 + \lambda_A}$.
3. **Uniqueness, optimality, and section volume (Proposition 6)**: `orthantStationaryNormal`,
   `nonnegOrthant_existsUnique_stationaryHyperplane`, `norm_orthantStationaryNormal_sq`,
   `volume_orthogonalCornerSimplex`, and `coneSectionVolume_orthantStationaryNormal`.
4. **Circumcenter identity and Erratum 1**: `sub_circumcenter_nonnegOrthant_eq`
   ($A - C = \frac{n-3}{2}(H - A)$), `circumcenter_nonnegOrthant_eq_iff`
   ($C = A \iff n = 3 \lor \forall i\, j,\; a_i = a_j$), `circumcenter_eq_of_finrank_three`, and
   the counterexample `erratum_circumcenter_eq_dim_four` ($n = 4$, $A = (1, 1, 1, 1)$).
5. **Minimum-length quadrant cuts in $\mathbb{R}^2$ (Corollary 7)**: `orthantLambda_finTwo`,
   `orthantIntercept_finTwo_zero`, `orthantIntercept_finTwo_one`,
   `coneSectionVolume_orthantStationaryNormal_finTwo`, and `min_segment_nonnegOrthant_finTwo`.

## Main declarations

* `stdBasis`, `linearIndependent_stdBasis`, `hyperangleCone_stdBasis_eq`,
  `stationaryPointSet_nonnegOrthant_eq_interior`.
* `orthantHalfParam`, `orthantRootFn`, `continuousOn_orthantRootFn`,
  `strictAntiOn_orthantRootFn`, `orthantRootFn_zero`, `tendsto_orthantRootFn_atTop`,
  `existsUnique_orthantLambda`, `orthantLambda`, `orthantIntercept`.
* `orthantStationaryNormal`, `nonnegOrthant_existsUnique_stationaryHyperplane`,
  `norm_orthantStationaryNormal_sq`, `volume_orthogonalCornerSimplex`,
  `coneSectionVolume_orthantStationaryNormal`.
* `sub_circumcenter_nonnegOrthant_eq`, `circumcenter_nonnegOrthant_eq_iff`,
  `circumcenter_eq_of_finrank_three`, `erratum_circumcenter_eq_dim_four`.
* `orthantLambda_finTwo`, `coneSectionVolume_orthantStationaryNormal_finTwo`,
  `affineLine_nonnegOrthant_finTwo_eq_coneHyperplane`, `min_segment_nonnegOrthant_finTwo`.

## Source correspondence

* Section 3 (`cone.tex`, lines 375–432, `arXiv:2502.19381v2`):
  irrational root equation, Proposition 6 (`\label{df}`), circumcenter remark, Corollary 7
  (`\label{plane}`).

## Formalization notes

* `cone.tex` lines 415–416 (`arXiv:2502.19381v2`) states that the circumcenter $C$ of the
  stationary section simplex $\mathcal{A}$ coincides with $A$ if and only if $n = 3$. In fact,
  for every $n \ge 2$, $A - C = \frac{n - 3}{2}(H - A)$, so $C = A$ holds if and only if
  $n = 3$ or all coordinates of $A$ are equal (`circumcenter_nonnegOrthant_eq_iff`). In
  particular, `erratum_circumcenter_eq_dim_four` exhibits $A = (1, 1, 1, 1) \in (\mathbb{R}^+)^4$
  with $\lambda_A = 4$, $c_i = 4$, and $C = A$ while $4 \ne 3$.
-/

@[expose] public section

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2502_19381

/-! ### Basis bridge and stationary point set of the nonnegative orthant -/

section BasisBridge

/-- The `i`-th standard unit basis vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdBasis (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Definitional unfolding of `stdBasis`. -/
lemma stdBasis_def (n : ℕ) (i : Fin n) :
    stdBasis n i = EuclideanSpace.single i (1 : ℝ) := rfl

/-- Coordinatewise formula for `stdBasis`. -/
@[simp, grind =]
lemma stdBasis_apply (n : ℕ) (i j : Fin n) :
    (stdBasis n i).ofLp j = if j = i then 1 else 0 := by simp [stdBasis_def]

/-- Inner product with `stdBasis n i` on the right extracts the `i`-th coordinate. -/
@[simp, grind =]
lemma inner_stdBasis_right (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, stdBasis n i⟫ = x.ofLp i := by simp [stdBasis_def, EuclideanSpace.inner_single_right]

/-- Inner product with `stdBasis n i` on the left extracts the `i`-th coordinate. -/
@[simp, grind =]
lemma inner_stdBasis_left (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪stdBasis n i, x⟫ = x.ofLp i := by rw [real_inner_comm, inner_stdBasis_right]

/-- The family `stdBasis n` is linearly independent over `ℝ`. -/
theorem linearIndependent_stdBasis (n : ℕ) : LinearIndependent ℝ (stdBasis n) :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [stdBasis_def, Pi.single_apply] using congrFun (congrArg WithLp.ofLp hc) i

/-- The family `stdBasis n` is orthonormal in `EuclideanSpace ℝ (Fin n)`. -/
theorem orthonormal_stdBasis (n : ℕ) : Orthonormal ℝ (stdBasis n) := by
  rw [orthonormal_iff_ite]; intro i j; rw [inner_stdBasis_left, stdBasis_apply]

/-- Any `x : EuclideanSpace ℝ (Fin n)` expands in `stdBasis n` with coefficients `x.ofLp i`. -/
lemma sum_ofLp_smul_stdBasis (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, x.ofLp i • stdBasis n i = x := by
  apply WithLp.ofLp_injective 2; ext j; simp [stdBasis_apply]

/-- Coordinates of `x` in `hyperangleBasis (stdBasis n)` equal `x.ofLp i`. -/
@[simp, grind =]
lemma hyperangleBasis_stdBasis_repr (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hyperangleBasis (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin).repr x i = x.ofLp i := by
  rw [← inner_hyperangleDualVec_left, real_inner_comm]
  have h1 : ⟪x, hyperangleDualVec (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin i⟫ =
      ∑ j : Fin n, x.ofLp j * ⟪stdBasis n j, hyperangleDualVec (stdBasis n)
        (linearIndependent_stdBasis n) finrank_euclideanSpace_fin i⟫ := by
    conv_lhs => rw [← sum_ofLp_smul_stdBasis n x, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
  have h2 : ∀ j : Fin n, ⟪stdBasis n j, hyperangleDualVec (stdBasis n)
      (linearIndependent_stdBasis n) finrank_euclideanSpace_fin i⟫ = if j = i then 1 else 0 :=
    fun j ↦ by rw [real_inner_comm, inner_hyperangleDualVec_eq_ite]
  rw [h1]; simp [h2]

/-- The hyperangle generated by `stdBasis n` equals `ProperCone.nonnegOrthant (Fin n)`. -/
theorem hyperangleCone_stdBasis_eq (n : ℕ) :
    hyperangleCone (stdBasis n) (linearIndependent_stdBasis n) finrank_euclideanSpace_fin =
      ProperCone.nonnegOrthant (Fin n) := by
  ext x; simp [mem_hyperangleCone_iff, ProperCone.mem_nonnegOrthant_iff]

/-- For `2 ≤ n`, the stationary point set of `ProperCone.nonnegOrthant (Fin n)` equals its
topological interior. -/
theorem stationaryPointSet_nonnegOrthant_eq_interior {n : ℕ} (hn : 2 ≤ n) :
    stationaryPointSet (ProperCone.nonnegOrthant (Fin n)) =
      interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← hyperangleCone_stdBasis_eq n]
  refine stationaryPointSet_eq_interior_of_innerDual_le hn (stdBasis n)
    (linearIndependent_stdBasis n) finrank_euclideanSpace_fin ?_
  rw [hyperangleCone_stdBasis_eq n]
  exact (ProperCone.isSelfDual_nonnegOrthant (Fin n)).innerDual_eq.le

end BasisBridge

/-! ### The irrational root equation -/

section RootEquation

/-- Rescaled coordinate parameter $b_i = \frac{n - 1}{2} a_i$ associated with
$A = (a_0, \dots, a_{n-1}) \in \mathbb{R}^n$. -/
noncomputable def orthantHalfParam (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  ((n : ℝ) - 1) / 2 * A.ofLp i

/-- Definitional unfolding of `orthantHalfParam`. -/
lemma orthantHalfParam_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    orthantHalfParam n A i = ((n : ℝ) - 1) / 2 * A.ofLp i := rfl

/-- When `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`, every parameter
`orthantHalfParam n A i` is strictly positive. -/
lemma orthantHalfParam_pos {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    (i : Fin n) : 0 < orthantHalfParam n A i := by
  have ha : 0 < A.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hA i
  have hn1 : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_pos hn1 ha

/-- The decreasing irrational function
$$f_A(x) = \sum_{i = 0}^{n - 1} \frac{b_i}{b_i + \sqrt{b_i^2 + x}} - \frac{n - 1}{2}$$
determining the stationary hyperplane parameter for an interior point `A` of the orthant. -/
noncomputable def orthantRootFn (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (x : ℝ) : ℝ :=
  (∑ i : Fin n, orthantHalfParam n A i /
    (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + x))) - ((n : ℝ) - 1) / 2

/-- Definitional unfolding of `orthantRootFn`. -/
lemma orthantRootFn_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    orthantRootFn n A x = (∑ i : Fin n, orthantHalfParam n A i /
      (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + x))) - ((n : ℝ) - 1) / 2 :=
  rfl

/-- For `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`, `orthantRootFn n A`
is continuous on `Set.Ici (-m)` where `m = min_i (orthantHalfParam n A i) ^ 2`. -/
theorem continuousOn_orthantRootFn {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    let m := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ orthantHalfParam n A i ^ 2)
    ContinuousOn (orthantRootFn n A) (Set.Ici (-m)) := by
  intro _
  have hb_pos : ∀ i : Fin n, 0 < orthantHalfParam n A i := orthantHalfParam_pos hn hA
  refine Continuous.continuousOn ((continuous_finsetSum Finset.univ fun i _ ↦ ?_).sub
    continuous_const)
  exact continuous_const.div (continuous_const.add ((continuous_const.add continuous_id).sqrt))
    fun x ↦ (add_pos_of_pos_of_nonneg (hb_pos i) (Real.sqrt_nonneg _)).ne'

/-- For `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`, `orthantRootFn n A`
is strictly decreasing on `Set.Ici (-m)` where `m = min_i (orthantHalfParam n A i) ^ 2`. -/
theorem strictAntiOn_orthantRootFn {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    let m := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ orthantHalfParam n A i ^ 2)
    StrictAntiOn (orthantRootFn n A) (Set.Ici (-m)) := by
  intro m x hx y _ hxy
  have hb_pos : ∀ i : Fin n, 0 < orthantHalfParam n A i := orthantHalfParam_pos hn hA
  have hterm : ∀ i : Fin n,
      orthantHalfParam n A i / (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + y)) <
        orthantHalfParam n A i /
          (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + x)) := fun i ↦ by
    have hm_le : m ≤ orthantHalfParam n A i ^ 2 :=
      Finset.inf'_le (fun j ↦ orthantHalfParam n A j ^ 2) (Finset.mem_univ i)
    have hsqrt_lt : √(orthantHalfParam n A i ^ 2 + x) < √(orthantHalfParam n A i ^ 2 + y) :=
      Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hx]) (by linarith)
    exact div_lt_div_of_pos_left (hb_pos i)
      (add_pos_of_pos_of_nonneg (hb_pos i) (Real.sqrt_nonneg _)) (by linarith)
  have hsum := Finset.sum_lt_sum_of_nonempty
    (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    fun i _ ↦ hterm i
  simp only [orthantRootFn_def]; linarith

/-- At `x = 0`, `orthantRootFn n A 0 = 1 / 2` for `2 ≤ n` and
`A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`. -/
theorem orthantRootFn_zero {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    orthantRootFn n A 0 = 1 / 2 := by
  have hb_pos : ∀ i : Fin n, 0 < orthantHalfParam n A i := orthantHalfParam_pos hn hA
  rw [orthantRootFn_def]
  have hterm : ∀ i : Fin n,
      orthantHalfParam n A i / (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + 0)) =
        (1 / 2 : ℝ) := fun i ↦ by
    rw [add_zero, Real.sqrt_sq (hb_pos i).le]; field_simp [(hb_pos i).ne']; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- As `x → +∞`, `orthantRootFn n A x` converges to `(1 - n) / 2`. -/
theorem tendsto_orthantRootFn_atTop (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (orthantRootFn n A) Filter.atTop (𝓝 ((1 - (n : ℝ)) / 2)) := by
  have hterm : ∀ i : Fin n,
      Filter.Tendsto (fun x : ℝ ↦ orthantHalfParam n A i /
          (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + x)))
        Filter.atTop (𝓝 0) := fun i ↦ by
    have hsqrt : Filter.Tendsto (fun x : ℝ ↦ √(orthantHalfParam n A i ^ 2 + x))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨(max M 0) ^ 2, fun x hx ↦ ?_⟩
      have h1 : (max M 0) ^ 2 ≤ orthantHalfParam n A i ^ 2 + x := by
        linarith [sq_nonneg (orthantHalfParam n A i)]
      exact (le_max_left M 0).trans <|
        (Real.sqrt_sq (le_max_right M 0)).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hden : Filter.Tendsto (fun x : ℝ ↦ orthantHalfParam n A i +
        √(orthantHalfParam n A i ^ 2 + x)) Filter.atTop Filter.atTop :=
      tendsto_const_nhds.add_atTop hsqrt
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
  have hsum : Filter.Tendsto (fun x : ℝ ↦ ∑ i : Fin n, orthantHalfParam n A i /
      (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + x))) Filter.atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  have hsub := hsum.sub (tendsto_const_nhds (x := ((n : ℝ) - 1) / 2))
  have hfun : orthantRootFn n A = fun x ↦ (∑ i : Fin n, orthantHalfParam n A i /
      (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + x))) - ((n : ℝ) - 1) / 2 := rfl
  rw [hfun]; simpa [show (0 : ℝ) - ((n : ℝ) - 1) / 2 = (1 - (n : ℝ)) / 2 by ring] using hsub

/-- Existence and uniqueness of the real root `l ≥ -m` of `orthantRootFn n A l = 0`. -/
theorem existsUnique_orthantLambda {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    let m := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ orthantHalfParam n A i ^ 2)
    ∃! l : ℝ, -m ≤ l ∧ orthantRootFn n A l = 0 := by
  intro m
  have hm_nonneg : 0 ≤ m :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ sq_nonneg (orthantHalfParam n A i)
  have hlim_neg : (1 - (n : ℝ)) / 2 < 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_orthantRootFn_atTop n A).eventually (Iio_mem_nhds hlim_neg))
  let R : ℝ := max N 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hIcc_sub : Set.Icc (0 : ℝ) R ⊆ Set.Ici (-m) := fun x hx ↦
    Set.mem_Ici.mpr (by linarith [hx.1, hm_nonneg])
  obtain ⟨l, hl_mem, hl_root⟩ := intermediate_value_Icc' hR_pos.le
    ((continuousOn_orthantRootFn hn hA).mono hIcc_sub)
    ⟨(hN R (le_max_left _ _)).le, by rw [orthantRootFn_zero hn hA]; norm_num⟩
  exact ⟨l, ⟨hIcc_sub hl_mem, hl_root⟩, fun l' ⟨hl'_ge, hl'_root⟩ ↦
    (strictAntiOn_orthantRootFn hn hA).injOn hl'_ge (hIcc_sub hl_mem)
      (hl'_root.trans hl_root.symm)⟩

/-- Existence and uniqueness of a strictly positive root `0 < l` of `orthantRootFn n A l = 0`. -/
theorem existsUnique_pos_orthantLambda {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃! l : ℝ, 0 < l ∧ orthantRootFn n A l = 0 := by
  let m := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i ↦ orthantHalfParam n A i ^ 2)
  have hm_nonneg : 0 ≤ m :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ sq_nonneg (orthantHalfParam n A i)
  obtain ⟨l, ⟨hl_ge, hl_root⟩, huniq⟩ := existsUnique_orthantLambda hn hA
  have hl_pos : 0 < l := by
    have hlt : orthantRootFn n A l < orthantRootFn n A 0 := by
      rw [hl_root, orthantRootFn_zero hn hA]; norm_num
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt0
    · exact hlt.ne rfl
    · have := (strictAntiOn_orthantRootFn hn hA) hl_ge (Set.mem_Ici.mpr (by linarith)) hlt0
      linarith
  exact ⟨l, ⟨hl_pos, hl_root⟩, fun l' ⟨hl'_pos, hl'_root⟩ ↦ huniq l' ⟨by linarith, hl'_root⟩⟩

/-- The unique positive root `λ_A > 0` of `orthantRootFn n A x = 0` for
`A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`. -/
noncomputable def orthantLambda (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Classical.epsilon fun l : ℝ ↦ 0 < l ∧ orthantRootFn n A l = 0

/-- Definitional unfolding of `orthantLambda`. -/
lemma orthantLambda_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) :
    orthantLambda n A = Classical.epsilon fun l : ℝ ↦ 0 < l ∧ orthantRootFn n A l = 0 := rfl

/-- Specification of `orthantLambda`: `0 < orthantLambda n A` and
`orthantRootFn n A (orthantLambda n A) = 0`. -/
lemma orthantLambda_spec {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < orthantLambda n A ∧ orthantRootFn n A (orthantLambda n A) = 0 :=
  Classical.epsilon_spec (existsUnique_pos_orthantLambda hn hA).exists

/-- Positivity of `orthantLambda n A` for `2 ≤ n` and `A ∈ interior K`. -/
lemma orthantLambda_pos {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < orthantLambda n A := (orthantLambda_spec hn hA).1

/-- Root property `orthantRootFn n A (orthantLambda n A) = 0`. -/
lemma orthantRootFn_orthantLambda {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    orthantRootFn n A (orthantLambda n A) = 0 := (orthantLambda_spec hn hA).2

/-- Uniqueness characterization of `orthantLambda`: any `l ≥ -m` (in particular any `l > 0`)
solving `orthantRootFn n A l = 0` equals `orthantLambda n A`. -/
theorem orthantLambda_eq {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    {l : ℝ} (hl_ge : -(Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ orthantHalfParam n A i ^ 2)) ≤ l)
    (hl_root : orthantRootFn n A l = 0) :
    orthantLambda n A = l := by
  obtain ⟨_, _, huniq⟩ := existsUnique_orthantLambda hn hA
  have hm_nonneg : 0 ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ orthantHalfParam n A i ^ 2) :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ sq_nonneg (orthantHalfParam n A i)
  exact (huniq _ ⟨by linarith [orthantLambda_pos hn hA],
    orthantRootFn_orthantLambda hn hA⟩).trans (huniq l ⟨hl_ge, hl_root⟩).symm

/-- Positive-root characterization of `orthantLambda`. -/
theorem orthantLambda_eq_of_pos {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    {l : ℝ} (hl_pos : 0 < l) (hl_root : orthantRootFn n A l = 0) :
    orthantLambda n A = l := by
  have hm_nonneg : 0 ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ orthantHalfParam n A i ^ 2) :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ sq_nonneg (orthantHalfParam n A i)
  exact orthantLambda_eq hn hA (by linarith) hl_root

/-- Ray intercept $c_i = b_i + \sqrt{b_i^2 + \lambda_A}$ along the `i`-th coordinate axis for
the stationary hyperplane through `A`. -/
noncomputable def orthantIntercept (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + orthantLambda n A)

/-- Definitional unfolding of `orthantIntercept`. -/
lemma orthantIntercept_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    orthantIntercept n A i =
      orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + orthantLambda n A) := rfl

/-- Positivity of every ray intercept `orthantIntercept n A i`. -/
lemma orthantIntercept_pos {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    (i : Fin n) : 0 < orthantIntercept n A i :=
  add_pos_of_pos_of_nonneg (orthantHalfParam_pos hn hA i) (Real.sqrt_nonneg _)

/-- Quadratic relation $c_i^2 - (n - 1) c_i a_i = \lambda_A$ satisfied by every ray intercept. -/
theorem orthantIntercept_sq_sub {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    (i : Fin n) :
    orthantIntercept n A i ^ 2 - ((n : ℝ) - 1) * orthantIntercept n A i * A.ofLp i =
      orthantLambda n A := by
  have hl_pos := orthantLambda_pos hn hA
  have hsq : √(orthantHalfParam n A i ^ 2 + orthantLambda n A) ^ 2 =
      orthantHalfParam n A i ^ 2 + orthantLambda n A := Real.sq_sqrt (by positivity)
  rw [orthantIntercept_def]
  have halg : (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + orthantLambda n A)) ^ 2 -
      ((n : ℝ) - 1) * (orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + orthantLambda n A)) *
        A.ofLp i =
      √(orthantHalfParam n A i ^ 2 + orthantLambda n A) ^ 2 - orthantHalfParam n A i ^ 2 := by
    rw [orthantHalfParam_def]; ring
  rw [halg, hsq]; ring

/-- Hyperplane containment identity $\sum_{i = 0}^{n - 1} a_i / c_i = 1$. -/
theorem sum_div_orthantIntercept_eq_one {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    ∑ i : Fin n, A.ofLp i / orthantIntercept n A i = 1 := by
  have hroot := orthantRootFn_orthantLambda hn hA; rw [orthantRootFn_def, sub_eq_zero] at hroot
  have hmul : (((n : ℝ) - 1) / 2) * ∑ i : Fin n, A.ofLp i / orthantIntercept n A i =
      ((n : ℝ) - 1) / 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [orthantIntercept_def, orthantHalfParam_def]; ring).trans hroot
  have hn1 : (((n : ℝ) - 1) / 2) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_left_cancel₀ hn1 (hmul.trans (mul_one _).symm)

/-- Distance-squared normalization $\lambda_A \sum_{i = 0}^{n - 1} c_i^{-2} = 1$. -/
theorem orthantLambda_mul_sum_inv_sq_eq_one {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    orthantLambda n A * ∑ i : Fin n, (orthantIntercept n A i)⁻¹ ^ 2 = 1 := by
  have hc_pos := orthantIntercept_pos hn hA
  have hsum : ∑ i : Fin n, (1 - ((n : ℝ) - 1) * (A.ofLp i / orthantIntercept n A i)) =
      orthantLambda n A * ∑ i : Fin n, (orthantIntercept n A i)⁻¹ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← orthantIntercept_sq_sub hn hA i]; field_simp [(hc_pos i).ne']
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, sum_div_orthantIntercept_eq_one hn hA, mul_one] at hsum
  linarith

end RootEquation

/-! ### Orthogonal corner simplex volume and truncated orthant caps -/

section CornerSimplexVolume

private lemma faceOpposite_last_points {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace P] [NormedAddTorsor E P] {n : ℕ} (s : Affine.Simplex ℝ P (n + 1))
    (j : Fin (n + 1)) :
    (s.faceOpposite (Fin.last (n + 1))).points j = s.points j.castSucc := by
  rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove_last_apply]; rfl

private lemma altitudeFoot_last_of_orthogonalCorner {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P] {n : ℕ}
    (s : Affine.Simplex ℝ P (n + 1)) (e : Fin (n + 1) → E) (he : Orthonormal ℝ e)
    (c : Fin (n + 1) → ℝ) (hs : ∀ i : Fin (n + 1), s.points i.succ -ᵥ s.points 0 = c i • e i) :
    s.altitudeFoot (Fin.last (n + 1)) = s.points 0 := by
  let v : Fin (n + 2) := Fin.last (n + 1)
  let F := affineSpan ℝ (Set.range (s.faceOpposite v).points)
  have h0_mem : s.points 0 ∈ F := mem_affineSpan ℝ ⟨0, by rw [faceOpposite_last_points]; rfl⟩
  have hsub_dir : s.points 0 -ᵥ s.altitudeFoot v ∈ F.direction :=
    F.vsub_mem_direction h0_mem (s.altitudeFoot_mem_affineSpan_faceOpposite v)
  have hv0_orth : s.points v -ᵥ s.points 0 ∈ F.directionᗮ := by
    rw [Submodule.mem_orthogonal']
    have hdir : F.direction = Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦
        (s.faceOpposite v).points j -ᵥ (s.faceOpposite v).points 0) := by
      dsimp only [F]
      rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ _ 0]; rfl
    rw [hdir]; intro w hw
    induction hw using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [faceOpposite_last_points, show (0 : Fin (n + 1)).castSucc = 0 from rfl]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · dsimp only
        rw [faceOpposite_last_points, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
          vsub_self, inner_zero_right]
      · dsimp only
        have hv_eq : v = (Fin.last n).succ := by ext; simp [v]
        have hk_eq : k.succ.castSucc = k.castSucc.succ := rfl
        rw [faceOpposite_last_points, hk_eq, hs k.castSucc, hv_eq, hs (Fin.last n),
          real_inner_smul_left, real_inner_smul_right, he.inner_eq_zero k.castSucc_ne_last.symm,
          mul_zero, mul_zero]
  have hsub_orth : s.points 0 -ᵥ s.altitudeFoot v ∈ F.directionᗮ := by
    rw [show s.points 0 -ᵥ s.altitudeFoot v =
        (s.points v -ᵥ s.altitudeFoot v) - (s.points v -ᵥ s.points 0) from by
      rw [vsub_sub_vsub_cancel_left]]
    exact F.directionᗮ.sub_mem
      (EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal F (s.points v)) hv0_orth
  exact (eq_of_vsub_eq_zero (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' _ _).mp hsub_orth _ hsub_dir))).symm

/-- Volume formula for an orthogonal corner `n`-simplex with edges `c i • e i` (`0 < c i`,
`Orthonormal ℝ e`): `s.volume = (∏ i : Fin n, c i) / (n.factorial : ℝ)`. -/
theorem volume_orthogonalCornerSimplex {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace P] [NormedAddTorsor E P] :
    ∀ {n : ℕ} (s : Affine.Simplex ℝ P n) (e : Fin n → E),
      Orthonormal ℝ e → ∀ c : Fin n → ℝ, (∀ i, 0 < c i) →
        (∀ i : Fin n, s.points i.succ -ᵥ s.points 0 = c i • e i) →
        s.volume = (∏ i : Fin n, c i) / (n.factorial : ℝ)
  | 0, s, _, _, _, _, _ => by simp [Affine.Simplex.volume_eq_one]
  | n + 1, s, e, he, c, hc, hs => by
    let v : Fin (n + 2) := Fin.last (n + 1)
    have hface_vol : (s.faceOpposite v).volume =
        (∏ i : Fin n, c i.castSucc) / (n.factorial : ℝ) := by
      refine volume_orthogonalCornerSimplex (s.faceOpposite v) (e ∘ Fin.castSucc)
        (he.comp Fin.castSucc (Fin.castSucc_injective _)) (c ∘ Fin.castSucc)
        (fun i ↦ hc i.castSucc) fun i ↦ ?_
      change (s.faceOpposite v).points i.succ -ᵥ (s.faceOpposite v).points 0 =
        c i.castSucc • e i.castSucc
      rw [faceOpposite_last_points, faceOpposite_last_points,
        show (0 : Fin (n + 1)).castSucc = 0 from rfl,
        show i.succ.castSucc = i.castSucc.succ from rfl, hs i.castSucc]
    have hheight : s.height v = c (Fin.last n) := by
      rw [Affine.Simplex.height, altitudeFoot_last_of_orthogonalCorner s e he c hs,
        dist_eq_norm_vsub E, show v = (Fin.last n).succ from by ext; simp [v], hs (Fin.last n),
        norm_smul, Real.norm_of_nonneg (hc (Fin.last n)).le, he.norm_eq_one, mul_one]
    rw [Affine.Simplex.volume_eq s v, hheight, hface_vol, Fin.prod_univ_castSucc,
      Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hfac]

/-- The closed interior of `hyperangleCapSimplex (stdBasis n)` equals `Convex.coneTruncated K b`
for any `b ∈ K.strictDualCone`. -/
theorem closedInterior_hyperangleCapSimplex_stdBasis {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n)}
    (hb : b ∈ (hyperangleCone (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin).strictDualCone) :
    (hyperangleCapSimplex (stdBasis n) (linearIndependent_stdBasis n)
        finrank_euclideanSpace_fin hb).closedInterior =
      Convex.coneTruncated (ProperCone.nonnegOrthant (Fin n)) b := by
  let s := hyperangleCapSimplex (stdBasis n) (linearIndependent_stdBasis n)
    finrank_euclideanSpace_fin hb
  have hb_pos : ∀ i : Fin n, 0 < b.ofLp i := fun i ↦ by
    simpa [inner_stdBasis_right] using
      (mem_strictDualCone_hyperangleCone_iff (stdBasis n) (linearIndependent_stdBasis n)
        finrank_euclideanSpace_fin).mp hb i
  rw [← s.closedSimplex_eq_closedInterior]; ext x
  rw [s.mem_closedSimplex_iff, Convex.mem_coneTruncated, ProperCone.mem_nonnegOrthant_iff]
  refine ⟨?_, fun ⟨hxK, hbx⟩ ↦ ?_⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    have hsum : ∑ j : Fin (n + 1), α j • s.points j =
        ∑ i : Fin n, (α i.succ * (b.ofLp i)⁻¹) • stdBasis n i := by
      rw [Fin.sum_univ_succ, hyperangleCapSimplex_points_zero, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hyperangleCapSimplex_points_succ, hyperangleRayPoint_def, inner_stdBasis_right, smul_smul]
    rw [hsum]; refine ⟨fun i ↦ ?_, ?_⟩
    · have hcoord : (∑ j : Fin n, (α j.succ * (b.ofLp j)⁻¹) • stdBasis n j).ofLp i =
          α i.succ * (b.ofLp i)⁻¹ := by
        rw [← inner_stdBasis_left, inner_sum]
        have hterm : ∀ j : Fin n,
            ⟪stdBasis n i, (α j.succ * (b.ofLp j)⁻¹) • stdBasis n j⟫ =
              if j = i then α j.succ * (b.ofLp j)⁻¹ else 0 := fun j ↦ by
          rw [real_inner_smul_right, inner_stdBasis_left, stdBasis_apply]
          by_cases hij : j = i
          · simp [hij]
          · simp [hij, Ne.symm hij]
        simp [hterm]
      rw [hcoord]; exact mul_nonneg (hα0 i.succ) (inv_nonneg.mpr (hb_pos i).le)
    · rw [inner_sum]
      have hinner : ∑ i : Fin n, ⟪b, (α i.succ * (b.ofLp i)⁻¹) • stdBasis n i⟫ =
          ∑ i : Fin n, α i.succ := Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_right, inner_stdBasis_right]; field_simp [(hb_pos i).ne']
      rw [hinner]; linarith [hα0 0, show α 0 + ∑ i : Fin n, α i.succ = 1 from
        (Fin.sum_univ_succ α).symm.trans hα1]
  · let α : Fin (n + 1) → ℝ := Fin.cases (1 - ⟪b, x⟫) (fun i ↦ b.ofLp i * x.ofLp i)
    refine ⟨α, fun j ↦ ?_, ?_, ?_⟩
    · exact Fin.cases (sub_nonneg.mpr hbx) (fun i ↦ mul_nonneg (hb_pos i).le (hxK i)) j
    · rw [Fin.sum_univ_succ]; simp only [α, Fin.cases_zero, Fin.cases_succ]
      rw [show ∑ i : Fin n, b.ofLp i * x.ofLp i = ⟪b, x⟫ from by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]]
      ring
    · rw [Fin.sum_univ_succ, hyperangleCapSimplex_points_zero, smul_zero, zero_add]
      have hpt : ∀ i : Fin n, α i.succ • s.points i.succ = x.ofLp i • stdBasis n i := fun i ↦ by
        dsimp only [s, α]; rw [Fin.cases_succ, hyperangleCapSimplex_points_succ,
          hyperangleRayPoint_def, inner_stdBasis_right, smul_smul]
        congr 1; field_simp [(hb_pos i).ne']
      simp_rw [hpt]; exact sum_ofLp_smul_stdBasis n x

end CornerSimplexVolume

/-! ### Proposition 6: uniqueness, optimality, and section volume -/

section StationaryNonnegOrthant

/-- The canonical stationary normal vector $b_0$ with coordinates $c_i^{-1}$ associated with
an interior point $A$ of `ProperCone.nonnegOrthant (Fin n)`. -/
noncomputable def orthantStationaryNormal (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (orthantIntercept n A i)⁻¹)

/-- Definitional unfolding of `orthantStationaryNormal`. -/
lemma orthantStationaryNormal_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) :
    orthantStationaryNormal n A = WithLp.toLp 2 (fun i ↦ (orthantIntercept n A i)⁻¹) := rfl

/-- Coordinatewise formula for `orthantStationaryNormal`. -/
@[simp, grind =]
lemma orthantStationaryNormal_apply (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (orthantStationaryNormal n A).ofLp i = (orthantIntercept n A i)⁻¹ := rfl

/-- For `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`,
`orthantStationaryNormal n A` belongs to the strict dual cone of the orthant hyperangle. -/
lemma orthantStationaryNormal_mem_hyperangleStrictDualCone {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    orthantStationaryNormal n A ∈ (hyperangleCone (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin).strictDualCone := by
  rw [mem_strictDualCone_hyperangleCone_iff]; intro i
  rw [inner_stdBasis_right, orthantStationaryNormal_apply]
  exact inv_pos.mpr (orthantIntercept_pos hn hA i)

/-- For `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`,
`orthantStationaryNormal n A` belongs to `(ProperCone.nonnegOrthant (Fin n)).strictDualCone`. -/
lemma orthantStationaryNormal_mem_strictDualCone {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    orthantStationaryNormal n A ∈ (ProperCone.nonnegOrthant (Fin n)).strictDualCone := by
  rw [← hyperangleCone_stdBasis_eq n]
  exact orthantStationaryNormal_mem_hyperangleStrictDualCone hn hA

/-- For `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`,
`orthantStationaryNormal n A` is admissible for `A`. -/
lemma orthantStationaryNormal_mem_admissibleVectors {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    orthantStationaryNormal n A ∈ admissibleVectors (ProperCone.nonnegOrthant (Fin n)) A := by
  refine ⟨orthantStationaryNormal_mem_strictDualCone hn hA, ?_⟩
  rw [Convex.mem_coneHyperplane, PiLp.inner_apply]
  have hsum : ∑ i : Fin n, ⟪(orthantStationaryNormal n A).ofLp i, A.ofLp i⟫ =
      ∑ i : Fin n, A.ofLp i / orthantIntercept n A i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [orthantStationaryNormal_apply, div_eq_mul_inv, mul_comm]
  rw [hsum, sum_div_orthantIntercept_eq_one hn hA]

/-- The cap simplex `O A_0 ... A_{n-1}` for `ProperCone.nonnegOrthant (Fin n)` is orthocentric
whenever `1 ≤ n` and `b` lies in its strict dual cone. -/
theorem isOrthocentric_hyperangleCapSimplex_stdBasis {n : ℕ} (hn : 1 ≤ n)
    {b : EuclideanSpace ℝ (Fin n)}
    (hb : b ∈ (hyperangleCone (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin).strictDualCone) :
    (hyperangleCapSimplex (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin hb).IsOrthocentric := by
  have : NeZero n := ⟨by omega⟩
  rw [Affine.Simplex.isOrthocentric_iff_forall_inner_vsub_eq_zero]
  intro i j k l hik hil hjk hjl
  let x : Fin n → ℝ := fun r ↦ (⟪b, stdBasis n r⟫)⁻¹
  have hinner_std : ∀ r s : Fin n, ⟪stdBasis n r, stdBasis n s⟫ = if r = s then 1 else 0 := by
    intro r s; rw [inner_stdBasis_left, stdBasis_apply]
  have hpt : ∀ m : Fin (n + 1),
      (hyperangleCapSimplex (stdBasis n) (linearIndependent_stdBasis n)
        finrank_euclideanSpace_fin hb).points m =
        Fin.cases (0 : EuclideanSpace ℝ (Fin n)) (fun r ↦ x r • stdBasis n r) m :=
    Fin.cases rfl fun r ↦ by simp [x, hyperangleRayPoint_def]
  simp_rw [hpt, vsub_eq_sub]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
  all_goals simp only [Fin.cases_zero, Fin.cases_succ, sub_self, inner_zero_left, inner_zero_right,
    sub_zero, zero_sub, inner_neg_left, inner_neg_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hinner_std]
  all_goals simp_all

/-- Equidistance characterization of stationary hyperplanes for `ProperCone.nonnegOrthant (Fin n)`
when `2 ≤ n`. -/
theorem isStationaryHyperplane_nonnegOrthant_iff_forall_dist_pointA'_eq {n : ℕ} (hn : 2 ≤ n)
    {b A : EuclideanSpace ℝ (Fin n)}
    (hb : b ∈ (hyperangleCone (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin).strictDualCone)
    (hA : A ∈ Convex.coneHyperplane b) :
    IsStationaryHyperplane (ProperCone.nonnegOrthant (Fin n)) A b ↔
      ∃ r : ℝ, ∀ i : Fin n,
        dist (pointA' n A) (hyperangleRayPoint (stdBasis n) b i) = r := by
  rw [← hyperangleCone_stdBasis_eq n]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact (remark_finrank_two_iff (stdBasis 2) (linearIndependent_stdBasis 2)
      finrank_euclideanSpace_fin hb hA).1
  · exact (remark_isOrthocentric_cap hgt (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin hb hA
      (isOrthocentric_hyperangleCapSimplex_stdBasis (by omega : 1 ≤ n) hb)).2.2

private lemma forall_dist_pointA'_eq_iff_exists_sq_sub_eq {n : ℕ} (hn : 2 ≤ n)
    {b A : EuclideanSpace ℝ (Fin n)}
    (hb : b ∈ (hyperangleCone (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin).strictDualCone) :
    (∃ r : ℝ, ∀ i : Fin n,
        dist (pointA' n A) (hyperangleRayPoint (stdBasis n) b i) = r) ↔
      ∃ l : ℝ, ∀ i : Fin n,
        (b.ofLp i)⁻¹ ^ 2 - ((n : ℝ) - 1) * (b.ofLp i)⁻¹ * A.ofLp i = l := by
  have hdist_sq : ∀ i : Fin n,
      dist (pointA' n A) (hyperangleRayPoint (stdBasis n) b i) ^ 2 =
        ‖pointA' n A‖ ^ 2 +
          ((b.ofLp i)⁻¹ ^ 2 - ((n : ℝ) - 1) * (b.ofLp i)⁻¹ * A.ofLp i) := by
    intro i
    have hbi : 0 < b.ofLp i := by
      simpa [inner_stdBasis_right] using (mem_strictDualCone_hyperangleCone_iff _ _ _).mp hb i
    simp only [hyperangleRayPoint_def, pointA'_def, dist_eq_norm, norm_sub_sq_real,
      inner_stdBasis_right, real_inner_smul_right, real_inner_smul_left]
    rw [norm_smul (b.ofLp i)⁻¹, Real.norm_of_nonneg (inv_nonneg.mpr hbi.le),
      (orthonormal_stdBasis n).norm_eq_one i, mul_one]; ring
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r ^ 2 - ‖pointA' n A‖ ^ 2, fun i ↦ ?_⟩, fun ⟨l, hl⟩ ↦ ?_⟩
  · have := congrArg (· ^ 2) (hr i); rw [hdist_sq i] at this; linarith
  · let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨dist (pointA' n A) (hyperangleRayPoint (stdBasis n) b i₀), fun i ↦ ?_⟩
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (dist_nonneg (x := pointA' n A)
      (y := hyperangleRayPoint (stdBasis n) b i₀)), hdist_sq i, hdist_sq i₀, hl i, hl i₀]

/-- `orthantStationaryNormal n A` defines a stationary hyperplane for `A` in
`ProperCone.nonnegOrthant (Fin n)`. -/
theorem isStationaryHyperplane_orthantStationaryNormal {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    IsStationaryHyperplane (ProperCone.nonnegOrthant (Fin n)) A (orthantStationaryNormal n A) := by
  have hb_hyp := orthantStationaryNormal_mem_hyperangleStrictDualCone hn hA
  have hA_hyp := (orthantStationaryNormal_mem_admissibleVectors hn hA).2
  rw [isStationaryHyperplane_nonnegOrthant_iff_forall_dist_pointA'_eq hn hb_hyp hA_hyp,
    forall_dist_pointA'_eq_iff_exists_sq_sub_eq hn hb_hyp]
  exact ⟨orthantLambda n A, fun i ↦ by
    simp only [orthantStationaryNormal_apply, inv_inv]; exact orthantIntercept_sq_sub hn hA i⟩

/-- Uniqueness of the stationary hyperplane for `A ∈ interior (ProperCone.nonnegOrthant (Fin n))`:
any stationary vector `b` equals `orthantStationaryNormal n A`. -/
theorem eq_orthantStationaryNormal_of_isStationaryHyperplane {n : ℕ} (hn : 2 ≤ n)
    {A b : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsStationaryHyperplane (ProperCone.nonnegOrthant (Fin n)) A b) :
    b = orthantStationaryNormal n A := by
  have hb_dual : b ∈ (hyperangleCone (stdBasis n) (linearIndependent_stdBasis n)
      finrank_euclideanSpace_fin).strictDualCone := by
    rw [hyperangleCone_stdBasis_eq n]; exact hb.1
  have hb_pos : ∀ i : Fin n, 0 < b.ofLp i := fun i ↦ by
    simpa [inner_stdBasis_right] using
      (mem_strictDualCone_hyperangleCone_iff (stdBasis n) (linearIndependent_stdBasis n)
        finrank_euclideanSpace_fin).mp hb_dual i
  obtain ⟨l, hl⟩ := ((forall_dist_pointA'_eq_iff_exists_sq_sub_eq hn hb_dual).mp
    ((isStationaryHyperplane_nonnegOrthant_iff_forall_dist_pointA'_eq hn hb_dual hb.2.1).mp hb))
  have hsum_hyp : ∑ i : Fin n, A.ofLp i / (b.ofLp i)⁻¹ = 1 := by
    have h1 : ⟪b, A⟫ = 1 := Convex.mem_coneHyperplane.mp hb.2.1
    rw [PiLp.inner_apply] at h1
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv]).trans h1
  have hl_sum : l * ∑ i : Fin n, (b.ofLp i) ^ 2 = 1 := by
    have hs : ∑ i : Fin n, (1 - ((n : ℝ) - 1) * (A.ofLp i / (b.ofLp i)⁻¹)) =
        l * ∑ i : Fin n, (b.ofLp i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hl i]; field_simp [(hb_pos i).ne']
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, hsum_hyp, mul_one] at hs
    linarith
  have hl_pos : 0 < l := pos_of_mul_pos_left (by rw [hl_sum]; exact zero_lt_one)
    (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hb_pos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).le
  have hx_formula : ∀ i : Fin n,
      (b.ofLp i)⁻¹ = orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + l) := fun i ↦ by
    have hbi := orthantHalfParam_pos hn hA i
    have hsq : ((b.ofLp i)⁻¹ - orthantHalfParam n A i) ^ 2 =
        (√(orthantHalfParam n A i ^ 2 + l)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), ← hl i, orthantHalfParam_def]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · linarith
    · have hsqrt_gt : orthantHalfParam n A i < √(orthantHalfParam n A i ^ 2 + l) := by
        nth_rw 1 [← Real.sqrt_sq hbi.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      exact False.elim (lt_asymm (inv_pos.mpr (hb_pos i)) (by linarith))
  have hroot_l : orthantRootFn n A l = 0 := by
    rw [orthantRootFn_def, sub_eq_zero]; simp_rw [← hx_formula]
    have h1 : ∑ i : Fin n, orthantHalfParam n A i / (b.ofLp i)⁻¹ =
        (((n : ℝ) - 1) / 2) * ∑ i : Fin n, A.ofLp i / (b.ofLp i)⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [orthantHalfParam_def]; ring
    rw [h1, hsum_hyp, mul_one]
  have hl_eq : orthantLambda n A = l := orthantLambda_eq_of_pos hn hA hl_pos hroot_l
  apply WithLp.ofLp_injective 2; ext i
  rw [orthantStationaryNormal_apply, ← inv_inv (b.ofLp i), hx_formula i, ← hl_eq]; rfl

/-- Ray intersection points for `orthantStationaryNormal n A`:
`hyperangleRayPoint (stdBasis n) (orthantStationaryNormal n A) i` equals
`orthantIntercept n A i • stdBasis n i`. -/
theorem hyperangleRayPoint_stdBasis_orthantStationaryNormal (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hyperangleRayPoint (stdBasis n) (orthantStationaryNormal n A) i =
      orthantIntercept n A i • stdBasis n i := by
  rw [hyperangleRayPoint_def, inner_stdBasis_right, orthantStationaryNormal_apply, inv_inv]

/-- Squared norm of `orthantStationaryNormal n A`:
`‖orthantStationaryNormal n A‖ ^ 2 = (orthantLambda n A)⁻¹`. -/
theorem norm_orthantStationaryNormal_sq {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖orthantStationaryNormal n A‖ ^ 2 = (orthantLambda n A)⁻¹ := by
  have hnorm_sq : ‖orthantStationaryNormal n A‖ ^ 2 =
      ∑ i : Fin n, (orthantIntercept n A i)⁻¹ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, RCLike.conj_to_real, orthantStationaryNormal_apply, sq]
  have hmul := orthantLambda_mul_sum_inv_sq_eq_one hn hA
  rw [← hnorm_sq] at hmul; exact eq_inv_of_mul_eq_one_right hmul

/-- Exact cross-section volume formula at `orthantStationaryNormal n A`:
$$V_K(b_0) = \frac{\prod_{i = 0}^{n - 1} c_i}{(n - 1)!\sqrt{\lambda_A}}.$$ -/
theorem coneSectionVolume_orthantStationaryNormal {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    Convex.coneSectionVolume (ProperCone.nonnegOrthant (Fin n)) (orthantStationaryNormal n A) =
      (∏ i : Fin n, orthantIntercept n A i) /
        (((n - 1).factorial : ℝ) * √(orthantLambda n A)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let K := ProperCone.nonnegOrthant (Fin n); let b₀ := orthantStationaryNormal n A
  have hb₀_hyp := orthantStationaryNormal_mem_hyperangleStrictDualCone hn hA
  have hb₀_K : b₀ ∈ K.strictDualCone := orthantStationaryNormal_mem_strictDualCone hn hA
  have hint : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    (ProperCone.isRegular_nonnegOrthant (Fin n)).isSolid.interior_nonempty
  let cap := hyperangleCapSimplex (stdBasis n) (linearIndependent_stdBasis n)
    finrank_euclideanSpace_fin hb₀_hyp
  have hcap_vol : cap.volume = (∏ i : Fin n, orthantIntercept n A i) / (n.factorial : ℝ) := by
    refine volume_orthogonalCornerSimplex cap (stdBasis n) (orthonormal_stdBasis n)
      (orthantIntercept n A) (orthantIntercept_pos hn hA) fun i ↦ ?_
    rw [hyperangleCapSimplex_points_succ, hyperangleCapSimplex_points_zero, vsub_eq_sub, sub_zero,
      hyperangleRayPoint_stdBasis_orthantStationaryNormal]
  have htrunc_vol : volume.real (Convex.coneTruncated K b₀) = cap.volume := by
    rw [← closedInterior_hyperangleCapSimplex_stdBasis hb₀_hyp]
    exact (cap.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin).symm
  have hl_pos := orthantLambda_pos hn hA
  have hnorm_b₀ : ‖b₀‖ = (√(orthantLambda n A))⁻¹ := by
    rw [← Real.sqrt_sq (norm_nonneg b₀), norm_orthantStationaryNormal_sq hn hA, Real.sqrt_inv]
  have hsec := Convex.coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb₀_K
  rw [finrank_euclideanSpace_fin, hnorm_b₀, htrunc_vol, hcap_vol] at hsec
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [hsec, hfac]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hsq0 : √(orthantLambda n A) ≠ 0 := (Real.sqrt_pos.mpr hl_pos).ne'
  field_simp [hn0, hfac0, hsq0]

/-- **Existence, uniqueness, global optimality, ray intercepts, normal norm, and cross-section
volume** for the stationary hyperplane of `A ∈ interior (ProperCone.nonnegOrthant (Fin n))`
when `2 ≤ n`. -/
theorem nonnegOrthant_existsUnique_stationaryHyperplane {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    let K := ProperCone.nonnegOrthant (Fin n)
    let b₀ := orthantStationaryNormal n A
    IsStationaryHyperplane K A b₀ ∧
      (∀ b : EuclideanSpace ℝ (Fin n), IsStationaryHyperplane K A b → b = b₀) ∧
      b₀ ∈ admissibleVectors K A ∧
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ ∧
      (∀ b ∈ admissibleVectors K A,
        IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b → b = b₀) ∧
      (∀ i : Fin n, hyperangleRayPoint (stdBasis n) b₀ i =
        orthantIntercept n A i • stdBasis n i) ∧
      ‖b₀‖ ^ 2 = (orthantLambda n A)⁻¹ ∧
      Convex.coneSectionVolume K b₀ =
        (∏ i : Fin n, orthantIntercept n A i) /
          (((n - 1).factorial : ℝ) * √(orthantLambda n A)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let K := ProperCone.nonnegOrthant (Fin n); let b₀ := orthantStationaryNormal n A
  have huniq : ∀ b : EuclideanSpace ℝ (Fin n), IsStationaryHyperplane K A b → b = b₀ :=
    fun b hb ↦ eq_orthantStationaryNormal_of_isStationaryHyperplane hn hA hb
  have hsal : (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin n))).Salient :=
    ProperCone.isSalient_iff_salient_toConvexCone.mp
      (ProperCone.isRegular_nonnegOrthant (Fin n)).isSalient
  have hint : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    (ProperCone.isRegular_nonnegOrthant (Fin n)).isSolid.interior_nonempty
  obtain ⟨_, b₁, hb₁_adm, hb₁_min⟩ := exists_isMinOn_coneSectionVolume_admissible
    (by simpa [finrank_euclideanSpace_fin] using hn) hsal hint hA
  have hb₁_eq : b₁ = b₀ := huniq b₁
    (isStationaryHyperplane_of_isMinOn_admissible hint hb₁_adm hb₁_min)
  exact ⟨isStationaryHyperplane_orthantStationaryNormal hn hA, huniq,
    orthantStationaryNormal_mem_admissibleVectors hn hA,
    (by change IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀; rwa [← hb₁_eq]),
    fun b hb_adm hb_min ↦ huniq b (isStationaryHyperplane_of_isMinOn_admissible hint hb_adm hb_min),
    hyperangleRayPoint_stdBasis_orthantStationaryNormal n A,
    norm_orthantStationaryNormal_sq hn hA, coneSectionVolume_orthantStationaryNormal hn hA⟩

end StationaryNonnegOrthant

/-! ### Circumcenter identity, sharp equivalence, and dimension-4 counterexample -/

section CircumcenterErratum

/-- For `2 ≤ n` and uniform interior point `∀ i, A.ofLp i = a`, the stationary parameter is
`λ_A = n * a ^ 2` and every intercept is `n * a`. -/
theorem orthantLambda_of_all_eq {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    {a : ℝ} (ha_eq : ∀ i : Fin n, A.ofLp i = a) :
    orthantLambda n A = (n : ℝ) * a ^ 2 ∧
      ∀ i : Fin n, orthantIntercept n A i = (n : ℝ) * a := by
  have ha_pos : 0 < a := by
    have h0 := ProperCone.mem_interior_nonnegOrthant_iff.mp hA ⟨0, by omega⟩
    rwa [ha_eq ⟨0, by omega⟩] at h0
  let l : ℝ := (n : ℝ) * a ^ 2
  have hl_pos : 0 < l := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hci : ∀ i : Fin n,
      orthantHalfParam n A i + √(orthantHalfParam n A i ^ 2 + l) = (n : ℝ) * a := fun i ↦ by
    have hbi : orthantHalfParam n A i = ((n : ℝ) - 1) / 2 * a := by
      rw [orthantHalfParam_def, ha_eq i]
    have hsq : orthantHalfParam n A i ^ 2 + l = (((n : ℝ) + 1) / 2 * a) ^ 2 := by
      rw [hbi]; dsimp only [l]; ring
    rw [hsq, Real.sqrt_sq (by positivity), hbi]; ring
  have hroot : orthantRootFn n A l = 0 := by
    rw [orthantRootFn_def, sub_eq_zero]; simp_rw [hci]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ i : Fin n, orthantHalfParam n A i / ((n : ℝ) * a) =
        ((n : ℝ) - 1) / (2 * (n : ℝ)) := fun i ↦ by
      rw [orthantHalfParam_def, ha_eq i]; field_simp [hn0, ha_pos.ne']
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hl_eq : orthantLambda n A = l := orthantLambda_eq_of_pos hn hA hl_pos hroot
  exact ⟨hl_eq, fun i ↦ by rw [orthantIntercept_def, hl_eq]; exact hci i⟩

/-- For any `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`, the stationary
section simplex circumcenter $C$ satisfies
$$A - C = \frac{n - 3}{2} (H - A)$$
where $H = \mathrm{orthProjOriginHyperplane}\; b_0$. -/
theorem sub_circumcenter_nonnegOrthant_eq {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    let b₀ := orthantStationaryNormal n A
    let hb₀ := orthantStationaryNormal_mem_hyperangleStrictDualCone hn hA
    A - (hyperangleSectionSimplex (by omega : 1 ≤ n) (stdBasis n) (linearIndependent_stdBasis n)
        finrank_euclideanSpace_fin hb₀).circumcenter =
      (((n : ℝ) - 3) / 2) • (Convex.orthProjOriginHyperplane b₀ - A) := by
  dsimp only; let b₀ := orthantStationaryNormal n A
  let hb₀ := orthantStationaryNormal_mem_hyperangleStrictDualCone hn hA
  have hstat := isStationaryHyperplane_orthantStationaryNormal hn hA; have hA_hyp := hstat.2.1
  have hA'' : pointA'' n b₀ A = (hyperangleSectionSimplex (by omega : 1 ≤ n) (stdBasis n)
      (linearIndependent_stdBasis n) finrank_euclideanSpace_fin hb₀).circumcenter :=
    (pointA''_eq_circumcenter_iff_forall_dist_pointA'_eq (by omega : 1 ≤ n) (stdBasis n)
      (linearIndependent_stdBasis n) finrank_euclideanSpace_fin hb₀ A).mpr
      ((isStationaryHyperplane_nonnegOrthant_iff_forall_dist_pointA'_eq hn hb₀ hA_hyp).mp hstat)
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    have hmem : ⟪b₀, A⟫ = 1 := Convex.mem_coneHyperplane.mp hA_hyp
    rw [h0, inner_zero_left] at hmem; norm_num at hmem
  rw [← hA'']; exact sub_pointA''_eq_orth_smul_sub n hb₀_ne hA_hyp

/-- For `2 ≤ n` and `A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`, the orthogonal
projection `H = Convex.orthProjOriginHyperplane (orthantStationaryNormal n A)` coincides with `A`
if and only if all coordinates of `A` are equal. -/
theorem orthProjOriginHyperplane_orthantStationaryNormal_eq_iff {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    Convex.orthProjOriginHyperplane (orthantStationaryNormal n A) = A ↔
      ∀ i j : Fin n, A.ofLp i = A.ofLp j := by
  let b₀ := orthantStationaryNormal n A
  have hH_coord : ∀ i : Fin n, (Convex.orthProjOriginHyperplane b₀).ofLp i =
      orthantLambda n A / orthantIntercept n A i := fun i ↦ by
    rw [Convex.orthProjOriginHyperplane_def, norm_orthantStationaryNormal_sq hn hA, inv_inv]
    simp [b₀, div_eq_mul_inv]
  refine ⟨fun hHA i j ↦ ?_, fun hconst ↦ ?_⟩
  · have hci_sq : ∀ k : Fin n, orthantIntercept n A k ^ 2 = (n : ℝ) * orthantLambda n A := by
      intro k
      have hk_eq : orthantLambda n A / orthantIntercept n A k = A.ofLp k := by
        rw [← hH_coord k, hHA]
      have hsub := orthantIntercept_sq_sub hn hA k
      have hkc : orthantIntercept n A k * A.ofLp k = orthantLambda n A := by
        rw [← hk_eq]; field_simp [(orthantIntercept_pos hn hA k).ne']
      rw [mul_assoc, hkc] at hsub; linarith
    have hci_eq : orthantIntercept n A i = orthantIntercept n A j := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hci_sq i).trans (hci_sq j).symm) with h | h
      · exact h
      · linarith [orthantIntercept_pos hn hA i, orthantIntercept_pos hn hA j]
    have h1 : A.ofLp i = orthantLambda n A / orthantIntercept n A i := by rw [← hH_coord i, hHA]
    have h2 : A.ofLp j = orthantLambda n A / orthantIntercept n A j := by rw [← hH_coord j, hHA]
    rw [h1, h2, hci_eq]
  · let i₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨hl, hc⟩ := orthantLambda_of_all_eq hn hA (a := A.ofLp i₀) fun i ↦ hconst i i₀
    apply WithLp.ofLp_injective 2; ext i; rw [hH_coord i, hl, hc i]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]; rw [hconst i i₀]

/-- **Sharp characterization of `C = A`**: for `2 ≤ n` and
`A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`, the circumcenter of the stationary
section simplex coincides with `A` if and only if `n = 3` or all coordinates of `A` are equal. -/
theorem circumcenter_nonnegOrthant_eq_iff {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    let hb₀ := orthantStationaryNormal_mem_hyperangleStrictDualCone hn hA
    (hyperangleSectionSimplex (by omega : 1 ≤ n) (stdBasis n) (linearIndependent_stdBasis n)
        finrank_euclideanSpace_fin hb₀).circumcenter = A ↔
      n = 3 ∨ ∀ i j : Fin n, A.ofLp i = A.ofLp j := by
  dsimp only; let hb₀ := orthantStationaryNormal_mem_hyperangleStrictDualCone hn hA
  let C := (hyperangleSectionSimplex (by omega : 1 ≤ n) (stdBasis n)
    (linearIndependent_stdBasis n) finrank_euclideanSpace_fin hb₀).circumcenter
  have hiff : C = A ↔ A - C = 0 := by rw [eq_comm, sub_eq_zero]
  dsimp only [C] at hiff
  rw [hiff, sub_circumcenter_nonnegOrthant_eq hn hA, smul_eq_zero, sub_eq_zero,
    orthProjOriginHyperplane_orthantStationaryNormal_eq_iff hn hA]
  have hn3 : (((n : ℝ) - 3) / 2 = 0) ↔ n = 3 :=
    ⟨fun h ↦ by exact_mod_cast (by linarith : (n : ℝ) = 3), by rintro rfl; norm_num⟩
  rw [hn3]

/-- In dimension `n = 3`, the circumcenter of the stationary section simplex always coincides with
`A` for every `A ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set _)`. -/
theorem circumcenter_eq_of_finrank_three {A : EuclideanSpace ℝ (Fin 3)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3)))) :
    (hyperangleSectionSimplex (by omega : 1 ≤ 3) (stdBasis 3) (linearIndependent_stdBasis 3)
      finrank_euclideanSpace_fin
      (orthantStationaryNormal_mem_hyperangleStrictDualCone (by omega : 2 ≤ 3) hA)).circumcenter =
      A := (circumcenter_nonnegOrthant_eq_iff (by omega : 2 ≤ 3) hA).mpr (Or.inl rfl)

/-- **Dimension-4 counterexample to the circumcenter remark**: on
`A = (1, 1, 1, 1) ∈ interior (ProperCone.nonnegOrthant (Fin 4))`, one has `orthantLambda 4 A = 4`,
`orthantIntercept 4 A i = 4` for all `i`, and the circumcenter `C` of the stationary section
simplex equals `A` even though `4 ≠ 3`, refuting `∀ A' ∈ interior K, C = A' ↔ 4 = 3`. -/
theorem erratum_circumcenter_eq_dim_four :
    let K := ProperCone.nonnegOrthant (Fin 4)
    let A : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    ∃ hA : A ∈ interior (K : Set (EuclideanSpace ℝ (Fin 4))),
      orthantLambda 4 A = 4 ∧
      (∀ i : Fin 4, orthantIntercept 4 A i = 4) ∧
      (hyperangleSectionSimplex (by omega : 1 ≤ 4) (stdBasis 4)
        (linearIndependent_stdBasis 4) finrank_euclideanSpace_fin
        (orthantStationaryNormal_mem_hyperangleStrictDualCone (by omega : 2 ≤ 4) hA)).circumcenter =
        A ∧
      ¬ (∀ (A' : EuclideanSpace ℝ (Fin 4))
          (hA' : A' ∈ interior (K : Set (EuclideanSpace ℝ (Fin 4)))),
        (hyperangleSectionSimplex (by omega : 1 ≤ 4) (stdBasis 4)
          (linearIndependent_stdBasis 4) finrank_euclideanSpace_fin
          (orthantStationaryNormal_mem_hyperangleStrictDualCone
            (by omega : 2 ≤ 4) hA')).circumcenter = A' ↔ (4 : ℕ) = 3) := by
  let K := ProperCone.nonnegOrthant (Fin 4)
  let A : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  have hA : A ∈ interior (K : Set (EuclideanSpace ℝ (Fin 4))) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num [A]
  have hall1 : ∀ i : Fin 4, A.ofLp i = 1 := fun i ↦ by fin_cases i <;> simp [A]
  obtain ⟨hl, hc⟩ := orthantLambda_of_all_eq (by omega : 2 ≤ 4) hA hall1
  have hl4 : orthantLambda 4 A = 4 := by norm_num at hl; exact hl
  have hc4 : ∀ i : Fin 4, orthantIntercept 4 A i = 4 := fun i ↦ by
    have := hc i; norm_num at this; exact this
  have hC : (hyperangleSectionSimplex (by omega : 1 ≤ 4) (stdBasis 4)
      (linearIndependent_stdBasis 4) finrank_euclideanSpace_fin
      (orthantStationaryNormal_mem_hyperangleStrictDualCone (by omega : 2 ≤ 4) hA)).circumcenter =
      A := (circumcenter_nonnegOrthant_eq_iff (by omega : 2 ≤ 4) hA).mpr
    (Or.inr fun i j ↦ by rw [hall1 i, hall1 j])
  exact ⟨hA, hl4, hc4, hC, fun hfalse ↦ by have := (hfalse A hA).mp hC; omega⟩

end CircumcenterErratum

/-! ### Two-dimensional quadrant minimum cut (Corollary 7) -/

section PlanarMinimumCut

private lemma rpow_one_third_props {a : ℝ} (ha : 0 < a) :
    (a ^ (1 / 3 : ℝ)) ^ 3 = a ∧ a ^ (2 / 3 : ℝ) = (a ^ (1 / 3 : ℝ)) ^ 2 := by
  refine ⟨?_, ?_⟩ <;> [skip; skip]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num

private lemma finTwo_rpow_setup {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < A.ofLp 0 ∧ 0 < A.ofLp 1 ∧ 0 < A.ofLp 0 ^ (1 / 3 : ℝ) ∧ 0 < A.ofLp 1 ^ (1 / 3 : ℝ) ∧
      (A.ofLp 0 ^ (1 / 3 : ℝ)) ^ 3 = A.ofLp 0 ∧ (A.ofLp 1 ^ (1 / 3 : ℝ)) ^ 3 = A.ofLp 1 ∧
      A.ofLp 0 ^ (2 / 3 : ℝ) = (A.ofLp 0 ^ (1 / 3 : ℝ)) ^ 2 ∧
      A.ofLp 1 ^ (2 / 3 : ℝ) = (A.ofLp 1 ^ (1 / 3 : ℝ)) ^ 2 := by
  have ha₀ : 0 < A.ofLp 0 := ProperCone.mem_interior_nonnegOrthant_iff.mp hA 0
  have ha₁ : 0 < A.ofLp 1 := ProperCone.mem_interior_nonnegOrthant_iff.mp hA 1
  exact ⟨ha₀, ha₁, Real.rpow_pos_of_pos ha₀ _, Real.rpow_pos_of_pos ha₁ _,
    (rpow_one_third_props ha₀).1, (rpow_one_third_props ha₁).1,
    (rpow_one_third_props ha₀).2, (rpow_one_third_props ha₁).2⟩

/-- Explicit formula for `orthantLambda 2 A` in dimension `n = 2` for
`A = (a₀, a₁) ∈ interior (ProperCone.nonnegOrthant (Fin 2))`. -/
theorem orthantLambda_finTwo {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) :
    orthantLambda 2 A =
      (A.ofLp 0 * A.ofLp 1) ^ (2 / 3 : ℝ) *
        (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ)) := by
  obtain ⟨ha₀, ha₁, hu_pos, hv_pos, hu3, hv3, hu2, hv2⟩ := finTwo_rpow_setup hA
  set u := A.ofLp 0 ^ (1 / 3 : ℝ); set v := A.ofLp 1 ^ (1 / 3 : ℝ)
  let l : ℝ := (A.ofLp 0 * A.ofLp 1) ^ (2 / 3 : ℝ) *
    (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ))
  have hl_uv : l = u ^ 2 * v ^ 2 * (u ^ 2 + v ^ 2) := by
    dsimp only [l]; rw [Real.mul_rpow ha₀.le ha₁.le, hu2, hv2]
  have hb0 : orthantHalfParam 2 A 0 = u ^ 3 / 2 := by rw [orthantHalfParam_def, hu3]; ring
  have hb1 : orthantHalfParam 2 A 1 = v ^ 3 / 2 := by rw [orthantHalfParam_def, hv3]; ring
  have hrt0 : √(orthantHalfParam 2 A 0 ^ 2 + l) = u * (u ^ 2 / 2 + v ^ 2) := by
    rw [show orthantHalfParam 2 A 0 ^ 2 + l = (u * (u ^ 2 / 2 + v ^ 2)) ^ 2 by
      rw [hb0, hl_uv]; ring, Real.sqrt_sq (by positivity)]
  have hrt1 : √(orthantHalfParam 2 A 1 ^ 2 + l) = v * (v ^ 2 / 2 + u ^ 2) := by
    rw [show orthantHalfParam 2 A 1 ^ 2 + l = (v * (v ^ 2 / 2 + u ^ 2)) ^ 2 by
      rw [hb1, hl_uv]; ring, Real.sqrt_sq (by positivity)]
  have hroot : orthantRootFn 2 A l = 0 := by
    rw [orthantRootFn_def, Fin.sum_univ_two, hrt0, hrt1, hb0, hb1]
    have h2sum : u ^ 2 + v ^ 2 ≠ 0 := (by positivity : 0 < u ^ 2 + v ^ 2).ne'
    have h0 : u ^ 3 / 2 / (u ^ 3 / 2 + u * (u ^ 2 / 2 + v ^ 2)) =
        u ^ 2 / (2 * (u ^ 2 + v ^ 2)) := by
      rw [show u ^ 3 / 2 + u * (u ^ 2 / 2 + v ^ 2) = u * (u ^ 2 + v ^ 2) by ring]
      field_simp [hu_pos.ne', h2sum]
    have h1 : v ^ 3 / 2 / (v ^ 3 / 2 + v * (v ^ 2 / 2 + u ^ 2)) =
        v ^ 2 / (2 * (u ^ 2 + v ^ 2)) := by
      rw [show v ^ 3 / 2 + v * (v ^ 2 / 2 + u ^ 2) = v * (u ^ 2 + v ^ 2) by ring]
      field_simp [hv_pos.ne', h2sum]
    rw [h0, h1, Nat.cast_ofNat]
    have hsum : u ^ 2 / (2 * (u ^ 2 + v ^ 2)) + v ^ 2 / (2 * (u ^ 2 + v ^ 2)) = 1 / 2 := by
      field_simp [h2sum]
    linarith
  exact orthantLambda_eq_of_pos (le_refl 2) hA (by positivity) hroot

/-- Explicit formula for `orthantIntercept 2 A 0` in dimension `n = 2`. -/
theorem orthantIntercept_finTwo_zero {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) :
    orthantIntercept 2 A 0 = A.ofLp 0 + A.ofLp 0 ^ (1 / 3 : ℝ) * A.ofLp 1 ^ (2 / 3 : ℝ) := by
  obtain ⟨ha₀, ha₁, _, _, hu3, _, hu2, hv2⟩ := finTwo_rpow_setup hA
  set u := A.ofLp 0 ^ (1 / 3 : ℝ); set v := A.ofLp 1 ^ (1 / 3 : ℝ)
  have hsq : orthantHalfParam 2 A 0 ^ 2 + orthantLambda 2 A = (u * (u ^ 2 / 2 + v ^ 2)) ^ 2 := by
    rw [orthantLambda_finTwo hA, orthantHalfParam_def, Real.mul_rpow ha₀.le ha₁.le,
      hu2, hv2, ← hu3]; ring
  rw [orthantIntercept_def, hsq, Real.sqrt_sq (by positivity), orthantHalfParam_def,
    hv2, ← hu3]; ring

/-- Explicit formula for `orthantIntercept 2 A 1` in dimension `n = 2`. -/
theorem orthantIntercept_finTwo_one {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) :
    orthantIntercept 2 A 1 = A.ofLp 1 + A.ofLp 1 ^ (1 / 3 : ℝ) * A.ofLp 0 ^ (2 / 3 : ℝ) := by
  obtain ⟨ha₀, ha₁, _, _, _, hv3, hu2, hv2⟩ := finTwo_rpow_setup hA
  set u := A.ofLp 0 ^ (1 / 3 : ℝ); set v := A.ofLp 1 ^ (1 / 3 : ℝ)
  have hsq : orthantHalfParam 2 A 1 ^ 2 + orthantLambda 2 A = (v * (v ^ 2 / 2 + u ^ 2)) ^ 2 := by
    rw [orthantLambda_finTwo hA, orthantHalfParam_def, Real.mul_rpow ha₀.le ha₁.le,
      hu2, hv2, ← hv3]; ring
  rw [orthantIntercept_def, hsq, Real.sqrt_sq (by positivity), orthantHalfParam_def,
    hu2, ← hv3]; ring

/-- Exact minimal section length in dimension `n = 2`:
`Convex.coneSectionVolume (ProperCone.nonnegOrthant (Fin 2)) (orthantStationaryNormal 2 A)` equals
`(A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)`. -/
theorem coneSectionVolume_orthantStationaryNormal_finTwo {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) :
    Convex.coneSectionVolume (ProperCone.nonnegOrthant (Fin 2)) (orthantStationaryNormal 2 A) =
      (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  obtain ⟨ha₀, ha₁, hu_pos, hv_pos, hu3, hv3, hu2, hv2⟩ := finTwo_rpow_setup hA
  set u := A.ofLp 0 ^ (1 / 3 : ℝ); set v := A.ofLp 1 ^ (1 / 3 : ℝ)
  rw [coneSectionVolume_orthantStationaryNormal (le_refl 2) hA, Fin.prod_univ_two,
    orthantIntercept_finTwo_zero hA, orthantIntercept_finTwo_one hA, orthantLambda_finTwo hA]
  have hnum : (A.ofLp 0 + A.ofLp 0 ^ (1 / 3 : ℝ) * A.ofLp 1 ^ (2 / 3 : ℝ)) *
      (A.ofLp 1 + A.ofLp 1 ^ (1 / 3 : ℝ) * A.ofLp 0 ^ (2 / 3 : ℝ)) =
      u * v * (u ^ 2 + v ^ 2) ^ 2 := by
    change (A.ofLp 0 + u * A.ofLp 1 ^ (2 / 3 : ℝ)) *
      (A.ofLp 1 + v * A.ofLp 0 ^ (2 / 3 : ℝ)) = _
    rw [hu2, hv2, ← hu3, ← hv3]; ring
  have hden : √((A.ofLp 0 * A.ofLp 1) ^ (2 / 3 : ℝ) *
      (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ))) = u * v * √(u ^ 2 + v ^ 2) := by
    rw [show (A.ofLp 0 * A.ofLp 1) ^ (2 / 3 : ℝ) *
        (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ)) =
        (u * v) ^ 2 * (u ^ 2 + v ^ 2) by rw [Real.mul_rpow ha₀.le ha₁.le, hu2, hv2]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hrhs : (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      (u ^ 2 + v ^ 2) * √(u ^ 2 + v ^ 2) := by
    rw [hu2, hv2, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hnum, hden, hrhs]; simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul]
  have hsq_pos : 0 < √(u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have huv0 : u * v ≠ 0 := mul_ne_zero hu_pos.ne' hv_pos.ne'
  calc (u * v * (u ^ 2 + v ^ 2) ^ 2) / (u * v * √(u ^ 2 + v ^ 2))
      = (u ^ 2 + v ^ 2) ^ 2 / √(u ^ 2 + v ^ 2) := by field_simp [huv0, hsq_pos.ne']
    _ = (u ^ 2 + v ^ 2) * √(u ^ 2 + v ^ 2) := by field_simp [hsq_pos.ne']; exact hsq2.symm

private lemma dist_le_of_segment_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q B C : E} (hsub : segment ℝ P Q ⊆ segment ℝ B C) :
    dist P Q ≤ dist B C := by
  have hP := hsub (left_mem_segment ℝ P Q); have hQ := hsub (right_mem_segment ℝ P Q)
  rw [segment_eq_image'] at hP hQ
  rcases hP with ⟨t₁, ht₁, ht₁_eq⟩; rcases hQ with ⟨t₂, ht₂, ht₂_eq⟩
  have hvec : P - Q = (t₂ - t₁) • (B - C) := by rw [← ht₁_eq, ← ht₂_eq]; module
  have habs : |t₂ - t₁| ≤ 1 := abs_le.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
  calc dist P Q = ‖P - Q‖ := dist_eq_norm P Q
    _ = |t₂ - t₁| * ‖B - C‖ := by rw [hvec, norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖B - C‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = dist B C := by rw [one_mul, dist_eq_norm]

/-- Any 1-dimensional affine line `l` in `ℝ²` passing through an interior point `A` of the
nonnegative orthant `K` and cutting a segment `segment ℝ B C` from `K` avoids `0` and equals
`Convex.coneHyperplane b` for a unique `b ∈ admissibleVectors K A`. -/
theorem affineLine_nonnegOrthant_finTwo_eq_coneHyperplane
    {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))))
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hl_dim : Module.finrank ℝ l.direction = 1) (hA_mem : A ∈ l)
    {B C : EuclideanSpace ℝ (Fin 2)}
    (hseg : (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set _) =
      segment ℝ B C) :
    ∃! b ∈ admissibleVectors (ProperCone.nonnegOrthant (Fin 2)) A,
      (l : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  have hcomp : IsCompact (segment ℝ B C) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hR0 : 0 ≤ R := (norm_nonneg B).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (left_mem_segment ℝ B C))
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ l := fun h0_mem ↦ by
    have hA0 : A ≠ 0 := fun h0 ↦ by
      have := ProperCone.mem_interior_nonnegOrthant_iff.mp hA 0; simp [h0] at this
    let t : ℝ := (R + 1) / ‖A‖
    have ht : 0 < t := div_pos (by linarith) (norm_pos_iff.mpr hA0)
    have hmem : t • A ∈ segment ℝ B C := by
      rw [← hseg]
      exact ⟨K.smul_mem (interior_subset hA) ht.le, by
        simpa [AffineMap.lineMap_apply_module] using
          AffineMap.lineMap_mem (k := ℝ) t h0_mem hA_mem⟩
    have hnorm := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le] at hnorm
    have htw : t * ‖A‖ = R + 1 := by dsimp only [t]; field_simp [(norm_pos_iff.mpr hA0).ne']
    linarith
  have horth_rank : Module.finrank ℝ l.directionᗮ = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal l.direction
    rw [hl_dim, finrank_euclideanSpace_fin] at hadd; omega
  have horth_ne : l.directionᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at horth_rank; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hspan_v : ℝ ∙ v = l.directionᗮ := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem)
    (by rw [finrank_span_singleton hv_ne, horth_rank])
  have hvA_ne : ⟪v, A⟫ ≠ 0 := fun h0 ↦ by
    have h0_dir : A -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈ l.direction := by
      rw [← Submodule.orthogonal_orthogonal l.direction, Submodule.mem_orthogonal']
      intro w hw; rw [← hspan_v, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨c, rfl⟩
      rw [vsub_eq_sub, sub_zero, real_inner_smul_right, real_inner_comm v A, h0, mul_zero]
    exact h0_not ((AffineSubspace.vsub_left_mem_direction_iff_mem hA_mem _).mp h0_dir)
  let b : EuclideanSpace ℝ (Fin 2) := (⟪v, A⟫)⁻¹ • v
  have hl_eq : (l : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b := by
    ext x
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hA_mem x,
      ← Submodule.orthogonal_orthogonal l.direction, Submodule.mem_orthogonal',
      Convex.mem_coneHyperplane]
    refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
    · have hvx : ⟪x -ᵥ A, v⟫ = 0 := h v hv_mem
      rw [vsub_eq_sub, inner_sub_left, sub_eq_zero, real_inner_comm v x, real_inner_comm v A] at hvx
      rw [real_inner_smul_left, hvx, inv_mul_cancel₀ hvA_ne]
    · rw [← hspan_v, Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩
      have hvx : ⟪v, x⟫ = ⟪v, A⟫ := by
        rw [real_inner_smul_left, inv_mul_eq_one₀ hvA_ne] at h; exact h.symm
      rw [vsub_eq_sub, real_inner_smul_right, inner_sub_left, real_inner_comm v x,
        real_inner_comm v A, hvx, sub_self, mul_zero]
  have hb_hyp : A ∈ Convex.coneHyperplane b := hl_eq ▸ hA_mem
  have hb_dual : b ∈ K.strictDualCone := by
    dsimp only [K]; rw [← hyperangleCone_stdBasis_eq 2, mem_strictDualCone_hyperangleCone_iff]
    simp_rw [inner_stdBasis_right]; by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    have ha0 : 0 < A.ofLp 0 := ProperCone.mem_interior_nonnegOrthant_iff.mp hA 0
    have ha1 : 0 < A.ofLp 1 := ProperCone.mem_interior_nonnegOrthant_iff.mp hA 1
    have hbA : b.ofLp 0 * A.ofLp 0 + b.ofLp 1 * A.ofLp 1 = 1 := by
      have h1 := Convex.mem_coneHyperplane.mp hb_hyp
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h1; simpa [mul_comm] using h1
    have hex_ray : ∃ w : EuclideanSpace ℝ (Fin 2), w ∈ K ∧ w ≠ 0 ∧ ⟪b, w⟫ = 0 := by
      fin_cases i₀
      · dsimp at hi₀; have hb1_pos : 0 < b.ofLp 1 := by nlinarith
        refine ⟨WithLp.toLp 2 ![b.ofLp 1, -b.ofLp 0],
          fun j ↦ by fin_cases j <;> dsimp <;> linarith, fun h0 ↦ ?_,
          by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring⟩
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0; dsimp at this; linarith
      · dsimp at hi₀; have hb0_pos : 0 < b.ofLp 0 := by nlinarith
        refine ⟨WithLp.toLp 2 ![-b.ofLp 1, b.ofLp 0],
          fun j ↦ by fin_cases j <;> dsimp <;> linarith, fun h0 ↦ ?_,
          by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring⟩
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h0; dsimp at this; linarith
    obtain ⟨w, hwK, hw0, hbw⟩ := hex_ray
    let t : ℝ := (R + ‖A‖ + 1) / ‖w‖
    have ht : 0 < t := div_pos (by linarith [norm_nonneg A]) (norm_pos_iff.mpr hw0)
    have hx_mem : A + t • w ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set _) := by
      refine ⟨K.add_mem (interior_subset hA) (K.smul_mem hwK ht.le), ?_⟩
      rw [hl_eq, Convex.mem_coneHyperplane, inner_add_right, real_inner_smul_right,
        Convex.mem_coneHyperplane.mp hb_hyp, hbw, mul_zero, add_zero]
    rw [hseg] at hx_mem
    have hnorm := hR hx_mem; rw [Metric.mem_closedBall, dist_zero_right] at hnorm
    have htw : ‖t • w‖ = R + ‖A‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; dsimp only [t]
      field_simp [(norm_pos_iff.mpr hw0).ne']
    have htri : ‖t • w‖ ≤ ‖A + t • w‖ + ‖A‖ := by
      simpa [show (A + t • w) - A = t • w by abel] using norm_sub_le (A + t • w) A
    linarith
  refine ⟨b, ⟨⟨hb_dual, hb_hyp⟩, hl_eq⟩, fun b' ⟨hb'_adm, hb'_eq⟩ ↦ ?_⟩
  have hb'_orth : b' ∈ l.directionᗮ := by
    rw [Submodule.mem_orthogonal']; intro u hu
    have h1 : ⟪b', u +ᵥ A⟫ = 1 :=
      Convex.mem_coneHyperplane.mp (hb'_eq ▸ AffineSubspace.vadd_mem_of_mem_direction hu hA_mem)
    have h2 : ⟪b', A⟫ = 1 := Convex.mem_coneHyperplane.mp hb'_adm.2
    rw [vadd_eq_add, inner_add_right, h2] at h1
    have hbu : ⟪u, b'⟫ = ⟪b', u⟫ := real_inner_comm b' u; linarith
  have hb_orth : b ∈ l.directionᗮ := Submodule.smul_mem _ _ hv_mem
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have := Convex.mem_coneHyperplane.mp hb_hyp; simp [h0] at this
  have hspan_b : ℝ ∙ b = l.directionᗮ := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hb_orth)
    (by rw [finrank_span_singleton hb_ne, horth_rank])
  rw [← hspan_b, Submodule.mem_span_singleton] at hb'_orth; rcases hb'_orth with ⟨c, rfl⟩
  have hc1 : c = 1 := by
    have h1 := Convex.mem_coneHyperplane.mp hb'_adm.2
    rw [real_inner_smul_left, Convex.mem_coneHyperplane.mp hb_hyp, mul_one] at h1; exact h1
  rw [hc1, one_smul]

/-- For `b ∈ admissibleVectors (ProperCone.nonnegOrthant (Fin 2)) A`, if `K ∩ H_b = segment ℝ B C`,
then `dist B C = Convex.coneSectionVolume (ProperCone.nonnegOrthant (Fin 2)) b`. -/
theorem dist_segment_eq_coneSectionVolume_nonnegOrthant_finTwo
    {b B C : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ (ProperCone.nonnegOrthant (Fin 2)).strictDualCone)
    (hseg : Convex.properConeSection (ProperCone.nonnegOrthant (Fin 2)) b = segment ℝ B C) :
    dist B C = Convex.coneSectionVolume (ProperCone.nonnegOrthant (Fin 2)) b := by
  have hb_hyp : b ∈ (hyperangleCone (stdBasis 2) (linearIndependent_stdBasis 2)
      finrank_euclideanSpace_fin).strictDualCone := by rwa [hyperangleCone_stdBasis_eq 2]
  let s := hyperangleSectionSimplex (by omega : 1 ≤ 2) (stdBasis 2)
    (linearIndependent_stdBasis 2) finrank_euclideanSpace_fin hb_hyp
  have hs_closed : s.closedInterior = segment ℝ (s.points 0) (s.points 1) := by
    rw [← s.closedSimplex_eq_closedInterior, s.closedSimplex_def, ← convexHull_pair]
    congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]
  have hs_sec :
      s.closedInterior = Convex.properConeSection (ProperCone.nonnegOrthant (Fin 2)) b := by
    rw [closedInterior_hyperangleSectionSimplex, hyperangleCone_stdBasis_eq 2]
  have hseg_eq : segment ℝ (s.points 0) (s.points 1) = segment ℝ B C := by
    rw [← hs_closed, hs_sec, hseg]
  have hdist_eq : dist B C = dist (s.points 0) (s.points 1) :=
    le_antisymm (dist_le_of_segment_subset hseg_eq.symm.subset)
      (dist_le_of_segment_subset hseg_eq.subset)
  rw [hdist_eq, ← hyperangleCone_stdBasis_eq 2,
    coneSectionVolume_eq_hyperangleSectionSimplex_volume (by omega : 1 ≤ 2) (stdBasis 2)
      (linearIndependent_stdBasis 2) finrank_euclideanSpace_fin hb_hyp,
    Affine.Simplex.volume_eq_dist s]

/-- **Minimum-length quadrant cut in $\mathbb{R}^2$**: for any interior point `A = (a₀, a₁)` of
`ProperCone.nonnegOrthant (Fin 2)`, every 1-dimensional affine line through `A` cutting a segment
`[B, C]` from the first quadrant corresponds to a unique admissible normal `b`, has
`dist B C = Convex.coneSectionVolume K b`, satisfies
`(a₀ ^ (2 / 3 : ℝ) + a₁ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ dist B C`, and attains equality if and
only if the line is `Convex.coneHyperplane (orthantStationaryNormal 2 A)`. Moreover, this
minimal segment exists (with `B₀ ≠ C₀` and `0 ∉ l₀`) and is unique. -/
theorem min_segment_nonnegOrthant_finTwo {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let L : ℝ := (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
    let b₀ := orthantStationaryNormal 2 A
    (∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (B C : EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ l.direction = 1 → A ∈ l →
      (K : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2))) =
        segment ℝ B C →
      (∃! b ∈ admissibleVectors K A, (l : Set (EuclideanSpace ℝ (Fin 2))) =
        Convex.coneHyperplane b) ∧
      (∀ b ∈ admissibleVectors K A,
        (l : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b →
        dist B C = Convex.coneSectionVolume K b) ∧
      L ≤ dist B C ∧
      (dist B C = L ↔ (l : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b₀)) ∧
    ∃ (l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (B₀ C₀ : EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ l₀.direction = 1 ∧ A ∈ l₀ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∉ l₀ ∧
      (K : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l₀ : Set (EuclideanSpace ℝ (Fin 2))) =
        segment ℝ B₀ C₀ ∧ B₀ ≠ C₀ ∧
      (l₀ : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b₀ ∧
      dist B₀ C₀ = L ∧
      ∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (B C : EuclideanSpace ℝ (Fin 2)),
        Module.finrank ℝ l.direction = 1 → A ∈ l →
        (K : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2))) =
          segment ℝ B C → dist B C = L →
        (l : Set (EuclideanSpace ℝ (Fin 2))) = (l₀ : Set (EuclideanSpace ℝ (Fin 2))) ∧
          segment ℝ B C = segment ℝ B₀ C₀ := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  let L : ℝ := (A.ofLp 0 ^ (2 / 3 : ℝ) + A.ofLp 1 ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
  let b₀ := orthantStationaryNormal 2 A
  have hprop := nonnegOrthant_existsUnique_stationaryHyperplane (le_refl 2) hA
  have hV₀ : Convex.coneSectionVolume K b₀ = L :=
    coneSectionVolume_orthantStationaryNormal_finTwo hA
  have hb₀_adm : b₀ ∈ admissibleVectors K A := hprop.2.2.1
  have hb₀_min : IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ := hprop.2.2.2.1
  have hb₀_uniq : ∀ b ∈ admissibleVectors K A,
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b → b = b₀ := hprop.2.2.2.2.1
  have hforall : ∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (B C : EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ l.direction = 1 → A ∈ l →
      (K : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2))) =
        segment ℝ B C →
      (∃! b ∈ admissibleVectors K A, (l : Set (EuclideanSpace ℝ (Fin 2))) =
        Convex.coneHyperplane b) ∧
      (∀ b ∈ admissibleVectors K A,
        (l : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b →
        dist B C = Convex.coneSectionVolume K b) ∧
      L ≤ dist B C ∧
      (dist B C = L ↔ (l : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b₀) := by
    intro l B C hl_dim hA_mem hseg
    have huniq_b := affineLine_nonnegOrthant_finTwo_eq_coneHyperplane hA hl_dim hA_mem hseg
    obtain ⟨b, ⟨hb_adm, hlb⟩, _⟩ := id huniq_b
    have hdist_eq : ∀ b' ∈ admissibleVectors K A,
        (l : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b' →
        dist B C = Convex.coneSectionVolume K b' := fun b' hb' hlb' ↦
      dist_segment_eq_coneSectionVolume_nonnegOrthant_finTwo hb'.1
        (by rw [Convex.properConeSection_def, ← hlb', hseg])
    have hdist_b : dist B C = Convex.coneSectionVolume K b := hdist_eq b hb_adm hlb
    refine ⟨huniq_b, hdist_eq, by rw [hdist_b, ← hV₀]; exact hb₀_min hb_adm, ?_⟩
    refine ⟨fun hdist ↦ ?_, fun hlb0 ↦ by rw [hdist_eq b₀ hb₀_adm hlb0, hV₀]⟩
    have hmin_b : IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b := by
      intro b' hb'; change Convex.coneSectionVolume K b ≤ Convex.coneSectionVolume K b'
      rw [← hdist_b, hdist, ← hV₀]; exact hb₀_min hb'
    rw [hlb, hb₀_uniq b hb_adm hmin_b]
  refine ⟨hforall, ?_⟩
  let l₀ := Convex.coneHyperplaneAffine b₀
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    have hmem : ⟪b₀, A⟫ = 1 := Convex.mem_coneHyperplane.mp hb₀_adm.2
    rw [h0, inner_zero_left] at hmem; norm_num at hmem
  have hl₀_coe : (l₀ : Set (EuclideanSpace ℝ (Fin 2))) = Convex.coneHyperplane b₀ :=
    Convex.coe_coneHyperplaneAffine hb₀_ne
  have hb₀_hyp : b₀ ∈ (hyperangleCone (stdBasis 2) (linearIndependent_stdBasis 2)
      finrank_euclideanSpace_fin).strictDualCone :=
    orthantStationaryNormal_mem_hyperangleStrictDualCone (le_refl 2) hA
  let s₀ := hyperangleSectionSimplex (by omega : 1 ≤ 2) (stdBasis 2)
    (linearIndependent_stdBasis 2) finrank_euclideanSpace_fin hb₀_hyp
  let B₀ := s₀.points 0; let C₀ := s₀.points 1
  have hl₀_dim : Module.finrank ℝ l₀.direction = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b₀)
    rw [finrank_span_singleton hb₀_ne, finrank_euclideanSpace_fin] at hadd
    have hdir : l₀.direction = (ℝ ∙ b₀)ᗮ := by
      dsimp only [l₀]; rw [Convex.coneHyperplaneAffine_def, AffineSubspace.direction_mk']
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hdir)]; omega
  have hA_l₀ : A ∈ l₀ := by
    change A ∈ (l₀ : Set (EuclideanSpace ℝ (Fin 2))); rw [hl₀_coe]; exact hb₀_adm.2
  have h0_l₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∉ l₀ := fun hmem ↦ by
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈ (l₀ : Set (EuclideanSpace ℝ (Fin 2))) at hmem
    rw [hl₀_coe, Convex.mem_coneHyperplane, inner_zero_right] at hmem; norm_num at hmem
  have hseg₀ : (K : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l₀ : Set (EuclideanSpace ℝ (Fin 2))) =
      segment ℝ B₀ C₀ := by
    dsimp only [K]
    rw [hl₀_coe, ← Convex.properConeSection_def, ← hyperangleCone_stdBasis_eq 2,
      ← closedInterior_hyperangleSectionSimplex (by omega : 1 ≤ 2) (stdBasis 2)
        (linearIndependent_stdBasis 2) finrank_euclideanSpace_fin hb₀_hyp,
      ← s₀.closedSimplex_eq_closedInterior, s₀.closedSimplex_def, ← convexHull_pair]
    congr 1; ext x; simp [B₀, C₀, s₀, Fin.exists_fin_two, eq_comm]
  have hdist₀ : dist B₀ C₀ = L := by
    rw [← hV₀]
    exact dist_segment_eq_coneSectionVolume_nonnegOrthant_finTwo hb₀_adm.1
      (by rw [Convex.properConeSection_def, ← hl₀_coe, hseg₀])
  have hBC₀ : B₀ ≠ C₀ := by
    have ha₀ : 0 < A.ofLp 0 := ProperCone.mem_interior_nonnegOrthant_iff.mp hA 0
    have ha₁ : 0 < A.ofLp 1 := ProperCone.mem_interior_nonnegOrthant_iff.mp hA 1
    have hL_pos : 0 < L := by positivity
    rw [← dist_ne_zero, hdist₀]; exact hL_pos.ne'
  refine ⟨l₀, B₀, C₀, hl₀_dim, hA_l₀, h0_l₀, hseg₀, hBC₀, hl₀_coe, hdist₀, ?_⟩
  intro l B C hl_dim hA_mem hseg hdistL
  have hl_eq : (l : Set (EuclideanSpace ℝ (Fin 2))) = (l₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hl₀_coe]; exact ((hforall l B C hl_dim hA_mem hseg).2.2.2).mp hdistL
  exact ⟨hl_eq, by rw [← hseg, ← hseg₀, hl_eq]⟩

end PlanarMinimumCut

end Papers.arxiv_2502_19381
