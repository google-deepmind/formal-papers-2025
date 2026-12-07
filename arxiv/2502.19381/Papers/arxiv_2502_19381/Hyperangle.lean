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

public import PaperLib.Geometry.Euclidean.OrthocentricSimplex.Basic
public import PaperLib.Geometry.Euclidean.OrthocentricSimplex.HausdorffCentroid
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2502_19381.Stationarity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometric Characterization of Stationary Hyperplanes for Hyperangles

Formalization of Section 2 of Mushkarov–Nikolov (`arXiv:2502.19381`) for hyperangles (closed
simplicial cones spanned by $n$ linearly independent extreme rays in an $n$-dimensional space $E$):

1. **Hyperangles and sections**: `hyperangleBasis`, `hyperangleCone`, `hyperangleDualVec`,
   `hyperangleSectionSimplex`.
2. **Euler-line geometry & Proposition 1**: $A'$, $A''$, Euler-line identities, Proposition 1
   ($n \ge 3$), Remark (i) ($n = 2$), Remark (ii) (orthocentric cap simplices).
3. **Barycentric coordinates & Proposition 2**: $h_i + (n-1)a_i = 1$, $S = \mathrm{int}(K)$ when
   $K^* \subseteq K$, and $\mathrm{int}(K) \subsetneq S$ under an acute ray.
4. **Duality & Proposition 3**: angle criteria ($K \subseteq K^*$,
   $K \setminus \{0\} \subseteq K^+$, $K^* \subseteq K$), trihedral law of cosines, Proposition 3.
5. **Concrete witnesses in $\mathbb{R}^3$**: orthant and acute trihedral witnesses.

## Main declarations

* `hyperangleBasis`, `hyperangleCone`, `hyperangleDualVec`, `hyperangleRayPoint`,
  `hyperangleSectionSimplex`, `hyperangleCapSimplex`, `pointA'`, `pointA''`,
  `sub_pointA''_eq_orth_smul_sub`, `centroid_sub_circumcenter_eq_smul_mongePoint_sub_circumcenter`,
  `eulerLine_stationarity_identity`, `prop_geom1`, `remark_finrank_two_iff`,
  `remark_isOrthocentric_cap`, `hyperangleSectionCoord`, `barycentric_stationarity_rel`,
  `stationaryPointSet_eq_interior_of_innerDual_le`, `exists_frontier_unique_min_of_acute_ray`,
  `innerDual_hyperangleCone_le_iff_trihedral_ordered`,
  `innerDual_hyperangleCone_le_of_pi_div_two_le_angle`,
  `stationaryPointSet_eq_interior_of_pi_div_two_le_angle`.

## Source correspondence

* Section 2 (`cone.tex`, `arXiv:2502.19381v2`): Propositions 1–3,
  Euler-line identities, Remarks (i)–(ii), barycentric and duality criteria.
-/

@[expose] public section

open MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2502_19381

/-! ### Hyperangles, dual cones, and cross-section simplices -/

section HyperangleCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Canonical basis of an `n`-dimensional real inner product space `E` associated with a linearly
independent family `e : Fin n → E` with `Module.finrank ℝ E = n`. -/
noncomputable def hyperangleBasis {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) : Module.Basis (Fin n) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank' e hli (by rw [Fintype.card_fin, hdim])

@[simp, grind =]
lemma hyperangleBasis_apply {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (i : Fin n) : hyperangleBasis e hli hdim i = e i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e hli _) i

lemma hyperangleBasis_repr_gen {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (i j : Fin n) :
    (hyperangleBasis e hli hdim).repr (e i) j = if i = j then 1 else 0 := by
  rw [← hyperangleBasis_apply e hli hdim i, Module.Basis.repr_self]; simp [Finsupp.single_apply]

lemma sum_hyperangleBasis_repr_smul {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (x : E) :
    ∑ i : Fin n, (hyperangleBasis e hli hdim).repr x i • e i = x := by
  simpa [hyperangleBasis_apply, Finsupp.sum_fintype] using (hyperangleBasis e hli hdim).sum_repr x

/-- The **hyperangle** (closed simplicial cone) generated by `n` linearly independent vectors
`e : Fin n → E` in an `n`-dimensional real inner product space `E`, as a `ProperCone ℝ E`. -/
noncomputable def hyperangleCone {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) : ProperCone ℝ E where
  carrier := {x : E | ∀ i : Fin n, 0 ≤ (hyperangleBasis e hli hdim).repr x i}
  add_mem' hx hy i := by rw [map_add, Finsupp.add_apply]; exact add_nonneg (hx i) (hy i)
  zero_mem' i := by simp
  smul_mem' c _ hx i := by
    change 0 ≤ ((hyperangleBasis e hli hdim).repr ((c : ℝ) • _)) i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 (hx i)
  isClosed' := by
    let b := hyperangleBasis e hli hdim
    rw [show {x : E | ∀ i : Fin n, 0 ≤ b.repr x i} = ⋂ i : Fin n, (b.coord i) ⁻¹' Set.Ici (0 : ℝ)
      from by ext x; simp [Module.Basis.coord_apply]]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (b.coord i).continuous_of_finiteDimensional

lemma hyperangleCone_def {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) : (hyperangleCone e hli hdim : Set E) =
      {x : E | ∀ i : Fin n, 0 ≤ (hyperangleBasis e hli hdim).repr x i} := rfl

@[simp, grind =]
lemma mem_hyperangleCone_iff {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) {x : E} :
    x ∈ hyperangleCone e hli hdim ↔ ∀ i : Fin n, 0 ≤ (hyperangleBasis e hli hdim).repr x i :=
  Iff.rfl

theorem mem_hyperangleCone_gen {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (i : Fin n) : e i ∈ hyperangleCone e hli hdim := fun j ↦ by
  rw [hyperangleBasis_repr_gen]; split_ifs <;> norm_num

/-- `hyperangleCone` coincides as a `PointedCone` with `PointedCone.hull ℝ (Set.range e)`. -/
theorem hyperangleCone_eq_hull {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) :
    (hyperangleCone e hli hdim).toPointedCone = PointedCone.hull ℝ (Set.range e) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [ProperCone.mem_toPointedCone, mem_hyperangleCone_iff] at hx
    rw [← sum_hyperangleBasis_repr_smul e hli hdim x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _
      ⟨(hyperangleBasis e hli hdim).repr x i, hx i⟩ (PointedCone.subset_hull (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩; exact mem_hyperangleCone_gen e hli hdim i

theorem coe_hyperangleCone_eq_hull {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) :
    (hyperangleCone e hli hdim : Set E) = (PointedCone.hull ℝ (Set.range e) : Set E) :=
  congrArg SetLike.coe (hyperangleCone_eq_hull e hli hdim)
theorem isSalient_hyperangleCone {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) : (hyperangleCone e hli hdim).IsSalient := by
  intro x hx hnx; rw [mem_hyperangleCone_iff] at hx hnx
  apply (hyperangleBasis e hli hdim).repr.injective; ext i
  have h2 := hnx i; rw [map_neg, Finsupp.neg_apply, neg_nonneg] at h2; simp [le_antisymm h2 (hx i)]
theorem salient_hyperangleCone {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) :
    ((hyperangleCone e hli hdim : ProperCone ℝ E) : ConvexCone ℝ E).Salient :=
  ProperCone.isSalient_iff_salient_toConvexCone.mp (isSalient_hyperangleCone e hli hdim)
@[simp, grind =] theorem mem_interior_hyperangleCone_iff {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {x : E} :
    x ∈ interior (hyperangleCone e hli hdim : Set E) ↔
      ∀ i : Fin n, 0 < (hyperangleBasis e hli hdim).repr x i := by
  let f : E ≃L[ℝ] (Fin n → ℝ) := (hyperangleBasis e hli hdim).equivFun.toContinuousLinearEquiv
  have hpre : (hyperangleCone e hli hdim : Set E) =
      f ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)) := by
    ext y; simp [f, mem_hyperangleCone_iff, Module.Basis.equivFun_apply, Pi.le_def]
  have hint := f.toHomeomorph.preimage_interior (Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)))
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at hint
  rw [hpre, ← hint, Set.mem_preimage, interior_pi_set Set.finite_univ, interior_Ici]
  simp [f, Module.Basis.equivFun_apply]

theorem isSolid_hyperangleCone {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) : (hyperangleCone e hli hdim).IsSolid := by
  refine ⟨∑ i : Fin n, e i, (mem_interior_hyperangleCone_iff e hli hdim).mpr fun j ↦ ?_⟩
  rw [← Module.Basis.coord_apply, _root_.map_sum]; simp_rw [Module.Basis.coord_apply,
    hyperangleBasis_repr_gen, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact zero_lt_one

theorem isRegular_hyperangleCone {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) : (hyperangleCone e hli hdim).IsRegular :=
  ⟨isSalient_hyperangleCone e hli hdim, isSolid_hyperangleCone e hli hdim⟩

/-- The `i`-th inward facet normal (dual basis vector) of the hyperangle generated by `e`. -/
noncomputable def hyperangleDualVec {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (i : Fin n) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((hyperangleBasis e hli hdim).coord i).toContinuousLinearMap

lemma hyperangleDualVec_def {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (i : Fin n) :
    hyperangleDualVec e hli hdim i = (InnerProductSpace.toDual ℝ E).symm
      ((hyperangleBasis e hli hdim).coord i).toContinuousLinearMap := rfl

@[simp, grind =] lemma inner_hyperangleDualVec_left {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) (i : Fin n) (x : E) :
    ⟪hyperangleDualVec e hli hdim i, x⟫ = (hyperangleBasis e hli hdim).repr x i := by
  rw [hyperangleDualVec_def, InnerProductSpace.toDual_symm_apply]; rfl

lemma inner_hyperangleDualVec_eq_ite {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (i j : Fin n) :
    ⟪hyperangleDualVec e hli hdim i, e j⟫ = if j = i then 1 else 0 := by
  rw [inner_hyperangleDualVec_left, hyperangleBasis_repr_gen]

theorem linearIndependent_hyperangleDualVec {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) : LinearIndependent ℝ (hyperangleDualVec e hli hdim) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have h0 := congrArg (fun x : E ↦ ⟪x, e j⟫) hc; rw [sum_inner, inner_zero_left] at h0
  simp_rw [real_inner_smul_left, inner_hyperangleDualVec_eq_ite] at h0; simpa using h0

theorem eq_sum_inner_smul_hyperangleDualVec {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (y : E) :
    y = ∑ i : Fin n, ⟪y, e i⟫ • hyperangleDualVec e hli hdim i := by
  apply ext_inner_right ℝ; intro x
  calc ⟪y, x⟫ = ⟪y, ∑ i : Fin n, (hyperangleBasis e hli hdim).repr x i • e i⟫ := by
        rw [sum_hyperangleBasis_repr_smul]
    _ = ⟪∑ i : Fin n, ⟪y, e i⟫ • hyperangleDualVec e hli hdim i, x⟫ := by
        rw [inner_sum, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_right, mul_comm, real_inner_smul_left, inner_hyperangleDualVec_left]

theorem mem_hyperangleCone_iff_forall_inner_dualVec {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {x : E} :
    x ∈ hyperangleCone e hli hdim ↔ ∀ i : Fin n, 0 ≤ ⟪hyperangleDualVec e hli hdim i, x⟫ := by
  simp_rw [inner_hyperangleDualVec_left, mem_hyperangleCone_iff]

@[grind =]
theorem mem_innerDual_hyperangleCone_iff {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) {y : E} :
    y ∈ ProperCone.innerDual (hyperangleCone e hli hdim : Set E) ↔ ∀ i : Fin n, 0 ≤ ⟪y, e i⟫ := by
  rw [ProperCone.mem_innerDual]
  refine ⟨fun h i ↦ (real_inner_comm (e i) y) ▸ h (mem_hyperangleCone_gen e hli hdim i),
    fun hy x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_hyperangleCone_iff] at hx
  rw [← sum_hyperangleBasis_repr_smul e hli hdim x, sum_inner]; exact Finset.sum_nonneg fun i _ ↦ by
    rw [real_inner_smul_left, real_inner_comm]; exact mul_nonneg (hx i) (hy i)

private lemma exists_pos_repr_of_mem_hyperangleCone_ne_zero {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {x : E}
    (hx : x ∈ hyperangleCone e hli hdim) (hx0 : x ≠ 0) :
    ∃ i : Fin n, 0 < (hyperangleBasis e hli hdim).repr x i := by
  by_contra hnot; push Not at hnot; apply hx0; rw [← sum_hyperangleBasis_repr_smul e hli hdim x]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [le_antisymm (hnot i) (hx i)]

@[grind =] theorem mem_strictDualCone_hyperangleCone_iff {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E} :
    b ∈ (hyperangleCone e hli hdim).strictDualCone ↔ ∀ i : Fin n, 0 < ⟪b, e i⟫ := by
  rw [ProperCone.mem_strictDualCone_iff_forall_pos]
  refine ⟨fun h i ↦ h (e i) (mem_hyperangleCone_gen e hli hdim i) (hli.ne_zero i),
    fun hb x hx hx0 ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_pos_repr_of_mem_hyperangleCone_ne_zero e hli hdim hx hx0
  rw [← sum_hyperangleBasis_repr_smul e hli hdim x, inner_sum]
  exact lt_of_lt_of_le (mul_pos hi₀ (hb i₀)) ((Finset.single_le_sum (f := fun i : Fin n ↦
      (hyperangleBasis e hli hdim).repr x i * ⟪b, e i⟫) (fun i _ ↦ mul_nonneg (hx i) (hb i).le)
      (Finset.mem_univ i₀)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm))

private lemma hyperangleBasis_dualVec_repr {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (y : E) (i : Fin n) :
    (hyperangleBasis (hyperangleDualVec e hli hdim)
      (linearIndependent_hyperangleDualVec e hli hdim) hdim).repr y i = ⟪y, e i⟫ := by
  conv_lhs => rw [eq_sum_inner_smul_hyperangleDualVec e hli hdim y, ← Module.Basis.coord_apply,
    _root_.map_sum]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [_root_.map_smul, smul_eq_mul,
      Module.Basis.coord_apply, hyperangleBasis_repr_gen, ite_eq_right hji, mul_zero])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))), _root_.map_smul, smul_eq_mul,
    Module.Basis.coord_apply, hyperangleBasis_repr_gen, ite_eq_left rfl, mul_one]

theorem innerDual_hyperangleCone_eq_hyperangleCone_dualVec {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) :
    ProperCone.innerDual (hyperangleCone e hli hdim : Set E) =
      hyperangleCone (hyperangleDualVec e hli hdim) (linearIndependent_hyperangleDualVec e hli hdim)
        hdim := by
  ext y; rw [mem_innerDual_hyperangleCone_iff, mem_hyperangleCone_iff]
  simp_rw [hyperangleBasis_dualVec_repr]

theorem innerDual_hyperangleCone_eq_hull {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) :
    (ProperCone.innerDual (hyperangleCone e hli hdim : Set E)).toPointedCone =
      PointedCone.hull ℝ (Set.range (hyperangleDualVec e hli hdim)) := by
  rw [innerDual_hyperangleCone_eq_hyperangleCone_dualVec, hyperangleCone_eq_hull]

@[simp] theorem hyperangleDualVec_hyperangleDualVec {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) (i : Fin n) :
    hyperangleDualVec (hyperangleDualVec e hli hdim)
      (linearIndependent_hyperangleDualVec e hli hdim) hdim i = e i := by
  apply ext_inner_right ℝ; intro x
  rw [inner_hyperangleDualVec_left, hyperangleBasis_dualVec_repr, real_inner_comm]

/-- Intersection point `A_i = ⟪b, e_i⟫⁻¹ • e_i` of `H_b` with the `i`-th extreme ray. -/
noncomputable def hyperangleRayPoint {n : ℕ} (e : Fin n → E) (b : E) (i : Fin n) : E :=
  (⟪b, e i⟫)⁻¹ • e i

omit [FiniteDimensional ℝ E] in
lemma hyperangleRayPoint_def {n : ℕ} (e : Fin n → E) (b : E) (i : Fin n) :
    hyperangleRayPoint e b i = (⟪b, e i⟫)⁻¹ • e i := rfl

lemma hyperangleRayPoint_mem_coneHyperplane {n : ℕ} {e : Fin n → E} {hli : LinearIndependent ℝ e}
    {hdim : Module.finrank ℝ E = n} {b : E} (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone)
    (i : Fin n) : hyperangleRayPoint e b i ∈ Convex.coneHyperplane b := by
  rw [Convex.mem_coneHyperplane, hyperangleRayPoint_def, real_inner_smul_right,
    inv_mul_cancel₀ ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb i).ne']

lemma hyperangleRayPoint_mem_hyperangleCone {n : ℕ} {e : Fin n → E} {hli : LinearIndependent ℝ e}
    {hdim : Module.finrank ℝ E = n} {b : E} (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone)
    (i : Fin n) : hyperangleRayPoint e b i ∈ hyperangleCone e hli hdim :=
  (hyperangleCone e hli hdim).smul_mem (mem_hyperangleCone_gen e hli hdim i)
    (inv_nonneg.mpr ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb i).le)

lemma linearIndependent_hyperangleRayPoint {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) {b : E} (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    LinearIndependent ℝ (hyperangleRayPoint e b) :=
  hli.units_smul fun i ↦ Units.mk0 (⟪b, e i⟫)⁻¹
    (inv_ne_zero ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb i).ne')

/-- The `(n - 1)`-simplex formed by the cross-section of a hyperangle (`1 ≤ n`) with `H_b`. -/
noncomputable def hyperangleSectionSimplex {n : ℕ} (hn : 1 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) : Affine.Simplex ℝ E (n - 1) where
  points := hyperangleRayPoint e b ∘ finCongr (Nat.sub_add_cancel hn)
  independent := ((linearIndependent_hyperangleRayPoint e hli hdim hb).comp _
    (finCongr (Nat.sub_add_cancel hn)).injective).affineIndependent

lemma hyperangleSectionSimplex_points {n : ℕ} (hn : 1 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (j : Fin ((n - 1) + 1)) :
    (hyperangleSectionSimplex hn e hli hdim hb).points j =
      hyperangleRayPoint e b (finCongr (Nat.sub_add_cancel hn) j) := rfl

@[grind =]
lemma hyperangleSectionSimplex_points_symm {n : ℕ} (hn : 1 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (i : Fin n) :
    (hyperangleSectionSimplex hn e hli hdim hb).points
        ((finCongr (Nat.sub_add_cancel hn)).symm i) = hyperangleRayPoint e b i := by
  rw [hyperangleSectionSimplex_points, Equiv.apply_symm_apply]

theorem affineSpan_hyperangleSectionSimplex {n : ℕ} (hn : 1 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    affineSpan ℝ (Set.range (hyperangleSectionSimplex hn e hli hdim hb).points) =
      Convex.coneHyperplaneAffine b := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hb0 := ProperCone.ne_zero_of_mem_strictDualCone (isSolid_hyperangleCone e hli hdim) hb
  let s := hyperangleSectionSimplex hn e hli hdim hb
  refine AffineSubspace.ext_of_direction_eq (Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸
      (Convex.coe_coneHyperplaneAffine hb0).symm ▸ hyperangleRayPoint_mem_coneHyperplane hb _))
    (by rw [direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin _),
          Convex.coneHyperplaneAffine_def, AffineSubspace.direction_mk']
        have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
        rw [finrank_span_singleton hb0, hdim] at hadd; omega))
    ⟨s.points 0, mem_affineSpan ℝ (Set.mem_range_self 0),
      by rw [Convex.coe_coneHyperplaneAffine hb0]; exact hyperangleRayPoint_mem_coneHyperplane hb _⟩

theorem closedInterior_hyperangleSectionSimplex {n : ℕ} (hn : 1 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    (hyperangleSectionSimplex hn e hli hdim hb).closedInterior =
      Convex.properConeSection (hyperangleCone e hli hdim) b := by
  let s := hyperangleSectionSimplex hn e hli hdim hb; let ι := finCongr (Nat.sub_add_cancel hn)
  have hpos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb
  rw [← s.closedSimplex_eq_closedInterior]; ext x
  rw [s.mem_closedSimplex_iff, Convex.mem_coneSection]
  refine ⟨?_, fun ⟨hxK, hbx⟩ ↦ ?_⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    have hsum : ∑ j, α j • s.points j = ∑ i : Fin n, (α (ι.symm i) * (⟪b, e i⟫)⁻¹) • e i := by
      rw [← Equiv.sum_comp ι.symm]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hyperangleSectionSimplex_points_symm, hyperangleRayPoint_def, smul_smul]
    refine ⟨fun i ↦ ?_, by rw [inner_sum]; simp_rw [real_inner_smul_right, show ∀ j,
        ⟪b, s.points j⟫ = 1 from fun j ↦
          Convex.mem_coneHyperplane.mp (hyperangleRayPoint_mem_coneHyperplane hb _), mul_one, hα1]⟩
    rw [hsum, ← Module.Basis.coord_apply, _root_.map_sum]
    simp_rw [_root_.map_smul, smul_eq_mul, Module.Basis.coord_apply, hyperangleBasis_repr_gen,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_nonneg (hα0 _) (inv_nonneg.mpr (hpos i).le)
  · rw [mem_hyperangleCone_iff] at hxK
    let β : Fin ((n - 1) + 1) → ℝ := fun j ↦
      (hyperangleBasis e hli hdim).repr x (ι j) * ⟪b, e (ι j)⟫
    refine ⟨β, fun j ↦ mul_nonneg (hxK (ι j)) (hpos (ι j)).le, ?_, ?_⟩
    · rw [Fintype.sum_equiv ι β (fun i ↦ (hyperangleBasis e hli hdim).repr x i * ⟪b, e i⟫)
        fun _ ↦ rfl]
      conv_rhs => rw [← hbx, ← sum_hyperangleBasis_repr_smul e hli hdim x, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
    · rw [Fintype.sum_equiv ι (fun j ↦ β j • s.points j)
        (fun i ↦ (hyperangleBasis e hli hdim).repr x i • e i) fun j ↦ by
          dsimp only [β]; rw [hyperangleSectionSimplex_points, hyperangleRayPoint_def, smul_smul,
            mul_assoc, mul_inv_cancel₀ (hpos (ι j)).ne', mul_one]]
      exact sum_hyperangleBasis_repr_smul e hli hdim x

section MeasureCoincidence
variable [MeasurableSpace E] [BorelSpace E]

theorem coneSectionCentroid_eq_hyperangleSectionSimplex_centroid {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    Convex.coneSectionCentroid (hyperangleCone e hli hdim) b =
      (hyperangleSectionSimplex hn e hli hdim hb).centroid := by
  rw [Convex.coneSectionCentroid_def, Convex.coneSectionVolume_def, hdim,
    ← closedInterior_hyperangleSectionSimplex hn e hli hdim hb]
  exact (hyperangleSectionSimplex hn e hli hdim hb).hausdorffCentroid_closedInterior_eq_centroid

theorem coneSectionVolume_eq_hyperangleSectionSimplex_volume {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    Convex.coneSectionVolume (hyperangleCone e hli hdim) b =
      (hyperangleSectionSimplex hn e hli hdim hb).volume := by
  rw [Convex.coneSectionVolume_def, hdim,
    ← closedInterior_hyperangleSectionSimplex hn e hli hdim hb,
    Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior]
end MeasureCoincidence
end HyperangleCone

/-! ### Euler-line geometry, `A'`, `A''`, and Proposition 1 -/
section Proposition1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rescaled point `A' = ((n - 1) / 2) • A` associated with `A ∈ H_b` in `n` dimensions. -/
noncomputable def pointA' (n : ℕ) (A : E) : E := (((n : ℝ) - 1) / 2) • A
omit [FiniteDimensional ℝ E] in
lemma pointA'_def (n : ℕ) (A : E) : pointA' n A = (((n : ℝ) - 1) / 2) • A := rfl

/-- The orthogonal projection `A''` of `pointA' n A` onto `Convex.coneHyperplaneAffine b`. -/
noncomputable def pointA'' (n : ℕ) (b A : E) : E :=
  Convex.orthProjOriginHyperplane b + (ℝ ∙ b)ᗮ.starProjection (pointA' n A)
omit [FiniteDimensional ℝ E] in
lemma pointA''_def (n : ℕ) (b A : E) : pointA'' n b A =
    Convex.orthProjOriginHyperplane b + (ℝ ∙ b)ᗮ.starProjection (pointA' n A) := rfl
omit [FiniteDimensional ℝ E] in
private lemma add_starProjection_eq_of_mem_coneHyperplane {b x q : E}
    (hq : q ∈ Convex.coneHyperplane b) (hxq : x - q ∈ ℝ ∙ b) :
    Convex.orthProjOriginHyperplane b + (ℝ ∙ b)ᗮ.starProjection x = q := by
  by_cases hb : b = 0
  · subst hb; simp only [Convex.mem_coneHyperplane, inner_zero_left] at hq; norm_num at hq
  · have hqH : q - Convex.orthProjOriginHyperplane b ∈ (ℝ ∙ b)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        Convex.mem_coneHyperplane.mp hq, Convex.mem_coneHyperplane.mp
          (Convex.orthProjOriginHyperplane_mem_coneHyperplane hb), sub_self]
    have hxH : x - q + Convex.orthProjOriginHyperplane b ∈ (ℝ ∙ b)ᗮᗮ := by
      rw [Submodule.orthogonal_orthogonal]; refine Submodule.add_mem _ hxq ?_
      rw [Convex.orthProjOriginHyperplane_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
    rw [show x = (q - Convex.orthProjOriginHyperplane b) +
        (x - q + Convex.orthProjOriginHyperplane b) by abel, map_add,
      Submodule.starProjection_eq_self_iff.mpr hqH,
      (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ b)ᗮ).mpr hxH, add_zero, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- Projection identity `A - A'' = ((n - 3) / 2) • (H - A)`. -/
theorem sub_pointA''_eq_orth_smul_sub (n : ℕ) {b A : E} (hb : b ≠ 0)
    (hA : A ∈ Convex.coneHyperplane b) :
    A - pointA'' n b A = (((n : ℝ) - 3) / 2) • (Convex.orthProjOriginHyperplane b - A) := by
  have hH : ⟪b, Convex.orthProjOriginHyperplane b⟫ = 1 :=
    Convex.mem_coneHyperplane.mp (Convex.orthProjOriginHyperplane_mem_coneHyperplane hb)
  rw [show pointA'' n b A = A - (((n : ℝ) - 3) / 2) • (Convex.orthProjOriginHyperplane b - A) by
    rw [pointA''_def]; refine add_starProjection_eq_of_mem_coneHyperplane ?_ ?_
    · rw [Convex.mem_coneHyperplane]
      simp only [inner_sub_right, real_inner_smul_right, Convex.mem_coneHyperplane.mp hA, hH]; ring
    · rw [show pointA' n A - (A - (((n : ℝ) - 3) / 2) • (Convex.orthProjOriginHyperplane b - A)) =
          (((n : ℝ) - 3) / 2) • Convex.orthProjOriginHyperplane b by simp [pointA'_def]; module,
        Convex.orthProjOriginHyperplane_def, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)]; module

omit [FiniteDimensional ℝ E] in
/-- Euler-line ratio for any `(n - 1)`-simplex `s` with `2 ≤ n`:
`s.centroid - s.circumcenter = ((n - 2) / n) • (s.mongePoint - s.circumcenter)`. -/
theorem centroid_sub_circumcenter_eq_smul_mongePoint_sub_circumcenter {n : ℕ} (hn : 2 ≤ n)
    (s : Affine.Simplex ℝ E (n - 1)) :
    s.centroid - s.circumcenter = (((n : ℝ) - 2) / (n : ℝ)) • (s.mongePoint - s.circumcenter) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [s.circumcenter_eq_centroid]
  · have hm : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hmonge := s.mongePoint_eq_smul_vsub_vadd_circumcenter
    rw [vsub_eq_sub, vadd_eq_add, hm, show (((n - 1 + 1 : ℕ) : ℝ)) = n from by
      rw [Nat.sub_add_cancel (by omega)]] at hmonge
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hgt
    rw [show s.mongePoint - s.circumcenter = ((n : ℝ) / ((n : ℝ) - 2)) •
        (s.centroid - s.circumcenter) from by rw [hmonge, add_sub_cancel_right], smul_smul,
      show ((n : ℝ) - 2) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) - 2)) = 1 from by
        field_simp [(by positivity : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 2 ≠ 0)], one_smul]

/-- Exact Euler-line vector identity linking stationarity, `A'' - C`, and `H - M` for `2 ≤ n`. -/
theorem eulerLine_stationarity_identity {n : ℕ} (hn : 2 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b A : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (hA : A ∈ Convex.coneHyperplane b) :
    (Convex.orthProjOriginHyperplane b - A) -
        (n : ℝ) • ((hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).centroid - A) =
      (2 : ℝ) • (pointA'' n b A -
          (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).circumcenter) +
        ((n : ℝ) - 2) • (Convex.orthProjOriginHyperplane b -
          (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).mongePoint) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hb0 := ProperCone.ne_zero_of_mem_strictDualCone (isSolid_hyperangleCone e hli hdim) hb
  let s := hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb
  let H := Convex.orthProjOriginHyperplane b
  have h2A'' : (2 : ℝ) • pointA'' n b A = (2 : ℝ) • A - ((n : ℝ) - 3) • (H - A) := by
    have hmul := congrArg ((2 : ℝ) • ·) (sub_pointA''_eq_orth_smul_sub n hb0 hA)
    rw [smul_smul, show (2 : ℝ) * (((n : ℝ) - 3) / 2) = (n : ℝ) - 3 from by ring] at hmul
    rw [show (2 : ℝ) • pointA'' n b A = (2 : ℝ) • A - (2 : ℝ) • (A - pointA'' n b A) from by
      module, hmul]
  have hnG : (n : ℝ) • (s.centroid - s.circumcenter) =
      ((n : ℝ) - 2) • (s.mongePoint - s.circumcenter) := by
    have hmul := congrArg ((n : ℝ) • ·)
      (centroid_sub_circumcenter_eq_smul_mongePoint_sub_circumcenter hn s)
    rw [smul_smul, show (n : ℝ) * (((n : ℝ) - 2) / (n : ℝ)) = (n : ℝ) - 2 from by
      field_simp [(by positivity : (n : ℝ) ≠ 0)]] at hmul; exact hmul
  calc (H - A) - (n : ℝ) • (s.centroid - A) = (H + ((n : ℝ) - 1) • A) -
      (n : ℝ) • (s.centroid - s.circumcenter) - (n : ℝ) • s.circumcenter := by module
    _ = ((2 : ℝ) • A - ((n : ℝ) - 3) • (H - A) - (2 : ℝ) • s.circumcenter) +
          ((n : ℝ) - 2) • (H - s.mongePoint) := by rw [hnG]; module
    _ = (2 : ℝ) • (pointA'' n b A - s.circumcenter) + ((n : ℝ) - 2) • (H - s.mongePoint) := by
          rw [← h2A'']; module

theorem pointA''_eq_circumcenter_iff_forall_dist_pointA'_eq {n : ℕ} (hn : 1 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (A : E) :
    pointA'' n b A = (hyperangleSectionSimplex hn e hli hdim hb).circumcenter ↔
      ∃ r : ℝ, ∀ i : Fin n, dist (pointA' n A) (hyperangleRayPoint e b i) = r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hb0 := ProperCone.ne_zero_of_mem_strictDualCone (isSolid_hyperangleCone e hli hdim) hb
  let s := hyperangleSectionSimplex hn e hli hdim hb
  have hspan := affineSpan_hyperangleSectionSimplex hn e hli hdim hb
  have hA''_mem : pointA'' n b A ∈ Convex.coneHyperplane b := by
    rw [pointA''_def, Convex.mem_coneHyperplane, inner_add_right,
      Convex.mem_coneHyperplane.mp (Convex.orthProjOriginHyperplane_mem_coneHyperplane hb0),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        ((ℝ ∙ b)ᗮ.starProjection_apply_mem (pointA' n A)), add_zero]
  have hA'A''_span : pointA' n A - pointA'' n b A ∈ ℝ ∙ b := by
    rw [pointA''_def, show pointA' n A - (Convex.orthProjOriginHyperplane b +
        (ℝ ∙ b)ᗮ.starProjection (pointA' n A)) = (pointA' n A -
        (ℝ ∙ b)ᗮ.starProjection (pointA' n A)) - Convex.orthProjOriginHyperplane b by abel]
    exact Submodule.sub_mem _ ((Submodule.orthogonal_orthogonal (ℝ ∙ b)).le
      ((ℝ ∙ b)ᗮ.sub_starProjection_mem_orthogonal (pointA' n A))) (by
      rw [Convex.orthProjOriginHyperplane_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b))
  have hpyth_pt : ∀ y ∈ Convex.coneHyperplane b, dist (pointA' n A) y ^ 2 =
      dist (pointA' n A) (pointA'' n b A) ^ 2 + dist (pointA'' n b A) y ^ 2 := fun y hy ↦ by
    have h0 : ⟪pointA' n A - pointA'' n b A, pointA'' n b A - y⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp ((Submodule.orthogonal_orthogonal (ℝ ∙ b)).symm ▸
        hA'A''_span) _ (by rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          Convex.mem_coneHyperplane.mp hA''_mem, Convex.mem_coneHyperplane.mp hy, sub_self])
    simp_rw [dist_eq_norm, show pointA' n A - y = (pointA' n A - pointA'' n b A) +
      (pointA'' n b A - y) by abel, norm_add_sq_real, h0, mul_zero, add_zero]
  refine ⟨fun hC ↦ ⟨√(s.circumradius ^ 2 + dist (pointA' n A) s.circumcenter ^ 2), fun i ↦ ?_⟩,
    fun ⟨r, hr⟩ ↦ ?_⟩
  · let j := (finCongr (Nat.sub_add_cancel hn)).symm i
    have hpy := hpyth_pt (s.points j)
      (by rw [hyperangleSectionSimplex_points]; exact hyperangleRayPoint_mem_coneHyperplane hb _)
    rw [hC] at hpy
    rw [← hyperangleSectionSimplex_points_symm hn e hli hdim hb i, ← Real.sqrt_sq dist_nonneg, hpy,
      dist_comm s.circumcenter (s.points j), s.dist_circumcenter_eq_circumradius j, add_comm]
  · refine s.eq_circumcenter_of_dist_eq (r := √(r ^ 2 - dist (pointA' n A) (pointA'' n b A) ^ 2))
      (by rw [← SetLike.mem_coe, hspan, Convex.coe_coneHyperplaneAffine hb0]; exact hA''_mem)
      fun j ↦ ?_
    have hpy := hpyth_pt (s.points j)
      (by rw [hyperangleSectionSimplex_points]; exact hyperangleRayPoint_mem_coneHyperplane hb _)
    have hrj : dist (pointA' n A) (s.points j) = r := by
      dsimp only [s]; rw [hyperangleSectionSimplex_points]; exact hr _
    rw [dist_comm (s.points j), ← Real.sqrt_sq dist_nonneg,
      show dist (pointA'' n b A) (s.points j) ^ 2 =
        r ^ 2 - dist (pointA' n A) (pointA'' n b A) ^ 2 by rw [← hrj]; linarith]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Equivalence between stationarity, equidistance, and `H = M`**: for `n ≥ 3`, any two of
stationarity of `H_b` for `A`, equidistance `A' A_0 = ... = A' A_{n-1}`, and `H = M` imply the
third. -/
theorem prop_geom1 {n : ℕ} (hn : 3 ≤ n) (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) {b A : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (hA : A ∈ Convex.coneHyperplane b) :
    let P₁ := IsStationaryHyperplane (hyperangleCone e hli hdim) A b
    let P₂ := ∃ r : ℝ, ∀ i : Fin n, dist (pointA' n A) (hyperangleRayPoint e b i) = r
    let P₃ := Convex.orthProjOriginHyperplane b =
      (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).mongePoint
    (P₁ → P₂ → P₃) ∧ (P₁ → P₃ → P₂) ∧ (P₂ → P₃ → P₁) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have heul := eulerLine_stationarity_identity (by omega : 2 ≤ n) e hli hdim hb hA
  have hstat_iff := isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid
    (isSolid_hyperangleCone e hli hdim) hb hA
  rw [hdim, coneSectionCentroid_eq_hyperangleSectionSimplex_centroid (by omega : 1 ≤ n)
    e hli hdim hb] at hstat_iff
  have hA''_iff := pointA''_eq_circumcenter_iff_forall_dist_pointA'_eq (by omega : 1 ≤ n)
    e hli hdim hb A
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h3 ↦ ?_, fun h2 h3 ↦ ?_⟩
  · rw [sub_eq_zero.mpr (hstat_iff.mp h1), hA''_iff.mpr h2, sub_self, smul_zero, zero_add] at heul
    exact sub_eq_zero.mp ((smul_eq_zero.mp heul.symm).resolve_left (by linarith))
  · rw [sub_eq_zero.mpr (hstat_iff.mp h1), ← h3, sub_self, smul_zero, add_zero] at heul
    exact hA''_iff.mp (sub_eq_zero.mp
      ((smul_eq_zero.mp heul.symm).resolve_left (by norm_num : (2 : ℝ) ≠ 0)))
  · rw [hA''_iff.mpr h2, ← h3, sub_self, sub_self, smul_zero, smul_zero, add_zero] at heul
    exact hstat_iff.mpr (sub_eq_zero.mp heul)

/-- **Two-dimensional stationarity equivalence** (`n = 2`): `H_b` is stationary for `A` iff `A'`
is equidistant from `A_0, A_1` iff `coneSectionCentroid K b = midpoint ℝ A H`. -/
theorem remark_finrank_two_iff (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {b A : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (hA : A ∈ Convex.coneHyperplane b) :
    (IsStationaryHyperplane (hyperangleCone e hli hdim) A b ↔
        ∃ r : ℝ, ∀ i : Fin 2, dist (pointA' 2 A) (hyperangleRayPoint e b i) = r) ∧
      (IsStationaryHyperplane (hyperangleCone e hli hdim) A b ↔
        Convex.coneSectionCentroid (hyperangleCone e hli hdim) b =
          midpoint ℝ A (Convex.orthProjOriginHyperplane b)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have heul := eulerLine_stationarity_identity (le_refl 2) e hli hdim hb hA
  simp only [Nat.cast_ofNat, sub_self, zero_smul, add_zero] at heul
  have hstat_iff := isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid
    (isSolid_hyperangleCone e hli hdim) hb hA
  rw [hdim] at hstat_iff; simp only [Nat.cast_ofNat] at hstat_iff
  constructor
  · rw [hstat_iff, coneSectionCentroid_eq_hyperangleSectionSimplex_centroid (by omega : 1 ≤ 2)
        e hli hdim hb, ← pointA''_eq_circumcenter_iff_forall_dist_pointA'_eq (by omega : 1 ≤ 2)
        e hli hdim hb A, ← sub_eq_zero, heul]
    exact ⟨fun h ↦ sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num : (2 : ℝ) ≠ 0)),
      fun h ↦ by rw [h, sub_self, smul_zero]⟩
  · rw [hstat_iff, midpoint_eq_smul_add]; norm_num; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; module⟩
    have h2 : (2 : ℝ) • Convex.coneSectionCentroid (hyperangleCone e hli hdim) b =
        A + Convex.orthProjOriginHyperplane b :=
      eq_add_of_sub_eq (by simpa [smul_sub] using h.symm) |>.trans (by module)
    rw [← smul_add, ← h2, smul_smul]; norm_num

/-- The `n`-simplex `O A_0 ... A_{n-1}` spanned by `0` and `hyperangleRayPoint e b i`. -/
noncomputable def hyperangleCapSimplex {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) : Affine.Simplex ℝ E n :=
  Affine.Simplex.ofLinearIndependentSubZero (Fin.cases (0 : E) (hyperangleRayPoint e b))
    (by simpa [sub_zero] using linearIndependent_hyperangleRayPoint e hli hdim hb)

omit [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =] lemma hyperangleCapSimplex_points_zero {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    (hyperangleCapSimplex e hli hdim hb).points 0 = 0 := rfl

omit [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =] lemma hyperangleCapSimplex_points_succ {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (i : Fin n) :
    (hyperangleCapSimplex e hli hdim hb).points i.succ = hyperangleRayPoint e b i := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma cap_faceOpposite_reindex_eq {n m : ℕ} (hn : 3 ≤ n) (hm : n = m + 3)
    (e : Fin n → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    ((hyperangleCapSimplex e hli hdim hb).reindex (finCongr (by omega : n + 1 = m + 3 + 1))
        |>.faceOpposite 0).reindex (finCongr (by omega : (m + 3) - 1 + 1 = n - 1 + 1)) =
      hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb := by
  ext j; simp only [Affine.Simplex.reindex_points, Function.comp_apply,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove, hyperangleSectionSimplex_points]
  rw [show Fin.succAbove (0 : Fin (m + 3 + 1)) _ = Fin.succ _ from rfl,
    show (finCongr (by omega : n + 1 = m + 3 + 1)).symm (Fin.succ (Fin.cast (by omega)
      ((finCongr (by omega : (m + 3) - 1 + 1 = n - 1 + 1)).symm j))) =
      Fin.succ (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ n)) j) from by ext; simp [finCongr]]
  exact hyperangleCapSimplex_points_succ e hli hdim hb _

/-- **Orthocentric cap characterization** (`3 ≤ n`): when `hyperangleCapSimplex` is orthocentric,
`hyperangleSectionSimplex` is orthocentric, `H = M`, and `IsStationaryHyperplane K A b ↔
equidistance of A' from the vertices`. -/
theorem remark_isOrthocentric_cap {n : ℕ} (hn : 3 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b A : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (hA : A ∈ Convex.coneHyperplane b)
    (horth : (hyperangleCapSimplex e hli hdim hb).IsOrthocentric) :
    (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).IsOrthocentric ∧
      Convex.orthProjOriginHyperplane b =
        (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).mongePoint ∧
      (IsStationaryHyperplane (hyperangleCone e hli hdim) A b ↔
        ∃ r : ℝ, ∀ i : Fin n, dist (pointA' n A) (hyperangleRayPoint e b i) = r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  let cap' := (hyperangleCapSimplex e hli hdim hb).reindex (finCongr (by omega : n + 1 = m + 3 + 1))
  have horth' : cap'.IsOrthocentric := (Affine.Simplex.isOrthocentric_reindex_iff _ _).mpr horth
  have hreidx := cap_faceOpposite_reindex_eq hn hm e hli hdim hb
  have hsec_orth : (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).IsOrthocentric := by
    rw [← hreidx, Affine.Simplex.isOrthocentric_reindex_iff]; exact horth'.faceOpposite 0
  have hHM : Convex.orthProjOriginHyperplane b =
      (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).mongePoint := by
    have hspan_eq : affineSpan ℝ (Set.range (cap'.faceOpposite 0).points) =
        Convex.coneHyperplaneAffine b := by
      rw [← affineSpan_hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb, ← hreidx,
        Affine.Simplex.reindex_range_points]
    have horth_eq : ((cap'.faceOpposite 0).orthogonalProjectionSpan (cap'.points 0) : E) =
        Convex.orthProjOriginHyperplane b := by
      have hb0 := ProperCone.ne_zero_of_mem_strictDualCone (isSolid_hyperangleCone e hli hdim) hb
      let q := ((cap'.faceOpposite 0).orthogonalProjectionSpan (cap'.points 0) : E)
      refine sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp (by
        have h0q : (0 : E) -ᵥ q ∈
            (affineSpan ℝ (Set.range (cap'.faceOpposite 0).points)).directionᗮ := by
          rw [← show cap'.points 0 = 0 from by simp [cap', finCongr]]
          dsimp only [Affine.Simplex.orthogonalProjectionSpan, q]
          exact EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _
        rw [hspan_eq, Convex.coneHyperplaneAffine_def, AffineSubspace.direction_mk',
          Submodule.orthogonal_orthogonal, vsub_eq_sub, zero_sub] at h0q
        rw [Submodule.orthogonal_orthogonal (ℝ ∙ b), show q - Convex.orthProjOriginHyperplane b =
          -(-q) - Convex.orthProjOriginHyperplane b by abel]
        exact Submodule.sub_mem _ (Submodule.neg_mem _ h0q) (by
          rw [Convex.orthProjOriginHyperplane_def]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b))) _ (by
        have hq_mem : q ∈ Convex.coneHyperplane b := by
          rw [← Convex.coe_coneHyperplaneAffine hb0, ← hspan_eq]; exact Subtype.coe_prop _
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          Convex.mem_coneHyperplane.mp hq_mem, Convex.mem_coneHyperplane.mp
            (Convex.orthProjOriginHyperplane_mem_coneHyperplane hb0), sub_self])))
    rw [← horth_eq, horth'.orthogonalProjection_faceOpposite_eq_mongePoint 0,
      ← Affine.Simplex.mongePoint_reindex (cap'.faceOpposite 0)
        (finCongr (by omega : (m + 3) - 1 + 1 = n - 1 + 1)), hreidx]
  have hprop := prop_geom1 hn e hli hdim hb hA
  exact ⟨hsec_orth, hHM, ⟨fun h1 ↦ hprop.2.1 h1 hHM, fun h2 ↦ hprop.2.2 h2 hHM⟩⟩
end Proposition1

/-! ### Barycentric coordinates and Proposition 2 -/

section Proposition2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Barycentric coordinate functional relative to `hyperangleRayPoint e b`. -/
noncomputable def hyperangleSectionCoord {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (b X : E) (i : Fin n) : ℝ :=
  (hyperangleBasis e hli hdim).repr X i * ⟪b, e i⟫

lemma hyperangleSectionCoord_def {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (b X : E) (i : Fin n) :
    hyperangleSectionCoord e hli hdim b X i =
      (hyperangleBasis e hli hdim).repr X i * ⟪b, e i⟫ := rfl

lemma hyperangleSectionCoord_sub {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (b X Y : E) (i : Fin n) :
    hyperangleSectionCoord e hli hdim b (X - Y) i =
      hyperangleSectionCoord e hli hdim b X i - hyperangleSectionCoord e hli hdim b Y i := by
  simp [hyperangleSectionCoord_def, sub_mul]

lemma hyperangleSectionCoord_smul {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (b : E) (c : ℝ) (X : E) (i : Fin n) :
    hyperangleSectionCoord e hli hdim b (c • X) i =
      c * hyperangleSectionCoord e hli hdim b X i := by
  simp [hyperangleSectionCoord_def, mul_assoc]

lemma sum_hyperangleSectionCoord_eq_one {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) {b X : E} (hX : X ∈ Convex.coneHyperplane b) :
    ∑ i : Fin n, hyperangleSectionCoord e hli hdim b X i = 1 := by
  rw [show ∑ i : Fin n, hyperangleSectionCoord e hli hdim b X i = ⟪b, X⟫ from by
    conv_rhs => rw [← sum_hyperangleBasis_repr_smul e hli hdim X, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm,
    Convex.mem_coneHyperplane.mp hX]

lemma hyperangleSectionCoord_centroid {n : ℕ} (hn : 1 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) (i : Fin n) : hyperangleSectionCoord
      e hli hdim b (hyperangleSectionSimplex hn e hli hdim hb).centroid i = (n : ℝ)⁻¹ := by
  let s := hyperangleSectionSimplex hn e hli hdim hb; let ι := finCongr (Nat.sub_add_cancel hn)
  rw [show s.centroid = (n : ℝ)⁻¹ • ∑ j : Fin n, hyperangleRayPoint e b j from by
      rw [s.centroid_eq_smul_sum, Nat.cast_sub hn, Nat.cast_one, show ((n : ℝ) - 1 + 1) = n from by
        ring, ← Equiv.sum_comp ι.symm]
      exact congrArg ((n : ℝ)⁻¹ • ·)
        (Finset.sum_congr rfl fun j _ ↦ hyperangleSectionSimplex_points_symm hn e hli hdim hb j),
    hyperangleSectionCoord_smul, hyperangleSectionCoord_def, ← Module.Basis.coord_apply,
    _root_.map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hyperangleRayPoint_def,
      _root_.map_smul, smul_eq_mul, Module.Basis.coord_apply, hyperangleBasis_repr_gen,
      ite_eq_right hji, mul_zero]) (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    hyperangleRayPoint_def, _root_.map_smul, smul_eq_mul, Module.Basis.coord_apply,
    hyperangleBasis_repr_gen, ite_eq_left rfl, mul_one,
    inv_mul_cancel₀ ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb i).ne', mul_one]

variable [MeasurableSpace E] [BorelSpace E]

/-- Barycentric stationarity equation `h_i + (n - 1) * a_i = 1`. -/
theorem barycentric_stationarity_rel {n : ℕ} (hn : 2 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) {A b : E}
    (hstat : IsStationaryHyperplane (hyperangleCone e hli hdim) A b) (i : Fin n) :
    hyperangleSectionCoord e hli hdim b (Convex.orthProjOriginHyperplane b) i +
        ((n : ℝ) - 1) * hyperangleSectionCoord e hli hdim b A i = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hstat_eq := (isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid
    (isSolid_hyperangleCone e hli hdim) hstat.1 hstat.2.1).mp hstat
  rw [hdim, coneSectionCentroid_eq_hyperangleSectionSimplex_centroid (by omega : 1 ≤ n)
    e hli hdim hstat.1] at hstat_eq
  have hc := congrArg (fun X ↦ hyperangleSectionCoord e hli hdim b X i) hstat_eq
  rw [hyperangleSectionCoord_sub, hyperangleSectionCoord_smul, hyperangleSectionCoord_sub,
    hyperangleSectionCoord_centroid (by omega : 1 ≤ n) e hli hdim hstat.1 i] at hc
  have hn1 : (n : ℝ) * ((n : ℝ)⁻¹ - hyperangleSectionCoord e hli hdim b A i) =
      1 - (n : ℝ) * hyperangleSectionCoord e hli hdim b A i := by
    field_simp [(by positivity : (n : ℝ) ≠ 0)]
  linarith

/-- **Interior stationary-point equality under dual inclusion**: for `2 ≤ n`, if
`ProperCone.innerDual K ≤ K`, then `stationaryPointSet K = interior (K : Set E)`. -/
theorem stationaryPointSet_eq_interior_of_innerDual_le {n : ℕ} (hn : 2 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n)
    (hdual : ProperCone.innerDual (hyperangleCone e hli hdim : Set E) ≤
      hyperangleCone e hli hdim) :
    stationaryPointSet (hyperangleCone e hli hdim) =
      interior (hyperangleCone e hli hdim : Set E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let K := hyperangleCone e hli hdim
  refine Set.Subset.antisymm ?_ (interior_subset_stationaryPointSet (by omega)
    (salient_hyperangleCone e hli hdim) (isSolid_hyperangleCone e hli hdim))
  intro A ⟨b, hstat⟩
  have hH_dual : Convex.orthProjOriginHyperplane b ∈ K.strictDualCone := by
    have hb0 := ProperCone.ne_zero_of_mem_strictDualCone (isSolid_hyperangleCone e hli hdim) hstat.1
    rw [Convex.orthProjOriginHyperplane_def]
    exact K.smul_mem_strictDualCone hstat.1 (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hb0) 2))
  have hH_int := ProperCone.strictDualCone_subset_interior hdual hH_dual
  have hpos_b := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hstat.1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have ha_lt : ∀ i : Fin n, hyperangleSectionCoord e hli hdim b A i < ((n : ℝ) - 1)⁻¹ := fun i ↦ by
    have hhi : 0 < hyperangleSectionCoord e hli hdim b (Convex.orthProjOriginHyperplane b) i :=
      mul_pos ((mem_interior_hyperangleCone_iff e hli hdim).mp hH_int i) (hpos_b i)
    rw [← one_div, lt_div_iff₀' hn1_pos]
    linarith [barycentric_stationarity_rel hn e hli hdim hstat i]
  rw [mem_interior_hyperangleCone_iff]; intro k
  have hsplit : hyperangleSectionCoord e hli hdim b A k +
      ∑ i ∈ Finset.univ.erase k, hyperangleSectionCoord e hli hdim b A i = 1 := by
    rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    exact sum_hyperangleSectionCoord_eq_one e hli hdim hstat.2.1
  have hsum_lt : ∑ i ∈ Finset.univ.erase k, hyperangleSectionCoord e hli hdim b A i < 1 :=
    (Finset.sum_lt_sum_of_nonempty (by rw [← Finset.card_pos,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega)
      fun i _ ↦ ha_lt i).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one,
          mul_inv_cancel₀ hn1_pos.ne'])
  exact pos_of_mul_pos_left
    (by linarith : 0 < hyperangleSectionCoord e hli hdim b A k) (hpos_b k).le

omit [MeasurableSpace E] [BorelSpace E] in
private lemma acute_ray_mem_strictDualCone {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = n) (i₀ : Fin n)
    (hacute : ∀ j : Fin n, j ≠ i₀ → InnerProductGeometry.angle (e i₀) (e j) < Real.pi / 2) :
    e i₀ ∈ (hyperangleCone e hli hdim).strictDualCone := by
  rw [mem_strictDualCone_hyperangleCone_iff]; intro j; rcases eq_or_ne j i₀ with rfl | hne
  · rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (hli.ne_zero j)) 2
  · exact not_le.mp <|
      mt InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp (not_le.mpr (hacute j hne))

private lemma prod_ratio_mul_volume_le_volume_of_acute {n : ℕ} (hn : 2 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) (i₀ : Fin n)
    {b : E} (hb₁ : e i₀ ∈ (hyperangleCone e hli hdim).strictDualCone)
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    (∏ j ∈ Finset.univ.erase i₀, (⟪e i₀, e j⟫ / ⟪b, e j⟫)) *
        (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb₁).volume ≤
      (hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb).volume := by
  have hb₁_pos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb₁
  have hb_pos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb
  let H₁ := Convex.coneHyperplaneAffine (e i₀)
  let π : E →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ (Convex.orthProjOriginHyperplane (e i₀)))
    |>.toAffineMap.comp (ℝ ∙ e i₀)ᗮ.starProjection.toAffineMap
  let s := hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb
  let s₁ := hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb₁
  let ι := finCongr (Nat.sub_add_cancel (by omega : 1 ≤ n))
  let i₀' : Fin ((n - 1) + 1) := ι.symm i₀
  let t : Fin n → ℝ := fun j ↦ ⟪e i₀, e j⟫ / ⟪b, e j⟫
  have he₀_ne : e i₀ ≠ 0 := hli.ne_zero i₀
  have hπ_pts : ∀ k : Fin ((n - 1) + 1),
      π (s.points k) = s₁.points i₀' + t (ι k) • (s₁.points k - s₁.points i₀') := fun k ↦ by
    let q := s₁.points i₀' + t (ι k) • (s₁.points k - s₁.points i₀')
    change (ℝ ∙ e i₀)ᗮ.starProjection (s.points k) + Convex.orthProjOriginHyperplane (e i₀) = q
    rw [add_comm]; refine add_starProjection_eq_of_mem_coneHyperplane ?_ ?_
    · rw [Convex.mem_coneHyperplane]
      have h12 : ∀ r, ⟪e i₀, s₁.points r⟫ = 1 := fun r ↦
        Convex.mem_coneHyperplane.mp (hyperangleRayPoint_mem_coneHyperplane hb₁ (ι r))
      simp only [q, inner_add_right, real_inner_smul_right, inner_sub_right, h12 i₀', h12 k]; ring
    · have hts : t (ι k) • s₁.points k = s.points k := by
        dsimp only [t, s₁, s, ι]
        simp only [hyperangleSectionSimplex_points, hyperangleRayPoint_def, smul_smul]
        congr 1; field_simp [(hb₁_pos _).ne', (hb_pos _).ne']
      rw [show s.points k - q = (t (ι k) - 1) • s₁.points i₀' from by
          dsimp only [q]; rw [smul_sub, ← hts]; module,
        show s₁.points i₀' = (⟪e i₀, e i₀⟫)⁻¹ • e i₀ from
          hyperangleSectionSimplex_points_symm (by omega : 1 ≤ n) e hli hdim hb₁ i₀, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (e i₀))
  have hπ_lip : LipschitzWith 1 π := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [show π x - π y = (ℝ ∙ e i₀)ᗮ.starProjection (x - y) from by
      change ((ℝ ∙ e i₀)ᗮ.starProjection x + Convex.orthProjOriginHyperplane (e i₀)) -
        ((ℝ ∙ e i₀)ᗮ.starProjection y + Convex.orthProjOriginHyperplane (e i₀)) = _
      rw [map_sub]; abel]
    simpa [dist_eq_norm] using (ℝ ∙ e i₀)ᗮ.lipschitzWith_starProjection.dist_le_mul (x - y) 0
  have hsub₁ : ∀ k : Fin ((n - 1) + 1), s₁.points k ∈ H₁ := fun k ↦ by
    change s₁.points k ∈ (H₁ : Set E); rw [Convex.coe_coneHyperplaneAffine he₀_ne]
    exact hyperangleRayPoint_mem_coneHyperplane hb₁ _
  have hrank : Module.finrank ℝ H₁.direction = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e i₀)
    rw [finrank_span_singleton he₀_ne, hdim] at hadd
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (show H₁.direction = (ℝ ∙ e i₀)ᗮ from by
      dsimp only [H₁]; rw [Convex.coneHyperplaneAffine_def, AffineSubspace.direction_mk']))]; omega
  let p : Fin ((n - 1) + 1) → H₁.direction := fun k ↦
    ⟨s₁.points k - s₁.points i₀', H₁.vsub_mem_direction (hsub₁ k) (hsub₁ i₀')⟩
  have hv_li : LinearIndependent ℝ (fun k : {k : Fin ((n - 1) + 1) // k ≠ i₀'} ↦ p k.1) :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ s₁.points i₀').mp s₁.independent).of_comp
      H₁.direction.subtype
  let b₀ := basisOfLinearIndependentOfCardEqFinrank' _ hv_li
    (by rw [Fintype.card_subtype_compl, Fintype.card_fin, hrank]; simp)
  have hb₀_apply : ∀ k, b₀ k = p k.1 := fun k ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hv_li _) k
  let L : H₁.direction →ₗ[ℝ] H₁.direction := b₀.constr ℝ (fun k ↦ t (ι k.1) • b₀ k)
  let ι_H : H₁.direction →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.vaddConst ℝ (s₁.points i₀')).toAffineIsometry.comp
      H₁.direction.subtypeₗᵢ.toAffineIsometry
  let S₁_dir : Set H₁.direction := convexHull ℝ (Set.range p)
  have hs₁_img : ι_H '' S₁_dir = s₁.closedInterior := by
    rw [← s₁.closedSimplex_eq_closedInterior, s₁.closedSimplex_def]
    change ι_H.toAffineMap '' convexHull ℝ (Set.range p) = _; rw [AffineMap.image_convexHull,
      ← Set.range_comp]; exact congrArg (convexHull ℝ) (congrArg Set.range
        (funext fun k ↦ sub_add_cancel _ _))
  have hstep : ∀ k : Fin ((n - 1) + 1), ι_H (L (p k)) = π (s.points k) := fun k ↦ by
    rw [hπ_pts k]; rcases eq_or_ne k i₀' with rfl | hk0
    · rw [show p i₀' = 0 from Subtype.ext (sub_self _), map_zero]; simp [ι_H]
    · rw [← hb₀_apply ⟨k, hk0⟩, b₀.constr_basis ℝ (fun m ↦ t (ι m.1) • b₀ m) ⟨k, hk0⟩, hb₀_apply]
      change t (ι k) • (s₁.points k - s₁.points i₀') + s₁.points i₀' = _; rw [add_comm]
  have hπ_img : π '' s.closedInterior = ι_H '' (L '' S₁_dir) := by
    rw [← s.closedSimplex_eq_closedInterior, s.closedSimplex_def, AffineMap.image_convexHull,
      ← Set.range_comp, ← Set.image_comp]; change _ = (ι_H.toAffineMap.comp L.toAffineMap) '' S₁_dir
    rw [AffineMap.image_convexHull, ← Set.range_comp]
    exact congrArg (convexHull ℝ) (congrArg Set.range (funext fun k ↦ (hstep k).symm))
  have hdet_eq : LinearMap.det L = ∏ j ∈ Finset.univ.erase i₀, t j := by
    rw [← LinearMap.det_toMatrix b₀ L, show LinearMap.toMatrix b₀ b₀ L =
        Matrix.diagonal (fun k ↦ t (ι k.1)) from by
      ext j k; rw [LinearMap.toMatrix_apply, show L (b₀ k) = t (ι k.1) • b₀ k from
        b₀.constr_basis ℝ (fun m ↦ t (ι m.1) • b₀ m) k, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hjk : j = k <;> simp [hjk, eq_comm], Matrix.det_diagonal]
    refine Finset.prod_bij (fun k _ ↦ ι k.1) (fun k _ ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ k.2 (ι.injective (by simpa [i₀'] using h)), Finset.mem_univ _⟩)
      (fun a _ b _ hab ↦ Subtype.ext (ι.injective hab)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_erase] at hj
    exact ⟨⟨ι.symm j, fun h ↦ hj.1 (by simpa [i₀'] using congrArg ι h)⟩, Finset.mem_univ _, by simp⟩
  have hle : μHE[n - 1].real (π '' s.closedInterior) ≤ s.volume := by
    rw [s.volume_eq_euclideanHausdorffMeasure_real_closedInterior]
    refine ENNReal.toReal_mono (fun htop ↦ by
      have hp := s.volume_pos; rw [s.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
        Measure.real, htop, ENNReal.toReal_top] at hp; exact lt_irrefl 0 hp) ?_
    simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using hπ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (n - 1)) s.closedInterior
  have heq : μHE[n - 1].real (π '' s.closedInterior) =
      (∏ j ∈ Finset.univ.erase i₀, t j) * s₁.volume := by
    have hμ_L : μHE[n - 1] (L '' S₁_dir) =
        ENNReal.ofReal |LinearMap.det L| * μHE[n - 1] S₁_dir := by
      rw [← hrank, InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
        Measure.addHaar_image_linearMap volume L S₁_dir,
        ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hrank]
    rw [Measure.real, hπ_img, ι_H.isometry.euclideanHausdorffMeasure_image, hμ_L,
      ← ι_H.isometry.euclideanHausdorffMeasure_image S₁_dir, hs₁_img, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (hdet_eq ▸ Finset.prod_pos fun j _ ↦
        div_pos (hb₁_pos j) (hb_pos j)), hdet_eq,
      s₁.volume_eq_euclideanHausdorffMeasure_real_closedInterior, Measure.real]
  linarith

private lemma prod_rpow_const {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih (fun i hi ↦ hf i
      (Finset.mem_insert_of_mem hi)), Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Boundary stationary point and unique minimizer**: for `2 ≤ n`, if some extreme ray `e i₀`
forms strictly acute angles with all other rays `e j` (`j ≠ i₀`), then the opposite-facet
barycenter `A` lies in `frontier (K : Set E)`, admits `e i₀` as the unique volume-minimizing
admissible vector, and `interior (K : Set E) ⊂ stationaryPointSet K`. -/
theorem exists_frontier_unique_min_of_acute_ray {n : ℕ} (hn : 2 ≤ n) (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) (i₀ : Fin n)
    (hacute : ∀ j : Fin n, j ≠ i₀ → InnerProductGeometry.angle (e i₀) (e j) < Real.pi / 2) :
    let K := hyperangleCone e hli hdim
    let A : E := ((n - 1 : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i₀, (⟪e i₀, e j⟫)⁻¹ • e j
    A ∈ frontier (K : Set E) ∧ e i₀ ∈ admissibleVectors K A ∧
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) (e i₀) ∧
      (∀ b ∈ admissibleVectors K A,
        IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b → b = e i₀) ∧
      IsStationaryHyperplane K A (e i₀) ∧ interior (K : Set E) ⊂ stationaryPointSet K := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let K := hyperangleCone e hli hdim
  let A : E := ((n - 1 : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i₀, (⟪e i₀, e j⟫)⁻¹ • e j
  have hb₁ := acute_ray_mem_strictDualCone e hli hdim i₀ hacute
  have hb₁_pos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb₁
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have herase_card : ((Finset.univ.erase i₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hA_repr : ∀ i : Fin n, (hyperangleBasis e hli hdim).repr A i =
      if i = i₀ then 0 else ((n : ℝ) - 1)⁻¹ * (⟪e i₀, e i⟫)⁻¹ := fun i ↦ by
    dsimp only [A]; rw [← Module.Basis.coord_apply, _root_.map_smul, _root_.map_sum, smul_eq_mul]
    simp_rw [_root_.map_smul, smul_eq_mul, Module.Basis.coord_apply, hyperangleBasis_repr_gen]
    by_cases hi : i = i₀
    · subst hi; rw [ite_eq_left rfl, Finset.sum_eq_zero fun j hj ↦ by
        simp [(Finset.mem_erase.mp hj).1], mul_zero]
    · rw [ite_eq_right hi, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))]; simp
  have hA_notInt : A ∉ interior (K : Set E) := by
    rw [mem_interior_hyperangleCone_iff]; push Not; exact ⟨i₀, by rw [hA_repr i₀, ite_eq_left rfl]⟩
  have hA_frontier : A ∈ frontier (K : Set E) := K.isClosed.frontier_eq ▸ ⟨fun i ↦ by
    rw [hA_repr i]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr hn1_pos.le) (inv_nonneg.mpr (hb₁_pos i).le), hA_notInt⟩
  have hb₁_adm : e i₀ ∈ admissibleVectors K A := ⟨hb₁, by
    rw [Convex.mem_coneHyperplane]; simp only [A, real_inner_smul_right, inner_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ inv_mul_cancel₀ (hb₁_pos j).ne', Finset.sum_const,
      nsmul_eq_mul, mul_one, herase_card, inv_mul_cancel₀ hn1_pos.ne']⟩
  let w : Fin n → ℝ := fun _ ↦ ((n : ℝ) - 1)⁻¹
  have hw_pos : ∀ j ∈ Finset.univ.erase i₀, 0 < w j := fun _ _ ↦ inv_pos.mpr hn1_pos
  have hw_sum : ∑ j ∈ Finset.univ.erase i₀, w j = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, herase_card, mul_inv_cancel₀ hn1_pos.ne']
  have hsum_inv_fn : ∀ b ∈ admissibleVectors K A,
      ∑ j ∈ Finset.univ.erase i₀, w j * (⟪e i₀, e j⟫ / ⟪b, e j⟫)⁻¹ = 1 := fun b hb ↦ by
    have hb_pos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb.1
    rw [← Convex.mem_coneHyperplane.mp hb.2]; simp only [A, real_inner_smul_right, inner_sum,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]; rw [inv_div]; field_simp [(hb₁_pos j).ne', (hb_pos j).ne']
  have hvol_le_fn : ∀ b ∈ admissibleVectors K A,
      (∏ j ∈ Finset.univ.erase i₀, ⟪e i₀, e j⟫ / ⟪b, e j⟫) *
        Convex.coneSectionVolume K (e i₀) ≤ Convex.coneSectionVolume K b := fun b hb ↦ by
    simpa [← coneSectionVolume_eq_hyperangleSectionSimplex_volume (by omega : 1 ≤ n) e hli hdim]
      using prod_ratio_mul_volume_le_volume_of_acute hn e hli hdim i₀ hb₁ hb.1
  have hlower : ∀ b ∈ admissibleVectors K A,
      (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i₀, (⟪e i₀, e j⟫ / ⟪b, e j⟫) ∧
        Convex.coneSectionVolume K (e i₀) ≤ Convex.coneSectionVolume K b := fun b hb ↦ by
    have hb_pos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb.1
    let t : Fin n → ℝ := fun j ↦ ⟪e i₀, e j⟫ / ⟪b, e j⟫
    have ht_pos : ∀ j : Fin n, 0 < t j := fun j ↦ div_pos (hb₁_pos j) (hb_pos j)
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ.erase i₀) w (fun j ↦ (t j)⁻¹)
      (fun j hj ↦ (hw_pos j hj).le) hw_sum (fun j _ ↦ (inv_pos.mpr (ht_pos j)).le)
    rw [hsum_inv_fn b hb] at hamgm
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg
      (inv_pos.mpr (ht_pos j)).le _) hamgm (n - 1)
    rw [one_pow, show (∏ j ∈ Finset.univ.erase i₀, (t j)⁻¹ ^ w j) ^ (n - 1) =
        (∏ j ∈ Finset.univ.erase i₀, t j)⁻¹ from by
      rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul_natCast (inv_pos.mpr (ht_pos j)).le]; dsimp only [w]
      rw [Nat.cast_sub (by omega), Nat.cast_one, inv_mul_cancel₀ hn1_pos.ne',
        Real.rpow_one]] at hpow
    have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i₀, t j :=
      (inv_le_one_iff₀.mp hpow).resolve_left (not_le.mpr (Finset.prod_pos fun j _ ↦ ht_pos j))
    exact ⟨hprod_ge, (le_mul_of_one_le_left (Convex.coneSectionVolume_pos
      (isSolid_hyperangleCone e hli hdim) hb₁).le hprod_ge).trans (hvol_le_fn b hb)⟩
  have hmin_e : IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) (e i₀) :=
    fun b hb ↦ (hlower b hb).2
  have huniq : ∀ b ∈ admissibleVectors K A,
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b → b = e i₀ := by
    intro b hb hmin_b
    have hle_b : Convex.coneSectionVolume K b ≤ Convex.coneSectionVolume K (e i₀) := hmin_b hb₁_adm
    have hlow := hlower b hb
    have hprod_one : ∏ j ∈ Finset.univ.erase i₀, (⟪e i₀, e j⟫ / ⟪b, e j⟫) = 1 :=
      le_antisymm (le_of_mul_le_mul_right ((hvol_le_fn b hb).trans (by linarith))
        (Convex.coneSectionVolume_pos (isSolid_hyperangleCone e hli hdim) hb₁)) hlow.1
    have htj_eq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' (Finset.univ.erase i₀) w
      (fun j ↦ (⟪e i₀, e j⟫ / ⟪b, e j⟫)⁻¹) hw_pos hw_sum fun j _ ↦ inv_nonneg.mpr
      (div_pos (hb₁_pos j) ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb.1 j)).le).mp
      (by have h1 := prod_rpow_const (Finset.univ.erase i₀) (fun j ↦ (⟪e i₀, e j⟫ / ⟪b, e j⟫)⁻¹)
            (fun j _ ↦ inv_nonneg.mpr (div_pos (hb₁_pos j)
              ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb.1 j)).le) ((n : ℝ) - 1)⁻¹
          dsimp only [w] at *
          rw [h1, Finset.prod_inv_distrib, hprod_one, inv_one, Real.one_rpow, hsum_inv_fn b hb])
    have hinner_ne : ∀ j : Fin n, j ≠ i₀ → ⟪b, e j⟫ = ⟪e i₀, e j⟫ := fun j hj ↦ by
      have hj1 := htj_eq j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rw [hsum_inv_fn b hb] at hj1
      exact ((div_eq_one_iff_eq ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp
        hb.1 j).ne').mp (inv_eq_one.mp hj1)).symm
    let s := hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb.1
    let s₁ := hyperangleSectionSimplex (by omega : 1 ≤ n) e hli hdim hb₁
    let ι := finCongr (Nat.sub_add_cancel (by omega : 1 ≤ n))
    let i₀' : Fin ((n - 1) + 1) := ι.symm i₀; have : NeZero (n - 1) := ⟨by omega⟩
    have hface_eq : s.faceOpposite i₀' = s₁.faceOpposite i₀' := by
      ext j; simp only [Affine.Simplex.faceOpposite_point_eq_point_succAbove, s, s₁,
        hyperangleSectionSimplex_points, hyperangleRayPoint_def]
      rw [hinner_ne _ fun h ↦ Fin.succAbove_ne i₀' _
        (Fin.ext (by simpa [i₀', ι, finCongr] using congrArg Fin.val h))]
    have hheight_eq : s.height i₀' = s₁.height i₀' := by
      have hvol_eq : s.volume = s₁.volume := by
        rw [← coneSectionVolume_eq_hyperangleSectionSimplex_volume (by omega : 1 ≤ n) e hli hdim
            hb.1, ← coneSectionVolume_eq_hyperangleSectionSimplex_volume (by omega : 1 ≤ n)
            e hli hdim hb₁]
        exact le_antisymm hle_b hlow.2
      rw [s.volume_eq i₀', s₁.volume_eq i₀', hface_eq, mul_right_comm,
        mul_right_comm _ (s₁.height i₀')] at hvol_eq
      exact mul_left_cancel₀ (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
        (s₁.faceOpposite i₀').volume_pos).ne' hvol_eq
    let H₁ := Convex.coneHyperplaneAffine (e i₀)
    have hF_le : affineSpan ℝ (Set.range (s₁.faceOpposite i₀').points) ≤ H₁ :=
      affineSpan_le.mpr fun _ ⟨j, hj⟩ ↦ by
        rw [← hj, Affine.Simplex.faceOpposite_point_eq_point_succAbove]; dsimp only [H₁]
        rw [Convex.coe_coneHyperplaneAffine (hli.ne_zero i₀)]
        exact hyperangleRayPoint_mem_coneHyperplane hb₁ _
    have hdiff_orth : s.points i₀' - s₁.points i₀' ∈ H₁.directionᗮ := by
      dsimp only [H₁]; rw [Convex.coneHyperplaneAffine_def, AffineSubspace.direction_mk',
        Submodule.orthogonal_orthogonal, show s.points i₀' = (⟪b, e i₀⟫)⁻¹ • e i₀ from
          hyperangleSectionSimplex_points_symm (by omega : 1 ≤ n) e hli hdim hb.1 i₀,
        show s₁.points i₀' = (⟪e i₀, e i₀⟫)⁻¹ • e i₀ from
          hyperangleSectionSimplex_points_symm (by omega : 1 ≤ n) e hli hdim hb₁ i₀, ← sub_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (e i₀))
    have hfoot_eq : s.altitudeFoot i₀' = s₁.altitudeFoot i₀' := by
      let F := affineSpan ℝ (Set.range (s₁.faceOpposite i₀').points)
      have hs_orth : s.points i₀' -ᵥ s.altitudeFoot i₀' ∈ F.directionᗮ := by
        dsimp only [F, Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan]
        rw [← hface_eq]
        exact EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _
      have hs₁_orth : s₁.points i₀' -ᵥ s₁.altitudeFoot i₀' ∈ F.directionᗮ :=
        EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _
      have hsub_mem : s₁.altitudeFoot i₀' -ᵥ s.altitudeFoot i₀' ∈ F.direction :=
        F.vsub_mem_direction (Affine.Simplex.altitudeFoot_mem_affineSpan_faceOpposite s₁ i₀')
          (by dsimp only [F]; rw [← hface_eq]; exact s.altitudeFoot_mem_affineSpan_faceOpposite i₀')
      have hsub_orth : s₁.altitudeFoot i₀' -ᵥ s.altitudeFoot i₀' ∈ F.directionᗮ := by
        rw [show s₁.altitudeFoot i₀' -ᵥ s.altitudeFoot i₀' =
            (s.points i₀' -ᵥ s.altitudeFoot i₀') - (s.points i₀' -ᵥ s₁.points i₀') -
              (s₁.points i₀' -ᵥ s₁.altitudeFoot i₀') from by simp only [vsub_eq_sub]; abel]
        exact F.directionᗮ.sub_mem (F.directionᗮ.sub_mem hs_orth
          (Submodule.orthogonal_le (AffineSubspace.direction_le hF_le) hdiff_orth)) hs₁_orth
      exact (eq_of_vsub_eq_zero (inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal' _ _).mp hsub_orth _ hsub_mem))).symm
    have hinner0 : ⟪s.points i₀' - s₁.points i₀', s₁.points i₀' - s₁.altitudeFoot i₀'⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hdiff_orth _ (H₁.vsub_mem_direction (by
        change s₁.points i₀' ∈ (H₁ : Set E); dsimp only [H₁]
        rw [Convex.coe_coneHyperplaneAffine (hli.ne_zero i₀)]
        exact hyperangleRayPoint_mem_coneHyperplane hb₁ _)
        (hF_le (Affine.Simplex.altitudeFoot_mem_affineSpan_faceOpposite s₁ i₀')))
    have hpyth : dist (s.points i₀') (s₁.altitudeFoot i₀') ^ 2 =
        dist (s.points i₀') (s₁.points i₀') ^ 2 +
          dist (s₁.points i₀') (s₁.altitudeFoot i₀') ^ 2 := by
      simp_rw [dist_eq_norm, show s.points i₀' - s₁.altitudeFoot i₀' =
          (s.points i₀' - s₁.points i₀') + (s₁.points i₀' - s₁.altitudeFoot i₀') from by abel,
        norm_add_sq_real, hinner0, mul_zero, add_zero]
    rw [show dist (s.points i₀') (s₁.altitudeFoot i₀') = s.height i₀' from by rw [← hfoot_eq]; rfl,
      show dist (s₁.points i₀') (s₁.altitudeFoot i₀') = s₁.height i₀' from rfl, hheight_eq] at hpyth
    have hpt_eq : s.points i₀' = s₁.points i₀' :=
      dist_eq_zero.mp (by nlinarith [sq_nonneg (dist (s.points i₀') (s₁.points i₀'))])
    rw [hyperangleSectionSimplex_points_symm, hyperangleSectionSimplex_points_symm,
      hyperangleRayPoint_def, hyperangleRayPoint_def] at hpt_eq
    have hinner_i₀ : ⟪b, e i₀⟫ = ⟪e i₀, e i₀⟫ :=
      inv_injective (smul_left_injective ℝ (hli.ne_zero i₀) hpt_eq)
    rw [eq_sum_inner_smul_hyperangleDualVec e hli hdim b,
      eq_sum_inner_smul_hyperangleDualVec e hli hdim (e i₀)]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i₀ <;> simp [hj, hinner_i₀, hinner_ne]
  have hstat_e : IsStationaryHyperplane K A (e i₀) :=
    isStationaryHyperplane_of_isMinOn_admissible (isSolid_hyperangleCone e hli hdim) hb₁_adm hmin_e
  exact ⟨hA_frontier, hb₁_adm, hmin_e, huniq, hstat_e, Set.ssubset_iff_subset_ne.mpr
    ⟨interior_subset_stationaryPointSet (by omega) (salient_hyperangleCone e hli hdim)
      (isSolid_hyperangleCone e hli hdim), fun heq ↦ hA_notInt (heq ▸ ⟨e i₀, hstat_e⟩)⟩⟩

end Proposition2

/-! ### Duality, trihedral cones in $\mathbb{R}^3$, and Proposition 3 -/

section DualityAndProposition3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hyperangleCone_subset_innerDual_iff_angle {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) :
    (hyperangleCone e hli hdim : Set E) ⊆
        (ProperCone.innerDual (hyperangleCone e hli hdim : Set E) : Set E) ↔
      ∀ i j : Fin n, InnerProductGeometry.angle (e i) (e j) ≤ Real.pi / 2 := by
  simp_rw [← not_lt (a := Real.pi / 2), ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle,
    not_lt]
  refine ⟨fun h i j ↦ (mem_innerDual_hyperangleCone_iff e hli hdim).mp
      (h (mem_hyperangleCone_gen e hli hdim i)) j, fun h x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_innerDual_hyperangleCone_iff]; intro j
  rw [← sum_hyperangleBasis_repr_smul e hli hdim x, sum_inner]
  exact Finset.sum_nonneg fun i _ ↦ by rw [real_inner_smul_left]; exact mul_nonneg (hx i) (h i j)

theorem hyperangleCone_sdiff_zero_subset_strictDualCone_iff_angle {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) :
    (hyperangleCone e hli hdim : Set E) \ {0} ⊆ (hyperangleCone e hli hdim).strictDualCone ↔
      ∀ i j : Fin n, InnerProductGeometry.angle (e i) (e j) < Real.pi / 2 := by
  simp_rw [← not_le (a := Real.pi / 2),
    ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle, not_le]
  refine ⟨fun h i j ↦ (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp
      (h ⟨mem_hyperangleCone_gen e hli hdim i, hli.ne_zero i⟩) j, fun h x ⟨hxK, hx0⟩ ↦ ?_⟩
  rw [mem_strictDualCone_hyperangleCone_iff]; intro j; rw [SetLike.mem_coe] at hxK
  obtain ⟨i₀, hi₀⟩ := exists_pos_repr_of_mem_hyperangleCone_ne_zero e hli hdim hxK hx0
  rw [← sum_hyperangleBasis_repr_smul e hli hdim x, sum_inner]
  refine lt_of_lt_of_le (mul_pos hi₀ (h i₀ j)) ((Finset.single_le_sum (f := fun i : Fin n ↦
      (hyperangleBasis e hli hdim).repr x i * ⟪e i, e j⟫) (fun i _ ↦ mul_nonneg (hxK i) (h i j).le)
      (Finset.mem_univ i₀)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm))

theorem innerDual_hyperangleCone_le_iff_dualVec_angle {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) :
    ProperCone.innerDual (hyperangleCone e hli hdim : Set E) ≤ hyperangleCone e hli hdim ↔
      ∀ i j : Fin n, InnerProductGeometry.angle (hyperangleDualVec e hli hdim i)
        (hyperangleDualVec e hli hdim j) ≤ Real.pi / 2 := by
  let d := hyperangleDualVec e hli hdim
  have hd_li := linearIndependent_hyperangleDualVec e hli hdim
  have hdual_eq := innerDual_hyperangleCone_eq_hyperangleCone_dualVec e hli hdim
  have hbidual : ProperCone.innerDual (hyperangleCone d hd_li hdim : Set E) =
      hyperangleCone e hli hdim := by rw [← hdual_eq, ProperCone.innerDual_innerDual]
  change (ProperCone.innerDual (hyperangleCone e hli hdim : Set E) : Set E) ⊆ _ ↔ _
  rw [hdual_eq, ← hbidual]; exact hyperangleCone_subset_innerDual_iff_angle d hd_li hdim

theorem nonnegOrthant_selfDual_and_hyperangle_interior_inter_strictDualCone {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n) :
    (ProperCone.nonnegOrthant (Fin n)).IsSelfDual ∧
      (interior (hyperangleCone e hli hdim : Set E) ∩
        (hyperangleCone e hli hdim).strictDualCone).Nonempty :=
  ⟨ProperCone.isSelfDual_nonnegOrthant (Fin n), ProperCone.nonempty_interior_inter_strictDualCone
     (salient_hyperangleCone e hli hdim) (isSolid_hyperangleCone e hli hdim)⟩

omit [FiniteDimensional ℝ E] in
private lemma linearIndependent_unitize {n : ℕ} (e : Fin n → E) (hli : LinearIndependent ℝ e) :
    LinearIndependent ℝ (fun i ↦ ‖e i‖⁻¹ • e i) :=
  hli.units_smul (fun i ↦ Units.mk0 ‖e i‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr (hli.ne_zero i))))

private lemma trihedral_gram_adjugate_identity (e : Fin 3 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 3) :
    let u : Fin 3 → E := fun i ↦ ‖e i‖⁻¹ • e i
    let hli_u := linearIndependent_unitize e hli
    let d_u := hyperangleDualVec u hli_u hdim
    let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ⟪u i, u j⟫
    0 < G.det ∧ ∀ i j : Fin 3, G.det * ⟪d_u i, d_u j⟫ = G.adjugate i j ∧
        (i ≠ j → |⟪u i, u j⟫| < 1) := by
  let u : Fin 3 → E := fun i ↦ ‖e i‖⁻¹ • e i; have hli_u := linearIndependent_unitize e hli
  have hu_norm : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hli.ne_zero i))]
  let d_u := hyperangleDualVec u hli_u hdim
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ⟪u i, u j⟫
  let b₀ : OrthonormalBasis (Fin 3) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i ↦ ⟪b₀ k, u i⟫
  have hA_det : A.det ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hli_u) c (b₀.repr.injective (by
      ext k; simp only [map_zero, PiLp.zero_apply, OrthonormalBasis.repr_apply_apply, inner_sum,
        real_inner_smul_right]
      have h : ∑ i : Fin 3, ⟪b₀ k, u i⟫ * c i = 0 := by
        simpa [A, Matrix.mulVec, dotProduct] using congrFun hc_zero k
      simp only [u, real_inner_smul_right] at h; simpa [mul_comm] using h))))
  have hG_det : 0 < G.det := by
    rw [show G = A.transpose * A from by
        ext i j; simp only [G, A, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [show ∀ k : Fin 3, ⟪b₀ k, u i⟫ = ⟪u i, b₀ k⟫ from fun k ↦ real_inner_comm _ _]
        exact (b₀.sum_inner_mul_inner (u i) (u j)).symm,
      Matrix.det_mul, Matrix.det_transpose, ← sq]; exact sq_pos_of_ne_zero hA_det
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ⟪d_u i, d_u j⟫
  have hGP : G * P = 1 := by
    ext m j; rw [Matrix.mul_apply, show ∑ k : Fin 3, G m k * P k j = ⟪u m, d_u j⟫ from by
        conv_rhs => rw [eq_sum_inner_smul_hyperangleDualVec u hli_u hdim (u m), sum_inner]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]; rfl,
      real_inner_comm, inner_hyperangleDualVec_eq_ite]
    by_cases hm : m = j <;> simp [hm, Matrix.one_apply]
  have hGP_adj : G.det • P = G.adjugate := by
    calc G.det • P = (G.adjugate * G) * P := by rw [G.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = G.adjugate := by rw [Matrix.mul_assoc, hGP, Matrix.mul_one]
  refine ⟨hG_det, fun i j ↦ ⟨congrFun (congrFun hGP_adj i) j, fun hij ↦ ?_⟩⟩
  refine lt_of_le_of_ne (by simpa [hu_norm] using abs_real_inner_le_norm (u i) (u j)) fun h1 ↦ ?_
  rw [abs_eq zero_le_one] at h1; rcases h1 with hpos | hneg
  · exact hij (hli_u.injective (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sub_sq_real, hu_norm, hu_norm, hpos]; ring)))))
  · have hc : (∑ k : Fin 3, (if k = i ∨ k = j then (1 : ℝ) else 0) • u k) = 0 := by
      simp_rw [ite_smul, one_smul, zero_smul]; rw [← Finset.sum_filter, show Finset.univ.filter
        (fun k : Fin 3 ↦ k = i ∨ k = j) = {i, j} from by ext k; simp, Finset.sum_pair hij]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by rw [norm_add_sq_real, hu_norm, hu_norm, hneg]; ring))
    have h0 := (Fintype.linearIndependent_iff.mp hli_u) _ hc i; simp at h0

/-- **Trihedral spherical law of cosines criterion in `ℝ³`**: for a closed trihedral cone in
`ℝ³` (`Module.finrank ℝ E = 3`) with ordered face angles `α ≤ β ≤ γ` (`α = angle (e 1) (e 2)`,
`β = angle (e 0) (e 2)`, `γ = angle (e 0) (e 1)`), `ProperCone.innerDual K ≤ K` if and only if
`π / 2 ≤ β` and `Real.cos α ≤ Real.cos β * Real.cos γ`. -/
theorem innerDual_hyperangleCone_le_iff_trihedral_ordered (e : Fin 3 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 3)
    (hαβ : InnerProductGeometry.angle (e 1) (e 2) ≤ InnerProductGeometry.angle (e 0) (e 2))
    (hβγ : InnerProductGeometry.angle (e 0) (e 2) ≤ InnerProductGeometry.angle (e 0) (e 1)) :
    ProperCone.innerDual (hyperangleCone e hli hdim : Set E) ≤ hyperangleCone e hli hdim ↔
      Real.pi / 2 ≤ InnerProductGeometry.angle (e 0) (e 2) ∧
        Real.cos (InnerProductGeometry.angle (e 1) (e 2)) ≤
          Real.cos (InnerProductGeometry.angle (e 0) (e 2)) *
            Real.cos (InnerProductGeometry.angle (e 0) (e 1)) := by
  let u : Fin 3 → E := fun i ↦ ‖e i‖⁻¹ • e i; have hli_u := linearIndependent_unitize e hli
  have hu_cone : hyperangleCone u hli_u hdim = hyperangleCone e hli hdim := by
    apply ProperCone.toPointedCone_injective; rw [hyperangleCone_eq_hull, hyperangleCone_eq_hull]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; exact (PointedCone.hull ℝ (Set.range e)).smul_mem
        (inv_nonneg.mpr (norm_nonneg _)) (PointedCone.subset_hull (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩; rw [show e i = ‖e i‖ • u i from by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hli.ne_zero i))]]
      exact (PointedCone.hull ℝ (Set.range u)).smul_mem (norm_nonneg _)
        (PointedCone.subset_hull (Set.mem_range_self i))
  rw [← hu_cone, innerDual_hyperangleCone_le_iff_dualVec_angle]
  let d_u := hyperangleDualVec u hli_u hdim
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ⟪u i, u j⟫
  obtain ⟨hG_det, hGP⟩ := trihedral_gram_adjugate_identity e hli hdim
  simp_rw [← not_lt (a := Real.pi / 2),
    ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle, not_lt]
  have hcos : ∀ i j : Fin 3, ⟪u i, u j⟫ = Real.cos (InnerProductGeometry.angle (e i) (e j)) := by
    intro i j; dsimp only [u]
    rw [InnerProductGeometry.cos_angle, real_inner_smul_left, real_inner_smul_right]
    field_simp [(norm_ne_zero_iff.mpr (hli.ne_zero i)), (norm_ne_zero_iff.mpr (hli.ne_zero j))]
  let a := Real.cos (InnerProductGeometry.angle (e 1) (e 2))
  let b := Real.cos (InnerProductGeometry.angle (e 0) (e 2))
  let c := Real.cos (InnerProductGeometry.angle (e 0) (e 1))
  have hG_diag : ∀ i : Fin 3, G i i = 1 := fun i ↦ by
    dsimp only [G, u]; rw [Matrix.of_apply, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hli.ne_zero i)), one_pow]
  have h12 : G.det * ⟪d_u 1, d_u 2⟫ = b * c - a := by
    rw [(hGP 1 2).1, show G.adjugate 1 2 = -(G 0 0 * G 1 2) + G 0 2 * G 1 0 from by
      rw [Matrix.adjugate_fin_three]; rfl, hG_diag 0]
    simp only [G, Matrix.of_apply, hcos, InnerProductGeometry.angle_comm (e 1) (e 0), a, b, c]; ring
  have h02 : G.det * ⟪d_u 0, d_u 2⟫ = a * c - b := by
    rw [(hGP 0 2).1, show G.adjugate 0 2 = G 0 1 * G 1 2 - G 0 2 * G 1 1 from by
      rw [Matrix.adjugate_fin_three]; rfl, hG_diag 1]
    simp only [G, Matrix.of_apply, hcos, a, b, c]; ring
  have h01 : G.det * ⟪d_u 0, d_u 1⟫ = a * b - c := by
    rw [(hGP 0 1).1, show G.adjugate 0 1 = -(G 0 1 * G 2 2) + G 0 2 * G 2 1 from by
      rw [Matrix.adjugate_fin_three]; rfl, hG_diag 2]
    simp only [G, Matrix.of_apply, hcos, InnerProductGeometry.angle_comm (e 2) (e 1), a, b, c]; ring
  have hab : b ≤ a := Real.cos_le_cos_of_nonneg_of_le_pi
    (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _) hαβ
  have hbc : c ≤ b := Real.cos_le_cos_of_nonneg_of_le_pi
    (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _) hβγ
  have hcos_lt1 : ∀ {i j : Fin 3}, i ≠ j → Real.cos (InnerProductGeometry.angle (e i) (e j)) < 1 :=
    fun {i j} hij ↦ hcos i j ▸ (abs_lt.mp ((hGP i j).2 hij)).2
  have hβ_le0 : Real.pi / 2 ≤ InnerProductGeometry.angle (e 0) (e 2) ↔ b ≤ 0 := by
    rw [← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
    have hp : 0 < ‖e 0‖⁻¹ * ‖e 2‖⁻¹ := mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 0)))
      (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 2)))
    have hb_eq : b = (‖e 0‖⁻¹ * ‖e 2‖⁻¹) * ⟪e 0, e 2⟫ := by
      dsimp only [b]; rw [← hcos 0 2]; dsimp only [u]
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hb_eq]
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hp.le h, fun h ↦ nonpos_of_mul_nonpos_right h hp⟩
  rw [hβ_le0]; constructor
  · intro hd; have hd12 : 0 ≤ b * c - a := by rw [← h12]; exact mul_nonneg hG_det.le (hd 1 2)
    refine ⟨?_, sub_nonneg.mp hd12⟩; by_contra hb_pos; push Not at hb_pos
    have hc_pos : 0 < c := pos_of_mul_pos_right
      (lt_of_lt_of_le (lt_of_lt_of_le hb_pos hab) (sub_nonneg.mp hd12)) hb_pos.le
    have : b * c < a := (mul_lt_mul_of_pos_right (hcos_lt1 (by decide : (0 : Fin 3) ≠ 2))
      hc_pos).trans_le ((one_mul c).le.trans (hbc.trans hab)); linarith [sub_nonneg.mp hd12]
  · rintro ⟨hb0, habc⟩; have hc0 : c ≤ 0 := hbc.trans hb0
    have hd12 : 0 ≤ ⟪d_u 1, d_u 2⟫ := nonneg_of_mul_nonneg_right (by rw [h12]; linarith) hG_det
    have hd02 : 0 ≤ ⟪d_u 0, d_u 2⟫ := by
      refine nonneg_of_mul_nonneg_right ?_ hG_det; rw [h02]
      rcases le_or_gt a 0 with ha0 | ha0
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos ha0 hc0]
      · have : a * c ≥ b * c ^ 2 := by nlinarith [mul_le_mul_of_nonpos_right habc hc0]
        have : c ^ 2 ≤ 1 := by
          nlinarith [Real.neg_one_le_cos (InnerProductGeometry.angle (e 0) (e 1)),
            hcos_lt1 (by decide : (0 : Fin 3) ≠ 1)]
        nlinarith [hb0]
    have hd01 : 0 ≤ ⟪d_u 0, d_u 1⟫ := nonneg_of_mul_nonneg_right
      (by rw [h01]; nlinarith [hcos_lt1 (by decide : (1 : Fin 3) ≠ 2), hb0]) hG_det
    intro i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      (try exact real_inner_self_nonneg) <;> (try exact hd01) <;> (try exact hd02) <;>
      (try exact hd12) <;> rw [real_inner_comm] <;> first | exact hd01 | exact hd02 | exact hd12

/-- **Non-acute extreme-ray criterion**: if all angles between distinct extreme rays of `K` are
non-acute (`π / 2 ≤ angle (e i) (e j)` for `i ≠ j`), then `ProperCone.innerDual (K : Set E) ≤ K`. -/
theorem innerDual_hyperangleCone_le_of_pi_div_two_le_angle {n : ℕ} (e : Fin n → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n)
    (hnonacute : ∀ i j : Fin n, i ≠ j → Real.pi / 2 ≤ InnerProductGeometry.angle (e i) (e j)) :
    ProperCone.innerDual (hyperangleCone e hli hdim : Set E) ≤ hyperangleCone e hli hdim := by
  have hle0 : ∀ i j : Fin n, i ≠ j → ⟪e i, e j⟫ ≤ 0 := fun i j hij ↦
    InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr (hnonacute i j hij)
  intro v hv; rw [mem_innerDual_hyperangleCone_iff] at hv; rw [mem_hyperangleCone_iff]
  let c : Fin n → ℝ := fun i ↦ (hyperangleBasis e hli hdim).repr v i
  let p : E := ∑ i : Fin n, max (c i) 0 • e i; let q : E := ∑ i : Fin n, max (-c i) 0 • e i
  have hv_eq : v = p - q := by
    rw [← sum_hyperangleBasis_repr_smul e hli hdim v]; dsimp only [p, q, c]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← sub_smul]
    congr 1; rcases le_total ((hyperangleBasis e hli hdim).repr v i) 0 with h | h <;> simp [h]
  have hvq : 0 ≤ ⟪v, q⟫ := by
    rw [inner_sum]; exact Finset.sum_nonneg fun i _ ↦ by
      rw [real_inner_smul_right]; exact mul_nonneg (le_max_right _ _) (hv i)
  have hpq : ⟪p, q⟫ ≤ 0 := by
    rw [sum_inner]; refine Finset.sum_nonpos fun i _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    rcases eq_or_ne i j with rfl | hij
    · rw [show max (c i) 0 * max (-c i) 0 = 0 from by
        rcases le_total (c i) 0 with h | h <;> simp [h], zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        (hle0 i j hij)
  have hq0 : q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by
    rw [hv_eq, inner_sub_left, real_inner_self_eq_norm_sq] at hvq; linarith) (sq_nonneg _)))
  intro i; exact neg_nonpos.mp ((le_max_left (-c i) 0).trans_eq
    ((Fintype.linearIndependent_iff.mp hli) (fun j ↦ max (-c j) 0) hq0 i))

/-- **Corollary on stationary sets**: for `2 ≤ n`, if all pairwise angles between distinct extreme
rays of `K` are non-acute, then `stationaryPointSet K = interior K`. -/
theorem stationaryPointSet_eq_interior_of_pi_div_two_le_angle {n : ℕ} (hn : 2 ≤ n)
    (e : Fin n → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = n)
    [MeasurableSpace E] [BorelSpace E]
    (hnonacute : ∀ i j : Fin n, i ≠ j → Real.pi / 2 ≤ InnerProductGeometry.angle (e i) (e j)) :
    stationaryPointSet (hyperangleCone e hli hdim) =
      interior (hyperangleCone e hli hdim : Set E) :=
  stationaryPointSet_eq_interior_of_innerDual_le hn e hli hdim
    (innerDual_hyperangleCone_le_of_pi_div_two_le_angle e hli hdim hnonacute)

end DualityAndProposition3

/-! ### Concrete witnesses in $\mathbb{R}^3$ -/

section ConcreteWitnesses

/-- Three-dimensional Euclidean ambient space for concrete hyperangle witnesses. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
lemma e3_finrank : Module.finrank ℝ E3 = 3 := by simp
/-- Standard orthonormal basis vectors of `E3`. -/
noncomputable def stdBasis3 : Fin 3 → E3 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
lemma linearIndependent_stdBasis3 : LinearIndependent ℝ stdBasis3 :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [stdBasis3, Pi.single_apply] using congrFun (congrArg WithLp.ofLp hc) i

/-- Standard orthant witness in `ℝ³`: orthocentric cap, `H = M`, `K^* ≤ K`, and `S = int K`. -/
theorem witness_stdOrthant_three :
    let K := hyperangleCone stdBasis3 linearIndependent_stdBasis3 e3_finrank
    let b : E3 := WithLp.toLp 2 ![1, 1, 1]
    ∃ hb : b ∈ K.strictDualCone,
      (hyperangleCapSimplex stdBasis3 linearIndependent_stdBasis3 e3_finrank hb).IsOrthocentric ∧
      Convex.orthProjOriginHyperplane b =
        (hyperangleSectionSimplex (by omega : 1 ≤ 3) stdBasis3 linearIndependent_stdBasis3
          e3_finrank hb).mongePoint ∧
      ProperCone.innerDual (K : Set E3) ≤ K ∧
      stationaryPointSet K = interior (K : Set E3) := by
  let K := hyperangleCone stdBasis3 linearIndependent_stdBasis3 e3_finrank
  let b : E3 := WithLp.toLp 2 ![1, 1, 1]
  have hb : b ∈ K.strictDualCone := (mem_strictDualCone_hyperangleCone_iff _ _ _).mpr fun i ↦ by
    fin_cases i <;> simp [b, stdBasis3, EuclideanSpace.inner_single_right]
  have horth : (hyperangleCapSimplex stdBasis3 linearIndependent_stdBasis3
      e3_finrank hb).IsOrthocentric := by
    rw [Affine.Simplex.isOrthocentric_iff_forall_inner_vsub_eq_zero]; intro i j k l hik hil hjk hjl
    let v : Fin 4 → E3 := ![(0 : E3), stdBasis3 0, stdBasis3 1, stdBasis3 2]
    have hr1 : ∀ r : Fin 3, ⟪b, stdBasis3 r⟫ = 1 := fun r ↦ by
      fin_cases r <;> simp [b, stdBasis3, EuclideanSpace.inner_single_right]
    have hpt : ∀ m : Fin 4,
        (hyperangleCapSimplex stdBasis3 linearIndependent_stdBasis3 e3_finrank hb).points m =
          v m := fun m ↦ by
      fin_cases m
      · rfl
      · exact show hyperangleRayPoint stdBasis3 b 0 = _ by simp [v, hyperangleRayPoint_def, hr1 0]
      · exact show hyperangleRayPoint stdBasis3 b 1 = _ by simp [v, hyperangleRayPoint_def, hr1 1]
      · exact show hyperangleRayPoint stdBasis3 b 2 = _ by simp [v, hyperangleRayPoint_def, hr1 2]
    have hinner : ∀ r s : Fin 4,
        ⟪v r, v s⟫ = if r = 0 ∨ s = 0 then 0 else if r = s then 1 else 0 := fun r s ↦ by
      fin_cases r <;> fin_cases s <;> simp [v, stdBasis3, EuclideanSpace.inner_single_right]
    simp_rw [hpt, vsub_eq_sub, inner_sub_left, inner_sub_right, hinner]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      (try exact False.elim (hik (by decide))) <;> (try exact False.elim (hil (by decide))) <;>
      (try exact False.elim (hjk (by decide))) <;> (try exact False.elim (hjl (by decide))) <;> simp
  have hdual := innerDual_hyperangleCone_le_of_pi_div_two_le_angle stdBasis3
    linearIndependent_stdBasis3 e3_finrank fun i j hij ↦
      InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp (le_of_eq (by
        fin_cases i <;> fin_cases j <;> (try exact False.elim (hij (by decide))) <;>
          simp [stdBasis3, EuclideanSpace.inner_single_right]))
  exact ⟨hb, horth, (remark_isOrthocentric_cap (le_refl 3) stdBasis3 linearIndependent_stdBasis3
    e3_finrank (A := (1 / 3 : ℝ) • b) hb (by rw [Convex.mem_coneHyperplane,
      real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]; norm_num [b]) horth).2.1,
    hdual, stationaryPointSet_eq_interior_of_innerDual_le (by omega)
      stdBasis3 linearIndependent_stdBasis3 e3_finrank hdual⟩

/-- Three pairwise acute generator rays in `E3`. -/
noncomputable def acuteRays3 : Fin 3 → E3
  | 0 => WithLp.toLp 2 ![1, 1, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 1]
  | 2 => WithLp.toLp 2 ![0, 1, 1]

lemma linearIndependent_acuteRays3 : LinearIndependent ℝ acuteRays3 := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h0 := congrFun (congrArg WithLp.ofLp hc) 0; have h1 := congrFun (congrArg WithLp.ofLp hc) 1
  have h2 := congrFun (congrArg WithLp.ofLp hc) 2
  simp [Fin.sum_univ_three, acuteRays3] at h0 h1 h2; fin_cases i <;> dsimp <;> linarith

/-- Acute trihedral cone witness: `A ∈ frontier K`, unique minimizer `e₀`, and strict inclusion
`interior K ⊂ stationaryPointSet K`. -/
theorem witness_acuteTrihedral_three :
    let K := hyperangleCone acuteRays3 linearIndependent_acuteRays3 e3_finrank
    let A : E3 := ((3 - 1 : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase (0 : Fin 3),
      (⟪acuteRays3 0, acuteRays3 j⟫)⁻¹ • acuteRays3 j
    A ∈ frontier (K : Set E3) ∧
      (∀ b ∈ admissibleVectors K A,
        IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b → b = acuteRays3 0) ∧
      interior (K : Set E3) ⊂ stationaryPointSet K := by
  have hres := exists_frontier_unique_min_of_acute_ray (by omega : 2 ≤ 3) acuteRays3
    linearIndependent_acuteRays3 e3_finrank 0 fun j hj ↦ by
      rw [← not_le, ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle, not_le]
      fin_cases j
      · exact False.elim (hj rfl)
      all_goals simp [acuteRays3, PiLp.inner_apply, Fin.sum_univ_three]
  exact ⟨hres.1, hres.2.2.2.1, hres.2.2.2.2.2⟩

/-- Negative witness for trihedral duality: on `acuteRays3`, `¬ (ProperCone.innerDual K ≤ K)`. -/
theorem witness_acuteTrihedral_not_innerDual_le : ¬ ProperCone.innerDual
      (hyperangleCone acuteRays3 linearIndependent_acuteRays3 e3_finrank : Set E3) ≤
    hyperangleCone acuteRays3 linearIndependent_acuteRays3 e3_finrank := fun hle ↦
  witness_acuteTrihedral_three.2.2.ne.symm (stationaryPointSet_eq_interior_of_innerDual_le
    (by omega : 2 ≤ 3) acuteRays3 linearIndependent_acuteRays3 e3_finrank hle)
end ConcreteWitnesses

end Papers.arxiv_2502_19381
