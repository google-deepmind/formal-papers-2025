/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyu Li, Zhigang Wang, "Combinatorial
   Calabi flow for ideal circle pattern", arXiv:2501.01678v2, https://arxiv.org/abs/2501.01678,
   DOI: https://doi.org/10.1007/s12220-025-01993-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01678.HyperbolicCalabiFlow

import Papers.arxiv_2501_01678.BobenkoSpringborn
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Combinatorial Calabi Flow in Euclidean Background Geometry & Main Theorem 1 (Section 4)

This module formalizes Section 4, the combined Main Theorem 1, and concrete
non-stationary tetrahedron witnesses for Shengyu Li and Zhigang Wang, *Combinatorial Calabi flow
for ideal circle pattern* (`arXiv:2501.01678v2`), under standard Lean axioms:

1. **Euclidean Calabi flow in $u$- and $r$-coordinates (Eq. (4.1) & Eq. (1.5))**:
   - `euclidCalabiFieldU`, `euclidCurvaturePartialR`, `euclidCalabiFieldR`, coordinate equivalence
     `isGlobalForwardODESol_euclidCalabiFieldR_iff`, and invariance of the constant-sum hyperplane
     $\Upsilon_d = \{u \in \mathbb{R}^V \mid \sum_{i \in V} u_i = d\}$
     (`sum_euclidCalabiFieldU_eq_zero`, `euclidCalabiFlowU_mem_hyperplane`).
2. **Euclidean potential $\Psi^E$, Lyapunov function $\Lambda^E$, Lemma 8, &
   scale-invariance sharpness**:
   - `euclidCalabiPsi`, `euclidCalabiLambda`, global convexity `convexOn_univ_euclidCalabiLambda`,
     compact hyperplane sublevels `isCompact_euclidCalabiLambda_sublevel`, Lemma 8 on $\Upsilon_d$
     (`tendsto_euclidCalabiLambda_atTop_on_hyperplane`), and scale-invariance sharpness
     `euclidCalabiLambda_add_const_eq_zero` showing $\Lambda^E(u^* + s\mathbf{1}) = 0$ along the
     unbounded scaling line in ambient $\mathbb{R}^V$.
3. **Long-time existence & exponential convergence (Theorem 4 & Theorem 1)**:
   - `euclidCalabiEnergy`, `euclidCalabiFlowU_global_exp_convergence`,
     `euclidCalabiFlowR_global_exp_convergence`, combined Theorem 1
     `combinatorial_calabi_flow_ideal_circle_pattern`, and concrete non-stationary flow witnesses
     on `tetrahedronSurface` (`tetrahedron_hyperCalabiFlow_witness`,
     `tetrahedron_euclidCalabiFlow_witness`).

## Main declarations

* `Papers.arxiv_2501_01678.euclidCalabiFieldU`,
  `Papers.arxiv_2501_01678.euclidCurvaturePartialR`,
  `Papers.arxiv_2501_01678.euclidCalabiFieldR`,
  `Papers.arxiv_2501_01678.isGlobalForwardODESol_euclidCalabiFieldR_iff`,
  `Papers.arxiv_2501_01678.sum_euclidCalabiFieldU_eq_zero`,
  `Papers.arxiv_2501_01678.euclidCalabiFlowU_mem_hyperplane`
* `Papers.arxiv_2501_01678.euclidCalabiPsi`,
  `Papers.arxiv_2501_01678.euclidCalabiLambda`,
  `Papers.arxiv_2501_01678.isCompact_euclidCalabiLambda_sublevel`,
  `Papers.arxiv_2501_01678.tendsto_euclidCalabiLambda_atTop_on_hyperplane`,
  `Papers.arxiv_2501_01678.euclidCalabiLambda_add_const_eq_zero`
* `Papers.arxiv_2501_01678.euclidCalabiEnergy`,
  `Papers.arxiv_2501_01678.euclidCalabiFlowU_global_exp_convergence`,
  `Papers.arxiv_2501_01678.euclidCalabiFlowR_global_exp_convergence`,
  `Papers.arxiv_2501_01678.combinatorial_calabi_flow_ideal_circle_pattern`,
  `Papers.arxiv_2501_01678.tetrahedron_hyperCalabiFlow_witness`,
  `Papers.arxiv_2501_01678.tetrahedron_euclidCalabiFlow_witness`

## Source correspondence

Read against `ideal-circle-pattern.tex` (`arXiv:2501.01678v2`):
* Section 1.3, Eq. (1.4), Eq. (1.5), and Theorem 1:
  `euclidCalabiFieldR`, `euclidCalabiFlowR_global_exp_convergence`,
  `combinatorial_calabi_flow_ideal_circle_pattern`.
* Section 4.1, flow Eq. (4.1), hyperplane invariance, and Lemma 8:
  `euclidCalabiFieldU`, `isGlobalForwardODESol_euclidCalabiFieldR_iff`,
  `sum_euclidCalabiFieldU_eq_zero`, `euclidCalabiFlowU_mem_hyperplane`, `euclidCalabiPsi`,
  `euclidCalabiLambda`, `tendsto_euclidCalabiLambda_atTop_on_hyperplane`,
  `euclidCalabiLambda_add_const_eq_zero`.
* Section 4.2, Theorem 4: `euclidCalabiEnergy`,
  `euclidCalabiFlowU_global_exp_convergence`.
-/

public section

namespace Papers.arxiv_2501_01678

open DiscreteConformal Filter ODE Set
open scoped ContDiff Matrix Topology

/-! ### 1. Euclidean Calabi Flow Vector Fields, Coordinate Equivalence, and Hyperplane Invariance -/

section EuclideanFlowSetup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Euclidean combinatorial Calabi flow vector field in logarithmic coordinates $u \in \mathbb{R}^V$
(Eq. (4.1)):
$v_i^E(u) = \sum_{j \in V} (k_j - K_j^E(u)) \frac{\partial K_j^E}{\partial u_i}(u)$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidCalabiFieldU (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) : V → ℝ :=
  fun i ↦ ∑ j : V, (k j - euclidIdealCurvatureU T Θ u j) * euclidIdealJacobian T Θ u j i

lemma euclidCalabiFieldU_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u : V → ℝ) :
    euclidCalabiFieldU T Θ k u =
      fun i ↦ ∑ j : V, (k j - euclidIdealCurvatureU T Θ u j) * euclidIdealJacobian T Θ u j i := by
  rfl

@[simp, grind =]
lemma euclidCalabiFieldU_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) (i : V) :
    euclidCalabiFieldU T Θ k u i =
      ∑ j : V, (k j - euclidIdealCurvatureU T Θ u j) * euclidIdealJacobian T Θ u j i := by rfl

/-- Partial derivative $\frac{\partial K_j^E}{\partial r_i}(r)$ of the Euclidean curvature map in
positive radius coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def euclidCurvaturePartialR (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (r : V → ℝ) (j i : V) : ℝ :=
  deriv (fun x ↦ euclidIdealCurvature T Θ (Function.update r i x) j) (r i)

lemma euclidCurvaturePartialR_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (r : V → ℝ) (j i : V) :
    euclidCurvaturePartialR T Θ r j i =
      deriv (fun x ↦ euclidIdealCurvature T Θ (Function.update r i x) j) (r i) := by rfl

/-- Euclidean combinatorial Calabi flow vector field in positive radius coordinates
$r \in \mathbb{R}_+^V$ (Eq. (1.5)):
$\frac{dr_i}{dt} = \sum_{j \in V} (k_j - K_j^E(r)) \frac{\partial K_j^E}{\partial r_i}(r) r_i^2$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidCalabiFieldR (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k r : V → ℝ) : V → ℝ :=
  fun i ↦ ∑ j : V,
    (k j - euclidIdealCurvature T Θ r j) * euclidCurvaturePartialR T Θ r j i * r i ^ 2

lemma euclidCalabiFieldR_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k r : V → ℝ) :
    euclidCalabiFieldR T Θ k r = fun i ↦ ∑ j : V,
      (k j - euclidIdealCurvature T Θ r j) * euclidCurvaturePartialR T Θ r j i * r i ^ 2 := by rfl

@[simp, grind =]
lemma euclidCalabiFieldR_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k r : V → ℝ) (i : V) :
    euclidCalabiFieldR T Θ k r i = ∑ j : V,
      (k j - euclidIdealCurvature T Θ r j) * euclidCurvaturePartialR T Θ r j i * r i ^ 2 := by rfl

/-- Coordinate derivative identity $\frac{\partial K_j^E}{\partial r_i}(r) =
\frac{1}{r_i} L^E_{ji}(\log r)$ for $r \in \mathbb{R}_+^V$. -/
theorem hasDerivAt_euclidIdealCurvature_coord {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {r : V → ℝ} (hr : r ∈ RadiusDom V) (j i : V) :
    HasDerivAt (fun x ↦ euclidIdealCurvature T Θ (Function.update r i x) j)
      (euclidIdealJacobian T Θ (euclidSurfaceUOfRadius r) j i / r i) (r i) := by
  have hr_pos : ∀ v, 0 < r v := mem_radiusDom_iff.mp hr
  set u := euclidSurfaceUOfRadius r
  let ei : V → ℝ := Pi.single i (1 : ℝ)
  have hupd : ∀ x : ℝ, euclidSurfaceUOfRadius (Function.update r i x) =
      u + (Real.log x - u i) • ei := fun x ↦ by
    ext v
    by_cases hvi : v = i
    · subst hvi; simp [u, ei, euclidSurfaceUOfRadius_apply]
    · simp [u, ei, euclidSurfaceUOfRadius_apply, hvi]
  have hcurve : HasDerivAt (fun x : ℝ ↦ u + (Real.log x - u i) • ei)
      ((1 / r i) • ei) (r i) := by
    have h1 := ((hasDerivAt_euclidUOfRadius (hr_pos i)).sub_const (u i)).smul_const ei
    simpa using h1.const_add u
  have hcur_eq : u + (Real.log (r i) - u i) • ei = u := by
    simp [u, ei, euclidSurfaceUOfRadius_apply]
  have hfd : HasFDerivAt (fun w : V → ℝ ↦ euclidIdealCurvatureU T Θ w j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).comp
        (euclidIdealJacobian T Θ u).toLin'.toContinuousLinearMap)
      (u + (Real.log (r i) - u i) • ei) := by
    rw [hcur_eq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt.comp u
      (hasFDerivAt_euclidIdealCurvatureU hΘ u)
  have hcomp := hfd.comp_hasDerivAt (r i) hcurve
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def]; rw [euclidIdealCurvature_def, hupd x]
  · simp [ei, Matrix.toLin'_apply, div_eq_inv_mul]

/-- Explicit formula for `euclidCurvaturePartialR` on `RadiusDom V`. -/
theorem euclidCurvaturePartialR_eq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {r : V → ℝ} (hr : r ∈ RadiusDom V) (j i : V) :
    euclidCurvaturePartialR T Θ r j i =
      euclidIdealJacobian T Θ (euclidSurfaceUOfRadius r) j i / r i :=
  (hasDerivAt_euclidIdealCurvature_coord hΘ hr j i).deriv

/-- Relation between the $r$-coordinate flow field Eq. (1.5) and the $u$-coordinate flow field
Eq. (4.1): $v_i^{E,r}(r) = r_i\, v_i^{E,u}(\log r)$. -/
theorem euclidCalabiFieldR_eq_mul_radius {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r : V → ℝ} (hr : r ∈ RadiusDom V) (i : V) :
    euclidCalabiFieldR T Θ k r i =
      euclidCalabiFieldU T Θ k (euclidSurfaceUOfRadius r) i * r i := by
  have hri : r i ≠ 0 := (mem_radiusDom_iff.mp hr i).ne'
  rw [euclidCalabiFieldR_apply, euclidCalabiFieldU_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclidCurvaturePartialR_eq hΘ hr j i, euclidIdealCurvature_def]
  field_simp [hri]

/-- Pushforward of a global solution of the $r$-coordinate flow Eq. (1.5) to the
$u$-coordinate flow Eq. (4.1). -/
theorem euclidCalabiFieldU_sol_of_fieldR {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r₀ : V → ℝ} {r : ℝ → V → ℝ}
    (hr_sol : IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V) r₀ r) :
    IsGlobalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ
      (euclidSurfaceUOfRadius r₀) (fun t ↦ euclidSurfaceUOfRadius (r t)) := by
  rw [isGlobalForwardODESol_iff] at hr_sol ⊢
  obtain ⟨h0, hmem, hderiv⟩ := hr_sol
  refine ⟨by rw [h0], fun _ _ ↦ Set.mem_univ _, fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  have hri_pos : 0 < r t i := mem_radiusDom_iff.mp (hmem t ht) i
  have hcoord := hasDerivWithinAt_pi.mp (hderiv t ht) i
  have hcomp := (hasDerivAt_euclidUOfRadius hri_pos).comp_hasDerivWithinAt t hcoord
  refine hcomp.congr_deriv ?_
  rw [euclidCalabiFieldR_eq_mul_radius hΘ (hmem t ht) i]
  field_simp [hri_pos.ne']

/-- Pushforward of a global solution of the $u$-coordinate flow Eq. (4.1) to the
$r$-coordinate flow Eq. (1.5). -/
theorem euclidCalabiFieldR_sol_of_fieldU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ : V → ℝ} {u : ℝ → V → ℝ}
    (hu_sol : IsGlobalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ u₀ u) :
    IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V)
      (euclidSurfaceRadiusOfU u₀) (fun t ↦ euclidSurfaceRadiusOfU (u t)) := by
  rw [isGlobalForwardODESol_iff] at hu_sol ⊢
  obtain ⟨h0, _, hderiv⟩ := hu_sol
  have hr_mem : ∀ t ∈ Ici (0 : ℝ), euclidSurfaceRadiusOfU (u t) ∈ RadiusDom V :=
    fun t _ ↦ mem_radiusDom_iff.mpr fun i ↦ euclidSurfaceRadiusOfU_pos (u t) i
  refine ⟨by rw [h0], hr_mem, fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  have hcoord := hasDerivWithinAt_pi.mp (hderiv t ht) i
  have hcomp := (hasDerivAt_euclidRadiusOfU (u t i)).comp_hasDerivWithinAt t hcoord
  refine hcomp.congr_deriv ?_
  simp only [euclidCalabiFieldR_eq_mul_radius hΘ (hr_mem t ht) i,
    euclidSurfaceUOfRadius_euclidSurfaceRadiusOfU (u t), euclidSurfaceRadiusOfU_apply]
  ring

/-- Exact trajectory equivalence between the Euclidean Calabi flow Eq. (1.5) in radius
coordinates and Eq. (4.1) in logarithmic coordinates on $[0, \infty)$. -/
theorem isGlobalForwardODESol_euclidCalabiFieldR_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r₀ : V → ℝ} (hr₀ : r₀ ∈ RadiusDom V) {r : ℝ → V → ℝ}
    (hr_dom : ∀ t ∈ Ici (0 : ℝ), r t ∈ RadiusDom V) :
    IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V) r₀ r ↔
      IsGlobalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ
        (euclidSurfaceUOfRadius r₀) (fun t ↦ euclidSurfaceUOfRadius (r t)) := by
  constructor
  · exact euclidCalabiFieldU_sol_of_fieldR hΘ
  · intro hu_sol
    have hr_base := euclidCalabiFieldR_sol_of_fieldU hΘ hu_sol
    rw [euclidSurfaceRadiusOfU_euclidSurfaceUOfRadius (mem_radiusDom_iff.mp hr₀)] at hr_base
    exact hr_base.congr fun t ht ↦
      (euclidSurfaceRadiusOfU_euclidSurfaceUOfRadius
        (mem_radiusDom_iff.mp (hr_dom t ht))).symm

lemma euclidCalabiFieldU_eq_neg_mulVec (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) :
    euclidCalabiFieldU T Θ k u =
      -(euclidIdealJacobian T Θ u).mulVec (fun j ↦ euclidIdealCurvatureU T Θ u j - k j) := by
  ext i
  simp only [euclidCalabiFieldU_apply, Pi.neg_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(euclidIdealJacobian_isSymm T Θ u).apply j i]
  ring

/-- Zero-sum conservation property $\sum_{i \in V} \frac{du_i}{dt} = 0$ of the Euclidean Calabi
flow vector field (Section 4.1). -/
theorem sum_euclidCalabiFieldU_eq_zero (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) :
    ∑ i : V, euclidCalabiFieldU T Θ k u i = 0 := by
  simp only [euclidCalabiFieldU_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  have h1 := congrFun (euclidIdealJacobian_mulVec_one T Θ u) j
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at h1
  rw [h1, mul_zero]

private lemma local_sol_mem_euclidHyperplane {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    {k u₀ : V → ℝ} {T_end : ℝ} {x : ℝ → V → ℝ}
    (hx : IsLocalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ u₀ T_end x) :
    ∀ t ∈ Icc 0 T_end, x t ∈ euclidHyperplane V (∑ i : V, u₀ i) := by
  let sumCLM : (V → ℝ) →L[ℝ] ℝ :=
    ∑ i : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  have hcont : ContinuousOn (fun s ↦ sumCLM (x s)) (Icc 0 T_end) :=
    sumCLM.continuous.comp_continuousOn hx.continuousOn
  have hderiv : ∀ s ∈ Ico 0 T_end, HasDerivWithinAt (fun s ↦ sumCLM (x s)) 0 (Ici s) s :=
    fun s hs ↦ by
      refine (sumCLM.hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici hs)).congr_deriv ?_
      simp only [sumCLM, sum_apply, ContinuousLinearMap.proj_apply]
      exact sum_euclidCalabiFieldU_eq_zero T Θ k (x s)
  intro t ht
  rw [mem_euclidHyperplane_iff]
  have heq := constant_of_has_deriv_right_zero hcont hderiv t ht
  simpa [sumCLM, sum_apply, hx.apply_zero] using heq

/-- Invariance of $\Upsilon_{d_0} = \{u \in \mathbb{R}^V \mid \sum_{i \in V} u_i = \sum_i u_0(i)\}$
along any global forward solution of Eq. (4.1) (Section 4.1). -/
theorem euclidCalabiFlowU_mem_hyperplane {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    {k u₀ : V → ℝ} {u : ℝ → V → ℝ}
    (hu_sol : IsGlobalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t ∈ euclidHyperplane V (∑ i : V, u₀ i) :=
  local_sol_mem_euclidHyperplane (hu_sol.restrict_Icc ht) t ⟨ht, le_rfl⟩

open scoped Matrix.Norms.Elementwise in
/-- $C^\infty$ smoothness of `euclidCalabiFieldU` on $\mathbb{R}^V$. -/
theorem contDiff_euclidCalabiFieldU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k : V → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (euclidCalabiFieldU T Θ k) := by
  refine contDiff_pi.mpr fun i ↦ ContDiff.sum fun j _ ↦ ?_
  have hK := contDiff_pi.mp (contDiff_euclidIdealCurvatureU hΘ (n := n)) j
  have hJ := contDiff_pi.mp (contDiff_pi.mp (contDiff_euclidIdealJacobian hΘ (n := n)) j) i
  exact (contDiff_const.sub hK).mul hJ

/-- `euclidCalabiFieldU` is locally Lipschitz on $\mathbb{R}^V$. -/
theorem locallyLipschitzOn_univ_euclidCalabiFieldU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k : V → ℝ) :
    LocallyLipschitzOn Set.univ (euclidCalabiFieldU T Θ k) :=
  (contDiff_euclidCalabiFieldU hΘ k (n := 1)).locallyLipschitz.locallyLipschitzOn

end EuclideanFlowSetup

/-! ### 2. Euclidean Potential, Lyapunov Function, Lemma 8, and Sharpness -/

section EuclideanLyapunov

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Euclidean Calabi potential $\Psi^E(u) = \int_{u_0}^u \sum_{i \in V} (K_i^E - k_i)\,du_i$
(Section 4.1). -/
@[nolint defsWithUnderscore]
noncomputable def euclidCalabiPsi (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u : V → ℝ) : ℝ :=
  euclidCalabiPotential T (fun e ↦ Real.cos (Θ e)) k u₀ u

lemma euclidCalabiPsi_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u₀ u : V → ℝ) :
    euclidCalabiPsi T Θ k u₀ u = euclidCalabiPotential T (fun e ↦ Real.cos (Θ e)) k u₀ u := by rfl

@[simp, grind =]
lemma euclidCalabiPsi_self (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u₀ : V → ℝ) :
    euclidCalabiPsi T Θ k u₀ u₀ = 0 :=
  euclidCalabiPotential_self T (fun e ↦ Real.cos (Θ e)) k u₀

/-- Euclidean Lyapunov function $\Lambda^E(u) = \Psi^E(u) - \Psi^E(u^*)$ (Section 4.1). -/
@[nolint defsWithUnderscore]
noncomputable def euclidCalabiLambda (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u_star u : V → ℝ) : ℝ :=
  euclidCalabiPsi T Θ k u₀ u - euclidCalabiPsi T Θ k u₀ u_star

lemma euclidCalabiLambda_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u_star u : V → ℝ) :
    euclidCalabiLambda T Θ k u₀ u_star u =
      euclidCalabiPsi T Θ k u₀ u - euclidCalabiPsi T Θ k u₀ u_star := by rfl

@[simp, grind =]
lemma euclidCalabiLambda_self (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u_star : V → ℝ) :
    euclidCalabiLambda T Θ k u₀ u_star u_star = 0 :=
  sub_self _

/-- Fréchet derivative of `euclidCalabiPsi` on $\mathbb{R}^V$. -/
theorem hasFDerivAt_euclidCalabiPsi {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k u₀ u : V → ℝ) :
    HasFDerivAt (euclidCalabiPsi T Θ k u₀)
      (euclidCurvatureForm T (fun e ↦ Real.cos (Θ e)) k u) u :=
  hasFDerivAt_euclidCalabiPotential
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) k u₀ u

/-- Fréchet derivative of `euclidCalabiLambda` on $\mathbb{R}^V$. -/
theorem hasFDerivAt_euclidCalabiLambda {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k u₀ u_star u : V → ℝ) :
    HasFDerivAt (euclidCalabiLambda T Θ k u₀ u_star)
      (euclidCurvatureForm T (fun e ↦ Real.cos (Θ e)) k u) u :=
  (hasFDerivAt_euclidCalabiPsi hΘ k u₀ u).sub_const _

/-- Vanishing of the Fréchet derivative of `euclidCalabiLambda` at any $u^*$ with $K^E(u^*) = k$. -/
theorem hasFDerivAt_euclidCalabiLambda_zero {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u₀ : V → ℝ) {k u_star : V → ℝ}
    (hk_eq : euclidIdealCurvatureU T Θ u_star = k) :
    HasFDerivAt (euclidCalabiLambda T Θ k u₀ u_star) (0 : (V → ℝ) →L[ℝ] ℝ) u_star := by
  refine (hasFDerivAt_euclidCalabiLambda hΘ k u₀ u_star u_star).congr_fderiv ?_
  ext h
  simp [euclidCurvatureForm_apply, ← euclidIdealCurvatureU_apply, hk_eq]

/-- Global convexity of `euclidCalabiPsi` on $\mathbb{R}^V$. -/
theorem convexOn_univ_euclidCalabiPsi {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k u₀ : V → ℝ) :
    ConvexOn ℝ Set.univ (euclidCalabiPsi T Θ k u₀) := by
  refine ⟨convex_univ, fun y _ x _ a b ha hb hab ↦ ?_⟩
  let v : V → ℝ := x - y
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ y + t • v) v s := fun s ↦
    (((hasDerivAt_id s).smul_const v).const_add y).congr_deriv (by simp)
  have hc1d : ConvexOn ℝ Set.univ (fun t : ℝ ↦ euclidCalabiPsi T Θ k u₀ (y + t • v)) := by
    have hd1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ euclidCalabiPsi T Θ k u₀ (y + t • v))
        (euclidCurvatureForm T (fun e ↦ Real.cos (Θ e)) k (y + s • v) v) s := fun s ↦
      (hasFDerivAt_euclidCalabiPsi hΘ k u₀ (y + s • v)).comp_hasDerivAt s (hline s)
    have hd2 : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ euclidCurvatureForm T (fun e ↦ Real.cos (Θ e)) k (y + s • v) v)
        (dotProduct v ((euclidIdealJacobian T Θ (y + t • v)).mulVec v)) t := fun t ↦ by
      have hcurv_d :=
        (hasFDerivAt_euclidIdealCurvatureU hΘ (y + t • v)).comp_hasDerivAt t (hline t)
      have hcomp : ∀ i : V, HasDerivAt
          (fun s : ℝ ↦ (euclidIdealCurvatureU T Θ (y + s • v) i - k i) * v i)
          (((euclidIdealJacobian T Θ (y + t • v)).mulVec v i) * v i) t := fun i ↦
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          i).hasFDerivAt.comp_hasDerivAt t hcurv_d).sub_const (k i)).mul_const (v i)).congr_deriv
          (by simp [Matrix.toLin'_apply])
      simp_rw [euclidCurvatureForm_apply, ← euclidIdealCurvatureU_apply]
      exact (HasDerivAt.fun_sum fun i _ ↦ hcomp i).congr_deriv
        (by simp [dotProduct, mul_comm])
    have hev : deriv (fun s : ℝ ↦ euclidCalabiPsi T Θ k u₀ (y + s • v)) =
        fun s : ℝ ↦ euclidCurvatureForm T (fun e ↦ Real.cos (Θ e)) k (y + s • v) v :=
      funext fun s ↦ (hd1 s).deriv
    refine convexOn_of_deriv2_nonneg' convex_univ
      (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt)
      (by rw [hev]; exact fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ ?_
    change 0 ≤ deriv (deriv (fun s : ℝ ↦ euclidCalabiPsi T Θ k u₀ (y + s • v))) t
    rw [hev, (hd2 t).deriv]
    have hpsd := euclidIdealJacobian_posSemidef hΘ (y + t • v)
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  simpa [smul_eq_mul, v, show y + b • (x - y) = a • y + b • x by
    rw [show a = 1 - b by linarith]; module] using
    hc1d.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab

/-- Global convexity of `euclidCalabiLambda` on $\mathbb{R}^V$. -/
theorem convexOn_univ_euclidCalabiLambda {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k u₀ u_star : V → ℝ) :
    ConvexOn ℝ Set.univ (euclidCalabiLambda T Θ k u₀ u_star) := by
  rw [show euclidCalabiLambda T Θ k u₀ u_star =
      fun u ↦ euclidCalabiPsi T Θ k u₀ u + (-euclidCalabiPsi T Θ k u₀ u_star) from
    funext fun _ ↦ sub_eq_add_neg _ _]
  exact (convexOn_univ_euclidCalabiPsi hΘ k u₀).add_const _

/-- Strict convexity of `euclidCalabiLambda` restricted to any constant-sum hyperplane
$\Upsilon_d = \{u \in \mathbb{R}^V \mid \sum_{i \in V} u_i = d\}$. -/
theorem strictConvexOn_euclidCalabiLambda_on_hyperplane {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) (k u₀ u_star : V → ℝ) (d : ℝ) :
    StrictConvexOn ℝ (euclidHyperplane V d) (euclidCalabiLambda T Θ k u₀ u_star) := by
  rw [euclidHyperplane_def, show euclidCalabiLambda T Θ k u₀ u_star =
      fun u ↦ euclidCalabiPotential T (fun e ↦ Real.cos (Θ e)) k u₀ u +
        (-euclidCalabiPsi T Θ k u₀ u_star) from
    funext fun _ ↦ sub_eq_add_neg _ _]
  exact (strictConvexOn_euclidCalabiPotential_on_hyperplane
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) k u₀ d).add_const _

/-- Compactness of every sublevel set $\{u \in \Upsilon_d \mid \Lambda^E(u) \le C\}$ on the
constant-sum hyperplane $\Upsilon_d$. -/
theorem isCompact_euclidCalabiLambda_sublevel {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u₀ : V → ℝ) {k u_star : V → ℝ} {d : ℝ}
    (hu_star : u_star ∈ euclidHyperplane V d) (hk_eq : euclidIdealCurvatureU T Θ u_star = k)
    (C : ℝ) :
    IsCompact {u ∈ euclidHyperplane V d | euclidCalabiLambda T Θ k u₀ u_star u ≤ C} := by
  have hsum_star := mem_euclidHyperplane_iff.mp hu_star
  have hset : {u ∈ euclidHyperplane V d | euclidCalabiLambda T Θ k u₀ u_star u ≤ C} =
      {u : V → ℝ | u - u_star ∈ zeroSumSubspace V ∧
        euclidCalabiLambda T Θ k u₀ u_star u ≤ C} := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_euclidHyperplane_iff,
      mem_zeroSumSubspace_iff, Pi.sub_apply, Finset.sum_sub_distrib, hsum_star, sub_eq_zero]
  rw [hset]
  have hsub : Metric.ball u_star 1 ∩ {u : V → ℝ | u - u_star ∈ zeroSumSubspace V} ⊆
      euclidHyperplane V d := fun u hu ↦ by
    rw [mem_euclidHyperplane_iff]
    have h0 : ∑ i : V, (u i - u_star i) = 0 := mem_zeroSumSubspace_iff.mp hu.2
    rw [Finset.sum_sub_distrib, hsum_star] at h0
    linarith
  have hconv_inter :
      Convex ℝ (Metric.ball u_star 1 ∩ {u : V → ℝ | u - u_star ∈ zeroSumSubspace V}) :=
    (convex_ball u_star 1).inter fun x hx y hy a b _ _ hab ↦ by
      change (a • x + b • y) - u_star ∈ zeroSumSubspace V
      rw [show (a • x + b • y) - u_star = a • (x - u_star) + b • (y - u_star) by
        calc (a • x + b • y) - u_star
            = (a • x + b • y) - (a + b) • u_star := by rw [hab, one_smul]
          _ = a • (x - u_star) + b • (y - u_star) := by module]
      exact (zeroSumSubspace V).add_mem ((zeroSumSubspace V).smul_mem a hx)
        ((zeroSumSubspace V).smul_mem b hy)
  exact Convex.isCompact_sublevel_inter_affine_of_hasFDerivAt_zero_on_submodule
    (zeroSumSubspace V) (convexOn_univ_euclidCalabiLambda hΘ k u₀ u_star)
    (hasFDerivAt_euclidCalabiLambda_zero hΘ u₀ hk_eq) (fun _ _ ↦ rfl) zero_lt_one
    ((strictConvexOn_euclidCalabiLambda_on_hyperplane hΘ k u₀ u_star d).subset hsub hconv_inter) C

/-- Explicit norm-coercivity form of **Lemma 8** on the constant-sum hyperplane $\Upsilon_d$. -/
theorem exists_norm_le_euclidCalabiLambda_on_hyperplane {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) (u₀ : V → ℝ) {k u_star : V → ℝ} {d : ℝ}
    (hu_star : u_star ∈ euclidHyperplane V d) (hk_eq : euclidIdealCurvatureU T Θ u_star = k)
    (M : ℝ) :
    ∃ R > 0, ∀ u ∈ euclidHyperplane V d, R ≤ ‖u‖ →
      M ≤ euclidCalabiLambda T Θ k u₀ u_star u := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V → ℝ)).mp
    (isCompact_euclidCalabiLambda_sublevel hΘ u₀ hu_star hk_eq M).isBounded
  let R := max R₀ 0 + 1
  refine ⟨R, by positivity, fun u hu_hyp huR ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmem : u ∈ Metric.closedBall (0 : V → ℝ) R₀ := hR₀ ⟨hu_hyp, hlt.le⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left R₀ 0]

/-- **Lemma 8**: in Euclidean background geometry, restricted to the constant-sum
hyperplane $\Upsilon_d = \{u \in \mathbb{R}^V \mid \sum_{i \in V} u_i = d\}$,
$\lim_{\|u\| \to +\infty,\, u \in \Upsilon_d} \Lambda^E(u) = +\infty$. -/
theorem tendsto_euclidCalabiLambda_atTop_on_hyperplane {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) (u₀ : V → ℝ) {k u_star : V → ℝ} {d : ℝ}
    (hu_star : u_star ∈ euclidHyperplane V d) (hk_eq : euclidIdealCurvatureU T Θ u_star = k) :
    Tendsto (euclidCalabiLambda T Θ k u₀ u_star)
      (comap norm atTop ⊓ 𝓟 (euclidHyperplane V d)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨R, _, hR⟩ := exists_norm_le_euclidCalabiLambda_on_hyperplane hΘ u₀ hu_star hk_eq M
  exact Filter.mem_inf_of_inter (Filter.preimage_mem_comap (Filter.mem_atTop R))
    (Filter.mem_principal_self _) fun u ⟨huR, huH⟩ ↦ hR u huH huR

/-- **Scale-Invariance Sharpness of Lemma 8 on Ambient $\mathbb{R}^V$**: without restricting
to the constant-sum hyperplane $\Upsilon_d$, along the unbounded uniform scaling line
$s \mapsto u^* + s\mathbf{1}$ we have $\Lambda^E(u^* + s\mathbf{1}) = 0$ for all $s \in \mathbb{R}$
while $\|u^* + s\mathbf{1}\| \to +\infty$ as $s \to +\infty$. -/
theorem euclidCalabiLambda_add_const_eq_zero {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u₀ : V → ℝ) {k u_star : V → ℝ}
    (hk_eq : euclidIdealCurvatureU T Θ u_star = k) :
    (∀ s : ℝ, euclidCalabiLambda T Θ k u₀ u_star (fun i ↦ u_star i + s) = 0) ∧
      Tendsto (fun s : ℝ ↦ ‖fun i : V ↦ u_star i + s‖) atTop atTop := by
  have : Nonempty V := T.nonempty
  let ones : V → ℝ := fun _ ↦ 1
  let γ : ℝ → V → ℝ := fun s ↦ u_star + s • ones
  have hγ_eq : ∀ s : ℝ, γ s = fun i ↦ u_star i + s := fun s ↦ by ext i; simp [γ, ones]
  have hd0 : ∀ s : ℝ, HasDerivAt (fun t ↦ euclidCalabiLambda T Θ k u₀ u_star (γ t)) 0 s :=
    fun s ↦ by
      have hline : HasDerivAt γ ones s :=
        (((hasDerivAt_id s).smul_const ones).const_add u_star).congr_deriv (one_smul _ _)
      refine ((hasFDerivAt_euclidCalabiLambda hΘ k u₀ u_star (γ s)).comp_hasDerivAt s
        hline).congr_deriv ?_
      have hK_shift : euclidIdealCurvatureU T Θ (γ s) = k := by
        rw [hγ_eq s, euclidIdealCurvatureU_add_const, hk_eq]
      simp [euclidCurvatureForm_apply, ← euclidIdealCurvatureU_apply, hK_shift, ones]
  refine ⟨fun s ↦ ?_, ?_⟩
  · have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt)
      (fun t ↦ (hd0 t).deriv) s 0
    simpa [γ, hγ_eq s] using hconst
  · let i₀ : V := Classical.arbitrary V
    refine Filter.tendsto_atTop_mono (fun s ↦ ?_)
      (tendsto_id.atTop_add (tendsto_const_nhds (x := u_star i₀)))
    have h1 : |u_star i₀ + s| ≤ ‖fun i : V ↦ u_star i + s‖ := by
      simpa using norm_le_pi_norm (fun i : V ↦ u_star i + s) i₀
    have h2 : s + u_star i₀ ≤ |u_star i₀ + s| := by
      rw [add_comm]; exact le_abs_self _
    exact h2.trans h1

end EuclideanLyapunov

/-! ### 3. Long-Time Existence & Exponential Convergence (Theorem 4 & Main Theorem 1) -/

section EuclideanConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Euclidean combinatorial Calabi energy $C^E(u) = \sum_{i \in V} (K_i^E(u) - k_i)^2$
(Section 4.2). -/
@[nolint defsWithUnderscore]
noncomputable def euclidCalabiEnergy (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) : ℝ :=
  ∑ i : V, (euclidIdealCurvatureU T Θ u i - k i) ^ 2

lemma euclidCalabiEnergy_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u : V → ℝ) :
    euclidCalabiEnergy T Θ k u = ∑ i : V, (euclidIdealCurvatureU T Θ u i - k i) ^ 2 := by rfl

lemma euclidCalabiEnergy_nonneg (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u : V → ℝ) :
    0 ≤ euclidCalabiEnergy T Θ k u := by
  rw [euclidCalabiEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma euclidCalabiLambda_dissipation {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k u : V → ℝ) :
    euclidCurvatureForm T (fun e ↦ Real.cos (Θ e)) k u (euclidCalabiFieldU T Θ k u) ≤ 0 := by
  let w : V → ℝ := fun j ↦ euclidIdealCurvatureU T Θ u j - k j
  rw [euclidCurvatureForm_apply, euclidCalabiFieldU_eq_neg_mulVec]
  have heq : (∑ i : V, (euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i - k i) *
      (-(euclidIdealJacobian T Θ u).mulVec w i)) =
      -dotProduct w ((euclidIdealJacobian T Θ u).mulVec w) := by
    simp only [dotProduct, w, euclidIdealCurvatureU_apply, mul_neg, Finset.sum_neg_distrib]
  change (∑ i : V, (euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i - k i) *
    (-(euclidIdealJacobian T Θ u).mulVec w i)) ≤ 0
  rw [heq]
  have hpsd := euclidIdealJacobian_posSemidef hΘ u
  have hnn : 0 ≤ dotProduct w ((euclidIdealJacobian T Θ u).mulVec w) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
  linarith

open scoped Matrix.Norms.Elementwise in
private lemma exists_pos_euclidJacobian_sq_lower_bound {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {K : Set (V → ℝ)} (hK : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ μ > 0, ∀ u ∈ K, ∀ w ∈ zeroSumSubspace V,
      μ * ∑ i : V, w i ^ 2 ≤ ∑ i : V, ((euclidIdealJacobian T Θ u).mulVec w i) ^ 2 := by
  let W₀ : Set (V → ℝ) := {w | ∑ i : V, w i = 0}
  let S₀ : Set (V → ℝ) := Metric.sphere (0 : V → ℝ) 1 ∩ W₀
  have hS₀_compact : IsCompact S₀ :=
    (isCompact_sphere (0 : V → ℝ) 1).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := T.faces_nonempty
    let g₀ := faceVerts f₀ (T.face_card f₀ hf₀)
    have h01 : g₀ 0 ≠ g₀ 1 := fun h ↦ absurd (g₀.injective h) (by decide)
    let v₀ : V → ℝ := Pi.single (g₀ 0) (1 : ℝ) - Pi.single (g₀ 1) (1 : ℝ)
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
      have h0 := congrFun h (g₀ 0)
      simp [v₀, h01] at h0
    have hv₀_sum : ∑ i : V, v₀ i = 0 := by simp [v₀, Finset.sum_sub_distrib]
    have hnv₀ : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    refine ⟨‖v₀‖⁻¹ • v₀, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnv₀.le), inv_mul_cancel₀ hnv₀.ne']
    · change ∑ i : V, (‖v₀‖⁻¹ * v₀ i) = 0
      rw [← Finset.mul_sum, hv₀_sum, mul_zero]
  have hden_pos : ∀ w ∈ S₀, 0 < ∑ i : V, w i ^ 2 := fun w hw ↦ by
    have hw_ne : w ≠ 0 := by intro h; simp [S₀, h] at hw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ j))
  let num : (V → ℝ) × (V → ℝ) → ℝ :=
    fun p ↦ ∑ i : V, ((euclidIdealJacobian T Θ p.1).mulVec p.2 i) ^ 2
  let den : (V → ℝ) × (V → ℝ) → ℝ := fun p ↦ ∑ i : V, p.2 i ^ 2
  have hnum_cont : ContinuousOn num (K ×ˢ S₀) := by
    refine Continuous.continuousOn (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    simp_rw [Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum Finset.univ fun j _ ↦
      ((contDiff_pi.mp (contDiff_pi.mp
        (contDiff_euclidIdealJacobian hΘ (n := 1)) i) j).continuous.comp
        continuous_fst).mul ((continuous_apply j).comp continuous_snd)).pow 2
  have hden_cont : ContinuousOn den (K ×ˢ S₀) :=
    Continuous.continuousOn (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).pow 2)
  obtain ⟨p_min, hp_min, hmin⟩ := (hK.prod hS₀_compact).exists_isMinOn
    (hK_ne.prod hS₀_ne) (hnum_cont.div hden_cont fun p hp ↦ (hden_pos p.2 hp.2).ne')
  let μ : ℝ := num p_min / den p_min
  have hμ_pos : 0 < μ := by
    refine div_pos ?_ (hden_pos p_min.2 hp_min.2)
    have hw_ne : p_min.2 ≠ 0 := by intro h; simp [S₀, h] at hp_min
    have hw_sum : p_min.2 ∈ zeroSumSubspace V := mem_zeroSumSubspace_iff.mpr hp_min.2.2
    have hmv_ne : (euclidIdealJacobian T Θ p_min.1).mulVec p_min.2 ≠ 0 := fun h0 ↦ by
      have hpos := euclidIdealJacobian_quadForm_pos_on_hyperplane hΘ p_min.1 hw_sum hw_ne
      rw [h0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hmv_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
  refine ⟨μ, hμ_pos, fun u hu w hw_sum ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let w' : V → ℝ := ‖w‖⁻¹ • w
    have hw'S : w' ∈ S₀ := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']
      · change ∑ i : V, (‖w‖⁻¹ * w i) = 0
        rw [← Finset.mul_sum, mem_zeroSumSubspace_iff.mp hw_sum, mul_zero]
    have hle : μ ≤ num (u, w') / den (u, w') := hmin ⟨hu, hw'S⟩
    have hnum_eq :
        num (u, w') = ‖w‖⁻¹ ^ 2 * ∑ i : V, ((euclidIdealJacobian T Θ u).mulVec w i) ^ 2 := by
      dsimp only [num, w']
      simp_rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hden_eq : den (u, w') = ‖w‖⁻¹ ^ 2 * ∑ i : V, w i ^ 2 := by
      dsimp only [den, w']
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hw_sq_pos : 0 < ∑ i : V, w i ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hnw.ne')),
      le_div_iff₀ hw_sq_pos] at hle
    exact hle

private lemma hasDerivWithinAt_euclidCalabiEnergy_sol {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ : V → ℝ} {u : ℝ → V → ℝ}
    (hu_sol : IsGlobalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ euclidCalabiEnergy T Θ k (u s))
      (-2 * ∑ i : V, ((euclidIdealJacobian T Θ (u t)).mulVec
        (fun j ↦ euclidIdealCurvatureU T Θ (u t) j - k j) i) ^ 2) (Ici t) t := by
  let sqFn : (V → ℝ) → ℝ := fun w ↦ ∑ j : V, (w j - k j) ^ 2
  let proj : V → (V → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j
  let w₀ : V → ℝ := euclidIdealCurvatureU T Θ (u t)
  have hsq_fd : HasFDerivAt sqFn
      (∑ j : V, (2 • (proj j w₀ - k j) ^ (2 - 1)) • proj j) w₀ :=
    HasFDerivAt.fun_sum fun j _ ↦ ((proj j).hasFDerivAt.sub_const (k j)).pow 2
  have hK_d : HasDerivWithinAt (euclidIdealCurvatureU T Θ ∘ u)
      ((euclidIdealJacobian T Θ (u t)).mulVec (euclidCalabiFieldU T Θ k (u t))) (Ici t) t := by
    simpa [Matrix.toLin'_apply] using
      (hasFDerivAt_euclidIdealCurvatureU hΘ (u t)).comp_hasDerivWithinAt t
        (hu_sol.hasDerivWithinAt_Ici ht)
  have hcomp := (hsq_fd.comp_hasDerivWithinAt t hK_d).congr
    (fun _ _ ↦ by dsimp only [Function.comp_def, sqFn, euclidCalabiEnergy])
    (by dsimp only [Function.comp_def, sqFn, euclidCalabiEnergy])
  refine hcomp.congr_deriv ?_
  let d : V → ℝ := fun j ↦ euclidIdealCurvatureU T Θ (u t) j - k j
  let v : V → ℝ := (euclidIdealJacobian T Θ (u t)).mulVec d
  have hv_eq : euclidCalabiFieldU T Θ k (u t) = -v := euclidCalabiFieldU_eq_neg_mulVec T Θ k (u t)
  simp only [sum_apply, smul_apply, proj, ContinuousLinearMap.proj_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, w₀, hv_eq, Matrix.mulVec_neg]
  change (∑ j : V, 2 * d j * -((euclidIdealJacobian T Θ (u t)).mulVec v j)) =
    -2 * ∑ i : V, v i ^ 2
  have hsym_dot : ∑ j : V, d j * ((euclidIdealJacobian T Θ (u t)).mulVec v j) =
      ∑ i : V, v i ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∑ j : V, d j * (euclidIdealJacobian T Θ (u t) j i * v i) =
        (∑ j : V, euclidIdealJacobian T Θ (u t) i j * d j) * v i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(euclidIdealJacobian_isSymm T Θ (u t)).apply j i]; ring
    rw [hrow]
    change v i * v i = v i ^ 2
    ring
  have hlhs : (∑ j : V, 2 * d j * -((euclidIdealJacobian T Θ (u t)).mulVec v j)) =
      -2 * ∑ j : V, d j * ((euclidIdealJacobian T Θ (u t)).mulVec v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hsym_dot]

private lemma abs_exp_sub_le {B_up a b : ℝ} (ha : a ≤ B_up) (hb : b ≤ B_up) :
    |Real.exp a - Real.exp b| ≤ Real.exp B_up * |a - b| := by
  have hstep : ∀ {x y : ℝ}, x ≤ y → y ≤ B_up →
      |Real.exp y - Real.exp x| ≤ Real.exp B_up * (y - x) := by
    intro x y hxy hyB
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := Real.exp) (f' := Real.exp)
      (C := Real.exp B_up) (a := x) (b := y)
      (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos z).le]
        exact Real.exp_le_exp.mpr (hz.2.le.trans hyB))
      y ⟨hxy, le_rfl⟩
    simpa only [Real.norm_eq_abs] using h1
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hstep hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep hba ha

open scoped Matrix.Norms.Elementwise in
/-- **Theorem 4**: if $\overline{K} = k$ is Euclidean attainable, then for every
initial vector $u_0 \in \mathbb{R}^V$, the Euclidean Calabi flow Eq. (4.1) exists for all
$t \ge 0$, is unique, stays on the hyperplane $\Upsilon = \{u \mid \sum_i u_i = \sum_i u_0(i)\}$,
and converges exponentially fast to the unique $u^* \in \Upsilon$ (and $r(t) = e^{u(t)}$ converges
exponentially fast to $r^* = e^{u^*} \in \mathbb{R}_+^V$ producing a Euclidean ideal circle pattern
metric with discrete curvatures $k$). -/
theorem euclidCalabiFlowU_global_exp_convergence {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsEuclidAttainable T Θ k) (u₀ : V → ℝ) :
    ∃ u : ℝ → V → ℝ, ∃ u_star ∈ euclidHyperplane V (∑ i : V, u₀ i), ∃ C_exp > 0, ∃ μ > 0,
      IsGlobalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ u₀ u ∧
      (∀ y : ℝ → V → ℝ,
        IsGlobalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ u₀ y →
        EqOn y u (Ici 0)) ∧
      (∀ t ∈ Ici 0, u t ∈ euclidHyperplane V (∑ i : V, u₀ i)) ∧
      euclidIdealCurvatureU T Θ u_star = k ∧
      ProducesEuclidIdealMetric T Θ k (euclidSurfaceRadiusOfU u_star) ∧
      (∀ t ∈ Ici 0,
        euclidCalabiEnergy T Θ k (u t) ≤
          euclidCalabiEnergy T Θ k u₀ * Real.exp (-(2 * μ) * t)) ∧
      (∀ t ∈ Ici 0, ∀ i : V,
        |euclidIdealCurvatureU T Θ (u t) i - k i| ≤
          Real.sqrt (euclidCalabiEnergy T Θ k u₀) * Real.exp (-μ * t)) ∧
      (∀ t ∈ Ici 0, ‖u t - u_star‖ ≤ C_exp * Real.exp (-μ * t)) ∧
      (∀ t ∈ Ici 0,
        ‖euclidSurfaceRadiusOfU (u t) - euclidSurfaceRadiusOfU u_star‖ ≤
          C_exp * Real.exp (-μ * t)) := by
  have : Nonempty V := T.nonempty
  set d : ℝ := ∑ i : V, u₀ i
  obtain ⟨u_star, ⟨hu_star, hk_eq⟩, hu_star_uniq⟩ :=
    existsUnique_u_euclidIdealCurvatureU_eq_on_hyperplane hΘ hk d
  let Λ := euclidCalabiLambda T Θ k u₀ u_star
  let K_trap : Set (V → ℝ) := {u ∈ euclidHyperplane V d | Λ u ≤ Λ u₀}
  have hK_compact : IsCompact K_trap :=
    isCompact_euclidCalabiLambda_sublevel hΘ u₀ hu_star hk_eq (Λ u₀)
  have hu₀_K : u₀ ∈ K_trap := ⟨mem_euclidHyperplane_iff.mpr rfl, le_rfl⟩
  have htrap : ∀ T_end ≥ 0, ∀ x : ℝ → V → ℝ,
      IsLocalForwardODESol (euclidCalabiFieldU T Θ k) Set.univ u₀ T_end x →
      ∀ t ∈ Icc 0 T_end, x t ∈ K_trap := by
    intro T_end _ x hx t ht
    refine ⟨local_sol_mem_euclidHyperplane hx t ht, ?_⟩
    have hΛ_cont_all : Continuous Λ :=
      (contDiff_euclidCalabiPotential
        (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
          (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
        (idealAngleCond_isStructCond hΘ) k u₀ (n := 1)).continuous.sub continuous_const
    have hΛ_cont : ContinuousOn (Λ ∘ x) (Icc 0 T_end) :=
      hΛ_cont_all.comp_continuousOn hx.continuousOn
    have hΛ_deriv : ∀ s ∈ Ico 0 T_end, HasDerivWithinAt (Λ ∘ x)
        (euclidCurvatureForm T (fun e ↦ Real.cos (Θ e)) k (x s)
          (euclidCalabiFieldU T Θ k (x s))) (Ici s) s := fun s hs ↦
      (hasFDerivAt_euclidCalabiLambda hΘ k u₀ u_star (x s)).comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici hs)
    simpa only [Function.comp_apply, hx.apply_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
      using le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := Λ ∘ x) (lam := 0)
        hΛ_cont hΛ_deriv
        (fun s _ ↦ by simpa using euclidCalabiLambda_dissipation hΘ k (x s)) ht
  obtain ⟨u, hu_sol, hu_K, hu_uniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_univ_euclidCalabiFieldU hΘ k)
    hK_compact (Set.subset_univ _) hu₀_K htrap
  have hK_ne : K_trap.Nonempty := ⟨u₀, hu₀_K⟩
  obtain ⟨μ, hμ_pos, hspec⟩ := exists_pos_euclidJacobian_sq_lower_bound hΘ hK_compact hK_ne
  have hw_zero_sum : ∀ z : V → ℝ,
      (fun j ↦ euclidIdealCurvatureU T Θ z j - k j) ∈ zeroSumSubspace V := fun z ↦ by
    rw [mem_zeroSumSubspace_iff, Finset.sum_sub_distrib,
      sum_euclidIdealCurvatureU_eq_two_pi_eulerChar hΘ z]
    have hk_all := ((isEuclidAttainable_iff.mp hk).2 Finset.univ Finset.univ_nonempty).2.mpr rfl
    have hK_all := (euclidSurfaceCurvature_polytope_ineq hΘ z Finset.univ_nonempty).2.mpr rfl
    have hK_gb := sum_euclidIdealCurvatureU_eq_two_pi_eulerChar hΘ z
    simp only [euclidIdealCurvatureU_apply] at hK_gb
    linarith
  have hE_cont : ContinuousOn (fun s ↦ euclidCalabiEnergy T Θ k (u s)) (Ici 0) := by
    simp_rw [euclidCalabiEnergy_def]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hKi :=
      (contDiff_pi.mp (contDiff_euclidIdealCurvatureU hΘ (n := 1)) i).continuous.comp_continuousOn
        hu_sol.continuousOn
    exact (hKi.sub continuousOn_const).pow 2
  have hE_decay : ∀ t ∈ Ici (0 : ℝ),
      euclidCalabiEnergy T Θ k (u t) ≤
        euclidCalabiEnergy T Θ k u₀ * Real.exp (-(2 * μ) * t) := fun t ht ↦ by
    have hb := le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ euclidCalabiEnergy T Θ k (u s))
      (V' := fun s ↦ -2 * ∑ i : V, ((euclidIdealJacobian T Θ (u s)).mulVec
        (fun j ↦ euclidIdealCurvatureU T Θ (u s) j - k j) i) ^ 2)
      (a := 0) (lam := 2 * μ) hE_cont
      (fun s hs ↦ hasDerivWithinAt_euclidCalabiEnergy_sol hΘ hu_sol hs)
      (fun s hs ↦ by
        have hsp := hspec (u s) (hu_K s hs) _ (hw_zero_sum (u s))
        rw [euclidCalabiEnergy_def]; linarith) ht
    simpa only [hu_sol.apply_zero, sub_zero] using hb
  have hK_decay : ∀ t ∈ Ici (0 : ℝ), ∀ i : V,
      |euclidIdealCurvatureU T Θ (u t) i - k i| ≤
        Real.sqrt (euclidCalabiEnergy T Θ k u₀) * Real.exp (-μ * t) := fun t ht i ↦ by
    have hsq_le : (euclidIdealCurvatureU T Θ (u t) i - k i) ^ 2 ≤
        euclidCalabiEnergy T Θ k u₀ * Real.exp (-μ * t) ^ 2 := by
      have h1 : (euclidIdealCurvatureU T Θ (u t) i - k i) ^ 2 ≤ euclidCalabiEnergy T Θ k (u t) := by
        rw [euclidCalabiEnergy_def]
        exact Finset.single_le_sum (f := fun j ↦ (euclidIdealCurvatureU T Θ (u t) j - k j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hexp2 : Real.exp (-(2 * μ) * t) = Real.exp (-μ * t) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact h1.trans ((hE_decay t ht).trans_eq (by rw [hexp2]))
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (euclidCalabiEnergy_nonneg T Θ k u₀),
      Real.sqrt_sq (Real.exp_pos _).le] at hrt
  let J_sum : (V → ℝ) → ℝ := fun z ↦ ∑ i : V, ∑ j : V, |euclidIdealJacobian T Θ z j i|
  have hJ_cont : ContinuousOn J_sum K_trap :=
    Continuous.continuousOn (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (contDiff_pi.mp (contDiff_pi.mp
        (contDiff_euclidIdealJacobian hΘ (n := 1)) j) i).continuous.abs)
  obtain ⟨z_max, _, hJ_max⟩ := hK_compact.exists_isMaxOn hK_ne hJ_cont
  let B_J : ℝ := max (J_sum z_max) 1
  have hB_J_pos : 0 < B_J := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A : ℝ := B_J * Real.sqrt (euclidCalabiEnergy T Θ k u₀)
  have hA_nn : 0 ≤ A := mul_nonneg hB_J_pos.le (Real.sqrt_nonneg _)
  have hv_bnd : ∀ s ∈ Ici (0 : ℝ), ∀ i : V,
      |euclidCalabiFieldU T Θ k (u s) i| ≤ A * Real.exp (-μ * s) := fun s hs i ↦ by
    rw [euclidCalabiFieldU_apply]
    have htri : |∑ j : V, (k j - euclidIdealCurvatureU T Θ (u s) j) *
        euclidIdealJacobian T Θ (u s) j i| ≤
        ∑ j : V, (Real.sqrt (euclidCalabiEnergy T Θ k u₀) * Real.exp (-μ * s)) *
          |euclidIdealJacobian T Θ (u s) j i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hK_decay s hs j) (abs_nonneg _)
    rw [← Finset.mul_sum] at htri
    have hJ_le : ∑ j : V, |euclidIdealJacobian T Θ (u s) j i| ≤ B_J := by
      have h1 : ∑ j : V, |euclidIdealJacobian T Θ (u s) j i| ≤ J_sum (u s) :=
        Finset.single_le_sum (f := fun m ↦ ∑ j : V, |euclidIdealJacobian T Θ (u s) j m|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact h1.trans ((hJ_max (hu_K s hs)).trans (le_max_left _ _))
    calc |∑ j : V, (k j - euclidIdealCurvatureU T Θ (u s) j) * euclidIdealJacobian T Θ (u s) j i|
        ≤ (Real.sqrt (euclidCalabiEnergy T Θ k u₀) * Real.exp (-μ * s)) * B_J :=
          htri.trans (mul_le_mul_of_nonneg_left hJ_le (by positivity))
      _ = A * Real.exp (-μ * s) := by dsimp only [A]; ring
  have htail : ∀ {t T_end : ℝ}, 0 ≤ t → t ≤ T_end → ∀ i : V,
      |u T_end i - u t i| ≤ (A / μ) * Real.exp (-μ * t) := fun {t T_end} ht htT i ↦
    exp_tail_of_abs_hasDerivWithinAt_le hμ_pos hA_nn
      ((continuous_apply i).comp_continuousOn hu_sol.continuousOn)
      (fun s hs ↦ hasDerivWithinAt_pi.mp (hu_sol.hasDerivWithinAt_Ici hs) i)
      (fun s hs ↦ hv_bnd s hs i) ht htT
  obtain ⟨u_lim, hu_lim_K, φ, hφ_mono, hu_lim_tend⟩ :=
    hK_compact.tendsto_subseq (fun n : ℕ ↦ hu_K (n : ℝ) (Nat.cast_nonneg n))
  have hexp_φ_zero : Tendsto (fun n : ℕ ↦ Real.exp (-μ * (φ n : ℝ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ μ * (φ n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hμ_pos
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    exact (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hlin)).congr
      fun n ↦ by simp [Real.exp_neg]
  have hu_lim_eq : u_lim = u_star := by
    refine hu_star_uniq u_lim ⟨hu_lim_K.1, funext fun j ↦ ?_⟩
    have hK_cont_at : ContinuousAt (fun z ↦ euclidIdealCurvatureU T Θ z j) u_lim :=
      (contDiff_pi.mp (contDiff_euclidIdealCurvatureU hΘ (n := 1)) j).continuous.continuousAt
    have hlim1 : Tendsto (fun n : ℕ ↦ euclidIdealCurvatureU T Θ (u (φ n : ℝ)) j - k j)
        atTop (𝓝 (euclidIdealCurvatureU T Θ u_lim j - k j)) :=
      (hK_cont_at.tendsto.comp hu_lim_tend).sub_const (k j)
    have hlim2 : Tendsto (fun n : ℕ ↦ euclidIdealCurvatureU T Θ (u (φ n : ℝ)) j - k j)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using hexp_φ_zero.const_mul (Real.sqrt (euclidCalabiEnergy T Θ k u₀)))
      rw [Real.norm_eq_abs, ← neg_mul]
      exact hK_decay (φ n : ℝ) (Nat.cast_nonneg _) j
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)
  rw [hu_lim_eq] at hu_lim_K hu_lim_tend
  have hu_conv : ∀ t ∈ Ici (0 : ℝ), ∀ i : V,
      |u t i - u_star i| ≤ (A / μ) * Real.exp (-μ * t) := fun t ht i ↦ by
    have hlim_i : Tendsto (fun n : ℕ ↦ |u (φ n : ℝ) i - u t i|) atTop
        (𝓝 |u_star i - u t i|) :=
      (((continuous_apply i).tendsto u_star).comp hu_lim_tend |>.sub_const (u t i)).abs
    have hev_le : ∀ᶠ n : ℕ in atTop,
        |u (φ n : ℝ) i - u t i| ≤ (A / μ) * Real.exp (-μ * t) := by
      filter_upwards [Filter.eventually_ge_atTop ⌈t⌉₊] with n hn
      have ht_le : t ≤ (φ n : ℝ) :=
        (Nat.le_ceil t).trans (by exact_mod_cast hn.trans (hφ_mono.id_le n))
      exact htail ht ht_le i
    rw [abs_sub_comm]
    exact le_of_tendsto hlim_i hev_le
  obtain ⟨R_box, hR_box⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : V → ℝ)).mp hK_compact.isBounded
  let B_up : ℝ := max R_box ‖u_star‖
  have hK_le_B : ∀ z ∈ K_trap, ∀ i : V, z i ≤ B_up := fun z hz i ↦ by
    have hm := hR_box hz
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact (le_abs_self (z i)).trans ((norm_le_pi_norm z i).trans (hm.trans (le_max_left _ _)))
  have hstar_le_B : ∀ i : V, u_star i ≤ B_up := fun i ↦
    (le_abs_self (u_star i)).trans ((norm_le_pi_norm u_star i).trans (le_max_right _ _))
  let L_r : ℝ := Real.exp B_up
  have hL_r_pos : 0 < L_r := Real.exp_pos B_up
  let C_exp : ℝ := max (A / μ + 1) (L_r * (A / μ) + 1)
  have hC_exp_pos : 0 < C_exp :=
    lt_of_lt_of_le (by positivity : 0 < A / μ + 1) (le_max_left _ _)
  have hprod : ProducesEuclidIdealMetric T Θ k (euclidSurfaceRadiusOfU u_star) := by
    rw [producesEuclidIdealMetric_iff hΘ]
    exact ⟨mem_radiusDom_iff.mpr fun i ↦ euclidSurfaceRadiusOfU_pos u_star i,
      by simpa [euclidIdealCurvature_def, euclidSurfaceUOfRadius_euclidSurfaceRadiusOfU]
        using hk_eq⟩
  refine ⟨u, u_star, hu_star, C_exp, hC_exp_pos, μ, hμ_pos, hu_sol, hu_uniq,
    fun t ht ↦ (hu_K t ht).1, hk_eq, hprod, hE_decay, hK_decay, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hleC : A / μ ≤ C_exp := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact (hu_conv t ht i).trans (mul_le_mul_of_nonneg_right hleC (Real.exp_pos _).le)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, euclidSurfaceRadiusOfU_apply, euclidSurfaceRadiusOfU_apply]
    have hlip := abs_exp_sub_le (hK_le_B (u t) (hu_K t ht) i) (hstar_le_B i)
    have hleC : L_r * (A / μ) ≤ C_exp :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    calc |Real.exp (u t i) - Real.exp (u_star i)|
        ≤ L_r * ((A / μ) * Real.exp (-μ * t)) :=
          hlip.trans (mul_le_mul_of_nonneg_left (hu_conv t ht i) hL_r_pos.le)
      _ = (L_r * (A / μ)) * Real.exp (-μ * t) := by ring
      _ ≤ C_exp * Real.exp (-μ * t) := mul_le_mul_of_nonneg_right hleC (Real.exp_pos _).le

/-- **Theorem 1 (Euclidean Background Geometry)** (flow Eq. (1.5)): under
condition $\mathbf{(C1)}$, if $\overline{K} = k$ is Euclidean attainable, then for every initial
radius vector $r_0 \in \mathbb{R}_+^V$, the Euclidean combinatorial Calabi flow Eq. (1.5) has
a unique global forward solution $r : [0, \infty) \to \mathbb{R}_+^V$, which preserves
$\sum_{i \in V} \log r_i(t) = \sum_{i \in V} \log r_0(i)$ and converges exponentially fast to the
unique radius vector $r^* \in \mathbb{R}_+^V$ with $\sum_i \log r_i^* = \sum_i \log r_0(i)$
producing a Euclidean ideal circle pattern metric with discrete curvatures $k$. -/
theorem euclidCalabiFlowR_global_exp_convergence {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r₀ : V → ℝ} (hk : IsEuclidAttainable T Θ k)
    (hr₀ : r₀ ∈ RadiusDom V) :
    ∃ r : ℝ → V → ℝ, ∃ r_star : V → ℝ, ∃ C_exp > 0, ∃ μ > 0,
      IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V) r₀ r ∧
      (∀ y : ℝ → V → ℝ,
        IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V) r₀ y →
        EqOn y r (Ici 0)) ∧
      ProducesEuclidIdealMetric T Θ k r_star ∧
      (∑ i : V, Real.log (r_star i) = ∑ i : V, Real.log (r₀ i)) ∧
      (∀ r' : V → ℝ, ProducesEuclidIdealMetric T Θ k r' →
        (∑ i : V, Real.log (r' i) = ∑ i : V, Real.log (r₀ i)) → r' = r_star) ∧
      (∀ t ∈ Ici 0, ∑ i : V, Real.log (r t i) = ∑ i : V, Real.log (r₀ i)) ∧
      (∀ t ∈ Ici 0, ∀ i : V,
        |euclidIdealCurvature T Θ (r t) i - k i| ≤
          Real.sqrt (euclidCalabiEnergy T Θ k (euclidSurfaceUOfRadius r₀)) *
            Real.exp (-μ * t)) ∧
      (∀ t ∈ Ici 0, ‖r t - r_star‖ ≤ C_exp * Real.exp (-μ * t)) := by
  have hr₀_pos := mem_radiusDom_iff.mp hr₀
  let u₀ := euclidSurfaceUOfRadius r₀
  obtain ⟨u, u_star, hu_star, C_exp, hC_exp, μ, hμ, hu_sol, hu_uniq, hu_hyp, _, hprod, _, hK_dec,
    _, hr_conv⟩ := euclidCalabiFlowU_global_exp_convergence hΘ hk u₀
  let r : ℝ → V → ℝ := fun t ↦ euclidSurfaceRadiusOfU (u t)
  let r_star : V → ℝ := euclidSurfaceRadiusOfU u_star
  have hr_sol : IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V) r₀ r := by
    have h := euclidCalabiFieldR_sol_of_fieldU hΘ hu_sol
    rwa [euclidSurfaceRadiusOfU_euclidSurfaceUOfRadius hr₀_pos] at h
  have hsum_u₀ : ∑ i : V, u₀ i = ∑ i : V, Real.log (r₀ i) := by
    simp [u₀, euclidSurfaceUOfRadius_apply]
  have hsum_star : ∑ i : V, Real.log (r_star i) = ∑ i : V, Real.log (r₀ i) := by
    simpa [r_star, euclidSurfaceRadiusOfU_apply, Real.log_exp, hsum_u₀] using
      mem_euclidHyperplane_iff.mp hu_star
  obtain ⟨_, _, hr_uniq_log⟩ :=
    existsUnique_radius_euclidIdealCurvature_eq_of_sum_log_eq hΘ hk (∑ i : V, Real.log (r₀ i))
  refine ⟨r, r_star, C_exp, hC_exp, μ, hμ, hr_sol, fun y hy t ht ↦ ?_, hprod, hsum_star,
    fun r' hr' hlog' ↦ ?_, fun t ht ↦ ?_, fun t ht i ↦ ?_, hr_conv⟩
  · have hy_u := euclidCalabiFieldU_sol_of_fieldR hΘ hy
    have heq_u := hu_uniq _ hy_u ht
    calc y t = euclidSurfaceRadiusOfU (euclidSurfaceUOfRadius (y t)) :=
          (euclidSurfaceRadiusOfU_euclidSurfaceUOfRadius
            (mem_radiusDom_iff.mp (hy.mem_domain ht))).symm
      _ = euclidSurfaceRadiusOfU (u t) := congrArg euclidSurfaceRadiusOfU heq_u
  · obtain ⟨hr'_dom, hr'_eq⟩ := (producesEuclidIdealMetric_iff hΘ).mp hr'
    obtain ⟨hrs_dom, hrs_eq⟩ := (producesEuclidIdealMetric_iff hΘ).mp hprod
    exact (hr_uniq_log r' ⟨hr'_dom, hlog', hr'_eq⟩).trans
      (hr_uniq_log r_star ⟨hrs_dom, hsum_star, hrs_eq⟩).symm
  · simpa [r, euclidSurfaceRadiusOfU_apply, Real.log_exp, hsum_u₀] using
      mem_euclidHyperplane_iff.mp (hu_hyp t ht)
  · simpa only [r, euclidIdealCurvature_def, euclidSurfaceUOfRadius_euclidSurfaceRadiusOfU]
      using hK_dec t ht i

/-- **Theorem 1 (Main Result)**: assume $\Theta$ satisfies condition
$\mathbf{(C1)}$ (`IsIdealAngleCond T Θ`).
1. If $\overline{K}$ is hyperbolic attainable, the hyperbolic combinatorial Calabi flow
   Eq. (1.4) exists for all time and converges exponentially fast to a unique radius vector
   producing a hyperbolic ideal circle pattern metric with discrete curvatures $\overline{K}$.
2. If $\overline{K}$ is Euclidean attainable, the Euclidean combinatorial Calabi flow
   Eq. (1.5) exists for all time and converges exponentially fast to a radius vector
   producing a Euclidean ideal circle pattern metric with discrete curvatures $\overline{K}$. -/
theorem combinatorial_calabi_flow_ideal_circle_pattern {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) :
    (∀ {k r₀ : V → ℝ}, IsHyperAttainable T Θ k → r₀ ∈ RadiusDom V →
      ∃ r : ℝ → V → ℝ, ∃ r_star : V → ℝ, ∃ C_exp > 0, ∃ μ > 0,
        IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V) r₀ r ∧
        (∀ y : ℝ → V → ℝ,
          IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V) r₀ y →
          EqOn y r (Ici 0)) ∧
        ProducesHyperIdealMetric T Θ k r_star ∧
        (∀ t ∈ Ici 0, ‖r t - r_star‖ ≤ C_exp * Real.exp (-μ * t))) ∧
    (∀ {k r₀ : V → ℝ}, IsEuclidAttainable T Θ k → r₀ ∈ RadiusDom V →
      ∃ r : ℝ → V → ℝ, ∃ r_star : V → ℝ, ∃ C_exp > 0, ∃ μ > 0,
        IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V) r₀ r ∧
        (∀ y : ℝ → V → ℝ,
          IsGlobalForwardODESol (euclidCalabiFieldR T Θ k) (RadiusDom V) r₀ y →
          EqOn y r (Ici 0)) ∧
        ProducesEuclidIdealMetric T Θ k r_star ∧
        (∀ t ∈ Ici 0, ‖r t - r_star‖ ≤ C_exp * Real.exp (-μ * t))) := by
  refine ⟨fun hk hr₀ ↦ ?_, fun hk hr₀ ↦ ?_⟩
  · obtain ⟨r, r_star, C_exp, hC, μ, hμ, hsol, huniq, hprod, _, _, hconv⟩ :=
      hyperCalabiFlowR_global_exp_convergence hΘ hk hr₀
    exact ⟨r, r_star, C_exp, hC, μ, hμ, hsol, huniq, hprod, hconv⟩
  · obtain ⟨r, r_star, C_exp, hC, μ, hμ, hsol, huniq, hprod, _, _, _, _, hconv⟩ :=
      euclidCalabiFlowR_global_exp_convergence hΘ hk hr₀
    exact ⟨r, r_star, C_exp, hC, μ, hμ, hsol, huniq, hprod, hconv⟩

end EuclideanConvergence

/-! ### 4. Concrete Non-Stationary Tetrahedron Witnesses -/

section ConcreteWitnesses

private lemma isIdealAngleCond_tetrahedron_pi_div_three :
    IsIdealAngleCond tetrahedronSurface (fun _ ↦ Real.pi / 3) := by
  rw [isIdealAngleCond_iff]
  refine ⟨fun _ _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩, fun f hf ↦ ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  convert (show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring) using 2
  norm_cast
  obtain ⟨q, s, t, hqs, hqt, hst, hfeq⟩ :=
    Finset.card_eq_three.mp (tetrahedronSurface.face_card f hf)
  have hq : q ∈ f := by simp [hfeq]
  have hs : s ∈ f := by simp [hfeq]
  have ht : t ∈ f := by simp [hfeq]
  trans ({s(q, s), s(q, t), s(s, t)} : Finset (Sym2 (Fin 4))).card
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hsub⟩
        have hxy : x ≠ y := tetrahedronSurface.ne_of_mem_edges he
        have hx := hsub x (Sym2.mem_mk_left x y)
        have hy := hsub y (Sym2.mem_mk_right x y)
        simp only [hfeq, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
          exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
          exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (heq | heq | heq) <;> rw [heq] <;>
          first
          | exact ⟨tetrahedronSurface.edge_mem_of_face f hf q hq s hs hqs, fun v hv ↦ by
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
          | exact ⟨tetrahedronSurface.edge_mem_of_face f hf q hq t ht hqt, fun v hv ↦ by
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
          | exact ⟨tetrahedronSurface.edge_mem_of_face f hf s hs t ht hst, fun v hv ↦ by
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
  · have hn1 : s(q, s) ∉ ({s(q, t), s(s, t)} : Finset (Sym2 (Fin 4))) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk] at hmem
      rcases hmem with ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      · exact hst h
      · exact hqt h
      · exact hqs h
      · exact hqt h
    have hn2 : s(q, t) ≠ s(s, t) := by
      intro hmem
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmem
      rcases hmem with (⟨h, _⟩ | ⟨h, _⟩)
      · exact hqs h
      · exact hqt h
    rw [Finset.card_insert_of_notMem hn1, Finset.card_pair hn2]

/-- Concrete non-stationary witness for the hyperbolic combinatorial Calabi flow on
`tetrahedronSurface` with uniform ideal angle $\Theta \equiv \pi / 3$, initial radii
$r_0 = (1, 2, 1, 1)$, and target curvature $k = K^H(1, 1, 1, 1)$ ($r(0) \ne r^*$). -/
theorem tetrahedron_hyperCalabiFlow_witness :
    let Θ : Sym2 (Fin 4) → ℝ := fun _ ↦ Real.pi / 3
    let r_target : Fin 4 → ℝ := fun _ ↦ 1
    let k : Fin 4 → ℝ := hyperIdealCurvature tetrahedronSurface Θ r_target
    let r₀ : Fin 4 → ℝ := ![1, 2, 1, 1]
    IsIdealAngleCond tetrahedronSurface Θ ∧
    IsHyperAttainable tetrahedronSurface Θ k ∧
    r₀ ∈ RadiusDom (Fin 4) ∧
    ∃ r : ℝ → Fin 4 → ℝ, ∃ r_star : Fin 4 → ℝ, ∃ C_exp > 0, ∃ μ > 0,
      r 0 ≠ r_star ∧
      IsGlobalForwardODESol (hyperCalabiFieldR tetrahedronSurface Θ k)
        (RadiusDom (Fin 4)) r₀ r ∧
      ProducesHyperIdealMetric tetrahedronSurface Θ k r_star ∧
      (∀ t ∈ Ici 0, ‖r t - r_star‖ ≤ C_exp * Real.exp (-μ * t)) := by
  intro Θ r_target k r₀
  have hΘ := isIdealAngleCond_tetrahedron_pi_div_three
  have hrt : r_target ∈ RadiusDom (Fin 4) := mem_radiusDom_iff.mpr fun _ ↦ zero_lt_one
  have hk : IsHyperAttainable tetrahedronSurface Θ k :=
    hyperIdealCurvature_mem_hyperAttainable hΘ hrt
  have hr₀ : r₀ ∈ RadiusDom (Fin 4) := mem_radiusDom_iff.mpr fun i ↦ by
    fin_cases i <;> simp [r₀]
  obtain ⟨r, r_star, C_exp, hC, μ, hμ, hsol, _, hprod, huniq_star, _, hconv⟩ :=
    hyperCalabiFlowR_global_exp_convergence hΘ hk hr₀
  have hrt_prod : ProducesHyperIdealMetric tetrahedronSurface Θ k r_target :=
    (producesHyperIdealMetric_iff hΘ).mpr ⟨hrt, rfl⟩
  have hr_star_eq : r_star = r_target := (huniq_star r_target hrt_prod).symm
  have hne : r 0 ≠ r_star := by
    rw [hsol.apply_zero, hr_star_eq]
    intro heq
    have h1 := congrFun heq 1
    simp [r₀, r_target] at h1
  exact ⟨hΘ, hk, hr₀, r, r_star, C_exp, hC, μ, hμ, hne, hsol, hprod, hconv⟩

/-- Concrete non-stationary witness for the Euclidean combinatorial Calabi flow on
`tetrahedronSurface` with uniform ideal angle $\Theta \equiv \pi / 3$, initial radii
$r_0 = (1, 2, 1, 1)$, and target curvature $k = K^E(1, 1, 1, 1)$ ($r(0) \ne r^*$). -/
theorem tetrahedron_euclidCalabiFlow_witness :
    let Θ : Sym2 (Fin 4) → ℝ := fun _ ↦ Real.pi / 3
    let r_target : Fin 4 → ℝ := fun _ ↦ 1
    let k : Fin 4 → ℝ := euclidIdealCurvature tetrahedronSurface Θ r_target
    let r₀ : Fin 4 → ℝ := ![1, 2, 1, 1]
    IsIdealAngleCond tetrahedronSurface Θ ∧
    IsEuclidAttainable tetrahedronSurface Θ k ∧
    r₀ ∈ RadiusDom (Fin 4) ∧
    ∃ r : ℝ → Fin 4 → ℝ, ∃ r_star : Fin 4 → ℝ, ∃ C_exp > 0, ∃ μ > 0,
      r 0 ≠ r_star ∧
      IsGlobalForwardODESol (euclidCalabiFieldR tetrahedronSurface Θ k)
        (RadiusDom (Fin 4)) r₀ r ∧
      ProducesEuclidIdealMetric tetrahedronSurface Θ k r_star ∧
      (∀ t ∈ Ici 0, ‖r t - r_star‖ ≤ C_exp * Real.exp (-μ * t)) := by
  intro Θ r_target k r₀
  have hΘ := isIdealAngleCond_tetrahedron_pi_div_three
  have hrt : r_target ∈ RadiusDom (Fin 4) := mem_radiusDom_iff.mpr fun _ ↦ zero_lt_one
  have hk : IsEuclidAttainable tetrahedronSurface Θ k :=
    euclidIdealCurvature_mem_euclidAttainable hΘ hrt
  have hr₀ : r₀ ∈ RadiusDom (Fin 4) := mem_radiusDom_iff.mpr fun i ↦ by
    fin_cases i <;> simp [r₀]
  obtain ⟨r, r_star, C_exp, hC, μ, hμ, hsol, _, hprod, _, _, _, _, hconv⟩ :=
    euclidCalabiFlowR_global_exp_convergence hΘ hk hr₀
  have hne : r 0 ≠ r_star := by
    rw [hsol.apply_zero]
    intro heq
    subst heq
    obtain ⟨_, hr₀_curv⟩ := (producesEuclidIdealMetric_iff hΘ).mp hprod
    obtain ⟨c, _, hc_eq⟩ :=
      (euclidIdealCurvature_eq_iff_exists_pos_smul hΘ hrt hr₀).mp hr₀_curv.symm
    have h0 := congrFun hc_eq 0
    have h1 := congrFun hc_eq 1
    simp [r₀, r_target] at h0 h1
    linarith
  exact ⟨hΘ, hk, hr₀, r, r_star, C_exp, hC, μ, hμ, hne, hsol, hprod, hconv⟩

end ConcreteWitnesses

end Papers.arxiv_2501_01678
