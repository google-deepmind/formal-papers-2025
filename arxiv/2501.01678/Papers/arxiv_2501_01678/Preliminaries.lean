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

public import PaperLib.Geometry.DiscreteConformal.SurfaceJacobian

import PaperLib.Geometry.DiscreteConformal.HyperbolicCirclePacking
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Preliminaries on Ideal Circle Patterns and Discrete Curvature Variations

This module formalizes Section 1 and the surface-level results of Section 2 of Shengyu Li and
Zhigang Wang, *Combinatorial Calabi flow for ideal circle pattern* (`arXiv:2501.01678v2`):

1. **Thurston's construction, curvature map `Th`, and attainable curvatures** (Section 1.1–1.2):
   - Positive radius domain `RadiusDom V` ($\mathbb{R}_+^V$), hyperbolic and Euclidean ideal edge
     lengths `hyperIdealEdgeLen` and `euclidIdealEdgeLen`, discrete curvature maps
     `hyperIdealCurvature` and `euclidIdealCurvature` (and their logarithmic coordinate forms
     `hyperIdealCurvatureU` and `euclidIdealCurvatureU`), constant-sum hyperplanes
     `euclidHyperplane` ($\Upsilon_d$), and attainable curvature predicates `IsHyperAttainable`
     and `IsEuclidAttainable`.
2. **Coordinate derivatives**:
   - Exact derivatives of $u_i = \log \tanh(r_i / 2)$ ($du_i / dr_i = 1 / \sinh r_i$,
     $dr_i / du_i = \sinh r_i$) and $u_i = \log r_i$
     ($du_i / dr_i = 1 / r_i$, $dr_i / du_i = e^{u_i}$).
3. **Ideal circle patterns and condition `(C1)`** (Definition 1, Figure 1):
   - Metric-surface ideal circle patterns `IsIdealCirclePattern` and cosine bounds under `(C1)`.
4. **Curvature asymptotics, Jacobian definiteness, and Glickenstein--Thomas estimate** (Section 2):
   - Surface curvature lower bound as $r_i \to +\infty$ (`exists_radius_hyperIdealCurvature_gt`,
     Lemma 3), symmetry, definiteness, and kernel of $L^H(u)$ and $L^E(u)$
     (`hyperIdealJacobian_posDef`, `euclidIdealJacobian_quadForm_pos_on_hyperplane`,
     `euclidIdealJacobian_mulVec_eq_zero_iff`, Lemma 4), smoothness and entry
     signs (`hyperIdealCurvatureU_deriv_offDiag_neg`, `hyperIdealCurvatureU_deriv_diag_pos`), and
     the Glickenstein--Thomas boundary slope estimate (`exists_radius_glickensteinThomas_bound`,
     Lemma 5).

Two-circle configurations and single-triangle angle derivatives (Lemmas 1–3, Figure 2) are
formalized in `Papers/arxiv_2501_01678/TwoCircleTriangles.lean`.

## Main declarations

* `Papers.arxiv_2501_01678.RadiusDom`, `Papers.arxiv_2501_01678.euclidHyperplane`,
  `Papers.arxiv_2501_01678.hyperIdealEdgeLen`, `Papers.arxiv_2501_01678.euclidIdealEdgeLen`,
  `Papers.arxiv_2501_01678.hyperIdealCurvature`,
  `Papers.arxiv_2501_01678.euclidIdealCurvature`,
  `Papers.arxiv_2501_01678.hyperIdealCurvatureU`,
  `Papers.arxiv_2501_01678.euclidIdealCurvatureU`,
  `Papers.arxiv_2501_01678.hyperIdealJacobian`, `Papers.arxiv_2501_01678.euclidIdealJacobian`,
  `Papers.arxiv_2501_01678.IsHyperAttainable`, `Papers.arxiv_2501_01678.IsEuclidAttainable`,
  `Papers.arxiv_2501_01678.IsIdealCirclePattern`,
  `Papers.arxiv_2501_01678.ProducesHyperIdealMetric`,
  `Papers.arxiv_2501_01678.ProducesEuclidIdealMetric`.
* `Papers.arxiv_2501_01678.hasDerivAt_hyperUOfRadius`,
  `Papers.arxiv_2501_01678.hasDerivAt_hyperRadiusOfU`,
  `Papers.arxiv_2501_01678.hasDerivAt_euclidUOfRadius`,
  `Papers.arxiv_2501_01678.hasDerivAt_euclidRadiusOfU`.
* `Papers.arxiv_2501_01678.producesHyperIdealMetric_iff`,
  `Papers.arxiv_2501_01678.producesEuclidIdealMetric_iff`,
  `Papers.arxiv_2501_01678.exists_radius_hyperIdealCurvature_gt`,
  `Papers.arxiv_2501_01678.hyperIdealJacobian_isSymm`,
  `Papers.arxiv_2501_01678.hyperIdealJacobian_posDef`,
  `Papers.arxiv_2501_01678.euclidIdealJacobian_isSymm`,
  `Papers.arxiv_2501_01678.euclidIdealJacobian_mulVec_one`,
  `Papers.arxiv_2501_01678.euclidIdealJacobian_mulVec_eq_zero_iff`,
  `Papers.arxiv_2501_01678.euclidIdealJacobian_quadForm_pos_on_hyperplane`,
  `Papers.arxiv_2501_01678.hyperIdealCurvatureU_deriv_offDiag_neg`,
  `Papers.arxiv_2501_01678.hyperIdealCurvatureU_deriv_diag_pos`,
  `Papers.arxiv_2501_01678.exists_radius_glickensteinThomas_bound`.

## Source correspondence

Read against `ideal-circle-pattern.tex` (`arXiv:2501.01678v2`):
* Section 1.1 (`Definition 1`, Figure 1, `(C1)`): `IsIdealCirclePattern`,
  `idealAngleCond_cosine_bounds`, `idealAngleCond_isStructCond`.
* Section 1.1–1.2 (Eq. (1.1), Eq. (1.2), Eq. (1.3)): `RadiusDom`,
  `hyperIdealEdgeLen`, `euclidIdealEdgeLen`, `hyperIdealCurvature`, `euclidIdealCurvature`,
  `hyperIdealCurvatureU`, `euclidIdealCurvatureU`, `IsHyperAttainable`, `IsEuclidAttainable`,
  `ProducesHyperIdealMetric`, `ProducesEuclidIdealMetric`, `producesHyperIdealMetric_iff`,
  `producesEuclidIdealMetric_iff`.
* Section 2, Lemma 3 (surface curvature bound Eq. (3.2)):
  `exists_radius_hyperIdealCurvature_gt`.
* Section 2, Lemma 4 (`[GHZ2, Lemmas 2.1 and 3.1]`):
  `hyperIdealJacobian_isSymm`, `hyperIdealJacobian_posDef`, `euclidIdealJacobian_isSymm`,
  `euclidIdealJacobian_mulVec_one`, `euclidIdealJacobian_mulVec_eq_zero_iff`,
  `euclidIdealJacobian_quadForm_pos_on_hyperplane`.
* Section 2, Lemma 5: `exists_radius_glickensteinThomas_bound`.
-/

public section

namespace Papers.arxiv_2501_01678

open DiscreteConformal Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

/-! ### 1. Radius Domain, Ideal Edge Lengths, Curvature Map `Th`, and Attainability -/

section Setup

variable {V : Type*}

/-- Positive radius cone $\mathbb{R}_+^V = \{r : V \to \mathbb{R} \mid \forall i,\, r_i > 0\}$. -/
@[nolint defsWithUnderscore]
def RadiusDom (V : Type*) : Set (V → ℝ) := {r | ∀ i : V, 0 < r i}

lemma radiusDom_def (V : Type*) : RadiusDom V = {r | ∀ i : V, 0 < r i} := by rfl

@[simp, grind =]
lemma mem_radiusDom_iff {r : V → ℝ} : r ∈ RadiusDom V ↔ ∀ i : V, 0 < r i := by rfl

/-- `RadiusDom V` is open when `V` is finite. -/
lemma isOpen_radiusDom (V : Type*) [Finite V] : IsOpen (RadiusDom V) := by
  rw [radiusDom_def, show {r : V → ℝ | ∀ i : V, 0 < r i} = ⋂ i : V, {r : V → ℝ | 0 < r i} by
    ext r; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- Constant-sum hyperplane $\Upsilon_d = \{u : V \to \mathbb{R} \mid \sum_{i \in V} u_i = d\}$. -/
@[nolint defsWithUnderscore]
def euclidHyperplane (V : Type*) [Fintype V] (d : ℝ) : Set (V → ℝ) :=
  {u | ∑ i : V, u i = d}

lemma euclidHyperplane_def (V : Type*) [Fintype V] (d : ℝ) :
    euclidHyperplane V d = {u | ∑ i : V, u i = d} := by rfl

@[simp, grind =]
lemma mem_euclidHyperplane_iff [Fintype V] {d : ℝ} {u : V → ℝ} :
    u ∈ euclidHyperplane V d ↔ ∑ i : V, u i = d := by rfl

/-- Hyperbolic Thurston edge length
$l_{ij} = \mathrm{arcosh}(\cosh r_i \cosh r_j + \sinh r_i \sinh r_j \cos \Theta(e))$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperIdealEdgeLen (Θ : Sym2 V → ℝ) (r : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j ↦ Real.arcosh
    (Real.cosh (r i) * Real.cosh (r j) + Real.sinh (r i) * Real.sinh (r j) * Real.cos (Θ s(i, j))),
    fun i j ↦ by simp only [Sym2.eq_swap]; congr 1; ring⟩ e

@[simp, grind =]
lemma hyperIdealEdgeLen_mk (Θ : Sym2 V → ℝ) (r : V → ℝ) (i j : V) :
    hyperIdealEdgeLen Θ r s(i, j) = Real.arcosh
      (Real.cosh (r i) * Real.cosh (r j) +
        Real.sinh (r i) * Real.sinh (r j) * Real.cos (Θ s(i, j))) := by
  rfl

/-- Euclidean Thurston edge length
$l_{ij} = \sqrt{r_i^2 + r_j^2 + 2 r_i r_j \cos \Theta(e)}$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidIdealEdgeLen (Θ : Sym2 V → ℝ) (r : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j ↦ Real.sqrt
    (r i ^ 2 + r j ^ 2 + 2 * r i * r j * Real.cos (Θ s(i, j))),
    fun i j ↦ by simp only [Sym2.eq_swap]; congr 1; ring⟩ e

@[simp, grind =]
lemma euclidIdealEdgeLen_mk (Θ : Sym2 V → ℝ) (r : V → ℝ) (i j : V) :
    euclidIdealEdgeLen Θ r s(i, j) =
      Real.sqrt (r i ^ 2 + r j ^ 2 + 2 * r i * r j * Real.cos (Θ s(i, j))) := by
  rfl

variable [Fintype V] [DecidableEq V]

/-- Hyperbolic curvature map $Th_H(u)$ in logarithmic coordinates $u \in \mathbb{R}_-^V$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperIdealCurvatureU (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (u : V → ℝ) : V → ℝ :=
  hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u

lemma hyperIdealCurvatureU_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) :
    hyperIdealCurvatureU T Θ u =
      hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u := by rfl

@[simp, grind =]
lemma hyperIdealCurvatureU_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) (i : V) :
    hyperIdealCurvatureU T Θ u i =
      hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i := by rfl

/-- Euclidean curvature map $Th_E(u)$ in logarithmic coordinates $u \in \mathbb{R}^V$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidIdealCurvatureU (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (u : V → ℝ) : V → ℝ :=
  euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u

lemma euclidIdealCurvatureU_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) :
    euclidIdealCurvatureU T Θ u =
      euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u := by rfl

@[simp, grind =]
lemma euclidIdealCurvatureU_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) (i : V) :
    euclidIdealCurvatureU T Θ u i =
      euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i := by rfl

/-- Hyperbolic curvature map $Th_H(r)$ in radius coordinates $r \in \mathbb{R}_+^V$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperIdealCurvature (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (r : V → ℝ) : V → ℝ :=
  hyperIdealCurvatureU T Θ (hyperSurfaceUOfRadius r)

lemma hyperIdealCurvature_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (r : V → ℝ) :
    hyperIdealCurvature T Θ r = hyperIdealCurvatureU T Θ (hyperSurfaceUOfRadius r) := by rfl

@[simp, grind =]
lemma hyperIdealCurvature_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (r : V → ℝ) (i : V) :
    hyperIdealCurvature T Θ r i =
      hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) (hyperSurfaceUOfRadius r) i := by
  rfl

/-- Euclidean curvature map $Th_E(r)$ in radius coordinates $r \in \mathbb{R}_+^V$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidIdealCurvature (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (r : V → ℝ) : V → ℝ :=
  euclidIdealCurvatureU T Θ (euclidSurfaceUOfRadius r)

lemma euclidIdealCurvature_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (r : V → ℝ) :
    euclidIdealCurvature T Θ r = euclidIdealCurvatureU T Θ (euclidSurfaceUOfRadius r) := by rfl

@[simp, grind =]
lemma euclidIdealCurvature_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (r : V → ℝ) (i : V) :
    euclidIdealCurvature T Θ r i =
      euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
        (euclidSurfaceUOfRadius r) i := by rfl

/-- Hyperbolic Jacobian matrix $L^H(u) = (\partial K_i^H / \partial u_j)$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperIdealJacobian (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (u : V → ℝ) : Matrix V V ℝ :=
  hyperSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u

lemma hyperIdealJacobian_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) :
    hyperIdealJacobian T Θ u =
      hyperSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u := by rfl

@[simp, grind =]
lemma hyperIdealJacobian_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) (i j : V) :
    hyperIdealJacobian T Θ u i j =
      hyperSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i j := by rfl

/-- Euclidean Jacobian matrix $L^E(u) = (\partial K_i^E / \partial u_j)$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidIdealJacobian (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (u : V → ℝ) : Matrix V V ℝ :=
  euclidSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u

lemma euclidIdealJacobian_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) :
    euclidIdealJacobian T Θ u =
      euclidSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u := by rfl

@[simp, grind =]
lemma euclidIdealJacobian_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ)
    (i j : V) :
    euclidIdealJacobian T Θ u i j =
      euclidSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i j := by rfl

/-- A target curvature vector $\overline{K} = (k_i)_{i \in V}$ is **hyperbolic attainable** if
$k_i < 2\pi$ for all $i \in V$ and
$\sum_{v_i \in A} k_i > 2\pi |A| - 2 \sum_{e \in E,\, \partial e \cap A \neq \emptyset} \Theta(e)$
for every nonempty subset $A \subseteq V$. -/
@[nolint defsWithUnderscore]
def IsHyperAttainable (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k : V → ℝ) : Prop :=
  (∀ i : V, k i < 2 * Real.pi) ∧
    ∀ A : Finset V, A.Nonempty →
      2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e < ∑ i ∈ A, k i

lemma isHyperAttainable_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k : V → ℝ) :
    IsHyperAttainable T Θ k =
      ((∀ i : V, k i < 2 * Real.pi) ∧
        ∀ A : Finset V, A.Nonempty →
          2 * Real.pi * (A.card : ℝ) -
            2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e < ∑ i ∈ A, k i) := by rfl

@[simp, grind =]
lemma isHyperAttainable_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ} {k : V → ℝ} :
    IsHyperAttainable T Θ k ↔
      (∀ i : V, k i < 2 * Real.pi) ∧
        ∀ A : Finset V, A.Nonempty →
          2 * Real.pi * (A.card : ℝ) -
            2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e < ∑ i ∈ A, k i := by rfl

/-- A target curvature vector $\overline{K} = (k_i)_{i \in V}$ is **Euclidean attainable** if
$k_i < 2\pi$ for all $i \in V$ and
$\sum_{v_i \in A} k_i \ge 2\pi |A| - 2 \sum_{e \in E,\, \partial e \cap A \neq \emptyset} \Theta(e)$
for every nonempty subset $A \subseteq V$, with equality if and only if $A = V$. -/
@[nolint defsWithUnderscore]
def IsEuclidAttainable (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k : V → ℝ) : Prop :=
  (∀ i : V, k i < 2 * Real.pi) ∧
    ∀ A : Finset V, A.Nonempty →
      (2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e ≤ ∑ i ∈ A, k i) ∧
      (2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e = ∑ i ∈ A, k i ↔
          A = Finset.univ)

lemma isEuclidAttainable_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k : V → ℝ) :
    IsEuclidAttainable T Θ k =
      ((∀ i : V, k i < 2 * Real.pi) ∧
        ∀ A : Finset V, A.Nonempty →
          (2 * Real.pi * (A.card : ℝ) -
            2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e ≤ ∑ i ∈ A, k i) ∧
          (2 * Real.pi * (A.card : ℝ) -
            2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e = ∑ i ∈ A, k i ↔
              A = Finset.univ)) := by rfl

@[simp, grind =]
lemma isEuclidAttainable_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ} {k : V → ℝ} :
    IsEuclidAttainable T Θ k ↔
      (∀ i : V, k i < 2 * Real.pi) ∧
        ∀ A : Finset V, A.Nonempty →
          (2 * Real.pi * (A.card : ℝ) -
            2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e ≤ ∑ i ∈ A, k i) ∧
          (2 * Real.pi * (A.card : ℝ) -
            2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e = ∑ i ∈ A, k i ↔
              A = Finset.univ) := by rfl

end Setup

/-! ### 2. Derivatives of Conformal Coordinate Reparameterizations -/

section CoordinateDerivatives

/-- Derivative of the hyperbolic conformal change of variables $u(r) = \log \tanh(r / 2)$:
$\frac{du}{dr} = \frac{1}{\sinh r}$ for $r > 0$. -/
theorem hasDerivAt_hyperUOfRadius {r : ℝ} (hr : 0 < r) :
    HasDerivAt hyperUOfRadius (1 / Real.sinh r) r := by
  have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) r := by
    simpa using (hasDerivAt_id r).div_const (2 : ℝ)
  have hcosh_ne : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos (r / 2)).ne'
  have htanh : HasDerivAt (fun x : ℝ ↦ Real.tanh (x / 2))
      ((1 / Real.cosh (r / 2) ^ 2) * (1 / 2)) r := by
    have hnum : HasDerivAt (fun x : ℝ ↦ Real.sinh (x / 2)) (Real.cosh (r / 2) * (1 / 2)) r :=
      hhalf.sinh
    have hden : HasDerivAt (fun x : ℝ ↦ Real.cosh (x / 2)) (Real.sinh (r / 2) * (1 / 2)) r :=
      hhalf.cosh
    have hfun : (fun x : ℝ ↦ Real.tanh (x / 2)) =
        fun x ↦ Real.sinh (x / 2) / Real.cosh (x / 2) :=
      funext fun x ↦ Real.tanh_eq_sinh_div_cosh (x / 2)
    rw [hfun]
    refine (hnum.div hden hcosh_ne).congr_deriv ?_
    have hid : Real.cosh (r / 2) ^ 2 - Real.sinh (r / 2) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (r / 2)
    field_simp
    linarith
  have htanh_pos : 0 < Real.tanh (r / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hr)) (Real.cosh_pos (r / 2))
  have hlog : HasDerivAt hyperUOfRadius
      (((1 / Real.cosh (r / 2) ^ 2) * (1 / 2)) / Real.tanh (r / 2)) r := by
    rw [show hyperUOfRadius = fun x ↦ Real.log (Real.tanh (x / 2)) from
      funext hyperUOfRadius_def]
    exact htanh.log htanh_pos.ne'
  refine hlog.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, show r = 2 * (r / 2) by ring, Real.sinh_two_mul]
  have hsinh_ne : Real.sinh (r / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hr)).ne'
  field_simp

/-- Derivative of the inverse hyperbolic radius map $r(u)$ for $u < 0$:
$\frac{dr}{du} = \sinh(r(u))$. -/
theorem hasDerivAt_hyperRadiusOfU {u : ℝ} (hu : u < 0) :
    HasDerivAt hyperRadiusOfU (Real.sinh (hyperRadiusOfU u)) u := by
  have hd_pos : 0 < 1 - Real.exp (2 * u) := by
    simpa using one_sub_mul_exp_two_pos (Or.inr rfl) (fun _ ↦ hu)
  have h2_deriv : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp x) (2 * Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_mul 2
  have hexp2_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * u)) u := by
    have h := (Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
    simpa [Function.comp_def, mul_comm] using h
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (2 * x)) (-(2 * Real.exp (2 * u))) u :=
    (hexp2_deriv.const_sub 1).congr_deriv (by ring)
  have hg_deriv : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp x / (1 - Real.exp (2 * x)))
      (2 * Real.exp u * (1 + Real.exp (2 * u)) / (1 - Real.exp (2 * u)) ^ 2) u := by
    refine (h2_deriv.div hden_deriv hd_pos.ne').congr_deriv ?_
    field_simp [hd_pos.ne']
    ring
  have hsqrt : √(1 + hyperVertexSinh 1 u ^ 2) = hyperVertexCosh 1 u := by
    have hpos := hyperVertexCosh_pos (Or.inr rfl) (fun _ ↦ hu)
    have hd1 : 1 - (1 : ℝ) * Real.exp (2 * u) ≠ 0 := by simpa using hd_pos.ne'
    have hsq : 1 + hyperVertexSinh 1 u ^ 2 = hyperVertexCosh 1 u ^ 2 := by
      linarith [hyperVertexCosh_sq_sub_mul_sinh_sq (t := u) (Or.inr rfl) hd1]
    rw [hsq, Real.sqrt_sq hpos.le]
  have hsinh_eq : (fun x : ℝ ↦ 2 * Real.exp x / (1 - Real.exp (2 * x))) =
      hyperVertexSinh 1 := funext fun x ↦ (hyperVertexSinh_one x).symm
  rw [hsinh_eq] at hg_deriv
  have harsinh := hg_deriv.arsinh
  have hfun : (fun x : ℝ ↦ Real.arsinh (hyperVertexSinh 1 x)) = hyperRadiusOfU :=
    funext fun x ↦ (hyperRadiusOfU_def x).symm
  rw [hfun] at harsinh
  refine harsinh.congr_deriv ?_
  rw [hsqrt, smul_eq_mul, hyperVertexCosh_one, sinh_hyperRadiusOfU, hyperVertexSinh_one]
  have hc_pos : 0 < 1 + Real.exp (2 * u) := by positivity
  field_simp [hd_pos.ne', hc_pos.ne']

/-- Derivative of the Euclidean logarithmic coordinate $u(r) = \log r$:
$\frac{du}{dr} = \frac{1}{r}$ for $r > 0$. -/
theorem hasDerivAt_euclidUOfRadius {r : ℝ} (hr : 0 < r) :
    HasDerivAt Real.log (1 / r) r := by
  simpa [one_div] using Real.hasDerivAt_log hr.ne'

/-- Derivative of the inverse Euclidean radius map $r(u) = e^u$:
$\frac{dr}{du} = e^u$. -/
theorem hasDerivAt_euclidRadiusOfU (u : ℝ) :
    HasDerivAt Real.exp (Real.exp u) u :=
  Real.hasDerivAt_exp u

end CoordinateDerivatives

/-! ### 3. Ideal Circle Patterns (Definition 1) and Condition (C1) -/

section IdealCirclePatterns

/-- A $\mathcal{T}$-type circle pattern on a metric surface `(S, dist)` with injective circle
centers `center : V → S` and positive radii `r : V → ℝ` is **ideal** if:
1. there is a bijection `e` between the triangular faces of $\mathcal{T}$ and the connected
   components (interstices) of $S \setminus \bigcup_{v \in V} \mathbb{D}_v$; and
2. every interstice `e f` consists of a single point lying on the boundary circle of every vertex
   of `f`. -/
@[nolint defsWithUnderscore]
def IsIdealCirclePattern {V S : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace S]
    (T : TriangulatedSurface V) (center : V → S) (r : V → ℝ) : Prop :=
  Function.Injective center ∧
    (∀ v : V, 0 < r v) ∧
    let F : Set S := (⋃ v : V, Metric.ball (center v) (r v))ᶜ
    ∃ e : {f // f ∈ T.faces} ≃ {C : Set S // ∃ x ∈ F, C = connectedComponentIn F x},
      ∀ f : {f // f ∈ T.faces},
        (∃! p : S, p ∈ (e f : Set S)) ∧
        ∀ p ∈ (e f : Set S), ∀ v ∈ f.1, dist p (center v) = r v

lemma isIdealCirclePattern_def {V S : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace S]
    (T : TriangulatedSurface V) (center : V → S) (r : V → ℝ) :
    IsIdealCirclePattern T center r =
      (Function.Injective center ∧
        (∀ v : V, 0 < r v) ∧
        let F : Set S := (⋃ v : V, Metric.ball (center v) (r v))ᶜ
        ∃ e : {f // f ∈ T.faces} ≃ {C : Set S // ∃ x ∈ F, C = connectedComponentIn F x},
          ∀ f : {f // f ∈ T.faces},
            (∃! p : S, p ∈ (e f : Set S)) ∧
            ∀ p ∈ (e f : Set S), ∀ v ∈ f.1, dist p (center v) = r v) := by rfl

@[simp, grind =]
lemma isIdealCirclePattern_iff {V S : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace S]
    {T : TriangulatedSurface V} {center : V → S} {r : V → ℝ} :
    IsIdealCirclePattern T center r ↔
      Function.Injective center ∧
        (∀ v : V, 0 < r v) ∧
        let F : Set S := (⋃ v : V, Metric.ball (center v) (r v))ᶜ
        ∃ e : {f // f ∈ T.faces} ≃ {C : Set S // ∃ x ∈ F, C = connectedComponentIn F x},
          ∀ f : {f // f ∈ T.faces},
            (∃! p : S, p ∈ (e f : Set S)) ∧
            ∀ p ∈ (e f : Set S), ∀ v ∈ f.1, dist p (center v) = r v := by rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under condition `(C1)`, all edge cosines $\eta(e) = \cos\Theta(e)$ lie strictly in $(-1, 1)$. -/
lemma idealAngleCond_cosine_bounds {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    ∀ e ∈ T.edges, -1 < Real.cos (Θ e) ∧ Real.cos (Θ e) < 1 := fun e he ↦
  ⟨Real.cos_pi.symm.trans_lt
      (Real.strictAntiOn_cos ⟨(hΘ.1 e he).1.le, (hΘ.1 e he).2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩
        (hΘ.1 e he).2),
   (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨(hΘ.1 e he).1.le, (hΘ.1 e he).2.le⟩
      (hΘ.1 e he).1).trans_eq Real.cos_zero⟩

/-- Under condition `(C1)`, the cosine weights $\eta(e) = \cos\Theta(e)$ satisfy the generalized
Thurston structure condition `IsStructCond T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))`. -/
lemma idealAngleCond_isStructCond {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    IsStructCond T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) :=
  hΘ.isGeneralizedThurston.isStructCond

/-- A positive radius vector `r` produces a **hyperbolic ideal circle pattern metric** on `T` with
exterior intersection angles `Θ` and discrete curvatures `k` via Thurston's construction if `r`
lies in `RadiusDom V`, every face of `T` carries a strictly non-degenerate hyperbolic geodesic
triangle with edge lengths given by `hyperIdealEdgeLen Θ r`, and `hyperIdealCurvature T Θ r = k`. -/
@[nolint defsWithUnderscore]
def ProducesHyperIdealMetric (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k r : V → ℝ) : Prop :=
  r ∈ RadiusDom V ∧
    (∀ f (hf : f ∈ T.faces),
      let g := faceVerts f (T.face_card f hf)
      IsHyperTriAdmissible (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
        (triVert g (hyperSurfaceUOfRadius r)) ∧
      ∀ a : Fin 3,
        hyperEdgeLen (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
          (triVert g (hyperSurfaceUOfRadius r)) a =
          hyperIdealEdgeLen Θ r s(g (triNext a), g (triPrev a))) ∧
    hyperIdealCurvature T Θ r = k

lemma producesHyperIdealMetric_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k r : V → ℝ) :
    ProducesHyperIdealMetric T Θ k r =
      (r ∈ RadiusDom V ∧
        (∀ f (hf : f ∈ T.faces),
          let g := faceVerts f (T.face_card f hf)
          IsHyperTriAdmissible (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
            (triVert g (hyperSurfaceUOfRadius r)) ∧
          ∀ a : Fin 3,
            hyperEdgeLen (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
              (triVert g (hyperSurfaceUOfRadius r)) a =
              hyperIdealEdgeLen Θ r s(g (triNext a), g (triPrev a))) ∧
        hyperIdealCurvature T Θ r = k) := by rfl

/-- A positive radius vector `r` produces a **Euclidean ideal circle pattern metric** on `T` with
exterior intersection angles `Θ` and discrete curvatures `k` via Thurston's construction if `r`
lies in `RadiusDom V`, every face of `T` carries a strictly non-degenerate Euclidean geodesic
triangle with edge lengths given by `euclidIdealEdgeLen Θ r`, and
`euclidIdealCurvature T Θ r = k`. -/
@[nolint defsWithUnderscore]
def ProducesEuclidIdealMetric (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k r : V → ℝ) : Prop :=
  r ∈ RadiusDom V ∧
    (∀ f (hf : f ∈ T.faces),
      let g := faceVerts f (T.face_card f hf)
      IsEuclidTriAdmissible (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
        (triVert g (euclidSurfaceUOfRadius r)) ∧
      ∀ a : Fin 3,
        euclidEdgeLen (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
          (triVert g (euclidSurfaceUOfRadius r)) a =
          euclidIdealEdgeLen Θ r s(g (a + 1), g (a + 2))) ∧
    euclidIdealCurvature T Θ r = k

lemma producesEuclidIdealMetric_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k r : V → ℝ) :
    ProducesEuclidIdealMetric T Θ k r =
      (r ∈ RadiusDom V ∧
        (∀ f (hf : f ∈ T.faces),
          let g := faceVerts f (T.face_card f hf)
          IsEuclidTriAdmissible (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
            (triVert g (euclidSurfaceUOfRadius r)) ∧
          ∀ a : Fin 3,
            euclidEdgeLen (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
              (triVert g (euclidSurfaceUOfRadius r)) a =
              euclidIdealEdgeLen Θ r s(g (a + 1), g (a + 2))) ∧
        euclidIdealCurvature T Θ r = k) := by rfl

/-- Under condition `(C1)`, `ProducesHyperIdealMetric T Θ k r` holds if and only if
`r ∈ RadiusDom V` and `hyperIdealCurvature T Θ r = k`. -/
theorem producesHyperIdealMetric_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r : V → ℝ} :
    ProducesHyperIdealMetric T Θ k r ↔ r ∈ RadiusDom V ∧ hyperIdealCurvature T Θ r = k := by
  rw [producesHyperIdealMetric_def]
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hr, hk⟩ ↦ ⟨hr, fun f hf ↦ ?_, hk⟩⟩
  let g := faceVerts f (T.face_card f hf)
  have hu : hyperSurfaceUOfRadius r ∈ hyperSurfaceUDom V := hyperSurfaceUOfRadius_mem hr
  have hcos := idealAngleCond_cosine_bounds hΘ
  have hS := idealAngleCond_isStructCond hΘ
  refine ⟨isHyperTriAdmissible_of_thurston
    (fun m ↦ ⟨(hcos _ (face_triEdge_mem_edges T hf m)).1,
      (hcos _ (face_triEdge_mem_edges T hf m)).2.le⟩)
    (hS.hyperTriStructCond hf g (image_faceVerts f _)) (fun m ↦ hu (g m)), fun a ↦ ?_⟩
  rw [hyperEdgeLen_def,
    hyperCoshEdgeLen_one_eq_radius (u := triVert g (hyperSurfaceUOfRadius r))
      (fun m ↦ hu (g m)) a]
  simp only [triVert_apply, hyperSurfaceUOfRadius_apply, hyperIdealEdgeLen_mk]
  rw [hyperRadiusOfU_hyperUOfRadius (hr (g (triNext a))),
    hyperRadiusOfU_hyperUOfRadius (hr (g (triPrev a)))]
  have hedge :
      triEdge g (fun e ↦ Real.cos (Θ e)) a = Real.cos (Θ s(g (triNext a), g (triPrev a))) := by
    fin_cases a <;> rfl
  rw [hedge]; congr 1; ring

/-- Under condition `(C1)`, `ProducesEuclidIdealMetric T Θ k r` holds if and only if
`r ∈ RadiusDom V` and `euclidIdealCurvature T Θ r = k`. -/
theorem producesEuclidIdealMetric_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r : V → ℝ} :
    ProducesEuclidIdealMetric T Θ k r ↔ r ∈ RadiusDom V ∧ euclidIdealCurvature T Θ r = k := by
  rw [producesEuclidIdealMetric_def]
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hr, hk⟩ ↦ ⟨hr, fun f hf ↦ ?_, hk⟩⟩
  let g := faceVerts f (T.face_card f hf)
  have hcos := idealAngleCond_cosine_bounds hΘ
  have hS := idealAngleCond_isStructCond hΘ
  refine ⟨isEuclidTriAdmissible_of_thurston
    (fun m ↦ ⟨(hcos _ (face_triEdge_mem_edges T hf m)).1,
      (hcos _ (face_triEdge_mem_edges T hf m)).2.le⟩)
    (hS.euclidTriStructCond hf g (image_faceVerts f _))
    (triVert g (euclidSurfaceUOfRadius r)), fun a ↦ ?_⟩
  rw [euclidEdgeLen_def, euclidEdgeLenSq_eq_exp]
  simp only [triVert_apply, euclidSurfaceUOfRadius_apply, triEdge_apply, euclidIdealEdgeLen_mk,
    one_mul]
  rw [Real.exp_log (hr (g (a + 1))), Real.exp_log (hr (g (a + 2)))]
  congr 1; ring

end IdealCirclePatterns

/-! ### 4. Curvature Asymptotics, Jacobian Definiteness, and Boundary Slope -/

section SurfaceProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def vertFaceIdx (f : Finset V) (hf : f.card = 3) (i : V) (hi : i ∈ f) :
    Fin 3 :=
  Classical.choose (Finset.mem_image.mp ((image_faceVerts f hf).symm ▸ hi))

omit [Fintype V] in
private lemma faceVerts_vertFaceIdx (f : Finset V) (hf : f.card = 3) (i : V) (hi : i ∈ f) :
    faceVerts f hf (vertFaceIdx f hf i hi) = i :=
  (Classical.choose_spec (Finset.mem_image.mp ((image_faceVerts f hf).symm ▸ hi))).2

/-- For any vertex $i \in V$ and $\eta < 1$, there exists $M > 0$ such that
$K_i^H(u) > 2\pi\eta$ whenever $r_i(u) > M$. -/
theorem exists_radius_hyperIdealCurvature_gt {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (i : V) {η₀ : ℝ} (hη₀ : η₀ < 1) :
    ∃ M > 0, ∀ u ∈ hyperSurfaceUDom V, M < hyperSurfaceRadiusOfU u i →
      2 * Real.pi * η₀ < hyperIdealCurvatureU T Θ u i := by
  have hcos := idealAngleCond_cosine_bounds hΘ
  have hS := idealAngleCond_isStructCond hΘ
  let facesI := T.facesAt i
  obtain ⟨f₀, hf₀, hif₀⟩ := T.vertex_in_face i
  have hfacesI_ne : facesI.Nonempty := ⟨f₀, (T.mem_facesAt_iff i f₀).mpr ⟨hf₀, hif₀⟩⟩
  have hcard_pos : (0 : ℝ) < (facesI.card : ℝ) :=
    Nat.cast_pos.mpr hfacesI_ne.card_pos
  have hε_pos : 0 < 2 * Real.pi * (1 - η₀) / (facesI.card : ℝ) := by
    have h1 : 0 < 1 - η₀ := sub_pos.mpr hη₀
    positivity
  have hface_bnd : ∀ (f : {f // f ∈ T.faces}) (hi : i ∈ f.1),
      ∃ R > 0, ∀ u ∈ hyperSurfaceUDom V, R < hyperSurfaceRadiusOfU u i →
        hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f.1 (T.face_card f.1 f.2)
          i hi < 2 * Real.pi * (1 - η₀) / (facesI.card : ℝ) := by
    intro f hi
    let g := faceVerts f.1 (T.face_card f.1 f.2)
    let a₀ := vertFaceIdx f.1 (T.face_card f.1 f.2) i hi
    have ha₀ : g a₀ = i := faceVerts_vertFaceIdx f.1 (T.face_card f.1 f.2) i hi
    obtain ⟨R, hR, hlt⟩ := exists_radius_hyperAngle_lt_of_thurston
      (fun k ↦ ⟨(hcos _ (face_triEdge_mem_edges T f.2 k)).1,
        (hcos _ (face_triEdge_mem_edges T f.2 k)).2.le⟩)
      (hS.hyperTriStructCond f.2 g (image_faceVerts f.1 _)) a₀ hε_pos
    refine ⟨R, hR, fun u hu hRu ↦ ?_⟩
    have heq := hyperFaceCornerAngle_faceVerts (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f.1
      (T.face_card f.1 f.2) a₀
    have heq' : hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f.1
        (T.face_card f.1 f.2) i hi =
        hyperAngle (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) a₀ := by
      convert heq using 2 <;> [exact ha₀.symm; rfl]
    rw [heq']
    apply hlt (triVert g u) (fun c ↦ hu (g c))
    simpa [triVert_apply, ha₀, hyperSurfaceRadiusOfU_apply] using hRu
  let Rfn : Finset V → ℝ := fun f ↦
    if hf : f ∈ T.faces ∧ i ∈ f then Classical.choose (hface_bnd ⟨f, hf.1⟩ hf.2) else 1
  refine ⟨facesI.sup' hfacesI_ne Rfn, ?_, fun u hu hRu ↦ ?_⟩
  · have hpos_f₀ : 0 < Rfn f₀ := by
      dsimp only [Rfn]; rw [dite_eq_left ⟨hf₀, hif₀⟩]
      exact (Classical.choose_spec (hface_bnd ⟨f₀, hf₀⟩ hif₀)).1
    exact lt_of_lt_of_le hpos_f₀
      (Finset.le_sup' Rfn ((T.mem_facesAt_iff i f₀).mpr ⟨hf₀, hif₀⟩))
  · have hsum_lt : T.coneAngle (fun f hf v hv ↦
        hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f (T.face_card f hf) v hv) i <
        2 * Real.pi * (1 - η₀) := by
      rw [TriangulatedSurface.coneAngle_def]
      have hterm_le : ∀ f ∈ T.faces.attach,
          (if hi : i ∈ f.1 then hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
            u f.1 (T.face_card f.1 f.2) i hi else 0) ≤
            if i ∈ f.1 then 2 * Real.pi * (1 - η₀) / (facesI.card : ℝ) else 0 := fun f _ ↦ by
        by_cases hi : i ∈ f.1
        · rw [dite_eq_left hi, ite_eq_left hi]
          have hle_sup : Rfn f.1 ≤ facesI.sup' hfacesI_ne Rfn :=
            Finset.le_sup' Rfn ((T.mem_facesAt_iff i f.1).mpr ⟨f.2, hi⟩)
          have hRfn : Rfn f.1 = Classical.choose (hface_bnd f hi) := by
            dsimp only [Rfn]; rw [dite_eq_left ⟨f.2, hi⟩]
          exact ((Classical.choose_spec (hface_bnd f hi)).2 u hu
            (lt_of_le_of_lt (hRfn ▸ hle_sup) hRu)).le
        · rw [dite_eq_right hi, ite_eq_right hi]
      have hterm_lt : ∃ f ∈ T.faces.attach,
          (if hi : i ∈ f.1 then hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
            u f.1 (T.face_card f.1 f.2) i hi else 0) <
            if i ∈ f.1 then 2 * Real.pi * (1 - η₀) / (facesI.card : ℝ) else 0 := by
        refine ⟨⟨f₀, hf₀⟩, Finset.mem_attach _ _, ?_⟩
        rw [dite_eq_left hif₀, ite_eq_left hif₀]
        have hle_sup : Rfn f₀ ≤ facesI.sup' hfacesI_ne Rfn :=
          Finset.le_sup' Rfn ((T.mem_facesAt_iff i f₀).mpr ⟨hf₀, hif₀⟩)
        have hRfn : Rfn f₀ = Classical.choose (hface_bnd ⟨f₀, hf₀⟩ hif₀) := by
          dsimp only [Rfn]; rw [dite_eq_left ⟨hf₀, hif₀⟩]
        exact (Classical.choose_spec (hface_bnd ⟨f₀, hf₀⟩ hif₀)).2 u hu
          (lt_of_le_of_lt (hRfn ▸ hle_sup) hRu)
      refine (Finset.sum_lt_sum hterm_le hterm_lt).trans_eq ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (T.faces.attach.filter fun f ↦ i ∈ f.1).card = facesI.card := by
        rw [← Finset.card_attach (s := facesI)]
        refine Finset.card_bij
          (fun f hf ↦ ⟨f.1, (T.mem_facesAt_iff i f.1).mpr ⟨f.2, (Finset.mem_filter.mp hf).2⟩⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {f // f ∈ facesI} → Finset V) h))
          ?_
        intro f _
        have hf := (T.mem_facesAt_iff i f.1).mp f.2
        exact ⟨⟨f.1, hf.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf.2⟩, rfl⟩
      rw [hcard_eq]
      field_simp [hcard_pos.ne']
    rw [hyperIdealCurvatureU_def, hyperSurfaceCurvature_def,
      TriangulatedSurface.combinatorialCurvature_def]
    linarith

/-- Under `(C1)`, every vertex curvature satisfies $K_i^H(u) < 2\pi$. -/
theorem hyperIdealCurvatureU_lt_two_pi {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) (i : V) :
    hyperIdealCurvatureU T Θ u i < 2 * Real.pi := by
  rw [hyperIdealCurvatureU_apply]
  exact hyperSurfaceCurvature_lt_two_pi (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
    (idealAngleCond_cosine_bounds hΘ e he).2.le⟩) (idealAngleCond_isStructCond hΘ) hu i

/-- Under `(C1)`, every Euclidean vertex curvature satisfies $K_i^E(u) < 2\pi$. -/
theorem euclidIdealCurvatureU_lt_two_pi {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u : V → ℝ) (i : V) :
    euclidIdealCurvatureU T Θ u i < 2 * Real.pi := by
  rw [euclidIdealCurvatureU_apply]
  exact euclidSurfaceCurvature_lt_two_pi (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
    (idealAngleCond_cosine_bounds hΘ e he).2.le⟩) (idealAngleCond_isStructCond hΘ) u i

/-- Discrete Euclidean Gauss--Bonnet: $\sum_{i \in V} K_i^E(u) = 2\pi\chi(M)$. -/
theorem sum_euclidIdealCurvatureU_eq_two_pi_eulerChar {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u : V → ℝ) :
    ∑ i : V, euclidIdealCurvatureU T Θ u i = 2 * Real.pi * (T.eulerChar : ℝ) := by
  simp only [euclidIdealCurvatureU_apply]
  exact sum_euclidSurfaceCurvature_eq_two_pi_eulerChar
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) u

/-- Euclidean scale invariance: $K^E(u + c\mathbf{1}) = K^E(u)$. -/
theorem euclidIdealCurvatureU_add_const (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (u : V → ℝ) (c : ℝ) :
    euclidIdealCurvatureU T Θ (fun i ↦ u i + c) = euclidIdealCurvatureU T Θ u := by
  rw [euclidIdealCurvatureU_def, euclidIdealCurvatureU_def]
  exact euclidSurfaceCurvature_add_const T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u c

/-- Symmetry of the hyperbolic Jacobian matrix $L^H(u)$. -/
theorem hyperIdealJacobian_isSymm (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) :
    (hyperIdealJacobian T Θ u).IsSymm := by
  rw [hyperIdealJacobian_def]
  exact hyperSurfaceJacobian_isSymm T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u

/-- Strict positive definiteness of $L^H(u)$ on $\mathbb{R}_-^V$. -/
theorem hyperIdealJacobian_posDef {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    (hyperIdealJacobian T Θ u).PosDef := by
  rw [hyperIdealJacobian_def]
  exact hyperSurfaceJacobian_posDef
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) hu

/-- Symmetry of the Euclidean Jacobian matrix $L^E(u)$. -/
theorem euclidIdealJacobian_isSymm (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) :
    (euclidIdealJacobian T Θ u).IsSymm := by
  rw [euclidIdealJacobian_def]
  exact euclidSurfaceJacobian_isSymm T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u

/-- Positive semi-definiteness of $L^E(u)$. -/
theorem euclidIdealJacobian_posSemidef {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u : V → ℝ) :
    (euclidIdealJacobian T Θ u).PosSemidef := by
  rw [euclidIdealJacobian_def]
  exact euclidSurfaceJacobian_posSemidef
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) u

/-- Constant vectors lie in the kernel of $L^E(u)$: $L^E(u)\mathbf{1} = 0$. -/
theorem euclidIdealJacobian_mulVec_one (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (u : V → ℝ) :
    (euclidIdealJacobian T Θ u).mulVec (fun _ ↦ 1) = 0 := by
  rw [euclidIdealJacobian_def]
  exact euclidSurfaceJacobian_mulVec_one T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u

/-- $L^E(u)$ is strictly positive definite on the zero-sum subspace
$W_0 = \{x \mid \sum_{i \in V} x_i = 0\}$. -/
theorem euclidIdealJacobian_quadForm_pos_on_hyperplane {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) (u : V → ℝ)
    {x : V → ℝ} (hx_sum : x ∈ zeroSumSubspace V) (hx_ne : x ≠ 0) :
    0 < dotProduct x ((euclidIdealJacobian T Θ u).mulVec x) := by
  rw [euclidIdealJacobian_def]
  exact euclidSurfaceJacobian_quadForm_pos_of_mem_zeroSumSubspace
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) u hx_sum hx_ne

/-- The kernel of $L^E(u)$ is the one-dimensional constant subspace $\mathbb{R}\mathbf{1}$. -/
theorem euclidIdealJacobian_mulVec_eq_zero_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u v : V → ℝ) :
    (euclidIdealJacobian T Θ u).mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  constructor
  · intro hv
    have := T.connected.nonempty
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let c : ℝ := (∑ i : V, v i) / (Fintype.card V : ℝ)
    let w : V → ℝ := fun i ↦ v i - c
    have hw_sum : w ∈ zeroSumSubspace V := (mem_zeroSumSubspace_iff).mpr <| by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      field_simp [hcard_ne]; ring
    have hw_mul : (euclidIdealJacobian T Θ u).mulVec w = 0 := by
      have hc_mul : (euclidIdealJacobian T Θ u).mulVec (fun _ ↦ c) = 0 := by
        rw [show (fun _ : V ↦ c) = c • (fun _ ↦ (1 : ℝ)) by ext _; simp,
          Matrix.mulVec_smul, euclidIdealJacobian_mulVec_one, smul_zero]
      rw [show w = v - fun _ ↦ c from rfl, Matrix.mulVec_sub, hv, hc_mul, sub_zero]
    have hw_zero : w = 0 := by
      by_contra hne
      have hpos := euclidIdealJacobian_quadForm_pos_on_hyperplane hΘ u hw_sum hne
      rw [hw_mul, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨c, funext fun i ↦ sub_eq_zero.mp (congrFun hw_zero i)⟩
  · rintro ⟨c, rfl⟩
    rw [show (fun _ : V ↦ c) = c • (fun _ ↦ (1 : ℝ)) by ext _; simp,
      Matrix.mulVec_smul, euclidIdealJacobian_mulVec_one, smul_zero]

/-- Fréchet derivative of $K^H$ at $u \in \mathbb{R}_-^V$: $DK^H(u) = L^H(u)$. -/
theorem hasFDerivAt_hyperIdealCurvatureU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    HasFDerivAt (hyperIdealCurvatureU T Θ)
      ((hyperIdealJacobian T Θ u).toLin'.toContinuousLinearMap) u := by
  rw [show hyperIdealCurvatureU T Θ = hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
    from funext (hyperIdealCurvatureU_def T Θ), hyperIdealJacobian_def]
  exact hasFDerivAt_hyperSurfaceCurvature
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) hu

/-- $C^\infty$ smoothness of $K^H$ on $\mathbb{R}_-^V$. -/
theorem contDiffOn_hyperIdealCurvatureU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperIdealCurvatureU T Θ) (hyperSurfaceUDom V) := by
  rw [show hyperIdealCurvatureU T Θ = hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
    from funext (hyperIdealCurvatureU_def T Θ)]
  exact contDiffOn_hyperSurfaceCurvature
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ)

open scoped Matrix.Norms.Elementwise in
/-- $C^\infty$ smoothness of $L^H$ on $\mathbb{R}_-^V$. -/
theorem contDiffOn_hyperIdealJacobian {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperIdealJacobian T Θ) (hyperSurfaceUDom V) := by
  rw [show hyperIdealJacobian T Θ = hyperSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
    from funext (hyperIdealJacobian_def T Θ)]
  exact contDiffOn_hyperSurfaceJacobian
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ)

/-- Fréchet derivative of $K^E$ at any $u \in \mathbb{R}^V$: $DK^E(u) = L^E(u)$. -/
theorem hasFDerivAt_euclidIdealCurvatureU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u : V → ℝ) :
    HasFDerivAt (euclidIdealCurvatureU T Θ)
      ((euclidIdealJacobian T Θ u).toLin'.toContinuousLinearMap) u := by
  rw [show euclidIdealCurvatureU T Θ =
    euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) from
    funext (euclidIdealCurvatureU_def T Θ), euclidIdealJacobian_def]
  exact hasFDerivAt_euclidSurfaceCurvature
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) u

/-- $C^\infty$ smoothness of $K^E$ on $\mathbb{R}^V$. -/
theorem contDiff_euclidIdealCurvatureU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {n : ℕ∞ω} :
    ContDiff ℝ n (euclidIdealCurvatureU T Θ) := by
  rw [show euclidIdealCurvatureU T Θ =
    euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) from
    funext (euclidIdealCurvatureU_def T Θ)]
  exact contDiff_euclidSurfaceCurvature
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ)

open scoped Matrix.Norms.Elementwise in
/-- $C^\infty$ smoothness of $L^E$ on $\mathbb{R}^V$. -/
theorem contDiff_euclidIdealJacobian {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {n : ℕ∞ω} :
    ContDiff ℝ n (euclidIdealJacobian T Θ) := by
  rw [show euclidIdealJacobian T Θ =
    euclidSurfaceJacobian T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) from
    funext (euclidIdealJacobian_def T Θ)]
  exact contDiff_euclidSurfaceJacobian
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ)

/-- Off-diagonal sign of the hyperbolic Jacobian: $\frac{\partial K_j^H}{\partial u_i} < 0$ for
adjacent vertices $j \sim i$. -/
theorem hyperIdealCurvatureU_deriv_offDiag_neg {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V)
    {i j : V} (he : s(i, j) ∈ T.edges) :
    hyperIdealJacobian T Θ u j i < 0 := by
  rw [hyperIdealJacobian_apply]
  exact hyperSurfaceJacobian_offDiag_neg_of_adj (idealAngleCond_cosine_bounds hΘ)
    (idealAngleCond_isStructCond hΘ) hu (by simpa [Sym2.eq_swap] using he)

/-- Diagonal sign of the hyperbolic Jacobian: $\frac{\partial K_i^H}{\partial u_i} > 0$. -/
theorem hyperIdealCurvatureU_deriv_diag_pos {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) (i : V) :
    0 < hyperIdealJacobian T Θ u i i := by
  rw [hyperIdealJacobian_apply]
  exact hyperSurfaceJacobian_diag_pos
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) hu i

/-- Glickenstein--Thomas boundary slope estimate: for any $\rho > 1$ and vertex $i \in V$, there
exists $M > 0$ such that $\rho \sum_{j \sim i} L^H_{ji}(u) + (\rho - 1) L^H_{ii}(u) > 0$ whenever
$r_i(u) > M$. -/
theorem exists_radius_glickensteinThomas_bound {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (i : V) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ M > 0, ∀ u ∈ hyperSurfaceUDom V, M < hyperSurfaceRadiusOfU u i →
      0 < ρ * (∑ j ∈ Finset.univ.filter (fun j ↦ s(i, j) ∈ T.edges),
            hyperIdealJacobian T Θ u j i) +
          (ρ - 1) * hyperIdealJacobian T Θ u i i := by
  simp only [hyperIdealJacobian_apply]
  exact exists_radius_hyperSurfaceJacobian_bound (idealAngleCond_cosine_bounds hΘ)
    (idealAngleCond_isStructCond hΘ) i hρ

end SurfaceProperties

end Papers.arxiv_2501_01678
