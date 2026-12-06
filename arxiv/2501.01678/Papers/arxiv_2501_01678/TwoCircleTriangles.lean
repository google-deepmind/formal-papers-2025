/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyu Li, Zhigang Wang, "Combinatorial
   Calabi flow for ideal circle pattern", arXiv:2501.01678v1, https://arxiv.org/abs/2501.01678,
   DOI: https://doi.org/10.1007/s12220-025-01993-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Neutral.HyperbolicPlane
public import PaperLib.Geometry.Neutral.Congruence

import Papers.arxiv_2501_01678.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Circle Configurations and Auxiliary Inner Angle Variations

This module formalizes the two-circle geometry and single-triangle angle derivative and asymptotic
results of Section 2 of Shengyu Li and Zhigang Wang, *Combinatorial Calabi flow for ideal circle
pattern* (`arXiv:2501.01678v1`), under standard Lean axioms:

1. **Two-circle configurations in hyperbolic and Euclidean geometries**:
   - Canonical configuration predicates `IsHyperTwoCircleConfig` on the Lorentzian hyperboloid
     plane `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` and `IsEuclidTwoCircleConfig` on
     `ℝ × ℝ`, modeling two circles of radii $r_i, r_j > 0$ centered at $v_i, v_j$ intersecting at
     $v_k$ with exterior intersection angle $\Theta_k \in (0, \pi)$ (interior angle $\pi - \Theta_k$
     at $v_k$).
   - Existence together with Thurston's center-to-center distance formulas
     (`exists_hyperTwoCircleConfig`, `exists_euclidTwoCircleConfig`) and uniqueness up to triangle
     congruence and explicit ambient distance-preserving bijections
     (`hyperTwoCircleConfig_unique_up_to_isometry`,
     `euclidTwoCircleConfig_unique_up_to_isometry`).
2. **Auxiliary inner angles $\vartheta_i, \vartheta_j$, partial derivatives, and asymptotics**:
   - Center-to-center distances `hyperTwoCircleDist`, `euclidTwoCircleDist` and inner angles
     `hyperTwoCircleAngle`, `euclidTwoCircleAngle`, together with geometric identification with
     the inner angles at $v_i$ and $v_j$ of $\triangle v_i v_j v_k$.
   - Closed-form partial derivatives (`hasDerivAt_hyperTwoCircleAngle_left`,
     `hasDerivAt_hyperTwoCircleAngle_right`, `hasDerivAt_euclidTwoCircleAngle_left`,
     `hasDerivAt_euclidTwoCircleAngle_right`), strict derivative signs, and weighted reciprocity
     $\sinh r_j \frac{\partial \vartheta_i}{\partial r_j} =
     \sinh r_i \frac{\partial \vartheta_j}{\partial r_i} > 0$ and
     $r_j \frac{\partial \vartheta_i}{\partial r_j} =
     r_i \frac{\partial \vartheta_j}{\partial r_i} > 0$.
   - Uniform decay $\vartheta_i < \varepsilon$ for $r_i > M$ in hyperbolic background geometry
     (`exists_radius_hyperTwoCircleAngle_lt`).

## Main declarations

* `Papers.arxiv_2501_01678.IsHyperTwoCircleConfig`,
  `Papers.arxiv_2501_01678.IsEuclidTwoCircleConfig`,
  `Papers.arxiv_2501_01678.exists_hyperTwoCircleConfig`,
  `Papers.arxiv_2501_01678.exists_euclidTwoCircleConfig`,
  `Papers.arxiv_2501_01678.hyperTwoCircleConfig_unique_up_to_isometry`,
  `Papers.arxiv_2501_01678.euclidTwoCircleConfig_unique_up_to_isometry`.
* `Papers.arxiv_2501_01678.hyperTwoCircleDist`,
  `Papers.arxiv_2501_01678.euclidTwoCircleDist`,
  `Papers.arxiv_2501_01678.hyperTwoCircleAngle`,
  `Papers.arxiv_2501_01678.euclidTwoCircleAngle`,
  `Papers.arxiv_2501_01678.IsHyperTwoCircleConfig.angle_left`,
  `Papers.arxiv_2501_01678.IsHyperTwoCircleConfig.angle_right`,
  `Papers.arxiv_2501_01678.IsEuclidTwoCircleConfig.angle_left`,
  `Papers.arxiv_2501_01678.IsEuclidTwoCircleConfig.angle_right`.
* `Papers.arxiv_2501_01678.hasDerivAt_hyperTwoCircleAngle_left`,
  `Papers.arxiv_2501_01678.hasDerivAt_hyperTwoCircleAngle_right`,
  `Papers.arxiv_2501_01678.deriv_hyperTwoCircleAngle_left_neg`,
  `Papers.arxiv_2501_01678.sinh_mul_deriv_hyperTwoCircleAngle_symm`,
  `Papers.arxiv_2501_01678.hasDerivAt_euclidTwoCircleAngle_left`,
  `Papers.arxiv_2501_01678.hasDerivAt_euclidTwoCircleAngle_right`,
  `Papers.arxiv_2501_01678.deriv_euclidTwoCircleAngle_left_neg`,
  `Papers.arxiv_2501_01678.mul_deriv_euclidTwoCircleAngle_symm`,
  `Papers.arxiv_2501_01678.exists_radius_hyperTwoCircleAngle_lt`.

## Source correspondence

Read against `ideal-circle-pattern.tex` (`arXiv:2501.01678v1`):
* Section 2, Lemma 1 and Figure 2 (`[GHZ2, Lemma 1.1]`):
  `IsHyperTwoCircleConfig`, `IsEuclidTwoCircleConfig`, `exists_hyperTwoCircleConfig`,
  `exists_euclidTwoCircleConfig`, `hyperTwoCircleConfig_unique_up_to_isometry`,
  `euclidTwoCircleConfig_unique_up_to_isometry`.
* Section 2, Lemma 2 (`[GHZ2, Lemma 1.2]`):
  `hyperTwoCircleAngle`, `euclidTwoCircleAngle`, `IsHyperTwoCircleConfig.angle_left`,
  `IsHyperTwoCircleConfig.angle_right`, `IsEuclidTwoCircleConfig.angle_left`,
  `IsEuclidTwoCircleConfig.angle_right`, `hasDerivAt_hyperTwoCircleAngle_left`,
  `hasDerivAt_hyperTwoCircleAngle_right`, `deriv_hyperTwoCircleAngle_left_neg`,
  `sinh_mul_deriv_hyperTwoCircleAngle_symm`, `hasDerivAt_euclidTwoCircleAngle_left`,
  `hasDerivAt_euclidTwoCircleAngle_right`, `deriv_euclidTwoCircleAngle_left_neg`,
  `mul_deriv_euclidTwoCircleAngle_symm`.
* Section 2, Lemma 3 (`[GHZ2, Lemma 1.5]`):
  `exists_radius_hyperTwoCircleAngle_lt`.
-/

public section

namespace Papers.arxiv_2501_01678

open BirkhoffGeometry Filter Set TauCeti TauCeti.Hyperboloid
open scoped InnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))

/-! ### 1. Two-Circle Configurations in Hyperbolic and Euclidean Planes -/

section TwoCircleConfigurations

/-- Two circles on the hyperbolic plane $\mathcal{H}^2$ centered at $v_i, v_j$ of radii
$r_i, r_j$ meet at $v_k$ with exterior intersection angle $\Theta_k$ if $(v_i, v_j, v_k)$ is
non-collinear, $d_{\mathcal{H}}(v_k, v_i) = r_i$, $d_{\mathcal{H}}(v_k, v_j) = r_j$, and the
interior angle at $v_k$ is $\pi - \Theta_k$. -/
@[nolint defsWithUnderscore]
def IsHyperTwoCircleConfig (Θ_k r_i r_j : ℝ) (v_i v_j v_k : H₂) : Prop :=
  ¬ AreCollinear hyperboloidPlaneLines v_i v_j v_k ∧
    hyperboloidDist v_k v_i = r_i ∧
    hyperboloidDist v_k v_j = r_j ∧
    hyperboloidPlaneAngle v_i v_k v_j = Real.pi - Θ_k

lemma isHyperTwoCircleConfig_def (Θ_k r_i r_j : ℝ) (v_i v_j v_k : H₂) :
    IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k =
      (¬ AreCollinear hyperboloidPlaneLines v_i v_j v_k ∧
        hyperboloidDist v_k v_i = r_i ∧
        hyperboloidDist v_k v_j = r_j ∧
        hyperboloidPlaneAngle v_i v_k v_j = Real.pi - Θ_k) := by rfl

@[simp, grind =]
lemma isHyperTwoCircleConfig_iff {Θ_k r_i r_j : ℝ} {v_i v_j v_k : H₂} :
    IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k ↔
      ¬ AreCollinear hyperboloidPlaneLines v_i v_j v_k ∧
        hyperboloidDist v_k v_i = r_i ∧
        hyperboloidDist v_k v_j = r_j ∧
        hyperboloidPlaneAngle v_i v_k v_j = Real.pi - Θ_k := Iff.rfl

/-- Two circles on the Euclidean plane $\mathbb{R} \times \mathbb{R}$ centered at $v_i, v_j$ of
radii $r_i, r_j$ meet at $v_k$ with exterior intersection angle $\Theta_k$ if $(v_i, v_j, v_k)$
is non-collinear, $d_E(v_k, v_i) = r_i$, $d_E(v_k, v_j) = r_j$, and the interior angle at $v_k$
is $\pi - \Theta_k$. -/
@[nolint defsWithUnderscore]
def IsEuclidTwoCircleConfig (Θ_k r_i r_j : ℝ) (v_i v_j v_k : ℝ × ℝ) : Prop :=
  ¬ AreCollinear euclideanPlaneLines v_i v_j v_k ∧
    euclideanPlaneDist v_k v_i = r_i ∧
    euclideanPlaneDist v_k v_j = r_j ∧
    euclideanPlaneAngle v_i v_k v_j = Real.pi - Θ_k

lemma isEuclidTwoCircleConfig_def (Θ_k r_i r_j : ℝ) (v_i v_j v_k : ℝ × ℝ) :
    IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k =
      (¬ AreCollinear euclideanPlaneLines v_i v_j v_k ∧
        euclideanPlaneDist v_k v_i = r_i ∧
        euclideanPlaneDist v_k v_j = r_j ∧
        euclideanPlaneAngle v_i v_k v_j = Real.pi - Θ_k) := by rfl

@[simp, grind =]
lemma isEuclidTwoCircleConfig_iff {Θ_k r_i r_j : ℝ} {v_i v_j v_k : ℝ × ℝ} :
    IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k ↔
      ¬ AreCollinear euclideanPlaneLines v_i v_j v_k ∧
        euclideanPlaneDist v_k v_i = r_i ∧
        euclideanPlaneDist v_k v_j = r_j ∧
        euclideanPlaneAngle v_i v_k v_j = Real.pi - Θ_k := Iff.rfl

/-- Swapping the two circle centers in `IsHyperTwoCircleConfig` swaps the radii. -/
theorem IsHyperTwoCircleConfig.symm {Θ_k r_i r_j : ℝ} {v_i v_j v_k : H₂}
    (h : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    IsHyperTwoCircleConfig Θ_k r_j r_i v_j v_i v_k :=
  ⟨fun hc ↦ h.1 hc.perm₁₂, h.2.2.1, h.2.1,
    (isProtractorGeometry_hyperboloidPlane.ang_comm v_j v_k v_i).trans h.2.2.2⟩

/-- Swapping the two circle centers in `IsEuclidTwoCircleConfig` swaps the radii. -/
theorem IsEuclidTwoCircleConfig.symm {Θ_k r_i r_j : ℝ} {v_i v_j v_k : ℝ × ℝ}
    (h : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    IsEuclidTwoCircleConfig Θ_k r_j r_i v_j v_i v_k :=
  ⟨fun hc ↦ h.1 hc.perm₁₂, h.2.2.1, h.2.1,
    (isProtractorGeometry_euclideanPlane.ang_comm v_j v_k v_i).trans h.2.2.2⟩

/-- In any hyperbolic two-circle configuration, the hyperbolic cosine of the center-to-center
distance equals $\cosh r_i \cosh r_j + \sinh r_i \sinh r_j \cos \Theta_k$. -/
theorem IsHyperTwoCircleConfig.cosh_dist_centers {Θ_k r_i r_j : ℝ} {v_i v_j v_k : H₂}
    (h : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    Real.cosh (hyperboloidDist v_i v_j) =
      Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k := by
  obtain ⟨_, hri, hrj, hang⟩ := h
  rw [cosh_hyperboloidDist_eq_first_law_of_cosines v_k v_i v_j, hri, hrj,
    ← hyperboloidPlaneAngle_apply, hang, Real.cos_pi_sub]
  ring

/-- In any hyperbolic two-circle configuration, the center-to-center distance is given by
Thurston's formula $\mathrm{arcosh}(\cosh r_i \cosh r_j + \sinh r_i \sinh r_j \cos \Theta_k)$. -/
theorem IsHyperTwoCircleConfig.dist_centers {Θ_k r_i r_j : ℝ} {v_i v_j v_k : H₂}
    (h : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    hyperboloidDist v_i v_j =
      Real.arcosh (Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k) :=
  by rw [← h.cosh_dist_centers, Real.arcosh_cosh (hyperboloidDist_nonneg v_i v_j)]

/-- In any Euclidean two-circle configuration, the squared center-to-center distance equals
$r_i^2 + r_j^2 + 2 r_i r_j \cos \Theta_k$. -/
theorem IsEuclidTwoCircleConfig.sq_dist_centers {Θ_k r_i r_j : ℝ} {v_i v_j v_k : ℝ × ℝ}
    (h : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    euclideanPlaneDist v_i v_j ^ 2 = r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k := by
  obtain ⟨hnc, hri, hrj, hang⟩ := h
  have hki := ne₁₃_of_not_areCollinear isIncidenceGeometry_euclideanPlaneLines hnc
  have hkj := ne₂₃_of_not_areCollinear isIncidenceGeometry_euclideanPlaneLines hnc
  have hd_i : 0 < euclideanPlaneDist v_k v_i :=
    isDistanceFunction_euclideanPlaneDist.pos_of_ne hki.symm
  have hd_j : 0 < euclideanPlaneDist v_k v_j :=
    isDistanceFunction_euclideanPlaneDist.pos_of_ne hkj.symm
  have hcos := cos_euclideanPlaneAngle v_i v_k v_j
  rw [hang, Real.cos_pi_sub, eq_div_iff (mul_ne_zero hd_i.ne' hd_j.ne')] at hcos
  rw [sq_euclideanPlaneDist v_i v_j, ← hri, ← hrj, sq_euclideanPlaneDist v_k v_i,
    sq_euclideanPlaneDist v_k v_j]
  linear_combination 2 * hcos

/-- In any Euclidean two-circle configuration, the center-to-center distance is given by
Thurston's formula $\sqrt{r_i^2 + r_j^2 + 2 r_i r_j \cos \Theta_k}$. -/
theorem IsEuclidTwoCircleConfig.dist_centers {Θ_k r_i r_j : ℝ} {v_i v_j v_k : ℝ × ℝ}
    (h : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    euclideanPlaneDist v_i v_j =
      Real.sqrt (r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k) := by
  rw [← h.sq_dist_centers, Real.sqrt_sq (isDistanceFunction_euclideanPlaneDist.nonneg v_i v_j)]

private noncomputable def mkHyperPt (t x y : ℝ) (ht : 0 < t)
    (h : t ^ 2 - (x ^ 2 + y ^ 2) = 1) : H₂ :=
  ⟨(t, WithLp.toLp 2 ![x, y]), by
    rw [mem_hyperboloid, minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simpa [← pow_two] using ⟨ht, h⟩⟩

private lemma lorentzForm_mkHyperPt {t₁ x₁ y₁ t₂ x₂ y₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h₁ : t₁ ^ 2 - (x₁ ^ 2 + y₁ ^ 2) = 1) (h₂ : t₂ ^ 2 - (x₂ ^ 2 + y₂ ^ 2) = 1) :
    lorentzForm (mkHyperPt t₁ x₁ y₁ ht₁ h₁ : ℝ × E₂) (mkHyperPt t₂ x₂ y₂ ht₂ h₂) =
      x₁ * x₂ + y₁ * y₂ - t₁ * t₂ := by
  rw [lorentzForm_plane]; rfl

/-- Existence of a hyperbolic two-circle configuration for any $\Theta_k \in (0, \pi)$ and
$r_i, r_j > 0$, together with Thurston's center-to-center distance formula. -/
theorem exists_hyperTwoCircleConfig {Θ_k r_i r_j : ℝ} (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi)
    (hri : 0 < r_i) (hrj : 0 < r_j) :
    ∃ v_i v_j v_k : H₂,
      IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k ∧
        hyperboloidDist v_i v_j = Real.arcosh
          (Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k) := by
  let v_k : H₂ := mkHyperPt 1 0 0 one_pos (by norm_num)
  let v_i : H₂ := mkHyperPt (Real.cosh r_i) (Real.sinh r_i) 0 (Real.cosh_pos r_i)
    (by linear_combination Real.cosh_sq_sub_sinh_sq r_i)
  let v_j : H₂ := mkHyperPt (Real.cosh r_j) (-Real.sinh r_j * Real.cos Θ_k)
    (Real.sinh r_j * Real.sin Θ_k) (Real.cosh_pos r_j)
    (by linear_combination Real.cosh_sq_sub_sinh_sq r_j -
      Real.sinh r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k)
  have hd_ki : hyperboloidDist v_k v_i = r_i :=
    Real.cosh_injOn (hyperboloidDist_nonneg v_k v_i) hri.le <| by
      rw [cosh_hyperboloidDist]; dsimp only [v_k, v_i]; rw [lorentzForm_mkHyperPt]; ring
  have hd_kj : hyperboloidDist v_k v_j = r_j :=
    Real.cosh_injOn (hyperboloidDist_nonneg v_k v_j) hrj.le <| by
      rw [cosh_hyperboloidDist]; dsimp only [v_k, v_j]; rw [lorentzForm_mkHyperPt]; ring
  have hcosh_ij : Real.cosh (hyperboloidDist v_i v_j) =
      Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k := by
    rw [cosh_hyperboloidDist]; dsimp only [v_i, v_j]; rw [lorentzForm_mkHyperPt]; ring
  have hsi : 0 < Real.sinh r_i := Real.sinh_pos_iff.mpr hri
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hang : hyperboloidPlaneAngle v_i v_k v_j = Real.pi - Θ_k := by
    apply Real.injOn_cos (hyperboloidPlaneAngle_apply v_i v_k v_j ▸
      hyperboloidAngle_mem_Icc v_k v_i v_j) ⟨by linarith, by linarith⟩
    rw [hyperboloidPlaneAngle_apply, cos_hyperboloidAngle, hyperboloidCosAngle_eq_cosh,
      hd_ki, hd_kj, hcosh_ij, Real.cos_pi_sub]
    field_simp [hsi.ne', hsj.ne']; ring
  have hnc : ¬ AreCollinear hyperboloidPlaneLines v_i v_j v_k := by
    rw [areCollinear_hyperboloidPlaneLines_iff, not_not, isNoncollinearTriple_rot_iff,
      isNoncollinearTriple_rot_iff, isNoncollinearTriple_iff_angle_mem_Ioo]
    refine ⟨fun h ↦ by rw [h, hyperboloidDist_self] at hd_ki; linarith,
      fun h ↦ by rw [h, hyperboloidDist_self] at hd_kj; linarith, ?_, ?_⟩ <;>
    · rw [← hyperboloidPlaneAngle_apply, hang]; linarith
  have hcfg : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k := ⟨hnc, hd_ki, hd_kj, hang⟩
  exact ⟨v_i, v_j, v_k, hcfg, hcfg.dist_centers⟩

/-- Existence of a Euclidean two-circle configuration for any $\Theta_k \in (0, \pi)$ and
$r_i, r_j > 0$, together with Thurston's center-to-center distance formula. -/
theorem exists_euclidTwoCircleConfig {Θ_k r_i r_j : ℝ} (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi)
    (hri : 0 < r_i) (hrj : 0 < r_j) :
    ∃ v_i v_j v_k : ℝ × ℝ,
      IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k ∧
        euclideanPlaneDist v_i v_j =
          Real.sqrt (r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k) := by
  let v_k : ℝ × ℝ := (0, 0)
  let v_i : ℝ × ℝ := (r_i, 0)
  let v_j : ℝ × ℝ := (-r_j * Real.cos Θ_k, r_j * Real.sin Θ_k)
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hnc : ¬ AreCollinear euclideanPlaneLines v_i v_j v_k := fun hc ↦ by
    have h0 := planeCross_eq_zero_iff_areCollinear.mpr hc
    have hpos : 0 < r_i * r_j * Real.sin Θ_k := by positivity
    simp only [v_i, v_j, v_k] at h0; linarith
  have hd_ki : euclideanPlaneDist v_k v_i = r_i := by
    rw [euclideanPlaneDist_apply]
    simp only [v_k, v_i, zero_sub, sub_self, neg_sq, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq hri.le]
  have hd_kj : euclideanPlaneDist v_k v_j = r_j := by
    rw [euclideanPlaneDist_apply]
    have hsq : (0 - -r_j * Real.cos Θ_k) ^ 2 + (0 - r_j * Real.sin Θ_k) ^ 2 = r_j ^ 2 := by
      linear_combination r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k
    rw [hsq, Real.sqrt_sq hrj.le]
  have hang : euclideanPlaneAngle v_i v_k v_j = Real.pi - Θ_k := by
    apply Real.injOn_cos
      ⟨by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_nonneg _ _ _,
       by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by linarith, by linarith⟩
    rw [cos_euclideanPlaneAngle, hd_ki, hd_kj, Real.cos_pi_sub]
    simp only [v_i, v_j, v_k]; field_simp [hri.ne', hrj.ne']; ring
  have hcfg : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k := ⟨hnc, hd_ki, hd_kj, hang⟩
  exact ⟨v_i, v_j, v_k, hcfg, hcfg.dist_centers⟩

private lemma lorentz_time_pos_of_pairing {y p : ℝ × E₂} (hy : lorentzForm y y = -1)
    (hp : p ∈ hyperboloid E₂) (hpos : 0 < -lorentzForm y p) : 0 < y.1 := by
  obtain ⟨hp1, hnorm_p⟩ := mem_hyperboloid.mp hp
  rw [minkowskiNormSq_def] at hnorm_p
  have hy_sq : y.1 ^ 2 = ‖y.2‖ ^ 2 + 1 := by
    rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at hy; linarith
  have hcs : -lorentzForm y p ≤ y.1 * p.1 + ‖y.2‖ * ‖p.2‖ := by
    rw [lorentzForm_apply]
    have h1 := real_inner_le_norm (-y.2) p.2
    rw [inner_neg_left, norm_neg] at h1; linarith
  by_contra hle; push Not at hle
  have hlt : ‖y.2‖ * ‖p.2‖ < (-y.1) * p.1 :=
    (sq_lt_sq₀ (by positivity) (mul_nonneg (neg_nonneg.mpr hle) hp1.le)).mp
      (by nlinarith [sq_nonneg ‖y.2‖, sq_nonneg ‖p.2‖])
  linarith

private lemma lorentzForm_frame_pair {p u w : ℝ × E₂}
    (hpp : lorentzForm p p = -1) (huu : lorentzForm u u = 1) (hww : lorentzForm w w = 1)
    (hpu : lorentzForm p u = 0) (hpw : lorentzForm p w = 0) (huw : lorentzForm u w = 0)
    (a b c a' b' c' : ℝ) :
    lorentzForm (a • p + b • u + c • w) (a' • p + b' • u + c' • w) =
      -a * a' + b * b' + c * c' := by
  have hup : lorentzForm u p = 0 := by rw [lorentzForm_comm, hpu]
  have hwp : lorentzForm w p = 0 := by rw [lorentzForm_comm, hpw]
  have hwu : lorentzForm w u = 0 := by rw [lorentzForm_comm, huw]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hpp, huu, hww, hpu, hup, hpw, hwp, huw, hwu]
  ring

private lemma exists_lorentz_frame_hyperTwoCircleConfig {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j)
    {v_i v_j v_k : H₂} (h : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    ∃ u w : ℝ × E₂,
      lorentzForm u u = 1 ∧ lorentzForm w w = 1 ∧
      lorentzForm (v_k : ℝ × E₂) u = 0 ∧ lorentzForm (v_k : ℝ × E₂) w = 0 ∧
      lorentzForm u w = 0 ∧
      (∀ z : ℝ × E₂, z = (-lorentzForm z v_k) • (v_k : ℝ × E₂) +
        lorentzForm z u • u + lorentzForm z w • w) ∧
      (v_i : ℝ × E₂) = Real.cosh r_i • (v_k : ℝ × E₂) + Real.sinh r_i • u ∧
      (v_j : ℝ × E₂) = Real.cosh r_j • (v_k : ℝ × E₂) +
        (-Real.sinh r_j * Real.cos Θ_k) • u + (Real.sinh r_j * Real.sin Θ_k) • w := by
  have hsi : 0 < Real.sinh r_i := Real.sinh_pos_iff.mpr hri
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set p : ℝ × E₂ := (v_k : ℝ × E₂)
  have hpp : lorentzForm p p = -1 := lorentzForm_self_eq_neg_one v_k
  have hpi : lorentzForm p v_i = -Real.cosh r_i := by
    have hc := cosh_hyperboloidDist v_k v_i; rw [h.2.1] at hc; dsimp only [p]; linarith
  have hpj : lorentzForm p v_j = -Real.cosh r_j := by
    have hc := cosh_hyperboloidDist v_k v_j; rw [h.2.2.1] at hc; dsimp only [p]; linarith
  have hij : lorentzForm (v_i : ℝ × E₂) v_j =
      -(Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k) := by
    linarith [cosh_hyperboloidDist v_i v_j, h.cosh_dist_centers]
  set u : ℝ × E₂ := (Real.sinh r_i)⁻¹ • ((v_i : ℝ × E₂) - Real.cosh r_i • p)
  have hpu : lorentzForm p u = 0 := by
    simp only [u, map_smul, map_sub, smul_eq_mul, hpi, hpp]; ring
  have huu : lorentzForm u u = 1 := by
    have hip : lorentzForm (v_i : ℝ × E₂) p = -Real.cosh r_i := by rw [lorentzForm_comm, hpi]
    simp only [u, map_smul, map_sub, sub_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one v_i, hpi, hip, hpp]
    field_simp [hsi.ne']; linear_combination Real.cosh_sq_sub_sinh_sq r_i
  have hvi_eq : (v_i : ℝ × E₂) = Real.cosh r_i • p + Real.sinh r_i • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hsi.ne', one_smul, add_sub_cancel]
  set n : ℝ × E₂ := lorentzCross p u
  have hnn : lorentzForm n n = 1 := by
    rw [lorentzForm_lorentzCross_self, hpu, hpp, huu]; ring
  have hpn : lorentzForm p n = 0 := lorentzForm_left_lorentzCross p u
  have hun : lorentzForm u n = 0 := lorentzForm_right_lorentzCross p u
  have hju : lorentzForm (v_j : ℝ × E₂) u = -Real.sinh r_j * Real.cos Θ_k := by
    rw [lorentzForm_comm]
    simp only [u, map_smul, map_sub, sub_apply, smul_apply, smul_eq_mul, hij, hpj]
    field_simp [hsi.ne']; ring
  set α : ℝ := lorentzForm (v_j : ℝ × E₂) n
  have hjp : lorentzForm (v_j : ℝ × E₂) p = -Real.cosh r_j := by rw [lorentzForm_comm, hpj]
  have hvj_n : (v_j : ℝ × E₂) =
      Real.cosh r_j • p + (-Real.sinh r_j * Real.cos Θ_k) • u + α • n := by
    have hd := decompose_lorentz_frame hpp huu hpu (v_j : ℝ × E₂)
    rw [hjp, neg_neg, hju] at hd
    exact hd
  have hα_sq : α ^ 2 = (Real.sinh r_j * Real.sin Θ_k) ^ 2 := by
    have hjj := lorentzForm_self_eq_neg_one v_j
    rw [hvj_n, lorentzForm_frame_pair hpp huu hnn hpu hpn hun] at hjj
    linear_combination hjj + Real.cosh_sq_sub_sinh_sq r_j -
      Real.sinh r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k
  set s : ℝ := if 0 ≤ α then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsα : s * α = Real.sinh r_j * Real.sin Θ_k := by
    have habs : |α| = Real.sinh r_j * Real.sin Θ_k := by
      have h := congrArg Real.sqrt hα_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h
    dsimp only [s]; split_ifs with h0
    · rw [one_mul, ← abs_of_nonneg h0, habs]
    · push Not at h0; rw [neg_one_mul, ← abs_of_neg h0, habs]
  set w : ℝ × E₂ := s • n
  refine ⟨u, w, huu, ?_, hpu, ?_, ?_, fun z ↦ ?_, hvi_eq, ?_⟩
  · simp only [w, map_smul, smul_apply, smul_eq_mul, hnn]
    linear_combination hs_sq
  · simp only [w, map_smul, smul_eq_mul, hpn, mul_zero]
  · simp only [w, map_smul, smul_eq_mul, hun, mul_zero]
  · have hd := decompose_lorentz_frame hpp huu hpu z
    have hzw : lorentzForm z w • w = lorentzForm z n • n := by
      simp only [w, map_smul, smul_eq_mul, smul_smul]
      rw [show s * lorentzForm z n * s = lorentzForm z n by
        linear_combination lorentzForm z n * hs_sq]
    rw [← hzw] at hd
    exact hd
  · rw [hvj_n]; congr 1
    simp only [w, ← hsα, smul_smul]
    rw [show s * α * s = α by linear_combination α * hs_sq]

/-- Uniqueness up to isometry for hyperbolic two-circle configurations: any two configurations
with the same $(\Theta_k, r_i, r_j)$ form congruent hyperbolic triangles and are intertwined by
an ambient distance-preserving bijection of $\mathcal{H}^2$. -/
theorem hyperTwoCircleConfig_unique_up_to_isometry {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j)
    {v_i v_j v_k v_i' v_j' v_k' : H₂}
    (h : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k)
    (h' : IsHyperTwoCircleConfig Θ_k r_i r_j v_i' v_j' v_k') :
    AreCongruentTriangles hyperboloidPlaneLines hyperboloidDist hyperboloidPlaneAngle
      v_i v_j v_k v_i' v_j' v_k' ∧
    ∃ φ : H₂ ≃ H₂, (∀ p q : H₂, hyperboloidDist (φ p) (φ q) = hyperboloidDist p q) ∧
      φ v_i = v_i' ∧ φ v_j = v_j' ∧ φ v_k = v_k' := by
  have hcong_k : AreCongruentTriangles hyperboloidPlaneLines hyperboloidDist
      hyperboloidPlaneAngle v_k v_i v_j v_k' v_i' v_j' :=
    isNeutralGeometry_hyperboloidPlane.areCongruentTriangles_of_sas
      (fun hc ↦ h.1 hc.rot) (fun hc ↦ h'.1 hc.rot)
      (h.2.1.trans h'.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm) (h.2.2.1.trans h'.2.2.1.symm)
  refine ⟨hcong_k.rot isDistanceFunction_hyperboloidDist
    isProtractorGeometry_hyperboloidPlane.ang_comm, ?_⟩
  obtain ⟨u, w, huu, hww, hpu, hpw, huw, hdec, hvi, hvj⟩ :=
    exists_lorentz_frame_hyperTwoCircleConfig hΘ0 hΘpi hri hrj h
  obtain ⟨u', w', huu', hww', hpu', hpw', huw', hdec', hvi', hvj'⟩ :=
    exists_lorentz_frame_hyperTwoCircleConfig hΘ0 hΘpi hri hrj h'
  have hpp : lorentzForm (v_k : ℝ × E₂) v_k = -1 := lorentzForm_self_eq_neg_one v_k
  have hpp' : lorentzForm (v_k' : ℝ × E₂) v_k' = -1 := lorentzForm_self_eq_neg_one v_k'
  have hup : lorentzForm u v_k = 0 := by rw [lorentzForm_comm, hpu]
  have hwp : lorentzForm w v_k = 0 := by rw [lorentzForm_comm, hpw]
  have hwu : lorentzForm w u = 0 := by rw [lorentzForm_comm, huw]
  have hup' : lorentzForm u' v_k' = 0 := by rw [lorentzForm_comm, hpu']
  have hwp' : lorentzForm w' v_k' = 0 := by rw [lorentzForm_comm, hpw']
  have hwu' : lorentzForm w' u' = 0 := by rw [lorentzForm_comm, huw']
  let T : (ℝ × E₂) → ℝ × E₂ := fun z ↦
    (-lorentzForm z v_k) • (v_k' : ℝ × E₂) + lorentzForm z u • u' + lorentzForm z w • w'
  let T' : (ℝ × E₂) → ℝ × E₂ := fun z ↦
    (-lorentzForm z v_k') • (v_k : ℝ × E₂) + lorentzForm z u' • u + lorentzForm z w' • w
  have hT_form (x y : ℝ × E₂) : lorentzForm (T x) (T y) = lorentzForm x y := by
    dsimp only [T]
    conv_rhs => rw [hdec x, hdec y]
    rw [lorentzForm_frame_pair hpp' huu' hww' hpu' hpw' huw',
      lorentzForm_frame_pair hpp huu hww hpu hpw huw]
  have hT'_form (x y : ℝ × E₂) : lorentzForm (T' x) (T' y) = lorentzForm x y := by
    dsimp only [T']
    conv_rhs => rw [hdec' x, hdec' y]
    rw [lorentzForm_frame_pair hpp huu hww hpu hpw huw,
      lorentzForm_frame_pair hpp' huu' hww' hpu' hpw' huw']
  have hT_k : T v_k = v_k' := by
    simp only [T, hpp, hpu, hpw, neg_neg, one_smul, zero_smul, add_zero]
  have hT_u : T u = u' := by
    simp only [T, hup, huu, huw, neg_zero, zero_smul, one_smul, zero_add, add_zero]
  have hT_w : T w = w' := by
    simp only [T, hwp, hwu, hww, neg_zero, zero_smul, one_smul, zero_add]
  have hT'_k : T' v_k' = v_k := by
    simp only [T', hpp', hpu', hpw', neg_neg, one_smul, zero_smul, add_zero]
  have hT'_u : T' u' = u := by
    simp only [T', hup', huu', huw', neg_zero, zero_smul, one_smul, zero_add, add_zero]
  have hT'_w : T' w' = w := by
    simp only [T', hwp', hwu', hww', neg_zero, zero_smul, one_smul, zero_add]
  have hT_add (x y : ℝ × E₂) : T (x + y) = T x + T y := by
    simp only [T, map_add, add_apply]; module
  have hT_smul (c : ℝ) (x : ℝ × E₂) : T (c • x) = c • T x := by
    simp only [T, map_smul, smul_apply, smul_eq_mul]; module
  have hT'T (z : ℝ × E₂) : T' (T z) = z := by
    dsimp only [T']
    rw [← hT_k, hT_form, ← hT_u, hT_form, ← hT_w, hT_form, ← hdec z]
  have hTT' (z : ℝ × E₂) : T (T' z) = z := by
    dsimp only [T]
    rw [← hT'_k, hT'_form, ← hT'_u, hT'_form, ← hT'_w, hT'_form, ← hdec' z]
  have hT_mem (x : H₂) : T x ∈ hyperboloid E₂ := by
    have hself : lorentzForm (T x) (T x) = -1 := by
      rw [hT_form, lorentzForm_self_eq_neg_one x]
    have hpos : 0 < -lorentzForm (T x) v_k' := by
      rw [← hT_k, hT_form]; linarith [one_le_neg_lorentzForm x v_k]
    rw [mem_hyperboloid]
    refine ⟨lorentz_time_pos_of_pairing hself v_k'.2 hpos, ?_⟩
    linarith [lorentzForm_self (T x)]
  have hT'_mem (x : H₂) : T' x ∈ hyperboloid E₂ := by
    have hself : lorentzForm (T' x) (T' x) = -1 := by
      rw [hT'_form, lorentzForm_self_eq_neg_one x]
    have hpos : 0 < -lorentzForm (T' x) v_k := by
      rw [← hT'_k, hT'_form]; linarith [one_le_neg_lorentzForm x v_k']
    rw [mem_hyperboloid]
    refine ⟨lorentz_time_pos_of_pairing hself v_k.2 hpos, ?_⟩
    linarith [lorentzForm_self (T' x)]
  let φ : H₂ ≃ H₂ :=
    { toFun := fun x ↦ ⟨T x, hT_mem x⟩
      invFun := fun x ↦ ⟨T' x, hT'_mem x⟩
      left_inv := fun x ↦ Subtype.ext (hT'T x)
      right_inv := fun x ↦ Subtype.ext (hTT' x) }
  refine ⟨φ, fun x y ↦ ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · apply Real.cosh_injOn (hyperboloidDist_nonneg (φ x) (φ y)) (hyperboloidDist_nonneg x y)
    rw [cosh_hyperboloidDist, cosh_hyperboloidDist]
    change -lorentzForm (T x) (T y) = -lorentzForm (x : ℝ × E₂) y
    rw [hT_form]
  · change T v_i = v_i'
    rw [hvi, hvi', hT_add, hT_smul, hT_smul, hT_k, hT_u]
  · change T v_j = v_j'
    rw [hvj, hvj', hT_add, hT_add, hT_smul, hT_smul, hT_smul, hT_k, hT_u, hT_w]
  · exact hT_k

private lemma exists_euclid_frame_twoCircleConfig {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j)
    {v_i v_j v_k : ℝ × ℝ} (h : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    ∃ ψ : (ℝ × ℝ) ≃ (ℝ × ℝ),
      (∀ p q : ℝ × ℝ, euclideanPlaneDist (ψ p) (ψ q) = euclideanPlaneDist p q) ∧
      ψ (0, 0) = v_k ∧ ψ (r_i, 0) = v_i ∧
      ψ (-r_j * Real.cos Θ_k, r_j * Real.sin Θ_k) = v_j := by
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set e₁ : ℝ × ℝ := r_i⁻¹ • (v_i - v_k)
  have he₁_norm : e₁.1 ^ 2 + e₁.2 ^ 2 = 1 := by
    have hsq := sq_euclideanPlaneDist v_k v_i
    rw [h.2.1] at hsq
    simp only [e₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    field_simp [hri.ne']; linarith
  have hvi_eq : v_k + r_i • e₁ = v_i := by
    simp only [e₁, smul_smul, mul_inv_cancel₀ hri.ne', one_smul, add_sub_cancel]
  have hdot : (v_j.1 - v_k.1) * e₁.1 + (v_j.2 - v_k.2) * e₁.2 = -r_j * Real.cos Θ_k := by
    have hcos := cos_euclideanPlaneAngle v_i v_k v_j
    rw [h.2.1, h.2.2.1, h.2.2.2, Real.cos_pi_sub,
      eq_div_iff (mul_ne_zero hri.ne' hrj.ne')] at hcos
    simp only [e₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    field_simp [hri.ne']; linarith
  set n : ℝ × ℝ := (-e₁.2, e₁.1)
  set α : ℝ := (v_j.1 - v_k.1) * n.1 + (v_j.2 - v_k.2) * n.2
  have hα_sq : α ^ 2 = (r_j * Real.sin Θ_k) ^ 2 := by
    have hsq := sq_euclideanPlaneDist v_k v_j
    rw [h.2.2.1] at hsq
    have hpyth : (-r_j * Real.cos Θ_k) ^ 2 + α ^ 2 =
        ((v_j.1 - v_k.1) ^ 2 + (v_j.2 - v_k.2) ^ 2) * (e₁.1 ^ 2 + e₁.2 ^ 2) := by
      rw [← hdot]; simp only [α, n]; ring
    rw [he₁_norm, mul_one, ← hsq] at hpyth
    linear_combination hpyth - r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k
  set s : ℝ := if 0 ≤ α then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsα : s * α = r_j * Real.sin Θ_k := by
    have habs : |α| = r_j * Real.sin Θ_k := by
      have h := congrArg Real.sqrt hα_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h
    dsimp only [s]; split_ifs with h0
    · rw [one_mul, ← abs_of_nonneg h0, habs]
    · push Not at h0; rw [neg_one_mul, ← abs_of_neg h0, habs]
  set e₂ : ℝ × ℝ := s • n
  have he₂_norm : e₂.1 ^ 2 + e₂.2 ^ 2 = 1 := by
    simp only [e₂, n, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination s ^ 2 * he₁_norm + hs_sq
  have he₁₂ : e₁.1 * e₂.1 + e₁.2 * e₂.2 = 0 := by
    simp only [e₂, n, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  let ψ : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
    { toFun := fun p ↦ v_k + p.1 • e₁ + p.2 • e₂
      invFun := fun q ↦ ((q.1 - v_k.1) * e₁.1 + (q.2 - v_k.2) * e₁.2,
        (q.1 - v_k.1) * e₂.1 + (q.2 - v_k.2) * e₂.2)
      left_inv := fun p ↦ Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            linear_combination p.1 * he₁_norm + p.2 * he₁₂)
        (by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            linear_combination p.1 * he₁₂ + p.2 * he₂_norm)
      right_inv := fun q ↦ Prod.ext
        (by simp only [e₂, n, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            linear_combination (q.1 - v_k.1) * he₁_norm +
              ((q.1 - v_k.1) * e₁.2 ^ 2 - (q.2 - v_k.2) * e₁.1 * e₁.2) * hs_sq)
        (by simp only [e₂, n, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            linear_combination (q.2 - v_k.2) * he₁_norm +
              ((q.2 - v_k.2) * e₁.1 ^ 2 - (q.1 - v_k.1) * e₁.1 * e₁.2) * hs_sq) }
  have hψ_apply (x : ℝ × ℝ) : ψ x = v_k + x.1 • e₁ + x.2 • e₂ := rfl
  refine ⟨ψ, fun p q ↦ ?_, by simp [hψ_apply], by simpa [hψ_apply] using hvi_eq, ?_⟩
  · simp only [euclideanPlaneDist_apply, hψ_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    congr 1
    linear_combination ((p.1 - q.1) ^ 2) * he₁_norm + ((p.2 - q.2) ^ 2) * he₂_norm +
      2 * (p.1 - q.1) * (p.2 - q.2) * he₁₂
  · have hdot₂ : (v_j.1 - v_k.1) * e₂.1 + (v_j.2 - v_k.2) * e₂.2 = r_j * Real.sin Θ_k := by
      rw [← hsα]; simp only [e₂, α, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hinv : ψ.symm v_j = (-r_j * Real.cos Θ_k, r_j * Real.sin Θ_k) :=
      Prod.ext hdot hdot₂
    rw [← hinv, ψ.apply_symm_apply]

/-- Uniqueness up to isometry for Euclidean two-circle configurations: any two configurations
with the same $(\Theta_k, r_i, r_j)$ form congruent Euclidean triangles and are intertwined by
an ambient distance-preserving bijection of $\mathbb{R} \times \mathbb{R}$. -/
theorem euclidTwoCircleConfig_unique_up_to_isometry {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j)
    {v_i v_j v_k v_i' v_j' v_k' : ℝ × ℝ}
    (h : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k)
    (h' : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i' v_j' v_k') :
    AreCongruentTriangles euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      v_i v_j v_k v_i' v_j' v_k' ∧
    ∃ φ : (ℝ × ℝ) ≃ (ℝ × ℝ),
      (∀ p q : ℝ × ℝ, euclideanPlaneDist (φ p) (φ q) = euclideanPlaneDist p q) ∧
      φ v_i = v_i' ∧ φ v_j = v_j' ∧ φ v_k = v_k' := by
  have hcong_k : AreCongruentTriangles euclideanPlaneLines euclideanPlaneDist
      euclideanPlaneAngle v_k v_i v_j v_k' v_i' v_j' :=
    isNeutralGeometry_euclideanPlane.areCongruentTriangles_of_sas
      (fun hc ↦ h.1 hc.rot) (fun hc ↦ h'.1 hc.rot)
      (h.2.1.trans h'.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm) (h.2.2.1.trans h'.2.2.1.symm)
  refine ⟨hcong_k.rot isDistanceFunction_euclideanPlaneDist
    isProtractorGeometry_euclideanPlane.ang_comm, ?_⟩
  obtain ⟨ψ, hψ_dist, hψ_k, hψ_i, hψ_j⟩ :=
    exists_euclid_frame_twoCircleConfig hΘ0 hΘpi hri hrj h
  obtain ⟨ψ', hψ'_dist, hψ'_k, hψ'_i, hψ'_j⟩ :=
    exists_euclid_frame_twoCircleConfig hΘ0 hΘpi hri hrj h'
  refine ⟨ψ.symm.trans ψ', fun p q ↦ ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply, hψ'_dist]
    have h1 := (hψ_dist (ψ.symm p) (ψ.symm q)).symm
    rwa [ψ.apply_symm_apply, ψ.apply_symm_apply] at h1
  · simp only [Equiv.trans_apply, ← hψ_i, Equiv.symm_apply_apply, hψ'_i]
  · simp only [Equiv.trans_apply, ← hψ_j, Equiv.symm_apply_apply, hψ'_j]
  · simp only [Equiv.trans_apply, ← hψ_k, Equiv.symm_apply_apply, hψ'_k]

end TwoCircleConfigurations

/-! ### 2. Auxiliary Inner Angles, Partial Derivatives, and Hyperbolic Decay -/

section TwoCircleAngles

/-- Center-to-center hyperbolic distance
$l_{ij} = \mathrm{arcosh}(\cosh r_i \cosh r_j + \sinh r_i \sinh r_j \cos \Theta_k)$
of a two-circle configuration with exterior intersection angle $\Theta_k$ and radii $r_i, r_j$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperTwoCircleDist (Θ_k r_i r_j : ℝ) : ℝ :=
  Real.arcosh (Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k)

lemma hyperTwoCircleDist_def :
    hyperTwoCircleDist = fun Θ_k r_i r_j ↦
      Real.arcosh (Real.cosh r_i * Real.cosh r_j +
        Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k) := by rfl

@[simp, grind =]
lemma hyperTwoCircleDist_apply (Θ_k r_i r_j : ℝ) :
    hyperTwoCircleDist Θ_k r_i r_j =
      Real.arcosh (Real.cosh r_i * Real.cosh r_j +
        Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k) := by rfl

/-- Symmetry of `hyperTwoCircleDist` in the two radii $r_i$ and $r_j$. -/
theorem hyperTwoCircleDist_comm (Θ_k r_i r_j : ℝ) :
    hyperTwoCircleDist Θ_k r_i r_j = hyperTwoCircleDist Θ_k r_j r_i := by
  simp only [hyperTwoCircleDist_apply]; congr 1; ring

/-- Center-to-center Euclidean distance
$l_{ij} = \sqrt{r_i^2 + r_j^2 + 2 r_i r_j \cos \Theta_k}$ of a two-circle configuration with
exterior intersection angle $\Theta_k$ and radii $r_i, r_j$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidTwoCircleDist (Θ_k r_i r_j : ℝ) : ℝ :=
  Real.sqrt (r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k)

lemma euclidTwoCircleDist_def :
    euclidTwoCircleDist = fun Θ_k r_i r_j ↦
      Real.sqrt (r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k) := by rfl

@[simp, grind =]
lemma euclidTwoCircleDist_apply (Θ_k r_i r_j : ℝ) :
    euclidTwoCircleDist Θ_k r_i r_j =
      Real.sqrt (r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k) := by rfl

/-- Symmetry of `euclidTwoCircleDist` in the two radii $r_i$ and $r_j$. -/
theorem euclidTwoCircleDist_comm (Θ_k r_i r_j : ℝ) :
    euclidTwoCircleDist Θ_k r_i r_j = euclidTwoCircleDist Θ_k r_j r_i := by
  simp only [euclidTwoCircleDist_apply]; congr 1; ring

/-- Auxiliary inner angle $\vartheta_i$ given by
$\arccos\!\left(\frac{\cosh r_i \cosh l_{ij} - \cosh r_j}{\sinh r_i \sinh l_{ij}}\right)$
at center $v_i$ of a hyperbolic two-circle triangle with exterior intersection angle $\Theta_k$
and radii $r_i, r_j$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperTwoCircleAngle (Θ_k r_i r_j : ℝ) : ℝ :=
  let l := hyperTwoCircleDist Θ_k r_i r_j
  Real.arccos ((Real.cosh r_i * Real.cosh l - Real.cosh r_j) / (Real.sinh r_i * Real.sinh l))

lemma hyperTwoCircleAngle_def :
    hyperTwoCircleAngle = fun Θ_k r_i r_j ↦
      let l := hyperTwoCircleDist Θ_k r_i r_j
      Real.arccos ((Real.cosh r_i * Real.cosh l - Real.cosh r_j) /
        (Real.sinh r_i * Real.sinh l)) := by rfl

@[simp, grind =]
lemma hyperTwoCircleAngle_apply (Θ_k r_i r_j : ℝ) :
    hyperTwoCircleAngle Θ_k r_i r_j =
      Real.arccos ((Real.cosh r_i * Real.cosh (hyperTwoCircleDist Θ_k r_i r_j) - Real.cosh r_j) /
        (Real.sinh r_i * Real.sinh (hyperTwoCircleDist Θ_k r_i r_j))) := by rfl

/-- Auxiliary inner angle
$\vartheta_i = \arccos\!\left(\frac{r_i^2 + l_{ij}^2 - r_j^2}{2 r_i l_{ij}}\right)$
at center $v_i$ of a Euclidean two-circle triangle with exterior intersection angle $\Theta_k$
and radii $r_i, r_j$. -/
@[nolint defsWithUnderscore]
noncomputable def euclidTwoCircleAngle (Θ_k r_i r_j : ℝ) : ℝ :=
  let l := euclidTwoCircleDist Θ_k r_i r_j
  Real.arccos ((r_i ^ 2 + l ^ 2 - r_j ^ 2) / (2 * r_i * l))

lemma euclidTwoCircleAngle_def :
    euclidTwoCircleAngle = fun Θ_k r_i r_j ↦
      let l := euclidTwoCircleDist Θ_k r_i r_j
      Real.arccos ((r_i ^ 2 + l ^ 2 - r_j ^ 2) / (2 * r_i * l)) := by rfl

@[simp, grind =]
lemma euclidTwoCircleAngle_apply (Θ_k r_i r_j : ℝ) :
    euclidTwoCircleAngle Θ_k r_i r_j =
      Real.arccos ((r_i ^ 2 + euclidTwoCircleDist Θ_k r_i r_j ^ 2 - r_j ^ 2) /
        (2 * r_i * euclidTwoCircleDist Θ_k r_i r_j)) := by rfl

/-- In any hyperbolic two-circle configuration $(v_i, v_j, v_k)$, the inner angle of
$\triangle v_i v_j v_k$ at center $v_i$ equals `hyperTwoCircleAngle Θ_k r_i r_j`. -/
theorem IsHyperTwoCircleConfig.angle_left {Θ_k r_i r_j : ℝ} {v_i v_j v_k : H₂}
    (h : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    hyperboloidPlaneAngle v_j v_i v_k = hyperTwoCircleAngle Θ_k r_i r_j := by
  have hl : hyperboloidDist v_i v_j = hyperTwoCircleDist Θ_k r_i r_j := h.dist_centers
  rw [hyperboloidPlaneAngle_apply, hyperboloidAngle_def, hyperboloidCosAngle_eq_cosh,
    hyperboloidDist_comm v_i v_k, hyperboloidDist_comm v_j v_k, h.2.1, h.2.2.1, hl,
    hyperTwoCircleAngle_apply]
  congr 1; ring

/-- In any hyperbolic two-circle configuration $(v_i, v_j, v_k)$, the inner angle of
$\triangle v_i v_j v_k$ at center $v_j$ equals `hyperTwoCircleAngle Θ_k r_j r_i`. -/
theorem IsHyperTwoCircleConfig.angle_right {Θ_k r_i r_j : ℝ} {v_i v_j v_k : H₂}
    (h : IsHyperTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    hyperboloidPlaneAngle v_i v_j v_k = hyperTwoCircleAngle Θ_k r_j r_i :=
  h.symm.angle_left

/-- In any Euclidean two-circle configuration $(v_i, v_j, v_k)$, the inner angle of
$\triangle v_i v_j v_k$ at center $v_i$ equals `euclidTwoCircleAngle Θ_k r_i r_j`. -/
theorem IsEuclidTwoCircleConfig.angle_left {Θ_k r_i r_j : ℝ} {v_i v_j v_k : ℝ × ℝ}
    (h : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    euclideanPlaneAngle v_j v_i v_k = euclidTwoCircleAngle Θ_k r_i r_j := by
  have hl : euclideanPlaneDist v_i v_j = euclidTwoCircleDist Θ_k r_i r_j := h.dist_centers
  have hij := ne₁₂_of_not_areCollinear isIncidenceGeometry_euclideanPlaneLines h.1
  have hik := ne₁₃_of_not_areCollinear isIncidenceGeometry_euclideanPlaneLines h.1
  have hl_pos : 0 < euclideanPlaneDist v_i v_j :=
    isDistanceFunction_euclideanPlaneDist.pos_of_ne hij
  have hi_pos : 0 < euclideanPlaneDist v_i v_k :=
    isDistanceFunction_euclideanPlaneDist.pos_of_ne hik
  have hri_eq : euclideanPlaneDist v_i v_k = r_i :=
    (isDistanceFunction_euclideanPlaneDist.comm v_i v_k).trans h.2.1
  have hcos : Real.cos (euclideanPlaneAngle v_j v_i v_k) =
      (r_i ^ 2 + euclidTwoCircleDist Θ_k r_i r_j ^ 2 - r_j ^ 2) /
        (2 * r_i * euclidTwoCircleDist Θ_k r_i r_j) := by
    rw [cos_euclideanPlaneAngle, ← hl, ← hri_eq, ← h.2.2.1]
    have hpol : 2 * ((v_j.1 - v_i.1) * (v_k.1 - v_i.1) + (v_j.2 - v_i.2) * (v_k.2 - v_i.2)) =
        euclideanPlaneDist v_i v_k ^ 2 + euclideanPlaneDist v_i v_j ^ 2 -
          euclideanPlaneDist v_k v_j ^ 2 := by
      rw [sq_euclideanPlaneDist v_i v_k, sq_euclideanPlaneDist v_i v_j,
        sq_euclideanPlaneDist v_k v_j]; ring
    field_simp [hl_pos.ne', hi_pos.ne']; linarith
  rw [euclidTwoCircleAngle_apply, ← hcos, Real.arccos_cos
    (by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_nonneg _ _ _)
    (by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_le_pi _ _ _)]

/-- In any Euclidean two-circle configuration $(v_i, v_j, v_k)$, the inner angle of
$\triangle v_i v_j v_k$ at center $v_j$ equals `euclidTwoCircleAngle Θ_k r_j r_i`. -/
theorem IsEuclidTwoCircleConfig.angle_right {Θ_k r_i r_j : ℝ} {v_i v_j v_k : ℝ × ℝ}
    (h : IsEuclidTwoCircleConfig Θ_k r_i r_j v_i v_j v_k) :
    euclideanPlaneAngle v_i v_j v_k = euclidTwoCircleAngle Θ_k r_j r_i :=
  h.symm.angle_left

private lemma arccos_div_sqrt_one_add_sq (x : ℝ) :
    Real.arccos (x / Real.sqrt (1 + x ^ 2)) = Real.pi / 2 - Real.arctan x := by
  have hden : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |x / Real.sqrt (1 + x ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_abs x])
  apply Real.injOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨by linarith [Real.arctan_lt_pi_div_two x], by linarith [Real.neg_pi_div_two_lt_arctan x]⟩
  rw [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2, Real.cos_pi_div_two_sub,
    Real.sin_arctan]

private lemma hyperTwoCircle_cosh_gt_one {Θ_k r_i r_j : ℝ} (hΘpi : Θ_k < Real.pi)
    (hΘ0 : 0 < Θ_k) (hri : 0 < r_i) (hrj : 0 < r_j) :
    1 < Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k := by
  have hcos : -1 < Real.cos Θ_k :=
    Real.cos_pi.symm.trans_lt
      (Real.strictAntiOn_cos ⟨hΘ0.le, hΘpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hΘpi)
  have hsi : 0 < Real.sinh r_i := Real.sinh_pos_iff.mpr hri
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hsij : 0 < Real.sinh r_i * Real.sinh r_j := mul_pos hsi hsj
  have h1 : 1 ≤ Real.cosh (r_i - r_j) := Real.one_le_cosh (r_i - r_j)
  rw [Real.cosh_sub] at h1
  nlinarith

private lemma hyperTwoCircle_cosh_sq_sub_one (Θ_k r_i r_j : ℝ) :
    (Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k) ^ 2 - 1 =
      (Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k) ^ 2 +
        (Real.sinh r_j * Real.sin Θ_k) ^ 2 := by
  linear_combination (Real.cosh r_j ^ 2 - Real.sinh r_j ^ 2 * Real.cos Θ_k ^ 2) *
    Real.cosh_sq_sub_sinh_sq r_i + Real.cosh_sq_sub_sinh_sq r_j -
    Real.sinh r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k

private lemma hyperTwoCircle_sinh_dist_sq {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    Real.sinh (hyperTwoCircleDist Θ_k r_i r_j) ^ 2 =
      (Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k) ^ 2 +
        (Real.sinh r_j * Real.sin Θ_k) ^ 2 := by
  have hc1 := hyperTwoCircle_cosh_gt_one hΘpi hΘ0 hri hrj
  have hcl : Real.cosh (hyperTwoCircleDist Θ_k r_i r_j) =
      Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k := by
    rw [hyperTwoCircleDist_apply, Real.cosh_arcosh hc1.le]
  rw [← hyperTwoCircle_cosh_sq_sub_one, ← hcl]
  linear_combination -Real.cosh_sq_sub_sinh_sq (hyperTwoCircleDist Θ_k r_i r_j)

private lemma euclidTwoCircle_sq_sum (Θ_k r_i r_j : ℝ) :
    r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k =
      (r_i + r_j * Real.cos Θ_k) ^ 2 + (r_j * Real.sin Θ_k) ^ 2 := by
  linear_combination -r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k

private lemma hyperTwoCircleAngle_eq_pi_div_two_sub_arctan {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    hyperTwoCircleAngle Θ_k r_i r_j = Real.pi / 2 - Real.arctan
      ((Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k) /
        (Real.sinh r_j * Real.sin Θ_k)) := by
  set c := Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k
  have hc1 : 1 < c := hyperTwoCircle_cosh_gt_one hΘpi hΘ0 hri hrj
  set l := hyperTwoCircleDist Θ_k r_i r_j
  have hcl : Real.cosh l = c := Real.cosh_arcosh hc1.le
  have hl_pos : 0 < l := by
    have hne : l ≠ 0 := fun h0 ↦ by rw [h0, Real.cosh_zero] at hcl; linarith
    exact lt_of_le_of_ne (Real.arcosh_nonneg hc1.le) hne.symm
  have hsl_pos : 0 < Real.sinh l := Real.sinh_pos_iff.mpr hl_pos
  have hsi_pos : 0 < Real.sinh r_i := Real.sinh_pos_iff.mpr hri
  have hsj_pos : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hsin_pos : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set N := Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k
  set D := Real.sinh r_j * Real.sin Θ_k
  have hD_pos : 0 < D := mul_pos hsj_pos hsin_pos
  set X := N / D
  have hsl_sq : Real.sinh l ^ 2 = D ^ 2 * (1 + X ^ 2) := by
    rw [show l = hyperTwoCircleDist Θ_k r_i r_j from rfl,
      hyperTwoCircle_sinh_dist_sq hΘ0 hΘpi hri hrj]
    dsimp only [X, N, D]; field_simp [hD_pos.ne']; ring
  have hsl_eq : Real.sinh l = D * Real.sqrt (1 + X ^ 2) := by
    have hsqrt_pos : 0 < D * Real.sqrt (1 + X ^ 2) :=
      mul_pos hD_pos (Real.sqrt_pos.mpr (by positivity))
    exact (sq_eq_sq₀ hsl_pos.le hsqrt_pos.le).mp
      (by rw [mul_pow, Real.sq_sqrt (by positivity), hsl_sq])
  have hnum : Real.cosh r_i * Real.cosh l - Real.cosh r_j = Real.sinh r_i * N := by
    rw [hcl]; dsimp only [c, N]
    linear_combination Real.cosh r_j * Real.cosh_sq_sub_sinh_sq r_i
  have hquot : (Real.cosh r_i * Real.cosh l - Real.cosh r_j) / (Real.sinh r_i * Real.sinh l) =
      X / Real.sqrt (1 + X ^ 2) := by
    rw [hnum, hsl_eq]; dsimp only [X]
    have hrt : Real.sqrt (1 + (N / D) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsi_pos.ne', hD_pos.ne', hrt]
  rw [hyperTwoCircleAngle_apply, show hyperTwoCircleDist Θ_k r_i r_j = l from rfl, hquot,
    arccos_div_sqrt_one_add_sq]

private lemma euclidTwoCircleAngle_eq_pi_div_two_sub_arctan {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    euclidTwoCircleAngle Θ_k r_i r_j = Real.pi / 2 - Real.arctan
      ((r_i + r_j * Real.cos Θ_k) / (r_j * Real.sin Θ_k)) := by
  have hsin_pos : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set N := r_i + r_j * Real.cos Θ_k
  set D := r_j * Real.sin Θ_k
  have hD_pos : 0 < D := mul_pos hrj hsin_pos
  set X := N / D
  set l := euclidTwoCircleDist Θ_k r_i r_j
  have hl_sq_sum : r_i ^ 2 + r_j ^ 2 + 2 * r_i * r_j * Real.cos Θ_k = N ^ 2 + D ^ 2 :=
    euclidTwoCircle_sq_sum Θ_k r_i r_j
  have hl_sq : l ^ 2 = D ^ 2 * (1 + X ^ 2) := by
    dsimp only [l, X]
    rw [euclidTwoCircleDist_apply, hl_sq_sum, Real.sq_sqrt (by positivity)]
    field_simp [hD_pos.ne']; ring
  have hl_eq : l = D * Real.sqrt (1 + X ^ 2) := by
    have hl_nn : 0 ≤ l := Real.sqrt_nonneg _
    have hrt_nn : 0 ≤ D * Real.sqrt (1 + X ^ 2) := by positivity
    exact (sq_eq_sq₀ hl_nn hrt_nn).mp (by rw [mul_pow, Real.sq_sqrt (by positivity), hl_sq])
  have hnum : r_i ^ 2 + l ^ 2 - r_j ^ 2 = 2 * r_i * N := by
    have h1 : l ^ 2 = N ^ 2 + D ^ 2 := by
      dsimp only [l]
      rw [euclidTwoCircleDist_apply, hl_sq_sum, Real.sq_sqrt (by positivity)]
    rw [h1]; dsimp only [N, D]
    linear_combination r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k
  have hquot : (r_i ^ 2 + l ^ 2 - r_j ^ 2) / (2 * r_i * l) = X / Real.sqrt (1 + X ^ 2) := by
    rw [hnum, hl_eq]; dsimp only [X]
    have hrt : Real.sqrt (1 + (N / D) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hri.ne', hD_pos.ne', hrt]
  rw [euclidTwoCircleAngle_apply, show euclidTwoCircleDist Θ_k r_i r_j = l from rfl, hquot,
    arccos_div_sqrt_one_add_sq]

/-- Closed-form partial derivative of the hyperbolic two-circle angle $\vartheta_i$ with respect
to $r_i$: $\partial \vartheta_i / \partial r_i =
-\frac{\cosh l_{ij} \sinh r_j \sin \Theta_k}{\sinh^2 l_{ij}}$. -/
theorem hasDerivAt_hyperTwoCircleAngle_left {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    HasDerivAt (fun x ↦ hyperTwoCircleAngle Θ_k x r_j)
      (-(Real.cosh (hyperTwoCircleDist Θ_k r_i r_j) * Real.sinh r_j * Real.sin Θ_k /
          Real.sinh (hyperTwoCircleDist Θ_k r_i r_j) ^ 2)) r_i := by
  set D := Real.sinh r_j * Real.sin Θ_k
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hD : 0 < D := mul_pos hsj hsin
  let g : ℝ → ℝ := fun x ↦
    (Real.sinh x * Real.cosh r_j + Real.cosh x * (Real.sinh r_j * Real.cos Θ_k)) / D
  have hg : HasDerivAt g
      ((Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * (Real.sinh r_j * Real.cos Θ_k)) / D)
      r_i :=
    (((Real.hasDerivAt_sinh r_i).mul_const (Real.cosh r_j)).add
      ((Real.hasDerivAt_cosh r_i).mul_const (Real.sinh r_j * Real.cos Θ_k))).div_const D
  have hmain := ((Real.hasDerivAt_arctan (g r_i)).comp r_i hg).const_sub (Real.pi / 2)
  have hev : (fun x ↦ Real.pi / 2 - Real.arctan (g x)) =ᶠ[𝓝 r_i]
      fun x ↦ hyperTwoCircleAngle Θ_k x r_j := by
    filter_upwards [Ioi_mem_nhds hri] with x hx
    rw [hyperTwoCircleAngle_eq_pi_div_two_sub_arctan hΘ0 hΘpi hx hrj]
    dsimp only [g, D]; congr 3; ring
  refine (hmain.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  set c := Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k
  have hc1 : 1 < c := hyperTwoCircle_cosh_gt_one hΘpi hΘ0 hri hrj
  set l := hyperTwoCircleDist Θ_k r_i r_j
  have hcl : Real.cosh l = c := Real.cosh_arcosh hc1.le
  have hsl_sq : Real.sinh l ^ 2 = D ^ 2 * (1 + g r_i ^ 2) := by
    rw [show l = hyperTwoCircleDist Θ_k r_i r_j from rfl,
      hyperTwoCircle_sinh_dist_sq hΘ0 hΘpi hri hrj]
    dsimp only [g, D]; field_simp [hD.ne']; ring
  have h1g : 0 < 1 + g r_i ^ 2 := by positivity
  rw [hcl, hsl_sq, mul_assoc, show Real.sinh r_j * Real.sin Θ_k = D from rfl]
  have hce : Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * (Real.sinh r_j * Real.cos Θ_k) = c :=
    by dsimp only [c]; ring
  rw [hce]; field_simp [hD.ne', h1g.ne']

/-- Closed-form partial derivative of the hyperbolic two-circle angle $\vartheta_i$ with respect
to $r_j$:
$\frac{\partial \vartheta_i}{\partial r_j} = \frac{\sinh r_i \sin \Theta_k}{\sinh^2 l_{ij}}$. -/
theorem hasDerivAt_hyperTwoCircleAngle_right {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    HasDerivAt (fun y ↦ hyperTwoCircleAngle Θ_k r_i y)
      (Real.sinh r_i * Real.sin Θ_k / Real.sinh (hyperTwoCircleDist Θ_k r_i r_j) ^ 2) r_j := by
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set D := Real.sinh r_j * Real.sin Θ_k
  have hD : 0 < D := mul_pos hsj hsin
  let num : ℝ → ℝ := fun y ↦
    Real.sinh r_i * Real.cosh y + (Real.cosh r_i * Real.cos Θ_k) * Real.sinh y
  let den : ℝ → ℝ := fun y ↦ Real.sinh y * Real.sin Θ_k
  have hnum : HasDerivAt num
      (Real.sinh r_i * Real.sinh r_j + (Real.cosh r_i * Real.cos Θ_k) * Real.cosh r_j) r_j :=
    ((Real.hasDerivAt_cosh r_j).const_mul (Real.sinh r_i)).add
      ((Real.hasDerivAt_sinh r_j).const_mul (Real.cosh r_i * Real.cos Θ_k))
  have hden : HasDerivAt den (Real.cosh r_j * Real.sin Θ_k) r_j :=
    (Real.hasDerivAt_sinh r_j).mul_const (Real.sin Θ_k)
  let g : ℝ → ℝ := fun y ↦ num y / den y
  have hg : HasDerivAt g (-(Real.sinh r_i * Real.sin Θ_k) / D ^ 2) r_j := by
    refine (hnum.div hden hD.ne').congr_deriv ?_
    refine congrArg (· / D ^ 2) ?_
    dsimp only [num, den]
    linear_combination -(Real.sinh r_i * Real.sin Θ_k) * Real.cosh_sq_sub_sinh_sq r_j
  have hmain := ((Real.hasDerivAt_arctan (g r_j)).comp r_j hg).const_sub (Real.pi / 2)
  have hev : (fun y ↦ Real.pi / 2 - Real.arctan (g y)) =ᶠ[𝓝 r_j]
      fun y ↦ hyperTwoCircleAngle Θ_k r_i y := by
    filter_upwards [Ioi_mem_nhds hrj] with y hy
    rw [hyperTwoCircleAngle_eq_pi_div_two_sub_arctan hΘ0 hΘpi hri hy]
    dsimp only [g, num, den]; congr 3; ring
  refine (hmain.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  set l := hyperTwoCircleDist Θ_k r_i r_j
  have hsl_sq : Real.sinh l ^ 2 = D ^ 2 * (1 + g r_j ^ 2) := by
    rw [show l = hyperTwoCircleDist Θ_k r_i r_j from rfl,
      hyperTwoCircle_sinh_dist_sq hΘ0 hΘpi hri hrj]
    dsimp only [g, num, den, D]; field_simp [hD.ne']; ring
  have h1g : 0 < 1 + g r_j ^ 2 := by positivity
  rw [hsl_sq]
  field_simp [hD.ne', h1g.ne']

/-- Strict negativity $\frac{\partial \vartheta_i}{\partial r_i} < 0$ in hyperbolic background
geometry for $\Theta_k \in (0, \pi)$ and $r_i, r_j > 0$. -/
theorem deriv_hyperTwoCircleAngle_left_neg {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    deriv (fun x ↦ hyperTwoCircleAngle Θ_k x r_j) r_i < 0 := by
  rw [(hasDerivAt_hyperTwoCircleAngle_left hΘ0 hΘpi hri hrj).deriv]
  set l := hyperTwoCircleDist Θ_k r_i r_j
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hsl_sq : 0 < Real.sinh l ^ 2 := by
    rw [show l = hyperTwoCircleDist Θ_k r_i r_j from rfl,
      hyperTwoCircle_sinh_dist_sq hΘ0 hΘpi hri hrj]
    positivity
  have hpos : 0 < Real.cosh l * Real.sinh r_j * Real.sin Θ_k / Real.sinh l ^ 2 :=
    div_pos (mul_pos (mul_pos (Real.cosh_pos l) hsj) hsin) hsl_sq
  exact neg_neg_of_pos hpos

/-- Strict positivity $\frac{\partial \vartheta_i}{\partial r_j} > 0$ in hyperbolic background
geometry for $\Theta_k \in (0, \pi)$ and $r_i, r_j > 0$. -/
theorem deriv_hyperTwoCircleAngle_right_pos {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    0 < deriv (fun y ↦ hyperTwoCircleAngle Θ_k r_i y) r_j := by
  rw [(hasDerivAt_hyperTwoCircleAngle_right hΘ0 hΘpi hri hrj).deriv]
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hsl_sq : 0 < Real.sinh (hyperTwoCircleDist Θ_k r_i r_j) ^ 2 := by
    rw [hyperTwoCircle_sinh_dist_sq hΘ0 hΘpi hri hrj]
    positivity
  exact div_pos (mul_pos (Real.sinh_pos_iff.mpr hri) hsin) hsl_sq

/-- Weighted symmetry and strict positivity
$\sinh r_j \frac{\partial \vartheta_i}{\partial r_j} =
\sinh r_i \frac{\partial \vartheta_j}{\partial r_i} > 0$ in hyperbolic background geometry. -/
theorem sinh_mul_deriv_hyperTwoCircleAngle_symm {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    Real.sinh r_j * deriv (fun y ↦ hyperTwoCircleAngle Θ_k r_i y) r_j =
      Real.sinh r_i * deriv (fun x ↦ hyperTwoCircleAngle Θ_k r_j x) r_i ∧
    0 < Real.sinh r_j * deriv (fun y ↦ hyperTwoCircleAngle Θ_k r_i y) r_j := by
  refine ⟨?_, mul_pos (Real.sinh_pos_iff.mpr hrj)
    (deriv_hyperTwoCircleAngle_right_pos hΘ0 hΘpi hri hrj)⟩
  rw [(hasDerivAt_hyperTwoCircleAngle_right hΘ0 hΘpi hri hrj).deriv,
    (hasDerivAt_hyperTwoCircleAngle_right hΘ0 hΘpi hrj hri).deriv,
    hyperTwoCircleDist_comm Θ_k r_j r_i]
  ring

/-- Closed-form partial derivative of the Euclidean two-circle angle $\vartheta_i$ with respect
to $r_i$:
$\frac{\partial \vartheta_i}{\partial r_i} = -\frac{r_j \sin \Theta_k}{l_{ij}^2}$. -/
theorem hasDerivAt_euclidTwoCircleAngle_left {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    HasDerivAt (fun x ↦ euclidTwoCircleAngle Θ_k x r_j)
      (-(r_j * Real.sin Θ_k / euclidTwoCircleDist Θ_k r_i r_j ^ 2)) r_i := by
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set D := r_j * Real.sin Θ_k
  have hD : 0 < D := mul_pos hrj hsin
  let g : ℝ → ℝ := fun x ↦ (x + r_j * Real.cos Θ_k) / D
  have hg : HasDerivAt g (1 / D) r_i :=
    ((hasDerivAt_id r_i).add_const (r_j * Real.cos Θ_k)).div_const D
  have hmain := ((Real.hasDerivAt_arctan (g r_i)).comp r_i hg).const_sub (Real.pi / 2)
  have hev : (fun x ↦ Real.pi / 2 - Real.arctan (g x)) =ᶠ[𝓝 r_i]
      fun x ↦ euclidTwoCircleAngle Θ_k x r_j := by
    filter_upwards [Ioi_mem_nhds hri] with x hx
    exact (euclidTwoCircleAngle_eq_pi_div_two_sub_arctan hΘ0 hΘpi hx hrj).symm
  refine (hmain.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hl_sq : euclidTwoCircleDist Θ_k r_i r_j ^ 2 = D ^ 2 * (1 + g r_i ^ 2) := by
    rw [euclidTwoCircleDist_apply, euclidTwoCircle_sq_sum Θ_k r_i r_j, Real.sq_sqrt (by positivity)]
    dsimp only [g, D]; field_simp [hD.ne']; ring
  have h1g : 0 < 1 + g r_i ^ 2 := by positivity
  rw [hl_sq]
  field_simp [hD.ne', h1g.ne']

/-- Closed-form partial derivative of the Euclidean two-circle angle $\vartheta_i$ with respect
to $r_j$:
$\frac{\partial \vartheta_i}{\partial r_j} = \frac{r_i \sin \Theta_k}{l_{ij}^2}$. -/
theorem hasDerivAt_euclidTwoCircleAngle_right {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    HasDerivAt (fun y ↦ euclidTwoCircleAngle Θ_k r_i y)
      (r_i * Real.sin Θ_k / euclidTwoCircleDist Θ_k r_i r_j ^ 2) r_j := by
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set D := r_j * Real.sin Θ_k
  have hD : 0 < D := mul_pos hrj hsin
  let g : ℝ → ℝ := fun y ↦ (r_i + y * Real.cos Θ_k) / (y * Real.sin Θ_k)
  have hg : HasDerivAt g (-(r_i * Real.sin Θ_k) / D ^ 2) r_j := by
    have hnum : HasDerivAt (fun y : ℝ ↦ r_i + y * Real.cos Θ_k) (Real.cos Θ_k) r_j := by
      simpa using ((hasDerivAt_id r_j).mul_const (Real.cos Θ_k)).const_add r_i
    have hden : HasDerivAt (fun y : ℝ ↦ y * Real.sin Θ_k) (Real.sin Θ_k) r_j := by
      simpa using (hasDerivAt_id r_j).mul_const (Real.sin Θ_k)
    refine (hnum.div hden hD.ne').congr_deriv ?_
    dsimp only [D]; field_simp [hD.ne']; ring
  have hmain := ((Real.hasDerivAt_arctan (g r_j)).comp r_j hg).const_sub (Real.pi / 2)
  have hev : (fun y ↦ Real.pi / 2 - Real.arctan (g y)) =ᶠ[𝓝 r_j]
      fun y ↦ euclidTwoCircleAngle Θ_k r_i y := by
    filter_upwards [Ioi_mem_nhds hrj] with y hy
    exact (euclidTwoCircleAngle_eq_pi_div_two_sub_arctan hΘ0 hΘpi hri hy).symm
  refine (hmain.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hl_sq : euclidTwoCircleDist Θ_k r_i r_j ^ 2 = D ^ 2 * (1 + g r_j ^ 2) := by
    rw [euclidTwoCircleDist_apply, euclidTwoCircle_sq_sum Θ_k r_i r_j, Real.sq_sqrt (by positivity)]
    dsimp only [g, D]; field_simp [hD.ne']; ring
  have h1g : 0 < 1 + g r_j ^ 2 := by positivity
  rw [hl_sq]; field_simp [hD.ne', h1g.ne']

/-- Strict negativity $\frac{\partial \vartheta_i}{\partial r_i} < 0$ in Euclidean background
geometry for $\Theta_k \in (0, \pi)$ and $r_i, r_j > 0$. -/
theorem deriv_euclidTwoCircleAngle_left_neg {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    deriv (fun x ↦ euclidTwoCircleAngle Θ_k x r_j) r_i < 0 := by
  rw [(hasDerivAt_euclidTwoCircleAngle_left hΘ0 hΘpi hri hrj).deriv]
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hl_pos : 0 < euclidTwoCircleDist Θ_k r_i r_j ^ 2 := by
    rw [euclidTwoCircleDist_apply, euclidTwoCircle_sq_sum, Real.sq_sqrt (by positivity)]
    positivity
  exact neg_neg_of_pos (div_pos (mul_pos hrj hsin) hl_pos)

/-- Strict positivity $\frac{\partial \vartheta_i}{\partial r_j} > 0$ in Euclidean background
geometry for $\Theta_k \in (0, \pi)$ and $r_i, r_j > 0$. -/
theorem deriv_euclidTwoCircleAngle_right_pos {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    0 < deriv (fun y ↦ euclidTwoCircleAngle Θ_k r_i y) r_j := by
  rw [(hasDerivAt_euclidTwoCircleAngle_right hΘ0 hΘpi hri hrj).deriv]
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hl_pos : 0 < euclidTwoCircleDist Θ_k r_i r_j ^ 2 := by
    rw [euclidTwoCircleDist_apply, euclidTwoCircle_sq_sum, Real.sq_sqrt (by positivity)]
    positivity
  exact div_pos (mul_pos hri hsin) hl_pos

/-- Weighted symmetry and strict positivity
$r_j \frac{\partial \vartheta_i}{\partial r_j} =
r_i \frac{\partial \vartheta_j}{\partial r_i} > 0$ in Euclidean background geometry. -/
theorem mul_deriv_euclidTwoCircleAngle_symm {Θ_k r_i r_j : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hri : 0 < r_i) (hrj : 0 < r_j) :
    r_j * deriv (fun y ↦ euclidTwoCircleAngle Θ_k r_i y) r_j =
      r_i * deriv (fun x ↦ euclidTwoCircleAngle Θ_k r_j x) r_i ∧
    0 < r_j * deriv (fun y ↦ euclidTwoCircleAngle Θ_k r_i y) r_j := by
  refine ⟨?_, mul_pos hrj (deriv_euclidTwoCircleAngle_right_pos hΘ0 hΘpi hri hrj)⟩
  rw [(hasDerivAt_euclidTwoCircleAngle_right hΘ0 hΘpi hri hrj).deriv,
    (hasDerivAt_euclidTwoCircleAngle_right hΘ0 hΘpi hrj hri).deriv,
    euclidTwoCircleDist_comm Θ_k r_j r_i]
  ring

/-- In hyperbolic background geometry, for fixed $\Theta_k \in (0, \pi)$, $r_j > 0$, and any
$\varepsilon > 0$, there exists $M > 0$ such that $\vartheta_i < \varepsilon$ whenever
$r_i > M$. -/
theorem exists_radius_hyperTwoCircleAngle_lt {Θ_k r_j ε : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hrj : 0 < r_j) (hε : 0 < ε) :
    ∃ M > 0, ∀ r_i > M, hyperTwoCircleAngle Θ_k r_i r_j < ε := by
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  have hsin : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  set D := Real.sinh r_j * Real.sin Θ_k
  have hD : 0 < D := mul_pos hsj hsin
  set δ := min (ε / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_lt_pi2 : δ < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  set K := Real.tan (Real.pi / 2 - δ)
  let M : ℝ := max 1 (r_j + Real.arsinh (K * D))
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_left _ _), fun r_i hri_gt ↦ ?_⟩
  have hri : 0 < r_i := lt_trans (lt_of_lt_of_le one_pos (le_max_left _ _)) hri_gt
  rw [hyperTwoCircleAngle_eq_pi_div_two_sub_arctan hΘ0 hΘpi hri hrj]
  have hdiff : Real.arsinh (K * D) < r_i - r_j := by
    linarith [le_max_right 1 (r_j + Real.arsinh (K * D))]
  have hsinh_gt : K * D < Real.sinh (r_i - r_j) := by
    rw [← Real.sinh_arsinh (K * D)]
    exact Real.sinh_lt_sinh.mpr hdiff
  have hnum_ge : Real.sinh (r_i - r_j) ≤
      Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k := by
    rw [Real.sinh_sub]
    have hcos : -1 ≤ Real.cos Θ_k := Real.neg_one_le_cos Θ_k
    have hcs : 0 < Real.cosh r_i * Real.sinh r_j := mul_pos (Real.cosh_pos r_i) hsj
    nlinarith
  have hK_lt : K <
      (Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k) / D :=
    (lt_div_iff₀ hD).mpr (lt_of_lt_of_le hsinh_gt hnum_ge)
  have harctan : Real.pi / 2 - δ < Real.arctan
      ((Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k) / D) := by
    have htan := Real.arctan_tan (x := Real.pi / 2 - δ) (by linarith) (by linarith)
    rw [← htan]
    exact Real.arctan_lt_arctan_iff.mpr hK_lt
  linarith

end TwoCircleAngles

end Papers.arxiv_2501_01678
