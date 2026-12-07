module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Anikin,
   "Complexity of Radon transforms", arXiv:2506.18911 (v3),
   https://arxiv.org/abs/2506.18911 (DOI: 10.54546/NaturalSciRev.100501).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18911.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Linearity, Quadrant Holonomy, and Defect Extraction (`arXiv:2506.18911v3`, Section 3)

This module formalizes Section 3 of I. V. Anikin, *Complexity of Radon transforms*
(`arXiv:2506.18911v3`, *Natural Sci.Rev.* 2 (2025) 5, 100501):
1. Slice linearity (`radonTransform2D_add`, `radonTransform2D_neg`, `radonTransform2D_sub`) of the
   planar Radon transform.
2. Geometric disjointness of affine Radon lines from the opposite open/closed quadrants when
   $\tau > 0$ and $\varphi \in [0, \pi/2]$, reducing $\mathcal{R}[G](\tau, \varphi)$ to the first
   quadrant, $\mathcal{R}[G](\tau, \varphi + \pi)$ to the third quadrant, and vanishing of the
   isolated third-quadrant branch after a second $\pi$-shift while $\mathcal{R}[G](\tau, \varphi +
   2\pi)$ recovers $\mathcal{R}[g_1 \Theta_I](\tau, \varphi)$.
3. Non-trivial quadrant holonomy inequalities for `combinedQuadrant` and `defectQuadrant`, together
   with a concrete isotropic Gaussian witness simultaneously inhabiting all nonvanishing, parity,
   and slice-integrability hypotheses.
4. Extraction of a first-quadrant defect $g_1$ from an even background $g_2$ via the difference
   $\mathcal{R}[\tilde{G}](\tau, \varphi) - \mathcal{R}[\tilde{G}](\tau, \varphi + \pi) =
   \mathcal{R}[g_1 \Theta_I](\tau, \varphi)$, accounting for the measure-zero intersection of any
   non-central Radon line with the coordinate axes.
5. Explicit one-sided radial jump discontinuity $\lim_{\tau \to 0^+} \mathcal{R}[G](\tau, 0) \neq
   \lim_{\tau \to 0^-} \mathcal{R}[G](\tau, 0)$ for distinct isotropic Gaussian profiles in the
   first and third quadrants.

## Main declarations

- `Papers.«arxiv-2506.18911».radonTransform2D_add`,
  `Papers.«arxiv-2506.18911».radonTransform2D_neg`,
  `Papers.«arxiv-2506.18911».radonTransform2D_sub`: slice linearity of `radonTransform2D`.
- `Papers.«arxiv-2506.18911».notMem_quadrantIII_of_line_pos`,
  `Papers.«arxiv-2506.18911».notMem_quadrantI_of_line_add_pi_pos`,
  `Papers.«arxiv-2506.18911».radonTransform2D_mul_thetaIII_eq_zero`,
  `Papers.«arxiv-2506.18911».radonTransform2D_mul_thetaIII_add_two_pi_eq_zero`,
  `Papers.«arxiv-2506.18911».radonTransform2D_mul_thetaI_add_pi_eq_zero`,
  `Papers.«arxiv-2506.18911».radonTransform2D_combinedQuadrant_eq`,
  `Papers.«arxiv-2506.18911».radonTransform2D_combinedQuadrant_add_pi_eq`,
  `Papers.«arxiv-2506.18911».radonTransform2D_combinedQuadrant_add_two_pi_eq`,
  `Papers.«arxiv-2506.18911».radonTransform2D_combinedQuadrant_of_neg`: quadrant
  line-disjointness and branch reductions.
- `Papers.«arxiv-2506.18911».radonTransform2D_holonomy_ne`,
  `Papers.«arxiv-2506.18911».radonTransform2D_defect_holonomy_ne`,
  `Papers.«arxiv-2506.18911».integrable_slice_exp_neg_norm_sq`,
  `Papers.«arxiv-2506.18911».radonTransform2D_exp_neg_norm_sq_mul_thetaI_zero`,
  `Papers.«arxiv-2506.18911».radonTransform2D_exp_neg_norm_sq_mul_thetaIII_zero`,
  `Papers.«arxiv-2506.18911».exists_quadrant_holonomy_witness`: quadrant holonomy inequalities and
  explicit Gaussian evaluation and witness.
- `Papers.«arxiv-2506.18911».radonTransform2D_defectQuadrant_eq`,
  `Papers.«arxiv-2506.18911».radonTransform2D_defectQuadrant_add_pi_eq`,
  `Papers.«arxiv-2506.18911».radonTransform2D_mul_thetaIII_add_pi_eq_mul_thetaI`,
  `Papers.«arxiv-2506.18911».integrable_slice_mul_thetaI`,
  `Papers.«arxiv-2506.18911».radonTransform2D_defect_extract_of_thetaI`,
  `Papers.«arxiv-2506.18911».radonTransform2D_defect_extract`: defect extraction from an even
  background.
- `Papers.«arxiv-2506.18911».exists_radonTransform2D_boundary_jump`: one-sided radial boundary jump
  discontinuity at $\tau = 0$.

## Source correspondence

From `Radon-Complex-v6-ar2.tex` (`\label{Non-lin}`, lines 315–481):
- `\label{Lin-1}`: `radonTransform2D_add`, `radonTransform2D_neg`, `radonTransform2D_sub`.
- `\label{F-RT-1}`, `\label{F-RT-2}`: `notMem_quadrantIII_of_line_pos`,
  `radonTransform2D_mul_thetaIII_eq_zero`, `radonTransform2D_combinedQuadrant_eq`.
- `\label{F-RT-3}`: `notMem_quadrantI_of_line_add_pi_pos`,
  `radonTransform2D_mul_thetaI_add_pi_eq_zero`, `radonTransform2D_combinedQuadrant_add_pi_eq`,
  `radonTransform2D_combinedQuadrant_of_neg`.
- `\label{F-RT-4}`: `radonTransform2D_mul_thetaIII_add_two_pi_eq_zero`.
- `\label{F-RT-5}`: `radonTransform2D_combinedQuadrant_add_two_pi_eq`.
- `\label{F-RT-6}`: `radonTransform2D_holonomy_ne`, `exists_quadrant_holonomy_witness`.
- `\label{right-left-lim}`: `radonTransform2D_exp_neg_norm_sq_mul_thetaI_zero`,
  `radonTransform2D_exp_neg_norm_sq_mul_thetaIII_zero`,
  `exists_radonTransform2D_boundary_jump`.
- `\label{g1-g2-com-W1}`, `\label{F-RT-7}`: `radonTransform2D_defectQuadrant_eq`,
  `radonTransform2D_defectQuadrant_add_pi_eq`, `radonTransform2D_defect_holonomy_ne`,
  `radonTransform2D_mul_thetaIII_add_pi_eq_mul_thetaI`, `integrable_slice_mul_thetaI`,
  `radonTransform2D_defect_extract_of_thetaI`, `radonTransform2D_defect_extract`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18911

open Filter MeasureTheory Real InnerProductSpace
open scoped Real ENNReal Topology

section Linearity

/-- Linearity of `radonTransform2D` under line integrability along $(\tau, \varphi)$:
$\mathcal{R}[f_1 + f_2](\tau, \varphi) = \mathcal{R}[f_1](\tau, \varphi) +
\mathcal{R}[f_2](\tau, \varphi)$. -/
theorem radonTransform2D_add {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (τ φ : ℝ)
    (hf₁ : Integrable (fun s : ℝ ↦ f₁ (τ • radonDir φ + s • radonPerp φ)) volume)
    (hf₂ : Integrable (fun s : ℝ ↦ f₂ (τ • radonDir φ + s • radonPerp φ)) volume) :
    radonTransform2D (f₁ + f₂) τ φ =
      radonTransform2D f₁ τ φ + radonTransform2D f₂ τ φ := by
  rw [radonTransform2D_def, radonTransform2D_def, radonTransform2D_def]
  exact MeasureTheory.radonTransform_add (radonDir φ) τ
    ((MeasureTheory.integrable_orthogonalHyperplane_two_iff f₁ (radonDir φ)
      (norm_radonDir φ) τ).mpr (by simpa only [radonPerp_def] using hf₁))
    ((MeasureTheory.integrable_orthogonalHyperplane_two_iff f₂ (radonDir φ)
      (norm_radonDir φ) τ).mpr (by simpa only [radonPerp_def] using hf₂))

/-- Negation homogeneity of `radonTransform2D`:
$\mathcal{R}[-f](\tau, \varphi) = -\mathcal{R}[f](\tau, \varphi)$. -/
@[simp]
theorem radonTransform2D_neg (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) :
    radonTransform2D (-f) τ φ = -radonTransform2D f τ φ := by
  simpa using radonTransform2D_smul (-1 : ℂ) f τ φ

/-- Subtraction linearity of `radonTransform2D` under line integrability along $(\tau, \varphi)$:
$\mathcal{R}[f_1 - f_2](\tau, \varphi) = \mathcal{R}[f_1](\tau, \varphi) -
\mathcal{R}[f_2](\tau, \varphi)$. -/
theorem radonTransform2D_sub {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (τ φ : ℝ)
    (hf₁ : Integrable (fun s : ℝ ↦ f₁ (τ • radonDir φ + s • radonPerp φ)) volume)
    (hf₂ : Integrable (fun s : ℝ ↦ f₂ (τ • radonDir φ + s • radonPerp φ)) volume) :
    radonTransform2D (f₁ - f₂) τ φ =
      radonTransform2D f₁ τ φ - radonTransform2D f₂ τ φ := by
  rw [sub_eq_add_neg, radonTransform2D_add τ φ hf₁ hf₂.neg, radonTransform2D_neg, ← sub_eq_add_neg]

end Linearity

section QuadrantDisjointness

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, every point
$\tau \vec{\mathbf{n}}_\varphi + s \vec{\mathbf{n}}_\varphi^\perp$ on the $(\tau, \varphi)$ Radon
line lies outside the open third quadrant $\Omega_{III}$. -/
theorem notMem_quadrantIII_of_line_pos {τ φ : ℝ} (hτ : 0 < τ)
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (s : ℝ) :
    τ • radonDir φ + s • radonPerp φ ∉ quadrantIII := by
  intro hx
  rw [mem_quadrantIII_iff] at hx
  have hcos : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have hproj : ⟪τ • radonDir φ + s • radonPerp φ, radonDir φ⟫_ℝ = τ :=
    congrArg Prod.fst ((radonCoordLinearEquiv φ).symm_apply_apply (τ, s))
  rw [inner_self_radonDir_eq] at hproj
  have h0 : (τ • radonDir φ + s • radonPerp φ).ofLp 0 * Real.cos φ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hx.1.le hcos
  have h1 : (τ • radonDir φ + s • radonPerp φ).ofLp 1 * Real.sin φ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hx.2.le hsin
  linarith

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, every point
$\tau \vec{\mathbf{n}}_{\varphi + \pi} + s \vec{\mathbf{n}}_{\varphi + \pi}^\perp$ on the
$(\tau, \varphi + \pi)$ Radon line lies outside the closed first quadrant $\Omega_I$. -/
theorem notMem_quadrantI_of_line_add_pi_pos {τ φ : ℝ} (hτ : 0 < τ)
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (s : ℝ) :
    τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi) ∉ quadrantI := by
  intro hx
  rw [mem_quadrantI_iff] at hx
  have hcos : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have hline : τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi) =
      radonCoordLinearEquiv φ (-τ, -s) := by
    rw [radonDir_add_pi, radonPerp_add_pi, radonCoordLinearEquiv_apply, smul_neg, smul_neg,
      neg_smul, neg_smul]
  have hproj : ⟪τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi), radonDir φ⟫_ℝ = -τ := by
    rw [hline]
    exact congrArg Prod.fst ((radonCoordLinearEquiv φ).symm_apply_apply (-τ, -s))
  rw [inner_self_radonDir_eq] at hproj
  have h0 : 0 ≤ (τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi)).ofLp 0 * Real.cos φ :=
    mul_nonneg hx.1 hcos
  have h1 : 0 ≤ (τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi)).ofLp 1 * Real.sin φ :=
    mul_nonneg hx.2 hsin
  linarith

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, the Radon transform of any third-quadrant
localized profile $g \Theta_{III}$ vanishes identically at $(\tau, \varphi)$. -/
theorem radonTransform2D_mul_thetaIII_eq_zero (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (fun x ↦ g x * thetaIII x) τ φ = 0 := by
  rw [radonTransform2D_eq_integral]
  have hzero : (fun s : ℝ ↦ g (τ • radonDir φ + s • radonPerp φ) *
      thetaIII (τ • radonDir φ + s • radonPerp φ)) = 0 := by
    ext s
    rw [thetaIII_of_notMem (notMem_quadrantIII_of_line_pos hτ hφ s), mul_zero, Pi.zero_apply]
  rw [hzero, Pi.zero_def, integral_zero]

/-- After two consecutive $\pi$-shifts, the isolated third-quadrant Radon projection
$\mathcal{R}[g_2 \Theta_{III}](\tau, \varphi + \pi + \pi)$ vanishes for $\tau > 0$ and
$\varphi \in [0, \pi/2]$. -/
theorem radonTransform2D_mul_thetaIII_add_two_pi_eq_zero (g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) = 0 := by
  rw [show φ + Real.pi + Real.pi = φ + 2 * Real.pi by ring, radonTransform2D_add_two_pi]
  exact radonTransform2D_mul_thetaIII_eq_zero g₂ hτ hφ

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, the Radon transform of any first-quadrant
localized profile $g_1 \Theta_I$ vanishes identically at the $\pi$-shifted angle $\varphi + \pi$. -/
theorem radonTransform2D_mul_thetaI_add_pi_eq_zero (g₁ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (fun x ↦ g₁ x * thetaI x) τ (φ + Real.pi) = 0 := by
  rw [radonTransform2D_eq_integral]
  have hzero : (fun s : ℝ ↦ g₁ (τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi)) *
      thetaI (τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi))) = 0 := by
    ext s
    rw [thetaI_of_notMem (notMem_quadrantI_of_line_add_pi_pos hτ hφ s), mul_zero, Pi.zero_apply]
  rw [hzero, Pi.zero_def, integral_zero]

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, the Radon transform of
$G = g_1 \Theta_I + g_2 \Theta_{III}$ reduces to $\mathcal{R}[g_1 \Theta_I](\tau, \varphi)$. -/
theorem radonTransform2D_combinedQuadrant_eq (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (combinedQuadrant g₁ g₂) τ φ =
      radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ := by
  rw [radonTransform2D_eq_integral, radonTransform2D_eq_integral]
  congr 1 with s
  rw [combinedQuadrant_apply, thetaIII_of_notMem (notMem_quadrantIII_of_line_pos hτ hφ s),
    mul_zero, add_zero]

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, shifting $\varphi \mapsto \varphi + \pi$ reduces
$\mathcal{R}[G](\tau, \varphi + \pi)$ to $\mathcal{R}[g_2 \Theta_{III}](\tau, \varphi + \pi)$. -/
theorem radonTransform2D_combinedQuadrant_add_pi_eq (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (combinedQuadrant g₁ g₂) τ (φ + Real.pi) =
      radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi) := by
  rw [radonTransform2D_eq_integral, radonTransform2D_eq_integral]
  congr 1 with s
  rw [combinedQuadrant_apply, thetaI_of_notMem (notMem_quadrantI_of_line_add_pi_pos hτ hφ s),
    mul_zero, zero_add]

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, a full $2\pi$ rotation of $G$ recovers the
first-quadrant Radon projection $\mathcal{R}[g_1 \Theta_I](\tau, \varphi)$. -/
theorem radonTransform2D_combinedQuadrant_add_two_pi_eq (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (combinedQuadrant g₁ g₂) τ (φ + 2 * Real.pi) =
      radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ := by
  rw [radonTransform2D_add_two_pi, radonTransform2D_combinedQuadrant_eq g₁ g₂ hτ hφ]

/-- For $\tau < 0$ and $\varphi \in [0, \pi/2]$, the Radon transform of
$G = g_1 \Theta_I + g_2 \Theta_{III}$ reduces to $\mathcal{R}[g_2 \Theta_{III}](\tau, \varphi)$. -/
theorem radonTransform2D_combinedQuadrant_of_neg (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : τ < 0) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (combinedQuadrant g₁ g₂) τ φ =
      radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ φ := by
  have h1 := radonTransform2D_combinedQuadrant_add_pi_eq g₁ g₂ (neg_pos.mpr hτ) hφ
  rwa [radonTransform2D_add_pi, radonTransform2D_add_pi, neg_neg] at h1

end QuadrantDisjointness

section HolonomyAndDefectExtraction

/-- Non-trivial quadrant holonomy for `combinedQuadrant`: when $\tau > 0$, $\varphi \in [0, \pi/2]$,
and $\mathcal{R}[g_1 \Theta_I](\tau, \varphi) \neq 0$, continuing the intermediate $\pi$-shifted
third-quadrant branch by a second $\pi$-shift disagrees with both
$\mathcal{R}[g_1 \Theta_I](\tau, \varphi)$ and $\mathcal{R}[G](\tau, \varphi + 2\pi)$. -/
theorem radonTransform2D_holonomy_ne (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2))
    (hg₁ : radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ ≠ 0) :
    radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) ≠
      radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ ∧
    radonTransform2D (combinedQuadrant g₁ g₂) τ (φ + 2 * Real.pi) ≠
      radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) := by
  rw [radonTransform2D_mul_thetaIII_add_two_pi_eq_zero g₂ hτ hφ,
    radonTransform2D_combinedQuadrant_add_two_pi_eq g₁ g₂ hτ hφ]
  exact ⟨hg₁.symm, hg₁⟩

/-- Non-trivial quadrant holonomy for the defect-background combination `defectQuadrant`: when
$\tau > 0$, $\varphi \in [0, \pi/2]$, and $\mathcal{R}[(g_1 + g_2) \Theta_I](\tau, \varphi) \neq 0$,
continuing the third-quadrant background branch by a second $\pi$-shift disagrees with both
$\mathcal{R}[(g_1 + g_2) \Theta_I](\tau, \varphi)$ and
$\mathcal{R}[\tilde{G}](\tau, \varphi + 2\pi)$. -/
theorem radonTransform2D_defect_holonomy_ne (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2))
    (hg : radonTransform2D (fun x ↦ (g₁ x + g₂ x) * thetaI x) τ φ ≠ 0) :
    radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) ≠
      radonTransform2D (fun x ↦ (g₁ x + g₂ x) * thetaI x) τ φ ∧
    radonTransform2D (defectQuadrant g₁ g₂) τ (φ + 2 * Real.pi) ≠
      radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) := by
  rw [defectQuadrant_eq_combinedQuadrant]
  exact radonTransform2D_holonomy_ne (g₁ + g₂) g₂ hτ hφ hg

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, the Radon transform of
$\tilde{G} = (g_1 + g_2)\Theta_I + g_2 \Theta_{III}$ reduces to
$\mathcal{R}[(g_1 + g_2)\Theta_I](\tau, \varphi)$. -/
theorem radonTransform2D_defectQuadrant_eq (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (defectQuadrant g₁ g₂) τ φ =
      radonTransform2D (fun x ↦ (g₁ x + g₂ x) * thetaI x) τ φ := by
  rw [defectQuadrant_eq_combinedQuadrant]
  exact radonTransform2D_combinedQuadrant_eq (g₁ + g₂) g₂ hτ hφ

/-- For $\tau > 0$ and $\varphi \in [0, \pi/2]$, shifting $\varphi \mapsto \varphi + \pi$ reduces
$\mathcal{R}[\tilde{G}](\tau, \varphi + \pi)$ to the pure background projection
$\mathcal{R}[g_2 \Theta_{III}](\tau, \varphi + \pi)$. -/
theorem radonTransform2D_defectQuadrant_add_pi_eq (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {τ φ : ℝ} (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    radonTransform2D (defectQuadrant g₁ g₂) τ (φ + Real.pi) =
      radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi) := by
  rw [defectQuadrant_eq_combinedQuadrant]
  exact radonTransform2D_combinedQuadrant_add_pi_eq (g₁ + g₂) g₂ hτ hφ

private lemma thetaIII_neg_eq_thetaI_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)}
    (h0 : v.ofLp 0 ≠ 0) (h1 : v.ofLp 1 ≠ 0) :
    thetaIII (-v) = thetaI v := by
  have hiff : -v ∈ quadrantIII ↔ v ∈ quadrantI := by
    rw [mem_quadrantIII_iff, mem_quadrantI_iff, PiLp.neg_apply, PiLp.neg_apply,
      neg_lt_zero, neg_lt_zero]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha.le, hb.le⟩,
      fun ⟨ha, hb⟩ ↦ ⟨lt_of_le_of_ne ha h0.symm, lt_of_le_of_ne hb h1.symm⟩⟩
  by_cases hv : v ∈ quadrantI
  · rw [thetaI_of_mem hv, thetaIII_of_mem (hiff.mpr hv)]
  · rw [thetaI_of_notMem hv, thetaIII_of_notMem (mt hiff.mp hv)]

private lemma subsingleton_line_ofLp_zero {τ : ℝ} (hτ : τ ≠ 0) (φ : ℝ) :
    {s : ℝ | (τ • radonDir φ + s • radonPerp φ).ofLp 0 = 0}.Subsingleton := by
  intro s₁ hs₁ s₂ hs₂
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    radonDir_ofLp_zero, radonPerp_ofLp_zero, mul_neg] at hs₁ hs₂
  have hsin : Real.sin φ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero, add_zero] at hs₁
    have hcos : Real.cos φ = 0 := (mul_eq_zero.mp hs₁).resolve_left hτ
    have hsq := Real.cos_sq_add_sin_sq φ
    rw [hcos, h0] at hsq
    norm_num at hsq
  have hdiff : (s₁ - s₂) * Real.sin φ = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsin)

private lemma subsingleton_line_ofLp_one {τ : ℝ} (hτ : τ ≠ 0) (φ : ℝ) :
    {s : ℝ | (τ • radonDir φ + s • radonPerp φ).ofLp 1 = 0}.Subsingleton := by
  intro s₁ hs₁ s₂ hs₂
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    radonDir_ofLp_one, radonPerp_ofLp_one] at hs₁ hs₂
  have hcos : Real.cos φ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at hs₁
    have hsin : Real.sin φ = 0 := (mul_eq_zero.mp hs₁).resolve_left hτ
    have hsq := Real.cos_sq_add_sin_sq φ
    rw [h0, hsin] at hsq
    norm_num at hsq
  have hdiff : (s₁ - s₂) * Real.cos φ = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hcos)

/-- For an even background $g_2$ ($g_2(-x) = g_2(x)$), any nonzero radial offset $\tau \neq 0$, and
any angle $\varphi \in \mathbb{R}$, the $\pi$-shifted third-quadrant projection
$\mathcal{R}[g_2 \Theta_{III}](\tau, \varphi + \pi)$ equals the first-quadrant projection
$\mathcal{R}[g_2 \Theta_I](\tau, \varphi)$, since the $(\tau, \varphi)$ Radon line meets the
quadrant boundary $\{x_1 = 0\} \cup \{x_2 = 0\}$ in at most two points (a set of Lebesgue measure
zero). -/
theorem radonTransform2D_mul_thetaIII_add_pi_eq_mul_thetaI
    {g₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (hg₂ : ∀ x, g₂ (-x) = g₂ x)
    {τ : ℝ} (hτ : τ ≠ 0) (φ : ℝ) :
    radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi) =
      radonTransform2D (fun x ↦ g₂ x * thetaI x) τ φ := by
  rw [radonTransform2D_eq_integral, radonTransform2D_eq_integral]
  let S₀ : Set ℝ := {s : ℝ | (τ • radonDir φ + s • radonPerp φ).ofLp 0 = 0}
  let S₁ : Set ℝ := {s : ℝ | (τ • radonDir φ + s • radonPerp φ).ofLp 1 = 0}
  have hS₀ : S₀.Subsingleton := subsingleton_line_ofLp_zero hτ φ
  have hS₁ : S₁.Subsingleton := subsingleton_line_ofLp_one hτ φ
  have hvol₀ : volume S₀ = 0 := by
    rcases hS₀.eq_empty_or_singleton with h | ⟨a, h⟩
    · rw [h]; exact measure_empty
    · rw [h]; exact Real.volume_singleton
  have hvol₁ : volume S₁ = 0 := by
    rcases hS₁.eq_empty_or_singleton with h | ⟨a, h⟩
    · rw [h]; exact measure_empty
    · rw [h]; exact Real.volume_singleton
  have hae : ∀ᵐ s : ℝ ∂volume, s ∉ S₀ ∪ S₁ :=
    compl_mem_ae_iff.mpr (measure_union_null hvol₀ hvol₁)
  refine integral_congr_ae (hae.mono fun s hs ↦ ?_)
  rw [Set.mem_union, not_or] at hs
  have hneg : τ • radonDir (φ + Real.pi) + s • radonPerp (φ + Real.pi) =
      -(τ • radonDir φ + s • radonPerp φ) := by
    rw [radonDir_add_pi, radonPerp_add_pi, smul_neg, smul_neg, ← neg_add]
  dsimp only
  rw [hneg, hg₂, thetaIII_neg_eq_thetaI_of_ne_zero hs.1 hs.2]

/-- Multiplying a slice-integrable function along $(\tau, \varphi)$ by the bounded measurable
indicator `thetaI` preserves slice integrability. -/
theorem integrable_slice_mul_thetaI {g : EuclideanSpace ℝ (Fin 2) → ℂ} (τ φ : ℝ)
    (hg : Integrable (fun s : ℝ ↦ g (τ • radonDir φ + s • radonPerp φ)) volume) :
    Integrable (fun s : ℝ ↦
      g (τ • radonDir φ + s • radonPerp φ) * thetaI (τ • radonDir φ + s • radonPerp φ)) volume := by
  have hmeas : Measurable (fun s : ℝ ↦ thetaI (τ • radonDir φ + s • radonPerp φ)) :=
    measurable_thetaI.comp (Continuous.measurable (by fun_prop))
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    (.of_forall fun s ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_thetaI_le_one _)

/-- Defect extraction under localized first-quadrant slice integrability: for $\tau > 0$,
$\varphi \in [0, \pi/2]$, an even background $g_2$, and slice-integrable $g_1 \Theta_I$ and
$g_2 \Theta_I$ along $(\tau, \varphi)$, subtracting $\mathcal{R}[\tilde{G}](\tau, \varphi + \pi)$
from $\mathcal{R}[\tilde{G}](\tau, \varphi)$ isolates $\mathcal{R}[g_1 \Theta_I](\tau, \varphi)$. -/
theorem radonTransform2D_defect_extract_of_thetaI
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {τ φ : ℝ}
    (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (hg₂_even : ∀ x, g₂ (-x) = g₂ x)
    (hg₁ : Integrable (fun s : ℝ ↦
      g₁ (τ • radonDir φ + s • radonPerp φ) * thetaI (τ • radonDir φ + s • radonPerp φ)) volume)
    (hg₂ : Integrable (fun s : ℝ ↦
      g₂ (τ • radonDir φ + s • radonPerp φ) * thetaI (τ • radonDir φ + s • radonPerp φ)) volume) :
    radonTransform2D (defectQuadrant g₁ g₂) τ φ -
      radonTransform2D (defectQuadrant g₁ g₂) τ (φ + Real.pi) =
      radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ := by
  have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (g₁ x + g₂ x) * thetaI x) =
      (fun x ↦ g₁ x * thetaI x) + (fun x ↦ g₂ x * thetaI x) :=
    funext fun x ↦ add_mul (g₁ x) (g₂ x) (thetaI x)
  rw [radonTransform2D_defectQuadrant_eq g₁ g₂ hτ hφ, hsplit,
    radonTransform2D_add τ φ hg₁ hg₂,
    radonTransform2D_defectQuadrant_add_pi_eq g₁ g₂ hτ hφ,
    radonTransform2D_mul_thetaIII_add_pi_eq_mul_thetaI hg₂_even hτ.ne' φ,
    add_sub_cancel_right]

/-- Defect extraction from an even background: for $\tau > 0$, $\varphi \in [0, \pi/2]$, an even
background $g_2$ ($g_2(-x) = g_2(x)$), and slice-integrable $g_1, g_2$ along $(\tau, \varphi)$,
$\mathcal{R}[\tilde{G}](\tau, \varphi) - \mathcal{R}[\tilde{G}](\tau, \varphi + \pi) =
\mathcal{R}[g_1 \Theta_I](\tau, \varphi)$. -/
theorem radonTransform2D_defect_extract
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {τ φ : ℝ}
    (hτ : 0 < τ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) (hg₂_even : ∀ x, g₂ (-x) = g₂ x)
    (hg₁ : Integrable (fun s : ℝ ↦ g₁ (τ • radonDir φ + s • radonPerp φ)) volume)
    (hg₂ : Integrable (fun s : ℝ ↦ g₂ (τ • radonDir φ + s • radonPerp φ)) volume) :
    radonTransform2D (defectQuadrant g₁ g₂) τ φ -
      radonTransform2D (defectQuadrant g₁ g₂) τ (φ + Real.pi) =
      radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ :=
  radonTransform2D_defect_extract_of_thetaI hτ hφ hg₂_even
    (integrable_slice_mul_thetaI τ φ hg₁) (integrable_slice_mul_thetaI τ φ hg₂)

end HolonomyAndDefectExtraction

section GaussianWitnessesAndBoundaryJump

/-- Along every Radon line $(\tau, \varphi)$, the complex-valued isotropic Gaussian
$\vec{\mathbf{x}} \mapsto e^{-\|\vec{\mathbf{x}}\|^2}$ is Lebesgue integrable in the line parameter
$s \in \mathbb{R}$. -/
theorem integrable_slice_exp_neg_norm_sq (τ φ : ℝ) :
    Integrable (fun s : ℝ ↦
      (Real.exp (-‖τ • radonDir φ + s • radonPerp φ‖ ^ 2) : ℂ)) volume := by
  have heq : (fun s : ℝ ↦ (Real.exp (-‖τ • radonDir φ + s • radonPerp φ‖ ^ 2) : ℂ)) =
      fun s : ℝ ↦ ((Real.exp (-τ ^ 2) * Real.exp (-1 * s ^ 2) : ℝ) : ℂ) := by
    ext s
    have hsq : ‖τ • radonDir φ + s • radonPerp φ‖ ^ 2 = τ ^ 2 + s ^ 2 :=
      norm_radonCoordLinearEquiv_sq φ τ s
    rw [hsq, show -(τ ^ 2 + s ^ 2) = -τ ^ 2 + -1 * s ^ 2 by ring, Real.exp_add]
  rw [heq]
  exact ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (-τ ^ 2))).ofReal

/-- Exact half-line Gaussian evaluation of $\mathcal{R}[e^{-\|\cdot\|^2} \Theta_I](\tau, 0) =
\frac{\sqrt{\pi}}{2} e^{-\tau^2}$ for $\tau \ge 0$. -/
theorem radonTransform2D_exp_neg_norm_sq_mul_thetaI_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    radonTransform2D (fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ) * thetaI x) τ 0 =
      ((Real.exp (-τ ^ 2) * (Real.sqrt Real.pi / 2) : ℝ) : ℂ) := by
  rw [radonTransform2D_eq_integral]
  have hind : (fun s : ℝ ↦
      (Real.exp (-‖τ • radonDir 0 + s • radonPerp 0‖ ^ 2) : ℂ) *
        thetaI (τ • radonDir 0 + s • radonPerp 0)) =
      Set.indicator (Set.Ici (0 : ℝ))
        (fun s ↦ ((Real.exp (-τ ^ 2) * Real.exp (-1 * s ^ 2) : ℝ) : ℂ)) := by
    ext s
    have hmem : τ • radonDir 0 + s • radonPerp 0 ∈ quadrantI ↔ 0 ≤ s := by
      simp [Real.cos_zero, Real.sin_zero, hτ]
    have hsq : ‖τ • radonDir 0 + s • radonPerp 0‖ ^ 2 = τ ^ 2 + s ^ 2 :=
      norm_radonCoordLinearEquiv_sq 0 τ s
    by_cases hs : 0 ≤ s
    · rw [thetaI_of_mem (hmem.mpr hs), mul_one,
        Set.indicator_of_mem (Set.mem_Ici.mpr hs), hsq,
        show -(τ ^ 2 + s ^ 2) = -τ ^ 2 + -1 * s ^ 2 by ring, Real.exp_add]
    · rw [thetaI_of_notMem (mt hmem.mp hs), mul_zero,
        Set.indicator_of_notMem (mt Set.mem_Ici.mp hs)]
  have hreal : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-τ ^ 2) * Real.exp (-1 * s ^ 2) =
      Real.exp (-τ ^ 2) * (Real.sqrt Real.pi / 2) := by
    rw [integral_const_mul, integral_gaussian_Ioi 1, div_one]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, ← hreal]
  exact integral_ofReal (𝕜 := ℂ)

/-- Exact half-line Gaussian evaluation of $\mathcal{R}[e^{-\|\cdot\|^2} \Theta_{III}](\tau, 0) =
\frac{\sqrt{\pi}}{2} e^{-\tau^2}$ for $\tau < 0$. -/
theorem radonTransform2D_exp_neg_norm_sq_mul_thetaIII_zero {τ : ℝ} (hτ : τ < 0) :
    radonTransform2D (fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ) * thetaIII x) τ 0 =
      ((Real.exp (-τ ^ 2) * (Real.sqrt Real.pi / 2) : ℝ) : ℂ) := by
  have hpos : 0 < -τ := neg_pos.mpr hτ
  have heven : ∀ x : EuclideanSpace ℝ (Fin 2),
      (Real.exp (-‖-x‖ ^ 2) : ℂ) = (Real.exp (-‖x‖ ^ 2) : ℂ) := fun x ↦ by simp
  calc
    radonTransform2D (fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ) * thetaIII x) τ 0 =
        radonTransform2D (fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ) * thetaIII x) (-τ) (0 + Real.pi) := by
      rw [radonTransform2D_add_pi, neg_neg]
    _ = radonTransform2D (fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ) * thetaI x) (-τ) 0 :=
      radonTransform2D_mul_thetaIII_add_pi_eq_mul_thetaI heven hpos.ne' 0
    _ = ((Real.exp (-(-τ) ^ 2) * (Real.sqrt Real.pi / 2) : ℝ) : ℂ) :=
      radonTransform2D_exp_neg_norm_sq_mul_thetaI_zero hpos.le
    _ = ((Real.exp (-τ ^ 2) * (Real.sqrt Real.pi / 2) : ℝ) : ℂ) := by
      rw [neg_sq]

/-- Concrete isotropic Gaussian witness $g_1(\vec{\mathbf{x}}) = g_2(\vec{\mathbf{x}}) =
e^{-\|\vec{\mathbf{x}}\|^2}$ at $\tau = 1$ and $\varphi = 0$, jointly inhabiting positivity, angle
range, parity, slice integrability, nonvanishing first-quadrant projections, and both quadrant
holonomy non-equalities for `combinedQuadrant` and `defectQuadrant`. -/
theorem exists_quadrant_holonomy_witness :
    ∃ (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ),
      0 < τ ∧ φ ∈ Set.Icc 0 (Real.pi / 2) ∧
      (∀ x, g₂ (-x) = g₂ x) ∧
      Integrable (fun s : ℝ ↦ g₁ (τ • radonDir φ + s • radonPerp φ)) volume ∧
      Integrable (fun s : ℝ ↦ g₂ (τ • radonDir φ + s • radonPerp φ)) volume ∧
      radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ ≠ 0 ∧
      radonTransform2D (fun x ↦ (g₁ x + g₂ x) * thetaI x) τ φ ≠ 0 ∧
      radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) ≠
        radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ ∧
      radonTransform2D (combinedQuadrant g₁ g₂) τ (φ + 2 * Real.pi) ≠
        radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) ∧
      radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) ≠
        radonTransform2D (fun x ↦ (g₁ x + g₂ x) * thetaI x) τ φ ∧
      radonTransform2D (defectQuadrant g₁ g₂) τ (φ + 2 * Real.pi) ≠
        radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ (φ + Real.pi + Real.pi) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)
  have hτ : (0 : ℝ) < 1 := zero_lt_one
  have hφ : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hg_val : radonTransform2D (fun x ↦ g x * thetaI x) 1 0 =
      ((Real.exp (-(1 : ℝ) ^ 2) * (Real.sqrt Real.pi / 2) : ℝ) : ℂ) :=
    radonTransform2D_exp_neg_norm_sq_mul_thetaI_zero zero_le_one
  have hg_ne : radonTransform2D (fun x ↦ g x * thetaI x) 1 0 ≠ 0 := by
    rw [hg_val, Complex.ofReal_ne_zero]
    exact ne_of_gt (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos))
  have hg2_eq : (fun x ↦ (g x + g x) * thetaI x) = (2 : ℂ) • (fun x ↦ g x * thetaI x) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hg2_ne : radonTransform2D (fun x ↦ (g x + g x) * thetaI x) 1 0 ≠ 0 := by
    rw [hg2_eq, radonTransform2D_smul]
    exact mul_ne_zero two_ne_zero hg_ne
  obtain ⟨hhol1, hhol2⟩ := radonTransform2D_holonomy_ne g g hτ hφ hg_ne
  obtain ⟨hdhol1, hdhol2⟩ := radonTransform2D_defect_holonomy_ne g g hτ hφ hg2_ne
  exact ⟨g, g, 1, 0, hτ, hφ, fun x ↦ by simp [g],
    integrable_slice_exp_neg_norm_sq 1 0, integrable_slice_exp_neg_norm_sq 1 0,
    hg_ne, hg2_ne, hhol1, hhol2, hdhol1, hdhol2⟩

/-- Existence of a one-sided radial jump discontinuity at $\tau = 0$: taking
$g_1(\vec{\mathbf{x}}) = 2 e^{-\|\vec{\mathbf{x}}\|^2}$ and
$g_2(\vec{\mathbf{x}}) = e^{-\|\vec{\mathbf{x}}\|^2}$ at $\varphi = 0 \in [0, \pi/2]$ produces
distinct one-sided limits $L_+ = \sqrt{\pi}$ as $\tau \to 0^+$ and $L_- = \sqrt{\pi}/2$ as
$\tau \to 0^-$ for $\mathcal{R}[G](\tau, \varphi)$ as well as for the quadrant branches
$\mathcal{R}[g_1 \Theta_I](\tau, \varphi)$ and $\mathcal{R}[g_2 \Theta_{III}](\tau, \varphi)$. -/
theorem exists_radonTransform2D_boundary_jump :
    ∃ (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ) (φ : ℝ) (L_plus L_minus : ℂ),
      φ ∈ Set.Icc 0 (Real.pi / 2) ∧
      L_plus ≠ L_minus ∧
      Tendsto (fun τ : ℝ ↦ radonTransform2D (combinedQuadrant g₁ g₂) τ φ)
        (𝓝[>] 0) (𝓝 L_plus) ∧
      Tendsto (fun τ : ℝ ↦ radonTransform2D (combinedQuadrant g₁ g₂) τ φ)
        (𝓝[<] 0) (𝓝 L_minus) ∧
      Tendsto (fun τ : ℝ ↦ radonTransform2D (fun x ↦ g₁ x * thetaI x) τ φ)
        (𝓝[>] 0) (𝓝 L_plus) ∧
      Tendsto (fun τ : ℝ ↦ radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ φ)
        (𝓝[<] 0) (𝓝 L_minus) := by
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (2 : ℂ) * g₂ x
  let L_plus : ℂ := (Real.sqrt Real.pi : ℂ)
  let L_minus : ℂ := ((Real.sqrt Real.pi / 2 : ℝ) : ℂ)
  have hφ : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hne : L_plus ≠ L_minus := by
    intro h
    have hre : Real.sqrt Real.pi = Real.sqrt Real.pi / 2 := Complex.ofReal_inj.mp h
    linarith [Real.sqrt_pos.mpr Real.pi_pos]
  let h_plus : ℝ → ℂ := fun τ ↦ ((Real.exp (-τ ^ 2) * Real.sqrt Real.pi : ℝ) : ℂ)
  let h_minus : ℝ → ℂ := fun τ ↦ ((Real.exp (-τ ^ 2) * (Real.sqrt Real.pi / 2) : ℝ) : ℂ)
  have hcont_plus : Continuous h_plus := by fun_prop
  have hcont_minus : Continuous h_minus := by fun_prop
  have ht_plus_base : Tendsto h_plus (𝓝[>] 0) (𝓝 L_plus) := by
    have h0 : h_plus 0 = L_plus := by simp [h_plus, L_plus]
    rw [← h0]
    exact hcont_plus.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht_minus_base : Tendsto h_minus (𝓝[<] 0) (𝓝 L_minus) := by
    have h0 : h_minus 0 = L_minus := by simp [h_minus, L_minus]
    rw [← h0]
    exact hcont_minus.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg₁_smul : (fun x ↦ g₁ x * thetaI x) = (2 : ℂ) • (fun x ↦ g₂ x * thetaI x) := by
    ext x
    simp only [g₁, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have heq_g₁ : h_plus =ᶠ[𝓝[>] (0 : ℝ)]
      fun τ ↦ radonTransform2D (fun x ↦ g₁ x * thetaI x) τ 0 := by
    refine eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_
    rw [Set.mem_Ioi] at hτ
    rw [hg₁_smul, radonTransform2D_smul,
      radonTransform2D_exp_neg_norm_sq_mul_thetaI_zero hτ.le]
    simp only [h_plus]
    push_cast
    ring
  have ht_g₁ : Tendsto (fun τ : ℝ ↦ radonTransform2D (fun x ↦ g₁ x * thetaI x) τ 0)
      (𝓝[>] 0) (𝓝 L_plus) :=
    ht_plus_base.congr' heq_g₁
  have ht_comb_plus : Tendsto (fun τ : ℝ ↦ radonTransform2D (combinedQuadrant g₁ g₂) τ 0)
      (𝓝[>] 0) (𝓝 L_plus) := by
    refine ht_g₁.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_)
    exact (radonTransform2D_combinedQuadrant_eq g₁ g₂ hτ hφ).symm
  have heq_g₂ : h_minus =ᶠ[𝓝[<] (0 : ℝ)]
      fun τ ↦ radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ 0 := by
    refine eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_
    exact (radonTransform2D_exp_neg_norm_sq_mul_thetaIII_zero hτ).symm
  have ht_g₂ : Tendsto (fun τ : ℝ ↦ radonTransform2D (fun x ↦ g₂ x * thetaIII x) τ 0)
      (𝓝[<] 0) (𝓝 L_minus) :=
    ht_minus_base.congr' heq_g₂
  have ht_comb_minus : Tendsto (fun τ : ℝ ↦ radonTransform2D (combinedQuadrant g₁ g₂) τ 0)
      (𝓝[<] 0) (𝓝 L_minus) := by
    refine ht_g₂.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_)
    exact (radonTransform2D_combinedQuadrant_of_neg g₁ g₂ hτ hφ).symm
  exact ⟨g₁, g₂, 0, L_plus, L_minus, hφ, hne, ht_comb_plus, ht_comb_minus, ht_g₁, ht_g₂⟩

end GaussianWitnessesAndBoundaryJump

end Papers.arxiv_2506_18911
