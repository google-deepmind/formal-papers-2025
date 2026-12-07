module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09471.MinimalImmersion
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2509_09471.MinimalSchwarzPick
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Boundary Schwarz Lemma and Rigidity for Conformal Minimal Disks

This file formalizes Theorem `th:minimal-main` (`main.tex:150-170`, proof `main.tex:742-893`) and
Corollary `cor:centered-minimal-intro` (`main.tex:174-180`, proof `main.tex:895-897`) of
David Kalaj, *Boundary Schwarz lemmas for holomorphic and conformal minimal disks*
(`arXiv:2509.09471v4`).

## Main declarations

- `IsConformalMinimalImmersion.tendsto_fderiv_radial`,
  `IsConformalMinimalImmersion.norm_fderiv_boundary_apply`: radial interior convergence
  `fderiv ℝ F (r * ζ) → dFζ` as `r → 1⁻`, yielding boundary conformality `‖dFζ v‖ = ‖dFζ‖ * ‖v‖`.
- `minimal_boundary_schwarz`: Theorem `th:minimal-main` inequality
  `(1 - ‖F 0‖) / (1 + ‖F 0‖) ≤ ‖dFζ‖`.
- `minimal_boundary_schwarz_equality`: Theorem `th:minimal-main` equality rigidity — `F` maps `𝔻`
  bijectively onto `L ∩ B^n` for a two-dimensional linear subspace `L`, with radial alignment
  `F ζ = ‖F 0‖⁻¹ • F 0` when `F 0 ≠ 0`.
- `minimalExtremal`, `minimal_boundary_schwarz_converse`,
  `minimal_boundary_schwarz_converse_of_subspace`: converse showing disk automorphisms
  `z ↦ (z + a) / (1 + a * z)` (`0 ≤ a < 1`) attain equality after identifying `L` with `ℂ`.
- `centered_minimal_boundary_ge_one`, `centered_minimal_boundary_eq_one_iff`:
  Corollary `cor:centered-minimal-intro`.
- `witness_minimal_main_dim_three`: explicit non-degenerate extremal minimal disk in `ℝ³`.
-/

public section

namespace Papers.arxiv_2509_09471

open Complex Filter Metric Set InnerProductSpace Topology
open scoped RealInnerProductSpace ComplexConjugate

/-! ### Private Helpers -/

private lemma harmonicAt_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z) (e : E) : HarmonicAt (fun u ↦ f u • e) z := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e
  rw [show (fun u ↦ f u • e) = L ∘ f from funext fun u ↦ by simp [L]]
  exact hf.comp_CLM L

private lemma harmonicOnNhd_affine_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (b : ℂ) (c : E) (s : Set ℂ) :
    HarmonicOnNhd (fun z : ℂ ↦ c + L (z - b)) s := by
  intro x _
  have heq : (fun z : ℂ ↦ c + L (z - b)) = fun z ↦ (z.re • L 1 + z.im • L I) + (c - L b) := by
    funext z
    have hz : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [map_sub, hz, map_add, map_smul, map_smul]
    abel
  rw [heq]
  exact ((harmonicAt_smul_const analyticAt_id.harmonicAt_re (L 1)).add
    (harmonicAt_smul_const analyticAt_id.harmonicAt_im (L I))).add (harmonicAt_const _)

private lemma real_mem_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht1

private lemma one_sub_norm_sq_pos {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : x ∈ ball (0 : E) 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith only [mem_ball_zero_iff.mp hx, norm_nonneg x]

private lemma harmonicOnNhd_isometry_comp_analytic {n : ℕ}
    (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {φ : ℂ → ℂ} {s : Set ℂ}
    (hφ : AnalyticOnNhd ℂ φ s) : HarmonicOnNhd (fun z ↦ ι (φ z)) s := by
  intro z hz
  have h1 := harmonicAt_smul_const (hφ z hz).harmonicAt_re (ι 1)
  have h2 := harmonicAt_smul_const (hφ z hz).harmonicAt_im (ι I)
  have heq : (fun w ↦ ι (φ w)) = fun w ↦ (φ w).re • ι 1 + (φ w).im • ι I := by
    funext w
    conv_lhs => rw [show φ w = (φ w).re • (1 : ℂ) + (φ w).im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [heq]
  exact h1.add h2

/-! ### Radial Convergence of Derivatives and Boundary Conformality -/

namespace IsConformalMinimalImmersion

/-- If a conformal minimal immersion `F` on `ball 0 1` has Fréchet derivative `dFζ` within
`ball 0 1` at `ζ ∈ sphere 0 1`, then `fderiv ℝ F ((r : ℂ) * ζ) → dFζ` as `r → 1⁻`. -/
theorem tendsto_fderiv_radial {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)} (hd : HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ) :
    Tendsto (fun r : ℝ ↦ fderiv ℝ F ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 dFζ) := by
  have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  let H : ℂ → EuclideanSpace ℝ (Fin n) := fun z ↦ F z - (F ζ + dFζ (z - ζ))
  have hH_harm : HarmonicOnNhd H (ball (0 : ℂ) 1) :=
    hF.harmonicOnNhd.sub (harmonicOnNhd_affine_clm dFζ ζ (F ζ) (ball (0 : ℂ) 1))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' := ε / 49
  have hε' : 0 < ε' := by positivity
  have hlim := (hasFDerivWithinAt_iff_tendsto.mp hd).eventually (Metric.ball_mem_nhds 0 hε')
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
  obtain ⟨δ, hδ, hδ_bd⟩ := hlim
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min (1 / 2) (δ / 2), lt_min (by norm_num) (by linarith only [hδ]), fun r hr hlt ↦ ?_⟩
  have hr1 : r < 1 := hlt
  have hr0 : 0 < r := by
    have h1 := (Real.dist_eq r 1 ▸ hr : |r - 1| < min (1 / 2) (δ / 2))
    rw [abs_of_neg (sub_neg.mpr hr1)] at h1
    linarith only [h1, min_le_left (1 / 2) (δ / 2)]
  have h1mr_δ : 1 - r < δ / 2 := by
    have h1 := (Real.dist_eq r 1 ▸ hr : |r - 1| < min (1 / 2) (δ / 2))
    rw [abs_of_neg (sub_neg.mpr hr1), neg_sub] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  let z₀ : ℂ := (r : ℂ) * ζ
  let ρ : ℝ := (1 - r) / 4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hr1]
  have hball_sub : ball z₀ (2 * ρ) ⊆ ball (0 : ℂ) 1 := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    have hdist : ‖y - z₀‖ < (1 - r) / 2 := by
      simpa [dist_eq_norm, ρ, show 2 * ((1 - r) / 4) = (1 - r) / 2 by ring] using hy
    have hz₀ : ‖z₀‖ = r := by
      simp [z₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hζ1]
    calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < (1 - r) / 2 + r := by linarith only [hdist, hz₀]
      _ < 1 := by linarith only [hr1]
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := hball_sub (mem_ball_self (by positivity))
  have hHy_bd : ∀ y ∈ ball z₀ (2 * ρ), ‖H y‖ ≤ (6 * ε') * ρ := fun y hy ↦ by
    have hy_ball : y ∈ ball (0 : ℂ) 1 := hball_sub hy
    have hyz₀ : ‖y - z₀‖ < (1 - r) / 2 := by
      simpa [dist_eq_norm, ρ, show 2 * ((1 - r) / 4) = (1 - r) / 2 by ring] using hy
    have hz₀ζ : ‖z₀ - ζ‖ = 1 - r := by
      rw [show z₀ - ζ = -(((1 - r : ℝ) : ℂ) * ζ) by dsimp [z₀]; push_cast; ring, norm_neg,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1.le),
        hζ1, mul_one]
    have hyζ : ‖y - ζ‖ < (3 / 2) * (1 - r) := by
      calc ‖y - ζ‖ = ‖(y - z₀) + (z₀ - ζ)‖ := by ring_nf
        _ ≤ ‖y - z₀‖ + ‖z₀ - ζ‖ := norm_add_le _ _
        _ < (1 - r) / 2 + (1 - r) := by linarith only [hyz₀, hz₀ζ]
        _ = (3 / 2) * (1 - r) := by ring
    have hy_dist : dist y ζ < δ := by rw [dist_eq_norm]; linarith only [hyζ, h1mr_δ, hδ]
    have hbd := hδ_bd hy_dist hy_ball
    simp only [dist_zero_right, norm_mul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at hbd
    rw [inv_mul_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro h; rw [h, mem_ball_zero_iff, hζ1] at hy_ball; exact hy_ball.ne rfl)))] at hbd
    calc ‖H y‖ = ‖F y - F ζ - dFζ (y - ζ)‖ := by dsimp [H]; rw [sub_sub]
      _ ≤ ε' * ‖y - ζ‖ := hbd.le.trans_eq (mul_comm _ _)
      _ ≤ ε' * ((3 / 2) * (1 - r)) := mul_le_mul_of_nonneg_left hyζ.le hε'.le
      _ = (6 * ε') * ρ := by dsimp [ρ]; ring
  have hgrad := (hH_harm.mono hball_sub).norm_fderiv_le_of_norm_le hHy_bd hρ
  have hH_fd : fderiv ℝ H z₀ = fderiv ℝ F z₀ - dFζ := by
    have hdF : HasFDerivAt F (fderiv ℝ F z₀) z₀ := (hF.differentiableAt hz₀_mem).hasFDerivAt
    have hd1 : HasFDerivAt (fun z : ℂ ↦ dFζ (z - ζ)) dFζ z₀ := by
      have h := dFζ.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub (hasFDerivAt_const ζ z₀))
      rw [sub_zero, ContinuousLinearMap.comp_id] at h
      exact h
    have hdA : HasFDerivAt (fun z : ℂ ↦ F ζ + dFζ (z - ζ)) dFζ z₀ := by
      simpa using (hasFDerivAt_const (F ζ) z₀).fun_add hd1
    exact (hdF.sub hdA).fderiv
  rw [Complex.finrank_real_complex] at hgrad
  rw [dist_eq_norm, ← hH_fd]
  refine hgrad.trans_lt ?_
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show (2 : ℝ) ^ 2 * 2 / ρ * (6 * ε' * ρ) = 48 * ε' by field_simp [hρ.ne']; ring]
  dsimp [ε']; linarith only [hε]

/-- Boundary conformality: if a conformal minimal immersion `F` has Fréchet derivative `dFζ` within
`ball 0 1` at `ζ ∈ sphere 0 1`, then `‖dFζ v‖ = ‖dFζ‖ * ‖v‖` for all tangent vectors `v : ℂ`. -/
theorem norm_fderiv_boundary_apply {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)} (hd : HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ)
    (v : ℂ) : ‖dFζ v‖ = ‖dFζ‖ * ‖v‖ := by
  have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  have htend := hF.tendsto_fderiv_radial hζ hd
  have hLHS : Tendsto (fun r : ℝ ↦ ‖fderiv ℝ F ((r : ℂ) * ζ) v‖) (𝓝[<] 1) (𝓝 ‖dFζ v‖) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).continuous.tendsto dFζ
      |>.comp htend).norm
  have hRHS : Tendsto (fun r : ℝ ↦ ‖fderiv ℝ F ((r : ℂ) * ζ)‖ * ‖v‖) (𝓝[<] 1) (𝓝 (‖dFζ‖ * ‖v‖)) :=
    (htend.norm).mul_const ‖v‖
  have hEq : (fun r : ℝ ↦ ‖fderiv ℝ F ((r : ℂ) * ζ) v‖) =ᶠ[𝓝[<] 1]
      (fun r : ℝ ↦ ‖fderiv ℝ F ((r : ℂ) * ζ)‖ * ‖v‖) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hr_mem : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hζ1,
        mul_one]
      exact hr1
    exact hF.norm_fderiv_apply hr_mem v
  exact tendsto_nhds_unique (hLHS.congr' hEq) hRHS

end IsConformalMinimalImmersion

/-! ### Theorem `th:minimal-main`: Boundary Schwarz Lemma and Rigidity -/

private lemma rotation_comp_data {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hd : HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ) :
    let F_rot : ℂ → EuclideanSpace ℝ (Fin n) := F ∘ fun z : ℂ ↦ ζ * z
    let dF₁ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      dFζ.comp ((ζ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
    IsConformalMinimalImmersion F_rot ∧ MapsTo F_rot (ball (0 : ℂ) 1) (ball 0 1) ∧
      HasFDerivWithinAt F_rot dF₁ (ball (0 : ℂ) 1) 1 ∧ ‖dF₁‖ = ‖dFζ‖ ∧
      F_rot 0 = F 0 ∧ F_rot 1 = F ζ := by
  have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  intro F_rot dF₁
  have hF_rot : IsConformalMinimalImmersion F_rot := hF.comp_rotation hζ1
  have hmaps_rot : MapsTo F_rot (ball (0 : ℂ) 1) (ball 0 1) :=
    fun z hz ↦ hmaps (by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz)
  have hrot_d : HasFDerivWithinAt (fun z : ℂ ↦ ζ * z)
      ((ζ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (ball (0 : ℂ) 1) 1 :=
    (((hasFDerivAt_id (1 : ℂ)).const_smul ζ).restrictScalars ℝ).hasFDerivWithinAt
  have hd_rot : HasFDerivWithinAt F_rot dF₁ (ball (0 : ℂ) 1) 1 :=
    HasFDerivWithinAt.comp 1 (by simpa only [mul_one] using hd) hrot_d
      (fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz)
  have hnorm_eq : ‖dF₁‖ = ‖dFζ‖ := by
    have h1 := hF_rot.norm_fderiv_boundary_apply (mem_sphere_zero_iff_norm.mpr norm_one) hd_rot 1
    have h2 := hF.norm_fderiv_boundary_apply hζ hd ζ
    rw [norm_one, mul_one] at h1
    rw [hζ1, mul_one] at h2
    rw [← h1, ← h2]; simp [dF₁]
  exact ⟨hF_rot, hmaps_rot, hd_rot, hnorm_eq, by simp [F_rot], by simp [F_rot]⟩

private lemma tendsto_radial_quotient_of_hasFDerivWithinAt {n : ℕ}
    {F : ℂ → EuclideanSpace ℝ (Fin n)} {dF₁ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hd : HasFDerivWithinAt F dF₁ (ball (0 : ℂ) 1) 1) :
    Tendsto (fun r : ℝ ↦ (1 - r : ℝ)⁻¹ • (F 1 - F (r : ℂ))) (𝓝[<] 1) (𝓝 (dF₁ 1)) := by
  have hlim := hasFDerivWithinAt_iff_tendsto.mp hd
  have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[ball (0 : ℂ) 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
         exact real_mem_ball hr0.le hr1⟩
  have h0 := hlim.comp hrad
  rw [Metric.tendsto_nhds] at h0 ⊢
  intro ε hε
  filter_upwards [h0 ε hε, Ioo_mem_nhdsLT zero_lt_one] with r hr ⟨_, hr1⟩
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : ((r : ℂ) - 1) = -((1 - r : ℝ) • (1 : ℂ)) := by apply Complex.ext <;> simp
  have hnorm : ‖(r : ℂ) - 1‖ = 1 - r := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos h1mr, norm_one, mul_one]
  dsimp only [Function.comp_apply] at hr
  rw [dist_zero_right, hnorm, Real.norm_of_nonneg (by positivity)] at hr
  rw [dist_eq_norm, show (1 - r : ℝ)⁻¹ • (F 1 - F (r : ℂ)) - dF₁ 1 =
      -((1 - r : ℝ)⁻¹ • (F (r : ℂ) - F 1 - dF₁ ((r : ℂ) - 1))) by
    rw [hdiff, map_neg, map_smul, sub_neg_eq_add, smul_add, smul_sub,
      smul_smul, inv_mul_cancel₀ h1mr.ne', one_smul, smul_sub]; abel, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h1mr.le)]
  exact hr

/-- **Theorem `th:minimal-main` (inequality `eq:minimal-main-bound`, `main.tex:150-156`)**:
let `F : 𝔻 → B^n` be a conformal minimal immersion with boundary value `F ζ ∈ 𝕊^{n-1}` at some
`ζ ∈ 𝕋`, extending differentiably to `ζ` (`HasFDerivWithinAt F dFζ (ball 0 1) ζ`). Then
`(1 - ‖F 0‖) / (1 + ‖F 0‖) ≤ ‖dFζ‖`. -/
theorem minimal_boundary_schwarz {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)} {ζ : ℂ}
    {dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hFζ : F ζ ∈ sphere 0 1)
    (hd : HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ) :
    (1 - ‖F 0‖) / (1 + ‖F 0‖) ≤ ‖dFζ‖ := by
  obtain ⟨hF_rot, hmaps_rot, hd_rot, hnorm_eq, hF0_rot, hF1_rot⟩ :=
    rotation_comp_data hF hmaps hζ hd
  set F₁ : ℂ → EuclideanSpace ℝ (Fin n) := F ∘ fun z : ℂ ↦ ζ * z
  set dF₁ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    dFζ.comp ((ζ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have hq : ‖F₁ 1‖ = 1 := by rw [hF1_rot]; simpa [mem_sphere_zero_iff_norm] using hFζ
  have ha0 : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hRHS : Tendsto (fun r : ℝ ↦ (1 - ‖F 0‖) / (1 + ‖F 0‖ * r)) (𝓝[<] 1)
      (𝓝 ((1 - ‖F 0‖) / (1 + ‖F 0‖))) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (1 - ‖F 0‖) / (1 + ‖F 0‖ * r)) 1 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by linarith only [ha0])
    simpa only [mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hLHS : Tendsto (fun r : ℝ ↦ ‖(1 - r : ℝ)⁻¹ • (F₁ 1 - F₁ (r : ℂ))‖) (𝓝[<] 1)
      (𝓝 ‖dF₁ 1‖) := (tendsto_radial_quotient_of_hasFDerivWithinAt hd_rot).norm
  have hle : (fun r : ℝ ↦ (1 - ‖F 0‖) / (1 + ‖F 0‖ * r)) ≤ᶠ[𝓝[<] 1]
      (fun r : ℝ ↦ ‖(1 - r : ℝ)⁻¹ • (F₁ 1 - F₁ (r : ℂ))‖) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := real_mem_ball hr0.le hr1
    have hgrowth := conformalMinimal_norm_le hF_rot hmaps_rot hr_mem
    rw [hF0_rot, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hgrowth
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hden : 0 < 1 + r * ‖F 0‖ := by positivity
    have hrev : 1 - ‖F₁ (r : ℂ)‖ ≤ ‖F₁ 1 - F₁ (r : ℂ)‖ := by
      have htri := norm_sub_norm_le (F₁ 1) (F₁ (r : ℂ))
      linarith only [htri, hq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1mr), inv_mul_eq_div]
    calc (1 - ‖F 0‖) / (1 + ‖F 0‖ * r) = (1 - (r + ‖F 0‖) / (1 + r * ‖F 0‖)) / (1 - r) := by
          field_simp [h1mr.ne', hden.ne']; ring
      _ ≤ (1 - ‖F₁ (r : ℂ)‖) / (1 - r) := by gcongr
      _ ≤ ‖F₁ 1 - F₁ (r : ℂ)‖ / (1 - r) := by gcongr
  have hnorm1 : ‖dF₁ 1‖ = ‖dFζ‖ := by
    have h := hF_rot.norm_fderiv_boundary_apply (mem_sphere_zero_iff_norm.mpr norm_one) hd_rot 1
    rw [norm_one, mul_one] at h; rw [h, hnorm_eq]
  rw [← hnorm1]
  exact le_of_tendsto_of_tendsto hRHS hLHS hle

/-- **Theorem `th:minimal-main` (rigidity on equality, `main.tex:157-164`)**: if equality
`‖dFζ‖ = (1 - ‖F 0‖) / (1 + ‖F 0‖)` holds, then there exists a two-dimensional linear subspace
`L ⊂ ℝⁿ` such that `F` maps `𝔻` bijectively onto `L ∩ B^n`, and if `F 0 ≠ 0`, then
`F ζ = ‖F 0‖⁻¹ • F 0`. -/
theorem minimal_boundary_schwarz_equality {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)} {ζ : ℂ}
    {dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hFζ : F ζ ∈ sphere 0 1)
    (hd : HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ)
    (heq : ‖dFζ‖ = (1 - ‖F 0‖) / (1 + ‖F 0‖)) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = 2 ∧ BijOn F (ball (0 : ℂ) 1) ((L : Set _) ∩ ball 0 1) ∧
      (F 0 ≠ 0 → F ζ = (‖F 0‖⁻¹ : ℝ) • F 0) := by
  have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  obtain ⟨hF_rot, hmaps_rot, hd_rot, hnorm_eq, hF0_rot, hF1_rot⟩ :=
    rotation_comp_data hF hmaps hζ hd
  set F₁ : ℂ → EuclideanSpace ℝ (Fin n) := F ∘ fun z : ℂ ↦ ζ * z
  set dF₁ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    dFζ.comp ((ζ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  set p := F 0; set q := F ζ; set a := ‖p‖; set c := (1 - a) / (1 + a)
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := mem_ball_zero_iff.mp (hmaps (by simp))
  have hc_pos : 0 < c := div_pos (sub_pos.mpr ha1) (by linarith only [ha0])
  have hq_norm : ‖q‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hFζ
  have h1pq : 0 < 1 - ⟪p, q⟫_ℝ := by
    have hcs := real_inner_le_norm p q
    rw [hq_norm, mul_one] at hcs
    linarith only [hcs, ha1]
  have hdF₁_norm : ‖dF₁ 1‖ = c := by
    have h := hF_rot.norm_fderiv_boundary_apply (mem_sphere_zero_iff_norm.mpr norm_one) hd_rot 1
    rw [norm_one, mul_one] at h
    rw [h, hnorm_eq, heq]
  have hquot := tendsto_radial_quotient_of_hasFDerivWithinAt hd_rot
  have hF₁_q : Tendsto (fun r : ℝ ↦ F₁ (r : ℂ)) (𝓝[<] 1) (𝓝 q) := by
    have hsub0 : Tendsto (fun r : ℝ ↦ (1 - r : ℝ) • ((1 - r : ℝ)⁻¹ • (F₁ 1 - F₁ (r : ℂ))))
        (𝓝[<] 1) (𝓝 ((0 : ℝ) • dF₁ 1)) := by
      simpa only [sub_self, id_eq] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).smul
          hquot
    rw [zero_smul] at hsub0
    have hsub1 : (fun r : ℝ ↦ F₁ 1 - F₁ (r : ℂ)) =ᶠ[𝓝[<] 1]
        fun r : ℝ ↦ (1 - r : ℝ) • ((1 - r : ℝ)⁻¹ • (F₁ 1 - F₁ (r : ℂ))) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
      rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hr1).ne', one_smul]
    have hlim : Tendsto (fun r : ℝ ↦ F₁ 1 - (F₁ 1 - F₁ (r : ℂ))) (𝓝[<] 1) (𝓝 (q - 0)) := by
      rw [← hF1_rot]
      exact tendsto_const_nhds.sub (hsub0.congr' hsub1.symm)
    simpa only [sub_sub_cancel, sub_zero] using hlim
  have hrho_asymp : Tendsto (fun r : ℝ ↦ (1 - ‖F₁ (r : ℂ)‖) / (1 - r)) (𝓝[<] 1) (𝓝 c) := by
    have hL : Tendsto (fun r : ℝ ↦ (1 - a) / (1 + a * r)) (𝓝[<] 1) (𝓝 c) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ (1 - a) / (1 + a * r)) 1 :=
        continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by linarith only [ha0])
      simpa only [c, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hU : Tendsto (fun r : ℝ ↦ ‖(1 - r : ℝ)⁻¹ • (F₁ 1 - F₁ (r : ℂ))‖) (𝓝[<] 1) (𝓝 c) := by
      rw [← hdF₁_norm]; exact hquot.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hgrowth := conformalMinimal_norm_le hF_rot hmaps_rot (real_mem_ball hr0.le hr1)
      rw [hF0_rot, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hgrowth
      have h1mr : 0 < 1 - r := sub_pos.mpr hr1
      have hden : 0 < 1 + r * a := by positivity
      calc (1 - a) / (1 + a * r) = (1 - (r + a) / (1 + r * a)) / (1 - r) := by
            field_simp [h1mr.ne', hden.ne']; ring
        _ ≤ (1 - ‖F₁ (r : ℂ)‖) / (1 - r) := by gcongr
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
      have h1mr : 0 < 1 - r := sub_pos.mpr hr1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1mr), inv_mul_eq_div]
      have htri := norm_sub_norm_le (F₁ 1) (F₁ (r : ℂ))
      have hF1_norm : ‖F₁ 1‖ = 1 := by rw [hF1_rot, hq_norm]
      rw [hF1_norm] at htri
      exact div_le_div_of_nonneg_right (by linarith only [htri]) h1mr.le
  let D_p : ℝ → ℝ := fun r ↦ Real.artanh r
  let X : ℝ → ℝ := fun r ↦
    (1 - ⟪p, F₁ (r : ℂ)⟫_ℝ) / Real.sqrt ((1 - a ^ 2) * (1 - ‖F₁ (r : ℂ)‖ ^ 2))
  let D_ck : ℝ → ℝ := fun r ↦ Real.arcosh (X r)
  have hp_mem : p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by simpa [p] using hmaps (by simp)
  have hD_ck_eq : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      D_ck r = cayleyKleinDist hp_mem (hmaps_rot (real_mem_ball hr0 hr1)) := fun hr0 hr1 ↦ by
    exact (cayleyKleinDist_eq_arcosh hp_mem (hmaps_rot (real_mem_ball hr0 hr1))).symm
  have hD_p_eq : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      D_p r = TauCeti.hyperbolicDist 0 (r : ℂ) := fun hr0 hr1 ↦ by
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr0]
  have hdefect_lim : Tendsto (fun r : ℝ ↦ D_p r - D_ck r) (𝓝[<] 1)
      (𝓝 (Real.log ((1 - a) / (1 - ⟪p, q⟫_ℝ)))) := by
    have hsqrt_X : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r) * X r) (𝓝[<] 1)
        (𝓝 ((1 - ⟪p, q⟫_ℝ) / (Real.sqrt 2 * (1 - a)))) := by
      have hnum : Tendsto (fun r : ℝ ↦ 1 - ⟪p, F₁ (r : ℂ)⟫_ℝ) (𝓝[<] 1) (𝓝 (1 - ⟪p, q⟫_ℝ)) :=
        tendsto_const_nhds.sub ((innerSL ℝ p).continuous.tendsto q |>.comp hF₁_q)
      have hden_rad : Tendsto (fun r : ℝ ↦
          Real.sqrt ((1 - a ^ 2) * ((1 - ‖F₁ (r : ℂ)‖) / (1 - r)) * (1 + ‖F₁ (r : ℂ)‖)))
          (𝓝[<] 1) (𝓝 (Real.sqrt 2 * (1 - a))) := by
        have hlim_in : Tendsto (fun r : ℝ ↦
            (1 - a ^ 2) * ((1 - ‖F₁ (r : ℂ)‖) / (1 - r)) * (1 + ‖F₁ (r : ℂ)‖))
            (𝓝[<] 1) (𝓝 (2 * (1 - a) ^ 2)) := by
          have h1 := ((tendsto_const_nhds (x := 1 - a ^ 2)).mul hrho_asymp).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).add hF₁_q.norm)
          have hlim_eq : (1 - a ^ 2) * c * (1 + ‖q‖) = 2 * (1 - a) ^ 2 := by
            rw [hq_norm]; dsimp only [c]; field_simp [(by linarith only [ha0] : 1 + a ≠ 0)]; ring
          rwa [hlim_eq] at h1
        have hsq_lim : Real.sqrt (2 * (1 - a) ^ 2) = Real.sqrt 2 * (1 - a) := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (sub_nonneg.mpr ha1.le)]
        simpa only [hsq_lim] using hlim_in.sqrt
      have heq_f : (fun r : ℝ ↦ Real.sqrt (1 - r) * X r) =ᶠ[𝓝[<] 1] fun r : ℝ ↦
          (1 - ⟪p, F₁ (r : ℂ)⟫_ℝ) /
            Real.sqrt ((1 - a ^ 2) * ((1 - ‖F₁ (r : ℂ)‖) / (1 - r)) * (1 + ‖F₁ (r : ℂ)‖)) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        have hr_mem := real_mem_ball hr0.le hr1
        have h1mr : 0 < 1 - r := sub_pos.mpr hr1
        have h1Fr : 0 < 1 - ‖F₁ (r : ℂ)‖ ^ 2 := one_sub_norm_sq_pos (hmaps_rot hr_mem)
        have h1a2 : 0 < 1 - a ^ 2 := one_sub_norm_sq_pos hp_mem
        have hprod : (1 - a ^ 2) * (1 - ‖F₁ (r : ℂ)‖ ^ 2) =
            ((1 - a ^ 2) * ((1 - ‖F₁ (r : ℂ)‖) / (1 - r)) * (1 + ‖F₁ (r : ℂ)‖)) * (1 - r) := by
          field_simp [h1mr.ne']; ring
        have hrad1 : 0 ≤ (1 - a ^ 2) * ((1 - ‖F₁ (r : ℂ)‖) / (1 - r)) * (1 + ‖F₁ (r : ℂ)‖) := by
          have hFr_lt : ‖F₁ (r : ℂ)‖ < 1 := mem_ball_zero_iff.mp (hmaps_rot hr_mem)
          exact mul_nonneg (mul_nonneg h1a2.le (div_nonneg (sub_nonneg.mpr hFr_lt.le) h1mr.le))
            (by linarith only [norm_nonneg (F₁ (r : ℂ))])
        dsimp only [X]
        rw [hprod, Real.sqrt_mul hrad1]
        have hs1mr_ne : Real.sqrt (1 - r) ≠ 0 := (Real.sqrt_pos.mpr h1mr).ne'
        field_simp [hs1mr_ne]
      exact (hnum.div hden_rad (mul_pos (Real.sqrt_pos.mpr zero_lt_two)
        (sub_pos.mpr ha1)).ne').congr' heq_f.symm
    have hsqrt_1mr : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r)) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds)
      simpa [Real.sqrt_zero] using h1.sqrt
    have hX_inv : Tendsto (fun r : ℝ ↦ (X r)⁻¹) (𝓝[<] 1) (𝓝 0) := by
      have hL_ne : (1 - ⟪p, q⟫_ℝ) / (Real.sqrt 2 * (1 - a)) ≠ 0 :=
        (div_pos h1pq (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (sub_pos.mpr ha1))).ne'
      have h1 : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r) / (Real.sqrt (1 - r) * X r)) (𝓝[<] 1)
          (𝓝 0) := by
        convert hsqrt_1mr.div hsqrt_X hL_ne using 1
        simp
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hs_ne : Real.sqrt (1 - r) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hr1)).ne'
      rw [div_mul_cancel_left₀ hs_ne]
    have hfac : Tendsto (fun r : ℝ ↦ 1 + Real.sqrt (1 - (X r)⁻¹ ^ 2)) (𝓝[<] 1) (𝓝 2) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hX_inv.pow 2)).sqrt
      convert h1 using 2; norm_num
    have hExp_ck : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r) * Real.exp (D_ck r)) (𝓝[<] 1)
        (𝓝 (Real.sqrt 2 * (1 - ⟪p, q⟫_ℝ) / (1 - a))) := by
      have hmul := hsqrt_X.mul hfac
      have heq_e : (fun r : ℝ ↦ Real.sqrt (1 - r) * Real.exp (D_ck r)) =ᶠ[𝓝[<] 1]
          fun r : ℝ ↦ (Real.sqrt (1 - r) * X r) * (1 + Real.sqrt (1 - (X r)⁻¹ ^ 2)) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        have hr_mem := real_mem_ball hr0.le hr1
        have hX_ge : 1 ≤ X r := by
          rw [show X r = Real.cosh (cayleyKleinDist hp_mem (hmaps_rot hr_mem)) by
            exact (cosh_cayleyKleinDist hp_mem (hmaps_rot hr_mem)).symm]
          exact Real.one_le_cosh _
        have hX_pos : 0 < X r := zero_lt_one.trans_le hX_ge
        dsimp only [D_ck]
        rw [Real.exp_arcosh hX_ge, mul_assoc]
        congr 1
        rw [mul_add, mul_one, show X r * Real.sqrt (1 - (X r)⁻¹ ^ 2) = Real.sqrt ((X r) ^ 2 - 1) by
          have h1 : Real.sqrt (X r ^ 2) = X r := Real.sqrt_sq hX_pos.le
          conv_lhs => arg 1; rw [← h1]
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hX_pos.ne']]
      have hlim_ck : (1 - ⟪p, q⟫_ℝ) / (Real.sqrt 2 * (1 - a)) * 2 =
          Real.sqrt 2 * (1 - ⟪p, q⟫_ℝ) / (1 - a) := by
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hsq2, (sub_pos.mpr ha1).ne']; rw [Real.sq_sqrt zero_le_two]
      rw [hlim_ck] at hmul
      exact hmul.congr' heq_e.symm
    have hExp_p : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r) * Real.exp (D_p r)) (𝓝[<] 1)
        (𝓝 (Real.sqrt 2)) := by
      have h1 : Tendsto (fun r : ℝ ↦ Real.sqrt (1 + r)) (𝓝[<] 1) (𝓝 (Real.sqrt 2)) := by
        have h1pr : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 (1 + 1 : ℝ)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds)
        rw [show (2 : ℝ) = 1 + 1 by norm_num]
        exact h1pr.sqrt
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have h1mr : 0 < 1 - r := sub_pos.mpr hr1
      have h1pr : 0 < 1 + r := by linarith only [hr0]
      dsimp only [D_p]
      rw [Real.artanh_eq_half_log (mem_Icc.mpr ⟨by linarith only [hr0], hr1.le⟩),
        mul_comm (1 / 2), Real.exp_mul, Real.exp_log (div_pos h1pr h1mr), ← Real.sqrt_eq_rpow,
        Real.sqrt_div h1pr.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1mr).ne']
    have hExp_diff : Tendsto (fun r : ℝ ↦ Real.exp (D_p r - D_ck r)) (𝓝[<] 1)
        (𝓝 ((1 - a) / (1 - ⟪p, q⟫_ℝ))) := by
      have hlim_ne : Real.sqrt 2 * (1 - ⟪p, q⟫_ℝ) / (1 - a) ≠ 0 := by positivity
      have hdiv := hExp_p.div hExp_ck hlim_ne
      have heq_div : (fun r : ℝ ↦ Real.exp (D_p r - D_ck r)) =ᶠ[𝓝[<] 1] fun r : ℝ ↦
          (Real.sqrt (1 - r) * Real.exp (D_p r)) / (Real.sqrt (1 - r) * Real.exp (D_ck r)) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
        have hs_ne : Real.sqrt (1 - r) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hr1)).ne'
        rw [Real.exp_sub, mul_div_mul_left _ _ hs_ne]
      have hlim_d : Real.sqrt 2 / (Real.sqrt 2 * (1 - ⟪p, q⟫_ℝ) / (1 - a)) =
          (1 - a) / (1 - ⟪p, q⟫_ℝ) := by
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hsq2, (sub_pos.mpr ha1).ne', h1pq.ne']
      rw [hlim_d] at hdiv
      exact hdiv.congr' heq_div.symm
    have hlog := (Real.continuousAt_log
      (div_pos (sub_pos.mpr ha1) h1pq).ne').tendsto.comp hExp_diff
    exact hlog.congr (fun r ↦ Real.log_exp _)
  have hlog_nn : 0 ≤ Real.log ((1 - a) / (1 - ⟪p, q⟫_ℝ)) := by
    refine ge_of_tendsto hdefect_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    rw [hD_p_eq hr0.le hr1, hD_ck_eq hr0.le hr1, sub_nonneg]
    have h1 := conformalMinimal_cayleyKleinDist_le_poincareDist hF_rot hmaps_rot
      (by simp : (0 : ℂ) ∈ ball 0 1) (real_mem_ball hr0.le hr1)
    convert h1 using 2; exact hF0_rot.symm
  have h1_le_ratio : 1 ≤ (1 - a) / (1 - ⟪p, q⟫_ℝ) :=
    (Real.log_nonneg_iff (div_pos (sub_pos.mpr ha1) h1pq)).mp hlog_nn
  have hpq_ge : a ≤ ⟪p, q⟫_ℝ := by
    rw [one_le_div h1pq] at h1_le_ratio; linarith only [h1_le_ratio]
  have hpq_eq : ⟪p, q⟫_ℝ = a := le_antisymm (by
    have hcs := real_inner_le_norm p q; rw [hq_norm, mul_one] at hcs; exact hcs) hpq_ge
  have hradial_align : p ≠ 0 → q = (a⁻¹ : ℝ) • p := fun hp0 ↦ by
    have ha_pos : 0 < a := norm_pos_iff.mpr hp0
    have hqp_eq : ⟪q, p⟫_ℝ = a := (real_inner_comm _ _).trans hpq_eq
    have hsq : ‖q - (a⁻¹ : ℝ) • p‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos),
        real_inner_smul_right, hqp_eq, show ‖p‖ = a from rfl]
      field_simp [ha_pos.ne']; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hdefect_zero : Tendsto (fun r : ℝ ↦ D_p r - D_ck r) (𝓝[<] 1) (𝓝 0) := by
    simpa [hpq_eq, div_self (sub_pos.mpr ha1).ne'] using hdefect_lim
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := real_mem_ball (by norm_num) (by norm_num)
  have hdist_half : cayleyKleinDist hp_mem (hmaps_rot hhalf) =
      TauCeti.hyperbolicDist 0 ((1 / 2 : ℝ) : ℂ) := by
    refine le_antisymm (by
      have h1 := conformalMinimal_cayleyKleinDist_le_poincareDist hF_rot hmaps_rot
        (by simp : (0 : ℂ) ∈ ball 0 1) hhalf
      convert h1 using 2; exact hF0_rot.symm) ?_
    rw [← hD_p_eq (by norm_num) (by norm_num), ← hD_ck_eq (by norm_num) (by norm_num),
      ← sub_nonpos]
    refine ge_of_tendsto hdefect_zero ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r ⟨hr_lo, hr_hi⟩
    have hr0 : 0 ≤ r := by linarith only [hr_lo]
    have htri := cayleyKleinDist_triangle hp_mem (hmaps_rot hhalf)
      (hmaps_rot (real_mem_ball hr0 hr_hi))
    have hdec := conformalMinimal_cayleyKleinDist_le_poincareDist hF_rot hmaps_rot hhalf
      (real_mem_ball hr0 hr_hi)
    have hgeod : TauCeti.hyperbolicDist ((1 / 2 : ℝ) : ℂ) (r : ℂ) = D_p r - D_p (1 / 2) := by
      have hph : TauCeti.pseudoHyperbolicExpr ((1 / 2 : ℝ) : ℂ) (r : ℂ) =
          (r - 1 / 2) / (1 - r * (1 / 2)) := by
        rw [TauCeti.pseudoHyperbolicExpr_def, norm_div]
        have h1 : ((1 / 2 : ℝ) : ℂ) - (r : ℂ) = -(((r - 1 / 2 : ℝ) : ℂ)) := by push_cast; ring
        have h2 : (1 : ℂ) - conj (r : ℂ) * ((1 / 2 : ℝ) : ℂ) =
            (((1 - r * (1 / 2) : ℝ) : ℂ)) := by
          simp [Complex.conj_ofReal]
        rw [h1, norm_neg, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (by linarith only [hr_lo]),
          abs_of_pos (by nlinarith only [hr_lo, hr_hi])]
      rw [TauCeti.hyperbolicDist_def, hph, Real.artanh_sub (a := r) (b := 1 / 2)
        ⟨by linarith only [hr_lo], hr_hi⟩ ⟨by norm_num, by norm_num⟩]
    rw [← hD_ck_eq hr0 hr_hi, ← hD_ck_eq (by norm_num) (by norm_num)] at htri
    linarith only [htri, hdec, hgeod]
  obtain ⟨A, hA_dim, hA_bij, _, _, _⟩ := conformalMinimal_eq_affine_disk_of_dist_eq hF_rot
    hmaps_rot (by simp : (0 : ℂ) ∈ ball 0 1) hhalf (by norm_num) (by
      simpa [F₁, hF0_rot] using hdist_half)
  have : FiniteDimensional ℝ A.direction := Module.finite_of_finrank_pos (by omega)
  have h0_mem_A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A := by
    by_cases hp0 : p = 0
    · have h0A := (hA_bij.1 (by simp : (0 : ℂ) ∈ ball 0 1)).1
      simpa [F₁, hF0_rot, p, hp0] using h0A
    · have hp_mem_A : p ∈ A := by
        simpa [F₁, hF0_rot, p] using (hA_bij.1 (by simp : (0 : ℂ) ∈ ball 0 1)).1
      have hq_mem_A : q ∈ A := by
        refine (A.isClosed_of_finiteDimensional).mem_of_tendsto hF₁_q ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact (hA_bij.1 (real_mem_ball hr0.le hr1)).1
      have hdir : q -ᵥ p ∈ A.direction := AffineSubspace.vsub_mem_direction hq_mem_A hp_mem_A
      rw [vsub_eq_sub, hradial_align hp0, show (a⁻¹ : ℝ) • p - p = (a⁻¹ - 1) • p by
        rw [sub_smul, one_smul]] at hdir
      have hcoef : a⁻¹ - 1 ≠ 0 := by
        have ha_pos : 0 < a := norm_pos_iff.mpr hp0
        have ha_gt : 1 < a⁻¹ := (one_lt_inv₀ ha_pos).mpr ha1
        linarith only [ha_gt]
      have hp_dir : p ∈ A.direction := by
        simpa [smul_smul, inv_mul_cancel₀ hcoef] using A.direction.smul_mem (a⁻¹ - 1)⁻¹ hdir
      have hneg_mem : (-p) +ᵥ p ∈ A ↔ (-p) ∈ A.direction :=
        AffineSubspace.vadd_mem_iff_mem_direction (-p) hp_mem_A
      rw [vadd_eq_add, neg_add_cancel] at hneg_mem
      exact hneg_mem.mpr (A.direction.neg_mem hp_dir)
  set L := A.direction
  have hA_eq_L : (A : Set (EuclideanSpace ℝ (Fin n))) = (L : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    change x ∈ A ↔ x ∈ L
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_iff_mem_direction x h0_mem_A
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ1
  have hrot_bij : BijOn (fun z : ℂ ↦ ζ⁻¹ * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    ⟨fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, norm_inv, hζ1] using hz,
      fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hζ0) h,
      fun w hw ↦ ⟨ζ * w, by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hw,
        inv_mul_cancel_left₀ hζ0 w⟩⟩
  rw [hA_eq_L] at hA_bij
  exact ⟨L, hA_dim, (hA_bij.comp hrot_bij).congr fun z _ ↦ by
    simp [F₁, mul_inv_cancel_left₀ hζ0], hradial_align⟩

/-! ### Extremal Family and Converse to Theorem `th:minimal-main` -/

/-- Extremal conformal minimal disks `z ↦ ι ((conj ζ * z + a) / (1 + a * conj ζ * z))`
attaining equality in Theorem `th:minimal-main` (`main.tex:166-168`). -/
noncomputable def minimalExtremal {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ζ : ℂ) (a : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin n) :=
  ι (Complex.scaledDiskAut 1 (a : ℂ) (conj ζ * z))

/-- Defining formula for `minimalExtremal`. -/
theorem minimalExtremal_def {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ζ : ℂ) (a : ℝ) (z : ℂ) :
    minimalExtremal ι ζ a z = ι (Complex.scaledDiskAut 1 (a : ℂ) (conj ζ * z)) := by rfl

/-- Explicit Möbius formula for `minimalExtremal`. -/
theorem minimalExtremal_formula {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ζ : ℂ) (a : ℝ) (z : ℂ) :
    minimalExtremal ι ζ a z = ι ((conj ζ * z + (a : ℂ)) / (1 + (a : ℂ) * (conj ζ * z))) := by
  simp only [minimalExtremal_def, Complex.scaledDiskAut_apply, Complex.conj_ofReal,
    Complex.ofReal_one, one_mul, add_comm]

/-- Evaluation of `minimalExtremal` at `0`. -/
@[simp]
theorem minimalExtremal_zero {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ζ : ℂ) (a : ℝ) : minimalExtremal ι ζ a 0 = a • ι 1 := by
  rw [minimalExtremal_def, mul_zero, Complex.scaledDiskAut_zero one_ne_zero,
    show (a : ℂ) = a • (1 : ℂ) by simp [Complex.real_smul], ι.map_smul]

/-- Evaluation of `minimalExtremal` at `ζ` when `‖ζ‖ = 1` and `1 + a ≠ 0`. -/
theorem minimalExtremal_apply_self {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {a : ℝ} (ha : 1 + a ≠ 0) :
    minimalExtremal ι ζ a ζ = ι 1 := by
  have hzz : conj ζ * ζ = 1 := by rw [mul_comm, Complex.mul_conj', hζ]; norm_num
  have hden : (1 : ℂ) + (a : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr ha
  rw [minimalExtremal_formula, hzz, mul_one, div_self hden]

/-- **Converse to Theorem `th:minimal-main` (`main.tex:165-170`)**: for any isometric embedding
`ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`, unit circle point `ζ`, and parameter `0 ≤ a < 1`,
`F := minimalExtremal ι ζ a` is a conformal minimal immersion `𝔻 → B^n` mapping `𝔻` bijectively onto
`L ∩ B^n` (where `L = LinearMap.range ι.toLinearMap` has dimension `2`) and attaining equality
`‖dFζ‖ = (1 - ‖F 0‖) / (1 + ‖F 0‖)`. -/
theorem minimal_boundary_schwarz_converse {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let F := minimalExtremal ι ζ a
    let L := LinearMap.range ι.toLinearMap
    IsConformalMinimalImmersion F ∧ MapsTo F (ball (0 : ℂ) 1) (ball 0 1) ∧
      F ζ ∈ sphere 0 1 ∧ Module.finrank ℝ L = 2 ∧
      BijOn F (ball (0 : ℂ) 1) ((L : Set _) ∩ ball 0 1) ∧
      (∃ dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivWithinAt F dFζ (closedBall (0 : ℂ) 1) ζ ∧
        ‖dFζ‖ = (1 - ‖F 0‖) / (1 + ‖F 0‖)) ∧
      (F 0 ≠ 0 → F ζ = (‖F 0‖⁻¹ : ℝ) • F 0) := by
  have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  have ha_mem : (a : ℂ) ∈ ball (0 : ℂ) 1 := real_mem_ball ha0 ha1
  have h1pa : 1 + a ≠ 0 := by linarith only [ha0]
  intro F L
  let r₁ : ℝ := if a = 0 then 2 else (1 + a⁻¹) / 2
  have hr₁ : 1 < r₁ := by
    by_cases ha : a = 0
    · simp [r₁, ha]
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hainv : 1 < a⁻¹ := (one_lt_inv₀ hapos).mpr ha1
      simp only [r₁, ha, ↓reduceIte]; linarith only [hainv]
  let φ : ℂ → ℂ := fun z ↦ (conj ζ * z + (a : ℂ)) / (1 + (a : ℂ) * (conj ζ * z))
  have hF_eq : F = fun z ↦ ι (φ z) := funext fun z ↦ minimalExtremal_formula ι ζ a z
  have hden_ne : ∀ z ∈ ball (0 : ℂ) r₁, (1 : ℂ) + (a : ℂ) * (conj ζ * z) ≠ 0 := fun z hz h0 ↦ by
    rw [mem_ball_zero_iff] at hz
    have hlt : ‖(a : ℂ) * (conj ζ * z)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0,
        Complex.norm_conj, hζ1, one_mul]
      by_cases ha : a = 0
      · simp [ha]
      · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
        simp only [r₁, ha, ↓reduceIte] at hz
        have hm := mul_lt_mul_of_pos_left hz hapos
        rw [show a * ((1 + a⁻¹) / 2) = (a + 1) / 2 by field_simp [hapos.ne']] at hm
        linarith only [hm, ha1]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hlt
    exact hlt.ne rfl
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) r₁) :=
    (((differentiableOn_const (conj ζ)).mul differentiableOn_id).add
      (differentiableOn_const (a : ℂ))).div
      ((differentiableOn_const 1).add ((differentiableOn_const (a : ℂ)).mul
        ((differentiableOn_const (conj ζ)).mul differentiableOn_id))) hden_ne
  have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) :=
    (hφ_diff.analyticOnNhd isOpen_ball).mono (ball_subset_ball hr₁.le)
  have hφ_deriv : ∀ z ∈ ball (0 : ℂ) r₁,
      HasDerivAt φ (conj ζ * ((1 - (a : ℂ) ^ 2) / (1 + (a : ℂ) * (conj ζ * z)) ^ 2)) z :=
    fun z hz ↦ by
      have hnum : HasDerivAt (fun w : ℂ ↦ conj ζ * w + (a : ℂ)) (conj ζ) z := by
        simpa using ((hasDerivAt_id z).const_mul (conj ζ)).fun_add (hasDerivAt_const z (a : ℂ))
      have hden : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + (a : ℂ) * (conj ζ * w))
          ((a : ℂ) * conj ζ) z := by
        simpa using (hasDerivAt_const z 1).fun_add
          (((hasDerivAt_id z).const_mul (conj ζ)).const_mul (a : ℂ))
      convert hnum.fun_div hden (hden_ne z hz) using 1
      ring
  have hrot_bij : BijOn (fun z : ℂ ↦ conj ζ * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    have hcz0 : conj ζ ≠ 0 := fun h ↦ by have h0 : ζ = 0 := star_eq_zero.mp h; simp [h0] at hζ1
    exact ⟨fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz,
      fun _ _ _ _ h ↦ mul_left_cancel₀ hcz0 h,
      fun w hw ↦ ⟨(conj ζ)⁻¹ * w, by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hw,
        mul_inv_cancel_left₀ hcz0 w⟩⟩
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    have heq_d :
        EqOn φ (Complex.scaledDiskAut 1 (a : ℂ) ∘ fun z : ℂ ↦ conj ζ * z) (ball (0 : ℂ) 1) :=
      fun z _ ↦ by
        simp only [Function.comp_apply, Complex.scaledDiskAut_apply, Complex.conj_ofReal,
          Complex.ofReal_one, one_mul, add_comm, φ]
    exact ((Complex.bijOn_scaledDiskAut_ball ha_mem).comp hrot_bij).congr heq_d.symm
  have hι_bij : BijOn ι (ball (0 : ℂ) 1) ((L : Set _) ∩ ball 0 1) := by
    refine ⟨fun w hw ↦ ⟨⟨w, rfl⟩, by simpa [mem_ball_zero_iff, ι.norm_map] using hw⟩,
      fun _ _ _ _ h ↦ ι.injective h, fun y ⟨hyL, hyB⟩ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := hyL
    exact ⟨w, by simpa [mem_ball_zero_iff, ι.norm_map] using hyB, rfl⟩
  have hF_cmi : IsConformalMinimalImmersion F := by
    rw [hF_eq, isConformalMinimalImmersion_iff]
    refine ⟨harmonicOnNhd_isometry_comp_analytic ι hφ_an, fun z hz ↦ ?_⟩
    have hdz := hφ_deriv z (ball_subset_ball hr₁.le hz)
    have hdz_ne : conj ζ * ((1 - (a : ℂ) ^ 2) / (1 + (a : ℂ) * (conj ζ * z)) ^ 2) ≠ 0 := by
      refine mul_ne_zero (fun h ↦ by have h0 : ζ = 0 := star_eq_zero.mp h; simp [h0] at hζ1)
        (div_ne_zero ?_ (pow_ne_zero 2 (hden_ne z (ball_subset_ball hr₁.le hz))))
      rw [← Complex.ofReal_pow, sub_ne_zero]
      intro h; have h' := congrArg Complex.re h
      simp only [Complex.one_re, Complex.ofReal_re] at h'; nlinarith only [h', ha0, ha1]
    have hι_conf : ConformalAt ι (φ z) :=
      ⟨ι.toContinuousLinearMap, ι.toContinuousLinearMap.hasFDerivAt, ι.isConformalMap⟩
    exact hι_conf.comp z
      (hdz.differentiableAt.conformalAt (by rw [hdz.deriv]; exact hdz_ne))
  have hF_maps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
    rw [hF_eq]; exact (hι_bij.1 (hφ_bij.1 hz)).2
  have hFζ_sph : F ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, show F ζ = ι 1 from minimalExtremal_apply_self ι hζ1 h1pa,
      ι.norm_map, norm_one]
  have hL_dim : Module.finrank ℝ L = 2 := by
    simpa [L, Complex.finrank_real_complex] using LinearMap.finrank_range_of_inj ι.injective
  have hF_bij : BijOn F (ball (0 : ℂ) 1) ((L : Set _) ∩ ball 0 1) :=
    (hι_bij.comp hφ_bij).congr (fun z _ ↦ (minimalExtremal_formula ι ζ a z).symm)
  have hzz : conj ζ * ζ = 1 := by rw [mul_comm, Complex.mul_conj', hζ1]; norm_num
  have hζ_r1 : ζ ∈ ball (0 : ℂ) r₁ := by simp [hζ1, hr₁]
  have hd_φ := hφ_deriv ζ hζ_r1
  rw [hzz, mul_one] at hd_φ
  let dφζ : ℂ := conj ζ * ((1 - a) / (1 + a) : ℝ)
  have hdφ_val : conj ζ * ((1 - (a : ℂ) ^ 2) / (1 + (a : ℂ)) ^ 2) = dφζ := by
    have hden_c : (1 : ℂ) + (a : ℂ) ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr h1pa
    dsimp only [dφζ]; push_cast; field_simp [hden_c]; ring
  rw [hdφ_val] at hd_φ
  let dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ι.toContinuousLinearMap.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ dφζ).restrictScalars ℝ)
  have hdF : HasFDerivWithinAt F dFζ (closedBall (0 : ℂ) 1) ζ := by
    rw [hF_eq]
    exact (ι.toContinuousLinearMap.hasFDerivAt.comp ζ
      (hd_φ.hasFDerivAt.restrictScalars ℝ)).hasFDerivWithinAt
  have hdF_norm : ‖dFζ‖ = (1 - ‖F 0‖) / (1 + ‖F 0‖) := by
    have hF0_norm : ‖F 0‖ = a := by
      simp [F, minimalExtremal_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0,
        ι.norm_map]
    have hd_apply : ∀ v : ℂ, ‖dFζ v‖ = ((1 - a) / (1 + a)) * ‖v‖ := fun v ↦ by
      have hval : dFζ v = ι (dφζ * v) := by
        simp [dFζ, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      have hpos : 0 < (1 - a) / (1 + a) := div_pos (sub_pos.mpr ha1) (by linarith only [ha0])
      rw [hval, ι.norm_map, norm_mul, norm_mul, Complex.norm_conj, hζ1, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hle : ‖dFζ‖ ≤ (1 - a) / (1 + a) :=
      ContinuousLinearMap.opNorm_le_bound dFζ
        (div_pos (sub_pos.mpr ha1) (by linarith only [ha0])).le fun v ↦ (hd_apply v).le
    have hge : (1 - a) / (1 + a) ≤ ‖dFζ‖ := by
      simpa [hd_apply 1] using dFζ.le_opNorm (1 : ℂ)
    rw [hF0_norm]; exact le_antisymm hle hge
  have halign : F 0 ≠ 0 → F ζ = (‖F 0‖⁻¹ : ℝ) • F 0 := fun hF0 ↦ by
    have ha_ne : a ≠ 0 := fun ha ↦ hF0 (by simp [F, minimalExtremal_zero, ha])
    rw [show F 0 = a • ι 1 from minimalExtremal_zero ι ζ a,
      show F ζ = ι 1 from minimalExtremal_apply_self ι hζ1 h1pa,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0, ι.norm_map, norm_one, mul_one,
      smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
  exact ⟨hF_cmi, hF_maps, hFζ_sph, hL_dim, hF_bij, ⟨dFζ, hdF, hdF_norm⟩, halign⟩

/-- **Subspace form of the converse to Theorem `th:minimal-main`**: any two-dimensional linear
subspace `L ⊂ ℝⁿ` admits a linear isometric identification `ι : ℂ →ₗᵢ[ℝ] ℝⁿ` with `range ι = L`,
so `minimalExtremal ι ζ a` parametrizes `L ∩ B^n` and attains boundary Schwarz equality. -/
theorem minimal_boundary_schwarz_converse_of_subspace {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hL : Module.finrank ℝ L = 2)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      LinearMap.range ι.toLinearMap = L ∧
      (let F := minimalExtremal ι ζ a
       IsConformalMinimalImmersion F ∧ MapsTo F (ball (0 : ℂ) 1) (ball 0 1) ∧
       F ζ ∈ sphere 0 1 ∧ BijOn F (ball (0 : ℂ) 1) ((L : Set _) ∩ ball 0 1) ∧
       (∃ dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n),
         HasFDerivWithinAt F dFζ (closedBall (0 : ℂ) 1) ζ ∧
         ‖dFζ‖ = (1 - ‖F 0‖) / (1 + ‖F 0‖))) := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  let e : ℂ ≃ₗᵢ[ℝ] L :=
    Complex.orthonormalBasisOneI.equiv ((stdOrthonormalBasis ℝ L).reindex (finCongr hL))
      (Equiv.refl (Fin 2))
  let ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := L.subtypeₗᵢ.comp e.toLinearIsometry
  have hrange : LinearMap.range ι.toLinearMap = L := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [ι]⟩⟩
    rintro ⟨z, rfl⟩
    exact (e z).2
  obtain ⟨hF, hmaps, hFζ, _, hbij, hd, _⟩ := minimal_boundary_schwarz_converse ι hζ ha0 ha1
  refine ⟨ι, hrange, hF, hmaps, hFζ, ?_, hd⟩
  simpa [hrange] using hbij

/-! ### Corollary `cor:centered-minimal-intro`: Centered Case -/

/-- **Corollary `cor:centered-minimal-intro` (inequality, `main.tex:174-178`)**: for a centered
conformal minimal immersion `F : 𝔻 → B^n` (`F 0 = 0`) with `F ζ ∈ 𝕊^{n-1}` and Fréchet derivative
`dFζ` at `ζ ∈ 𝕋`, `1 ≤ ‖dFζ‖`. -/
theorem centered_minimal_boundary_ge_one {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)} {ζ : ℂ}
    {dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hF0 : F 0 = 0) (hζ : ζ ∈ sphere (0 : ℂ) 1) (hFζ : F ζ ∈ sphere 0 1)
    (hd : HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ) :
    1 ≤ ‖dFζ‖ := by
  simpa [hF0] using minimal_boundary_schwarz hF hmaps hζ hFζ hd

/-- **Corollary `cor:centered-minimal-intro` (rigidity iff, `main.tex:179`)**: for a centered
conformal minimal immersion `F : 𝔻 → B^n` (`F 0 = 0`) extending differentiably to `ζ ∈ 𝕋` with
`F ζ ∈ 𝕊^{n-1}`, equality `‖dFζ‖ = 1` holds if and only if `F` maps `𝔻` bijectively onto `L ∩ B^n`
for a two-dimensional linear subspace `L ⊂ ℝⁿ`. -/
theorem centered_minimal_boundary_eq_one_iff {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)} {ζ : ℂ}
    {dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hF0 : F 0 = 0) (hζ : ζ ∈ sphere (0 : ℂ) 1) (hFζ : F ζ ∈ sphere 0 1)
    (hd : HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ) :
    ‖dFζ‖ = 1 ↔
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        Module.finrank ℝ L = 2 ∧ BijOn F (ball (0 : ℂ) 1) ((L : Set _) ∩ ball 0 1) := by
  constructor
  · intro heq1
    obtain ⟨L, hL, hbij, _⟩ := minimal_boundary_schwarz_equality hF hmaps hζ hFζ hd (by
      simpa [hF0] using heq1)
    exact ⟨L, hL, hbij⟩
  · rintro ⟨L, hL, hbij⟩
    have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
    let b : OrthonormalBasis (Fin 2) ℝ L := (stdOrthonormalBasis ℝ L).reindex (finCongr hL)
    let e : L ≃ₗᵢ[ℝ] ℂ := b.equiv Complex.orthonormalBasisOneI (Equiv.refl (Fin 2))
    let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
      (innerSL ℝ (b 0 : EuclideanSpace ℝ (Fin n))).smulRight (1 : ℂ) +
        (innerSL ℝ (b 1 : EuclideanSpace ℝ (Fin n))).smulRight I
    have hπ_mem : ∀ y (hy : y ∈ L), π y = e ⟨y, hy⟩ := fun y hy ↦ by
      rw [OrthonormalBasis.equiv_apply, Fin.sum_univ_two]
      have h0 : (b.repr ⟨y, hy⟩).ofLp 0 = ⟪(b 0 : EuclideanSpace ℝ (Fin n)), y⟫_ℝ := by
        rw [b.repr_apply_apply]; rfl
      have h1 : (b.repr ⟨y, hy⟩).ofLp 1 = ⟪(b 1 : EuclideanSpace ℝ (Fin n)), y⟫_ℝ := by
        rw [b.repr_apply_apply]; rfl
      simp [π, h0, h1, Complex.orthonormalBasisOneI, Complex.basisOneI]
    have hπ_norm : ∀ y ∈ L, ‖π y‖ = ‖y‖ := fun y hy ↦ by
      rw [hπ_mem y hy, e.norm_map]; rfl
    let g : ℂ → ℂ := π ∘ F
    have hg0 : g 0 = 0 := by simp [g, hF0]
    have hg_bij : BijOn g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun w hw ↦ ?_⟩
      · have hzL := (hbij.1 hz).1
        rw [mem_ball_zero_iff, show g z = π (F z) from rfl, hπ_norm (F z) hzL]
        exact mem_ball_zero_iff.mp (hmaps hz)
      · have h1 := (hbij.1 hz₁).1; have h2 := (hbij.1 hz₂).1
        simp only [g, Function.comp_apply, hπ_mem _ h1, hπ_mem _ h2] at hEq
        exact hbij.2.1 hz₁ hz₂ (Subtype.ext_iff.mp (e.injective hEq))
      · have hwL : (e.symm w : EuclideanSpace ℝ (Fin n)) ∈ (L : Set _) ∩ ball 0 1 :=
          ⟨(e.symm w).2, by
            rw [mem_ball_zero_iff, Submodule.norm_coe, e.symm.norm_map]
            exact mem_ball_zero_iff.mp hw⟩
        obtain ⟨z, hz, hFz⟩ := hbij.2.2 hwL
        refine ⟨z, hz, ?_⟩
        simp only [g, Function.comp_apply, hπ_mem _ (hbij.1 hz).1]
        have hsub : (⟨F z, (hbij.1 hz).1⟩ : L) = e.symm w := Subtype.ext hFz
        rw [hsub, e.apply_symm_apply]
    have hg_cont : ContDiffOn ℝ 2 g (ball (0 : ℂ) 1) :=
      π.contDiff.comp_contDiffOn hF.harmonicOnNhd.contDiffOn
    have hfd_mem_L : ∀ z ∈ ball (0 : ℂ) 1, ∀ v : ℂ, fderiv ℝ F z v ∈ L := fun z hz v ↦ by
      have hev : (fun w ↦ L.starProjection (F w)) =ᶠ[𝓝 z] F := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact Submodule.starProjection_eq_self_iff.mpr (hbij.1 hw).1
      have h1 : HasFDerivAt (L.starProjection ∘ F) (L.starProjection.comp (fderiv ℝ F z)) z :=
        L.starProjection.hasFDerivAt.comp z (hF.differentiableAt hz).hasFDerivAt
      have h2 : L.starProjection.comp (fderiv ℝ F z) = fderiv ℝ F z := by
        rw [← h1.fderiv]
        exact hev.fderiv_eq
      exact Submodule.starProjection_eq_self_iff.mp
        (by simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h2 v)
    have hg_conf : ∀ z ∈ ball (0 : ℂ) 1, ConformalAt g z := fun z hz ↦ by
      obtain ⟨c, hc, li, hli⟩ := conformalAt_iff_isConformalMap_fderiv.mp (hF.conformalAt hz)
      let li_g : ℂ →ₗᵢ[ℝ] ℂ :=
        { toFun := fun v ↦ π (li v)
          map_add' := fun u v ↦ by simp
          map_smul' := fun r v ↦ by simp only [RingHom.id_apply, li.map_smul, π.map_smul]
          norm_map' := fun v ↦ by
            have hliv : li v ∈ L := by
              have h1 := hfd_mem_L z hz v
              rw [hli, smul_apply, li.coe_toContinuousLinearMap] at h1
              simpa [smul_smul, inv_mul_cancel₀ hc] using L.smul_mem c⁻¹ h1
            change ‖π (li v)‖ = ‖v‖
            rw [hπ_norm _ hliv, li.norm_map] }
      have hfdg : fderiv ℝ g z = c • li_g.toContinuousLinearMap := by
        ext1 v
        have hcomp := (π.hasFDerivAt.comp z (hF.differentiableAt hz).hasFDerivAt).fderiv
        change fderiv ℝ g z = π.comp (fderiv ℝ F z) at hcomp
        rw [hcomp, ContinuousLinearMap.comp_apply, hli]
        simp [li_g]
      exact conformalAt_iff_isConformalMap_fderiv.mpr ⟨c, hc, li_g, hfdg⟩
    let S₁ : Set (ball (0 : ℂ) 1) := {z | fderiv ℝ g z.1 I = I * fderiv ℝ g z.1 1}
    let S₂ : Set (ball (0 : ℂ) 1) := {z | fderiv ℝ g z.1 I = -(I * fderiv ℝ g z.1 1)}
    have hfd_cont : Continuous (fun z : ball (0 : ℂ) 1 ↦ fderiv ℝ g z.1) := by
      have h1 := hg_cont.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
      refine continuousOn_iff_continuous_domRestrict.mp ?_
      refine h1.congr fun z hz ↦ ?_
      rw [fderivWithin_of_isOpen isOpen_ball hz]
    have hS₁_cl : IsClosed S₁ := isClosed_eq
      ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp hfd_cont)
      (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp hfd_cont))
    have hS₂_cl : IsClosed S₂ := isClosed_eq
      ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp hfd_cont)
      ((continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp hfd_cont)).neg)
    have hS_cov : S₁ ∪ S₂ = univ := by
      ext ⟨z, hz⟩
      simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true, S₁, S₂]
      rcases (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp
        (hg_conf z hz)).1 with hhol | hanti
      · left
        have h1 := (differentiableAt_complex_iff_differentiableAt_real.mp hhol).2
        simpa [Complex.real_smul, smul_eq_mul] using h1
      · right
        have h1 := (differentiableAt_complex_iff_differentiableAt_real.mp hanti).2
        have hg_diff : DifferentiableAt ℝ g z := (hg_conf z hz).differentiableAt
        have hcomp : fderiv ℝ (g ∘ conj) (conj z) =
            (fderiv ℝ g z).comp Complex.conjCLE.toContinuousLinearMap := by
          have hgd_cc : HasFDerivAt g (fderiv ℝ g z) (conj (conj z)) := by
            simpa [Complex.conj_conj] using hg_diff.hasFDerivAt
          exact (hgd_cc.comp (conj z) Complex.conjCLE.hasFDerivAt).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h1
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I,
          map_neg, map_one, smul_eq_mul] at h1
        exact neg_eq_iff_eq_neg.mp h1
    have hS_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨z, hz⟩ h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq, S₁, S₂] at h1 h2
      have hf1_0 : fderiv ℝ g z 1 = 0 := by
        have hI : I * fderiv ℝ g z 1 = 0 := by
          rw [h1] at h2
          have h2I : I * fderiv ℝ g z 1 + I * fderiv ℝ g z 1 = 0 :=
            eq_neg_iff_add_eq_zero.mp h2
          rw [← two_mul] at h2I
          exact (mul_eq_zero.mp h2I).resolve_left two_ne_zero
        exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
      have hfI_0 : fderiv ℝ g z I = 0 := by rw [h1, hf1_0, mul_zero]
      have hf_0 : fderiv ℝ g z = 0 := by
        ext1 v
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
        rw [hv, map_add, map_smul, map_smul, hf1_0, hfI_0, smul_zero, smul_zero, add_zero,
          zero_apply]
      exact (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp
        (hg_conf z hz)).2 hf_0
    have hS₁_clopen : IsClopen S₁ := by
      refine ⟨hS₁_cl, ?_⟩
      rw [← isClosed_compl_iff, show S₁ᶜ = S₂ by
        ext x; exact ⟨fun hx ↦ (eq_univ_iff_forall.mp hS_cov x).resolve_left hx,
          fun hx1 hx2 ↦ (Set.disjoint_left.mp hS_disj) hx2 hx1⟩]
      exact hS₂_cl
    have : PreconnectedSpace (ball (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
    have hsplit : (∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ g z) ∨
        (∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (conj ∘ g) z) := by
      rcases isClopen_iff.mp hS₁_clopen with hE | hU
      · right; intro z hz
        have hz2 : (⟨z, hz⟩ : ball (0 : ℂ) 1) ∈ S₂ :=
          (eq_univ_iff_forall.mp hS_cov ⟨z, hz⟩).resolve_left (by simp [hE])
        rw [differentiableAt_complex_iff_differentiableAt_real]
        have hgd := (hg_conf z hz).differentiableAt
        refine ⟨Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z hgd, ?_⟩
        have hcomp := (Complex.conjCLE.hasFDerivAt.comp z hgd.hasFDerivAt).fderiv
        change fderiv ℝ (conj ∘ g) z =
            Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z) at hcomp
        rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul] at hz2 ⊢
        rw [hz2, map_neg, map_mul, Complex.conj_I]; ring
      · left; intro z hz
        have hz1 : (⟨z, hz⟩ : ball (0 : ℂ) 1) ∈ S₁ := by simp [hU]
        rw [differentiableAt_complex_iff_differentiableAt_real]
        refine ⟨(hg_conf z hz).differentiableAt, ?_⟩
        rw [Set.mem_ofPred_eq] at hz1; simpa [Complex.real_smul, smul_eq_mul] using hz1
    have hlinear_norm : ∀ (u : ℂ) (hu : ‖u‖ = 1) (h_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = u * z),
        ‖dFζ‖ = 1 := fun u hu h_eq ↦ by
      let ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := fun z ↦ e.symm (u * z)
          map_add' := fun z₁ z₂ ↦ by simp [mul_add]
          map_smul' := fun r z ↦ by
            simp only [RingHom.id_apply]
            rw [Complex.real_smul, show u * ((r : ℂ) * z) = (r : ℂ) * (u * z) by ring,
              ← Complex.real_smul, map_smul]; rfl
          norm_map' := fun z ↦ by
            change ‖(e.symm (u * z) : EuclideanSpace ℝ (Fin n))‖ = ‖z‖
            rw [Submodule.norm_coe, e.symm.norm_map, norm_mul, hu, one_mul] }
      have hF_ι : ∀ z ∈ ball (0 : ℂ) 1, F z = ι z := fun z hz ↦ by
        have hzL := (hbij.1 hz).1
        have hgz : π (F z) = u * z := h_eq z hz
        calc F z = (⟨F z, hzL⟩ : L) := rfl
          _ = (e.symm (e ⟨F z, hzL⟩) : EuclideanSpace ℝ (Fin n)) := by simp
          _ = ι z := by dsimp [ι]; rw [← hπ_mem _ hzL, hgz]
      have hrad : (fun r : ℝ ↦ fderiv ℝ F ((r : ℂ) * ζ)) =ᶠ[𝓝[<] 1]
          fun _ ↦ ι.toContinuousLinearMap := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        have hz1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
        have hrz : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
            hz1, mul_one]; exact hr1
        have hev : F =ᶠ[𝓝 ((r : ℂ) * ζ)] ι := by
          filter_upwards [isOpen_ball.mem_nhds hrz] with w hw; exact hF_ι w hw
        rw [hev.fderiv_eq,
          show (⇑ι : ℂ → EuclideanSpace ℝ (Fin n)) = ι.toContinuousLinearMap from rfl,
          ι.toContinuousLinearMap.fderiv]
      have htend := ((hF.tendsto_fderiv_radial hζ hd).congr' hrad).norm
      have hι_norm : ‖ι.toContinuousLinearMap‖ = 1 := by
        apply le_antisymm
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            simp [ι.norm_map]
        · calc (1 : ℝ) = ‖ι.toContinuousLinearMap 1‖ := by simp [ι.norm_map]
            _ ≤ ‖ι.toContinuousLinearMap‖ * ‖(1 : ℂ)‖ := ι.toContinuousLinearMap.le_opNorm 1
            _ = ‖ι.toContinuousLinearMap‖ := by simp
      rw [hι_norm] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hconj_bij : BijOn (conj : ℂ → ℂ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      ⟨fun z hz ↦ by simpa [mem_ball_zero_iff] using hz,
        fun _ _ _ _ h ↦ star_injective h,
        fun w hw ↦ ⟨conj w, by simpa [mem_ball_zero_iff] using hw, Complex.conj_conj w⟩⟩
    have hauto_lin : ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ h (ball (0 : ℂ) 1) →
        BijOn h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) → h 0 = 0 →
        ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, h z = u * z := fun {h} hh hbij_h hh0 ↦ by
      let hinv := Function.invFunOn h (ball (0 : ℂ) 1)
      have hhinv_diff : DifferentiableOn ℂ hinv (ball (0 : ℂ) 1) := by
        simpa [hbij_h.image_eq] using hh.invFunOn isOpen_ball hbij_h.injOn
      have hhinv_maps : MapsTo hinv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
        Function.invFunOn_mem (hbij_h.2.2 hw)
      have hleft : LeftInvOn hinv h (ball (0 : ℂ) 1) :=
        fun z hz ↦ hbij_h.injOn.leftInvOn_invFunOn hz
      have hright : RightInvOn hinv h (ball (0 : ℂ) 1) :=
        fun w hw ↦ Function.invFunOn_eq (hbij_h.2.2 hw)
      obtain ⟨u, a, ha, hstd⟩ :=
        TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
          hh hhinv_diff hbij_h.1 hhinv_maps hleft hright
      have ha0 : (a : ℂ) = 0 := by
        have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
        rw [ha, show hinv 0 = hinv (h 0) by rw [hh0], hleft h0_mem]
      refine ⟨(u : ℂ), Circle.norm_coe u, fun z hz ↦ ?_⟩
      let zd : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
      have h1 := hstd zd
      change h z = (TauCeti.unitDiscStandardAutomorphismEquiv u a zd : ℂ) at h1
      rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h1
      simpa [zd, ha0] using h1
    rcases hsplit with hhol | hanti
    · obtain ⟨u, hu, hgu⟩ := hauto_lin (fun z hz ↦ (hhol z hz).differentiableWithinAt) hg_bij hg0
      exact hlinear_norm u hu hgu
    · obtain ⟨u, hu, hcu⟩ :=
        hauto_lin (fun z hz ↦ (hanti z hz).differentiableWithinAt) (hconj_bij.comp hg_bij)
          (by simp [hg0])
      let ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := fun z ↦ e.symm (conj (u * z))
          map_add' := fun z₁ z₂ ↦ by simp [mul_add]
          map_smul' := fun r z ↦ by
            simp only [RingHom.id_apply]
            rw [Complex.real_smul, show u * ((r : ℂ) * z) = (r : ℂ) * (u * z) by ring,
              map_mul, Complex.conj_ofReal, ← Complex.real_smul, map_smul]; rfl
          norm_map' := fun z ↦ by
            change ‖(e.symm (conj (u * z)) : EuclideanSpace ℝ (Fin n))‖ = ‖z‖
            rw [Submodule.norm_coe, e.symm.norm_map, Complex.norm_conj, norm_mul, hu,
              one_mul] }
      have hF_ι : ∀ z ∈ ball (0 : ℂ) 1, F z = ι z := fun z hz ↦ by
        have hzL := (hbij.1 hz).1
        have hgz : g z = conj (u * z) := by
          have h1 := congrArg conj (hcu z hz)
          simpa [Function.comp_apply, Complex.conj_conj] using h1
        dsimp only [g, Function.comp_apply] at hgz
        calc F z = (⟨F z, hzL⟩ : L) := rfl
          _ = (e.symm (e ⟨F z, hzL⟩) : EuclideanSpace ℝ (Fin n)) := by simp
          _ = ι z := by dsimp [ι]; rw [← hπ_mem _ hzL, hgz]
      have hrad : (fun r : ℝ ↦ fderiv ℝ F ((r : ℂ) * ζ)) =ᶠ[𝓝[<] 1]
          fun _ ↦ ι.toContinuousLinearMap := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        have hz1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
        have hrz : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
            hz1, mul_one]; exact hr1
        have hev : F =ᶠ[𝓝 ((r : ℂ) * ζ)] ι := by
          filter_upwards [isOpen_ball.mem_nhds hrz] with w hw; exact hF_ι w hw
        rw [hev.fderiv_eq,
          show (⇑ι : ℂ → EuclideanSpace ℝ (Fin n)) = ι.toContinuousLinearMap from rfl,
          ι.toContinuousLinearMap.fderiv]
      have htend := ((hF.tendsto_fderiv_radial hζ hd).congr' hrad).norm
      have hι_norm : ‖ι.toContinuousLinearMap‖ = 1 := by
        apply le_antisymm
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [ι.norm_map]
        · calc (1 : ℝ) = ‖ι.toContinuousLinearMap 1‖ := by simp [ι.norm_map]
            _ ≤ ‖ι.toContinuousLinearMap‖ * ‖(1 : ℂ)‖ := ι.toContinuousLinearMap.le_opNorm 1
            _ = ‖ι.toContinuousLinearMap‖ := by simp
      rw [hι_norm] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds

/-! ### Intended-Domain Non-Vacuity Witness at `n = 3` -/

/-- Explicit non-degenerate extremal minimal disk in `ℝ³` (`a = 1/2`, `ζ = 1`, equatorial plane)
satisfying all hypotheses of `minimal_boundary_schwarz` and attaining exact equality
`‖dF(1)‖ = 1 / 3 = (1 - ‖F 0‖) / (1 + ‖F 0‖)`. -/
theorem witness_minimal_main_dim_three :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun z ↦ z.re • b 0 + z.im • b 1
        map_add' := fun _ _ ↦ by simp [add_smul]; abel
        map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul]
        norm_map' := fun z ↦ by
          change ‖z.re • b 0 + z.im • b 1‖ = ‖z‖
          have hsq : ‖z.re • b 0 + z.im • b 1‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              real_inner_smul_left, real_inner_smul_right, b.orthonormal.1 0, b.orthonormal.1 1,
              b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
            simp only [mul_one, mul_zero, add_zero, sq_abs]
            have h := Complex.normSq_eq_norm_sq z
            rw [Complex.normSq_apply] at h; linarith only [h, sq z.re, sq z.im]
          nlinarith only [hsq, norm_nonneg (z.re • b 0 + z.im • b 1), norm_nonneg z] }
    let F := minimalExtremal ι 1 (1 / 2)
    IsConformalMinimalImmersion F ∧ MapsTo F (ball (0 : ℂ) 1) (ball 0 1) ∧
      F 1 ∈ sphere 0 1 ∧ ‖F 0‖ = 1 / 2 ∧
      (∃ dF₁ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt F dF₁ (closedBall (0 : ℂ) 1) 1 ∧
        ‖dF₁‖ = 1 / 3 ∧ ‖dF₁‖ = (1 - ‖F 0‖) / (1 + ‖F 0‖)) := by
  intro b ι F
  obtain ⟨hF, hmaps, hF1, _, _, ⟨dF₁, hdF, heq⟩, _⟩ :=
    minimal_boundary_schwarz_converse ι (mem_sphere_zero_iff_norm.mpr norm_one)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hF0_norm : ‖F 0‖ = 1 / 2 := by
    simp [F, minimalExtremal_zero, norm_smul, ι.norm_map]
  refine ⟨hF, hmaps, hF1, hF0_norm, dF₁, hdF, ?_, heq⟩
  rw [heq, hF0_norm]; norm_num

end Papers.arxiv_2509_09471
