module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25571.SpectralBlockBounds

/-!
# Residue + Geometric Series Splitting and Second-Order Remainder Bounds (`arXiv:2510.25571v1`)

This module formalizes the log-free contour splitting and second-order remainder machinery from
Section 5 and Section 6.1 of Phuc Tran
and Nisheeth K. Vishnoi, *"Perturbation Bounds for Low-Rank Inverse Approximations under Noise"*
(`arXiv:2510.25571v1`), under standard Lean axioms:
1. Exact scalar Cauchy contour integrals for double poles `(z - λ)⁻²` and cross-block products
   `z⁻¹ (z - μ)⁻¹ (z - ν)⁻¹`.
2. **`rectContourIntegral_firstOrder_splitting_bound`**: projector splitting `E = P_r E P_r + E₁`
   with off-diagonal residue bound `4 ‖E‖ / (σ_lo σ_out)` via the Sylvester matrix equation.
3. **`norm_rectContourIntegral_secondOrderRemainder_le`**: log-free bound on the second-order
   contour remainder `z⁻¹ R(A) E R(A) E R(A + E)` by splitting the inner `E = E₀ + E₁`.
4. **`norm_rectContourIntegral_diff_spectralDecay_le`** and **`two_contourF1_PEP_le`**: unified
   single-rectangle contour splitting engine yielding `2 contourF1 A (P_r E P_r) +
   17 ‖E‖ / (σ_lo σ_out)` without logarithmic blowup.

## Main declarations

- `scalar_rectContourIntegral_inv_sub_sq`,
  `scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_not_mem`,
  `scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_left`,
  `scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_right`: exact scalar contour integrals.
- `secondOrderRemainder`: second-order resolvent remainder integrand.
- `norm_rectContourIntegral_firstOrder_offDiag_le`,
  `rectContourIntegral_firstOrder_splitting_bound`: log-free first-order contour bounds.
- `norm_rectContourIntegral_secondOrderRemainder_le`: second-order remainder contour bound.
- `norm_rectContourIntegral_diff_spectralDecay_le`, `two_contourF1_PEP_le`: single-rectangle
  spectral-decay contour engines.

## Source correspondence

- `inverse-arxiv.tex`, lines 978–1025 and 1060–1163.

## Formalization notes

- Supports the repaired log-free proofs of Theorem 5.2 and Theorem 5.1
  in `Papers.arxiv_2510_25571.SpectralDecayRefinement` (see `README.md`,
  `## Formalization Notes`).
-/

public section

open Complex MeasureTheory Set intervalIntegral
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 3. Residue + Geometric Series Splitting and Second-Order Remainder Bounds -/

section ContourSplittingBounds

private lemma rectContourIntegral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {x₀ x₁ T : ℝ}
    (hf : ContinuousOn f (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I))))
    (hg : ContinuousOn g (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)))) :
    rectContourIntegral (fun z ↦ f z + g z) x₀ x₁ T =
      rectContourIntegral f x₀ x₁ T + rectContourIntegral g x₀ x₁ T := by
  have hneg : rectContourIntegral (fun z ↦ -g z) x₀ x₁ T = -rectContourIntegral g x₀ x₁ T := by
    simp only [rectContourIntegral_def, smul_neg, intervalIntegral.integral_neg]
  have hsub := rectContourIntegral_sub hf hg.neg
  change rectContourIntegral (fun z ↦ f z - (-g z)) x₀ x₁ T =
    rectContourIntegral f x₀ x₁ T - rectContourIntegral (fun z ↦ -g z) x₀ x₁ T at hsub
  simpa only [sub_neg_eq_add, hneg] using hsub

private lemma rectContourIntegral_const_mul {x₀ x₁ T : ℝ} (c : ℂ) (g : ℂ → ℂ) :
    rectContourIntegral (fun z ↦ c * g z) x₀ x₁ T = c * rectContourIntegral g x₀ x₁ T := by
  set z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  set z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  rw [rectContourIntegral_def, rectContourIntegral_def]; simp only [smul_eq_mul]
  rw [show (∫ t : ℝ in (0 : ℝ)..4,
        deriv (Complex.rectBoundary z₀ z₁) t * (c * g (Complex.rectBoundary z₀ z₁ t))) =
      ∫ t : ℝ in (0 : ℝ)..4,
        c * (deriv (Complex.rectBoundary z₀ z₁) t * g (Complex.rectBoundary z₀ z₁ t)) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring, intervalIntegral.integral_const_mul]
  ring

private lemma rectContourIntegral_congr_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : ℂ → E} {x₀ x₁ T : ℝ}
    (h : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), f z = g z) :
    rectContourIntegral f x₀ x₁ T = rectContourIntegral g x₀ x₁ T := by
  rw [rectContourIntegral_def, rectContourIntegral_def]; congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [h _ (Complex.rectBoundary_mem_frontier t)]

private lemma mem_frontier_ne_real {x₀ x₁ T r : ℝ} (hx : x₀ < x₁) (hT : 0 < T)
    (hr0 : r ≠ x₀) (hr1 : r ≠ x₁) :
    ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), z - (r : ℂ) ≠ 0 := by
  intro z hz hsub; rw [sub_eq_zero.mp hsub, mem_frontier_rect_iff hx.le hT.le] at hz
  rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> simp only [ofReal_im, ofReal_re] at h1
  exacts [by linarith, by linarith, hr0 h1, hr1 h1]

private lemma frontier_ne_zero {x₀ x₁ T : ℝ} (hx : x₀ < x₁) (hT : 0 < T)
    (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁)) :
    ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), z ≠ 0 := fun z hz ↦ by
  simpa only [ofReal_zero, sub_zero] using mem_frontier_ne_real hx hT
    (fun h ↦ h0 ⟨h ▸ le_rfl, h ▸ hx.le⟩) (fun h ↦ h0 ⟨h ▸ hx.le, h ▸ le_rfl⟩) z hz

private lemma continuousOn_firstOrderIntegrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (M : Matrix ι ι ℝ) {x₀ x₁ T : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (heig_x0 : ∀ i : ι, hA.eigenvalues i ≠ x₀) (heig_x1 : ∀ i : ι, hA.eigenvalues i ≠ x₁) :
    ContinuousOn (fun z ↦ firstOrderIntegrand A M z)
      (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I))) := by
  have hR := continuousOn_complexResolvent hA fun z hz ↦
    notMem_spectrum_toComplex_of_ne_eigenvalues hA fun i hzeq ↦
      mem_frontier_ne_real hx hT (heig_x0 i) (heig_x1 i) z hz (sub_eq_zero.mpr hzeq)
  simp only [firstOrderIntegrand_def]
  exact (ContinuousOn.inv₀ continuousOn_id (frontier_ne_zero hx hT h0)).smul
    ((hR.mul continuousOn_const).mul hR)

/-- Exact Cauchy evaluation `∮_Γ (z - lam)⁻² dz = 0` on `[x₀, x₁] × [-T, T]` for real
`lam ∉ {x₀, x₁}` and `x₀ < x₁`, `0 < T`. -/
theorem scalar_rectContourIntegral_inv_sub_sq {x₀ x₁ T lam : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (hlam₀ : lam ≠ x₀) (hlam₁ : lam ≠ x₁) :
    rectContourIntegral (fun z : ℂ ↦ (z - (lam : ℂ))⁻¹ ^ 2) x₀ x₁ T = 0 := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - (lam : ℂ))⁻¹ ^ 2)
      (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I))) :=
    (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      (mem_frontier_ne_real hx hT hlam₀ hlam₁)).pow 2
  let F : ℂ → ℂ := fun z ↦ -(z - (lam : ℂ))⁻¹
  have hhor : ∀ y : ℝ, y ≠ 0 →
      (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (y : ℂ) * Complex.I - (lam : ℂ))⁻¹ ^ 2) =
        F ((x₁ : ℂ) + (y : ℂ) * Complex.I) - F ((x₀ : ℂ) + (y : ℂ) * Complex.I) := fun y hy ↦ by
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I - (lam : ℂ) ≠ 0 := fun x h0 ↦
      hy (by simpa using congr_arg Complex.im h0)
    refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I))
      (fun x _ ↦ ?_) (((Continuous.inv₀ (by fun_prop) hne).pow 2).intervalIntegrable x₀ x₁)
    have hg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I - (lam : ℂ)) 1 x := by
      simpa [Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)).sub_const
          (lam : ℂ)
    exact (hg.inv (hne x)).neg.congr_deriv (by simp only [inv_pow]; ring)
  have hver : ∀ a : ℝ, lam ≠ a →
      Complex.I • (∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * Complex.I - (lam : ℂ))⁻¹ ^ 2) =
        F ((a : ℂ) + (T : ℂ) * Complex.I) - F ((a : ℂ) + (-T : ℝ) * Complex.I) := fun a ha ↦ by
    have hne : ∀ y : ℝ, (a : ℂ) + (y : ℂ) * Complex.I - (lam : ℂ) ≠ 0 := fun y h0 ↦
      ha (by have h := congr_arg Complex.re h0; simp at h; linarith)
    have hderiv : ∀ y ∈ Set.uIcc (-T) T, HasDerivAt (fun t : ℝ ↦ F ((a : ℂ) + (t : ℂ) * Complex.I))
        (Complex.I * ((a : ℂ) + (y : ℂ) * Complex.I - (lam : ℂ))⁻¹ ^ 2) y := fun y _ ↦ by
      have hg : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I - (lam : ℂ)) Complex.I y :=
        by simpa [Complex.ofRealCLM_apply] using ((hasDerivAt_const y (a : ℂ)).add
          (Complex.ofRealCLM.hasDerivAt (x := y) |>.mul_const Complex.I)).sub_const (lam : ℂ)
      exact (hg.inv (hne y)).neg.congr_deriv (by simp only [inv_pow]; ring)
    have hint_ver : IntervalIntegrable
        (fun y : ℝ ↦ Complex.I * ((a : ℂ) + (y : ℂ) * Complex.I - (lam : ℂ))⁻¹ ^ 2)
        volume (-T) T :=
      (continuous_const.mul ((Continuous.inv₀ (by fun_prop) hne).pow 2)).intervalIntegrable (-T) T
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
      integral_eq_sub_of_hasDerivAt hderiv hint_ver, ofReal_neg]
  rw [rectContourIntegral_eq_edges hcont, hhor (-T) (neg_ne_zero.mpr hT.ne'), hhor T hT.ne',
    hver x₁ hlam₁, hver x₀ hlam₀]
  simp only [ofReal_neg]; ring_nf

private lemma scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_ne {x₀ x₁ T μ ν : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμ_x0 : μ ≠ x₀) (hμ_x1 : μ ≠ x₁)
    (hν_x0 : ν ≠ x₀) (hν_x1 : ν ≠ x₁) (hne : μ ≠ ν) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ * (z - (μ : ℂ))⁻¹ * (z - (ν : ℂ))⁻¹) x₀ x₁ T =
      ((μ : ℂ) - (ν : ℂ))⁻¹ *
        ((if x₀ < μ ∧ μ < x₁ then (μ : ℂ)⁻¹ else 0) -
          (if x₀ < ν ∧ ν < x₁ then (ν : ℂ)⁻¹ else 0)) := by
  let S := frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
    ((x₁ : ℂ) + (T : ℂ) * Complex.I))
  have hz0 := frontier_ne_zero hx hT h0
  have hzμ := mem_frontier_ne_real hx hT hμ_x0 hμ_x1
  have hzν := mem_frontier_ne_real hx hT hν_x0 hν_x1
  have hμν : (μ : ℂ) - (ν : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hcongr := rectContourIntegral_congr_frontier (x₀ := x₀) (x₁ := x₁) (T := T)
    (f := fun z : ℂ ↦ z⁻¹ * (z - (μ : ℂ))⁻¹ * (z - (ν : ℂ))⁻¹)
    (g := fun z : ℂ ↦ ((μ : ℂ) - (ν : ℂ))⁻¹ * (z⁻¹ * (z - (μ : ℂ))⁻¹) -
      ((μ : ℂ) - (ν : ℂ))⁻¹ * (z⁻¹ * (z - (ν : ℂ))⁻¹)) fun z hz ↦ by
    have h0' := hz0 z hz; have h1' := hzμ z hz; have h2' := hzν z hz
    field_simp [h0', h1', h2', hμν]; ring
  have hc (r : ℝ) (hr : ∀ z ∈ S, z - (r : ℂ) ≠ 0) :
      ContinuousOn (fun z : ℂ ↦ ((μ : ℂ) - (ν : ℂ))⁻¹ * (z⁻¹ * (z - (r : ℂ))⁻¹)) S :=
    continuousOn_const.mul ((ContinuousOn.inv₀ continuousOn_id hz0).mul
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hr))
  rw [hcongr, rectContourIntegral_sub (hc μ hzμ) (hc ν hzν), rectContourIntegral_const_mul,
    rectContourIntegral_const_mul,
    scalar_rectContourIntegral_inv_mul_inv_sub hx hT h0 hμ0 hμ_x0 hμ_x1,
    scalar_rectContourIntegral_inv_mul_inv_sub hx hT h0 hν0 hν_x0 hν_x1, mul_sub]

theorem scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_not_mem {x₀ x₁ T μ ν : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμ_x0 : μ ≠ x₀) (hμ_x1 : μ ≠ x₁)
    (hν_x0 : ν ≠ x₀) (hν_x1 : ν ≠ x₁)
    (hμ_out : ¬ (x₀ < μ ∧ μ < x₁)) (hν_out : ¬ (x₀ < ν ∧ ν < x₁)) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ * (z - (μ : ℂ))⁻¹ * (z - (ν : ℂ))⁻¹) x₀ x₁ T = 0 := by
  by_cases hne : μ = ν
  · subst hne
    let S := frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I))
    have hz0 := frontier_ne_zero hx hT h0; have hzμ := mem_frontier_ne_real hx hT hμ_x0 hμ_x1
    have hcongr := rectContourIntegral_congr_frontier (x₀ := x₀) (x₁ := x₁) (T := T)
      (f := fun z : ℂ ↦ z⁻¹ * (z - (μ : ℂ))⁻¹ * (z - (μ : ℂ))⁻¹)
      (g := fun z : ℂ ↦ (μ : ℂ)⁻¹ * (z - (μ : ℂ))⁻¹ ^ 2 -
        (μ : ℂ)⁻¹ * (z⁻¹ * (z - (μ : ℂ))⁻¹)) fun z hz ↦ by
      have h0' := hz0 z hz; have h1' := hzμ z hz; field_simp [h0', h1', ofReal_ne_zero.mpr hμ0]
      ring
    have hc1 : ContinuousOn (fun z : ℂ ↦ (μ : ℂ)⁻¹ * (z - (μ : ℂ))⁻¹ ^ 2) S :=
      continuousOn_const.mul
        ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hzμ).pow 2)
    have hc2 : ContinuousOn (fun z : ℂ ↦ (μ : ℂ)⁻¹ * (z⁻¹ * (z - (μ : ℂ))⁻¹)) S :=
      continuousOn_const.mul ((ContinuousOn.inv₀ continuousOn_id hz0).mul
        (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hzμ))
    rw [hcongr, rectContourIntegral_sub hc1 hc2, rectContourIntegral_const_mul,
      rectContourIntegral_const_mul, scalar_rectContourIntegral_inv_sub_sq hx hT hμ_x0 hμ_x1,
      scalar_rectContourIntegral_inv_mul_inv_sub hx hT h0 hμ0 hμ_x0 hμ_x1]
    simp [hμ_out]
  · rw [scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_ne hx hT h0 hμ0 hν0 hμ_x0 hμ_x1
      hν_x0 hν_x1 hne]
    simp [hμ_out, hν_out]

theorem scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_left {x₀ x₁ T μ ν : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμ_x0 : μ ≠ x₀) (hμ_x1 : μ ≠ x₁)
    (hν_x0 : ν ≠ x₀) (hν_x1 : ν ≠ x₁)
    (hμ_in : x₀ < μ ∧ μ < x₁) (hν_out : ¬ (x₀ < ν ∧ ν < x₁)) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ * (z - (μ : ℂ))⁻¹ * (z - (ν : ℂ))⁻¹) x₀ x₁ T =
      -((μ : ℂ)⁻¹ * ((ν : ℂ) - (μ : ℂ))⁻¹) := by
  have hne : μ ≠ ν := fun h ↦ hν_out (h ▸ hμ_in)
  rw [scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_ne hx hT h0 hμ0 hν0 hμ_x0 hμ_x1
    hν_x0 hν_x1 hne]
  simp only [hμ_in, and_self, ↓reduceIte, hν_out, sub_zero]
  rw [← neg_sub (ν : ℂ) (μ : ℂ), inv_neg]; ring

theorem scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_right {x₀ x₁ T μ ν : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμ_x0 : μ ≠ x₀) (hμ_x1 : μ ≠ x₁)
    (hν_x0 : ν ≠ x₀) (hν_x1 : ν ≠ x₁)
    (hμ_out : ¬ (x₀ < μ ∧ μ < x₁)) (hν_in : x₀ < ν ∧ ν < x₁) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ * (z - (μ : ℂ))⁻¹ * (z - (ν : ℂ))⁻¹) x₀ x₁ T =
      -((ν : ℂ)⁻¹ * ((μ : ℂ) - (ν : ℂ))⁻¹) := by
  rw [show (fun z : ℂ ↦ z⁻¹ * (z - (μ : ℂ))⁻¹ * (z - (ν : ℂ))⁻¹) =
      fun z : ℂ ↦ z⁻¹ * (z - (ν : ℂ))⁻¹ * (z - (μ : ℂ))⁻¹ from funext fun _ ↦ by ring]
  exact scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_left hx hT h0 hν0 hμ0
    hν_x0 hν_x1 hμ_x0 hμ_x1 hν_in hμ_out

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second-order remainder integrand `z⁻¹ • (R(A) * E * R(A) * E * R(A + E))`. -/
noncomputable def secondOrderRemainder (A E : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  z⁻¹ • (complexResolvent A z * E.toComplex * complexResolvent A z * E.toComplex *
    complexResolvent (A + E) z)

theorem secondOrderRemainder_def (A E : Matrix ι ι ℝ) (z : ℂ) :
    secondOrderRemainder A E z =
      z⁻¹ • (complexResolvent A z * E.toComplex * complexResolvent A z * E.toComplex *
        complexResolvent (A + E) z) := by rfl

private noncomputable def offDiagResBlock {A : Matrix ι ι ℝ} (_hA : A.IsHermitian)
    (I_in I_out : Finset (Fin (Fintype.card ι))) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  fun i j ↦ if e.symm i ∈ I_in ∧ e.symm j ∈ I_out then
      ((_hA.eigenvalues i : ℂ)⁻¹ * ((_hA.eigenvalues j : ℂ) - (_hA.eigenvalues i : ℂ))⁻¹) * M i j
    else 0

private lemma offDiagResBlock_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_in I_out : Finset (Fin (Fintype.card ι))) (M : Matrix ι ι ℂ) (i j : ι) :
    offDiagResBlock hA I_in I_out M i j =
      if (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i ∈ I_in ∧
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm j ∈ I_out then
        ((hA.eigenvalues i : ℂ)⁻¹ *
          ((hA.eigenvalues j : ℂ) - (hA.eigenvalues i : ℂ))⁻¹) * M i j
      else 0 := rfl

private lemma norm_offDiagResBlock_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_in I_out : Finset (Fin (Fintype.card ι))) (M : Matrix ι ι ℂ)
    {σ_lo σ_in σ_out : ℝ} (hσ_lo : 0 < σ_lo) (hσ_in : 0 ≤ σ_in) (hσ_out : 0 < σ_out)
    (hdoub : 2 * σ_in ≤ σ_out)
    (hin : ∀ i ∈ I_in, σ_lo ≤ |hA.eigenvalues₀ i| ∧ |hA.eigenvalues₀ i| ≤ σ_in)
    (hout : ∀ j ∈ I_out, σ_out ≤ |hA.eigenvalues₀ j|) :
    ‖offDiagResBlock hA I_in I_out M‖ ≤ 2 * ‖M‖ / (σ_lo * σ_out) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let P_in := Matrix.diagonal (fun i : ι ↦ if e.symm i ∈ I_in then (1 : ℂ) else 0)
  let D_in_inv := Matrix.diagonal (fun i : ι ↦
    if e.symm i ∈ I_in then (hA.eigenvalues i : ℂ)⁻¹ else 0)
  let D_in := Matrix.diagonal (fun i : ι ↦ if e.symm i ∈ I_in then (hA.eigenvalues i : ℂ) else 0)
  let D_out_inv := Matrix.diagonal (fun j : ι ↦
    if e.symm j ∈ I_out then (hA.eigenvalues j : ℂ)⁻¹ else 0)
  let Y : Matrix ι ι ℂ := fun i j ↦ if e.symm i ∈ I_in ∧ e.symm j ∈ I_out then
    ((hA.eigenvalues j : ℂ) - (hA.eigenvalues i : ℂ))⁻¹ * M i j else 0
  have hdiag (d : ι → ℂ) {b : ℝ} (hb : 0 ≤ b) (hd : ∀ i, ‖d i‖ ≤ b) :
      ‖Matrix.diagonal d‖ ≤ b := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]; exact hd
  have hP_in : ‖P_in‖ ≤ 1 := hdiag _ zero_le_one fun i ↦ by
    by_cases hi : e.symm i ∈ I_in <;> simp [hi]
  have hD_in_inv : ‖D_in_inv‖ ≤ σ_lo⁻¹ := hdiag _ (by positivity) fun i ↦ by
    by_cases hi : e.symm i ∈ I_in
    · simp only [hi, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs, eig_eq₀ hA]
      exact inv_anti₀ hσ_lo (hin (e.symm i) hi).1
    · simp only [hi, ↓reduceIte, norm_zero]; positivity
  have hD_in : ‖D_in‖ ≤ σ_in := hdiag _ hσ_in fun i ↦ by
    by_cases hi : e.symm i ∈ I_in
    · simp only [hi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, eig_eq₀ hA]
      exact (hin (e.symm i) hi).2
    · simp [hi, hσ_in]
  have hD_out_inv : ‖D_out_inv‖ ≤ σ_out⁻¹ := hdiag _ (by positivity) fun j ↦ by
    by_cases hj : e.symm j ∈ I_out
    · simp only [hj, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs, eig_eq₀ hA]
      exact inv_anti₀ hσ_out (hout (e.symm j) hj)
    · simp only [hj, ↓reduceIte, norm_zero]; positivity
  have hY_eq : Y = P_in * M * D_out_inv + D_in * Y * D_out_inv := by
    ext i j
    simp only [Matrix.add_apply]
    dsimp only [P_in, D_in, D_out_inv]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [Y]
    by_cases hi : e.symm i ∈ I_in <;> by_cases hj : e.symm j ∈ I_out
    · simp only [hi, hj, and_self, ↓reduceIte, one_mul]
      have hi_le := (hin (e.symm i) hi).2; have hj_ge := hout (e.symm j) hj
      rw [← eig_eq₀ hA i] at hi_le; rw [← eig_eq₀ hA j] at hj_ge
      have hdiff : σ_out / 2 ≤ |hA.eigenvalues j - hA.eigenvalues i| := by
        have := abs_sub_abs_le_abs_sub (hA.eigenvalues j) (hA.eigenvalues i); linarith
      have hj0 : (hA.eigenvalues j : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (abs_pos.mp (hσ_out.trans_le hj_ge))
      have hba0 : (hA.eigenvalues j : ℂ) - (hA.eigenvalues i : ℂ) ≠ 0 := fun h ↦ by
        have hR : hA.eigenvalues j - hA.eigenvalues i = 0 := by exact_mod_cast h
        rw [hR, abs_zero] at hdiff; linarith
      field_simp [hj0, hba0]; ring
    all_goals simp [hi, hj]
  have hX_eq : offDiagResBlock hA I_in I_out M = D_in_inv * Y := by
    ext i j; rw [offDiagResBlock_apply]; dsimp only [D_in_inv]; rw [Matrix.diagonal_mul]
    by_cases hi : e.symm i ∈ I_in <;> by_cases hj : e.symm j ∈ I_out <;>
      simp [e, Y, hi, hj, mul_assoc]
  have h3 {U V W : Matrix ι ι ℂ} : ‖U * V * W‖ ≤ ‖U‖ * ‖V‖ * ‖W‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hY_le : ‖Y‖ ≤ 2 * ‖M‖ * σ_out⁻¹ := by
    have htri : ‖Y‖ ≤ ‖P_in‖ * ‖M‖ * ‖D_out_inv‖ + ‖D_in‖ * ‖Y‖ * ‖D_out_inv‖ :=
      (congr_arg norm hY_eq).trans_le ((norm_add_le _ _).trans (add_le_add h3 h3))
    have hbd : ‖P_in‖ * ‖M‖ * ‖D_out_inv‖ + ‖D_in‖ * ‖Y‖ * ‖D_out_inv‖ ≤
        1 * ‖M‖ * σ_out⁻¹ + σ_in * ‖Y‖ * σ_out⁻¹ := by gcongr
    have hY2 : σ_in * ‖Y‖ * σ_out⁻¹ ≤ (1 / 2 : ℝ) * ‖Y‖ := by
      calc σ_in * ‖Y‖ * σ_out⁻¹ = (σ_in * σ_out⁻¹) * ‖Y‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖Y‖ := mul_le_mul_of_nonneg_right
            ((mul_inv_le_iff₀ hσ_out).mpr (by linarith)) (norm_nonneg _)
    linarith
  calc ‖offDiagResBlock hA I_in I_out M‖ = ‖D_in_inv * Y‖ := by rw [hX_eq]
    _ ≤ ‖D_in_inv‖ * ‖Y‖ := norm_mul_le _ _
    _ ≤ σ_lo⁻¹ * (2 * ‖M‖ * σ_out⁻¹) := by gcongr
    _ = 2 * ‖M‖ / (σ_lo * σ_out) := by ring

theorem norm_rectContourIntegral_firstOrder_offDiag_le {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_r : Finset (Fin (Fintype.card ι))) {x₀ x₁ T σ_lo σ_in σ_out : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (heig_ne0 : ∀ i : ι, hA.eigenvalues i ≠ 0)
    (heig_x0 : ∀ i : ι, hA.eigenvalues i ≠ x₀) (heig_x1 : ∀ i : ι, hA.eigenvalues i ≠ x₁)
    (hsub : Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      x₀ < hA.eigenvalues₀ j ∧ hA.eigenvalues₀ j < x₁) ⊆ I_r)
    (hσ_lo : 0 < σ_lo) (hσ_in : 0 ≤ σ_in) (hσ_out : 0 < σ_out) (hdoub : 2 * σ_in ≤ σ_out)
    (hin_bd : ∀ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      x₀ < hA.eigenvalues₀ j ∧ hA.eigenvalues₀ j < x₁),
      σ_lo ≤ |hA.eigenvalues₀ i| ∧ |hA.eigenvalues₀ i| ≤ σ_in)
    (hout_bd : ∀ j ∉ I_r, σ_out ≤ |hA.eigenvalues₀ j|) :
    ‖rectContourIntegral (firstOrderIntegrand A (E - specProj hA I_r * E * specProj hA I_r))
      x₀ x₁ T‖ ≤ 4 * ‖E‖ / (σ_lo * σ_out) := by
  let U := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let I_in := Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
    x₀ < hA.eigenvalues₀ j ∧ hA.eigenvalues₀ j < x₁)
  let E₁ := E - specProj hA I_r * E * specProj hA I_r
  let Ehat := Uᴴ * E.toComplex * U; let E₁hat := Uᴴ * E₁.toComplex * U
  let S := frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
    ((x₁ : ℂ) + (T : ℂ) * Complex.I))
  obtain ⟨hU1, hU2⟩ := complex_eigenvectorUnitary_mul' hA
  have hz_ne_eig : ∀ z ∈ S, ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ) := fun z hz i hzeq ↦
    mem_frontier_ne_real hx hT (heig_x0 i) (heig_x1 i) z hz (sub_eq_zero.mpr hzeq)
  have hcont := continuousOn_firstOrderIntegrand hA E₁ hx hT h0 heig_x0 heig_x1
  have hE₁hat_entry (k l : ι) :
      E₁hat k l = if e.symm k ∈ I_r ∧ e.symm l ∈ I_r then 0 else Ehat k l := by
    let D := Matrix.diagonal (fun m : ι ↦ if e.symm m ∈ I_r then (1 : ℂ) else 0)
    have hPE₁ : Uᴴ * (specProj hA I_r * E * specProj hA I_r).toComplex * U = D * Ehat * D := by
      rw [Matrix.toComplex_mul, Matrix.toComplex_mul, toComplex_specProj hA I_r]
      calc Uᴴ * (U * D * Uᴴ * E.toComplex * (U * D * Uᴴ)) * U
          = (Uᴴ * U) * D * (Uᴴ * E.toComplex * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D * Ehat * D := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    have hsub_hat : E₁hat = Ehat - D * Ehat * D := by
      dsimp only [E₁hat, E₁]; rw [Matrix.toComplex_sub, Matrix.mul_sub, Matrix.sub_mul, ← hPE₁]
    rw [hsub_hat, Matrix.sub_apply]; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hk : e.symm k ∈ I_r <;> by_cases hl : e.symm l ∈ I_r <;> simp [hk, hl]
  have hconj_eq : Uᴴ * rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T * U =
      -offDiagResBlock hA I_in I_rᶜ Ehat - (offDiagResBlock hA I_in I_rᶜ Ehatᴴ)ᴴ := by
    ext k l
    let clm : Matrix ι ι ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (Uᴴ * X * U) k l
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp }
    have hmap := map_rectContourIntegral clm hcont
    change (Uᴴ * rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T * U) k l =
      rectContourIntegral (fun z ↦ (Uᴴ * firstOrderIntegrand A E₁ z * U) k l) x₀ x₁ T at hmap
    have hintegrand : ∀ z ∈ S, (Uᴴ * firstOrderIntegrand A E₁ z * U) k l =
        E₁hat k l * (z⁻¹ * (z - (hA.eigenvalues k : ℂ))⁻¹ *
          (z - (hA.eigenvalues l : ℂ))⁻¹) := fun z hz ↦ by
      rw [firstOrderIntegrand_def, complexResolvent_eq_real_eigenvectorUnitary hA (hz_ne_eig z hz)]
      let dr : ι → ℂ := fun m ↦ (z - (hA.eigenvalues m : ℂ))⁻¹
      have hmat : Uᴴ * (z⁻¹ • ((U * Matrix.diagonal dr * Uᴴ) * E₁.toComplex *
            (U * Matrix.diagonal dr * Uᴴ))) * U =
          z⁻¹ • (Matrix.diagonal dr * E₁hat * Matrix.diagonal dr) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
        calc Uᴴ * ((U * Matrix.diagonal dr * Uᴴ) * E₁.toComplex *
              (U * Matrix.diagonal dr * Uᴴ)) * U
            = (Uᴴ * U) * Matrix.diagonal dr * (Uᴴ * E₁.toComplex * U) *
                Matrix.diagonal dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal dr * E₁hat * Matrix.diagonal dr := by
              rw [hU2, Matrix.one_mul, Matrix.mul_one]
      rw [hmat, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
      dsimp only [dr]; ring
    rw [hmap, rectContourIntegral_congr_frontier hintegrand, rectContourIntegral_const_mul,
      hE₁hat_entry k l]
    have hI_in_iff (m : ι) : e.symm m ∈ I_in ↔
        x₀ < hA.eigenvalues m ∧ hA.eigenvalues m < x₁ := by
      dsimp only [I_in]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eig_eq₀ hA]; rfl
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
      offDiagResBlock_apply, offDiagResBlock_apply]
    change (if e.symm k ∈ I_r ∧ e.symm l ∈ I_r then 0 else Ehat k l) * _ =
      -(if e.symm k ∈ I_in ∧ e.symm l ∈ I_rᶜ then _ else 0) -
        star (if e.symm l ∈ I_in ∧ e.symm k ∈ I_rᶜ then _ else 0)
    by_cases hk : e.symm k ∈ I_r <;> by_cases hl : e.symm l ∈ I_r
    · simp [hk, hl]
    · have hl_not : ¬ (x₀ < hA.eigenvalues l ∧ hA.eigenvalues l < x₁) :=
        fun h ↦ hl (hsub ((hI_in_iff l).mpr h))
      by_cases hk_in : e.symm k ∈ I_in
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hl),
          scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_left hx hT h0
            (heig_ne0 k) (heig_ne0 l) (heig_x0 k) (heig_x1 k) (heig_x0 l) (heig_x1 l)
            ((hI_in_iff k).mp hk_in) hl_not]
        simp only [Finset.mem_compl, hk, not_true_eq_false, and_false, ↓reduceIte, star_zero,
          sub_zero, hl, hk_in, not_false_eq_true, and_true]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hl),
          scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_not_mem hx hT h0
            (heig_ne0 k) (heig_ne0 l) (heig_x0 k) (heig_x1 k) (heig_x0 l) (heig_x1 l)
            (fun h ↦ hk_in ((hI_in_iff k).mpr h)) hl_not]
        simp [hk, hk_in]
    · have hk_not : ¬ (x₀ < hA.eigenvalues k ∧ hA.eigenvalues k < x₁) :=
        fun h ↦ hk (hsub ((hI_in_iff k).mpr h))
      by_cases hl_in : e.symm l ∈ I_in
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk),
          scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_right hx hT h0
            (heig_ne0 k) (heig_ne0 l) (heig_x0 k) (heig_x1 k) (heig_x0 l) (heig_x1 l)
            hk_not ((hI_in_iff l).mp hl_in)]
        have hE_star : star (Ehatᴴ l k) = Ehat k l := by
          rw [Matrix.conjTranspose_apply, star_star]
        simp only [Finset.mem_compl, hl, not_true_eq_false, and_false, ↓reduceIte, neg_zero,
          zero_sub, hk, hl_in, and_self, not_false_eq_true]
        simp only [star_mul, hE_star, Complex.star_def, map_inv₀, map_sub, Complex.conj_ofReal]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk),
          scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_not_mem hx hT h0
            (heig_ne0 k) (heig_ne0 l) (heig_x0 k) (heig_x1 k) (heig_x0 l) (heig_x1 l)
            hk_not (fun h ↦ hl_in ((hI_in_iff l).mpr h))]
        simp [hl, hl_in]
    · have hk_not : ¬ (x₀ < hA.eigenvalues k ∧ hA.eigenvalues k < x₁) :=
        fun h ↦ hk (hsub ((hI_in_iff k).mpr h))
      have hl_not : ¬ (x₀ < hA.eigenvalues l ∧ hA.eigenvalues l < x₁) :=
        fun h ↦ hl (hsub ((hI_in_iff l).mpr h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk),
        scalar_rectContourIntegral_inv_mul_inv_sub_mul_inv_sub_of_not_mem hx hT h0
          (heig_ne0 k) (heig_ne0 l) (heig_x0 k) (heig_x1 k) (heig_x0 l) (heig_x1 l) hk_not hl_not]
      simp [show e.symm k ∉ I_in from fun h ↦ hk (hsub h),
        show e.symm l ∉ I_in from fun h ↦ hl (hsub h)]
  have hnorm_conj : ‖rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T‖ =
      ‖Uᴴ * rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T * U‖ := by
    have h1 : rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T =
        U * (Uᴴ * rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T * U) * Uᴴ := by
      calc rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T
          = (U * Uᴴ) * rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T * (U * Uᴴ) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T * U) * Uᴴ := by
            simp only [Matrix.mul_assoc]
    conv_lhs => rw [h1]
    exact unitary_conj_norm_eq hA (Uᴴ * rectContourIntegral (firstOrderIntegrand A E₁) x₀ x₁ T * U)
  have hEhat_norm : ‖Ehat‖ = ‖E‖ := by
    have h1 : E.toComplex = U * Ehat * Uᴴ := by
      calc E.toComplex = (U * Uᴴ) * E.toComplex * (U * Uᴴ) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
        _ = U * Ehat * Uᴴ := by simp only [Ehat, Matrix.mul_assoc]
    rw [← Matrix.l2_opNorm_toComplex E, h1]
    exact (unitary_conj_norm_eq hA Ehat).symm
  have hout_c : ∀ j ∈ I_rᶜ, σ_out ≤ |hA.eigenvalues₀ j| := fun j hj ↦
    hout_bd j (Finset.mem_compl.mp hj)
  have hb1 := norm_offDiagResBlock_le hA I_in I_rᶜ Ehat hσ_lo hσ_in hσ_out hdoub hin_bd hout_c
  have hb2 := norm_offDiagResBlock_le hA I_in I_rᶜ Ehatᴴ hσ_lo hσ_in hσ_out hdoub hin_bd hout_c
  rw [hEhat_norm] at hb1; rw [Matrix.l2_opNorm_conjTranspose, hEhat_norm] at hb2
  rw [hnorm_conj, hconj_eq]
  calc ‖-offDiagResBlock hA I_in I_rᶜ Ehat - (offDiagResBlock hA I_in I_rᶜ Ehatᴴ)ᴴ‖
      ≤ ‖-offDiagResBlock hA I_in I_rᶜ Ehat‖ + ‖(offDiagResBlock hA I_in I_rᶜ Ehatᴴ)ᴴ‖ :=
        norm_sub_le _ _
    _ = ‖offDiagResBlock hA I_in I_rᶜ Ehat‖ + ‖offDiagResBlock hA I_in I_rᶜ Ehatᴴ‖ := by
        rw [norm_neg, Matrix.l2_opNorm_conjTranspose]
    _ ≤ 2 * ‖E‖ / (σ_lo * σ_out) + 2 * ‖E‖ / (σ_lo * σ_out) := add_le_add hb1 hb2
    _ = 4 * ‖E‖ / (σ_lo * σ_out) := by ring

/-- Log-free vector-valued contour bound for `rectContourIntegral (firstOrderIntegrand A E)`
via projector splitting `E = P_r E P_r + E₁`, residue evaluation on `E₁`, and `contourF1`
on `E₀ = P_r E P_r`. -/
theorem rectContourIntegral_firstOrder_splitting_bound {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_r : Finset (Fin (Fintype.card ι))) {x₀ x₁ T σ_lo σ_in σ_out : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (heig_ne0 : ∀ i : ι, hA.eigenvalues i ≠ 0)
    (heig_x0 : ∀ i : ι, hA.eigenvalues i ≠ x₀) (heig_x1 : ∀ i : ι, hA.eigenvalues i ≠ x₁)
    (hsub : Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      x₀ < hA.eigenvalues₀ j ∧ hA.eigenvalues₀ j < x₁) ⊆ I_r)
    (hσ_lo : 0 < σ_lo) (hσ_in : 0 ≤ σ_in) (hσ_out : 0 < σ_out) (hdoub : 2 * σ_in ≤ σ_out)
    (hin_bd : ∀ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      x₀ < hA.eigenvalues₀ j ∧ hA.eigenvalues₀ j < x₁),
      σ_lo ≤ |hA.eigenvalues₀ i| ∧ |hA.eigenvalues₀ i| ≤ σ_in)
    (hout_bd : ∀ j ∉ I_r, σ_out ≤ |hA.eigenvalues₀ j|) :
    ‖rectContourIntegral (firstOrderIntegrand A E) x₀ x₁ T‖ ≤
      contourF1 A (specProj hA I_r * E * specProj hA I_r) x₀ x₁ T +
        4 * ‖E‖ / (σ_lo * σ_out) := by
  let E₀ := specProj hA I_r * E * specProj hA I_r; let E₁ := E - E₀
  have hcont (M : Matrix ι ι ℝ) := continuousOn_firstOrderIntegrand hA M hx hT h0 heig_x0 heig_x1
  have hsplit_fun : firstOrderIntegrand A E =
      fun z ↦ firstOrderIntegrand A E₀ z + firstOrderIntegrand A E₁ z := funext fun z ↦ by
    conv_lhs => rw [show E = E₀ + E₁ by simp only [E₁]; abel]
    exact firstOrderIntegrand_add_E A E₀ E₁ z
  rw [hsplit_fun, rectContourIntegral_add (hcont E₀) (hcont E₁)]
  have hfo0 : ‖rectContourIntegral (firstOrderIntegrand A E₀) x₀ x₁ T‖ ≤
      contourF1 A E₀ x₀ x₁ T :=
    (norm_rectContourIntegral_le hx.le hT.le (hcont E₀)).trans_eq (contourF1_def A E₀ x₀ x₁ T).symm
  exact (norm_add_le _ _).trans (add_le_add hfo0
    (norm_rectContourIntegral_firstOrder_offDiag_le hA (E := E) I_r hx hT h0
      heig_ne0 heig_x0 heig_x1 hsub hσ_lo hσ_in hσ_out hdoub hin_bd hout_bd))

private lemma norm_secondOrderRemainder_E1_pt_le {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_r : Finset (Fin (Fintype.card ι))) {z : ℂ} (hzA : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    let E₁ := E - specProj hA I_r * E * specProj hA I_r
    ‖z⁻¹ • (complexResolvent A z * E₁.toComplex * complexResolvent A z * E.toComplex *
        complexResolvent (A + E) z)‖ ≤
      2 * ‖E‖ ^ 2 * (‖z‖⁻¹ * ‖complexResolvent A z * (specProjCompl hA I_r).toComplex‖ *
        ‖complexResolvent A z‖ * ‖complexResolvent (A + E) z‖) := by
  intro E₁; let P := specProj hA I_r; let Q := specProjCompl hA I_r
  have hE₁ : E₁ = Q * E + P * E * Q := by
    dsimp [E₁, Q]; rw [specProjCompl_def hA I_r]; noncomm_ring
  have hR_split : complexResolvent A z * E₁.toComplex * complexResolvent A z =
      (complexResolvent A z * Q.toComplex) * E.toComplex * complexResolvent A z +
        (complexResolvent A z * P.toComplex) * E.toComplex *
          (complexResolvent A z * Q.toComplex) := by
    rw [hE₁, Matrix.toComplex_add, Matrix.toComplex_mul, Matrix.toComplex_mul,
      Matrix.toComplex_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]; rw [toComplex_specProjCompl_mul_complexResolvent hA I_r hzA]
  have hP_le : ‖complexResolvent A z * P.toComplex‖ ≤ ‖complexResolvent A z‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
      (by rw [Matrix.l2_opNorm_toComplex]; exact l2_opNorm_specProj_le_one hA I_r)
      (norm_nonneg _)).trans_eq (mul_one _))
  have h3 {U V W : Matrix ι ι ℂ} : ‖U * V * W‖ ≤ ‖U‖ * ‖V‖ * ‖W‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h1 : ‖complexResolvent A z * E₁.toComplex * complexResolvent A z‖ ≤
      2 * ‖E‖ * ‖complexResolvent A z * Q.toComplex‖ * ‖complexResolvent A z‖ := by
    have ha : ‖(complexResolvent A z * Q.toComplex) * E.toComplex * complexResolvent A z‖ ≤
        ‖complexResolvent A z * Q.toComplex‖ * ‖E‖ * ‖complexResolvent A z‖ :=
      (h3 (U := complexResolvent A z * Q.toComplex) (V := E.toComplex)
        (W := complexResolvent A z)).trans_eq (by rw [Matrix.l2_opNorm_toComplex])
    have hb : ‖(complexResolvent A z * P.toComplex) * E.toComplex *
          (complexResolvent A z * Q.toComplex)‖ ≤
        ‖complexResolvent A z‖ * ‖E‖ * ‖complexResolvent A z * Q.toComplex‖ := by
      have hb0 := h3 (U := complexResolvent A z * P.toComplex) (V := E.toComplex)
        (W := complexResolvent A z * Q.toComplex)
      rw [Matrix.l2_opNorm_toComplex] at hb0
      exact hb0.trans (by gcongr)
    rw [hR_split]; exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
  rw [norm_smul, norm_inv]
  calc ‖z‖⁻¹ * ‖complexResolvent A z * E₁.toComplex * complexResolvent A z * E.toComplex *
        complexResolvent (A + E) z‖
      ≤ ‖z‖⁻¹ * (‖complexResolvent A z * E₁.toComplex * complexResolvent A z‖ *
          ‖E.toComplex‖ * ‖complexResolvent (A + E) z‖) := by gcongr; exact h3
    _ ≤ ‖z‖⁻¹ * ((2 * ‖E‖ * ‖complexResolvent A z * Q.toComplex‖ * ‖complexResolvent A z‖) *
          ‖E‖ * ‖complexResolvent (A + E) z‖) := by rw [Matrix.l2_opNorm_toComplex]; gcongr
    _ = _ := by ring

/-- Bound on the second-order contour remainder `rectContourIntegral (secondOrderRemainder A E)`
via splitting the inner `E = E₀ + E₁` (`E₀ = P_r E P_r`), yielding a log-free bound. -/
theorem norm_rectContourIntegral_secondOrderRemainder_le {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (I_r : Finset (Fin (Fintype.card ι)))
    {x₀ x₁ T d_in0 d_in1 d_out0 d_out1 d_AE0 d_AE1 : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hd_in0 : 0 < d_in0) (hd_in1 : 0 < d_in1)
    (hd_out0 : 0 < d_out0) (hd_out1 : 0 < d_out1)
    (hd_AE0 : 0 < d_AE0) (hd_AE1 : 0 < d_AE1)
    (hAE0_le : d_AE0 ≤ d_in0) (hAE1_le : d_AE1 ≤ d_in1)
    (hE_le : ‖E‖ ≤ min T (min d_AE0 d_AE1)) (hlen : |x₁ - x₀| ≤ T)
    (hin0 : ∀ i : ι, d_in0 ≤ |x₀ - hA.eigenvalues i|)
    (hin1 : ∀ i : ι, d_in1 ≤ |x₁ - hA.eigenvalues i|)
    (hout0 : ∀ j ∉ I_r, d_out0 ≤ |x₀ - hA.eigenvalues₀ j|)
    (hout1 : ∀ j ∉ I_r, d_out1 ≤ |x₁ - hA.eigenvalues₀ j|)
    (hAE0 : ∀ i : ι, d_AE0 ≤ |x₀ - (hA.add hE).eigenvalues i|)
    (hAE1 : ∀ i : ι, d_AE1 ≤ |x₁ - (hA.add hE).eigenvalues i|) :
    ‖rectContourIntegral (secondOrderRemainder A E) x₀ x₁ T‖ ≤
      contourF1 A (specProj hA I_r * E * specProj hA I_r) x₀ x₁ T +
      ‖E‖ ^ 2 / (|x₀| * d_out0 * d_AE0) +
      ‖E‖ ^ 2 / (|x₁| * d_out1 * d_AE1) +
      2 * ‖E‖ ^ 2 / (π * T ^ 3) := by
  let S := frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
    ((x₁ : ℂ) + (T : ℂ) * Complex.I))
  let E₀ := specProj hA I_r * E * specProj hA I_r; let E₁ := E - E₀
  have hz_ne0 := frontier_ne_zero hx hT h0
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ h0 ⟨h.le, h ▸ hx.le⟩
  have hx₁_ne : x₁ ≠ 0 := fun h ↦ h0 ⟨h ▸ hx.le, h.symm.le⟩
  have hbd (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (d0 d1 : ℝ) (hd0 : 0 < d0) (hd1 : 0 < d1)
      (h0d : ∀ i : ι, d0 ≤ |x₀ - hM.eigenvalues i|)
      (h1d : ∀ i : ι, d1 ≤ |x₁ - hM.eigenvalues i|) :
      (∀ z ∈ S, ∀ i : ι, min T (min d0 d1) ≤ ‖z - (hM.eigenvalues i : ℂ)‖) ∧
      (∀ z ∈ S, ∀ i : ι, z ≠ (hM.eigenvalues i : ℂ)) := by
    have hmin : ∀ z ∈ S, ∀ i : ι, min T (min d0 d1) ≤ ‖z - (hM.eigenvalues i : ℂ)‖ := by
      intro z hz i
      rw [mem_frontier_rect_iff hx.le hT.le] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · have him_eq : |z.im| = T := by simp [him, abs_of_pos hT]
        exact (min_le_left _ _).trans (by
          simpa [him_eq] using Complex.abs_im_le_norm (z - (hM.eigenvalues i : ℂ)))
      · have him_eq : |z.im| = T := by simp [him, abs_of_pos hT]
        exact (min_le_left _ _).trans (by
          simpa [him_eq] using Complex.abs_im_le_norm (z - (hM.eigenvalues i : ℂ)))
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans
          ((by simpa only [sub_re, hre, ofReal_re] using h0d i : d0 ≤ |(z - _).re|).trans
            (Complex.abs_re_le_norm _)))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((by simpa only [sub_re, hre, ofReal_re] using h1d i : d1 ≤ |(z - _).re|).trans
            (Complex.abs_re_le_norm _)))
    exact ⟨hmin, fun z hz i heq ↦ by
      have h := hmin z hz i; rw [heq, sub_self, norm_zero] at h
      have : 0 < min T (min d0 d1) := lt_min hT (lt_min hd0 hd1); linarith⟩
  obtain ⟨_, hzA⟩ := hbd A hA d_in0 d_in1 hd_in0 hd_in1 hin0 hin1
  obtain ⟨hzAE_min, hzAE⟩ := hbd (A + E) (hA.add hE) d_AE0 d_AE1 hd_AE0 hd_AE1 hAE0 hAE1
  have hcont_R := continuousOn_complexResolvent hA fun z hz ↦
    notMem_spectrum_toComplex_of_ne_eigenvalues hA (hzA z hz)
  have hcont_RAE := continuousOn_complexResolvent (hA.add hE) fun z hz ↦
    notMem_spectrum_toComplex_of_ne_eigenvalues (hA.add hE) (hzAE z hz)
  let f₀ : ℂ → Matrix ι ι ℂ := fun z ↦
    firstOrderIntegrand A E₀ z * (E.toComplex * complexResolvent (A + E) z)
  let f₁ : ℂ → Matrix ι ι ℂ := fun z ↦ z⁻¹ • (complexResolvent A z * E₁.toComplex *
    complexResolvent A z * E.toComplex * complexResolvent (A + E) z)
  have hcont_fo0 : ContinuousOn (firstOrderIntegrand A E₀) S := by
    rw [show firstOrderIntegrand A E₀ = fun z ↦ z⁻¹ • (complexResolvent A z * E₀.toComplex *
        complexResolvent A z) from funext (firstOrderIntegrand_def A E₀)]
    exact (ContinuousOn.inv₀ continuousOn_id hz_ne0).smul
      ((hcont_R.mul continuousOn_const).mul hcont_R)
  have hcont_f0 : ContinuousOn f₀ S := hcont_fo0.mul (continuousOn_const.mul hcont_RAE)
  have hcont_f1 : ContinuousOn f₁ S := (ContinuousOn.inv₀ continuousOn_id hz_ne0).smul
    ((((hcont_R.mul continuousOn_const).mul hcont_R).mul continuousOn_const).mul hcont_RAE)
  have hsplit : ∀ z, secondOrderRemainder A E z = f₀ z + f₁ z := fun z ↦ by
    have hE_eq : E.toComplex = E₀.toComplex + E₁.toComplex := by
      rw [← Matrix.toComplex_add]; congr 1; dsimp [E₁]; abel
    dsimp only [f₀, f₁]; rw [secondOrderRemainder_def, firstOrderIntegrand_def, smul_mul_assoc]
    have hR_split :
        complexResolvent A z * E.toComplex * complexResolvent A z * E.toComplex *
          complexResolvent (A + E) z =
        complexResolvent A z * E₀.toComplex * complexResolvent A z * E.toComplex *
          complexResolvent (A + E) z +
        complexResolvent A z * E₁.toComplex * complexResolvent A z * E.toComplex *
          complexResolvent (A + E) z := by
      conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [hE_eq]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
    rw [hR_split, smul_add]; simp only [Matrix.mul_assoc]
  rw [show secondOrderRemainder A E = fun z ↦ f₀ z + f₁ z from funext hsplit,
    rectContourIntegral_add hcont_f0 hcont_f1]
  have hf0_le : ‖rectContourIntegral f₀ x₀ x₁ T‖ ≤ contourF1 A E₀ x₀ x₁ T := by
    refine (norm_rectContourIntegral_le hx.le hT.le hcont_f0).trans ?_
    rw [contourF1_def]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∀ z ∈ S, ‖f₀ z‖ ≤ ‖firstOrderIntegrand A E₀ z‖ := fun z hz ↦ by
      have hpos_m : 0 < min T (min d_AE0 d_AE1) := lt_min hT (lt_min hd_AE0 hd_AE1)
      have hboot : ‖E‖ * ‖complexResolvent (A + E) z‖ ≤ 1 :=
        (mul_le_mul hE_le (norm_complexResolvent_le_of_dist_ge (hA.add hE) hpos_m (hzAE_min z hz))
          (norm_nonneg _) hpos_m.le).trans_eq (mul_inv_cancel₀ hpos_m.ne')
      have hf0_sub : ‖f₀ z‖ ≤ ‖firstOrderIntegrand A E₀ z‖ * (‖E‖ * ‖complexResolvent (A + E) z‖) :=
        by rw [← Matrix.l2_opNorm_toComplex E]
           exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
             (norm_nonneg _))
      calc ‖f₀ z‖ ≤ ‖firstOrderIntegrand A E₀ z‖ * (‖E‖ * ‖complexResolvent (A + E) z‖) := hf0_sub
        _ ≤ ‖firstOrderIntegrand A E₀ z‖ * 1 := mul_le_mul_of_nonneg_left hboot (norm_nonneg _)
        _ = ‖firstOrderIntegrand A E₀ z‖ := mul_one _
    have hc1 := hcont_f0.norm; have hc2 := hcont_fo0.norm
    have hvert (x : ℝ) (hxm : x = x₀ ∨ x = x₁) :
        vertArcIntegral (fun z ↦ ‖f₀ z‖) x T ≤
          vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x T := by
      have hsub_u : ∀ t ∈ Set.uIcc (-T) T, ((x : ℂ) + (t : ℂ) * Complex.I) ∈ S := fun t ht ↦ by
        rw [uIcc_of_le (by linarith : -T ≤ T)] at ht; rw [mem_frontier_rect_iff hx.le hT.le]
        exact Or.inr ⟨by simpa using hxm, by simpa using ht⟩
      rw [vertArcIntegral_def, vertArcIntegral_def]
      exact integral_mono_on (μ := volume) (by linarith)
        ((hc1.comp (by fun_prop) hsub_u).intervalIntegrable)
        ((hc2.comp (by fun_prop) hsub_u).intervalIntegrable) fun t ht ↦
          hpt _ (hsub_u t (by rwa [uIcc_of_le (by linarith : -T ≤ T)]))
    have hhor (y : ℝ) (hym : y = -T ∨ y = T) :
        horizArcIntegral (fun z ↦ ‖f₀ z‖) x₀ x₁ y ≤
          horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ y := by
      rw [horizArcIntegral_of_le _ hx.le, horizArcIntegral_of_le _ hx.le]
      have hsub_u : ∀ x ∈ Set.uIcc x₀ x₁, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ S := fun x hxm ↦ by
        rw [uIcc_of_le hx.le] at hxm; rw [mem_frontier_rect_iff hx.le hT.le]
        exact Or.inl ⟨by simpa using hxm, by simpa using hym⟩
      exact integral_mono_on (μ := volume) hx.le
        ((hc1.comp (by fun_prop) hsub_u).intervalIntegrable)
        ((hc2.comp (by fun_prop) hsub_u).intervalIntegrable) fun x hxm ↦
          hpt _ (hsub_u x (by rwa [uIcc_of_le hx.le]))
    rw [rectArcIntegral_def, rectArcIntegral_def]
    linarith [hvert x₀ (Or.inl rfl), hvert x₁ (Or.inr rfl),
      hhor T (Or.inr rfl), hhor (-T) (Or.inl rfl)]
  have hf1_le : ‖rectContourIntegral f₁ x₀ x₁ T‖ ≤
      ‖E‖ ^ 2 / (|x₀| * d_out0 * d_AE0) + ‖E‖ ^ 2 / (|x₁| * d_out1 * d_AE1) +
        2 * ‖E‖ ^ 2 / (π * T ^ 3) := by
    refine (norm_rectContourIntegral_le hx.le hT.le hcont_f1).trans ?_
    have hc1 := hcont_f1.norm
    have hvert_bd (a d_in d_out d_AE : ℝ) (ha_mem : a = x₀ ∨ a = x₁)
        (hd_in : 0 < d_in) (hd_out : 0 < d_out) (hd_AE : 0 < d_AE) (hAE_le : d_AE ≤ d_in)
        (hin_a : ∀ i : ι, d_in ≤ |a - hA.eigenvalues i|)
        (hout_a : ∀ j ∉ I_r, d_out ≤ |a - hA.eigenvalues₀ j|)
        (hAE_a : ∀ i : ι, d_AE ≤ |a - (hA.add hE).eigenvalues i|) :
        (2 * π)⁻¹ * vertArcIntegral (fun z ↦ ‖f₁ z‖) a T ≤ ‖E‖ ^ 2 / (|a| * d_out * d_AE) := by
      have ha_abs : 0 < |a| := abs_pos.mpr (ha_mem.elim (fun h ↦ h ▸ hx₀_ne) (fun h ↦ h ▸ hx₁_ne))
      let maj : ℝ → ℝ := fun t ↦ 2 * ‖E‖ ^ 2 * |a|⁻¹ * d_out⁻¹ * (t ^ 2 + d_AE ^ 2)⁻¹
      have hint1 : IntervalIntegrable (fun t ↦ ‖f₁ ((a : ℂ) + (t : ℂ) * Complex.I)‖)
          volume (-T) T := by
        have hsub : ∀ t ∈ Set.uIcc (-T) T, ((a : ℂ) + (t : ℂ) * Complex.I) ∈ S := fun t ht ↦ by
          rw [uIcc_of_le (by linarith : -T ≤ T)] at ht; rw [mem_frontier_rect_iff hx.le hT.le]
          exact Or.inr ⟨by simpa using ha_mem, by simpa using ht⟩
        exact (hc1.comp (by fun_prop) hsub).intervalIntegrable
      have hint2 : IntervalIntegrable maj volume (-T) T :=
        (continuous_const.mul (Continuous.inv₀ (by fun_prop)
          fun _ ↦ by positivity)).intervalIntegrable (-T) T
      have hpt : ∀ t ∈ Set.Icc (-T) T, ‖f₁ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ maj t := by
        intro t ht
        let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
        have hzS : z ∈ S := by
          rw [mem_frontier_rect_iff hx.le hT.le]
          exact Or.inr ⟨by simpa [z, Complex.add_re] using ha_mem,
            by simpa [z, Complex.add_im] using ht⟩
        have hQ : ‖complexResolvent A z * (specProjCompl hA I_r).toComplex‖ ≤ d_out⁻¹ :=
          (norm_complexResolvent_mul_specProjCompl_le hA I_r hd_out (hzA z hzS) hout_a).trans
            (inv_anti₀ hd_out ((Real.sqrt_sq hd_out.le).symm.trans_le
              (Real.sqrt_le_sqrt (by nlinarith))))
        have hRA : ‖complexResolvent A z‖ ≤ (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ :=
          (norm_complexResolvent_le_of_dist_ge hA (Real.sqrt_pos.mpr (by positivity))
            fun i ↦ norm_z_sub_eig_ge_vert a t d_in (hA.eigenvalues i) hd_in.le (hin_a i)).trans
            (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (by nlinarith [mul_self_le_mul_self hd_AE.le hAE_le])))
        have hRAE : ‖complexResolvent (A + E) z‖ ≤ (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ :=
          (norm_complexResolvent_le_of_dist_ge (hA.add hE) (Real.sqrt_pos.mpr (by positivity))
            fun i ↦ norm_z_sub_eig_ge_vert a t d_AE ((hA.add hE).eigenvalues i)
              hd_AE.le (hAE_a i)).trans
            (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by ring_nf; rfl)))
        have hz_inv : ‖z‖⁻¹ ≤ |a|⁻¹ := inv_anti₀ ha_abs (by
          rw [norm_z_vert_eq a t]; exact (Real.sqrt_sq ha_abs.le).symm.trans_le
            (Real.sqrt_le_sqrt (by nlinarith)))
        calc ‖f₁ z‖ ≤ 2 * ‖E‖ ^ 2 * (‖z‖⁻¹ * ‖complexResolvent A z *
                (specProjCompl hA I_r).toComplex‖ * ‖complexResolvent A z‖ *
                ‖complexResolvent (A + E) z‖) :=
              norm_secondOrderRemainder_E1_pt_le hA (E := E) I_r (hzA z hzS)
          _ ≤ 2 * ‖E‖ ^ 2 * (|a|⁻¹ * d_out⁻¹ * ((Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ *
                (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹)) := by
              have : ‖z‖⁻¹ * ‖complexResolvent A z * (specProjCompl hA I_r).toComplex‖ *
                  ‖complexResolvent A z‖ * ‖complexResolvent (A + E) z‖ ≤
                  |a|⁻¹ * d_out⁻¹ * ((Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ *
                    (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹) := by
                calc _ ≤ |a|⁻¹ * d_out⁻¹ * (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ *
                        (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ := by gcongr
                  _ = _ := by ring
              gcongr
          _ = maj t := by
              have hsq : (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ *
                  (Real.sqrt (t ^ 2 + d_AE ^ 2))⁻¹ = (t ^ 2 + d_AE ^ 2)⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
              rw [hsq]; dsimp only [maj]; ring
      rw [vertArcIntegral_def]
      calc (2 * π)⁻¹ * ∫ t in (-T)..T, ‖f₁ ((a : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (2 * π)⁻¹ * ∫ t in (-T)..T, maj t :=
            mul_le_mul_of_nonneg_left (integral_mono_on (by linarith) hint1 hint2 hpt)
              (by positivity)
        _ = (2 * π)⁻¹ *
              (2 * ‖E‖ ^ 2 * |a|⁻¹ * d_out⁻¹ * ∫ t in (-T)..T, (t ^ 2 + d_AE ^ 2)⁻¹) := by
            dsimp only [maj]; rw [intervalIntegral.integral_const_mul]
        _ ≤ (2 * π)⁻¹ * (2 * ‖E‖ ^ 2 * |a|⁻¹ * d_out⁻¹ * (π / d_AE)) := by
            gcongr; exact integral_inv_sq_add_sq_le_pi_div hd_AE hT.le
        _ = ‖E‖ ^ 2 / (|a| * d_out * d_AE) := by
            field_simp [Real.pi_ne_zero, ha_abs.ne', hd_out.ne', hd_AE.ne']
    have hhor_bd (y : ℝ) (hy_mem : y = -T ∨ y = T) :
        (2 * π)⁻¹ * horizArcIntegral (fun z ↦ ‖f₁ z‖) x₀ x₁ y ≤ ‖E‖ ^ 2 / (π * T ^ 3) := by
      have hy_abs : |y| = T := by rcases hy_mem with rfl | rfl <;> simp [abs_of_pos hT]
      have hy_ne : y ≠ 0 := by rintro rfl; simp at hy_abs; linarith
      have hint1 : IntervalIntegrable (fun x ↦ ‖f₁ ((x : ℂ) + (y : ℂ) * Complex.I)‖)
          volume x₀ x₁ := by
        have hsub : ∀ x ∈ Set.uIcc x₀ x₁, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ S := fun x hx_m ↦ by
          rw [uIcc_of_le hx.le] at hx_m; rw [mem_frontier_rect_iff hx.le hT.le]
          exact Or.inl ⟨by simpa using hx_m, by simpa using hy_mem⟩
        exact (hc1.comp (by fun_prop) hsub).intervalIntegrable
      have hpt : ∀ x ∈ Set.Icc x₀ x₁, ‖f₁ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          2 * ‖E‖ ^ 2 / T ^ 4 := fun x hx_m ↦ by
        let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
        have hzS : z ∈ S := by
          rw [mem_frontier_rect_iff hx.le hT.le]
          exact Or.inl ⟨by simpa [z, Complex.add_re] using hx_m,
            by simpa [z, Complex.add_im] using hy_mem⟩
        have him : z.im = y := by simp [z]
        have hz_inv : ‖z‖⁻¹ ≤ T⁻¹ :=
          inv_anti₀ hT (by simpa [him, hy_abs] using Complex.abs_im_le_norm z)
        have hRA : ‖complexResolvent A z‖ ≤ T⁻¹ :=
          (norm_complexResolvent_le_inv_abs_im hA (him ▸ hy_ne)).trans_eq (by rw [him, hy_abs])
        have hRAE : ‖complexResolvent (A + E) z‖ ≤ T⁻¹ :=
          (norm_complexResolvent_le_inv_abs_im (hA.add hE) (him ▸ hy_ne)).trans_eq
            (by rw [him, hy_abs])
        have hRQ : ‖complexResolvent A z * (specProjCompl hA I_r).toComplex‖ ≤ T⁻¹ := by
          have hm := norm_mul_le (complexResolvent A z) (specProjCompl hA I_r).toComplex
          rw [Matrix.l2_opNorm_toComplex] at hm
          exact hm.trans ((mul_le_mul hRA (l2_opNorm_specProjCompl_le_one hA I_r)
            (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
        calc ‖f₁ z‖ ≤ 2 * ‖E‖ ^ 2 * (‖z‖⁻¹ * ‖complexResolvent A z *
                (specProjCompl hA I_r).toComplex‖ * ‖complexResolvent A z‖ *
                ‖complexResolvent (A + E) z‖) :=
              norm_secondOrderRemainder_E1_pt_le hA (E := E) I_r (hzA z hzS)
          _ ≤ 2 * ‖E‖ ^ 2 * (T⁻¹ * T⁻¹ * T⁻¹ * T⁻¹) := by gcongr
          _ = 2 * ‖E‖ ^ 2 / T ^ 4 := by ring
      rw [horizArcIntegral_of_le _ hx.le]
      have hlen' : x₁ - x₀ ≤ T := by rwa [abs_of_nonneg (sub_nonneg.mpr hx.le)] at hlen
      calc (2 * π)⁻¹ * ∫ x in x₀..x₁, ‖f₁ ((x : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (2 * π)⁻¹ * ∫ _ in x₀..x₁, 2 * ‖E‖ ^ 2 / T ^ 4 :=
            mul_le_mul_of_nonneg_left (integral_mono_on hx.le hint1 intervalIntegrable_const hpt)
              (by positivity)
        _ = (2 * π)⁻¹ * ((x₁ - x₀) * (2 * ‖E‖ ^ 2 / T ^ 4)) := by simp; ring
        _ ≤ (2 * π)⁻¹ * (T * (2 * ‖E‖ ^ 2 / T ^ 4)) := by gcongr
        _ = ‖E‖ ^ 2 / (π * T ^ 3) := by field_simp [Real.pi_ne_zero, hT.ne']
    have hv0 := hvert_bd x₀ d_in0 d_out0 d_AE0 (Or.inl rfl) hd_in0 hd_out0 hd_AE0 hAE0_le
      hin0 hout0 hAE0
    have hv1 := hvert_bd x₁ d_in1 d_out1 d_AE1 (Or.inr rfl) hd_in1 hd_out1 hd_AE1 hAE1_le
      hin1 hout1 hAE1
    have hhT := hhor_bd T (Or.inr rfl); have hhmT := hhor_bd (-T) (Or.inl rfl)
    rw [rectArcIntegral_def]
    calc (2 * π)⁻¹ * (vertArcIntegral (fun z ↦ ‖f₁ z‖) x₀ T +
          horizArcIntegral (fun z ↦ ‖f₁ z‖) x₀ x₁ T +
          vertArcIntegral (fun z ↦ ‖f₁ z‖) x₁ T +
          horizArcIntegral (fun z ↦ ‖f₁ z‖) x₀ x₁ (-T))
        = (2 * π)⁻¹ * vertArcIntegral (fun z ↦ ‖f₁ z‖) x₀ T +
          (2 * π)⁻¹ * horizArcIntegral (fun z ↦ ‖f₁ z‖) x₀ x₁ T +
          (2 * π)⁻¹ * vertArcIntegral (fun z ↦ ‖f₁ z‖) x₁ T +
          (2 * π)⁻¹ * horizArcIntegral (fun z ↦ ‖f₁ z‖) x₀ x₁ (-T) := by ring
      _ ≤ ‖E‖ ^ 2 / (|x₀| * d_out0 * d_AE0) + ‖E‖ ^ 2 / (|x₁| * d_out1 * d_AE1) +
          2 * ‖E‖ ^ 2 / (π * T ^ 3) := by
          have hh2 : 2 * (‖E‖ ^ 2 / (π * T ^ 3)) = 2 * ‖E‖ ^ 2 / (π * T ^ 3) := by ring
          linarith [hv0, hv1, hhT, hhmT, hh2]
  exact (norm_add_le _ _).trans ((add_le_add hf0_le hf1_le).trans_eq (by ring))

/-- Unified single-rectangle contour splitting engine yielding `2 * contourF1 A (P_r E P_r) +
17 * ‖E‖ / (σ_lo * σ_out)` without logarithmic blowup (supporting both `[a₀, a₁]` and `[b₁, b₀]`
edge orientations). -/
theorem norm_rectContourIntegral_diff_spectralDecay_le {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (I_r : Finset (Fin (Fintype.card ι)))
    {x₀ x₁ T σ_lo σ_in σ_out d_in0 d_in1 d_out0 d_out1 d_AE0 d_AE1 σ₁ : ℝ}
    (hx : x₀ < x₁) (hT_eq : T = 2 * σ₁) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (heig_ne0 : ∀ i : ι, hA.eigenvalues i ≠ 0)
    (heig_x0 : ∀ i : ι, hA.eigenvalues i ≠ x₀) (heig_x1 : ∀ i : ι, hA.eigenvalues i ≠ x₁)
    (hsub : Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      x₀ < hA.eigenvalues₀ j ∧ hA.eigenvalues₀ j < x₁) ⊆ I_r)
    (hσ_lo : 0 < σ_lo) (hσ_in : 0 ≤ σ_in) (hσ_out : 0 < σ_out) (hσ₁ : 0 < σ₁)
    (hσ_lo_le : σ_lo ≤ σ₁) (hσ_out_le : σ_out ≤ σ₁) (hdoub : 2 * σ_in ≤ σ_out)
    (hin_bd : ∀ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      x₀ < hA.eigenvalues₀ j ∧ hA.eigenvalues₀ j < x₁),
      σ_lo ≤ |hA.eigenvalues₀ i| ∧ |hA.eigenvalues₀ i| ≤ σ_in)
    (hout_bd : ∀ j ∉ I_r, σ_out ≤ |hA.eigenvalues₀ j|)
    (hd_in0 : 0 < d_in0) (hd_in1 : 0 < d_in1) (hd_out0 : 0 < d_out0) (hd_out1 : 0 < d_out1)
    (hd_AE0 : 0 < d_AE0) (hd_AE1 : 0 < d_AE1)
    (hAE0_le : d_AE0 ≤ d_in0) (hAE1_le : d_AE1 ≤ d_in1)
    (hx₀_abs : σ_lo / 2 ≤ |x₀|) (hx₁_abs : σ_lo / 2 ≤ |x₁|)
    (hE_le_σlo : 4 * ‖E‖ ≤ σ_lo) (hE_le_d0 : ‖E‖ ≤ d_AE0) (hE_le_d1 : ‖E‖ ≤ d_AE1)
    (hAE_orient : (σ_lo / 4 ≤ d_AE0 ∧ σ_out / 2 ≤ d_out0 ∧ σ_out / 4 ≤ d_out1) ∨
      (σ_lo / 4 ≤ d_AE1 ∧ σ_out / 4 ≤ d_out0 ∧ σ_out / 2 ≤ d_out1))
    (hlen : |x₁ - x₀| ≤ T)
    (hin0 : ∀ i : ι, d_in0 ≤ |x₀ - hA.eigenvalues i|)
    (hin1 : ∀ i : ι, d_in1 ≤ |x₁ - hA.eigenvalues i|)
    (hout0 : ∀ j ∉ I_r, d_out0 ≤ |x₀ - hA.eigenvalues₀ j|)
    (hout1 : ∀ j ∉ I_r, d_out1 ≤ |x₁ - hA.eigenvalues₀ j|)
    (hAE0 : ∀ i : ι, d_AE0 ≤ |x₀ - (hA.add hE).eigenvalues i|)
    (hAE1 : ∀ i : ι, d_AE1 ≤ |x₁ - (hA.add hE).eigenvalues i|) :
    ‖rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent (A + E) z) x₀ x₁ T -
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T‖ ≤
      2 * contourF1 A (specProj hA I_r * E * specProj hA I_r) x₀ x₁ T +
        17 * ‖E‖ / (σ_lo * σ_out) := by
  have hT_pos : 0 < T := by linarith
  let S := frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
    ((x₁ : ℂ) + (T : ℂ) * Complex.I))
  have hz_ne0 := frontier_ne_zero hx hT_pos h0
  have hz_ne_A : ∀ z ∈ S, ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ) := fun z hz i heq ↦
    mem_frontier_ne_real hx hT_pos (heig_x0 i) (heig_x1 i) z hz (sub_eq_zero.mpr heq)
  have hz_ne_AE : ∀ z ∈ S, ∀ i : ι, z ≠ ((hA.add hE).eigenvalues i : ℂ) := fun z hz i heq ↦
    mem_frontier_ne_real hx hT_pos
      (fun h ↦ by have h' := hAE0 i; rw [h, sub_self, abs_zero] at h'; linarith)
      (fun h ↦ by have h' := hAE1 i; rw [h, sub_self, abs_zero] at h'; linarith) z hz
      (sub_eq_zero.mpr heq)
  have hcont_RA' := continuousOn_complexResolvent hA fun z hz ↦
    notMem_spectrum_toComplex_of_ne_eigenvalues hA (hz_ne_A z hz)
  have hcont_RAE' := continuousOn_complexResolvent (hA.add hE) fun z hz ↦
    notMem_spectrum_toComplex_of_ne_eigenvalues (hA.add hE) (hz_ne_AE z hz)
  have hcont_RA : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) S :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0).smul hcont_RA'
  have hcont_RAE : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent (A + E) z) S :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0).smul hcont_RAE'
  have hcont_fo := continuousOn_firstOrderIntegrand hA E hx hT_pos h0 heig_x0 heig_x1
  have hcont_so : ContinuousOn (secondOrderRemainder A E) S := by
    rw [show secondOrderRemainder A E = fun z ↦ z⁻¹ • (complexResolvent A z * E.toComplex *
        complexResolvent A z * E.toComplex * complexResolvent (A + E) z) from
      funext (secondOrderRemainder_def A E)]
    exact (ContinuousOn.inv₀ continuousOn_id hz_ne0).smul
      ((((hcont_RA'.mul continuousOn_const).mul hcont_RA').mul continuousOn_const).mul hcont_RAE')
  have hdiff_pt : ∀ z ∈ S, z⁻¹ • complexResolvent (A + E) z - z⁻¹ • complexResolvent A z =
      firstOrderIntegrand A E z + secondOrderRemainder A E z := fun z hz ↦ by
    have huA : IsUnit (z • (1 : Matrix ι ι ℂ) - A.toComplex) := by
      have h := notMem_spectrum_toComplex_of_ne_eigenvalues hA (hz_ne_A z hz)
      rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at h
    have huAE : IsUnit (z • (1 : Matrix ι ι ℂ) - (A + E).toComplex) := by
      have h := notMem_spectrum_toComplex_of_ne_eigenvalues (hA.add hE) (hz_ne_AE z hz)
      rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at h
    rw [← smul_sub, complexResolvent_add_sub_second_order huA huAE, smul_add,
      firstOrderIntegrand_def, secondOrderRemainder_def]
  have hfo := rectContourIntegral_firstOrder_splitting_bound hA (E := E) I_r hx hT_pos h0
    heig_ne0 heig_x0 heig_x1 hsub hσ_lo hσ_in hσ_out hdoub hin_bd hout_bd
  have hso := norm_rectContourIntegral_secondOrderRemainder_le hA hE I_r hx hT_pos h0
    hd_in0 hd_in1 hd_out0 hd_out1 hd_AE0 hd_AE1 hAE0_le hAE1_le
    (le_min (by linarith) (le_min hE_le_d0 hE_le_d1)) hlen hin0 hin1 hout0 hout1 hAE0 hAE1
  have edge_in {x dout dAE : ℝ} (hx : σ_lo / 2 ≤ |x|) (hdo : σ_out / 2 ≤ dout)
      (hda : σ_lo / 4 ≤ dAE) : ‖E‖ ^ 2 / (|x| * dout * dAE) ≤ 4 * ‖E‖ / (σ_lo * σ_out) := by
    have hprod : (σ_lo / 2) * (σ_out / 2) * (σ_lo / 4) ≤ |x| * dout * dAE :=
      mul_le_mul (mul_le_mul hx hdo (by positivity) (abs_nonneg _)) hda
        (by positivity) (mul_nonneg (abs_nonneg _) (by linarith))
    calc ‖E‖ ^ 2 / (|x| * dout * dAE)
        ≤ ‖E‖ ^ 2 / ((σ_lo / 2) * (σ_out / 2) * (σ_lo / 4)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hprod
      _ = 4 * (4 * ‖E‖ / σ_lo) * (‖E‖ / (σ_lo * σ_out)) := by
          field_simp [hσ_lo.ne', hσ_out.ne']; ring
      _ ≤ 4 * 1 * (‖E‖ / (σ_lo * σ_out)) := by gcongr; exact (div_le_one hσ_lo).mpr hE_le_σlo
      _ = 4 * ‖E‖ / (σ_lo * σ_out) := by ring
  have edge_out {x dout dAE : ℝ} (hx : σ_lo / 2 ≤ |x|) (hdo : σ_out / 4 ≤ dout)
      (hda : 0 < dAE) (hEd : ‖E‖ ≤ dAE) :
      ‖E‖ ^ 2 / (|x| * dout * dAE) ≤ 8 * ‖E‖ / (σ_lo * σ_out) := by
    have hprod : (σ_lo / 2) * (σ_out / 4) * dAE ≤ |x| * dout * dAE :=
      mul_le_mul (mul_le_mul hx hdo (by positivity) (abs_nonneg _)) le_rfl
        hda.le (mul_nonneg (abs_nonneg _) (by linarith))
    calc ‖E‖ ^ 2 / (|x| * dout * dAE)
        ≤ ‖E‖ ^ 2 / ((σ_lo / 2) * (σ_out / 4) * dAE) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hprod
      _ = 8 * (‖E‖ / dAE) * (‖E‖ / (σ_lo * σ_out)) := by
          field_simp [hσ_lo.ne', hσ_out.ne', hda.ne']; ring
      _ ≤ 8 * 1 * (‖E‖ / (σ_lo * σ_out)) := by gcongr; exact (div_le_one hda).mpr hEd
      _ = 8 * ‖E‖ / (σ_lo * σ_out) := by ring
  have hrem_edges : ‖E‖ ^ 2 / (|x₀| * d_out0 * d_AE0) + ‖E‖ ^ 2 / (|x₁| * d_out1 * d_AE1) ≤
      12 * ‖E‖ / (σ_lo * σ_out) := by
    rcases hAE_orient with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact (add_le_add (edge_in hx₀_abs h2 h1) (edge_out hx₁_abs h3 hd_AE1 hE_le_d1)).trans_eq
        (by ring)
    · exact (add_le_add (edge_out hx₀_abs h2 hd_AE0 hE_le_d0) (edge_in hx₁_abs h3 h1)).trans_eq
        (by ring)
  have hterm_h : 2 * ‖E‖ ^ 2 / (π * T ^ 3) ≤ ‖E‖ / (σ_lo * σ_out) := by
    have hE_σ1 : 4 * ‖E‖ ≤ σ₁ := hE_le_σlo.trans hσ_lo_le
    have hpi : (1 : ℝ) ≤ 16 * π := by linarith [Real.two_le_pi]
    have hden : σ_lo * σ_out * σ₁ ≤ 16 * π * σ₁ ^ 3 := by
      have hprod : σ_lo * σ_out ≤ σ₁ * σ₁ := mul_le_mul hσ_lo_le hσ_out_le hσ_out.le hσ₁.le
      calc σ_lo * σ_out * σ₁ ≤ (σ₁ * σ₁) * σ₁ := by gcongr
        _ = 1 * σ₁ ^ 3 := by ring
        _ ≤ 16 * π * σ₁ ^ 3 := by gcongr
    calc 2 * ‖E‖ ^ 2 / (π * T ^ 3) = (‖E‖ * ‖E‖) / (4 * π * σ₁ ^ 3) := by rw [hT_eq]; ring
      _ ≤ (‖E‖ * (σ₁ / 4)) / (4 * π * σ₁ ^ 3) := by gcongr; linarith
      _ = ‖E‖ * σ₁ / (16 * π * σ₁ ^ 3) := by ring
      _ ≤ ‖E‖ * σ₁ / (σ_lo * σ_out * σ₁) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = ‖E‖ / (σ_lo * σ_out) := by field_simp [hσ_lo.ne', hσ_out.ne', hσ₁.ne']
  rw [← rectContourIntegral_sub hcont_RAE hcont_RA, rectContourIntegral_congr_frontier hdiff_pt,
    rectContourIntegral_add hcont_fo hcont_so]
  have hfo' : ‖rectContourIntegral (fun z ↦ firstOrderIntegrand A E z) x₀ x₁ T‖ ≤
      contourF1 A (specProj hA I_r * E * specProj hA I_r) x₀ x₁ T + 4 * ‖E‖ / (σ_lo * σ_out) :=
    hfo
  have h17 : 4 * ‖E‖ / (σ_lo * σ_out) + 12 * ‖E‖ / (σ_lo * σ_out) + ‖E‖ / (σ_lo * σ_out) =
      17 * ‖E‖ / (σ_lo * σ_out) := by ring
  exact (norm_add_le _ _).trans (by linarith [hfo', hso, hrem_edges, hterm_h, h17])

/-- Unified single-rectangle bound on `2 * contourF1 A (P_r E P_r) x₀ x₁ (2 * σ₁)` in terms
of `|I_r|^2 * interactionParam` and the inner/outer denominator scales. -/
theorem two_contourF1_PEP_le {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_r : Finset (Fin (Fintype.card ι))) (x₀ x₁ σ₁ d_in0 d_in1 denomAux : ℝ)
    (hx : x₀ ≤ x₁) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁)) (hI_ne : I_r.Nonempty)
    (hσ₁ : 0 < σ₁) (hd_in0 : 0 < d_in0) (hd_in1 : 0 < d_in1) (hdenom : 0 < denomAux)
    (hdenom_le : denomAux ≤ 2 * π * σ₁ ^ 2) (hlen : |x₁ - x₀| ≤ 2 * σ₁)
    (hx0_eig : ∀ i : ι, x₀ ≠ hA.eigenvalues i) (hx1_eig : ∀ i : ι, x₁ ≠ hA.eigenvalues i)
    (hin0 : ∀ i ∈ I_r, d_in0 ≤ |x₀ - hA.eigenvalues₀ i|)
    (hin1 : ∀ i ∈ I_r, d_in1 ≤ |x₁ - hA.eigenvalues₀ i|) :
    let x := interactionParam (eigenbasis₀ hA) E I_r
    2 * contourF1 A (specProj hA I_r * E * specProj hA I_r) x₀ x₁ (2 * σ₁) ≤
      (I_r.card : ℝ) ^ 2 * x / (|x₀| * d_in0) + (I_r.card : ℝ) ^ 2 * x / (|x₁| * d_in1) +
        (I_r.card : ℝ) ^ 2 * x / denomAux := by
  intro x; let E₀ := specProj hA I_r * E * specProj hA I_r
  have hx0_ne : x₀ ≠ 0 := fun h ↦ h0 ⟨h.le, h ▸ hx⟩
  have hx1_ne : x₁ ≠ 0 := fun h ↦ h0 ⟨h ▸ hx, h.symm.le⟩
  have hT : 0 < 2 * σ₁ := by positivity
  have hx0_nn : 0 ≤ x := interactionParam_nonneg _ _ _
  have hcard1 : (1 : ℝ) ≤ (I_r.card : ℝ) := by exact_mod_cast hI_ne.card_pos
  have hM0 := vertFirstOrderM_PEP_le hA E I_r hx0_ne hd_in0 hT.le hx0_eig hin0
  have hM1 := vertFirstOrderM_PEP_le hA E I_r hx1_ne hd_in1 hT.le hx1_eig hin1
  have hN := horizResolventN_le_inv_sq hA hT hlen
  have hE₀ : ‖E₀‖ ≤ (I_r.card : ℝ) * x := l2_opNorm_specProj_mul_mul_specProj_le hA E I_r
  have hhor (y : ℝ) (hy : y ≠ 0) (hyN : horizResolventN A x₀ x₁ y ≤ 1 / (2 * σ₁) ^ 2) :
      horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ y ≤
        (I_r.card : ℝ) * x * (1 / (2 * σ₁) ^ 2) :=
    (horizArcIntegral_firstOrder_le hA E₀ x₀ x₁ hy).trans
      ((mul_le_mul_of_nonneg_left hyN (norm_nonneg E₀)).trans
        (mul_le_mul_of_nonneg_right hE₀ (by positivity)))
  have hm0_pi : π⁻¹ * vertFirstOrderM A E₀ x₀ (2 * σ₁) ≤
      (I_r.card : ℝ) ^ 2 * x / (|x₀| * d_in0) :=
    (mul_le_mul_of_nonneg_left hM0 (by positivity)).trans_eq
      (by dsimp only [x]; field_simp [Real.pi_ne_zero, (abs_pos.mpr hx0_ne).ne', hd_in0.ne'])
  have hm1_pi : π⁻¹ * vertFirstOrderM A E₀ x₁ (2 * σ₁) ≤
      (I_r.card : ℝ) ^ 2 * x / (|x₁| * d_in1) :=
    (mul_le_mul_of_nonneg_left hM1 (by positivity)).trans_eq
      (by dsimp only [x]; field_simp [Real.pi_ne_zero, (abs_pos.mpr hx1_ne).ne', hd_in1.ne'])
  have hhoriz_pi : π⁻¹ * (horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (2 * σ₁) +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (-(2 * σ₁))) ≤
      (I_r.card : ℝ) ^ 2 * x / denomAux := by
    have hcard_sq : (I_r.card : ℝ) ≤ (I_r.card : ℝ) ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ (I_r.card : ℝ) ^ 2 * x := mul_nonneg (sq_nonneg _) hx0_nn
    have hsum_hor : horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (2 * σ₁) +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (-(2 * σ₁)) ≤
        2 * ((I_r.card : ℝ) * x * (1 / (2 * σ₁) ^ 2)) := by
      linarith [hhor (2 * σ₁) hT.ne' hN.1, hhor (-(2 * σ₁)) (neg_ne_zero.mpr hT.ne') hN.2]
    calc π⁻¹ * (_ + _)
        ≤ π⁻¹ * (2 * ((I_r.card : ℝ) * x * (1 / (2 * σ₁) ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_hor (by positivity)
      _ = (I_r.card : ℝ) * x / (2 * π * σ₁ ^ 2) := by field_simp [Real.pi_ne_zero, hσ₁.ne']
      _ ≤ (I_r.card : ℝ) ^ 2 * x / (2 * π * σ₁ ^ 2) := by gcongr
      _ ≤ (I_r.card : ℝ) ^ 2 * x / denomAux := div_le_div_of_nonneg_left hnum_nn hdenom hdenom_le
  rw [contourF1_def, rectArcIntegral_def, ← vertFirstOrderM_def, ← vertFirstOrderM_def]
  have hsplit_eq : 2 * ((2 * π)⁻¹ * (vertFirstOrderM A E₀ x₀ (2 * σ₁) +
      horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (2 * σ₁) +
      vertFirstOrderM A E₀ x₁ (2 * σ₁) +
      horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (-(2 * σ₁)))) =
      π⁻¹ * vertFirstOrderM A E₀ x₀ (2 * σ₁) + π⁻¹ * vertFirstOrderM A E₀ x₁ (2 * σ₁) +
      π⁻¹ * (horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (2 * σ₁) +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E₀ z‖) x₀ x₁ (-(2 * σ₁))) := by
    field_simp [Real.pi_ne_zero]; ring
  dsimp only [E₀] at hm0_pi hm1_pi hhoriz_pi hsplit_eq
  linarith [hm0_pi, hm1_pi, hhoriz_pi, hsplit_eq]

end ContourSplittingBounds

end Papers.arxiv_2510_25571
