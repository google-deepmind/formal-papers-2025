module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.Grids

/-!
# Radon Discretization Weights, Convolutional Operators, Matrices, and Active Index Sets

This module builds on `Papers.«arxiv-2503.03069».Grids` to define and analyze the ray-driven and
pixel-driven weight kernels (`rayWeight`, `pixelWeight`), the full/limited-angle and sparse-angle
convolutional forward and backprojection operators, the piecewise-constant pixel projection
`pixelProjection`, the discrete matrices `convForwardMatrix` and `convBackprojMatrix`, and the
sparse active index sets `activeForwardPixels` and `activeBackprojDetectors`.

## Main declarations

- **Weights**: `rayUpperS`, `rayLowerS`, `rayKappa`, `isHalfPiMultiple`, `rayWeight`,
  `pixelWeight`.
- **Operators and matrices**: `convRadonCubeFn`, `convRadonFn`, `rayRadonCubeFn`, `rayRadonFn`,
  `pixelRadonCubeFn`, `pixelRadonFn`, `convBackprojFn`, `rayBackprojFn`, `pixelBackprojFn`,
  `sparseConvRadonFn`, `sparseConvBackprojFn`, `sparseRayRadonFn`, `sparsePixelRadonFn`,
  `sparseRayBackprojFn`, `sparsePixelBackprojFn`, `pixelProjection`, `convForwardMatrix`,
  `convBackprojMatrix`.
- **Active index sets**: `activeForwardPixels`, `activeBackprojDetectors`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{section_Radon_discretization}`, `\label{equ_def_ray_weight}`,
  `\label{equ_def_pixel_weight}`, `\label{equ_def_convolutional_Radon_transform}`,
  `\label{equ_def_convolution_backprojection}`: weights, convolutional operators, `pixelProjection`,
  `convForwardMatrix`, `convBackprojMatrix`.
- `\label{thm_convergence_sparse_angle}`: sparse-angle convolutional operators.
- `\label{section_numerics}`, `\label{algo:Pixel-Driven-Radon}`,
  `\label{algo:Pixel-Driven-backprojection}`: `activeForwardPixels`, `activeBackprojDetectors`.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section WeightFunctions

/-- Upper ray-driven corner threshold $\overline{s}(\phi) = \frac{\delta_x}{2}
(|\cos\phi| + |\sin\phi|)$. -/
noncomputable def rayUpperS (δx φ : ℝ) : ℝ := (δx / 2) * (|Real.cos φ| + |Real.sin φ|)
/-- Definitional unfolding of `rayUpperS`. -/
lemma rayUpperS_def (δx φ : ℝ) : rayUpperS δx φ = (δx / 2) * (|Real.cos φ| + |Real.sin φ|) := by rfl
/-- Lower ray-driven corner threshold $\underline{s}(\phi) = \frac{\delta_x}{2}
\big| |\cos\phi| - |\sin\phi| \big|$. -/
noncomputable def rayLowerS (δx φ : ℝ) : ℝ := (δx / 2) * |(|Real.cos φ| - |Real.sin φ|)|
/-- Definitional unfolding of `rayLowerS`. -/
lemma rayLowerS_def (δx φ : ℝ) : rayLowerS δx φ = (δx / 2) * |(|Real.cos φ| - |Real.sin φ|)| := by
  rfl
/-- Ray-driven plateau height $\kappa(\phi) = (\max\{|\cos\phi|, |\sin\phi|\})^{-1}$. -/
noncomputable def rayKappa (φ : ℝ) : ℝ := (max |Real.cos φ| |Real.sin φ|)⁻¹
/-- Definitional unfolding of `rayKappa`. -/
lemma rayKappa_def (φ : ℝ) : rayKappa φ = (max |Real.cos φ| |Real.sin φ|)⁻¹ := by rfl

/-- $\max(|\cos\phi|, |\sin\phi|) \ge 1 / \sqrt{2}$ for all $\phi \in \mathbb{R}$. -/
theorem max_abs_cos_sin_ge_inv_sqrt_two (φ : ℝ) :
    (Real.sqrt 2)⁻¹ ≤ max |Real.cos φ| |Real.sin φ| := by
  refine (sq_le_sq₀ (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))).mp ?_
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have h1 : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by simp [sq_abs, Real.cos_sq_add_sin_sq]
  have hc := sq_le_sq' (a := |Real.cos φ|) (b := max |Real.cos φ| |Real.sin φ|)
    (by linarith [abs_nonneg (Real.cos φ), le_max_left |Real.cos φ| |Real.sin φ|]) (le_max_left _ _)
  have hs := sq_le_sq' (a := |Real.sin φ|) (b := max |Real.cos φ| |Real.sin φ|)
    (by linarith [abs_nonneg (Real.sin φ), le_max_right |Real.cos φ| |Real.sin φ|])
    (le_max_right _ _)
  linarith
/-- $\max(|\cos\phi|, |\sin\phi|) > 0$ for all $\phi \in \mathbb{R}$. -/
theorem max_abs_cos_sin_pos (φ : ℝ) : 0 < max |Real.cos φ| |Real.sin φ| :=
  lt_of_lt_of_le (by positivity) (max_abs_cos_sin_ge_inv_sqrt_two φ)
/-- $\kappa(\phi) = \min\{1 / |\cos\phi|, 1 / |\sin\phi|\}$ when $\cos\phi, \sin\phi \ne 0$. -/
theorem rayKappa_eq_min_inv {φ : ℝ} (hc : Real.cos φ ≠ 0) (hs : Real.sin φ ≠ 0) :
    rayKappa φ = min (1 / |Real.cos φ|) (1 / |Real.sin φ|) := by
  rw [rayKappa_def, one_div, one_div]
  rcases le_total |Real.cos φ| |Real.sin φ| with h | h
  · rw [max_eq_right h, min_eq_right (inv_anti₀ (abs_pos.mpr hc) h)]
  · rw [max_eq_left h, min_eq_left (inv_anti₀ (abs_pos.mpr hs) h)]

/-- Predicate asserting that $\phi \in \frac{\pi}{2} \mathbb{Z}$. -/
def isHalfPiMultiple (φ : ℝ) : Prop := ∃ k : ℤ, φ = (k : ℝ) * (Real.pi / 2)
/-- Definitional unfolding of `isHalfPiMultiple`. -/
lemma isHalfPiMultiple_def : isHalfPiMultiple = fun φ ↦ ∃ k : ℤ, φ = (k : ℝ) * (Real.pi / 2) := by
  rfl
/-- Pointwise characterization of `isHalfPiMultiple`. -/
@[simp, grind =] theorem isHalfPiMultiple_iff (φ : ℝ) :
    isHalfPiMultiple φ ↔ ∃ k : ℤ, φ = (k : ℝ) * (Real.pi / 2) := by rfl
/-- $\phi \in \frac{\pi}{2}\mathbb{Z}$ if and only if $\cos\phi = 0$ or $\sin\phi = 0$. -/
theorem isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero (φ : ℝ) :
    isHalfPiMultiple φ ↔ Real.cos φ = 0 ∨ Real.sin φ = 0 := by
  rw [isHalfPiMultiple_iff, Real.cos_eq_zero_iff, Real.sin_eq_zero_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inr ⟨m, by rw [hk]; push_cast; ring⟩
    · exact Or.inl ⟨m, by rw [hk]; push_cast; ring⟩
  · rintro (⟨k, rfl⟩ | ⟨k, h⟩)
    · exact ⟨2 * k + 1, by push_cast; ring⟩
    · exact ⟨2 * k, by rw [← h]; push_cast; ring⟩

/-- At axis-aligned angles $\phi \in \frac{\pi}{2}\mathbb{Z}$, $\kappa(\phi) = 1$. -/
theorem rayKappa_of_isHalfPiMultiple {φ : ℝ} (h : isHalfPiMultiple φ) : rayKappa φ = 1 := by
  rw [rayKappa_def]
  have hsq : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  rcases (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).mp h with hc | hs
  · have h1 : |Real.sin φ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [hc] at hsq; simpa [sq_abs] using hsq)
    rw [hc, abs_zero, h1, max_eq_right zero_le_one, inv_one]
  · have h1 : |Real.cos φ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [hs] at hsq; simpa [sq_abs] using hsq)
    rw [hs, abs_zero, h1, max_eq_left zero_le_one, inv_one]
/-- Lower bound $1 \le \kappa(\phi)$. -/
theorem one_le_rayKappa (φ : ℝ) : 1 ≤ rayKappa φ := by
  rw [rayKappa_def]
  exact (one_le_inv₀ (max_abs_cos_sin_pos φ)).mpr
    (max_le (Real.abs_cos_le_one φ) (Real.abs_sin_le_one φ))
/-- Upper bound $\kappa(\phi) \le \sqrt{2}$. -/
theorem rayKappa_le_sqrt_two (φ : ℝ) : rayKappa φ ≤ Real.sqrt 2 := by
  rw [rayKappa_def]
  exact (inv_anti₀ (by positivity) (max_abs_cos_sin_ge_inv_sqrt_two φ)).trans_eq (inv_inv _)

/-- Ordering $0 \le \underline{s}(\phi) \le \overline{s}(\phi) \le \delta_x / \sqrt{2}$ for
$0 \le \delta_x$. -/
theorem rayLowerS_le_rayUpperS {δx : ℝ} (hδ : 0 ≤ δx) (φ : ℝ) :
    0 ≤ rayLowerS δx φ ∧ rayLowerS δx φ ≤ rayUpperS δx φ ∧ rayUpperS δx φ ≤ δx / Real.sqrt 2 := by
  refine ⟨by rw [rayLowerS_def]; exact mul_nonneg (by linarith) (abs_nonneg _), ?_, ?_⟩
  · rw [rayLowerS_def, rayUpperS_def]; exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [abs_nonneg (Real.cos φ)], by linarith [abs_nonneg (Real.sin φ)]⟩)
      (by linarith)
  · rw [rayUpperS_def]
    have hsum_sq : (|Real.cos φ| + |Real.sin φ|) ^ 2 ≤ 2 := by
      have hsq : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by simp [sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [sq_nonneg (|Real.cos φ| - |Real.sin φ|)]
    have hsum : |Real.cos φ| + |Real.sin φ| ≤ Real.sqrt 2 :=
      Real.sqrt_sq (by positivity : 0 ≤ |Real.cos φ| + |Real.sin φ|) ▸ Real.sqrt_le_sqrt hsum_sq
    refine (mul_le_mul_of_nonneg_left hsum (by linarith)).trans_eq ?_
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; nlinarith [hsq]

/-- Identity $\overline{s}(\phi) - \underline{s}(\phi) = \delta_x \min(|\cos\phi|, |\sin\phi|)$. -/
theorem rayUpperS_sub_rayLowerS (δx φ : ℝ) :
    rayUpperS δx φ - rayLowerS δx φ = δx * min |Real.cos φ| |Real.sin φ| := by
  rw [rayUpperS_def, rayLowerS_def]
  rcases le_total |Real.cos φ| |Real.sin φ| with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Identity $\overline{s}(\phi) + \underline{s}(\phi) = \delta_x \max(|\cos\phi|, |\sin\phi|)$. -/
theorem rayUpperS_add_rayLowerS (δx φ : ℝ) :
    rayUpperS δx φ + rayLowerS δx φ = δx * max |Real.cos φ| |Real.sin φ| := by
  rw [rayUpperS_def, rayLowerS_def]
  rcases le_total |Real.cos φ| |Real.sin φ| with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Ray-driven trapezoidal weight function $\omega^{\mathrm{rd}}_{\delta_x}(\phi, t)$. -/
noncomputable def rayWeight (δx φ t : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  (1 / δx) * if |t| < rayLowerS δx φ then rayKappa φ
    else if |t| < rayUpperS δx φ then (rayUpperS δx φ - |t|) / (δx * |Real.cos φ * Real.sin φ|)
    else if isHalfPiMultiple φ ∧ |t| = rayUpperS δx φ then 1 / 2 else 0
/-- Definitional unfolding of `rayWeight`. -/
lemma rayWeight_def (δx φ : ℝ) : rayWeight δx φ = fun t ↦
    let _ := Classical.propDecidable
    (1 / δx) * if |t| < rayLowerS δx φ then rayKappa φ
      else if |t| < rayUpperS δx φ then (rayUpperS δx φ - |t|) / (δx * |Real.cos φ * Real.sin φ|)
      else if isHalfPiMultiple φ ∧ |t| = rayUpperS δx φ then 1 / 2 else 0 := by rfl
/-- Pointwise evaluation of `rayWeight`. -/
@[simp, grind =] theorem rayWeight_apply (δx φ t : ℝ) : rayWeight δx φ t =
    let _ := Classical.propDecidable
    (1 / δx) * if |t| < rayLowerS δx φ then rayKappa φ
      else if |t| < rayUpperS δx φ then (rayUpperS δx φ - |t|) / (δx * |Real.cos φ * Real.sin φ|)
      else if isHalfPiMultiple φ ∧ |t| = rayUpperS δx φ then 1 / 2 else 0 := by rfl

/-- Nonnegativity of `rayWeight δx φ t` when `0 < δx`. -/
theorem rayWeight_nonneg {δx : ℝ} (hδ : 0 < δx) (φ t : ℝ) : 0 ≤ rayWeight δx φ t := by
  classical
  rw [rayWeight_apply]; refine mul_nonneg (by positivity) ?_
  split_ifs with h1 h2 h3
  · exact (one_le_rayKappa φ).trans' zero_le_one
  · exact div_nonneg (sub_nonneg.mpr h2.le) (by positivity)
  · norm_num
  · exact le_rfl

/-- Evenness of `rayWeight`: $\omega^{\mathrm{rd}}_{\delta_x}(\phi, -t) =
\omega^{\mathrm{rd}}_{\delta_x}(\phi, t)$. -/
theorem rayWeight_neg (δx φ t : ℝ) : rayWeight δx φ (-t) = rayWeight δx φ t := by
  simp only [rayWeight_apply]; rw [abs_neg]

/-- Vanishing outside $[-\overline{s}(\phi), \overline{s}(\phi)]$. -/
theorem rayWeight_eq_zero_of_gt_rayUpperS {δx : ℝ} (hδ : 0 < δx) (φ t : ℝ)
    (ht : rayUpperS δx φ < |t|) : rayWeight δx φ t = 0 := by
  classical
  rw [rayWeight_apply]
  have h1 : ¬ |t| < rayLowerS δx φ :=
    not_lt.mpr (((rayLowerS_le_rayUpperS hδ.le φ).2.1).trans ht.le)
  have h2 : ¬ |t| < rayUpperS δx φ := not_lt.mpr ht.le
  have h3 : ¬ (isHalfPiMultiple φ ∧ |t| = rayUpperS δx φ) := fun ⟨_, heq⟩ ↦ ht.ne' heq
  split_ifs; exact mul_zero _

/-- Vanishing outside $[-\delta_x/\sqrt{2}, \delta_x/\sqrt{2}]$. -/
theorem rayWeight_eq_zero_of_gt_div_sqrt_two {δx : ℝ} (hδ : 0 < δx) (φ t : ℝ)
    (ht : δx / Real.sqrt 2 < |t|) : rayWeight δx φ t = 0 :=
  rayWeight_eq_zero_of_gt_rayUpperS hδ φ t ((rayLowerS_le_rayUpperS hδ.le φ).2.2.trans_lt ht)

/-- For non-axis-aligned angles $\phi \notin \frac{\pi}{2}\mathbb{Z}$, `rayWeight` also vanishes at
$|t| = \overline{s}(\phi)$. -/
theorem rayWeight_eq_zero_of_ge_rayUpperS_of_not_isHalfPiMultiple {δx : ℝ} (hδ : 0 < δx)
    {φ : ℝ} (hφ : ¬ isHalfPiMultiple φ) (t : ℝ) (ht : rayUpperS δx φ ≤ |t|) :
    rayWeight δx φ t = 0 := by
  classical
  rw [rayWeight_apply]
  have h1 : ¬ |t| < rayLowerS δx φ := not_lt.mpr (((rayLowerS_le_rayUpperS hδ.le φ).2.1).trans ht)
  have h2 : ¬ |t| < rayUpperS δx φ := not_lt.mpr ht
  have h3 : ¬ (isHalfPiMultiple φ ∧ |t| = rayUpperS δx φ) := fun ⟨hm, _⟩ ↦ hφ hm
  split_ifs; exact mul_zero _

private lemma rayLowerS_eq_rayUpperS_of_isHalfPiMultiple {δx φ : ℝ}
    (h : isHalfPiMultiple φ) : rayLowerS δx φ = rayUpperS δx φ := by
  rw [rayLowerS_def, rayUpperS_def]
  rcases (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).mp h with hc | hs
  · rw [hc, abs_zero, zero_sub, abs_neg, abs_abs, zero_add]
  · rw [hs, abs_zero, sub_zero, abs_abs, add_zero]

private lemma rayWeight_slope_le_rayKappa {δx : ℝ} (hδ : 0 < δx) {φ s : ℝ}
    (hs1 : rayLowerS δx φ ≤ s) (hs2 : s < rayUpperS δx φ) :
    (rayUpperS δx φ - s) / (δx * |Real.cos φ * Real.sin φ|) ≤ rayKappa φ := by
  have hcs_ne : Real.cos φ ≠ 0 ∧ Real.sin φ ≠ 0 := by
    have hnot : ¬ isHalfPiMultiple φ := fun hhp ↦ by
      linarith [rayLowerS_eq_rayUpperS_of_isHalfPiMultiple (δx := δx) hhp]
    have := (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).not.mp hnot; tauto
  have hca := abs_pos.mpr hcs_ne.1; have hsa := abs_pos.mpr hcs_ne.2
  refine (div_le_div_of_nonneg_right (sub_le_sub_left hs1 _) (by positivity)).trans_eq ?_
  rw [rayUpperS_sub_rayLowerS, abs_mul, rayKappa_eq_min_inv hcs_ne.1 hcs_ne.2, one_div, one_div]
  rcases le_total |Real.cos φ| |Real.sin φ| with h | h
  · rw [min_eq_left h, min_eq_right (inv_anti₀ hca h)]; field_simp
  · rw [min_eq_right h, min_eq_left (inv_anti₀ hsa h)]; field_simp

/-- Uniform bound $\omega^{\mathrm{rd}}_{\delta_x}(\phi, t) \le \sqrt{2} / \delta_x$. -/
theorem rayWeight_le_sqrt_two_div {δx : ℝ} (hδ : 0 < δx) (φ t : ℝ) :
    rayWeight δx φ t ≤ Real.sqrt 2 / δx := by
  classical
  rw [rayWeight_apply, div_eq_mul_inv (Real.sqrt 2) δx, mul_comm (Real.sqrt 2) δx⁻¹, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with h1 h2 h3
  · exact rayKappa_le_sqrt_two φ
  · exact (rayWeight_slope_le_rayKappa hδ (le_of_not_gt h1) h2).trans (rayKappa_le_sqrt_two φ)
  · exact le_trans (by norm_num) (Real.one_le_sqrt.mpr (by norm_num))
  · exact Real.sqrt_nonneg 2

/-- For $0 < \delta_x$, `t ↦ rayWeight δx φ t` is antitone on $[0, \infty)$. -/
theorem antitoneOn_rayWeight_Ici {δx : ℝ} (hδ : 0 < δx) (φ : ℝ) :
    AntitoneOn (rayWeight δx φ) (Set.Ici 0) := by
  classical
  intro t₁ ht₁ t₂ ht₂ hle
  have habs : |t₁| ≤ |t₂| := by rwa [abs_of_nonneg ht₁, abs_of_nonneg ht₂]
  rw [rayWeight_apply, rayWeight_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with h2_1 h1_1 h1_2 h1_3 h2_2 h1_1' h1_2' h1_3' h2_3 h1_1'' h1_2'' h1_3''
    <;> try linarith
  · exact rayWeight_slope_le_rayKappa hδ (not_lt.mp h2_1) (by assumption)
  · exact div_le_div_of_nonneg_right (sub_le_sub_left habs _) (by positivity)
  · exact (one_le_rayKappa φ).trans' (by norm_num)
  · linarith [rayLowerS_eq_rayUpperS_of_isHalfPiMultiple (δx := δx) h2_3.1]
  · exact absurd ⟨h2_3.1, (le_antisymm habs (by linarith [not_lt.mp h2_2, h2_3.2])).trans h2_3.2⟩
      h1_3''
  · exact (one_le_rayKappa φ).trans' zero_le_one
  · exact div_nonneg (sub_nonneg.mpr (le_of_lt (by assumption))) (by positivity)

/-- Pixel-driven hat weight function $\omega^{\mathrm{pd}}_{\delta_s}(t) =
\frac{1}{\delta_s^2} \max\{\delta_s - |t|, 0\}$. -/
noncomputable def pixelWeight (δs t : ℝ) : ℝ := (1 / δs ^ 2) * max (δs - |t|) 0
/-- Definitional unfolding of `pixelWeight`. -/
lemma pixelWeight_def (δs : ℝ) : pixelWeight δs = fun t ↦ (1 / δs ^ 2) * max (δs - |t|) 0 := by rfl
/-- Pointwise evaluation of `pixelWeight`. -/
@[simp, grind =] theorem pixelWeight_apply (δs t : ℝ) :
    pixelWeight δs t = (1 / δs ^ 2) * max (δs - |t|) 0 := by rfl

/-- Nonnegativity of `pixelWeight`. -/
theorem pixelWeight_nonneg (δs t : ℝ) : 0 ≤ pixelWeight δs t := by
  rw [pixelWeight_apply]; exact mul_nonneg (by positivity) (le_max_right _ _)
/-- Evenness `pixelWeight δs (-t) = pixelWeight δs t`. -/
theorem pixelWeight_neg (δs t : ℝ) : pixelWeight δs (-t) = pixelWeight δs t := by
  simp only [pixelWeight_apply, abs_neg]
/-- Value at zero `pixelWeight δs 0 = 1 / δs` when `0 < δs`. -/
theorem pixelWeight_zero {δs : ℝ} (hδ : 0 < δs) : pixelWeight δs 0 = 1 / δs := by
  rw [pixelWeight_apply, abs_zero, sub_zero, max_eq_left hδ.le]; field_simp

/-- Support characterization `pixelWeight δs t ≠ 0 ↔ |t| < δs` when `0 < δs`. -/
theorem pixelWeight_ne_zero_iff {δs : ℝ} (hδ : 0 < δs) (t : ℝ) :
    pixelWeight δs t ≠ 0 ↔ |t| < δs := by
  rw [pixelWeight_apply, mul_ne_zero_iff, and_iff_right (by positivity),
    ne_iff_lt_or_gt, or_iff_right (not_lt.mpr (le_max_right _ _)), lt_max_iff,
    or_iff_left (lt_irrefl _), sub_pos]
/-- Vanishing characterization `pixelWeight δs t = 0 ↔ δs ≤ |t|` when `0 < δs`. -/
theorem pixelWeight_eq_zero_iff {δs : ℝ} (hδ : 0 < δs) (t : ℝ) :
    pixelWeight δs t = 0 ↔ δs ≤ |t| := by
  simpa only [not_not, not_lt] using (pixelWeight_ne_zero_iff hδ t).not
/-- Upper bound `pixelWeight δs t ≤ 1 / δs` when `0 < δs`. -/
theorem pixelWeight_le_inv {δs : ℝ} (hδ : 0 < δs) (t : ℝ) : pixelWeight δs t ≤ 1 / δs := by
  rw [pixelWeight_apply]
  refine (mul_le_mul_of_nonneg_left
    (max_le (sub_le_self _ (abs_nonneg _)) hδ.le) (by positivity)).trans_eq (by field_simp)

/-- Lipschitz bound `|pixelWeight δs t₁ - pixelWeight δs t₂| ≤ (1 / δs ^ 2) * |t₁ - t₂|`. -/
theorem abs_pixelWeight_sub_le (δs t₁ t₂ : ℝ) :
    |pixelWeight δs t₁ - pixelWeight δs t₂| ≤ (1 / δs ^ 2) * |t₁ - t₂| := by
  rw [pixelWeight_apply, pixelWeight_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / δs ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |t₂| - |t₁| ≤ |t₁ - t₂| := abs_sub_comm t₁ t₂ ▸ abs_sub_abs_le_abs_sub t₂ t₁
  have h2 : |t₁| - |t₂| ≤ |t₁ - t₂| := abs_sub_abs_le_abs_sub t₁ t₂
  have h3 : max (δs - |t₁|) 0 - max (δs - |t₂|) 0 ≤ |t₁ - t₂| := sub_le_iff_le_add.mpr
    (max_le (by linarith [le_max_left (δs - |t₂|) 0])
      (by linarith [le_max_right (δs - |t₂|) 0, abs_nonneg (t₁ - t₂)]))
  have h4 : max (δs - |t₂|) 0 - max (δs - |t₁|) 0 ≤ |t₁ - t₂| := sub_le_iff_le_add.mpr
    (max_le (by linarith [le_max_left (δs - |t₁|) 0])
      (by linarith [le_max_right (δs - |t₁|) 0, abs_nonneg (t₁ - t₂)]))
  exact abs_le.mpr ⟨by linarith, h3⟩

/-- `t ↦ pixelWeight δs t` is antitone on $[0, \infty)$. -/
theorem antitoneOn_pixelWeight_Ici (δs : ℝ) : AntitoneOn (pixelWeight δs) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle; rw [pixelWeight_apply, pixelWeight_apply]
  refine mul_le_mul_of_nonneg_left (max_le_max_right 0 ?_) (by positivity)
  rw [abs_of_nonneg ht₁, abs_of_nonneg ht₂]; linarith

end WeightFunctions

section Operators

variable {a b : ℝ} (G : LimitedAngleGrid a b)

/-- Cube-domain convolutional Radon transform on $[-1, 1]^2$. -/
noncomputable def convRadonCubeFn (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  fun ps ↦ ∑ q : Fin G.nphi, ∑ p : Fin G.ns, G.sinogramBasis q p ps * ∑ i : Fin G.nx,
    ∑ j : Fin G.nx, ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
      G.detectorCenter p) * ∫ x in pixelSquare G.nx i j, f x
/-- Definitional unfolding of `convRadonCubeFn`. -/
lemma convRadonCubeFn_def (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    convRadonCubeFn G ω f = fun ps ↦ ∑ q : Fin G.nphi, ∑ p : Fin G.ns, G.sinogramBasis q p ps *
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p) * ∫ x in pixelSquare G.nx i j, f x := by rfl
/-- Pointwise evaluation of `convRadonCubeFn`. -/
@[simp, grind =] theorem convRadonCubeFn_apply (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    convRadonCubeFn G ω f ps = ∑ q : Fin G.nphi, ∑ p : Fin G.ns, G.sinogramBasis q p ps *
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p) * ∫ x in pixelSquare G.nx i j, f x := by rfl

/-- Domain-extended convolutional Radon transform for functions on $\Omega = B(0, 1)$. -/
noncomputable def convRadonFn (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  convRadonCubeFn G ω (Set.indicator radonSpatialDomain f)
/-- Definitional unfolding of `convRadonFn`. -/
lemma convRadonFn_def (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    convRadonFn G ω f = convRadonCubeFn G ω (Set.indicator radonSpatialDomain f) := by rfl
/-- Pointwise evaluation of `convRadonFn`. -/
@[simp, grind =] theorem convRadonFn_apply (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ps : ℝ × ℝ) :
    convRadonFn G ω f ps = convRadonCubeFn G ω (Set.indicator radonSpatialDomain f) ps := by rfl

/-- When $f$ vanishes outside $\Omega$, `convRadonFn G ω f` agrees with `convRadonCubeFn G ω f`. -/
theorem convRadonFn_eq_convRadonCubeFn_of_support (ω : ℝ → ℝ → ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ x ∉ radonSpatialDomain, f x = 0) :
    convRadonFn G ω f = convRadonCubeFn G ω f := by
  have hind : Set.indicator radonSpatialDomain f = f := by
    ext x; by_cases hx : x ∈ radonSpatialDomain
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hf x hx]
  rw [convRadonFn_def, hind]

/-- Cube-domain ray-driven Radon transform $\mathcal{R}_\delta^{\mathrm{rd}}$ on $[-1, 1]^2$. -/
noncomputable def rayRadonCubeFn (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  convRadonCubeFn G (rayWeight G.deltaX) f
/-- Definitional unfolding of `rayRadonCubeFn`. -/
lemma rayRadonCubeFn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    rayRadonCubeFn G f = convRadonCubeFn G (rayWeight G.deltaX) f := by rfl
/-- Pointwise evaluation of `rayRadonCubeFn`. -/
@[simp, grind =] theorem rayRadonCubeFn_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    rayRadonCubeFn G f ps = convRadonCubeFn G (rayWeight G.deltaX) f ps := by rfl
/-- Ray-driven Radon transform $\mathcal{R}_\delta^{\mathrm{rd}}$ for functions on $\Omega$. -/
noncomputable def rayRadonFn (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  convRadonFn G (rayWeight G.deltaX) f
/-- Definitional unfolding of `rayRadonFn`. -/
lemma rayRadonFn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    rayRadonFn G f = convRadonFn G (rayWeight G.deltaX) f := by rfl
/-- Pointwise evaluation of `rayRadonFn`. -/
@[simp, grind =] theorem rayRadonFn_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    rayRadonFn G f ps = convRadonFn G (rayWeight G.deltaX) f ps := by rfl
/-- Cube-domain pixel-driven Radon transform $\mathcal{R}_\delta^{\mathrm{pd}}$ on $[-1, 1]^2$. -/
noncomputable def pixelRadonCubeFn (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  convRadonCubeFn G (fun _ t ↦ pixelWeight G.deltaS t) f
/-- Definitional unfolding of `pixelRadonCubeFn`. -/
lemma pixelRadonCubeFn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pixelRadonCubeFn G f = convRadonCubeFn G (fun _ t ↦ pixelWeight G.deltaS t) f := by rfl
/-- Pointwise evaluation of `pixelRadonCubeFn`. -/
@[simp, grind =] theorem pixelRadonCubeFn_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    pixelRadonCubeFn G f ps = convRadonCubeFn G (fun _ t ↦ pixelWeight G.deltaS t) f ps := by rfl
/-- Pixel-driven Radon transform $\mathcal{R}_\delta^{\mathrm{pd}}$ for functions on $\Omega$. -/
noncomputable def pixelRadonFn (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  convRadonFn G (fun _ t ↦ pixelWeight G.deltaS t) f
/-- Definitional unfolding of `pixelRadonFn`. -/
lemma pixelRadonFn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pixelRadonFn G f = convRadonFn G (fun _ t ↦ pixelWeight G.deltaS t) f := by rfl
/-- Pointwise evaluation of `pixelRadonFn`. -/
@[simp, grind =] theorem pixelRadonFn_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    pixelRadonFn G f ps = convRadonFn G (fun _ t ↦ pixelWeight G.deltaS t) f ps := by rfl

/-- Convolutional backprojection operator $[\mathcal{R}_\delta^{\omega*} g](x)$. -/
noncomputable def convBackprojFn (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x * ∑ q : Fin G.nphi,
    ∑ p : Fin G.ns, ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
      G.detectorCenter p) * ∫ ps in G.sinogramCell q p, g ps
/-- Definitional unfolding of `convBackprojFn`. -/
lemma convBackprojFn_def (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    convBackprojFn G ω g = fun x ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x *
      ∑ q : Fin G.nphi, ∑ p : Fin G.ns, ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p) * ∫ ps in G.sinogramCell q p, g ps := by rfl
/-- Pointwise evaluation of `convBackprojFn`. -/
@[simp, grind =] theorem convBackprojFn_apply (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    convBackprojFn G ω g x = ∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x *
      ∑ q : Fin G.nphi, ∑ p : Fin G.ns, ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p) * ∫ ps in G.sinogramCell q p, g ps := by rfl

/-- Integration over $\Phi_q \times S_p$ with respect to ambient Lebesgue measure agrees with
integration against `volume.restrict (limitedSinogramDomain a b)`. -/
theorem setIntegral_sinogramCell_eq_restrict (q : Fin G.nphi) (p : Fin G.ns) (g : ℝ × ℝ → ℝ) :
    ∫ ps in G.sinogramCell q p, g ps =
      ∫ ps in G.sinogramCell q p, g ps ∂(volume.restrict (limitedSinogramDomain a b)) := by
  rw [Measure.restrict_restrict (G.measurableSet_sinogramCell q p)]
  refine setIntegral_congr_set (ae_eq_set.mpr
    ⟨measure_mono_null (t := Set.Ico a b ×ˢ {(-1 : ℝ)}) ?_ ?_,
      by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]⟩)
  · rintro ⟨φ, s⟩ ⟨hmem, hnot⟩
    rw [LimitedAngleGrid.mem_sinogramCell_iff] at hmem
    have hφ' : φ ∈ Set.Ico a b := G.iUnion_angleCell ▸ Set.mem_iUnion.mpr ⟨q, hmem.1⟩
    have hs' : s ∈ Set.Ico (-1) 1 := G.iUnion_detectorCell ▸ Set.mem_iUnion.mpr ⟨p, hmem.2⟩
    refine ⟨hφ', ?_⟩; by_contra hsne
    exact hnot ⟨(LimitedAngleGrid.mem_sinogramCell_iff G q p _).mpr hmem,
      (mem_limitedSinogramDomain_iff a b _).mpr ⟨hφ', lt_of_le_of_ne hs'.1 (Ne.symm hsne), hs'.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Ray-driven backprojection $\mathcal{R}_\delta^{\mathrm{rd}*}$. -/
noncomputable def rayBackprojFn (g : ℝ × ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  convBackprojFn G (rayWeight G.deltaX) g
/-- Definitional unfolding of `rayBackprojFn`. -/
lemma rayBackprojFn_def (g : ℝ × ℝ → ℝ) :
    rayBackprojFn G g = convBackprojFn G (rayWeight G.deltaX) g := by rfl
/-- Pointwise evaluation of `rayBackprojFn`. -/
@[simp, grind =] theorem rayBackprojFn_apply (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rayBackprojFn G g x = convBackprojFn G (rayWeight G.deltaX) g x := by rfl
/-- Pixel-driven backprojection $\mathcal{R}_\delta^{\mathrm{pd}*}$. -/
noncomputable def pixelBackprojFn (g : ℝ × ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  convBackprojFn G (fun _ t ↦ pixelWeight G.deltaS t) g
/-- Definitional unfolding of `pixelBackprojFn`. -/
lemma pixelBackprojFn_def (g : ℝ × ℝ → ℝ) :
    pixelBackprojFn G g = convBackprojFn G (fun _ t ↦ pixelWeight G.deltaS t) g := by rfl
/-- Pointwise evaluation of `pixelBackprojFn`. -/
@[simp, grind =] theorem pixelBackprojFn_apply (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pixelBackprojFn G g x = convBackprojFn G (fun _ t ↦ pixelWeight G.deltaS t) g x := by rfl
end Operators

section SparseOperators
variable {F : SparseAngleSet} (G : SparseAngleGrid F)

/-- Sparse-angle convolutional forward operator $\mathcal{R}_{\delta, \mathbb{F}}^{\omega}$. -/
noncomputable def sparseConvRadonFn (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  fun ps ↦ ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
    Set.indicator ({F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1)) 1 ps *
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
        G.toSinogramGrid.detectorCenter p) *
        ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x
/-- Definitional unfolding of `sparseConvRadonFn`. -/
lemma sparseConvRadonFn_def (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sparseConvRadonFn G ω f = fun ps ↦ ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
      Set.indicator ({F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1)) 1 ps *
        ∑ i : Fin G.nx, ∑ j : Fin G.nx, ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
          G.toSinogramGrid.detectorCenter p) *
          ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x := by rfl
/-- Pointwise evaluation of `sparseConvRadonFn`. -/
@[simp, grind =] theorem sparseConvRadonFn_apply (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    sparseConvRadonFn G ω f ps = ∑ q : Fin F.nphi, ∑ p : Fin G.ns,
      Set.indicator ({F.phi q} ×ˢ (G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1)) 1 ps *
        ∑ i : Fin G.nx, ∑ j : Fin G.nx, ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
          G.toSinogramGrid.detectorCenter p) *
          ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x := by rfl
/-- Sparse-angle convolutional backprojection $\mathcal{R}_{\delta, \mathbb{F}}^{\omega*}$. -/
noncomputable def sparseConvBackprojFn (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x * ∑ q : Fin F.nphi,
    ∑ p : Fin G.ns, ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
      G.toSinogramGrid.detectorCenter p) * (F.angleCellLength q *
        ∫ s in G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s))
/-- Definitional unfolding of `sparseConvBackprojFn`. -/
lemma sparseConvBackprojFn_def (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    sparseConvBackprojFn G ω g = fun x ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x *
      ∑ q : Fin F.nphi, ∑ p : Fin G.ns, ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
        G.toSinogramGrid.detectorCenter p) * (F.angleCellLength q *
          ∫ s in G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s)) := by rfl
/-- Pointwise evaluation of `sparseConvBackprojFn`. -/
@[simp, grind =] theorem sparseConvBackprojFn_apply (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sparseConvBackprojFn G ω g x = ∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x *
      ∑ q : Fin F.nphi, ∑ p : Fin G.ns, ω (F.phi q) (⟪pixelCenter G.nx i j, radonDir (F.phi q)⟫_ℝ -
        G.toSinogramGrid.detectorCenter p) * (F.angleCellLength q *
          ∫ s in G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1, g (F.phi q, s)) := by rfl
/-- Sparse-angle ray-driven Radon transform $\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{rd}}$. -/
noncomputable def sparseRayRadonFn (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  sparseConvRadonFn G (rayWeight G.toSinogramGrid.deltaX) f
/-- Definitional unfolding of `sparseRayRadonFn`. -/
lemma sparseRayRadonFn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sparseRayRadonFn G f = sparseConvRadonFn G (rayWeight G.toSinogramGrid.deltaX) f := by rfl
/-- Pointwise evaluation of `sparseRayRadonFn`. -/
@[simp, grind =] theorem sparseRayRadonFn_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    sparseRayRadonFn G f ps = sparseConvRadonFn G (rayWeight G.toSinogramGrid.deltaX) f ps := by rfl
/-- Sparse-angle pixel-driven Radon transform $\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{pd}}$. -/
noncomputable def sparsePixelRadonFn (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ × ℝ → ℝ :=
  sparseConvRadonFn G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) f
/-- Definitional unfolding of `sparsePixelRadonFn`. -/
lemma sparsePixelRadonFn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) : sparsePixelRadonFn G f =
    sparseConvRadonFn G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) f := by rfl
/-- Pointwise evaluation of `sparsePixelRadonFn`. -/
@[simp, grind =] theorem sparsePixelRadonFn_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    sparsePixelRadonFn G f ps =
      sparseConvRadonFn G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) f ps := by rfl
/-- Sparse-angle ray-driven backprojection $\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{rd}*}$. -/
noncomputable def sparseRayBackprojFn (g : ℝ × ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  sparseConvBackprojFn G (rayWeight G.toSinogramGrid.deltaX) g
/-- Definitional unfolding of `sparseRayBackprojFn`. -/
lemma sparseRayBackprojFn_def (g : ℝ × ℝ → ℝ) :
    sparseRayBackprojFn G g = sparseConvBackprojFn G (rayWeight G.toSinogramGrid.deltaX) g := by rfl
/-- Pointwise evaluation of `sparseRayBackprojFn`. -/
@[simp, grind =] theorem sparseRayBackprojFn_apply (g : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : sparseRayBackprojFn G g x =
      sparseConvBackprojFn G (rayWeight G.toSinogramGrid.deltaX) g x := by rfl
/-- Sparse-angle pixel-driven backprojection $\mathcal{R}_{\delta, \mathbb{F}}^{\mathrm{pd}*}$. -/
noncomputable def sparsePixelBackprojFn (g : ℝ × ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  sparseConvBackprojFn G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) g
/-- Definitional unfolding of `sparsePixelBackprojFn`. -/
lemma sparsePixelBackprojFn_def (g : ℝ × ℝ → ℝ) : sparsePixelBackprojFn G g =
    sparseConvBackprojFn G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) g := by rfl
/-- Pointwise evaluation of `sparsePixelBackprojFn`. -/
@[simp, grind =] theorem sparsePixelBackprojFn_apply (g : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : sparsePixelBackprojFn G g x =
      sparseConvBackprojFn G (fun _ t ↦ pixelWeight G.toSinogramGrid.deltaS t) g x := by rfl
end SparseOperators

section PixelProjectionAndMatrices

/-- Piecewise-constant pixel projection
$f_\delta = \sum_{i, j} \left(\frac{1}{\delta_x^2} \int_{X_{ij}} f\right) u_{ij} \in U_\delta$. -/
noncomputable def pixelProjection (nx : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ i : Fin nx, ∑ j : Fin nx,
      ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i j, f y) * pixelBasis nx i j x
/-- Definitional unfolding of `pixelProjection`. -/
lemma pixelProjection_def (nx : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : pixelProjection nx f =
    fun x ↦ ∑ i : Fin nx, ∑ j : Fin nx,
      ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i j, f y) * pixelBasis nx i j x := by rfl
/-- Pointwise evaluation of `pixelProjection`. -/
@[simp, grind =] theorem pixelProjection_apply (nx : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : pixelProjection nx f x = ∑ i : Fin nx, ∑ j : Fin nx,
      ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i j, f y) * pixelBasis nx i j x := by rfl

/-- The pixel projection `pixelProjection nx f` belongs to `pixelSpan nx`. -/
theorem pixelProjection_mem_pixelSpan (nx : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pixelProjection nx f ∈ pixelSpan nx := by
  rw [pixelProjection_def, pixelSpan_def]
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin nx, ∑ j : Fin nx,
      ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i j, f y) * pixelBasis nx i j x) =
      ∑ i : Fin nx, ∑ j : Fin nx,
        ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i j, f y) • pixelBasis nx i j := by
    ext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfn]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- Cell averages of `pixelProjection nx f` match those of $f$ on every pixel square $X_{ij}$. -/
theorem setIntegral_pixelProjection_eq {nx : ℕ} (hnx : 0 < nx)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (i j : Fin nx) :
    ∫ x in pixelSquare nx i j, pixelProjection nx f x = ∫ x in pixelSquare nx i j, f x := by
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  have hint_b : ∀ i' j' : Fin nx,
      IntegrableOn (fun x ↦ ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i' j', f y) *
        pixelBasis nx i' j' x) (pixelSquare nx i j) volume := fun i' j' ↦
    (((integrableOn_const (hs := by rw [volume_pixelSquare hnx i j]; exact ENNReal.ofReal_lt_top.ne)
        : IntegrableOn (1 : EuclideanSpace ℝ (Fin 2) → ℝ) _ _).indicator
      (measurableSet_pixelSquare nx i' j')).congr
      (ae_restrict_of_ae (pixelBasis_ae_eq_indicator hnx i' j').symm)).const_mul _
  simp only [pixelProjection_apply]
  rw [integral_finsetSum _ fun i' _ ↦ integrable_finsetSum _ fun j' _ ↦ hint_b i' j']
  simp_rw [integral_finsetSum _ fun j' _ ↦ hint_b _ j']
  have hterm : ∀ i' j' : Fin nx,
      (∫ x in pixelSquare nx i j,
        ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i' j', f y) * pixelBasis nx i' j' x) =
        if (i', j') = (i, j) then ∫ y in pixelSquare nx i j, f y else 0 := fun i' j' ↦ by
    rw [integral_const_mul, integral_congr_ae (ae_restrict_of_ae
      (pixelBasis_ae_eq_indicator hnx i' j'))]
    change _ * ∫ x in pixelSquare nx i j, Set.indicator (pixelSquare nx i' j') (fun _ ↦ (1 : ℝ)) x
      = _
    rw [setIntegral_indicator (measurableSet_pixelSquare nx i' j'), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def]
    by_cases heq : (i', j') = (i, j)
    · simp only [heq, ↓reduceIte]; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      rw [Set.inter_self, volume_pixelSquare hnx, ENNReal.toReal_ofReal (sq_nonneg _)]; field_simp
    · simp only [heq, ↓reduceIte]
      rw [(aeDisjoint_pixelSquare hnx (Ne.symm heq) :
        volume (pixelSquare nx i j ∩ pixelSquare nx i' j') = 0), ENNReal.toReal_zero, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j (fun _ _ hne ↦ by simp [hne]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

variable {a b : ℝ} (G : LimitedAngleGrid a b)
/-- Discrete forward matrix
$A[qp, ij] = \delta_x^2 \, \omega(\phi_q, x_{ij}\cdot\vartheta_q - s_p)$. -/
noncomputable def convForwardMatrix (ω : ℝ → ℝ → ℝ) :
    Matrix (Fin G.nphi × Fin G.ns) (Fin G.nx × Fin G.nx) ℝ := Matrix.of fun qp ij ↦ G.deltaX ^ 2 *
      ω (G.phi qp.1) (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi qp.1)⟫_ℝ - G.detectorCenter qp.2)
/-- Definitional unfolding of `convForwardMatrix`. -/
lemma convForwardMatrix_def (ω : ℝ → ℝ → ℝ) :
    convForwardMatrix G ω = Matrix.of fun qp ij ↦ G.deltaX ^ 2 * ω (G.phi qp.1)
      (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi qp.1)⟫_ℝ - G.detectorCenter qp.2) := by rfl
/-- Entrywise evaluation of `convForwardMatrix`. -/
@[simp, grind =] theorem convForwardMatrix_apply (ω : ℝ → ℝ → ℝ)
    (qp : Fin G.nphi × Fin G.ns) (ij : Fin G.nx × Fin G.nx) :
    convForwardMatrix G ω qp ij = G.deltaX ^ 2 * ω (G.phi qp.1)
      (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi qp.1)⟫_ℝ - G.detectorCenter qp.2) := by rfl
/-- Discrete backprojection matrix
$B[ij, qp] = \delta_s |\Phi_q| \, \omega(\phi_q, x_{ij}\cdot\vartheta_q - s_p)$. -/
noncomputable def convBackprojMatrix (ω : ℝ → ℝ → ℝ) :
    Matrix (Fin G.nx × Fin G.nx) (Fin G.nphi × Fin G.ns) ℝ := Matrix.of fun ij qp ↦
      G.deltaS * G.angleCellLength qp.1 *
        ω (G.phi qp.1) (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi qp.1)⟫_ℝ -
          G.detectorCenter qp.2)
/-- Definitional unfolding of `convBackprojMatrix`. -/
lemma convBackprojMatrix_def (ω : ℝ → ℝ → ℝ) :
    convBackprojMatrix G ω = Matrix.of fun ij qp ↦ G.deltaS * G.angleCellLength qp.1 *
      ω (G.phi qp.1) (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi qp.1)⟫_ℝ -
        G.detectorCenter qp.2) := by rfl
/-- Entrywise evaluation of `convBackprojMatrix`. -/
@[simp, grind =] theorem convBackprojMatrix_apply (ω : ℝ → ℝ → ℝ)
    (ij : Fin G.nx × Fin G.nx) (qp : Fin G.nphi × Fin G.ns) :
    convBackprojMatrix G ω ij qp = G.deltaS * G.angleCellLength qp.1 *
      ω (G.phi qp.1) (⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi qp.1)⟫_ℝ -
        G.detectorCenter qp.2) := by rfl
/-- Discrete adjoint scaling $A^T = \frac{\delta_x^2}{\delta_\phi \delta_s} B$ when angular cell
widths are constant $|\Phi_q| = \delta_\phi$. -/
theorem convForwardMatrix_transpose_eq (ω : ℝ → ℝ → ℝ)
    (hconst : ∀ q : Fin G.nphi, G.angleCellLength q = G.deltaPhi) :
    (convForwardMatrix G ω).transpose =
      (G.deltaX ^ 2 / (G.deltaPhi * G.deltaS)) • convBackprojMatrix G ω := by
  have hφ : G.deltaPhi ≠ 0 := G.deltaPhi_pos.ne'; have hs : G.deltaS ≠ 0 := G.deltaS_pos.ne'
  ext ij qp; simp only [Matrix.transpose_apply, convForwardMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, convBackprojMatrix_apply, hconst qp.1]; field_simp
end PixelProjectionAndMatrices

section ActiveIndexSets
variable {a b : ℝ} (G : LimitedAngleGrid a b)
/-- Active horizontal pixel indices $\mathcal{X}_{qp}^j =
\{i \in [N_x] \mid x_{ij} \cdot \vartheta_q - s_p \in \mathrm{supp}(\omega(\phi_q, \cdot))\}$. -/
noncomputable def activeForwardPixels (ω : ℝ → ℝ → ℝ) (q : Fin G.nphi) (p : Fin G.ns)
    (j : Fin G.nx) : Finset (Fin G.nx) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i ↦ ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p ∈
    Function.support (ω (G.phi q))
/-- Definitional unfolding of `activeForwardPixels`. -/
lemma activeForwardPixels_def (ω : ℝ → ℝ → ℝ) (q : Fin G.nphi) (p : Fin G.ns) (j : Fin G.nx) :
    activeForwardPixels G ω q p j = let _ := Classical.propDecidable
      Finset.univ.filter fun i ↦ ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p ∈ Function.support (ω (G.phi q)) := by rfl
/-- Membership characterization for `activeForwardPixels`. -/
@[simp, grind =] theorem mem_activeForwardPixels_iff (ω : ℝ → ℝ → ℝ) (q : Fin G.nphi)
    (p : Fin G.ns) (j i : Fin G.nx) : i ∈ activeForwardPixels G ω q p j ↔
      ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) ≠ 0 := by
  classical simp [activeForwardPixels_def, Function.mem_support]
/-- Summing weighted pixel contributions over `activeForwardPixels` equals summing over all $i$. -/
theorem sum_activeForwardPixels (ω : ℝ → ℝ → ℝ) (q : Fin G.nphi) (p : Fin G.ns) (j : Fin G.nx)
    (f : Fin G.nx → ℝ) :
    (∑ i ∈ activeForwardPixels G ω q p j,
      ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) * f i) =
      ∑ i : Fin G.nx,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) * f i := by
  classical rw [activeForwardPixels_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [Function.mem_support, not_not] at h; rw [h, zero_mul]
/-- Interval bound for `activeForwardPixels` when the weight kernel at $\phi_q$ has support
contained in $[c_{\mathrm{low}}, c_{\mathrm{high}}]$ and $\cos\phi_q \ne 0$. -/
theorem activeForwardPixels_subset_interval (ω : ℝ → ℝ → ℝ) (q : Fin G.nphi) (p : Fin G.ns)
    (j : Fin G.nx) {cLow cHigh : ℝ}
    (hsupp : Function.support (ω (G.phi q)) ⊆ Set.Icc cLow cHigh)
    (hcos : Real.cos (G.phi q) ≠ 0) {i : Fin G.nx}
    (hi : i ∈ activeForwardPixels G ω q p j) :
    let u₁ := ((cLow + G.detectorCenter p - gridCenter G.nx j * Real.sin (G.phi q)) /
      Real.cos (G.phi q) + 1) / G.deltaX - 1 / 2
    let u₂ := ((cHigh + G.detectorCenter p - gridCenter G.nx j * Real.sin (G.phi q)) /
      Real.cos (G.phi q) + 1) / G.deltaX - 1 / 2
    (i.1 : ℝ) ∈ Set.Icc (min u₁ u₂) (max u₁ u₂) := by
  have hmem := hsupp ((mem_activeForwardPixels_iff G ω q p j i).mp hi)
  have hinner : ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ =
      gridCenter G.nx i * Real.cos (G.phi q) + gridCenter G.nx j * Real.sin (G.phi q) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  rw [hinner, Set.mem_Icc] at hmem
  have hδ : 0 < G.deltaX := G.deltaX_pos
  have hi_eq : (i.1 : ℝ) = (gridCenter G.nx i + 1) / G.deltaX - 1 / 2 := by
    rw [LimitedAngleGrid.deltaX_def, gridCenter_def]
    have hδ_ne : gridStep G.nx ≠ 0 := (gridStep_pos G.nx_pos).ne'; field_simp; ring
  have step : ∀ x y : ℝ, x ≤ y → (x + 1) / G.deltaX - 1 / 2 ≤ (y + 1) / G.deltaX - 1 / 2 :=
    fun _ _ h ↦ sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hδ.le) _
  rw [Set.mem_Icc, hi_eq]
  rcases lt_or_gt_of_ne hcos with hc_neg | hc_pos
  · exact ⟨(min_le_right _ _).trans (step _ _ ((div_le_iff_of_neg hc_neg).mpr (by linarith))),
      (step _ _ ((le_div_iff_of_neg hc_neg).mpr (by linarith))).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (step _ _ ((div_le_iff₀ hc_pos).mpr (by linarith))),
      (step _ _ ((le_div_iff₀ hc_pos).mpr (by linarith))).trans (le_max_right _ _)⟩

/-- Active detector indices $\mathcal{Y}_{ij}^q =
\{p \in [N_s] \mid x_{ij}\cdot\vartheta_q - s_p \in \mathrm{supp}(\omega(\phi_q, \cdot))\}$. -/
noncomputable def activeBackprojDetectors (ω : ℝ → ℝ → ℝ) (i j : Fin G.nx) (q : Fin G.nphi) :
    Finset (Fin G.ns) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun p ↦ ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p ∈
    Function.support (ω (G.phi q))
/-- Definitional unfolding of `activeBackprojDetectors`. -/
lemma activeBackprojDetectors_def (ω : ℝ → ℝ → ℝ) (i j : Fin G.nx) (q : Fin G.nphi) :
    activeBackprojDetectors G ω i j q = let _ := Classical.propDecidable
      Finset.univ.filter fun p ↦ ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p ∈ Function.support (ω (G.phi q)) := by rfl
/-- Membership characterization for `activeBackprojDetectors`. -/
@[simp, grind =] theorem mem_activeBackprojDetectors_iff (ω : ℝ → ℝ → ℝ) (i j : Fin G.nx)
    (q : Fin G.nphi) (p : Fin G.ns) : p ∈ activeBackprojDetectors G ω i j q ↔
      ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) ≠ 0 := by
  classical simp [activeBackprojDetectors_def, Function.mem_support]

/-- Summing weighted detector contributions over `activeBackprojDetectors` equals summing over
all $p$. -/
theorem sum_activeBackprojDetectors (ω : ℝ → ℝ → ℝ) (i j : Fin G.nx) (q : Fin G.nphi)
    (g : Fin G.ns → ℝ) :
    (∑ p ∈ activeBackprojDetectors G ω i j q,
      ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) * g p) =
      ∑ p : Fin G.ns,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) * g p := by
  classical rw [activeBackprojDetectors_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [Function.mem_support, not_not] at h; rw [h, zero_mul]

/-- Interval bound for `activeBackprojDetectors` when the weight kernel at $\phi_q$ has support
contained in $[c_{\mathrm{low}}, c_{\mathrm{high}}]$. -/
theorem activeBackprojDetectors_subset_interval (ω : ℝ → ℝ → ℝ) (i j : Fin G.nx) (q : Fin G.nphi)
    {cLow cHigh : ℝ} (hsupp : Function.support (ω (G.phi q)) ⊆ Set.Icc cLow cHigh)
    {p : Fin G.ns} (hp : p ∈ activeBackprojDetectors G ω i j q) :
    (p.1 : ℝ) ∈ Set.Icc
      ((⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - cHigh + 1) / G.deltaS - 1 / 2)
      ((⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - cLow + 1) / G.deltaS - 1 / 2) := by
  have hmem := hsupp ((mem_activeBackprojDetectors_iff G ω i j q p).mp hp)
  rw [Set.mem_Icc] at hmem
  have hδ : 0 < G.deltaS := G.deltaS_pos
  have hp_eq : (p.1 : ℝ) = (G.detectorCenter p + 1) / G.deltaS - 1 / 2 := by
    rw [LimitedAngleGrid.detectorCenter_def, LimitedAngleGrid.deltaS_def, gridCenter_def]
    have hδ_ne : gridStep G.ns ≠ 0 := (gridStep_pos G.ns_pos).ne'; field_simp; ring
  rw [Set.mem_Icc, hp_eq]
  exact ⟨sub_le_sub_right (div_le_div_of_nonneg_right (by linarith [hmem.2]) hδ.le) _,
    sub_le_sub_right (div_le_div_of_nonneg_right (by linarith [hmem.1]) hδ.le) _⟩

end ActiveIndexSets

end Papers.arxiv_2503_03069
