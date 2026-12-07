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

public import Papers.arxiv_2510_25571.ContourRepresentation

/-!
# Contour Perturbation Inequalities and Bootstrapping (`arXiv:2510.25571v1`)

This module formalizes Step 2 of the paper's contour perturbation framework (Section 3 and
Section 4) together with the spectral block decomposition of vertical resolvent integrals:
1. Single-rectangle and two-rectangle contour perturbation inequalities bounding
   `‖(Ã⁻¹)_p - A⁻¹_p‖` by `contourF` (positive definite case) and `contourF^{[1]} + contourF^{[2]}`
   (general invertible symmetric case).
2. First-order and second-order resolvent expansions for `complexResolvent (A + E) z`.
3. **Lemma 3.1 (Contour Bootstrapping)**: whenever `‖E‖ * ‖(zI - Ã)⁻¹‖ ≤ 1` along
   the rectangle frontier, `contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T`, instantiated
   on the tailored positive definite contour under `4 * ‖E‖ ≤ min λ_n δ_{n-p}`.
4. Spectral rank-one / block-projector expansion of `firstOrderIntegrand A E z` used across all
   vertical segment bounds (Lemmas 4.3, 4.4, 5.3, and repaired Lemma 5.4).

## Main declarations

- `norm_sub_le_contourF_of_rectContourIntegral`: single-rectangle contour perturbation bound.
- `norm_sub_le_add_contourF_of_rectContourIntegral`: two-rectangle contour perturbation bound.
- `complexResolvent_add_sub_eq`, `complexResolvent_add_sub_second_order`: first- and second-order
  resolvent perturbation identities.
- `contourF_le_two_mul_contourF1_of_resolvent_le`: general Contour Bootstrapping theorem.
- `contourF_le_two_mul_contourF1`: **Lemma 3.1** on the positive definite contour.
- `vertFirstOrderM_le_of_dist_ge`: unpartitioned vertical resolvent integral bound underlying
  Lemmas 4.3 and 4.4.

## Source correspondence

- `inverse-arxiv.tex`, lines 622–645,
  lines 923–935, and lines 1146–1161 (Lemmas 4.3 and 4.4).

## Formalization notes

None in this module.
-/

public section

open Complex MeasureTheory Set intervalIntegral
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

section ContourBootstrapping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-rectangle contour perturbation inequality (`inverse-arxiv.tex`, line 623):
if both `M` and `Mtil` equal the rectangular Riesz–Cauchy integral on `[x₀, x₁] × [-T, T]`
and neither `A`, `Atil`, nor `0` lies on the contour frontier, then
`‖Mtil - M‖ ≤ contourF A Atil x₀ x₁ T`. -/
theorem norm_sub_le_contourF_of_rectContourIntegral {A Atil : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAtil : Atil.IsHermitian)
    {M Mtil : Matrix ι ι ℝ} {x₀ x₁ T : ℝ} (hx : x₀ < x₁) (hT : 0 < T)
    (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (heigA : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ))
    (heigAtil : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hAtil.eigenvalues i : ℂ))
    (hM : M.toComplex = rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T)
    (hMtil : Mtil.toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) x₀ x₁ T) :
    ‖Mtil - M‖ ≤ contourF A Atil x₀ x₁ T := by
  set z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  set z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  let S := frontier (Complex.Rectangle z₀ z₁)
  have h0_ne_x0 : (0 : ℝ) ≠ x₀ := fun h ↦ h0 ⟨h ▸ le_rfl, h ▸ hx.le⟩
  have h0_ne_x1 : (0 : ℝ) ≠ x₁ := fun h ↦ h0 ⟨h ▸ hx.le, h ▸ le_rfl⟩
  have hz_ne0 : ∀ z ∈ S, z ≠ 0 := by
    intro z hz hzeq
    rw [hzeq, mem_frontier_rect_iff hx.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [zero_im] at h1; linarith
    · simp only [zero_im] at h1; linarith
    · simp only [zero_re] at h1; exact h0_ne_x0 h1
    · simp only [zero_re] at h1; exact h0_ne_x1 h1
  have hcontA : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) S :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0).smul
      (continuousOn_complexResolvent hA fun z hz ↦
        notMem_spectrum_toComplex_of_ne_eigenvalues hA (heigA z hz))
  have hcontAtil : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) S :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0).smul
      (continuousOn_complexResolvent hAtil fun z hz ↦
        notMem_spectrum_toComplex_of_ne_eigenvalues hAtil (heigAtil z hz))
  have hcont_diff : ContinuousOn (resolventDiffIntegrand A Atil) S := by
    refine (hcontAtil.sub hcontA).congr fun z _ ↦ ?_
    rw [resolventDiffIntegrand_def, smul_sub]
    rfl
  have hdiff_eq : (Mtil - M).toComplex =
      rectContourIntegral (resolventDiffIntegrand A Atil) x₀ x₁ T := by
    rw [Matrix.toComplex_sub, hMtil, hM, ← rectContourIntegral_sub hcontAtil hcontA]
    congr 1; ext z; rw [resolventDiffIntegrand_def, smul_sub]
  rw [← Matrix.l2_opNorm_toComplex (Mtil - M), hdiff_eq, contourF_def]
  exact norm_rectContourIntegral_le hx.le hT.le hcont_diff

/-- Two-rectangle contour perturbation inequality (`inverse-arxiv.tex`, line 924):
if both `M` and `Mtil` decompose as the sum of Riesz–Cauchy integrals over `[b₁, b₀] × [-T, T]`
and `[a₀, a₁] × [-T, T]`, then
`‖Mtil - M‖ ≤ contourF A Atil b₁ b₀ T + contourF A Atil a₀ a₁ T`. -/
theorem norm_sub_le_add_contourF_of_rectContourIntegral {A Atil : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAtil : Atil.IsHermitian)
    {M Mtil : Matrix ι ι ℝ} {b₁ b₀ a₀ a₁ T : ℝ}
    (hb : b₁ < b₀) (hb₀ : b₀ < 0) (ha₀ : 0 < a₀) (ha : a₀ < a₁) (hT : 0 < T)
    (heigAb : ∀ z ∈ frontier (Complex.Rectangle ((b₁ : ℂ) + (-T : ℝ) * Complex.I)
      ((b₀ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ))
    (heigAtilb : ∀ z ∈ frontier (Complex.Rectangle ((b₁ : ℂ) + (-T : ℝ) * Complex.I)
      ((b₀ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hAtil.eigenvalues i : ℂ))
    (heigAa : ∀ z ∈ frontier (Complex.Rectangle ((a₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((a₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ))
    (heigAtila : ∀ z ∈ frontier (Complex.Rectangle ((a₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((a₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hAtil.eigenvalues i : ℂ))
    (hM : M.toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) b₁ b₀ T +
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) a₀ a₁ T)
    (hMtil : Mtil.toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) b₁ b₀ T +
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) a₀ a₁ T) :
    ‖Mtil - M‖ ≤ contourF A Atil b₁ b₀ T + contourF A Atil a₀ a₁ T := by
  have h0b : ¬ (b₁ ≤ 0 ∧ 0 ≤ b₀) := fun h ↦ absurd (h.2.trans_lt hb₀) (lt_irrefl 0)
  have h0a : ¬ (a₀ ≤ 0 ∧ 0 ≤ a₁) := fun h ↦ absurd (ha₀.trans_le h.1) (lt_irrefl 0)
  let Sb := frontier (Complex.Rectangle ((b₁ : ℂ) + (-T : ℝ) * Complex.I)
    ((b₀ : ℂ) + (T : ℂ) * Complex.I))
  let Sa := frontier (Complex.Rectangle ((a₀ : ℂ) + (-T : ℝ) * Complex.I)
    ((a₁ : ℂ) + (T : ℂ) * Complex.I))
  have hz_ne0b : ∀ z ∈ Sb, z ≠ 0 := by
    intro z hz hzeq
    rw [hzeq, mem_frontier_rect_iff hb.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> simp at h1 <;> linarith
  have hz_ne0a : ∀ z ∈ Sa, z ≠ 0 := by
    intro z hz hzeq
    rw [hzeq, mem_frontier_rect_iff ha.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> simp at h1 <;> linarith
  have hcontAb : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) Sb :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0b).smul
      (continuousOn_complexResolvent hA fun z hz ↦
        notMem_spectrum_toComplex_of_ne_eigenvalues hA (heigAb z hz))
  have hcontAtilb : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) Sb :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0b).smul
      (continuousOn_complexResolvent hAtil fun z hz ↦
        notMem_spectrum_toComplex_of_ne_eigenvalues hAtil (heigAtilb z hz))
  have hcontAa : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) Sa :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0a).smul
      (continuousOn_complexResolvent hA fun z hz ↦
        notMem_spectrum_toComplex_of_ne_eigenvalues hA (heigAa z hz))
  have hcontAtila : ContinuousOn (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) Sa :=
    (ContinuousOn.inv₀ continuousOn_id hz_ne0a).smul
      (continuousOn_complexResolvent hAtil fun z hz ↦
        notMem_spectrum_toComplex_of_ne_eigenvalues hAtil (heigAtila z hz))
  have hdiffb : ContinuousOn (resolventDiffIntegrand A Atil) Sb :=
    (hcontAtilb.sub hcontAb).congr fun z _ ↦ by rw [resolventDiffIntegrand_def, smul_sub]; rfl
  have hdiffa : ContinuousOn (resolventDiffIntegrand A Atil) Sa :=
    (hcontAtila.sub hcontAa).congr fun z _ ↦ by rw [resolventDiffIntegrand_def, smul_sub]; rfl
  have heq : (Mtil - M).toComplex =
      rectContourIntegral (resolventDiffIntegrand A Atil) b₁ b₀ T +
        rectContourIntegral (resolventDiffIntegrand A Atil) a₀ a₁ T := by
    have hsub1 :
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) b₁ b₀ T -
          rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) b₁ b₀ T =
        rectContourIntegral (resolventDiffIntegrand A Atil) b₁ b₀ T := by
      rw [← rectContourIntegral_sub hcontAtilb hcontAb]
      congr 1; ext z; rw [resolventDiffIntegrand_def, smul_sub]
    have hsub2 :
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent Atil z) a₀ a₁ T -
          rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) a₀ a₁ T =
        rectContourIntegral (resolventDiffIntegrand A Atil) a₀ a₁ T := by
      rw [← rectContourIntegral_sub hcontAtila hcontAa]
      congr 1; ext z; rw [resolventDiffIntegrand_def, smul_sub]
    rw [Matrix.toComplex_sub, hMtil, hM, add_sub_add_comm, hsub1, hsub2]
  rw [← Matrix.l2_opNorm_toComplex (Mtil - M), heq, contourF_def, contourF_def]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_rectContourIntegral_le hb.le hT.le hdiffb)
    (norm_rectContourIntegral_le ha.le hT.le hdiffa))

/-- Resolvent perturbation identity: whenever `z • 1 - A.toComplex` and
`z • 1 - (A + E).toComplex` are invertible,
`complexResolvent (A + E) z - complexResolvent A z =`
`complexResolvent A z * E.toComplex * complexResolvent (A + E) z`. -/
theorem complexResolvent_add_sub_eq {A E : Matrix ι ι ℝ} {z : ℂ}
    (hA : IsUnit (z • (1 : Matrix ι ι ℂ) - A.toComplex))
    (hAE : IsUnit (z • (1 : Matrix ι ι ℂ) - (A + E).toComplex)) :
    complexResolvent (A + E) z - complexResolvent A z =
      complexResolvent A z * E.toComplex * complexResolvent (A + E) z := by
  rw [complexResolvent_def, complexResolvent_def, Matrix.inv_sub_inv_eq_right hA hAE]
  have hsub : (z • (1 : Matrix ι ι ℂ) - A.toComplex) -
      (z • (1 : Matrix ι ι ℂ) - (A + E).toComplex) = E.toComplex := by
    rw [Matrix.toComplex_add]; abel
  rw [hsub]

/-- Second-order resolvent expansion: whenever `z • 1 - A.toComplex` and
`z • 1 - (A + E).toComplex` are invertible,
`complexResolvent (A + E) z - complexResolvent A z =`
`complexResolvent A z * E.toComplex * complexResolvent A z +`
`complexResolvent A z * E.toComplex * complexResolvent A z * E.toComplex *`
`complexResolvent (A + E) z`. -/
theorem complexResolvent_add_sub_second_order {A E : Matrix ι ι ℝ} {z : ℂ}
    (hA : IsUnit (z • (1 : Matrix ι ι ℂ) - A.toComplex))
    (hAE : IsUnit (z • (1 : Matrix ι ι ℂ) - (A + E).toComplex)) :
    complexResolvent (A + E) z - complexResolvent A z =
      complexResolvent A z * E.toComplex * complexResolvent A z +
        complexResolvent A z * E.toComplex * complexResolvent A z * E.toComplex *
          complexResolvent (A + E) z := by
  have h1 := complexResolvent_add_sub_eq hA hAE
  have h2 : complexResolvent (A + E) z =
      complexResolvent A z +
        complexResolvent A z * E.toComplex * complexResolvent (A + E) z :=
    sub_eq_iff_eq_add'.mp h1
  calc complexResolvent (A + E) z - complexResolvent A z
      = complexResolvent A z * E.toComplex * complexResolvent (A + E) z := h1
    _ = (complexResolvent A z * E.toComplex) *
          (complexResolvent A z +
            complexResolvent A z * E.toComplex * complexResolvent (A + E) z) := by
        nth_rw 1 [h2]
    _ = complexResolvent A z * E.toComplex * complexResolvent A z +
          complexResolvent A z * E.toComplex * complexResolvent A z * E.toComplex *
            complexResolvent (A + E) z := by
        rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]

/-- Pointwise Contour Bootstrapping inequality: if `z` avoids the eigenvalues of `A` and `A + E`,
and `‖E‖ * ‖complexResolvent (A + E) z‖ ≤ 1`, then
`‖resolventDiffIntegrand A (A + E) z‖ ≤ 2 * ‖firstOrderIntegrand A E z‖`. -/
theorem norm_resolventDiffIntegrand_le_two_mul_firstOrder {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian) {z : ℂ}
    (hzA : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ))
    (hzAE : ∀ i : ι, z ≠ ((hA.add hE).eigenvalues i : ℂ))
    (hboot : ‖E‖ * ‖complexResolvent (A + E) z‖ ≤ 1) :
    ‖resolventDiffIntegrand A (A + E) z‖ ≤ 2 * ‖firstOrderIntegrand A E z‖ := by
  have huA : IsUnit (z • (1 : Matrix ι ι ℂ) - A.toComplex) := by
    have hnot := notMem_spectrum_toComplex_of_ne_eigenvalues hA hzA
    rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnot
  have huAE : IsUnit (z • (1 : Matrix ι ι ℂ) - (A + E).toComplex) := by
    have hnot := notMem_spectrum_toComplex_of_ne_eigenvalues (hA.add hE) hzAE
    rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnot
  rw [resolventDiffIntegrand_def, complexResolvent_add_sub_second_order huA huAE, smul_add]
  have h1 : z⁻¹ • (complexResolvent A z * E.toComplex * complexResolvent A z) =
      firstOrderIntegrand A E z := (firstOrderIntegrand_def A E z).symm
  have h2 : z⁻¹ • (complexResolvent A z * E.toComplex * complexResolvent A z * E.toComplex *
        complexResolvent (A + E) z) =
      firstOrderIntegrand A E z * (E.toComplex * complexResolvent (A + E) z) := by
    rw [firstOrderIntegrand_def, smul_mul_assoc]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]
  have hmul_E : ‖E.toComplex * complexResolvent (A + E) z‖ ≤ 1 := by
    calc ‖E.toComplex * complexResolvent (A + E) z‖
        ≤ ‖E.toComplex‖ * ‖complexResolvent (A + E) z‖ := norm_mul_le _ _
      _ = ‖E‖ * ‖complexResolvent (A + E) z‖ := by rw [Matrix.l2_opNorm_toComplex]
      _ ≤ 1 := hboot
  have hterm2 : ‖firstOrderIntegrand A E z * (E.toComplex * complexResolvent (A + E) z)‖ ≤
      ‖firstOrderIntegrand A E z‖ := by
    calc ‖firstOrderIntegrand A E z * (E.toComplex * complexResolvent (A + E) z)‖
        ≤ ‖firstOrderIntegrand A E z‖ * ‖E.toComplex * complexResolvent (A + E) z‖ :=
          norm_mul_le _ _
      _ ≤ ‖firstOrderIntegrand A E z‖ * 1 :=
          mul_le_mul_of_nonneg_left hmul_E (norm_nonneg _)
      _ = ‖firstOrderIntegrand A E z‖ := mul_one _
  have hadd := norm_add_le (firstOrderIntegrand A E z)
    (firstOrderIntegrand A E z * (E.toComplex * complexResolvent (A + E) z))
  linarith

/-- **General Contour Bootstrapping Lemma** (Lemma 3.1, `inverse-arxiv.tex`, lines 638–645
and 927–935): if `A` and `E` are real symmetric, `x₀ ≤ x₁`, `0 < T`, `0 ∉ [x₀, x₁]`, and on the
contour frontier `‖E‖ * ‖complexResolvent (A + E) z‖ ≤ 1`, then
`contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T`. -/
theorem contourF_le_two_mul_contourF1_of_resolvent_le {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    {x₀ x₁ T : ℝ} (hx : x₀ ≤ x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hzA : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ))
    (hzAE : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ ((hA.add hE).eigenvalues i : ℂ))
    (hboot : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ‖E‖ * ‖complexResolvent (A + E) z‖ ≤ 1) :
    contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T := by
  set z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  set z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  let S := frontier (Complex.Rectangle z₀ z₁)
  have h0_ne_x0 : (0 : ℝ) ≠ x₀ := fun h ↦ h0 ⟨h ▸ le_rfl, h ▸ hx⟩
  have h0_ne_x1 : (0 : ℝ) ≠ x₁ := fun h ↦ h0 ⟨h ▸ hx, h ▸ le_rfl⟩
  have hz_ne0 : ∀ z ∈ S, z ≠ 0 := by
    intro z hz hzeq
    rw [hzeq, mem_frontier_rect_iff hx hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [zero_im] at h1; linarith
    · simp only [zero_im] at h1; linarith
    · simp only [zero_re] at h1; exact h0_ne_x0 h1
    · simp only [zero_re] at h1; exact h0_ne_x1 h1
  have hcont_R : ContinuousOn (complexResolvent A) S :=
    continuousOn_complexResolvent hA fun z hz ↦
      notMem_spectrum_toComplex_of_ne_eigenvalues hA (hzA z hz)
  have hcont_RAE : ContinuousOn (complexResolvent (A + E)) S :=
    continuousOn_complexResolvent (hA.add hE) fun z hz ↦
      notMem_spectrum_toComplex_of_ne_eigenvalues (hA.add hE) (hzAE z hz)
  have hcont_diff : ContinuousOn (fun z : ℂ ↦ ‖resolventDiffIntegrand A (A + E) z‖) S := by
    simp only [resolventDiffIntegrand_def]
    exact ((ContinuousOn.inv₀ continuousOn_id hz_ne0).smul (hcont_RAE.sub hcont_R)).norm
  have hcont_fo : ContinuousOn (fun z : ℂ ↦ ‖firstOrderIntegrand A E z‖) S := by
    simp only [firstOrderIntegrand_def]
    exact ((ContinuousOn.inv₀ continuousOn_id hz_ne0).smul
      ((hcont_R.mul continuousOn_const).mul hcont_R)).norm
  have hpt : ∀ z ∈ S, ‖resolventDiffIntegrand A (A + E) z‖ ≤ 2 * ‖firstOrderIntegrand A E z‖ :=
    fun z hz ↦ norm_resolventDiffIntegrand_le_two_mul_firstOrder hA hE
      (hzA z hz) (hzAE z hz) (hboot z hz)
  have hvert : ∀ x : ℝ, (x = x₀ ∨ x = x₁) →
      vertArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x T ≤
        2 * vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x T := by
    intro x hx_mem
    rw [vertArcIntegral_def, vertArcIntegral_def, ← intervalIntegral.integral_const_mul]
    have hsub_S : ∀ t ∈ Icc (-T) T, ((x : ℂ) + (t : ℂ) * Complex.I) ∈ S := fun t ht ↦ by
      rw [mem_frontier_rect_iff hx hT.le]
      exact Or.inr ⟨by simpa using hx_mem, by simpa using ht⟩
    have hsub_u : ∀ t ∈ uIcc (-T) T, ((x : ℂ) + (t : ℂ) * Complex.I) ∈ S := fun t ht ↦ by
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact hsub_S t ht
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ ‖resolventDiffIntegrand A (A + E) ((x : ℂ) + (t : ℂ) * Complex.I)‖)
        volume (-T) T :=
      (hcont_diff.comp (by fun_prop) hsub_u).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ 2 * ‖firstOrderIntegrand A E ((x : ℂ) + (t : ℂ) * Complex.I)‖)
        volume (-T) T :=
      (continuousOn_const.mul (hcont_fo.comp (by fun_prop) hsub_u)).intervalIntegrable
    exact integral_mono_on (by linarith) hi1 hi2 fun t ht ↦ hpt _ (hsub_S t ht)
  have hhoriz : ∀ y : ℝ, (y = -T ∨ y = T) →
      horizArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₀ x₁ y ≤
        2 * horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ y := by
    intro y hy_mem
    rw [horizArcIntegral_of_le _ hx, horizArcIntegral_of_le _ hx,
      ← intervalIntegral.integral_const_mul]
    have hsub_S : ∀ x ∈ Icc x₀ x₁, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ S := fun x hx_in ↦ by
      rw [mem_frontier_rect_iff hx hT.le]
      exact Or.inl ⟨by simpa using hx_in, by simpa using hy_mem⟩
    have hsub_u : ∀ x ∈ uIcc x₀ x₁, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ S := fun x hx_in ↦ by
      rw [uIcc_of_le hx] at hx_in
      exact hsub_S x hx_in
    have hi1 : IntervalIntegrable
        (fun x : ℝ ↦ ‖resolventDiffIntegrand A (A + E) ((x : ℂ) + (y : ℂ) * Complex.I)‖)
        volume x₀ x₁ :=
      (hcont_diff.comp (by fun_prop) hsub_u).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ 2 * ‖firstOrderIntegrand A E ((x : ℂ) + (y : ℂ) * Complex.I)‖)
        volume x₀ x₁ :=
      (continuousOn_const.mul (hcont_fo.comp (by fun_prop) hsub_u)).intervalIntegrable
    exact integral_mono_on hx hi1 hi2 fun x hx_in ↦ hpt _ (hsub_S x hx_in)
  rw [contourF_def, contourF1_def, rectArcIntegral_def, rectArcIntegral_def]
  have hv0 := hvert x₀ (Or.inl rfl)
  have hv1 := hvert x₁ (Or.inr rfl)
  have hhT := hhoriz T (Or.inr rfl)
  have hhmT := hhoriz (-T) (Or.inl rfl)
  have hsum :
      vertArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₀ T +
        horizArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₀ x₁ T +
        vertArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₁ T +
        horizArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₀ x₁ (-T) ≤
      2 * (vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ T +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T +
        vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₁ T +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T)) := by
    linarith
  calc (2 * π)⁻¹ *
        (vertArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₀ T +
          horizArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₀ x₁ T +
          vertArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₁ T +
          horizArcIntegral (fun z ↦ ‖resolventDiffIntegrand A (A + E) z‖) x₀ x₁ (-T))
      ≤ (2 * π)⁻¹ *
          (2 * (vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ T +
            horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T +
            vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₁ T +
            horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ((2 * π)⁻¹ *
          (vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ T +
            horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T +
            vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₁ T +
            horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T))) := by ring

/-- **Lemma 3.1 (Contour Bootstrapping on the Positive Definite Rectangle)**
(`inverse-arxiv.tex`, lines 638–645):
for positive definite `A : Matrix ι ι ℝ` (`[Nonempty ι]`), symmetric `E : Matrix ι ι ℝ`,
`1 ≤ p < Fintype.card ι`, `0 < eigGap hA.isHermitian (Fintype.card ι - p - 1)`,
`4 * ‖E‖ ≤ min λ_n δ_{n-p}`, and `‖E‖ ≤ T` (`0 < T`), on the paper's contour
`x₀ = λ_n / 2`, `x₁ = λ_{n-p+1} + δ_{n-p} / 2`, we have
`contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T`. -/
theorem contourF_le_two_mul_contourF1 [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    {T : ℝ} (hT : 0 < T) (hET : ‖E‖ ≤ T)
    (hgap_pos : 0 < eigGap hA.isHermitian (Fintype.card ι - p - 1))
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    let hAh := hA.isHermitian
    let x₀ := hAh.minEigenvalue / 2
    let x₁ := hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ +
      eigGap hAh (Fintype.card ι - p - 1) / 2
    contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T := by
  intro hAh x₀ x₁
  have hAh' : A.IsHermitian := hAh
  have hmin_pos : 0 < hAh.minEigenvalue := hA.minEigenvalue_pos
  have hx₀_pos : 0 < x₀ := div_pos hmin_pos zero_lt_two
  have hle_eig : hAh.minEigenvalue ≤ hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ :=
    hAh.minEigenvalue_le_eigenvalues₀ _
  have hx : x₀ ≤ x₁ := by
    have hg0 : 0 ≤ eigGap hAh (Fintype.card ι - p - 1) := eigGap_nonneg hAh _
    dsimp [x₀, x₁]; linarith
  have h0_not : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁) := fun h ↦ absurd (hx₀_pos.trans_le h.1) (lt_irrefl 0)
  let δmin := min hAh.minEigenvalue (eigGap hAh (Fintype.card ι - p - 1))
  have hδmin_pos : 0 < δmin := lt_min hmin_pos hgap_pos
  have hgap_eq : eigGap hAh (Fintype.card ι - p - 1) =
      hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ -
        hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ := by
    rw [eigGap_of_lt hAh (by omega)]
    congr 2; ext; dsimp; omega
  have hdistA : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
      ∀ i : ι, min T (δmin / 2) ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := by
    intro z hz i
    rw [mem_frontier_rect_iff hx hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · have him : |z.im| = T := by rw [h1, abs_neg, abs_of_pos hT]
      calc min T (δmin / 2) ≤ T := min_le_left _ _
        _ = |(z - (hAh.eigenvalues i : ℂ)).im| := by simp [him]
        _ ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
    · have him : |z.im| = T := by rw [h1, abs_of_pos hT]
      calc min T (δmin / 2) ≤ T := min_le_left _ _
        _ = |(z - (hAh.eigenvalues i : ℂ)).im| := by simp [him]
        _ ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
    · have hge := hAh.minEigenvalue_le_eigenvalues i
      have hre : δmin / 2 ≤ |(z - (hAh.eigenvalues i : ℂ)).re| := by
        simp only [sub_re, h1, ofReal_re]
        have hsub : hAh.minEigenvalue / 2 ≤ hAh.eigenvalues i - x₀ := by dsimp [x₀]; linarith
        have h1' : δmin / 2 ≤ hAh.minEigenvalue / 2 := by
          have := min_le_left hAh.minEigenvalue (eigGap hAh (Fintype.card ι - p - 1))
          linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
    · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
      have hre : δmin / 2 ≤
          |(z - (hAh.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
        simp only [sub_re, h1, ofReal_re, hAh'.eigenvalues_apply_equivOfCardEq]
        have h2 : δmin / 2 ≤ eigGap hAh (Fintype.card ι - p - 1) / 2 := by
          have := min_le_right hAh.minEigenvalue (eigGap hAh (Fintype.card ι - p - 1))
          linarith
        by_cases hk : (k : ℕ) ≤ Fintype.card ι - p - 1
        · have hge : hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ ≤ hAh.eigenvalues₀ k :=
            hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk : k ≤ ⟨Fintype.card ι - p - 1, by omega⟩)
          rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₁]; linarith [hgap_eq])]
          dsimp [x₁]; linarith [hgap_eq]
        · have hk' : Fintype.card ι - p ≤ (k : ℕ) := by omega
          have hle : hAh.eigenvalues₀ k ≤ hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ :=
            hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk' : ⟨Fintype.card ι - p, by omega⟩ ≤ k)
          rw [abs_of_nonneg (by dsimp [x₁]; linarith)]
          dsimp [x₁]; linarith
      exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
  have hAE : (A + E).IsHermitian := hAh.add hE
  have hdistAE : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
      ∀ i : ι, min T (δmin / 4) ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := by
    intro z hz i
    rw [mem_frontier_rect_iff hx hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · have him : |z.im| = T := by rw [h1, abs_neg, abs_of_pos hT]
      calc min T (δmin / 4) ≤ T := min_le_left _ _
        _ = |(z - (hAE.eigenvalues i : ℂ)).im| := by simp [him]
        _ ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
    · have him : |z.im| = T := by rw [h1, abs_of_pos hT]
      calc min T (δmin / 4) ≤ T := min_le_left _ _
        _ = |(z - (hAE.eigenvalues i : ℂ)).im| := by simp [him]
        _ ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
    · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
      have hweyl : |hAh.eigenvalues₀ k - hAE.eigenvalues₀ k| ≤ ‖E‖ := by
        simpa using hAh'.abs_eigenvalues₀_sub_le_norm hAE k
      have hgeA : hAh.minEigenvalue ≤ hAh.eigenvalues₀ k := hAh.minEigenvalue_le_eigenvalues₀ k
      have hmin_ge : δmin ≤ hAh.minEigenvalue := min_le_left _ _
      have hre : δmin / 4 ≤
          |(z - (hAE.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
        simp only [sub_re, h1, ofReal_re, hAE.eigenvalues_apply_equivOfCardEq]
        have hlo_k : hAh.eigenvalues₀ k - ‖E‖ ≤ hAE.eigenvalues₀ k := by
          linarith [(abs_le.mp hweyl).2]
        rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith [hpert])]
        dsimp [x₀]; linarith [hpert]
      exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
    · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
      have hweyl : |hAh.eigenvalues₀ k - hAE.eigenvalues₀ k| ≤ ‖E‖ := by
        simpa using hAh'.abs_eigenvalues₀_sub_le_norm hAE k
      have hgap_ge : δmin ≤ eigGap hAh (Fintype.card ι - p - 1) := min_le_right _ _
      have hre : δmin / 4 ≤
          |(z - (hAE.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
        simp only [sub_re, h1, ofReal_re, hAE.eigenvalues_apply_equivOfCardEq]
        by_cases hk : (k : ℕ) ≤ Fintype.card ι - p - 1
        · have hge : hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ ≤ hAh.eigenvalues₀ k :=
            hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk : k ≤ ⟨Fintype.card ι - p - 1, by omega⟩)
          have hlo_k : hAh.eigenvalues₀ k - ‖E‖ ≤ hAE.eigenvalues₀ k := by
            linarith [(abs_le.mp hweyl).2]
          rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₁]; linarith [hgap_eq, hpert])]
          dsimp [x₁]; linarith [hgap_eq, hpert]
        · have hk' : Fintype.card ι - p ≤ (k : ℕ) := by omega
          have hle : hAh.eigenvalues₀ k ≤ hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ :=
            hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk' : ⟨Fintype.card ι - p, by omega⟩ ≤ k)
          have hhi_k : hAE.eigenvalues₀ k ≤ hAh.eigenvalues₀ k + ‖E‖ := by
            linarith [(abs_le.mp hweyl).1]
          rw [abs_of_nonneg (by dsimp [x₁]; linarith [hpert])]
          dsimp [x₁]; linarith [hpert]
      exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
  have hposA : 0 < min T (δmin / 2) := lt_min hT (by positivity)
  have hposAE : 0 < min T (δmin / 4) := lt_min hT (by positivity)
  refine contourF_le_two_mul_contourF1_of_resolvent_le hAh' hE hx hT h0_not
    (fun z hz i heq ↦ by
      have h := hdistA z hz i; rw [heq, sub_self, norm_zero] at h; linarith)
    (fun z hz i heq ↦ by
      have h := hdistAE z hz i; rw [heq, sub_self, norm_zero] at h; linarith)
    (fun z hz ↦ ?_)
  have hres := norm_complexResolvent_le_of_dist_ge hAE hposAE (hdistAE z hz)
  have hE_le_min : ‖E‖ ≤ min T (δmin / 4) := le_min hET (by linarith [hpert])
  calc ‖E‖ * ‖complexResolvent (A + E) z‖
      ≤ min T (δmin / 4) * (min T (δmin / 4))⁻¹ :=
        mul_le_mul hE_le_min hres (norm_nonneg _) hposAE.le
    _ = 1 := mul_inv_cancel₀ hposAE.ne'

/-- General unpartitioned vertical resolvent integral bound (underlying Lemma 4.3,
Lemma 4.4, and Step 3 of Theorem 2.1):
if `x ≠ 0`, `0 < d`, `0 ≤ T`, and `d ≤ |x - λ_i|` for every eigenvalue of `A`, then
`vertFirstOrderM A E x T ≤ π * ‖E‖ / (|x| * d)`. -/
theorem vertFirstOrderM_le_of_dist_ge {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) {x d T : ℝ} (hx : x ≠ 0) (hd : 0 < d) (hT : 0 ≤ T)
    (hdist : ∀ i : ι, d ≤ |x - hA.eigenvalues i|) :
    vertFirstOrderM A E x T ≤ π * ‖E‖ / (|x| * d) := by
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have hz_ne0 : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦
    hx (by simpa using congr_arg Complex.re h0)
  have hz_ne_eig : ∀ t : ℝ, ∀ i : ι, ((x : ℂ) + (t : ℂ) * Complex.I) ≠ (hA.eigenvalues i : ℂ) := by
    intro t i heq
    have hre : x = hA.eigenvalues i := by simpa using congr_arg Complex.re heq
    have h0 := hdist i
    rw [hre, sub_self, abs_zero] at h0
    linarith
  have hcont_R : Continuous fun t : ℝ ↦ complexResolvent A ((x : ℂ) + (t : ℂ) * Complex.I) := by
    refine (continuousOn_complexResolvent hA (S := {z : ℂ | z.re = x}) ?_).comp_continuous
      (by fun_prop) fun t ↦ by simp
    intro z hz
    refine notMem_spectrum_toComplex_of_ne_eigenvalues hA fun i heq ↦ ?_
    have hre : x = hA.eigenvalues i := by
      have h1 : z.re = x := hz
      rw [heq, ofReal_re] at h1
      exact h1.symm
    have h0 := hdist i
    rw [hre, sub_self, abs_zero] at h0
    linarith
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ ‖firstOrderIntegrand A E ((x : ℂ) + (t : ℂ) * Complex.I)‖)
      volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    simp only [firstOrderIntegrand_def]
    exact Continuous.norm ((Continuous.inv₀ (by fun_prop) hz_ne0).smul
      ((hcont_R.mul continuous_const).mul hcont_R))
  let maj : ℝ → ℝ := fun t ↦ ‖E‖ * (Real.sqrt (|x| ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2))⁻¹
  have hint2 : IntervalIntegrable maj volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    refine continuous_const.mul (Continuous.inv₀ ?_ fun t ↦ ?_)
    · exact (Real.continuous_sqrt.comp (by fun_prop)).mul (by fun_prop)
    · have h1 : 0 < |x| ^ 2 + t ^ 2 := by positivity
      have h2 : 0 < d ^ 2 + t ^ 2 := by positivity
      exact (mul_pos (Real.sqrt_pos.mpr h1) h2).ne'
  have hpt : ∀ t : ℝ, ‖firstOrderIntegrand A E ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ maj t := by
    intro t
    let z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
    have hnorm_z : ‖z‖ = Real.sqrt (|x| ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add, sq_abs]
      ring_nf
    have hres_dist : ∀ i : ι, Real.sqrt (d ^ 2 + t ^ 2) ≤ ‖z - (hA.eigenvalues i : ℂ)‖ := by
      intro i
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [z, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
      refine Real.sqrt_le_sqrt ?_
      have hdi : d ^ 2 ≤ (x - hA.eigenvalues i) ^ 2 := by
        rw [← sq_abs (x - hA.eigenvalues i)]
        exact pow_le_pow_left₀ hd.le (hdist i) 2
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (d ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hres := norm_complexResolvent_le_of_dist_ge hA hsqrt_pos hres_dist
    have hres_sq : ‖complexResolvent A z‖ ^ 2 ≤ (d ^ 2 + t ^ 2)⁻¹ := by
      calc ‖complexResolvent A z‖ ^ 2
          ≤ ((Real.sqrt (d ^ 2 + t ^ 2))⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hres 2
        _ = (Real.sqrt (d ^ 2 + t ^ 2) ^ 2)⁻¹ := inv_pow _ 2
        _ = (d ^ 2 + t ^ 2)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
    calc ‖firstOrderIntegrand A E z‖
        ≤ ‖E‖ * (‖z‖⁻¹ * ‖complexResolvent A z‖ ^ 2) := norm_firstOrderIntegrand_le A E z
      _ ≤ ‖E‖ * ((Real.sqrt (|x| ^ 2 + t ^ 2))⁻¹ * (d ^ 2 + t ^ 2)⁻¹) := by
          rw [hnorm_z]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hres_sq (by positivity)) (norm_nonneg E)
      _ = maj t := by simp only [maj, mul_inv]
  rw [vertFirstOrderM_def, vertArcIntegral_def]
  have hmono : (∫ t : ℝ in (-T)..T,
      ‖firstOrderIntegrand A E ((x : ℂ) + (t : ℂ) * Complex.I)‖) ≤ ∫ t : ℝ in (-T)..T, maj t :=
    integral_mono_on (by linarith) hint1 hint2 fun t _ ↦ hpt t
  have hmaj_int : (∫ t : ℝ in (-T)..T, maj t) ≤ π * ‖E‖ / (|x| * d) := by
    dsimp only [maj]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_inv_hypot_mul_sq_le hx_abs (lam := |x| - d) (by linarith) hT
    have hsub_eq : |x| - (|x| - d) = d := by ring
    simp only [hsub_eq, abs_of_pos hd] at h1
    calc ‖E‖ * ∫ t : ℝ in (-T)..T, (Real.sqrt (|x| ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2))⁻¹
        ≤ ‖E‖ * (π / (|x| * d)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg E)
      _ = π * ‖E‖ / (|x| * d) := by ring
  exact hmono.trans hmaj_int

end ContourBootstrapping

end Papers.arxiv_2510_25571
