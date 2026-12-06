module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20339.DesignConditioning
public import Papers.arxiv_2508_20339.Spectrum

import Papers.arxiv_2508_20339.MonteCarlo

/-!
# Pointwise Linear Least-Squares Eigenfunction Regression and Biorthonormal Normalization

Formalizes Section 3.4 Step 4 (`\label{ml: step 4}`, lines 306–463 of
`sub1.tex`, `arXiv:2508.20339v1`) under standard Lean axioms:

1. **Rescaled eigenmodes**: `rescaledForwardMode`, `rescaledBackwardMode`, preservation of
   `IsForwardEigenpair` and `IsBackwardEigenpair`, and phaseless / zero-integral degeneracies.
2. **Single-mode trigonometric least-squares systems**: `singleModeTrigMat`, `forwardWeightedRHS`,
   `backwardWeightedRHS`, three-way equivalences (`List.TFAE`), reference-box integration via
   `re_setIntegral_spectral_expansion_box`, and unique recovery via
   `ProbabilityTheory.multipleOlsEstimate` and `Matrix.IsLeastSquaresSol` under `gramDetTwo > 0`.
3. **Biorthonormal normalization recovery**: `rescaledForwardMode_biorthonormal_recovery` and
   `rescaledBackwardMode_biorthonormal_recovery`.
4. **Multi-mode $M$-eigenmode least-squares systems**: `multiModeSignDesignMat`, `modeSignFlip`,
   `modeCoeffVec`, Gram-determinant equality with `lsqDesignMat`, uniform equipartition OLS
   recovery, purely real mode reduction, and concrete witnesses.

## Source correspondence

Anchored to `sub1.tex` (`arXiv:2508.20339v1`):

- Rescaled eigenmodes (lines 330–332, 374–376, 394–396, 439–440): `rescaledForwardMode`,
  `rescaledBackwardMode`, `IsForwardEigenpair.rescaledForwardMode`,
  `IsBackwardEigenpair.rescaledBackwardMode`, `rescaledForwardMode_zero_left`,
  `not_isForwardEigenpair_rescaledForwardMode_zero`, `rescaledBackwardMode_of_integral_eq_zero`,
  `not_isBackwardEigenpair_rescaledBackwardMode_of_integral_eq_zero`.
- Single-mode least-squares problems (`\label{eq: alg : density expansion}`, lines 311–438):
  `singleModeTrigMat`, `forwardWeightedRHS`, `backwardWeightedRHS`, `forward_singleMode_tfae`,
  `backward_boxIntegral_singleMode_eq`, `backward_singleMode_tfae`,
  `isLeastSquaresSol_iff_eq_multipleOlsEstimate`, `multipleOlsEstimate_singleMode_forward_recovery`,
  `isLeastSquaresSol_singleMode_forward_iff`, `multipleOlsEstimate_singleMode_backward_recovery`,
  `isLeastSquaresSol_singleMode_backward_iff`.
- Biorthonormal normalization recovery (lines 377–380, 439–441):
  `rescaledForwardMode_biorthonormal_recovery`, `rescaledBackwardMode_biorthonormal_recovery`.
- Higher-order $M$-eigenmode systems (`\label{eq-3-16}`, lines 443–462):
  `multiModeSignDesignMat`, `modeSignFlip`, `modeCoeffVec`,
  `multiModeSignDesignMat_mulVec_eq_lsqDesignMat_mulVec`, `det_gramMatrix_multiModeSignDesignMat`,
  `isUnit_det_gramMatrix_multiModeSignDesignMat_iff`, `multiMode_forward_expansion_iff_mulVec`,
  `multiMode_backward_boxIntegral_eq`, `multiMode_backward_expansion_iff_mulVec`,
  `multipleOlsEstimate_multiMode_recovery`, `exists_uniform_multiMode_ols_recovery`,
  `real_eigenmode_term_eq`, `det_gramMatrix_multiModeSignDesignMat_eq_zero_of_freq_zero`,
  `singleMode_forward_ols_witness`, `multiMode_ols_equipartition_witness`.

## Formalization Notes

None for the expansion equations in Section 3.4 (`sub1.tex`, lines 306–463). For a purely real
mode ($\tilde{\omega}_k = 0$, line 462), $-\sin(\tilde{\omega}_k t_j) P_{\lambda_k}^I$ vanishes in
`\eqref{eq-3-16}`–`\eqref{eq-3-17}` (`real_eigenmode_term_eq`), while retaining the zero sine
column makes the unreduced $2M \times 2M$ Gram determinant zero
(`det_gramMatrix_multiModeSignDesignMat_eq_zero_of_freq_zero`).
-/

public section

namespace Papers.arxiv_2508_20339

open MeasureTheory Matrix Set Filter Topology
open scoped Matrix

section RescaledEigenmodes
variable {n m : ℕ}

/-- Rescaled forward eigenfunction $\tilde{P}(x) = 2 Q_{x_0} P(x)$. -/
noncomputable def rescaledForwardMode (Q_x0 : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ := 2 * Q_x0 * P x
lemma rescaledForwardMode_def (Q_x0 : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ) :
    rescaledForwardMode Q_x0 P = fun x ↦ 2 * Q_x0 * P x := by rfl
@[simp, grind =] lemma rescaledForwardMode_apply (Q_x0 : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : rescaledForwardMode Q_x0 P x = 2 * Q_x0 * P x := by rfl
lemma rescaledForwardMode_eq_smul (Q_x0 : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ) :
    rescaledForwardMode Q_x0 P = (2 * Q_x0) • P := by ext x; simp [mul_assoc]

/-- Rescaled backward eigenfunction $\tilde{Q}^*(x) = 2 \left(\int_B P(z)\,dz\right) Q(x)$. -/
noncomputable def rescaledBackwardMode (B : Set (EuclideanSpace ℝ (Fin n)))
    (P Q : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  2 * (∫ z in B, P z) * Q x
lemma rescaledBackwardMode_def (B : Set (EuclideanSpace ℝ (Fin n)))
    (P Q : EuclideanSpace ℝ (Fin n) → ℂ) :
    rescaledBackwardMode B P Q = fun x ↦ 2 * (∫ z in B, P z) * Q x := by rfl
@[simp, grind =] lemma rescaledBackwardMode_apply (B : Set (EuclideanSpace ℝ (Fin n)))
    (P Q : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBackwardMode B P Q x = 2 * (∫ z in B, P z) * Q x := by rfl
lemma rescaledBackwardMode_eq_smul (B : Set (EuclideanSpace ℝ (Fin n)))
    (P Q : EuclideanSpace ℝ (Fin n) → ℂ) :
    rescaledBackwardMode B P Q = (2 * ∫ z in B, P z) • Q := by ext x; simp [mul_assoc]

/-- Nonvanishing initial factor `Q_x0 ≠ 0` preserves `IsForwardEigenpair` on an open domain `Ω`
when the drift is $C^1$ and the diffusion matrix entries are $C^2$. -/
theorem IsForwardEigenpair.rescaledForwardMode
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) Ω) {lam Q_x0 : ℂ}
    {P : EuclideanSpace ℝ (Fin n) → ℂ} (hP : IsForwardEigenpair f g Ω lam P) (hQ0 : Q_x0 ≠ 0) :
    IsForwardEigenpair f g Ω lam (Papers.arxiv_2508_20339.rescaledForwardMode Q_x0 P) := by
  rw [isForwardEigenpair_iff] at hP ⊢
  have hscale_ne : 2 * Q_x0 ≠ 0 := mul_ne_zero two_ne_zero hQ0
  refine ⟨rescaledForwardMode_eq_smul Q_x0 P ▸ hP.1.const_smul (2 * Q_x0), ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hPx₀⟩ := hP.2.1
    exact ⟨x₀, hx₀, by rw [rescaledForwardMode_apply]; exact mul_ne_zero hscale_ne hPx₀⟩
  · have hnhds := hΩ.mem_nhds hx
    rw [rescaledForwardMode_eq_smul, forwardOpC_smul (2 * Q_x0) (hf.contDiffAt hnhds)
      (fun i j ↦ (hg i j).contDiffAt hnhds) (hP.1.contDiffAt hnhds), hP.2.2 x hx, Pi.smul_apply,
      smul_eq_mul]; ring

/-- Nonvanishing reference-box integral `∫ z in B, P z ≠ 0` preserves `IsBackwardEigenpair` on an
open domain `Ω`. -/
theorem IsBackwardEigenpair.rescaledBackwardMode
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω B : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {lam : ℂ}
    {P Q : EuclideanSpace ℝ (Fin n) → ℂ} (hQ : IsBackwardEigenpair f g Ω lam Q)
    (hB : ∫ z in B, P z ≠ 0) :
    IsBackwardEigenpair f g Ω lam (Papers.arxiv_2508_20339.rescaledBackwardMode B P Q) := by
  rw [isBackwardEigenpair_iff] at hQ ⊢
  have hscale_ne : 2 * (∫ z in B, P z) ≠ 0 := mul_ne_zero two_ne_zero hB
  refine ⟨rescaledBackwardMode_eq_smul B P Q ▸ hQ.1.const_smul (2 * ∫ z in B, P z), ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hQx₀⟩ := hQ.2.1
    exact ⟨x₀, hx₀, by rw [rescaledBackwardMode_apply]; exact mul_ne_zero hscale_ne hQx₀⟩
  · rw [rescaledBackwardMode_eq_smul, backwardOpC_smul f g (2 * ∫ z in B, P z)
      (hQ.1.contDiffAt (hΩ.mem_nhds hx)), hQ.2.2 x hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Phaseless-point degeneracy: if $Q_{x_0} = 0$, then `rescaledForwardMode 0 P` vanishes. -/
@[simp] theorem rescaledForwardMode_zero_left (P : EuclideanSpace ℝ (Fin n) → ℂ) :
    rescaledForwardMode 0 P = 0 := by ext x; simp

/-- At a phaseless initial point ($Q_{x_0} = 0$), `rescaledForwardMode 0 P` fails to be a forward
eigenfunction because it vanishes identically on $\Omega$. -/
theorem not_isForwardEigenpair_rescaledForwardMode_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ) :
    ¬ IsForwardEigenpair f g Ω lam (rescaledForwardMode 0 P) := by
  rw [rescaledForwardMode_zero_left, isForwardEigenpair_iff]
  rintro ⟨_, ⟨_, _, hne⟩, _⟩; exact hne rfl

/-- Zero-box-integral degeneracy: if $\int_B P(z)\,dz = 0$, `rescaledBackwardMode B P Q = 0`. -/
theorem rescaledBackwardMode_of_integral_eq_zero {B : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℂ} (hB : ∫ z in B, P z = 0)
    (Q : EuclideanSpace ℝ (Fin n) → ℂ) : rescaledBackwardMode B P Q = 0 := by ext x; simp [hB]

/-- When $\int_B P(z)\,dz = 0$, `rescaledBackwardMode B P Q` fails to be a backward eigenpair. -/
theorem not_isBackwardEigenpair_rescaledBackwardMode_of_integral_eq_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {B : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → ℂ} (hB : ∫ z in B, P z = 0)
    (lam : ℂ) (Q : EuclideanSpace ℝ (Fin n) → ℂ) :
    ¬ IsBackwardEigenpair f g Ω lam (rescaledBackwardMode B P Q) := by
  rw [rescaledBackwardMode_of_integral_eq_zero hB, isBackwardEigenpair_iff]
  rintro ⟨_, ⟨_, _, hne⟩, _⟩; exact hne rfl

end RescaledEigenmodes

section SingleModeLeastSquares
variable {n N : ℕ}

/-- Single-mode $N \times 2$ trigonometric design matrix $[\cos(\omega t_j), -\sin(\omega t_j)]$. -/
noncomputable def singleModeTrigMat (ω : ℝ) (ts : Fin N → ℝ) : Matrix (Fin N) (Fin 2) ℝ :=
  ProbabilityTheory.designMatrixTwo (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j))
lemma singleModeTrigMat_def (ω : ℝ) (ts : Fin N → ℝ) :
    singleModeTrigMat ω ts = ProbabilityTheory.designMatrixTwo
      (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j)) := by rfl
@[simp, grind =] lemma singleModeTrigMat_apply_zero (ω : ℝ) (ts : Fin N → ℝ) (j : Fin N) :
    singleModeTrigMat ω ts j 0 = Real.cos (ω * ts j) := by
  rw [singleModeTrigMat_def, ProbabilityTheory.designMatrixTwo_apply_zero]
@[simp, grind =] lemma singleModeTrigMat_apply_one (ω : ℝ) (ts : Fin N → ℝ) (j : Fin N) :
    singleModeTrigMat ω ts j 1 = -Real.sin (ω * ts j) := by
  rw [singleModeTrigMat_def, ProbabilityTheory.designMatrixTwo_apply_one]
lemma singleModeTrigMat_mulVec (ω : ℝ) (ts : Fin N → ℝ) (u : Fin 2 → ℝ) (j : Fin N) :
    (singleModeTrigMat ω ts *ᵥ u) j = Real.cos (ω * ts j) * u 0 - Real.sin (ω * ts j) * u 1 := by
  rw [singleModeTrigMat_def, ProbabilityTheory.designMatrixTwo_mulVec]; ring

/-- Pre-weighted right-hand side $e^{-\mu t_j}(\rho_f(j) - P_0(x_i))$ for forward regression. -/
noncomputable def forwardWeightedRHS (μ P0_x : ℝ) (ρ_f ts : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ Real.exp (-μ * ts j) * (ρ_f j - P0_x)
lemma forwardWeightedRHS_def (μ P0_x : ℝ) (ρ_f ts : Fin N → ℝ) :
    forwardWeightedRHS μ P0_x ρ_f ts = fun j ↦ Real.exp (-μ * ts j) * (ρ_f j - P0_x) := by rfl
@[simp, grind =] lemma forwardWeightedRHS_apply (μ P0_x : ℝ) (ρ_f ts : Fin N → ℝ) (j : Fin N) :
    forwardWeightedRHS μ P0_x ρ_f ts j = Real.exp (-μ * ts j) * (ρ_f j - P0_x) := by rfl

/-- Pre-weighted right-hand side $e^{-\mu t_j}(\rho_b(j) - \int_B P_0(z)\,dz)$ for backward
regression. -/
noncomputable def backwardWeightedRHS (μ : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ρ_b ts : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ Real.exp (-μ * ts j) * (ρ_b j - ∫ z in B, P₀ z)
lemma backwardWeightedRHS_def (μ : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ρ_b ts : Fin N → ℝ) :
    backwardWeightedRHS μ B P₀ ρ_b ts =
      fun j ↦ Real.exp (-μ * ts j) * (ρ_b j - ∫ z in B, P₀ z) := by rfl
@[simp, grind =] lemma backwardWeightedRHS_apply (μ : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ρ_b ts : Fin N → ℝ) (j : Fin N) :
    backwardWeightedRHS μ B P₀ ρ_b ts j = Real.exp (-μ * ts j) * (ρ_b j - ∫ z in B, P₀ z) := by rfl

/-- Real-part expansion of $\exp((\mu + i \omega) t) z$ into damped cosine and sine components. -/
theorem re_exp_mul_eq_trig_combination (μ ω t : ℝ) (z : ℂ) :
    (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * z).re =
      Real.exp (μ * t) * (Real.cos (ω * t) * z.re - Real.sin (ω * t) * z.im) := by
  have hexp : Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) =
      (Real.exp (μ * t) : ℂ) * ((Real.cos (ω * t) : ℂ) + (Real.sin (ω * t) : ℂ) * Complex.I) := by
    rw [show ((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ) =
        ((μ * t : ℝ) : ℂ) + ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  rw [hexp]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.mul_im, Complex.add_im]; ring

private lemma rescaled_ansatz_iff_singleModeTrigMat_mulVec (μ ω c : ℝ)
    (ρ ts : Fin N → ℝ) (z : ℂ) :
    (∀ j : Fin N,
      ρ j - c = (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) * z).re) ↔
      singleModeTrigMat ω ts *ᵥ ![z.re, z.im] = fun j ↦ Real.exp (-μ * ts j) * (ρ j - c) := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [re_exp_mul_eq_trig_combination, singleModeTrigMat_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h
  · rw [h, ← mul_assoc, ← Real.exp_add, show -μ * ts j + μ * ts j = 0 by ring, Real.exp_zero,
      one_mul]
  · have hmul := congrArg (Real.exp (μ * ts j) * ·) h
    rw [← mul_assoc, ← Real.exp_add, show μ * ts j + -μ * ts j = 0 by ring, Real.exp_zero,
      one_mul] at hmul
    exact hmul.symm

/-- Algebraic identity equating the unrescaled and rescaled forward single-mode ansätze. -/
theorem forward_singleMode_ansatz_eq_rescaled (μ ω t : ℝ) (Q_x0 : ℂ)
    (P : EuclideanSpace ℝ (Fin n) → ℂ) (x_i : EuclideanSpace ℝ (Fin n)) :
    2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * P x_i * Q_x0).re =
      (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) *
        rescaledForwardMode Q_x0 P x_i).re := by
  simpa using congrArg Complex.re (show (2 : ℂ) *
      (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * P x_i * Q_x0) =
    Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * rescaledForwardMode Q_x0 P x_i by
      rw [rescaledForwardMode_apply]; ring)

/-- Equivalence between the rescaled single-mode forward ansatz and the $N \times 2$ linear
system. -/
theorem forward_rescaled_ansatz_iff_mulVec (μ ω : ℝ) (P₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q_x0 : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ) (x_i : EuclideanSpace ℝ (Fin n))
    (ρ_f ts : Fin N → ℝ) :
    (∀ j : Fin N, ρ_f j - P₀ x_i = (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) *
        rescaledForwardMode Q_x0 P x_i).re) ↔
      singleModeTrigMat ω ts *ᵥ
        ![(rescaledForwardMode Q_x0 P x_i).re, (rescaledForwardMode Q_x0 P x_i).im] =
        forwardWeightedRHS μ (P₀ x_i) ρ_f ts := by
  rw [forwardWeightedRHS_def]
  exact rescaled_ansatz_iff_singleModeTrigMat_mulVec μ ω (P₀ x_i) ρ_f ts _

/-- Three-way equivalence of the single-mode forward density expansion, the rescaled eigenfunction
expansion, and the pre-weighted $N \times 2$ linear system. -/
theorem forward_singleMode_tfae (μ ω : ℝ) (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (Q_x0 : ℂ)
    (P : EuclideanSpace ℝ (Fin n) → ℂ) (x_i : EuclideanSpace ℝ (Fin n)) (ρ_f ts : Fin N → ℝ) :
    List.TFAE
      [∀ j : Fin N, ρ_f j - P₀ x_i =
          2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) * P x_i * Q_x0).re,
       ∀ j : Fin N, ρ_f j - P₀ x_i =
          (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) *
            rescaledForwardMode Q_x0 P x_i).re,
       singleModeTrigMat ω ts *ᵥ
          ![(rescaledForwardMode Q_x0 P x_i).re, (rescaledForwardMode Q_x0 P x_i).im] =
          forwardWeightedRHS μ (P₀ x_i) ρ_f ts] := by
  tfae_have 1 ↔ 2 := forall_congr' fun j ↦ by rw [forward_singleMode_ansatz_eq_rescaled]
  tfae_have 2 ↔ 3 := forward_rescaled_ansatz_iff_mulVec μ ω P₀ Q_x0 P x_i ρ_f ts
  tfae_finish

/-- Integrating a single-mode transition density expansion over the reference box $B$ yields the
single-mode backward ansatz via `re_setIntegral_spectral_expansion_box`. -/
theorem backward_boxIntegral_singleMode_eq (μ ω t : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (P Q : EuclideanSpace ℝ (Fin n) → ℂ)
    (x_i : EuclideanSpace ℝ (Fin n)) (hP₀ : IntegrableOn P₀ B volume)
    (hP : IntegrableOn P B volume) :
    (∫ y in B, (P₀ y +
        2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * P y * Q x_i).re)) -
      (∫ z in B, P₀ z) =
      2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) *
        (∫ z in B, P z) * Q x_i).re := by
  have hbox := re_setIntegral_spectral_expansion_box (ι := Fin 1) volume ({0} : Finset (Fin 1)) B
    P₀ (fun _ ↦ Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)))
    (fun _ ↦ P) (fun _ ↦ Q x_i) hP₀ (fun _ _ ↦ hP)
  simp only [Finset.sum_singleton] at hbox; linarith

/-- Algebraic identity equating the unrescaled and rescaled backward single-mode ansätze. -/
theorem backward_singleMode_ansatz_eq_rescaled (μ ω t : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (P Q : EuclideanSpace ℝ (Fin n) → ℂ) (x_i : EuclideanSpace ℝ (Fin n)) :
    2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) *
        (∫ z in B, P z) * Q x_i).re =
      (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) *
        rescaledBackwardMode B P Q x_i).re := by
  simpa using congrArg Complex.re (show (2 : ℂ) *
      (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * (∫ z in B, P z) * Q x_i) =
    Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * rescaledBackwardMode B P Q x_i by
      rw [rescaledBackwardMode_apply]; ring)

/-- Equivalence between the rescaled single-mode backward ansatz and the $N \times 2$ linear
system. -/
theorem backward_rescaled_ansatz_iff_mulVec (μ ω : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (P Q : EuclideanSpace ℝ (Fin n) → ℂ)
    (x_i : EuclideanSpace ℝ (Fin n)) (ρ_b ts : Fin N → ℝ) :
    (∀ j : Fin N, ρ_b j - (∫ z in B, P₀ z) =
      (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) *
        rescaledBackwardMode B P Q x_i).re) ↔
      singleModeTrigMat ω ts *ᵥ
        ![(rescaledBackwardMode B P Q x_i).re, (rescaledBackwardMode B P Q x_i).im] =
        backwardWeightedRHS μ B P₀ ρ_b ts := by
  rw [backwardWeightedRHS_def]
  exact rescaled_ansatz_iff_singleModeTrigMat_mulVec μ ω (∫ z in B, P₀ z) ρ_b ts _

/-- Three-way equivalence of the single-mode backward box-integrated expansion, the rescaled
backward eigenfunction expansion, and the pre-weighted $N \times 2$ linear system. -/
theorem backward_singleMode_tfae (μ ω : ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (P Q : EuclideanSpace ℝ (Fin n) → ℂ)
    (x_i : EuclideanSpace ℝ (Fin n)) (ρ_b ts : Fin N → ℝ) :
    List.TFAE
      [∀ j : Fin N, ρ_b j - (∫ z in B, P₀ z) =
          2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) *
            (∫ z in B, P z) * Q x_i).re,
       ∀ j : Fin N, ρ_b j - (∫ z in B, P₀ z) =
          (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) *
            rescaledBackwardMode B P Q x_i).re,
       singleModeTrigMat ω ts *ᵥ
          ![(rescaledBackwardMode B P Q x_i).re, (rescaledBackwardMode B P Q x_i).im] =
          backwardWeightedRHS μ B P₀ ρ_b ts] := by
  tfae_have 1 ↔ 2 := forall_congr' fun j ↦ by rw [backward_singleMode_ansatz_eq_rescaled]
  tfae_have 2 ↔ 3 := backward_rescaled_ansatz_iff_mulVec μ ω B P₀ P Q x_i ρ_b ts
  tfae_finish

/-- For any real design matrix `A` with invertible Gram determinant, Euclidean least-squares
optimality `A.IsLeastSquaresSol (WithLp.toLp 2 y) u` is equivalent to equality with the unique OLS
estimator `WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate A y)`. -/
theorem isLeastSquaresSol_iff_eq_multipleOlsEstimate {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ ℝ} (hA : IsUnit (ProbabilityTheory.gramMatrix A).det)
    (y : ι → ℝ) (u : EuclideanSpace ℝ κ) :
    A.IsLeastSquaresSol (WithLp.toLp 2 y) u ↔
      u = WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate A y) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← ProbabilityTheory.gramMatrix_def, WithLp.ofLp_toLp,
    ← ProbabilityTheory.isMinOn_olsObjective_iff_normalEq,
    ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hA]
  exact ⟨fun h ↦ by rw [← h, WithLp.toLp_ofLp], fun h ↦ by rw [h, WithLp.ofLp_toLp]⟩

/-- Strict positivity of `ProbabilityTheory.gramDetTwo` implies invertibility of the Gram
determinant of `singleModeTrigMat ω ts`. -/
theorem isUnit_det_gramMatrix_singleModeTrigMat_of_pos {ω : ℝ} {ts : Fin N → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo
      (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j))) :
    IsUnit (ProbabilityTheory.gramMatrix (singleModeTrigMat ω ts)).det := by
  rw [singleModeTrigMat_def, ProbabilityTheory.det_gramMatrix_designMatrixTwo]
  exact isUnit_iff_ne_zero.mpr hdet.ne'

/-- Exact OLS recovery of the real and imaginary parts of `rescaledForwardMode Q_x0 P x_i` from the
single-mode forward ansatz whenever `gramDetTwo > 0`. -/
theorem multipleOlsEstimate_singleMode_forward_recovery {μ ω : ℝ}
    {P₀ : EuclideanSpace ℝ (Fin n) → ℝ} {Q_x0 : ℂ} {P : EuclideanSpace ℝ (Fin n) → ℂ}
    {x_i : EuclideanSpace ℝ (Fin n)} {ρ_f ts : Fin N → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo
      (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j)))
    (hansatz : ∀ j : Fin N, ρ_f j - P₀ x_i =
      2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) * P x_i * Q_x0).re) :
    ProbabilityTheory.multipleOlsEstimate (singleModeTrigMat ω ts)
        (forwardWeightedRHS μ (P₀ x_i) ρ_f ts) =
      ![(rescaledForwardMode Q_x0 P x_i).re, (rescaledForwardMode Q_x0 P x_i).im] := by
  have hsys := (forward_rescaled_ansatz_iff_mulVec μ ω P₀ Q_x0 P x_i ρ_f ts).mp fun j ↦
    (hansatz j).trans (forward_singleMode_ansatz_eq_rescaled μ ω (ts j) Q_x0 P x_i)
  rw [← hsys, ProbabilityTheory.multipleOlsEstimate_mulVec
    (isUnit_det_gramMatrix_singleModeTrigMat_of_pos hdet)]

/-- Unique `Matrix.IsLeastSquaresSol` characterization for the single-mode forward system. -/
theorem isLeastSquaresSol_singleMode_forward_iff {μ ω : ℝ}
    {P₀ : EuclideanSpace ℝ (Fin n) → ℝ} {Q_x0 : ℂ} {P : EuclideanSpace ℝ (Fin n) → ℂ}
    {x_i : EuclideanSpace ℝ (Fin n)} {ρ_f ts : Fin N → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo
      (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j)))
    (hansatz : ∀ j : Fin N, ρ_f j - P₀ x_i =
      2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) * P x_i * Q_x0).re)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (singleModeTrigMat ω ts).IsLeastSquaresSol
        (WithLp.toLp 2 (forwardWeightedRHS μ (P₀ x_i) ρ_f ts)) u ↔
      u = WithLp.toLp 2
        ![(rescaledForwardMode Q_x0 P x_i).re, (rescaledForwardMode Q_x0 P x_i).im] := by
  rw [isLeastSquaresSol_iff_eq_multipleOlsEstimate
    (isUnit_det_gramMatrix_singleModeTrigMat_of_pos hdet),
    multipleOlsEstimate_singleMode_forward_recovery hdet hansatz]

/-- Exact OLS recovery of the real and imaginary parts of `rescaledBackwardMode B P Q x_i` from the
single-mode backward ansatz whenever `gramDetTwo > 0`. -/
theorem multipleOlsEstimate_singleMode_backward_recovery {μ ω : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {P₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P Q : EuclideanSpace ℝ (Fin n) → ℂ} {x_i : EuclideanSpace ℝ (Fin n)} {ρ_b ts : Fin N → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo
      (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j)))
    (hansatz : ∀ j : Fin N, ρ_b j - (∫ z in B, P₀ z) =
      2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) *
        (∫ z in B, P z) * Q x_i).re) :
    ProbabilityTheory.multipleOlsEstimate (singleModeTrigMat ω ts)
        (backwardWeightedRHS μ B P₀ ρ_b ts) =
      ![(rescaledBackwardMode B P Q x_i).re, (rescaledBackwardMode B P Q x_i).im] := by
  have hsys := (backward_rescaled_ansatz_iff_mulVec μ ω B P₀ P Q x_i ρ_b ts).mp fun j ↦
    (hansatz j).trans (backward_singleMode_ansatz_eq_rescaled μ ω (ts j) B P Q x_i)
  rw [← hsys, ProbabilityTheory.multipleOlsEstimate_mulVec
    (isUnit_det_gramMatrix_singleModeTrigMat_of_pos hdet)]

/-- Unique `Matrix.IsLeastSquaresSol` characterization for the single-mode backward system. -/
theorem isLeastSquaresSol_singleMode_backward_iff {μ ω : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {P₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P Q : EuclideanSpace ℝ (Fin n) → ℂ} {x_i : EuclideanSpace ℝ (Fin n)} {ρ_b ts : Fin N → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo
      (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j)))
    (hansatz : ∀ j : Fin N, ρ_b j - (∫ z in B, P₀ z) =
      2 * (Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) *
        (∫ z in B, P z) * Q x_i).re)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (singleModeTrigMat ω ts).IsLeastSquaresSol
        (WithLp.toLp 2 (backwardWeightedRHS μ B P₀ ρ_b ts)) u ↔
      u = WithLp.toLp 2
        ![(rescaledBackwardMode B P Q x_i).re, (rescaledBackwardMode B P Q x_i).im] := by
  rw [isLeastSquaresSol_iff_eq_multipleOlsEstimate
    (isUnit_det_gramMatrix_singleModeTrigMat_of_pos hdet),
    multipleOlsEstimate_singleMode_backward_recovery hdet hansatz]

end SingleModeLeastSquares

section BiorthonormalNormalization
variable {n : ℕ}

/-- Biorthonormal inner-product recovery for `rescaledForwardMode`: if $\int_R P(x) Q^*(x)\,dx = 1$
and $Q_{x_0} \ne 0$, then $s = \int_R \tilde{P}(x) Q^*(x)\,dx = 2 Q_{x_0} \ne 0$, rescaling by
$s^{-1}$ recovers $P$ identically, and restores $\int_R (s^{-1} \tilde{P}(x)) Q^*(x)\,dx = 1$. -/
theorem rescaledForwardMode_biorthonormal_recovery {R : Set (EuclideanSpace ℝ (Fin n))}
    {Q_x0 : ℂ} {P Q_star : EuclideanSpace ℝ (Fin n) → ℂ}
    (hpair : ∫ x in R, P x * Q_star x = 1) (hQ0 : Q_x0 ≠ 0) :
    let s : ℂ := ∫ x in R, rescaledForwardMode Q_x0 P x * Q_star x
    s = 2 * Q_x0 ∧ s ≠ 0 ∧ (fun x ↦ s⁻¹ * rescaledForwardMode Q_x0 P x) = P ∧
      ∫ x in R, (s⁻¹ * rescaledForwardMode Q_x0 P x) * Q_star x = 1 := by
  intro s
  have hs : s = 2 * Q_x0 := by
    dsimp [s]; rw [show (fun x ↦ rescaledForwardMode Q_x0 P x * Q_star x) =
      fun x ↦ (2 * Q_x0) * (P x * Q_star x) by ext x; rw [rescaledForwardMode_apply, mul_assoc],
      integral_const_mul, hpair, mul_one]
  have hs_ne : s ≠ 0 := hs ▸ mul_ne_zero two_ne_zero hQ0
  have hrec : (fun x ↦ s⁻¹ * rescaledForwardMode Q_x0 P x) = P := by
    ext x; rw [rescaledForwardMode_apply, ← hs, inv_mul_cancel_left₀ hs_ne]
  refine ⟨hs, hs_ne, hrec, ?_⟩
  rwa [show (fun x ↦ (s⁻¹ * rescaledForwardMode Q_x0 P x) * Q_star x) =
    fun x ↦ P x * Q_star x from funext fun x ↦ by rw [congrFun hrec x]]

/-- Biorthonormal inner-product recovery for `rescaledBackwardMode`: if $\int_R P(x) Q(x)\,dx = 1$
and $\int_B P_{\mathrm{ref}}(z)\,dz \ne 0$, then $s = \int_R P(x) \tilde{Q}(x)\,dx =
2 \int_B P_{\mathrm{ref}}(z)\,dz \ne 0$, rescaling by $s^{-1}$ recovers $Q$ identically, and
restores $\int_R P(x) (s^{-1} \tilde{Q}(x))\,dx = 1$. -/
theorem rescaledBackwardMode_biorthonormal_recovery {R B : Set (EuclideanSpace ℝ (Fin n))}
    {P P_ref Q : EuclideanSpace ℝ (Fin n) → ℂ}
    (hpair : ∫ x in R, P x * Q x = 1) (hB : ∫ z in B, P_ref z ≠ 0) :
    let s : ℂ := ∫ x in R, P x * rescaledBackwardMode B P_ref Q x
    s = 2 * (∫ z in B, P_ref z) ∧ s ≠ 0 ∧ (fun x ↦ s⁻¹ * rescaledBackwardMode B P_ref Q x) = Q ∧
      ∫ x in R, P x * (s⁻¹ * rescaledBackwardMode B P_ref Q x) = 1 := by
  intro s
  have hs : s = 2 * (∫ z in B, P_ref z) := by
    dsimp [s]; rw [show (fun x ↦ P x * rescaledBackwardMode B P_ref Q x) =
      fun x ↦ (2 * ∫ z in B, P_ref z) * (P x * Q x) by
        ext x; rw [rescaledBackwardMode_apply]; ring, integral_const_mul, hpair, mul_one]
  have hs_ne : s ≠ 0 := hs ▸ mul_ne_zero two_ne_zero hB
  have hrec : (fun x ↦ s⁻¹ * rescaledBackwardMode B P_ref Q x) = Q := by
    ext x; rw [rescaledBackwardMode_apply, ← hs, inv_mul_cancel_left₀ hs_ne]
  refine ⟨hs, hs_ne, hrec, ?_⟩
  rwa [show (fun x ↦ P x * (s⁻¹ * rescaledBackwardMode B P_ref Q x)) =
    fun x ↦ P x * Q x from funext fun x ↦ by rw [congrFun hrec x]]

end BiorthonormalNormalization

section MultiModeLeastSquares
variable {n M N : ℕ}

/-- Augmented $N \times 2M$ least-squares design matrix with columns
$e^{\mu_k t_j} \cos(\omega_k t_j)$ at `(k, 0)` and $-e^{\mu_k t_j} \sin(\omega_k t_j)$ at
`(k, 1)`. -/
noncomputable def multiModeSignDesignMat (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    Matrix (Fin N) (Fin M × Fin 2) ℝ :=
  Matrix.of fun j p ↦ Fin.cases (Real.exp (μ p.1 * ts j) * Real.cos (ω p.1 * ts j))
    (fun _ ↦ -(Real.exp (μ p.1 * ts j) * Real.sin (ω p.1 * ts j))) p.2
lemma multiModeSignDesignMat_def (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    multiModeSignDesignMat μ ω ts = Matrix.of fun j p ↦ Fin.cases
      (Real.exp (μ p.1 * ts j) * Real.cos (ω p.1 * ts j))
      (fun _ ↦ -(Real.exp (μ p.1 * ts j) * Real.sin (ω p.1 * ts j))) p.2 := by rfl
@[simp, grind =] lemma multiModeSignDesignMat_apply_zero (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (j : Fin N) (k : Fin M) :
    multiModeSignDesignMat μ ω ts j (k, 0) = Real.exp (μ k * ts j) * Real.cos (ω k * ts j) := by
  rfl
@[simp, grind =] lemma multiModeSignDesignMat_apply_one (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (j : Fin N) (k : Fin M) :
    multiModeSignDesignMat μ ω ts j (k, 1) = -(Real.exp (μ k * ts j) * Real.sin (ω k * ts j)) := by
  rfl

/-- Involutive sign-flip map negating the sine-component entries `(k, 1)` of a $2M$-vector. -/
def modeSignFlip (v : Fin M × Fin 2 → ℝ) (p : Fin M × Fin 2) : ℝ :=
  Fin.cases (v (p.1, 0)) (fun _ ↦ -v (p.1, 1)) p.2
lemma modeSignFlip_def (v : Fin M × Fin 2 → ℝ) :
    modeSignFlip v = fun p ↦ Fin.cases (v (p.1, 0)) (fun _ ↦ -v (p.1, 1)) p.2 := by rfl
@[simp, grind =] lemma modeSignFlip_apply_zero (v : Fin M × Fin 2 → ℝ) (k : Fin M) :
    modeSignFlip v (k, 0) = v (k, 0) := by rfl
@[simp, grind =] lemma modeSignFlip_apply_one (v : Fin M × Fin 2 → ℝ) (k : Fin M) :
    modeSignFlip v (k, 1) = -v (k, 1) := by rfl

/-- `modeSignFlip` is an involution (`modeSignFlip (modeSignFlip v) = v`). -/
@[simp] theorem modeSignFlip_involutive (v : Fin M × Fin 2 → ℝ) :
    modeSignFlip (modeSignFlip v) = v := by ext ⟨k, s⟩; fin_cases s <;> simp

/-- `modeSignFlip` is injective. -/
theorem modeSignFlip_injective : Function.Injective (modeSignFlip (M := M)) :=
  Function.Involutive.injective modeSignFlip_involutive

/-- Packing of $M$ complex mode coefficients `z : Fin M → ℂ` into `Fin M × Fin 2 → ℝ`. -/
def modeCoeffVec (z : Fin M → ℂ) (p : Fin M × Fin 2) : ℝ :=
  Fin.cases (z p.1).re (fun _ ↦ (z p.1).im) p.2
lemma modeCoeffVec_def (z : Fin M → ℂ) :
    modeCoeffVec z = fun p ↦ Fin.cases (z p.1).re (fun _ ↦ (z p.1).im) p.2 := by rfl
@[simp, grind =] lemma modeCoeffVec_apply_zero (z : Fin M → ℂ) (k : Fin M) :
    modeCoeffVec z (k, 0) = (z k).re := by rfl
@[simp, grind =] lemma modeCoeffVec_apply_one (z : Fin M → ℂ) (k : Fin M) :
    modeCoeffVec z (k, 1) = (z k).im := by rfl

/-- `modeCoeffVec` is injective. -/
theorem modeCoeffVec_injective : Function.Injective (modeCoeffVec (M := M)) :=
  fun _ _ h ↦ funext fun k ↦ Complex.ext (congrFun h (k, 0)) (congrFun h (k, 1))

private lemma signDiag_ne_zero (p : Fin M × Fin 2) :
    (if (p.2 : Fin 2) = 0 then (1 : ℝ) else -1) ≠ 0 := by
  rcases p with ⟨_, s⟩; fin_cases s <;> simp

/-- Diagonal column-sign factorization `multiModeSignDesignMat = lsqDesignMat * diagonal (±1)`. -/
theorem multiModeSignDesignMat_eq_lsqDesignMat_mul_diagonal (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    multiModeSignDesignMat μ ω ts =
      lsqDesignMat μ ω ts *
        Matrix.diagonal (fun p ↦ if (p.2 : Fin 2) = 0 then (1 : ℝ) else -1) := by
  ext j ⟨k, s⟩; rw [Matrix.mul_diagonal]; fin_cases s <;> simp

/-- Matrix-vector equivalence `multiModeSignDesignMat μ ω ts *ᵥ u =
lsqDesignMat μ ω ts *ᵥ modeSignFlip u`. -/
theorem multiModeSignDesignMat_mulVec_eq_lsqDesignMat_mulVec (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (u : Fin M × Fin 2 → ℝ) :
    multiModeSignDesignMat μ ω ts *ᵥ u = lsqDesignMat μ ω ts *ᵥ modeSignFlip u := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    multiModeSignDesignMat_apply_zero, multiModeSignDesignMat_apply_one, lsqDesignMat_apply,
    modeBasis_apply_zero, modeBasis_apply_one, modeSignFlip_apply_zero, modeSignFlip_apply_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Inverse matrix-vector equivalence `lsqDesignMat μ ω ts *ᵥ v =
multiModeSignDesignMat μ ω ts *ᵥ modeSignFlip v`. -/
theorem lsqDesignMat_mulVec_eq_multiModeSignDesignMat_mulVec (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (v : Fin M × Fin 2 → ℝ) :
    lsqDesignMat μ ω ts *ᵥ v = multiModeSignDesignMat μ ω ts *ᵥ modeSignFlip v := by
  rw [multiModeSignDesignMat_mulVec_eq_lsqDesignMat_mulVec, modeSignFlip_involutive]

/-- Exact equality of the Gram determinants of `multiModeSignDesignMat` and `lsqDesignMat`. -/
theorem det_gramMatrix_multiModeSignDesignMat (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    (ProbabilityTheory.gramMatrix (multiModeSignDesignMat μ ω ts)).det =
      (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det := by
  let c : Fin M × Fin 2 → ℝ := fun p ↦ if (p.2 : Fin 2) = 0 then 1 else -1
  have hgram : ProbabilityTheory.gramMatrix (multiModeSignDesignMat μ ω ts) =
      Matrix.diagonal c * ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts) *
        Matrix.diagonal c := by
    rw [ProbabilityTheory.gramMatrix_def, ProbabilityTheory.gramMatrix_def,
      multiModeSignDesignMat_eq_lsqDesignMat_mul_diagonal μ ω ts, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
    simp only [c, Matrix.mul_assoc]
  have hD_sq : (Matrix.diagonal c).det * (Matrix.diagonal c).det = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun ⟨_, s⟩ _ ↦ ?_
    fin_cases s <;> simp [c]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hD_sq, one_mul]

/-- Gram-determinant invertibility for `multiModeSignDesignMat` matches `lsqDesignMat`. -/
theorem isUnit_det_gramMatrix_multiModeSignDesignMat_iff (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) :
    IsUnit (ProbabilityTheory.gramMatrix (multiModeSignDesignMat μ ω ts)).det ↔
      IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det := by
  rw [det_gramMatrix_multiModeSignDesignMat]

/-- Evaluating `multiModeSignDesignMat μ ω ts *ᵥ modeCoeffVec z` expands as the $M$-mode real-part
sum $\sum_{k=0}^{M-1} \Re[\exp((\mu_k + i\omega_k) t_j) z_k]$. -/
theorem multiModeSignDesignMat_mulVec_modeCoeffVec (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (z : Fin M → ℂ) (j : Fin N) :
    (multiModeSignDesignMat μ ω ts *ᵥ modeCoeffVec z) j =
      ∑ k : Fin M, (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (ts j : ℂ)) * z k).re := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    multiModeSignDesignMat_apply_zero, multiModeSignDesignMat_apply_one, modeCoeffVec_apply_zero,
    modeCoeffVec_apply_one, re_exp_mul_eq_trig_combination]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Equivalence between the $M$-mode forward expansion and the linear system with design matrix
`multiModeSignDesignMat μ ω ts`. -/
theorem multiMode_forward_expansion_iff_mulVec (μ ω : Fin M → ℝ)
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (Q_x0 : Fin M → ℂ)
    (P : Fin M → EuclideanSpace ℝ (Fin n) → ℂ) (x_i : EuclideanSpace ℝ (Fin n))
    (ρ_f ts : Fin N → ℝ) :
    (∀ j : Fin N, ρ_f j - P₀ x_i - ∑ k : Fin M, Real.exp (μ k * ts j) *
        (Real.cos (ω k * ts j) * (rescaledForwardMode (Q_x0 k) (P k) x_i).re -
          Real.sin (ω k * ts j) * (rescaledForwardMode (Q_x0 k) (P k) x_i).im) = 0) ↔
      multiModeSignDesignMat μ ω ts *ᵥ
        modeCoeffVec (fun k ↦ rescaledForwardMode (Q_x0 k) (P k) x_i) =
        fun j ↦ ρ_f j - P₀ x_i := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [multiModeSignDesignMat_mulVec_modeCoeffVec]
  simp only [re_exp_mul_eq_trig_combination]; constructor <;> intro h <;> linarith

/-- Integrating an $M$-mode transition density expansion over the reference box $B$ yields the
$M$-mode rescaled backward sum via `re_setIntegral_spectral_expansion_box`. -/
theorem multiMode_backward_boxIntegral_eq (μ ω : Fin M → ℝ) (t : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) (P₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (P Q : Fin M → EuclideanSpace ℝ (Fin n) → ℂ) (x_i : EuclideanSpace ℝ (Fin n))
    (hP₀ : IntegrableOn P₀ B volume) (hP : ∀ k : Fin M, IntegrableOn (P k) B volume) :
    (∫ y in B, (P₀ y + 2 * ∑ k : Fin M,
        (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (t : ℂ)) * P k y * Q k x_i).re)) -
      (∫ z in B, P₀ z) =
      ∑ k : Fin M, (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (t : ℂ)) *
        rescaledBackwardMode B (P k) (Q k) x_i).re := by
  have hbox := re_setIntegral_spectral_expansion_box volume (Finset.univ : Finset (Fin M)) B P₀
    (fun k ↦ Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (t : ℂ)))
    P (fun k ↦ Q k x_i) hP₀ (fun k _ ↦ hP k)
  have hsum : 2 * (∑ k : Fin M, (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (t : ℂ)) *
        (∫ y in B, P k y) * Q k x_i).re) =
      ∑ k : Fin M, (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (t : ℂ)) *
        rescaledBackwardMode B (P k) (Q k) x_i).re := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦
      backward_singleMode_ansatz_eq_rescaled (μ k) (ω k) t B (P k) (Q k) x_i
  linarith

/-- Equivalence between the $M$-mode backward expansion and the linear system with design matrix
`multiModeSignDesignMat μ ω ts`. -/
theorem multiMode_backward_expansion_iff_mulVec (μ ω : Fin M → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) (P₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (P Q : Fin M → EuclideanSpace ℝ (Fin n) → ℂ) (x_i : EuclideanSpace ℝ (Fin n))
    (ρ_b ts : Fin N → ℝ) :
    (∀ j : Fin N, ρ_b j - (∫ z in B, P₀ z) - ∑ k : Fin M, Real.exp (μ k * ts j) *
        (Real.cos (ω k * ts j) * (rescaledBackwardMode B (P k) (Q k) x_i).re -
          Real.sin (ω k * ts j) * (rescaledBackwardMode B (P k) (Q k) x_i).im) = 0) ↔
      multiModeSignDesignMat μ ω ts *ᵥ
        modeCoeffVec (fun k ↦ rescaledBackwardMode B (P k) (Q k) x_i) =
        fun j ↦ ρ_b j - ∫ z in B, P₀ z := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [multiModeSignDesignMat_mulVec_modeCoeffVec]
  simp only [re_exp_mul_eq_trig_combination]; constructor <;> intro h <;> linarith

/-- Sign-flip relation between the OLS estimators of `multiModeSignDesignMat` and `lsqDesignMat`. -/
theorem multipleOlsEstimate_multiModeSignDesignMat_eq_modeSignFlip
    {μ ω : Fin M → ℝ} {ts : Fin N → ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det) (y : Fin N → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (multiModeSignDesignMat μ ω ts) y =
      modeSignFlip (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) y) := by
  ext ⟨k, s⟩
  rw [multiModeSignDesignMat_eq_lsqDesignMat_mul_diagonal,
    ProbabilityTheory.multipleOlsEstimate_mul_diagonal signDiag_ne_zero hX]
  fin_cases s <;> simp

/-- Exact $M$-mode OLS recovery: when `(gramMatrix (lsqDesignMat μ ω ts)).det` is a unit,
`multipleOlsEstimate (multiModeSignDesignMat μ ω ts)` uniquely recovers `modeCoeffVec z`. -/
theorem multipleOlsEstimate_multiMode_recovery {μ ω : Fin M → ℝ} {ts : Fin N → ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det)
    {z : Fin M → ℂ} {y : Fin N → ℝ}
    (hy : ∀ j : Fin N, y j =
      ∑ k : Fin M, (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (ts j : ℂ)) * z k).re) :
    ProbabilityTheory.multipleOlsEstimate (multiModeSignDesignMat μ ω ts) y = modeCoeffVec z := by
  have hy_vec : y = multiModeSignDesignMat μ ω ts *ᵥ modeCoeffVec z :=
    funext fun j ↦ (hy j).trans (multiModeSignDesignMat_mulVec_modeCoeffVec μ ω ts z j).symm
  rw [hy_vec, ProbabilityTheory.multipleOlsEstimate_mulVec
    ((isUnit_det_gramMatrix_multiModeSignDesignMat_iff μ ω ts).mpr hX)]

/-- Unique `Matrix.IsLeastSquaresSol` characterization for `multiModeSignDesignMat` when
`(gramMatrix (lsqDesignMat μ ω ts)).det` is a unit. -/
theorem isLeastSquaresSol_multiModeSignDesignMat_iff {μ ω : Fin M → ℝ} {ts : Fin N → ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det)
    (y : Fin N → ℝ) (u : EuclideanSpace ℝ (Fin M × Fin 2)) :
    (multiModeSignDesignMat μ ω ts).IsLeastSquaresSol (WithLp.toLp 2 y) u ↔
      u = WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (multiModeSignDesignMat μ ω ts) y) :=
  isLeastSquaresSol_iff_eq_multipleOlsEstimate
    ((isUnit_det_gramMatrix_multiModeSignDesignMat_iff μ ω ts).mpr hX) y u

/-- Uniform equipartition $M$-mode OLS recovery across all initial times `T_s : ℝ` for `N ≥ N₀`. -/
theorem exists_uniform_multiMode_ols_recovery (μ ω : Fin M → ℝ) {L : ℝ} (hL : 0 < L)
    (hω : ∀ k, ω k ≠ 0) (hpair : ∀ k₁ k₂, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|)) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ T_s : ℝ,
      IsUnit (ProbabilityTheory.gramMatrix
        (multiModeSignDesignMat μ ω (equipartitionTime N T_s L))).det ∧
      ∀ z : Fin M → ℂ,
        ProbabilityTheory.multipleOlsEstimate
          (multiModeSignDesignMat μ ω (equipartitionTime N T_s L))
          (fun j ↦ ∑ k : Fin M, (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) *
            (equipartitionTime N T_s L j : ℂ)) * z k).re) = modeCoeffVec z := by
  obtain ⟨_, _, N₀, hN₀, hcond⟩ := exists_uniform_normGramMat_lower_bound μ ω hL hω hpair
  refine ⟨N₀, hN₀, fun N hN T_s ↦ ?_⟩
  have hunit := (hcond N hN T_s).2
  exact ⟨(isUnit_det_gramMatrix_multiModeSignDesignMat_iff μ ω _).mpr hunit,
    fun z ↦ multipleOlsEstimate_multiMode_recovery hunit fun _ ↦ rfl⟩

/-- Purely real eigenmode reduction: when `ω_k = 0` and `z.im = 0`, the complex mode term and its
trigonometric expansion both reduce identically to `Real.exp (μ_k * t) * z.re`. -/
theorem real_eigenmode_term_eq (μ_k t : ℝ) {z : ℂ} (hz : z.im = 0) :
    (Complex.exp (((μ_k : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * (t : ℂ)) * z).re =
      Real.exp (μ_k * t) * z.re ∧
    Real.exp (μ_k * t) * (Real.cos (0 * t) * z.re - Real.sin (0 * t) * z.im) =
      Real.exp (μ_k * t) * z.re := by
  rw [re_exp_mul_eq_trig_combination, hz]; simp

/-- Singularity of the unreduced $2M \times 2M$ Gram matrix of `multiModeSignDesignMat` when some
mode `k₀` has zero frequency `ω k₀ = 0`. -/
theorem det_gramMatrix_multiModeSignDesignMat_eq_zero_of_freq_zero
    (μ ω : Fin M → ℝ) (ts : Fin N → ℝ) (k₀ : Fin M) (hω : ω k₀ = 0) :
    (ProbabilityTheory.gramMatrix (multiModeSignDesignMat μ ω ts)).det = 0 ∧
      ¬ IsUnit (ProbabilityTheory.gramMatrix (multiModeSignDesignMat μ ω ts)).det := by
  rw [det_gramMatrix_multiModeSignDesignMat]
  exact det_gramMatrix_lsqDesignMat_eq_zero_of_freq_zero μ ω ts k₀ hω

/-- Concrete single-mode forward eigenfunction OLS witness on `EuclideanSpace ℝ (Fin 1)` with a
genuine `IsForwardEigenpair` (`P(x) = sin(x₀)`), `Q_x0 = 1 + I ≠ 0`, `μ = -1`, `ω = π / 2`, and
`ts = ![0, 1]`: `gramDetTwo = 1 > 0` and `multipleOlsEstimate` recovers `![2, 2]` at `π / 2`. -/
theorem singleMode_forward_ols_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ Real.sqrt 2
    let P : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (Real.sin (x 0) : ℂ)
    let Q_x0 : ℂ := 1 + Complex.I
    let x_i : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.pi / 2)
    let ts : Fin 2 → ℝ := ![0, 1]
    let ω : ℝ := Real.pi / 2
    let ρ_f : Fin 2 → ℝ := fun j ↦
      2 * (Complex.exp (((-1 : ℂ) + Complex.I * (ω : ℂ)) * (ts j : ℂ)) * P x_i * Q_x0).re
    IsForwardEigenpair f g Set.univ (-1) (rescaledForwardMode Q_x0 P) ∧
      ProbabilityTheory.gramDetTwo
        (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j)) = 1 ∧
      ProbabilityTheory.multipleOlsEstimate (singleModeTrigMat ω ts)
        (forwardWeightedRHS (-1) 0 ρ_f ts) = ![2, 2] := by
  intro f g P Q_x0 x_i ts ω ρ_f
  obtain ⟨_, hP_eig, _, _⟩ := dirichlet_eigenpair_biorthogonality_witness
  have hQ0 : Q_x0 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [Q_x0] at this
  have hresc_eig : IsForwardEigenpair f g Set.univ (-1) (rescaledForwardMode Q_x0 P) :=
    hP_eig.rescaledForwardMode isOpen_univ contDiffOn_const (fun _ _ ↦ contDiffOn_const) hQ0
  have hdet : ProbabilityTheory.gramDetTwo
      (fun j ↦ Real.cos (ω * ts j)) (fun j ↦ -Real.sin (ω * ts j)) = 1 := by
    rw [ProbabilityTheory.gramDetTwo_apply]; simp [Fin.sum_univ_two, ω, ts]
  have hrec := multipleOlsEstimate_singleMode_forward_recovery (P₀ := fun _ ↦ 0)
    (Q_x0 := Q_x0) (P := P) (x_i := x_i) (ρ_f := ρ_f) (ts := ts) (μ := -1) (ω := ω)
    (by linarith : 0 < ProbabilityTheory.gramDetTwo _ _) (fun j ↦ by simp [ρ_f])
  have hval : ![(rescaledForwardMode Q_x0 P x_i).re, (rescaledForwardMode Q_x0 P x_i).im] =
      ![(2 : ℝ), 2] := by
    have hPx : P x_i = 1 := by simp [P, x_i, EuclideanSpace.single]
    ext k; fin_cases k <;> simp [rescaledForwardMode_apply, hPx, Q_x0]
  exact ⟨hresc_eig, hdet, hrec.trans hval⟩

/-- Concrete multi-mode (`M = 1, N = 2`) equipartition witness at `μ = ![-1]`, `ω = ![1]`,
`T_s = 0`, `L = 1`, recovering `z = ![3 - 4 * I]` via `multipleOlsEstimate`. -/
theorem multiMode_ols_equipartition_witness :
    let μ : Fin 1 → ℝ := ![-1]
    let ω : Fin 1 → ℝ := ![1]
    let ts : Fin 2 → ℝ := equipartitionTime 2 0 1
    let z : Fin 1 → ℂ := ![3 - 4 * Complex.I]
    let y : Fin 2 → ℝ := fun j ↦
      ∑ k : Fin 1, (Complex.exp (((μ k : ℂ) + Complex.I * (ω k : ℂ)) * (ts j : ℂ)) * z k).re
    IsUnit (ProbabilityTheory.gramMatrix (multiModeSignDesignMat μ ω ts)).det ∧
      ProbabilityTheory.multipleOlsEstimate (multiModeSignDesignMat μ ω ts) y = modeCoeffVec z ∧
      modeCoeffVec z (0, 0) = 3 ∧ modeCoeffVec z (0, 1) = -4 := by
  intro μ ω ts z y
  have hunit := lsqDesignMat_fin_one_two_witness.1
  exact ⟨(isUnit_det_gramMatrix_multiModeSignDesignMat_iff μ ω ts).mpr hunit,
    multipleOlsEstimate_multiMode_recovery hunit fun _ ↦ rfl, by simp [z], by simp [z]⟩

end MultiModeLeastSquares

end Papers.arxiv_2508_20339
