module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Papers.arxiv_2502_02136.Defs
public import Papers.arxiv_2502_02136.NumericalMethods
public import Papers.arxiv_2502_02136.SteadyStateFlat

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bifurcation Linearization and Circulant Spectral Analysis

This module formalizes Appendix B of the paper: the rescaled flat-solution perturbation operator
$\mathcal{F}_\bullet$, its real $2 \times 2$ block linearization $M + J_\bullet + K_\bullet$,
Fourier-mode diagonalization into $2 \times 2$ blocks $\widehat{L}_k$ and derivation of the
continuous dispersion relations, similarity reduction of the discrete flat-state continuation
Jacobian $\partial_U G_h(U_\bullet, \lambda)$, circulant and all-ones eigenvector analysis,
discrete block diagonalization into $\widehat{L}_{N,k}$, and the continuum limit
$\omega_{N,k} \to k^2$ as $N \to \infty$.

## Main declarations

- `rescaledLLEOperator`, `linearizedFlatRealOp`, `rescaled_linearization_real_blocks`: rescaled
  operator $\mathcal{F}_\bullet(v) = \psi_\bullet^{-1}\mathcal{F}(\psi_\bullet(1 + v))$ and its
  real-block Fréchet derivative at $v = 0$.
- `contBifBlock`, `linearizedFlatRealOp_cos`, `linearizedFlatRealOp_sin`,
  `contBifBlock_det_eq_zero_iff`: Fourier-mode $2 \times 2$ blocks $\widehat{L}_k$ and their
  zero-determinant dispersion relations.
- `flatDiscreteVec`, `flatSimilarityMat`, `allOnesMat`, `discSimilarityTarget`,
  `fdContinuationJacobian_flat_mul_similarity`: orthogonal-type similarity reduction of the
  discrete Jacobian at a flat solution.
- `circulantEigval`, `circulantCosVec`, `circulantSinVec`, `fdCirculantMat_mulVec_cos`,
  `fdCirculantMat_mulVec_sin`, `allOnesMat_mulVec_cos_zero`, `allOnesMat_mulVec_cos_of_pos`,
  `allOnesMat_mulVec_sin`: real trigonometric eigenvectors of the finite-difference circulant and
  all-ones matrices.
- `discWaveNumber`, `discBifBlock`, `discSimilarityTarget_mulVec_cos`,
  `discSimilarityTarget_mulVec_sin`, `tendsto_discWaveNumber`: discrete $2 \times 2$ blocks
  $\widehat{L}_{N,k}$ and convergence of $\omega_{N,k}$ to $k^2$.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Appendix B
  (`\ref{app:1125}`, Equations `\eqref{eq:M+J+K}`, `\eqref{eq:Lk}`, `\eqref{eq:disp}`,
  `\eqref{eq:MN+JN+KN}`, and `\eqref{eq:LNk}`).

## Formalization notes

- In Appendix B (`article_1.tex`, lines 1375 and 1400, `\eqref{eq:MN+JN+KN}`), substituting
  $h = 2\pi / N$ into $\frac{\sigma h}{\pi}(2 U U^\top)$ gives $\frac{4\sigma}{N} U U^\top$,
  whereas the preprint omits the factor of $2$ and prints $\frac{2\sigma}{N}$; the subsequent
  formula `\eqref{eq:LNk}` (line 1427) uses the exact coefficient $4\sigma\rho_\bullet\delta_{0k}$.
  `discSimilarityTarget` uses the exact coefficient $4\sigma / N$.
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real Matrix Filter Topology intervalIntegral

/-! ### 1. Rescaled Operator and Linearization (`\eqref{eq:M+J+K}`) -/

/-- The rescaled spatial operator
$\mathcal{F}_\bullet(v)(\theta) = \psi_\bullet^{-1}\mathcal{F}(\psi_\bullet(1 + v))(\theta)$
around a nonzero flat amplitude $\psi_\bullet$. -/
@[expose]
noncomputable def rescaledLLEOperator (β α σ F : ℝ) (ψ_bullet : ℂ) (v : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ψ_bullet⁻¹ * lleSpatialOperator β α σ F (fun ζ ↦ ψ_bullet * (1 + v ζ)) θ

lemma rescaledLLEOperator_def (β α σ F : ℝ) (ψ_bullet : ℂ) (v : ℝ → ℂ) (θ : ℝ) :
    rescaledLLEOperator β α σ F ψ_bullet v θ =
      ψ_bullet⁻¹ * lleSpatialOperator β α σ F (fun ζ ↦ ψ_bullet * (1 + v ζ)) θ := rfl

/-- At a flat steady-state solution $\psi_\bullet$, the rescaled operator vanishes at $v = 0$. -/
lemma rescaledLLEOperator_zero_of_flat {β α σ F : ℝ} {ψ_bullet : ℂ}
    (hflat : lleSpatialOperator β α σ F (fun _ ↦ ψ_bullet) 0 = 0) (θ : ℝ) :
    rescaledLLEOperator β α σ F ψ_bullet (fun _ ↦ 0) θ = 0 := by
  have hconst : lleSpatialOperator β α σ F (fun _ ↦ ψ_bullet) θ =
      lleSpatialOperator β α σ F (fun _ ↦ ψ_bullet) 0 := by
    simp [lleSpatialOperator_def]
  simp [rescaledLLEOperator_def, hconst, hflat]

/-- The $2 \times 2$ real block-operator linearization $(M + J_\bullet + K_\bullet)(w_1, w_2)^\top$
of $\mathcal{F}_\bullet$ at $0$ in coordinates $(\mathrm{Im}, -\mathrm{Re})^\top$. -/
@[expose]
noncomputable def linearizedFlatRealOp (β α σ ρ_bullet : ℝ) (w₁ w₂ : ℝ → ℝ) (θ : ℝ) : ℝ × ℝ :=
  (-(β / 2) * deriv (deriv w₁) θ - α * w₁ θ - w₂ θ +
      ρ_bullet * (3 + 2 * σ) * w₁ θ +
      2 * σ * ρ_bullet * ((1 / Real.pi) * ∫ ζ in (-Real.pi)..Real.pi, w₁ ζ),
    w₁ θ - (β / 2) * deriv (deriv w₂) θ - α * w₂ θ +
      ρ_bullet * (1 + 2 * σ) * w₂ θ)

lemma linearizedFlatRealOp_def (β α σ ρ_bullet : ℝ) (w₁ w₂ : ℝ → ℝ) (θ : ℝ) :
    linearizedFlatRealOp β α σ ρ_bullet w₁ w₂ θ =
      (-(β / 2) * deriv (deriv w₁) θ - α * w₁ θ - w₂ θ +
          ρ_bullet * (3 + 2 * σ) * w₁ θ +
          2 * σ * ρ_bullet * ((1 / Real.pi) * ∫ ζ in (-Real.pi)..Real.pi, w₁ ζ),
        w₁ θ - (β / 2) * deriv (deriv w₂) θ - α * w₂ θ +
          ρ_bullet * (1 + 2 * σ) * w₂ θ) := rfl

private lemma deriv_deriv_complex_of_real {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) (θ : ℝ) :
    deriv (deriv (fun ζ : ℝ ↦ (w₁ ζ : ℂ) + Complex.I * (w₂ ζ : ℂ))) θ =
      ((deriv (deriv w₁) θ : ℝ) : ℂ) + Complex.I * ((deriv (deriv w₂) θ : ℝ) : ℂ) := by
  have hd1₁ : Differentiable ℝ w₁ := hw₁.differentiable (by norm_num)
  have hd1₂ : Differentiable ℝ w₂ := hw₂.differentiable (by norm_num)
  have hc1₁ : ContDiff ℝ 1 (deriv w₁) := (contDiff_succ_iff_deriv.mp hw₁).2.2
  have hc1₂ : ContDiff ℝ 1 (deriv w₂) := (contDiff_succ_iff_deriv.mp hw₂).2.2
  have hd2₁ : Differentiable ℝ (deriv w₁) := hc1₁.differentiable (by norm_num)
  have hd2₂ : Differentiable ℝ (deriv w₂) := hc1₂.differentiable (by norm_num)
  have h1 : deriv (fun ζ : ℝ ↦ (w₁ ζ : ℂ) + Complex.I * (w₂ ζ : ℂ)) =
      fun ζ : ℝ ↦ ((deriv w₁ ζ : ℝ) : ℂ) + Complex.I * ((deriv w₂ ζ : ℝ) : ℂ) := by
    ext ζ
    have ha : HasDerivAt (fun x : ℝ ↦ (w₁ x : ℂ)) ((deriv w₁ ζ : ℝ) : ℂ) ζ :=
      (Complex.ofRealCLM.hasFDerivAt.comp ζ (hd1₁ ζ).hasFDerivAt).hasDerivAt
    have hb : HasDerivAt (fun x : ℝ ↦ (w₂ x : ℂ)) ((deriv w₂ ζ : ℝ) : ℂ) ζ :=
      (Complex.ofRealCLM.hasFDerivAt.comp ζ (hd1₂ ζ).hasFDerivAt).hasDerivAt
    exact (ha.add (hb.const_mul Complex.I)).deriv
  rw [h1]
  have ha2 : HasDerivAt (fun x : ℝ ↦ ((deriv w₁ x : ℝ) : ℂ)) ((deriv (deriv w₁) θ : ℝ) : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt.comp θ (hd2₁ θ).hasFDerivAt).hasDerivAt
  have hb2 : HasDerivAt (fun x : ℝ ↦ ((deriv w₂ x : ℝ) : ℂ)) ((deriv (deriv w₂) θ : ℝ) : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt.comp θ (hd2₂ θ).hasFDerivAt).hasDerivAt
  exact (ha2.add (hb2.const_mul Complex.I)).deriv

private lemma deriv_deriv_scale_perturbation (ψ_bullet : ℂ) (w : ℝ → ℂ) (ε θ : ℝ) :
    deriv (deriv (fun ζ : ℝ ↦ ψ_bullet * (1 + (ε : ℂ) * w ζ))) θ =
      ψ_bullet * (ε : ℂ) * deriv (deriv w) θ := by
  have h0 : (fun ζ : ℝ ↦ ψ_bullet * (1 + (ε : ℂ) * w ζ)) =
      fun ζ : ℝ ↦ ψ_bullet + (ψ_bullet * (ε : ℂ)) * w ζ := by
    ext ζ; ring
  have h1 : deriv (fun ζ : ℝ ↦ ψ_bullet + (ψ_bullet * (ε : ℂ)) * w ζ) =
      fun ζ : ℝ ↦ (ψ_bullet * (ε : ℂ)) * deriv w ζ := by
    ext ζ
    rw [deriv_const_add, deriv_const_mul_field]
  rw [h0, h1, deriv_const_mul_field]

private lemma norm_sq_one_add_eps_w (w₁ w₂ : ℝ → ℝ) (ε ζ : ℝ) :
    ‖(1 : ℂ) + (ε : ℂ) * ((w₁ ζ : ℂ) + Complex.I * (w₂ ζ : ℂ))‖ ^ 2 =
      1 + 2 * w₁ ζ * ε + (w₁ ζ ^ 2 + w₂ ζ ^ 2) * ε ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  ring

private lemma energyNormSq_perturbation {w₁ w₂ : ℝ → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (ψ_bullet : ℂ) (ε : ℝ) :
    energyNormSq (fun ζ ↦ ψ_bullet *
        (1 + (ε : ℂ) * ((w₁ ζ : ℂ) + Complex.I * (w₂ ζ : ℂ)))) =
      2 * Real.pi * ‖ψ_bullet‖ ^ 2 +
        (2 * ‖ψ_bullet‖ ^ 2 * ∫ ζ in (-Real.pi)..Real.pi, w₁ ζ) * ε +
        (‖ψ_bullet‖ ^ 2 * ∫ ζ in (-Real.pi)..Real.pi, (w₁ ζ ^ 2 + w₂ ζ ^ 2)) * ε ^ 2 := by
  let a := -Real.pi
  let b := Real.pi
  have hi₀ : IntervalIntegrable (fun _ : ℝ ↦ ‖ψ_bullet‖ ^ 2) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hi₁ : IntervalIntegrable (fun ζ : ℝ ↦ 2 * ‖ψ_bullet‖ ^ 2 * w₁ ζ * ε)
      MeasureTheory.volume a b :=
    ((continuous_const.mul hw₁).mul continuous_const).intervalIntegrable a b
  have hi₂ : IntervalIntegrable (fun ζ : ℝ ↦ ‖ψ_bullet‖ ^ 2 * (w₁ ζ ^ 2 + w₂ ζ ^ 2) * ε ^ 2)
      MeasureTheory.volume a b :=
    ((continuous_const.mul ((hw₁.pow 2).add (hw₂.pow 2))).mul continuous_const).intervalIntegrable
      a b
  have hfn : (fun ζ : ℝ ↦ ‖ψ_bullet *
      (1 + (ε : ℂ) * ((w₁ ζ : ℂ) + Complex.I * (w₂ ζ : ℂ)))‖ ^ 2) =
      fun ζ : ℝ ↦ ‖ψ_bullet‖ ^ 2 + 2 * ‖ψ_bullet‖ ^ 2 * w₁ ζ * ε +
        ‖ψ_bullet‖ ^ 2 * (w₁ ζ ^ 2 + w₂ ζ ^ 2) * ε ^ 2 := by
    ext ζ
    rw [norm_mul, mul_pow, norm_sq_one_add_eps_w]
    ring
  rw [energyNormSq_def, hfn, intervalIntegral.integral_add (hi₀.add hi₁) hi₂,
    intervalIntegral.integral_add hi₀ hi₁, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  simp only [a, b, sub_neg_eq_add, ← two_mul, smul_eq_mul]

private lemma hasDerivAt_cubic_ofReal (c₀ c₁ c₂ c₃ : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + c₁ * (ε : ℂ) + c₂ * (ε : ℂ) ^ 2 + c₃ * (ε : ℂ) ^ 3) c₁ 0 := by
  have he : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have h1 : HasDerivAt (fun ε : ℝ ↦ c₁ * (ε : ℂ)) (c₁ * 1) 0 := he.const_mul c₁
  have h2 : HasDerivAt (fun ε : ℝ ↦ c₂ * (ε : ℂ) ^ 2)
      (c₂ * ((2 : ℕ) * ((0 : ℝ) : ℂ) ^ 1 * 1)) 0 := (he.pow 2).const_mul c₂
  have h3 : HasDerivAt (fun ε : ℝ ↦ c₃ * (ε : ℂ) ^ 3)
      (c₃ * ((3 : ℕ) * ((0 : ℝ) : ℂ) ^ 2 * 1)) 0 := (he.pow 3).const_mul c₃
  exact (((h1.const_add c₀).add h2).add h3).congr_deriv (by simp)

/-- Directional derivative of the rescaled operator $\mathcal{F}_\bullet$ at $0$ in direction
$w = w_1 + i w_2$: in coordinates $(\mathrm{Im}\, d, -\mathrm{Re}\, d)$, it equals the real
$2 \times 2$ block operator `linearizedFlatRealOp β α σ ρ_bullet w₁ w₂ θ`. -/
theorem rescaled_linearization_real_blocks {β α σ F ρ_bullet : ℝ} {ψ_bullet : ℂ}
    (hψ : ψ_bullet ≠ 0) (hρ : ρ_bullet = ‖ψ_bullet‖ ^ 2) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) (θ : ℝ) :
    let d := deriv (fun ε : ℝ ↦
      rescaledLLEOperator β α σ F ψ_bullet
        (fun ζ ↦ (ε : ℂ) * ((w₁ ζ : ℂ) + Complex.I * (w₂ ζ : ℂ))) θ) 0
    (d.im, -d.re) = linearizedFlatRealOp β α σ ρ_bullet w₁ w₂ θ := by
  let w : ℝ → ℂ := fun ζ ↦ (w₁ ζ : ℂ) + Complex.I * (w₂ ζ : ℂ)
  let I₁ : ℝ := ∫ ζ in (-Real.pi)..Real.pi, w₁ ζ
  let I₂ : ℝ := ∫ ζ in (-Real.pi)..Real.pi, (w₁ ζ ^ 2 + w₂ ζ ^ 2)
  let c₀ : ℂ := -((1 : ℂ) + Complex.I * (α : ℂ)) +
    Complex.I * (ρ_bullet : ℂ) * (1 + 2 * (σ : ℂ)) + ψ_bullet⁻¹ * (F : ℂ)
  let c₁ : ℂ := -Complex.I * ((β : ℂ) / 2) * deriv (deriv w) θ -
    ((1 : ℂ) + Complex.I * (α : ℂ)) * w θ +
    Complex.I * (ρ_bullet : ℂ) * ((1 + 2 * (σ : ℂ)) * w θ + 2 * (w₁ θ : ℂ) +
      2 * (σ : ℂ) / (Real.pi : ℂ) * (I₁ : ℂ))
  let c₂ : ℂ := Complex.I * (ρ_bullet : ℂ) *
    (((w₁ θ ^ 2 + w₂ θ ^ 2 : ℝ) : ℂ) + (σ : ℂ) / (Real.pi : ℂ) * (I₂ : ℂ) +
      w θ * (2 * (w₁ θ : ℂ) + 2 * (σ : ℂ) / (Real.pi : ℂ) * (I₁ : ℂ)))
  let c₃ : ℂ := Complex.I * (ρ_bullet : ℂ) * w θ *
    (((w₁ θ ^ 2 + w₂ θ ^ 2 : ℝ) : ℂ) + (σ : ℂ) / (Real.pi : ℂ) * (I₂ : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : ψ_bullet⁻¹ * ψ_bullet = 1 := inv_mul_cancel₀ hψ
  have hexpand : (fun ε : ℝ ↦
      rescaledLLEOperator β α σ F ψ_bullet (fun ζ ↦ (ε : ℂ) * w ζ) θ) =
      fun ε : ℝ ↦ c₀ + c₁ * (ε : ℂ) + c₂ * (ε : ℂ) ^ 2 + c₃ * (ε : ℂ) ^ 3 := by
    ext ε
    rw [rescaledLLEOperator_def, lleSpatialOperator_def,
      deriv_deriv_scale_perturbation ψ_bullet w ε θ]
    have henergy : energyNormSq (fun ζ ↦ ψ_bullet * (1 + (ε : ℂ) * w ζ)) =
        2 * Real.pi * ρ_bullet + (2 * ρ_bullet * I₁) * ε + (ρ_bullet * I₂) * ε ^ 2 := by
      rw [energyNormSq_perturbation hw₁.continuous hw₂.continuous ψ_bullet ε, ← hρ]
    have hnorm_pt : ‖ψ_bullet * (1 + (ε : ℂ) * w θ)‖ ^ 2 =
        ρ_bullet * (1 + 2 * w₁ θ * ε + (w₁ θ ^ 2 + w₂ θ ^ 2) * ε ^ 2) := by
      rw [norm_mul, mul_pow, ← hρ, norm_sq_one_add_eps_w]
    rw [henergy, hnorm_pt]
    dsimp only [c₀, c₁, c₂, c₃, I₁, I₂]
    push_cast
    have h1 : ψ_bullet⁻¹ * (-Complex.I * ((β : ℂ) / 2) * (ψ_bullet * (ε : ℂ) * deriv (deriv w) θ)) =
        -Complex.I * ((β : ℂ) / 2) * deriv (deriv w) θ * (ε : ℂ) := by
      calc ψ_bullet⁻¹ * (-Complex.I * ((β : ℂ) / 2) * (ψ_bullet * (ε : ℂ) * deriv (deriv w) θ))
        _ = (ψ_bullet⁻¹ * ψ_bullet) *
              (-Complex.I * ((β : ℂ) / 2) * deriv (deriv w) θ * (ε : ℂ)) := by ring
        _ = -Complex.I * ((β : ℂ) / 2) * deriv (deriv w) θ * (ε : ℂ) := by rw [hinv, one_mul]
    have h2 : ψ_bullet⁻¹ * (((1 : ℂ) + Complex.I * (α : ℂ)) * (ψ_bullet * (1 + (ε : ℂ) * w θ))) =
        ((1 : ℂ) + Complex.I * (α : ℂ)) * (1 + (ε : ℂ) * w θ) := by
      calc ψ_bullet⁻¹ * (((1 : ℂ) + Complex.I * (α : ℂ)) * (ψ_bullet * (1 + (ε : ℂ) * w θ)))
        _ = (ψ_bullet⁻¹ * ψ_bullet) *
              (((1 : ℂ) + Complex.I * (α : ℂ)) * (1 + (ε : ℂ) * w θ)) := by ring
        _ = ((1 : ℂ) + Complex.I * (α : ℂ)) * (1 + (ε : ℂ) * w θ) := by rw [hinv, one_mul]
    have hpi_cancel : (σ : ℂ) / (Real.pi : ℂ) * (2 * (Real.pi : ℂ) * (ρ_bullet : ℂ) +
        2 * (ρ_bullet : ℂ) * (I₁ : ℂ) * (ε : ℂ) +
        (ρ_bullet : ℂ) * (I₂ : ℂ) * (ε : ℂ) ^ 2) =
        2 * (σ : ℂ) * (ρ_bullet : ℂ) +
          2 * (σ : ℂ) / (Real.pi : ℂ) * (ρ_bullet : ℂ) * (I₁ : ℂ) * (ε : ℂ) +
          (σ : ℂ) / (Real.pi : ℂ) * (ρ_bullet : ℂ) * (I₂ : ℂ) * (ε : ℂ) ^ 2 := by
      field_simp [hpi]
    let rhs_fac : ℂ :=
      (ρ_bullet : ℂ) * (1 + 2 * (w₁ θ : ℂ) * (ε : ℂ) +
          ((w₁ θ : ℂ) ^ 2 + (w₂ θ : ℂ) ^ 2) * (ε : ℂ) ^ 2) +
        (2 * (σ : ℂ) * (ρ_bullet : ℂ) +
          2 * (σ : ℂ) / (Real.pi : ℂ) * (ρ_bullet : ℂ) * (I₁ : ℂ) * (ε : ℂ) +
          (σ : ℂ) / (Real.pi : ℂ) * (ρ_bullet : ℂ) * (I₂ : ℂ) * (ε : ℂ) ^ 2)
    have h3 : ψ_bullet⁻¹ * (Complex.I * (ψ_bullet * (1 + (ε : ℂ) * w θ)) *
        ((ρ_bullet : ℂ) * (1 + 2 * (w₁ θ : ℂ) * (ε : ℂ) +
            ((w₁ θ : ℂ) ^ 2 + (w₂ θ : ℂ) ^ 2) * (ε : ℂ) ^ 2) +
          (σ : ℂ) / (Real.pi : ℂ) * (2 * (Real.pi : ℂ) * (ρ_bullet : ℂ) +
            2 * (ρ_bullet : ℂ) * (I₁ : ℂ) * (ε : ℂ) +
            (ρ_bullet : ℂ) * (I₂ : ℂ) * (ε : ℂ) ^ 2))) =
        Complex.I * (1 + (ε : ℂ) * w θ) * rhs_fac := by
      rw [hpi_cancel]
      change ψ_bullet⁻¹ * (Complex.I * (ψ_bullet * (1 + (ε : ℂ) * w θ)) * rhs_fac) =
        Complex.I * (1 + (ε : ℂ) * w θ) * rhs_fac
      calc ψ_bullet⁻¹ * (Complex.I * (ψ_bullet * (1 + (ε : ℂ) * w θ)) * rhs_fac)
        _ = (ψ_bullet⁻¹ * ψ_bullet) * (Complex.I * (1 + (ε : ℂ) * w θ) * rhs_fac) := by ring
        _ = Complex.I * (1 + (ε : ℂ) * w θ) * rhs_fac := by rw [hinv, one_mul]
    rw [mul_add, mul_add, mul_sub, h1, h2, h3]
    dsimp only [rhs_fac]
    ring
  have hd_eq : deriv (fun ε : ℝ ↦
      rescaledLLEOperator β α σ F ψ_bullet (fun ζ ↦ (ε : ℂ) * w ζ) θ) 0 = c₁ := by
    rw [hexpand]
    exact (hasDerivAt_cubic_ofReal c₀ c₁ c₂ c₃).deriv
  dsimp only
  rw [hd_eq]
  have hdw : deriv (deriv w) θ =
      ((deriv (deriv w₁) θ : ℝ) : ℂ) + Complex.I * ((deriv (deriv w₂) θ : ℝ) : ℂ) :=
    deriv_deriv_complex_of_real hw₁ hw₂ θ
  dsimp only [c₁]
  rw [hdw]
  dsimp only [w, I₁]
  rw [linearizedFlatRealOp_def]
  ext <;>
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.neg_im, Complex.div_ofNat_im, Complex.div_re, Complex.div_im,
      Complex.normSq_ofReal] <;>
    field_simp [Real.pi_ne_zero] <;>
    ring

/-! ### 2. Trigonometric Diagonalization and Continuous Dispersion Relation (`\eqref{eq:Lk}`,
`\eqref{eq:disp}`) -/

/-- The $2 \times 2$ Fourier-mode block $\widehat{L}_k$ of $M + J_\bullet + K_\bullet$ at
wavenumber $k \in \mathbb{N}$. -/
@[expose]
noncomputable def contBifBlock (β α σ ρ_bullet : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
      (β / 2) * (k : ℝ) ^ 2 - α + ρ_bullet * (3 + 2 * σ) +
        if k = 0 then 4 * σ * ρ_bullet else 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => (β / 2) * (k : ℝ) ^ 2 - α + ρ_bullet * (1 + 2 * σ)

@[simp]
lemma contBifBlock_apply_zero_zero (β α σ ρ_bullet : ℝ) (k : ℕ) :
    contBifBlock β α σ ρ_bullet k 0 0 =
      (β / 2) * (k : ℝ) ^ 2 - α + ρ_bullet * (3 + 2 * σ) +
        if k = 0 then 4 * σ * ρ_bullet else 0 := rfl

@[simp]
lemma contBifBlock_apply_zero_one (β α σ ρ_bullet : ℝ) (k : ℕ) :
    contBifBlock β α σ ρ_bullet k 0 1 = -1 := rfl

@[simp]
lemma contBifBlock_apply_one_zero (β α σ ρ_bullet : ℝ) (k : ℕ) :
    contBifBlock β α σ ρ_bullet k 1 0 = 1 := rfl

@[simp]
lemma contBifBlock_apply_one_one (β α σ ρ_bullet : ℝ) (k : ℕ) :
    contBifBlock β α σ ρ_bullet k 1 1 =
      (β / 2) * (k : ℝ) ^ 2 - α + ρ_bullet * (1 + 2 * σ) := rfl

private lemma deriv_deriv_scaled_cos (a : ℝ) (k : ℕ) (θ : ℝ) :
    deriv (deriv (fun ζ : ℝ ↦ a * Real.cos ((k : ℝ) * ζ))) θ =
      -a * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * θ) := by
  have h1 : deriv (fun ζ : ℝ ↦ a * Real.cos ((k : ℝ) * ζ)) =
      fun ζ : ℝ ↦ -a * (k : ℝ) * Real.sin ((k : ℝ) * ζ) := by
    ext ζ
    have hk : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) ((k : ℝ) * 1) ζ :=
      (hasDerivAt_id ζ).const_mul (k : ℝ)
    exact ((Real.hasDerivAt_cos ((k : ℝ) * ζ)).comp ζ hk |>.const_mul a).deriv.trans (by ring)
  rw [h1]
  have hk : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) ((k : ℝ) * 1) θ :=
    (hasDerivAt_id θ).const_mul (k : ℝ)
  exact ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hk |>.const_mul (-a * (k : ℝ))).deriv.trans
    (by ring)

private lemma deriv_deriv_scaled_sin (a : ℝ) (k : ℕ) (θ : ℝ) :
    deriv (deriv (fun ζ : ℝ ↦ a * Real.sin ((k : ℝ) * ζ))) θ =
      -a * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * θ) := by
  have h1 : deriv (fun ζ : ℝ ↦ a * Real.sin ((k : ℝ) * ζ)) =
      fun ζ : ℝ ↦ a * (k : ℝ) * Real.cos ((k : ℝ) * ζ) := by
    ext ζ
    have hk : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) ((k : ℝ) * 1) ζ :=
      (hasDerivAt_id ζ).const_mul (k : ℝ)
    exact ((Real.hasDerivAt_sin ((k : ℝ) * ζ)).comp ζ hk |>.const_mul a).deriv.trans (by ring)
  rw [h1]
  have hk : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) ((k : ℝ) * 1) θ :=
    (hasDerivAt_id θ).const_mul (k : ℝ)
  exact ((Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ hk |>.const_mul (a * (k : ℝ))).deriv.trans
    (by ring)

private lemma integral_cos_nat_mul (k : ℕ) :
    (∫ ζ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * ζ)) =
      if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp [sub_neg_eq_add, two_mul]
  · have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := Real.cos) (a := -Real.pi) (b := Real.pi) hkne
    rw [hcomp, integral_cos, mul_neg, Real.sin_neg, sub_neg_eq_add,
      Real.sin_nat_mul_pi, add_zero, smul_eq_mul, mul_zero]

private lemma integral_sin_nat_mul (k : ℕ) :
    (∫ ζ in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * ζ)) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := Real.sin) (a := -Real.pi) (b := Real.pi) hkne
    rw [hcomp, integral_sin, mul_neg, Real.cos_neg, sub_self, smul_eq_mul, mul_zero]

/-- Action of `linearizedFlatRealOp` on cosine modes $(a\cos(k\theta), b\cos(k\theta))$ for any
wavenumber $k \in \mathbb{N}$ via the $2 \times 2$ block `contBifBlock β α σ ρ_bullet k`. -/
theorem linearizedFlatRealOp_cos (β α σ ρ_bullet a b θ : ℝ) (k : ℕ) :
    linearizedFlatRealOp β α σ ρ_bullet
        (fun ζ ↦ a * Real.cos ((k : ℝ) * ζ)) (fun ζ ↦ b * Real.cos ((k : ℝ) * ζ)) θ =
      (((contBifBlock β α σ ρ_bullet k *ᵥ ![a, b]) 0) * Real.cos ((k : ℝ) * θ),
       ((contBifBlock β α σ ρ_bullet k *ᵥ ![a, b]) 1) * Real.cos ((k : ℝ) * θ)) := by
  simp only [linearizedFlatRealOp_def, deriv_deriv_scaled_cos,
    intervalIntegral.integral_const_mul, integral_cos_nat_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    contBifBlock_apply_zero_zero, contBifBlock_apply_zero_one,
    contBifBlock_apply_one_zero, contBifBlock_apply_one_one]
  split_ifs with hk
  · subst hk
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
    field_simp [Real.pi_ne_zero]
    ring
  · ext <;> ring

/-- Action of `linearizedFlatRealOp` on sine modes $(a\sin(k\theta), b\sin(k\theta))$ for any
positive wavenumber $k \ge 1$ via the $2 \times 2$ block `contBifBlock β α σ ρ_bullet k`. -/
theorem linearizedFlatRealOp_sin (β α σ ρ_bullet a b θ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    linearizedFlatRealOp β α σ ρ_bullet
        (fun ζ ↦ a * Real.sin ((k : ℝ) * ζ)) (fun ζ ↦ b * Real.sin ((k : ℝ) * ζ)) θ =
      (((contBifBlock β α σ ρ_bullet k *ᵥ ![a, b]) 0) * Real.sin ((k : ℝ) * θ),
       ((contBifBlock β α σ ρ_bullet k *ᵥ ![a, b]) 1) * Real.sin ((k : ℝ) * θ)) := by
  have hkne : k ≠ 0 := by omega
  simp only [linearizedFlatRealOp_def, deriv_deriv_scaled_sin,
    intervalIntegral.integral_const_mul, integral_sin_nat_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    contBifBlock_apply_zero_zero, contBifBlock_apply_zero_one,
    contBifBlock_apply_one_zero, contBifBlock_apply_one_one, hkne, ↓reduceIte]
  ext <;> ring

private lemma det_shifted_block_eq_zero_iff (X Y : ℝ) :
    (X + Y) * (X - Y) - (-1) * 1 = 0 ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ Y ^ 2 - 1 ∧ X = s * Real.sqrt (Y ^ 2 - 1) := by
  have h1 : (X + Y) * (X - Y) - (-1) * 1 = X ^ 2 - (Y ^ 2 - 1) := by ring
  rw [h1, sub_eq_zero]
  constructor
  · intro hsq
    have hnonneg : 0 ≤ Y ^ 2 - 1 := by rw [← hsq]; exact sq_nonneg X
    have hsq' : X ^ 2 = Real.sqrt (Y ^ 2 - 1) ^ 2 := hsq.trans (Real.sq_sqrt hnonneg).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hp | hm
    · exact ⟨1, Or.inl rfl, hnonneg, by linarith⟩
    · exact ⟨-1, Or.inr rfl, hnonneg, by linarith⟩
  · rintro ⟨s, hs | hs, hnonneg, hX⟩
    · rw [hX, hs, one_mul, Real.sq_sqrt hnonneg]
    · rw [hX, hs, neg_one_mul, neg_sq, Real.sq_sqrt hnonneg]

/-- Zero-determinant characterization of $\widehat{L}_k$ (`\eqref{eq:disp}`): for $k = 0$ and for
$k \neq 0$, $\det \widehat{L}_k = 0$ is equivalent to the respective continuous dispersion
relation along the flat-solution branch. -/
theorem contBifBlock_det_eq_zero_iff (β α σ ρ_bullet : ℝ) (k : ℕ) :
    (k = 0 →
      ((contBifBlock β α σ ρ_bullet 0).det = 0 ↔
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ ρ_bullet ^ 2 * (1 + 2 * σ) ^ 2 - 1 ∧
          -α + 2 * ρ_bullet * (1 + 2 * σ) =
            s * Real.sqrt (ρ_bullet ^ 2 * (1 + 2 * σ) ^ 2 - 1))) ∧
    (k ≠ 0 →
      ((contBifBlock β α σ ρ_bullet k).det = 0 ↔
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ ρ_bullet ^ 2 - 1 ∧
          (β / 2) * (k : ℝ) ^ 2 - α + 2 * ρ_bullet * (1 + σ) =
            s * Real.sqrt (ρ_bullet ^ 2 - 1))) := by
  refine ⟨fun _ ↦ ?_, fun hkne ↦ ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [contBifBlock_apply_zero_zero, contBifBlock_apply_zero_one,
      contBifBlock_apply_one_zero, contBifBlock_apply_one_one, ↓reduceIte, Nat.cast_zero]
    have h00 : (β / 2) * 0 ^ 2 - α + ρ_bullet * (3 + 2 * σ) + 4 * σ * ρ_bullet =
        (-α + 2 * ρ_bullet * (1 + 2 * σ)) + ρ_bullet * (1 + 2 * σ) := by ring
    have h11 : (β / 2) * 0 ^ 2 - α + ρ_bullet * (1 + 2 * σ) =
        (-α + 2 * ρ_bullet * (1 + 2 * σ)) - ρ_bullet * (1 + 2 * σ) := by ring
    have hsq : (ρ_bullet * (1 + 2 * σ)) ^ 2 - 1 = ρ_bullet ^ 2 * (1 + 2 * σ) ^ 2 - 1 := by ring
    rw [h00, h11, det_shifted_block_eq_zero_iff, hsq]
  · rw [Matrix.det_fin_two]
    simp only [contBifBlock_apply_zero_zero, contBifBlock_apply_zero_one,
      contBifBlock_apply_one_zero, contBifBlock_apply_one_one, hkne, ↓reduceIte]
    have h00 : (β / 2) * (k : ℝ) ^ 2 - α + ρ_bullet * (3 + 2 * σ) + 0 =
        ((β / 2) * (k : ℝ) ^ 2 - α + 2 * ρ_bullet * (1 + σ)) + ρ_bullet := by ring
    have h11 : (β / 2) * (k : ℝ) ^ 2 - α + ρ_bullet * (1 + 2 * σ) =
        ((β / 2) * (k : ℝ) ^ 2 - α + 2 * ρ_bullet * (1 + σ)) - ρ_bullet := by ring
    rw [h00, h11, det_shifted_block_eq_zero_iff]

/-! ### 3. Discrete Flat Jacobian Similarity (`\eqref{eq:MN+JN+KN}`) -/

/-- The discrete flat state $U_\bullet = (u_{\bullet,1}, \dots, u_{\bullet,1},
u_{\bullet,2}, \dots, u_{\bullet,2})^\top \in \mathbb{R}^{2N}$. -/
@[expose]
def flatDiscreteVec (u₁ u₂ : ℝ) (N : ℕ) : Fin N ⊕ Fin N → ℝ
  | Sum.inl _ => u₁
  | Sum.inr _ => u₂

/-- The $2N \times 2N$ block-rotation similarity matrix
$\mathrm{P} = \begin{pmatrix} u_{\bullet,1}\mathrm{I}_N & -u_{\bullet,2}\mathrm{I}_N \\
u_{\bullet,2}\mathrm{I}_N & u_{\bullet,1}\mathrm{I}_N \end{pmatrix}$. -/
@[expose]
def flatSimilarityMat (u₁ u₂ : ℝ) (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (u₁ • 1) (-u₂ • 1) (u₂ • 1) (u₁ • 1)

lemma flatSimilarityMat_def (u₁ u₂ : ℝ) (N : ℕ) :
    flatSimilarityMat u₁ u₂ N = Matrix.fromBlocks (u₁ • 1) (-u₂ • 1) (u₂ • 1) (u₁ • 1) := rfl

/-- The $N \times N$ matrix $\mathrm{K}_N$ with all entries equal to $1$. -/
@[expose]
def allOnesMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- The transformed discrete Jacobian matrix `\eqref{eq:MN+JN+KN}` similar to
$\partial_U G_h(U_\bullet, \lambda)$ via `flatSimilarityMat u₁ u₂ N`. -/
@[expose]
noncomputable def discSimilarityTarget (β α σ ρ_bullet h : ℝ) (N : ℕ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fdLinearBlockMat β α h N +
    ρ_bullet • Matrix.fromBlocks ((3 : ℝ) • 1) 0 0 1 +
    ρ_bullet • Matrix.fromBlocks ((2 * σ) • 1) 0 0 ((2 * σ) • 1) +
    (4 * σ / (N : ℝ)) • Matrix.fromBlocks (ρ_bullet • allOnesMat N) 0 0 0

lemma discSimilarityTarget_def (β α σ ρ_bullet h : ℝ) (N : ℕ) :
    discSimilarityTarget β α σ ρ_bullet h N =
      fdLinearBlockMat β α h N +
        ρ_bullet • Matrix.fromBlocks ((3 : ℝ) • 1) 0 0 1 +
        ρ_bullet • Matrix.fromBlocks ((2 * σ) • 1) 0 0 ((2 * σ) • 1) +
        (4 * σ / (N : ℝ)) • Matrix.fromBlocks (ρ_bullet • allOnesMat N) 0 0 0 := rfl

/-- For $\rho_\bullet = u_{\bullet,1}^2 + u_{\bullet,2}^2 > 0$, `flatSimilarityMat u₁ u₂ N` is
invertible with inverse $\rho_\bullet^{-1}\mathrm{P}^\top$. -/
theorem flatSimilarityMat_inv_mul {u₁ u₂ ρ_bullet : ℝ} (hρ : ρ_bullet = u₁ ^ 2 + u₂ ^ 2)
    (hpos : 0 < ρ_bullet) (N : ℕ) :
    (ρ_bullet⁻¹ • (flatSimilarityMat u₁ u₂ N)ᵀ) * flatSimilarityMat u₁ u₂ N = 1 ∧
      flatSimilarityMat u₁ u₂ N * (ρ_bullet⁻¹ • (flatSimilarityMat u₁ u₂ N)ᵀ) = 1 := by
  have hne : ρ_bullet ≠ 0 := ne_of_gt hpos
  have htr : (flatSimilarityMat u₁ u₂ N)ᵀ =
      Matrix.fromBlocks (u₁ • 1) (u₂ • 1) (-u₂ • 1) (u₁ • 1) := by
    simp [flatSimilarityMat_def, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
      Matrix.transpose_one, neg_smul]
  have hdiag : (u₁ • (1 : Matrix (Fin N) (Fin N) ℝ)) * (u₁ • 1) +
      (u₂ • 1) * (u₂ • 1) = ρ_bullet • 1 := by
    simp only [smul_mul_smul_comm, mul_one, ← add_smul, hρ, sq]
  have hdiag' : (-u₂ • (1 : Matrix (Fin N) (Fin N) ℝ)) * (-u₂ • 1) +
      (u₁ • 1) * (u₁ • 1) = ρ_bullet • 1 := by
    simp only [smul_mul_smul_comm, mul_one, ← add_smul, hρ, sq]
    congr 1; ring
  have hdiag'' : (u₁ • (1 : Matrix (Fin N) (Fin N) ℝ)) * (u₁ • 1) +
      (-u₂ • 1) * (-u₂ • 1) = ρ_bullet • 1 := by
    rw [add_comm]; exact hdiag'
  have hoff1 : (u₁ • (1 : Matrix (Fin N) (Fin N) ℝ)) * (-u₂ • 1) +
      (u₂ • 1) * (u₁ • 1) = 0 := by
    simp only [smul_mul_smul_comm, mul_one, ← add_smul]
    convert zero_smul ℝ (1 : Matrix (Fin N) (Fin N) ℝ) using 2
    ring
  have hoff2 : (-u₂ • (1 : Matrix (Fin N) (Fin N) ℝ)) * (u₁ • 1) +
      (u₁ • 1) * (u₂ • 1) = 0 := by
    simp only [smul_mul_smul_comm, mul_one, ← add_smul]
    convert zero_smul ℝ (1 : Matrix (Fin N) (Fin N) ℝ) using 2
    ring
  refine ⟨?_, ?_⟩
  · rw [htr, Matrix.smul_mul, flatSimilarityMat_def, Matrix.fromBlocks_multiply, hdiag, hoff1,
      hoff2, hdiag', Matrix.fromBlocks_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero,
      Matrix.fromBlocks_one]
  · rw [htr, Matrix.mul_smul, flatSimilarityMat_def, Matrix.fromBlocks_multiply,
      hdiag'', add_comm (u₁ • 1 * u₂ • 1), hoff2, add_comm (u₂ • 1 * u₁ • 1), hoff1,
      add_comm (u₂ • 1 * u₂ • 1), hdiag,
      Matrix.fromBlocks_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero,
      Matrix.fromBlocks_one]

/-- Similarity relation `\eqref{eq:MN+JN+KN}` for the discrete continuation Jacobian at a flat
state $U_\bullet$: $\partial_U G_h(U_\bullet, \lambda)\,\mathrm{P} =
\mathrm{P}\,(\mathrm{M} + \mathrm{J}_\bullet + \mathrm{K}_\bullet)$. -/
theorem fdContinuationJacobian_flat_mul_similarity {N : ℕ} (hN : 1 ≤ N)
    {u₁ u₂ ρ_bullet h : ℝ} (hρ : ρ_bullet = u₁ ^ 2 + u₂ ^ 2)
    (hh : h = 2 * Real.pi / (N : ℝ)) (β α σ : ℝ) :
    fdContinuationJacobian β α σ h N (flatDiscreteVec u₁ u₂ N) *
        flatSimilarityMat u₁ u₂ N =
      flatSimilarityMat u₁ u₂ N * discSimilarityTarget β α σ ρ_bullet h N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D : Matrix (Fin N) (Fin N) ℝ := (β / (2 * h ^ 2)) • fdCirculantMat N - α • 1
  let K : Matrix (Fin N) (Fin N) ℝ := allOnesMat N
  let P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := flatSimilarityMat u₁ u₂ N
  have hdiag_const : ∀ c : ℝ,
      Matrix.diagonal (fun _ : Fin N ↦ c) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    intro c
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hsum : (∑ i : Fin N ⊕ Fin N, flatDiscreteVec u₁ u₂ N i ^ 2) = (N : ℝ) * ρ_bullet := by
    rw [Fintype.sum_sum_type]
    simp only [flatDiscreteVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hρ]
    ring
  have hsh : σ * h / Real.pi = 2 * σ / (N : ℝ) := by
    rw [hh]
    field_simp [Real.pi_ne_zero, hNne]
  have hsh_sum : (σ * h / Real.pi) * (∑ i : Fin N ⊕ Fin N, flatDiscreteVec u₁ u₂ N i ^ 2) =
      2 * σ * ρ_bullet := by
    rw [hsh, hsum]
    field_simp [hNne]
  have hJ : fdLocalNonlinearJac N (flatDiscreteVec u₁ u₂ N) =
      Matrix.fromBlocks ((3 * u₁ ^ 2 + u₂ ^ 2) • 1) ((2 * u₁ * u₂) • 1)
        ((2 * u₁ * u₂) • 1) ((u₁ ^ 2 + 3 * u₂ ^ 2) • 1) := by
    simp only [fdLocalNonlinearJac_def, flatDiscreteVec, hdiag_const]
  have hUU : Matrix.vecMulVec (flatDiscreteVec u₁ u₂ N) (flatDiscreteVec u₁ u₂ N) =
      Matrix.fromBlocks ((u₁ ^ 2) • K) ((u₁ * u₂) • K) ((u₂ * u₁) • K) ((u₂ ^ 2) • K) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.vecMulVec_apply, flatDiscreteVec, K, allOnesMat, sq]
  have hM_comm : fdLinearBlockMat β α h N * P = P * fdLinearBlockMat β α h N := by
    change Matrix.fromBlocks D (-1) 1 D * Matrix.fromBlocks (u₁ • 1) (-u₂ • 1) (u₂ • 1) (u₁ • 1) =
      Matrix.fromBlocks (u₁ • 1) (-u₂ • 1) (u₂ • 1) (u₁ • 1) * Matrix.fromBlocks D (-1) 1 D
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_neg]
    congr 1 <;> ext i j <;> simp [add_comm]
  have hJ_sim : fdLocalNonlinearJac N (flatDiscreteVec u₁ u₂ N) * P =
      P * (ρ_bullet • Matrix.fromBlocks ((3 : ℝ) • 1) 0 0 1) := by
    rw [hJ]
    dsimp only [P]
    rw [flatSimilarityMat_def, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [smul_mul_smul_comm, mul_one, mul_zero, add_zero, zero_add, smul_zero, ← add_smul, hρ]
    congr 1 <;> ext i j <;>
      (simp [Matrix.smul_apply, Matrix.one_apply]; ring)
  have hK_sim : Matrix.vecMulVec (flatDiscreteVec u₁ u₂ N) (flatDiscreteVec u₁ u₂ N) * P =
      P * Matrix.fromBlocks (ρ_bullet • K) 0 0 0 := by
    rw [hUU]
    dsimp only [P]
    rw [flatSimilarityMat_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [smul_mul_smul_comm, Matrix.mul_one, Matrix.one_mul, mul_zero, add_zero, ← add_smul,
      hρ]
    congr 1 <;> ext i j <;>
      (simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring)
  have hJac_expand :
      fdContinuationJacobian β α σ h N (flatDiscreteVec u₁ u₂ N) =
        fdLinearBlockMat β α h N + fdLocalNonlinearJac N (flatDiscreteVec u₁ u₂ N) +
          (2 * σ * ρ_bullet) • 1 +
          (4 * σ / (N : ℝ)) •
            Matrix.vecMulVec (flatDiscreteVec u₁ u₂ N) (flatDiscreteVec u₁ u₂ N) := by
    rw [fdContinuationJacobian_def, smul_add, smul_smul, hsh_sum, smul_smul, hsh]
    have h4 : 2 * σ / (N : ℝ) * 2 = 4 * σ / (N : ℝ) := by ring
    rw [h4, ← add_assoc]
  have hTarg_expand : discSimilarityTarget β α σ ρ_bullet h N =
      fdLinearBlockMat β α h N + ρ_bullet • Matrix.fromBlocks ((3 : ℝ) • 1) 0 0 1 +
        (2 * σ * ρ_bullet) • 1 +
        (4 * σ / (N : ℝ)) • Matrix.fromBlocks (ρ_bullet • K) 0 0 0 := by
    rw [discSimilarityTarget_def]
    have hscal : ρ_bullet • Matrix.fromBlocks ((2 * σ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        ((2 * σ) • 1) =
        (2 * σ * ρ_bullet) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
      ext (i | i) (j | j) <;>
        simp [Matrix.smul_apply, Matrix.one_apply, mul_comm, mul_left_comm]
    rw [hscal]
  change fdContinuationJacobian β α σ h N (flatDiscreteVec u₁ u₂ N) * P =
    P * discSimilarityTarget β α σ ρ_bullet h N
  rw [hJac_expand, hTarg_expand, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one P, hM_comm, hJ_sim, hK_sim]
  simp only [Matrix.mul_smul]

/-! ### 4. Circulant Eigenvalues, Discrete Block Diagonalization and Continuum Limit
(`\eqref{eq:LNk}`) -/

/-- The $k$-th eigenvalue $\lambda_k = 2\left(1 - \cos\frac{2k\pi}{N}\right)$ of the periodic
centered second-difference circulant matrix $\mathrm{A}$. -/
@[expose]
noncomputable def circulantEigval (N k : ℕ) : ℝ :=
  2 * (1 - Real.cos (2 * (k : ℝ) * Real.pi / (N : ℝ)))

/-- The real cosine eigenvector
$j \mapsto \cos\left(\frac{2 k j \pi}{N}\right)$ of $\mathrm{A}$. -/
@[expose]
noncomputable def circulantCosVec (N k : ℕ) (j : Fin N) : ℝ :=
  Real.cos (2 * (k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))

/-- The real sine eigenvector
$j \mapsto \sin\left(\frac{2 k j \pi}{N}\right)$ of $\mathrm{A}$. -/
@[expose]
noncomputable def circulantSinVec (N k : ℕ) (j : Fin N) : ℝ :=
  Real.sin (2 * (k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))

private lemma fin_add_one_val_eq {N : ℕ} (hN : 3 ≤ N) (n : Fin N) :
    ((n + ⟨1, by omega⟩ : Fin N) : ℕ) = if n.val + 1 < N then n.val + 1 else 0 := by
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : n.val + 1 = N := by omega
    rw [heq, Nat.mod_self]

private lemma fin_sub_one_val_eq {N : ℕ} (hN : 3 ≤ N) (n : Fin N) :
    ((n - ⟨1, by omega⟩ : Fin N) : ℕ) = if 1 ≤ n.val then n.val - 1 else N - 1 := by
  rw [Fin.val_sub]
  dsimp only
  split_ifs with h
  · have hsplit : N - 1 + n.val = N + (n.val - 1) := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hn0 : n.val = 0 := by omega
    rw [hn0, add_zero, Nat.mod_eq_of_lt (by omega)]

private lemma cos_add_nat_mul_two_pi (k : ℕ) (x : ℝ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x :=
  Real.cos_periodic.nat_mul k x

private lemma sin_add_nat_mul_two_pi (k : ℕ) (x : ℝ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x :=
  Real.sin_periodic.nat_mul k x

private lemma circulantCosVec_add_one {N : ℕ} (hN : 3 ≤ N) (k : ℕ) (n : Fin N) :
    circulantCosVec N k (n + ⟨1, by omega⟩) =
      Real.cos (2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) +
        2 * (k : ℝ) * Real.pi / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [circulantCosVec, fin_add_one_val_eq hN]
  split_ifs with h
  · push_cast
    congr 1; ring
  · have heq : n.val + 1 = N := by omega
    have hcast : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heq
    have harg : 2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) + 2 * (k : ℝ) * Real.pi / (N : ℝ) =
        0 + (k : ℝ) * (2 * Real.pi) := by
      calc 2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) + 2 * (k : ℝ) * Real.pi / (N : ℝ)
        _ = 2 * (k : ℝ) * ((n : ℝ) + 1) * Real.pi / (N : ℝ) := by ring
        _ = 2 * (k : ℝ) * (N : ℝ) * Real.pi / (N : ℝ) := by rw [hcast]
        _ = 0 + (k : ℝ) * (2 * Real.pi) := by field_simp [hNne]; ring
    rw [harg, cos_add_nat_mul_two_pi]
    simp

private lemma circulantCosVec_sub_one {N : ℕ} (hN : 3 ≤ N) (k : ℕ) (n : Fin N) :
    circulantCosVec N k (n - ⟨1, by omega⟩) =
      Real.cos (2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) -
        2 * (k : ℝ) * Real.pi / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [circulantCosVec, fin_sub_one_val_eq hN]
  split_ifs with h
  · rw [Nat.cast_sub h, Nat.cast_one]
    congr 1; ring
  · have hn0 : n.val = 0 := by omega
    have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simp only [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have harg1 : 2 * (k : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        -(2 * (k : ℝ) * Real.pi / (N : ℝ)) + (k : ℝ) * (2 * Real.pi) := by
      rw [hcastN]; field_simp [hNne]; ring
    have harg2 : 2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) - 2 * (k : ℝ) * Real.pi / (N : ℝ) =
        -(2 * (k : ℝ) * Real.pi / (N : ℝ)) := by
      simp [hn0]
    rw [harg1, cos_add_nat_mul_two_pi, harg2]

private lemma circulantSinVec_add_one {N : ℕ} (hN : 3 ≤ N) (k : ℕ) (n : Fin N) :
    circulantSinVec N k (n + ⟨1, by omega⟩) =
      Real.sin (2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) +
        2 * (k : ℝ) * Real.pi / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [circulantSinVec, fin_add_one_val_eq hN]
  split_ifs with h
  · push_cast
    congr 1; ring
  · have heq : n.val + 1 = N := by omega
    have hcast : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heq
    have harg : 2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) + 2 * (k : ℝ) * Real.pi / (N : ℝ) =
        0 + (k : ℝ) * (2 * Real.pi) := by
      calc 2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) + 2 * (k : ℝ) * Real.pi / (N : ℝ)
        _ = 2 * (k : ℝ) * ((n : ℝ) + 1) * Real.pi / (N : ℝ) := by ring
        _ = 2 * (k : ℝ) * (N : ℝ) * Real.pi / (N : ℝ) := by rw [hcast]
        _ = 0 + (k : ℝ) * (2 * Real.pi) := by field_simp [hNne]; ring
    rw [harg, sin_add_nat_mul_two_pi]
    simp

private lemma circulantSinVec_sub_one {N : ℕ} (hN : 3 ≤ N) (k : ℕ) (n : Fin N) :
    circulantSinVec N k (n - ⟨1, by omega⟩) =
      Real.sin (2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) -
        2 * (k : ℝ) * Real.pi / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [circulantSinVec, fin_sub_one_val_eq hN]
  split_ifs with h
  · rw [Nat.cast_sub h, Nat.cast_one]
    congr 1; ring
  · have hn0 : n.val = 0 := by omega
    have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simp only [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have harg1 : 2 * (k : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        -(2 * (k : ℝ) * Real.pi / (N : ℝ)) + (k : ℝ) * (2 * Real.pi) := by
      rw [hcastN]; field_simp [hNne]; ring
    have harg2 : 2 * (k : ℝ) * (n : ℝ) * Real.pi / (N : ℝ) - 2 * (k : ℝ) * Real.pi / (N : ℝ) =
        -(2 * (k : ℝ) * Real.pi / (N : ℝ)) := by
      simp [hn0]
    rw [harg1, sin_add_nat_mul_two_pi, harg2]

/-- For $N \ge 3$, `circulantCosVec N k` is a real eigenvector of `fdCirculantMat N` with
eigenvalue `circulantEigval N k`. -/
theorem fdCirculantMat_mulVec_cos {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    fdCirculantMat N *ᵥ circulantCosVec N k = circulantEigval N k • circulantCosVec N k := by
  ext n
  rw [fdCirculantMat_mulVec hN, Pi.smul_apply, smul_eq_mul,
    circulantCosVec_sub_one hN, circulantCosVec_add_one hN,
    circulantCosVec, circulantEigval, Real.cos_sub, Real.cos_add]
  ring

/-- For $N \ge 3$, `circulantSinVec N k` is a real eigenvector of `fdCirculantMat N` with
eigenvalue `circulantEigval N k`. -/
theorem fdCirculantMat_mulVec_sin {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    fdCirculantMat N *ᵥ circulantSinVec N k = circulantEigval N k • circulantSinVec N k := by
  ext n
  rw [fdCirculantMat_mulVec hN, Pi.smul_apply, smul_eq_mul,
    circulantSinVec_sub_one hN, circulantSinVec_add_one hN,
    circulantSinVec, circulantEigval, Real.sin_sub, Real.sin_add]
  ring

/-- Action of the all-ones matrix $\mathrm{K}_N$ on the constant mode $k = 0$. -/
theorem allOnesMat_mulVec_cos_zero (N : ℕ) :
    allOnesMat N *ᵥ circulantCosVec N 0 = (N : ℝ) • circulantCosVec N 0 := by
  ext i
  simp [allOnesMat, circulantCosVec, Matrix.mulVec, dotProduct]

private lemma sum_roots_of_unity_eq_zero {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    (∑ j : Fin N,
        Complex.exp (Complex.I * ((2 * (k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ))) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * (k : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ))
  have hpow : ∀ j : ℕ,
      Complex.exp (Complex.I * ((2 * (k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ)) =
        ζ ^ j := by
    intro j
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hζN : ζ ^ N = 1 := by
    rw [← hpow N]
    have harg : Complex.I * ((2 * (k : ℝ) * (N : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) =
        (k : ℤ) * (2 * Real.pi * Complex.I) := by
      have hdiv : 2 * (k : ℝ) * (N : ℝ) * Real.pi / (N : ℝ) = 2 * (k : ℝ) * Real.pi := by
        field_simp [hNne]
      rw [hdiv]
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hζne : ζ ≠ 1 := by
    intro heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, one_mul, zero_add, sub_zero, add_zero,
      Complex.intCast_re, Complex.intCast_im] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    ring_nf at him
    have hfrac : (k : ℝ) / (N : ℝ) = (m : ℝ) := by
      apply mul_left_cancel₀ hpi
      calc
        2 * Real.pi * ((k : ℝ) / (N : ℝ)) = (k : ℝ) * Real.pi * (N : ℝ)⁻¹ * 2 := by ring
        _ = Real.pi * (m : ℝ) * 2 := him
        _ = 2 * Real.pi * (m : ℝ) := by ring
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_iff (ne_of_gt hNpos)] at hfrac
    have hkm : (k : ℤ) = m * (N : ℤ) := by exact_mod_cast hfrac
    have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
    have hk_lt : (k : ℤ) < (N : ℤ) := by omega
    have hm_pos : 0 < m := by nlinarith
    nlinarith
  have hfin : (∑ j : Fin N, ζ ^ (j : ℕ)) = ∑ j ∈ Finset.range N, ζ ^ j :=
    Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) N
  simp_rw [hpow]
  rw [hfin, geom_sum_eq hζne N, hζN, sub_self, zero_div]

/-- Action of the all-ones matrix $\mathrm{K}_N$ on nontrivial cosine modes $1 \le k < N$. -/
theorem allOnesMat_mulVec_cos_of_pos {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    allOnesMat N *ᵥ circulantCosVec N k = 0 := by
  ext i
  have hre := congrArg Complex.re (sum_roots_of_unity_eq_zero hk1 hkN)
  rw [Complex.re_sum, Complex.zero_re] at hre
  simp only [allOnesMat, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply]
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, circulantCosVec]

/-- Action of the all-ones matrix $\mathrm{K}_N$ on sine modes $0 \le k < N$. -/
theorem allOnesMat_mulVec_sin {N k : ℕ} (hkN : k < N) :
    allOnesMat N *ᵥ circulantSinVec N k = 0 := by
  ext i
  simp only [allOnesMat, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply]
  by_cases hk0 : k = 0
  · subst hk0
    simp [circulantSinVec]
  · have hk1 : 1 ≤ k := by omega
    have him := congrArg Complex.im (sum_roots_of_unity_eq_zero hk1 hkN)
    rw [Complex.im_sum, Complex.zero_im] at him
    rw [← him]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, circulantSinVec]

/-- The discrete wavenumber $\omega_{N,k} = \frac{2}{h^2}\left(1 - \cos\frac{2k\pi}{N}\right)$. -/
@[expose]
noncomputable def discWaveNumber (h : ℝ) (N k : ℕ) : ℝ :=
  (2 / h ^ 2) * (1 - Real.cos (2 * (k : ℝ) * Real.pi / (N : ℝ)))

/-- The discrete $2 \times 2$ Fourier-mode block $\widehat{L}_{N,k}$ (`\eqref{eq:LNk}`). -/
@[expose]
noncomputable def discBifBlock (β α σ ρ_bullet h : ℝ) (N k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
      (β / 2) * discWaveNumber h N k - α + ρ_bullet * (3 + 2 * σ) +
        if k = 0 then 4 * σ * ρ_bullet else 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => (β / 2) * discWaveNumber h N k - α + ρ_bullet * (1 + 2 * σ)

@[simp]
lemma discBifBlock_apply_zero_zero (β α σ ρ_bullet h : ℝ) (N k : ℕ) :
    discBifBlock β α σ ρ_bullet h N k 0 0 =
      (β / 2) * discWaveNumber h N k - α + ρ_bullet * (3 + 2 * σ) +
        if k = 0 then 4 * σ * ρ_bullet else 0 := rfl

@[simp]
lemma discBifBlock_apply_zero_one (β α σ ρ_bullet h : ℝ) (N k : ℕ) :
    discBifBlock β α σ ρ_bullet h N k 0 1 = -1 := rfl

@[simp]
lemma discBifBlock_apply_one_zero (β α σ ρ_bullet h : ℝ) (N k : ℕ) :
    discBifBlock β α σ ρ_bullet h N k 1 0 = 1 := rfl

@[simp]
lemma discBifBlock_apply_one_one (β α σ ρ_bullet h : ℝ) (N k : ℕ) :
    discBifBlock β α σ ρ_bullet h N k 1 1 =
      (β / 2) * discWaveNumber h N k - α + ρ_bullet * (1 + 2 * σ) := rfl

/-- Block diagonalization of `discSimilarityTarget` on discrete cosine modes for $0 \le k < N$
and $N \ge 3$ via `discBifBlock β α σ ρ_bullet h N k`. -/
theorem discSimilarityTarget_mulVec_cos {N k : ℕ} (hN : 3 ≤ N) (hk : k < N)
    (β α σ ρ_bullet h a b : ℝ) :
    discSimilarityTarget β α σ ρ_bullet h N *ᵥ
        Sum.elim (a • circulantCosVec N k) (b • circulantCosVec N k) =
      Sum.elim
        (((discBifBlock β α σ ρ_bullet h N k *ᵥ ![a, b]) 0) • circulantCosVec N k)
        (((discBifBlock β α σ ρ_bullet h N k *ᵥ ![a, b]) 1) • circulantCosVec N k) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_cos : ((β / (2 * h ^ 2)) • fdCirculantMat N - α • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
      circulantCosVec N k = ((β / 2) * discWaveNumber h N k - α) • circulantCosVec N k := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      fdCirculantMat_mulVec_cos hN k, smul_smul, ← sub_smul]
    congr 1
    simp only [circulantEigval, discWaveNumber]
    ring
  rw [discSimilarityTarget_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    fdLinearBlockMat_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, hM_cos,
    Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
  by_cases hk0 : k = 0
  · subst hk0
    rw [allOnesMat_mulVec_cos_zero]
    ext (i | i) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, discBifBlock_apply_zero_zero,
        discBifBlock_apply_zero_one, discBifBlock_apply_one_zero, discBifBlock_apply_one_one,
        ↓reduceIte]
    · field_simp [hNne]
      ring
    · ring
  · have hk1 : 1 ≤ k := by omega
    rw [allOnesMat_mulVec_cos_of_pos hk1 hk]
    ext (i | i) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, discBifBlock_apply_zero_zero,
        discBifBlock_apply_zero_one, discBifBlock_apply_one_zero, discBifBlock_apply_one_one,
        hk0, ↓reduceIte] <;>
      ring

/-- Block diagonalization of `discSimilarityTarget` on discrete sine modes for $1 \le k < N$
and $N \ge 3$ via `discBifBlock β α σ ρ_bullet h N k`. -/
theorem discSimilarityTarget_mulVec_sin {N k : ℕ} (hN : 3 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N)
    (β α σ ρ_bullet h a b : ℝ) :
    discSimilarityTarget β α σ ρ_bullet h N *ᵥ
        Sum.elim (a • circulantSinVec N k) (b • circulantSinVec N k) =
      Sum.elim
        (((discBifBlock β α σ ρ_bullet h N k *ᵥ ![a, b]) 0) • circulantSinVec N k)
        (((discBifBlock β α σ ρ_bullet h N k *ᵥ ![a, b]) 1) • circulantSinVec N k) := by
  have hkne : k ≠ 0 := by omega
  have hM_sin : ((β / (2 * h ^ 2)) • fdCirculantMat N - α • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
      circulantSinVec N k = ((β / 2) * discWaveNumber h N k - α) • circulantSinVec N k := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      fdCirculantMat_mulVec_sin hN k, smul_smul, ← sub_smul]
    congr 1
    simp only [circulantEigval, discWaveNumber]
    ring
  rw [discSimilarityTarget_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    fdLinearBlockMat_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, hM_sin,
    Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    allOnesMat_mulVec_sin hkN, smul_zero]
  ext (i | i) <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, discBifBlock_apply_zero_zero,
      discBifBlock_apply_zero_one, discBifBlock_apply_one_zero, discBifBlock_apply_one_one,
      hkne, ↓reduceIte] <;>
    ring

/-- Continuum limit of the discrete wavenumber $\omega_{N,k}$ as $N \to \infty$ with
$h_N = \frac{2\pi}{N}$: $\omega_{N,k} \to k^2$ for every fixed $k \in \mathbb{N}$. -/
theorem tendsto_discWaveNumber (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ discWaveNumber (2 * Real.pi / (N : ℝ)) N k)
      Filter.atTop (nhds ((k : ℝ) ^ 2)) := by
  by_cases hk : k = 0
  · subst hk
    simp [discWaveNumber]
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let x : ℕ → ℝ := fun N ↦ (k : ℝ) * Real.pi / (N : ℝ)
    have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hx_ne : ∀ᶠ N : ℕ in Filter.atTop, x N ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [x]
      positivity
    have hx_nhdsNE : Filter.Tendsto x Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_tendsto hx_ne
    have hsin_div : Filter.Tendsto (fun N : ℕ ↦ Real.sin (x N) / x N) Filter.atTop (nhds 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.comp hx_nhdsNE
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (k : ℝ) ^ 2 * (Real.sin (x N) / x N) ^ 2)
        Filter.atTop (nhds ((k : ℝ) ^ 2)) := by
      simpa using (hsin_div.pow 2).const_mul ((k : ℝ) ^ 2)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    dsimp only [discWaveNumber, x]
    have h2x : 2 * (k : ℝ) * Real.pi / (N : ℝ) = 2 * ((k : ℝ) * Real.pi / (N : ℝ)) := by ring
    have hcos : 1 - Real.cos (2 * ((k : ℝ) * Real.pi / (N : ℝ))) =
        2 * Real.sin ((k : ℝ) * Real.pi / (N : ℝ)) ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi / (N : ℝ))]
    rw [h2x, hcos]
    field_simp [Real.pi_ne_zero, hNne, hkne]

end Papers.arxiv_2502_02136
