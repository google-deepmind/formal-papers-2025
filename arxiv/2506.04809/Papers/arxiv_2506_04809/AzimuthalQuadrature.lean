module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04809.RotatedSphericalReduction
public import Papers.arxiv_2506_04809.LebedevQuadrature

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Azimuthal Coordinate Transformation and Trapezoidal Quadrature (Algorithm 3)

Formalizes the rotated spherical angle transformation $(\psi, \gamma) \mapsto (\theta, \phi)$ and
azimuthal trapezoidal quadrature vectors $\mathbf{q}, \mathbf{q}_C, \mathbf{q}_S$ of
Eqs. (17)-(18) (`Manuscript.tex:617-660`) and Algorithm 3:
`rotatedSphereFrameOfAngles`, `rotatedTheta`, `rotatedPhi`, `sphereParam_rotatedTheta_rotatedPhi`,
`azimuthalTrapzVec0`/`C`/`S`, `dotProduct_azimuthalTrapzVec0`/`C`/`S_eq`, exact Fourier-mode
trapezoidal integration, `azimuthalTrapz_trigPoly_shifted_eq`, and the unconditional degree-1
octahedral exactness theorem `dotProduct_azimuthalTrapzVec_octahedral_exact`.
-/

public section

noncomputable section

open Finset Matrix
open scoped Real

namespace Papers.arxiv_2506_04809

/-! ### Rotated coordinate transformation $(\psi, \gamma) \mapsto (\theta, \phi)$ -/

/-- Explicit field-point-aligned orthonormal frame for
$\mathbf{x} = \rho(\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta)$ (Algorithm 3). -/
def rotatedSphereFrameOfAngles (ρ θ φ : ℝ) :
    RotatedSphereFrame (ρ • PaperLib.SphericalHarmonic.sphereParam φ (Real.pi / 2 - θ)) where
  e₁ := WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
  e₂ := WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]
  e₃ := PaperLib.SphericalHarmonic.sphereParam φ (Real.pi / 2 - θ)
  ρ := ρ
  norm_e₁ := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq θ
  norm_e₂ := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
  norm_e₃ := PaperLib.SphericalHarmonic.norm_sphereParam φ (Real.pi / 2 - θ)
  inner_e₁_e₂ := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply]; ring
  inner_e₁_e₃ := by
    rw [PaperLib.SphericalHarmonic.sphereParam_colatitude, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]
    linear_combination Real.cos θ * Real.sin θ * Real.cos_sq_add_sin_sq φ
  inner_e₂_e₃ := by
    rw [PaperLib.SphericalHarmonic.sphereParam_colatitude, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]; ring
  x_eq := rfl

theorem rotatedSphereFrameOfAngles_e₁ (ρ θ φ : ℝ) : (rotatedSphereFrameOfAngles ρ θ φ).e₁ =
    WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := by rfl

theorem rotatedSphereFrameOfAngles_e₂ (ρ θ φ : ℝ) : (rotatedSphereFrameOfAngles ρ θ φ).e₂ =
    WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0] := by rfl

theorem rotatedSphereFrameOfAngles_e₃ (ρ θ φ : ℝ) : (rotatedSphereFrameOfAngles ρ θ φ).e₃ =
    PaperLib.SphericalHarmonic.sphereParam φ (Real.pi / 2 - θ) := by rfl

theorem rotatedSphereFrameOfAngles_ρ (ρ θ φ : ℝ) :
    (rotatedSphereFrameOfAngles ρ θ φ).ρ = ρ := by rfl

/-- Polar angle $\theta(\psi, \gamma) = \arccos(\hat{\mathbf{u}}(\psi, \gamma)_2)$ (Algorithm 3). -/
def rotatedTheta (θ φ ψ γ : ℝ) : ℝ :=
  Real.arccos ((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 2)

theorem rotatedTheta_def (θ φ ψ γ : ℝ) : rotatedTheta θ φ ψ γ =
    Real.arccos ((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 2) := by rfl

/-- Azimuthal angle $\phi(\psi, \gamma) = \arg(u_0 + \mathrm{i} u_1)$ (Algorithm 3). -/
def rotatedPhi (θ φ ψ γ : ℝ) : ℝ :=
  Complex.arg (((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 0 : ℂ) +
    ((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 1 : ℂ) * Complex.I)

theorem rotatedPhi_def (θ φ ψ γ : ℝ) : rotatedPhi θ φ ψ γ =
    Complex.arg (((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 0 : ℂ) +
      ((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 1 : ℂ) * Complex.I) := by rfl

private lemma rotatedUnitVec_sq_sum {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) :
    (rotatedUnitVec F ψ γ) 0 ^ 2 + (rotatedUnitVec F ψ γ) 1 ^ 2 +
      (rotatedUnitVec F ψ γ) 2 ^ 2 = 1 := by
  have hsq : ‖rotatedUnitVec F ψ γ‖ ^ 2 = 1 := by rw [norm_rotatedUnitVec, one_pow]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at hsq

/-- Exact recovery of $\cos(\theta(\psi, \gamma))$. -/
theorem cos_rotatedTheta (θ φ ψ γ : ℝ) : Real.cos (rotatedTheta θ φ ψ γ) =
    (rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 2 := by
  set u := rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ
  have hsum := rotatedUnitVec_sq_sum (rotatedSphereFrameOfAngles 1 θ φ) ψ γ
  have habs : |u 2| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  rw [rotatedTheta_def]; exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

private lemma sin_rotatedTheta_eq_norm_xy (θ φ ψ γ : ℝ) : Real.sin (rotatedTheta θ φ ψ γ) =
    ‖((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 0 : ℂ) +
      ((rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 1 : ℂ) * Complex.I‖ := by
  have hsum := rotatedUnitVec_sq_sum (rotatedSphereFrameOfAngles 1 θ φ) ψ γ
  rw [rotatedTheta_def, Real.sin_arccos, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  congr 1; linarith

/-- Exact recovery of $\sin(\theta(\psi, \gamma))\cos(\phi(\psi, \gamma))$, including at poles. -/
theorem sin_rotatedTheta_mul_cos_rotatedPhi (θ φ ψ γ : ℝ) :
    Real.sin (rotatedTheta θ φ ψ γ) * Real.cos (rotatedPhi θ φ ψ γ) =
      (rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 0 := by
  set u := rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ
  set z : ℂ := (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
  rw [sin_rotatedTheta_eq_norm_xy, rotatedPhi_def]; change ‖z‖ * Real.cos (Complex.arg z) = u 0
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_mul, show u 0 = 0 by simpa [z] using congrArg Complex.re hz]
  · rw [Complex.cos_arg hz, show z.re = u 0 by simp [z],
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- Exact recovery of $\sin(\theta(\psi, \gamma))\sin(\phi(\psi, \gamma))$, including at poles. -/
theorem sin_rotatedTheta_mul_sin_rotatedPhi (θ φ ψ γ : ℝ) :
    Real.sin (rotatedTheta θ φ ψ γ) * Real.sin (rotatedPhi θ φ ψ γ) =
      (rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ) 1 := by
  set u := rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ
  set z : ℂ := (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
  rw [sin_rotatedTheta_eq_norm_xy, rotatedPhi_def]; change ‖z‖ * Real.sin (Complex.arg z) = u 1
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_mul, show u 1 = 0 by simpa [z] using congrArg Complex.im hz]
  · rw [Complex.sin_arg, show z.im = u 1 by simp [z],
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- Unconditional Cartesian recovery: `PaperLib.SphericalHarmonic.sphereParam` at
`(rotatedPhi, Real.pi / 2 - rotatedTheta)` equals
`rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ`. -/
theorem sphereParam_rotatedTheta_rotatedPhi (θ φ ψ γ : ℝ) :
    PaperLib.SphericalHarmonic.sphereParam (rotatedPhi θ φ ψ γ)
        (Real.pi / 2 - rotatedTheta θ φ ψ γ) =
      rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ := by
  rw [PaperLib.SphericalHarmonic.sphereParam_colatitude]; ext j
  fin_cases j <;> simp [sin_rotatedTheta_mul_cos_rotatedPhi,
    sin_rotatedTheta_mul_sin_rotatedPhi, cos_rotatedTheta]

/-! ### Algorithm 3: Azimuthal trapezoidal quadrature vectors $\mathbf{q}, \mathbf{q}_C,
$\mathbf{q}_S$ -/

/-- Azimuthal trapezoidal weight vector $\mathbf{q}$
(Eqs. (17)-(18), `Manuscript.tex:617-660`, Algorithm 3). -/
def azimuthalTrapzVec0 (NS NQ Nγ : ℕ) (w θq φq : Fin NQ → ℝ) (θ φ ψ : ℝ) : Fin NQ → ℝ :=
  (lebedevAnalysisMatrix NS NQ w θq φq).transpose.mulVec ((2 * Real.pi / (Nγ : ℝ)) •
    ∑ i ∈ Finset.range Nγ, sphericalHarmonicEvalVec NS (rotatedTheta θ φ ψ
      (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))))

theorem azimuthalTrapzVec0_def (NS NQ Nγ : ℕ) (w θq φq : Fin NQ → ℝ) (θ φ ψ : ℝ) :
    azimuthalTrapzVec0 NS NQ Nγ w θq φq θ φ ψ =
      (lebedevAnalysisMatrix NS NQ w θq φq).transpose.mulVec ((2 * Real.pi / (Nγ : ℝ)) •
        ∑ i ∈ Finset.range Nγ, sphericalHarmonicEvalVec NS (rotatedTheta θ φ ψ
          (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
          (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))) := by rfl

/-- Cosine-weighted azimuthal trapezoidal weight vector $\mathbf{q}_C$ (Algorithm 3). -/
def azimuthalTrapzVecC (NS NQ Nγ : ℕ) (w θq φq : Fin NQ → ℝ) (θ φ ψ : ℝ) : Fin NQ → ℝ :=
  (lebedevAnalysisMatrix NS NQ w θq φq).transpose.mulVec ((2 * Real.pi / (Nγ : ℝ)) •
    ∑ i ∈ Finset.range Nγ, Real.cos (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) •
      sphericalHarmonicEvalVec NS (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
        (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))))

theorem azimuthalTrapzVecC_def (NS NQ Nγ : ℕ) (w θq φq : Fin NQ → ℝ) (θ φ ψ : ℝ) :
    azimuthalTrapzVecC NS NQ Nγ w θq φq θ φ ψ =
      (lebedevAnalysisMatrix NS NQ w θq φq).transpose.mulVec ((2 * Real.pi / (Nγ : ℝ)) •
        ∑ i ∈ Finset.range Nγ, Real.cos (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) •
          sphericalHarmonicEvalVec NS (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
            (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))) := by rfl

/-- Sine-weighted azimuthal trapezoidal weight vector $\mathbf{q}_S$ (Algorithm 3). -/
def azimuthalTrapzVecS (NS NQ Nγ : ℕ) (w θq φq : Fin NQ → ℝ) (θ φ ψ : ℝ) : Fin NQ → ℝ :=
  (lebedevAnalysisMatrix NS NQ w θq φq).transpose.mulVec ((2 * Real.pi / (Nγ : ℝ)) •
    ∑ i ∈ Finset.range Nγ, Real.sin (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) •
      sphericalHarmonicEvalVec NS (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
        (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))))

theorem azimuthalTrapzVecS_def (NS NQ Nγ : ℕ) (w θq φq : Fin NQ → ℝ) (θ φ ψ : ℝ) :
    azimuthalTrapzVecS NS NQ Nγ w θq φq θ φ ψ =
      (lebedevAnalysisMatrix NS NQ w θq φq).transpose.mulVec ((2 * Real.pi / (Nγ : ℝ)) •
        ∑ i ∈ Finset.range Nγ, Real.sin (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) •
          sphericalHarmonicEvalVec NS (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
            (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))) := by rfl

private lemma dotProduct_azimuthalTrapz_weighted (NS NQ Nγ : ℕ) (w θq φq fvals : Fin NQ → ℝ)
    (θ φ ψ : ℝ) (μ : ℕ → ℝ) :
    dotProduct ((lebedevAnalysisMatrix NS NQ w θq φq).transpose.mulVec ((2 * Real.pi / (Nγ : ℝ)) •
        ∑ i ∈ Finset.range Nγ, μ i • sphericalHarmonicEvalVec NS
          (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
          (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))))) fvals =
      (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, μ i *
        sphericalHarmonicInterpolant NS NQ w θq φq fvals
          (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
          (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, smul_dotProduct, sum_dotProduct,
    smul_eq_mul]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul,
    sphericalHarmonicInterpolant_def]

/-- Exact contraction identity for `azimuthalTrapzVec0`
(Eqs. (17)-(18), `Manuscript.tex:617-660`, Algorithm 3). -/
theorem dotProduct_azimuthalTrapzVec0_eq (NS NQ Nγ : ℕ) (w θq φq fvals : Fin NQ → ℝ)
    (θ φ ψ : ℝ) : dotProduct (azimuthalTrapzVec0 NS NQ Nγ w θq φq θ φ ψ) fvals =
      (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        sphericalHarmonicInterpolant NS NQ w θq φq fvals
          (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
          (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) := by
  simpa only [azimuthalTrapzVec0_def, one_smul, one_mul] using
    dotProduct_azimuthalTrapz_weighted NS NQ Nγ w θq φq fvals θ φ ψ (fun _ ↦ 1)

/-- Exact contraction identity for `azimuthalTrapzVecC`
(Eqs. (17)-(18), `Manuscript.tex:617-660`, Algorithm 3). -/
theorem dotProduct_azimuthalTrapzVecC_eq (NS NQ Nγ : ℕ) (w θq φq fvals : Fin NQ → ℝ)
    (θ φ ψ : ℝ) : dotProduct (azimuthalTrapzVecC NS NQ Nγ w θq φq θ φ ψ) fvals =
      (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, Real.cos (2 * Real.pi * (i : ℝ) /
          (Nγ : ℝ)) * sphericalHarmonicInterpolant NS NQ w θq φq fvals
          (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
          (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) := by
  rw [azimuthalTrapzVecC_def]; exact dotProduct_azimuthalTrapz_weighted NS NQ Nγ w θq φq fvals
    θ φ ψ (fun i ↦ Real.cos (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))

/-- Exact contraction identity for `azimuthalTrapzVecS`
(Eqs. (17)-(18), `Manuscript.tex:617-660`, Algorithm 3). -/
theorem dotProduct_azimuthalTrapzVecS_eq (NS NQ Nγ : ℕ) (w θq φq fvals : Fin NQ → ℝ)
    (θ φ ψ : ℝ) : dotProduct (azimuthalTrapzVecS NS NQ Nγ w θq φq θ φ ψ) fvals =
      (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, Real.sin (2 * Real.pi * (i : ℝ) /
          (Nγ : ℝ)) * sphericalHarmonicInterpolant NS NQ w θq φq fvals
          (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
          (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) := by
  rw [azimuthalTrapzVecS_def]; exact dotProduct_azimuthalTrapz_weighted NS NQ Nγ w θq φq fvals
    θ φ ψ (fun i ↦ Real.sin (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))

/-! ### Exact azimuthal trapezoidal integration of Fourier modes
(Eqs. (17)-(18), `Manuscript.tex:617-660`) -/

private lemma azimuthalTrapz_freq_ne_mul_two_pi {Nγ k : ℕ} (hk0 : 0 < k) (hk : k < Nγ) :
    ∀ m : ℤ, 2 * Real.pi * (k : ℝ) / (Nγ : ℝ) ≠ (m : ℝ) * (2 * Real.pi) := by
  intro m hm; have hN : (Nγ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (k : ℤ) = m * (Nγ : ℤ) := by
    exact_mod_cast show (k : ℝ) = (m : ℝ) * (Nγ : ℝ) by
      have hmul := (div_eq_iff hN).mp hm; nlinarith [Real.pi_pos]
  have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk0
  have hk_lt : (k : ℤ) < (Nγ : ℤ) := by exact_mod_cast hk
  rcases le_or_gt m 0 with hm0 | hm0 <;> nlinarith

/-- Exact $N_\gamma$-point trapezoidal integration of $\cos(k\gamma)$ for $0 \le k < N_\gamma$. -/
theorem azimuthalTrapz_cos_eq_integral {Nγ k : ℕ} (hN : 0 < Nγ) (hk : k < Nγ) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * γ) := by
  by_cases hk0 : k = 0
  · subst hk0; have hN' : (Nγ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hN']
  · have hN' : (Nγ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hsum : ∑ i ∈ Finset.range Nγ,
        Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) = 0 := by
      rw [Finset.sum_congr rfl (fun (i : ℕ) _ ↦ show Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) /
          (Nγ : ℝ))) = Real.cos ((2 * Real.pi * (k : ℝ) / (Nγ : ℝ)) * (i : ℝ) + 0) by
          congr 1; ring),
        Real.sum_cos Nγ (azimuthalTrapz_freq_ne_mul_two_pi (Nat.pos_of_ne_zero hk0) hk) 0,
        show (Nγ : ℝ) * (2 * Real.pi * (k : ℝ) / (Nγ : ℝ)) / 2 = (k : ℝ) * Real.pi by
          field_simp [hN'], Real.sin_nat_mul_pi, zero_mul, zero_div]
    rw [hsum, mul_zero, intervalIntegral.integral_comp_mul_left (f := Real.cos) hk', integral_cos,
      show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      mul_zero, Real.sin_nat_mul_pi, Real.sin_zero, sub_self, smul_zero]

/-- Exact $N_\gamma$-point trapezoidal integration of $\sin(k\gamma)$ for $0 \le k < N_\gamma$. -/
theorem azimuthalTrapz_sin_eq_integral {Nγ k : ℕ} (hk : k < Nγ) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * γ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hN' : (Nγ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hsum : ∑ i ∈ Finset.range Nγ,
        Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) = 0 := by
      rw [Finset.sum_congr rfl (fun (i : ℕ) _ ↦ show Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) /
          (Nγ : ℝ))) = Real.sin ((2 * Real.pi * (k : ℝ) / (Nγ : ℝ)) * (i : ℝ) + 0) by
          congr 1; ring),
        Real.sum_sin Nγ (azimuthalTrapz_freq_ne_mul_two_pi (Nat.pos_of_ne_zero hk0) hk) 0,
        show (Nγ : ℝ) * (2 * Real.pi * (k : ℝ) / (Nγ : ℝ)) / 2 = (k : ℝ) * Real.pi by
          field_simp [hN'], Real.sin_nat_mul_pi, zero_mul, zero_div]
    rw [hsum, mul_zero, intervalIntegral.integral_comp_mul_left (f := Real.sin) hk', integral_sin,
      mul_zero, Real.cos_zero, Real.cos_nat_mul_two_pi, sub_self, smul_zero]

private lemma azimuthalTrapz_prod_step {Nγ : ℕ} (f h1 h2 : ℝ → ℝ) (a b : ℕ) (s : ℝ)
    (hc1 : Continuous h1) (hc2 : Continuous h2)
    (h1_eq : (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        h1 ((a : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), h1 ((a : ℝ) * γ))
    (h2_eq : (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        h2 ((b : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), h2 ((b : ℝ) * γ))
    (hid : ∀ x, f x = (1 / 2 : ℝ) * (h1 ((a : ℝ) * x) + s * h2 ((b : ℝ) * x))) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, f (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), f γ := by
  simp_rw [hid]
  have hi1 : IntervalIntegrable (fun γ : ℝ ↦ h1 ((a : ℝ) * γ)) MeasureTheory.volume 0 (2 * Real.pi)
    :=
    (hc1.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun γ : ℝ ↦ h2 ((b : ℝ) * γ)) MeasureTheory.volume 0 (2 * Real.pi)
    :=
    (hc2.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 (hi2.const_mul s),
    intervalIntegral.integral_const_mul, ← h1_eq, ← h2_eq]; ring

private lemma azimuthalTrapz_cos_mul_cos {Nγ k : ℕ} (hk : k + 1 < Nγ) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) /
        (Nγ : ℝ))) * Real.cos (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * γ) * Real.cos γ := by
  cases k with
  | zero => simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, Nat.cast_one] using
      azimuthalTrapz_cos_eq_integral (k := 1) (by omega) hk
  | succ m =>
    refine azimuthalTrapz_prod_step (fun γ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * γ) * Real.cos γ)
      Real.cos Real.cos m (m + 2) 1 Real.continuous_cos Real.continuous_cos
      (azimuthalTrapz_cos_eq_integral (by omega) (by omega))
      (azimuthalTrapz_cos_eq_integral (by omega) hk) fun x ↦ ?_
    have h := Real.two_mul_cos_mul_cos (((m + 1 : ℕ) : ℝ) * x) x
    rw [show ((m + 1 : ℕ) : ℝ) * x - x = (m : ℝ) * x by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) * x + x = ((m + 2 : ℕ) : ℝ) * x by push_cast; ring] at h; linarith

private lemma azimuthalTrapz_sin_mul_cos {Nγ k : ℕ} (hk : k + 1 < Nγ) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) /
        (Nγ : ℝ))) * Real.cos (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * γ) * Real.cos γ := by
  cases k with
  | zero => simp
  | succ m =>
    refine azimuthalTrapz_prod_step (fun γ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * γ) * Real.cos γ)
      Real.sin Real.sin m (m + 2) 1 Real.continuous_sin Real.continuous_sin
      (azimuthalTrapz_sin_eq_integral (by omega)) (azimuthalTrapz_sin_eq_integral hk) fun x ↦ ?_
    have h := Real.two_mul_sin_mul_cos (((m + 1 : ℕ) : ℝ) * x) x
    rw [show ((m + 1 : ℕ) : ℝ) * x - x = (m : ℝ) * x by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) * x + x = ((m + 2 : ℕ) : ℝ) * x by push_cast; ring] at h; linarith

private lemma azimuthalTrapz_cos_mul_sin {Nγ k : ℕ} (hk : k + 1 < Nγ) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) /
        (Nγ : ℝ))) * Real.sin (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * γ) * Real.sin γ := by
  cases k with
  | zero => simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, Nat.cast_one] using
      azimuthalTrapz_sin_eq_integral (k := 1) hk
  | succ m =>
    refine azimuthalTrapz_prod_step (fun γ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * γ) * Real.sin γ)
      Real.sin Real.sin (m + 2) m (-1) Real.continuous_sin Real.continuous_sin
      (azimuthalTrapz_sin_eq_integral hk) (azimuthalTrapz_sin_eq_integral (by omega)) fun x ↦ ?_
    have h := Real.two_mul_sin_mul_cos x (((m + 1 : ℕ) : ℝ) * x)
    rw [show x - ((m + 1 : ℕ) : ℝ) * x = -((m : ℝ) * x) by push_cast; ring,
      show x + ((m + 1 : ℕ) : ℝ) * x = ((m + 2 : ℕ) : ℝ) * x by push_cast; ring,
      Real.sin_neg] at h; linarith

private lemma azimuthalTrapz_sin_mul_sin {Nγ k : ℕ} (hk : k + 1 < Nγ) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ, Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) /
        (Nγ : ℝ))) * Real.sin (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * γ) * Real.sin γ := by
  cases k with
  | zero => simp
  | succ m =>
    refine azimuthalTrapz_prod_step (fun γ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * γ) * Real.sin γ)
      Real.cos Real.cos m (m + 2) (-1) Real.continuous_cos Real.continuous_cos
      (azimuthalTrapz_cos_eq_integral (by omega) (by omega))
      (azimuthalTrapz_cos_eq_integral (by omega) hk) fun x ↦ ?_
    have h := Real.two_mul_sin_mul_sin (((m + 1 : ℕ) : ℝ) * x) x
    rw [show ((m + 1 : ℕ) : ℝ) * x - x = (m : ℝ) * x by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) * x + x = ((m + 2 : ℕ) : ℝ) * x by push_cast; ring] at h; linarith

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    obtain ⟨hsi, hse⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi' := hf i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨hi'.add hsi, by rw [intervalIntegral.integral_add hi' hsi, hse]⟩

private lemma azimuthalTrapz_trigPoly_weighted {M Nγ : ℕ} (w : ℝ → ℝ) (hw : Continuous w)
    (hcos : ∀ k ∈ Finset.range (M + 1), (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) *
          w (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * γ) * w γ)
    (hsin : ∀ k ∈ Finset.range (M + 1), (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) *
          w (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * γ) * w γ)
    (g : ℝ → ℝ → ℝ → ℝ) (A B : ℕ → ℝ → ℝ → ℝ) (ψ τ : ℝ)
    (hg : ∀ γ, g ψ γ τ = ∑ k ∈ Finset.range (M + 1),
      (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ))) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        w (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) * g ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) τ =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * w γ := by
  simp_rw [hg, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hint : ∀ k ∈ Finset.range (M + 1), IntervalIntegrable (fun γ : ℝ ↦
      (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ)) * w γ)
      MeasureTheory.volume 0 (2 * Real.pi) := fun k _ ↦
    (by fun_prop : Continuous fun γ : ℝ ↦ (A k ψ τ * Real.cos ((k : ℝ) * γ) +
      B k ψ τ * Real.sin ((k : ℝ) * γ)) * w γ).intervalIntegrable _ _
  rw [Finset.mul_sum, (intervalIntegral_finset_sum (Finset.range (M + 1)) (fun k γ ↦
    (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ)) * w γ) 0 (2 * Real.pi)
    hint).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hc : IntervalIntegrable (fun γ : ℝ ↦ Real.cos ((k : ℝ) * γ) * w γ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun γ : ℝ ↦ Real.cos ((k : ℝ) * γ) * w γ).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun γ : ℝ ↦ Real.sin ((k : ℝ) * γ) * w γ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun γ : ℝ ↦ Real.sin ((k : ℝ) * γ) * w γ).intervalIntegrable _ _
  rw [show (fun γ : ℝ ↦ (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ)) *
        w γ) = fun γ : ℝ ↦ A k ψ τ * (Real.cos ((k : ℝ) * γ) * w γ) +
        B k ψ τ * (Real.sin ((k : ℝ) * γ) * w γ) from funext fun γ ↦ by ring,
    intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hcos k hk,
    ← hsin k hk, show ∑ i ∈ Finset.range Nγ, w (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) *
        (A k ψ τ * Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) +
          B k ψ τ * Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))) =
      A k ψ τ * ∑ i ∈ Finset.range Nγ, Real.cos ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) *
          w (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) +
      B k ψ τ * ∑ i ∈ Finset.range Nγ, Real.sin ((k : ℝ) * (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) *
          w (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring

/-- Exact trapezoidal integration of `azimuthalMoment0` for degree $M$ ($M + 1 < N_\gamma$). -/
theorem azimuthalTrapz_trigPoly_eq_moment0 {M Nγ : ℕ} (hM : M + 1 < Nγ)
    (g : ℝ → ℝ → ℝ → ℝ) (A B : ℕ → ℝ → ℝ → ℝ) (ψ τ : ℝ)
    (hg : ∀ γ, g ψ γ τ = ∑ k ∈ Finset.range (M + 1),
      (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ))) :
    (2 * Real.pi / (Nγ : ℝ)) *
        ∑ i ∈ Finset.range Nγ, g ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) τ =
      azimuthalMoment0 g ψ τ := by
  rw [azimuthalMoment0_def]
  simpa only [one_mul, mul_one] using azimuthalTrapz_trigPoly_weighted (fun _ ↦ 1) continuous_const
    (fun k hk ↦ by simpa only [mul_one] using
      azimuthalTrapz_cos_eq_integral (by omega) (by rw [Finset.mem_range] at hk; omega))
    (fun k hk ↦ by simpa only [mul_one] using
      azimuthalTrapz_sin_eq_integral (by rw [Finset.mem_range] at hk; omega)) g A B ψ τ hg

/-- Exact trapezoidal integration of `azimuthalMomentC` for degree $M$ ($M + 1 < N_\gamma$). -/
theorem azimuthalTrapz_trigPoly_eq_momentC {M Nγ : ℕ} (hM : M + 1 < Nγ)
    (g : ℝ → ℝ → ℝ → ℝ) (A B : ℕ → ℝ → ℝ → ℝ) (ψ τ : ℝ)
    (hg : ∀ γ, g ψ γ τ = ∑ k ∈ Finset.range (M + 1),
      (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ))) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        Real.cos (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) * g ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) τ =
      azimuthalMomentC g ψ τ := by
  rw [azimuthalMomentC_def]; exact azimuthalTrapz_trigPoly_weighted Real.cos Real.continuous_cos
    (fun k hk ↦ azimuthalTrapz_cos_mul_cos (by rw [Finset.mem_range] at hk; omega))
    (fun k hk ↦ azimuthalTrapz_sin_mul_cos (by rw [Finset.mem_range] at hk; omega)) g A B ψ τ hg

/-- Exact trapezoidal integration of `azimuthalMomentS` for degree $M$ ($M + 1 < N_\gamma$). -/
theorem azimuthalTrapz_trigPoly_eq_momentS {M Nγ : ℕ} (hM : M + 1 < Nγ)
    (g : ℝ → ℝ → ℝ → ℝ) (A B : ℕ → ℝ → ℝ → ℝ) (ψ τ : ℝ)
    (hg : ∀ γ, g ψ γ τ = ∑ k ∈ Finset.range (M + 1),
      (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ))) :
    (2 * Real.pi / (Nγ : ℝ)) * ∑ i ∈ Finset.range Nγ,
        Real.sin (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) * g ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) τ =
      azimuthalMomentS g ψ τ := by
  rw [azimuthalMomentS_def]; exact azimuthalTrapz_trigPoly_weighted Real.sin Real.continuous_sin
    (fun k hk ↦ azimuthalTrapz_cos_mul_sin (by rw [Finset.mem_range] at hk; omega))
    (fun k hk ↦ azimuthalTrapz_sin_mul_sin (by rw [Finset.mem_range] at hk; omega)) g A B ψ τ hg

/-- Shifted-index invariance between Eq. (18) ($\gamma_j = 2\pi(j - 1)/N_\gamma$,
`Manuscript.tex:659`) and Algorithm 3 ($\gamma_i = 2\pi i/N_\gamma$, `Manuscript.tex:1018`) for any
$2\pi$-periodic function $f$. -/
theorem azimuthalTrapz_trigPoly_shifted_eq (Nγ : ℕ) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) :
    (2 * Real.pi / (Nγ : ℝ)) *
        ∑ j ∈ Finset.range Nγ, f (2 * Real.pi * ((j : ℝ) - 1) / (Nγ : ℝ)) =
      (2 * Real.pi / (Nγ : ℝ)) *
        ∑ i ∈ Finset.range Nγ, f (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) := by
  cases Nγ with
  | zero => simp
  | succ n =>
    congr 1; rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : f (2 * Real.pi * (((0 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) =
        f (2 * Real.pi * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [← show 2 * Real.pi * (((0 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) + 2 * Real.pi =
          2 * Real.pi * (n : ℝ) / ((n + 1 : ℕ) : ℝ) by push_cast; field_simp [hn]; ring, hf]
    have hrest : ∑ i ∈ Finset.range n, f (2 * Real.pi * (((i + 1 : ℕ) : ℝ) - 1) /
        ((n + 1 : ℕ) : ℝ)) = ∑ i ∈ Finset.range n, f (2 * Real.pi * (i : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
    rw [h0, hrest]

/-- Concrete non-vacuity witness ($M = 1$, $N_\gamma = 3$) for
$g(\psi, \gamma, \tau) = 1 + 2\cos\gamma + 3\sin\gamma$. -/
theorem azimuthalTrapz_trigPoly_witness :
    let g : ℝ → ℝ → ℝ → ℝ := fun _ γ _ ↦ 1 + 2 * Real.cos γ + 3 * Real.sin γ
    (2 * Real.pi / (3 : ℝ)) * ∑ i ∈ Finset.range 3, g 0 (2 * Real.pi * (i : ℝ) / (3 : ℝ)) 0 =
        azimuthalMoment0 g 0 0 ∧
      (2 * Real.pi / (3 : ℝ)) * ∑ i ∈ Finset.range 3,
          Real.cos (2 * Real.pi * (i : ℝ) / (3 : ℝ)) * g 0 (2 * Real.pi * (i : ℝ) / (3 : ℝ)) 0 =
        azimuthalMomentC g 0 0 ∧
      (2 * Real.pi / (3 : ℝ)) * ∑ i ∈ Finset.range 3,
          Real.sin (2 * Real.pi * (i : ℝ) / (3 : ℝ)) * g 0 (2 * Real.pi * (i : ℝ) / (3 : ℝ)) 0 =
        azimuthalMomentS g 0 0 := by
  dsimp only
  let g : ℝ → ℝ → ℝ → ℝ := fun _ γ _ ↦ 1 + 2 * Real.cos γ + 3 * Real.sin γ
  let A : ℕ → ℝ → ℝ → ℝ := fun k _ _ ↦ if k = 0 then 1 else if k = 1 then 2 else 0
  let B : ℕ → ℝ → ℝ → ℝ := fun k _ _ ↦ if k = 1 then 3 else 0
  have hg : ∀ γ, g 0 γ 0 = ∑ k ∈ Finset.range 2,
      (A k 0 0 * Real.cos ((k : ℝ) * γ) + B k 0 0 * Real.sin ((k : ℝ) * γ)) := fun γ ↦ by
    simp only [g, A, B, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, Real.cos_zero, Real.sin_zero, ite_true, ite_false, Nat.one_ne_zero]; ring
  exact ⟨azimuthalTrapz_trigPoly_eq_moment0 (M := 1) (Nγ := 3) (by omega) g A B 0 0 hg,
    azimuthalTrapz_trigPoly_eq_momentC (M := 1) (Nγ := 3) (by omega) g A B 0 0 hg,
    azimuthalTrapz_trigPoly_eq_momentS (M := 1) (Nγ := 3) (by omega) g A B 0 0 hg⟩

/-! ### Exactness of Algorithm 3 and unconditional degree-1 octahedral theorem -/

/-- Exactness of Algorithm 3 (Eqs. (17)-(18), `Manuscript.tex:617-660`): whenever the spherical
harmonic interpolant at `(rotatedTheta θ φ ψ γ_i, rotatedPhi θ φ ψ γ_i)` matches a degree-$M$
trigonometric polynomial $g(\psi, \gamma, \tau)$ ($M + 1 < N_\gamma$), pairing
`azimuthalTrapzVec0`/`C`/`S` with `fvals` recovers `azimuthalMoment0`/`C`/`S`. -/
theorem dotProduct_azimuthalTrapzVec_eq_moments (NS NQ M Nγ : ℕ) (hM : M + 1 < Nγ)
    (w θq φq fvals : Fin NQ → ℝ) (θ φ ψ : ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (A B : ℕ → ℝ → ℝ → ℝ) (τ : ℝ)
    (hg : ∀ γ, g ψ γ τ = ∑ k ∈ Finset.range (M + 1),
      (A k ψ τ * Real.cos ((k : ℝ) * γ) + B k ψ τ * Real.sin ((k : ℝ) * γ)))
    (hmatch : ∀ i ∈ Finset.range Nγ,
      sphericalHarmonicInterpolant NS NQ w θq φq fvals
        (rotatedTheta θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)))
        (rotatedPhi θ φ ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ))) =
      g ψ (2 * Real.pi * (i : ℝ) / (Nγ : ℝ)) τ) :
    dotProduct (azimuthalTrapzVec0 NS NQ Nγ w θq φq θ φ ψ) fvals = azimuthalMoment0 g ψ τ ∧
      dotProduct (azimuthalTrapzVecC NS NQ Nγ w θq φq θ φ ψ) fvals = azimuthalMomentC g ψ τ ∧
      dotProduct (azimuthalTrapzVecS NS NQ Nγ w θq φq θ φ ψ) fvals = azimuthalMomentS g ψ τ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct_azimuthalTrapzVec0_eq, Finset.sum_congr rfl hmatch]
    exact azimuthalTrapz_trigPoly_eq_moment0 hM g A B ψ τ hg
  · rw [dotProduct_azimuthalTrapzVecC_eq, Finset.sum_congr rfl fun i hi ↦ congrArg _ (hmatch i hi)]
    exact azimuthalTrapz_trigPoly_eq_momentC hM g A B ψ τ hg
  · rw [dotProduct_azimuthalTrapzVecS_eq, Finset.sum_congr rfl fun i hi ↦ congrArg _ (hmatch i hi)]
    exact azimuthalTrapz_trigPoly_eq_momentS hM g A B ψ τ hg

private lemma carleyHarmonic_deg_le_one_rotated (θ φ ψ γ : ℝ) :
    let θ' := rotatedTheta θ φ ψ γ; let φ' := rotatedPhi θ φ ψ γ
    let u := rotatedUnitVec (rotatedSphereFrameOfAngles 1 θ φ) ψ γ
    carleyHarmonicCos 0 0 θ' φ' = Real.sqrt (1 / 2) ∧
      carleyHarmonicCos 1 0 θ' φ' = Real.sqrt (3 / 2) * u 2 ∧
      carleyHarmonicCos 1 1 θ' φ' = Real.sqrt (3 / 4) * u 0 ∧
      (∀ n, carleyHarmonicSin n 0 θ' φ' = 0) ∧
      carleyHarmonicSin 1 1 θ' φ' = Real.sqrt (3 / 4) * u 1 := by
  intro θ' φ' u
  have hsin_sq : (1 - Real.cos θ' ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ' := by
    rw [← Real.sqrt_eq_rpow, cos_rotatedTheta, ← Real.sin_arccos, ← rotatedTheta_def]
  refine ⟨?_, ?_, ?_, fun n ↦ ?_, ?_⟩
  · rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Int.natCast_zero,
      Real.assocLegendreUnsigned_zero_right, Polynomial.legendre_zero]; simp [Nat.factorial]
  · rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Int.natCast_zero,
      Real.assocLegendreUnsigned_zero_right, Polynomial.legendre_one, Polynomial.eval_X,
      cos_rotatedTheta]; norm_num [Nat.factorial]; rfl
  · rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Int.natCast_one,
      Real.assocLegendreUnsigned_one_one, hsin_sq, Nat.cast_one, one_mul, mul_assoc,
      sin_rotatedTheta_mul_cos_rotatedPhi]; norm_num [Nat.factorial]; rfl
  · simp [carleyHarmonicSin_def]
  · rw [carleyHarmonicSin_def, carleyAssocLegendreBar_def, Int.natCast_one,
      Real.assocLegendreUnsigned_one_one, hsin_sq, Nat.cast_one, one_mul, mul_assoc,
      sin_rotatedTheta_mul_sin_rotatedPhi]; norm_num [Nat.factorial]; rfl

/-- Unconditional Algorithm 3 exactness for the 6-point octahedral Lebedev rule ($N_S = 1$,
$N_Q = 6$) for every $N_\gamma > 2$, $(\theta, \phi, \psi)$, and degree-$\le 1$ harmonic. -/
theorem dotProduct_azimuthalTrapzVec_octahedral_exact (Nγ : ℕ) (hN : 2 < Nγ)
    (θ φ ψ : ℝ) (a b : ℕ → ℕ → ℝ) :
    let fvals : Fin 6 → ℝ := fun i ↦
      ∑ n ∈ Finset.range 2, ∑ m ∈ Finset.range (n + 1),
        (a n m * carleyHarmonicCos n m (octahedralLebedevTheta i) (octahedralLebedevPhi i) +
          b n m * carleyHarmonicSin n m (octahedralLebedevTheta i) (octahedralLebedevPhi i))
    let g : ℝ → ℝ → ℝ → ℝ := fun ψ' γ _ ↦
      ∑ n ∈ Finset.range 2, ∑ m ∈ Finset.range (n + 1),
        (a n m * carleyHarmonicCos n m (rotatedTheta θ φ ψ' γ) (rotatedPhi θ φ ψ' γ) +
          b n m * carleyHarmonicSin n m (rotatedTheta θ φ ψ' γ) (rotatedPhi θ φ ψ' γ))
    dotProduct (azimuthalTrapzVec0 1 6 Nγ octahedralLebedevWeights
          octahedralLebedevTheta octahedralLebedevPhi θ φ ψ) fvals =
        azimuthalMoment0 g ψ 0 ∧
      dotProduct (azimuthalTrapzVecC 1 6 Nγ octahedralLebedevWeights
          octahedralLebedevTheta octahedralLebedevPhi θ φ ψ) fvals =
        azimuthalMomentC g ψ 0 ∧
      dotProduct (azimuthalTrapzVecS 1 6 Nγ octahedralLebedevWeights
          octahedralLebedevTheta octahedralLebedevPhi θ φ ψ) fvals =
        azimuthalMomentS g ψ 0 := by
  extract_lets fvals g; set F := rotatedSphereFrameOfAngles 1 θ φ
  let C₀ := a 0 0 * Real.sqrt (1 / 2) + a 1 0 * Real.sqrt (3 / 2) * (Real.cos ψ * F.e₃ 2) +
    a 1 1 * Real.sqrt (3 / 4) * (Real.cos ψ * F.e₃ 0) +
    b 1 1 * Real.sqrt (3 / 4) * (Real.cos ψ * F.e₃ 1)
  let C₁ := a 1 0 * Real.sqrt (3 / 2) * (Real.sin ψ * F.e₁ 2) +
    a 1 1 * Real.sqrt (3 / 4) * (Real.sin ψ * F.e₁ 0) +
    b 1 1 * Real.sqrt (3 / 4) * (Real.sin ψ * F.e₁ 1)
  let S₁ := a 1 0 * Real.sqrt (3 / 2) * (Real.sin ψ * F.e₂ 2) +
    a 1 1 * Real.sqrt (3 / 4) * (Real.sin ψ * F.e₂ 0) +
    b 1 1 * Real.sqrt (3 / 4) * (Real.sin ψ * F.e₂ 1)
  let A : ℕ → ℝ → ℝ → ℝ := fun k _ _ ↦ if k = 0 then C₀ else if k = 1 then C₁ else 0
  let B : ℕ → ℝ → ℝ → ℝ := fun k _ _ ↦ if k = 1 then S₁ else 0
  have hg : ∀ γ, g ψ γ 0 = ∑ k ∈ Finset.range 2,
      (A k ψ 0 * Real.cos ((k : ℝ) * γ) + B k ψ 0 * Real.sin ((k : ℝ) * γ)) := fun γ ↦ by
    obtain ⟨hc00, hc10, hc11, hs0, hs11⟩ := carleyHarmonic_deg_le_one_rotated θ φ ψ γ
    have hu : ∀ j : Fin 3, rotatedUnitVec F ψ γ j = Real.sin ψ * Real.cos γ * F.e₁ j +
        Real.sin ψ * Real.sin γ * F.e₂ j + Real.cos ψ * F.e₃ j := fun j ↦ by
      rw [rotatedUnitVec_def]; simp
    simp only [g, A, B, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, zero_mul, one_mul, Real.cos_zero, Real.sin_zero, ite_true, ite_false,
      Nat.one_ne_zero]
    rw [hc00, hc10, hc11, hs0 0, hs0 1, hs11, hu 0, hu 1, hu 2]; ring
  exact dotProduct_azimuthalTrapzVec_eq_moments 1 6 1 Nγ (by omega)
    octahedralLebedevWeights octahedralLebedevTheta octahedralLebedevPhi fvals θ φ ψ g A B 0 hg
    fun i _ ↦ sphericalHarmonicInterpolant_octahedralLebedev_exact a b _ _

end Papers.arxiv_2506_04809
