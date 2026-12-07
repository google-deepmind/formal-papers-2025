module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.KineticTransport.NewtonianPotential
public import Papers.arxiv_2504_20576.BirkhoffSymplectic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Klein--Gordon--Wave PDE Models, Rescaling Reductions, and Hermite Mode Expansions

This module formalizes the relativistic and non-relativistic PDE hierarchy on smooth spatial
fields in Section 1 (together with a concrete three-dimensional Newtonian potential witness
satisfying Poisson's equation and vanishing at infinity), the physical dark-matter dimensional
reduction in Appendix A, and the orthonormal Schwartz mode decomposition and three-dimensional
Hermite basis expansion in Subsection 3.3 under standard Lean axioms (`arXiv:2504.20576v2`,
Marangon, Ponno, and Zanelli).

## Main declarations

- `Papers.«arxiv-2504.20576».dAlembertian`, `Papers.«arxiv-2504.20576».IsKGWSystem`,
  `Papers.«arxiv-2504.20576».IsStationarySPSystem`, `Papers.«arxiv-2504.20576».IsRescaledKGWSystem`,
  `Papers.«arxiv-2504.20576».IsRealKGWHamiltonEq`
- `Papers.«arxiv-2504.20576».kgwEnvelopePsiFun`, `Papers.«arxiv-2504.20576».kgwEnvelopePsi`,
  `Papers.«arxiv-2504.20576».IsSWWithRemainder`,
  `Papers.«arxiv-2504.20576».isSWWithRemainder_of_isRescaledKGWSystem`
- `Papers.«arxiv-2504.20576».IsSWSystem`, `Papers.«arxiv-2504.20576».sw_charge_rate_eq_zero`,
  `Papers.«arxiv-2504.20576».sw_l2NormSq_conserved`, `Papers.«arxiv-2504.20576».IsSPSystem`,
  `Papers.«arxiv-2504.20576».IsIonescuPausaderSystem`
- `Papers.«arxiv-2504.20576».planckMass`, `Papers.«arxiv-2504.20576».kgwLengthScale`,
  `Papers.«arxiv-2504.20576».kgwMuParam`, `Papers.«arxiv-2504.20576».IsPhysicalKGWSystem`,
  `Papers.«arxiv-2504.20576».isPhysicalKGWSystem_physRescaled_iff`,
  `Papers.«arxiv-2504.20576».integral_physRescaledU_sq_eq_N_iff`
- `Papers.«arxiv-2504.20576».IsOrthonormalSchwartzFamily`,
  `Papers.«arxiv-2504.20576».modeExpansion`, `Papers.«arxiv-2504.20576».kgwH0_modeExpansion`,
  `Papers.«arxiv-2504.20576».hermiteSchwartz3`, `Papers.«arxiv-2504.20576».hermiteGroundState3`,
  `Papers.«arxiv-2504.20576».tsum_hermite_parseval_kgwH0`
- `Papers.«arxiv-2504.20576».normalizedBump3`,
  `Papers.«arxiv-2504.20576».newtonianPotential_normalizedBump3_sq_spec`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`): Section 1
(lines 115--236), Section 2 (lines 273--288), Subsection 3.3 (lines 617--642), and Appendix A
(lines 1015--1056).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian Topology

private theorem integral_complex_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) : (∫ x, ((f x : ℝ) : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private theorem hasDerivAt_const_mul_comp {f : ℝ → ℝ} (c a : ℝ)
    (hf : ∀ t, DifferentiableAt ℝ f t) (s : ℝ) :
    HasDerivAt (fun r ↦ c * f (a * r)) (c * a * deriv f (a * s)) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ a * r) a s := by simpa using (hasDerivAt_id' s).const_mul a
  simpa [mul_assoc, mul_comm a] using ((hf (a * s)).hasDerivAt.comp s hlin).const_mul c

private theorem deriv2_const_mul_comp {f : ℝ → ℝ} (c a : ℝ)
    (hf1 : ∀ t, DifferentiableAt ℝ f t) (hf2 : ∀ t, DifferentiableAt ℝ (deriv f) t) (s : ℝ) :
    DifferentiableAt ℝ (fun r ↦ c * f (a * r)) s ∧
      DifferentiableAt ℝ (fun r ↦ deriv (fun q ↦ c * f (a * q)) r) s ∧
      deriv (fun r ↦ deriv (fun q ↦ c * f (a * q)) r) s =
        c * a ^ 2 * deriv (deriv f) (a * s) := by
  have hd1 := hasDerivAt_const_mul_comp c a hf1
  have hfun : (fun r ↦ deriv (fun q ↦ c * f (a * q)) r) = fun r ↦ (c * a) * deriv f (a * r) :=
    funext fun r ↦ (hd1 r).deriv
  have hd2 : HasDerivAt (fun r ↦ deriv (fun q ↦ c * f (a * q)) r)
      (c * a ^ 2 * deriv (deriv f) (a * s)) s := by
    rw [hfun]; simpa [sq, mul_assoc] using hasDerivAt_const_mul_comp (c * a) a hf2 s
  exact ⟨(hd1 s).differentiableAt, hd2.differentiableAt, hd2.deriv⟩

/-! ### Section 1: PDE Models and Rescaling Chain -/

section EnvelopeAlgebra
variable {E : Type*}

private theorem inv_sqrt_two_mul_self_complex :
    (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]; push_cast; rfl

/-- Pointwise oscillatory complex Klein--Gordon envelope
`Ψ(τ, x) = ((u(x) + i p_u(x)) / √2) e^{i τ}` on spatial fields. -/
def kgwEnvelopePsiFun (u p_u : E → ℝ) (τ : ℝ) (x : E) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * (τ : ℂ)) * ((u x : ℂ) + Complex.I * (p_u x : ℂ))

theorem kgwEnvelopePsiFun_def (u p_u : E → ℝ) (τ : ℝ) (x : E) :
    kgwEnvelopePsiFun u p_u τ x =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ)) * ((u x : ℂ) + Complex.I * (p_u x : ℂ)) := by rfl

/-- Pointwise complex conjugate formula `Ψ*(τ, x) = ((u(x) - i p_u(x)) / √2) e^{-i τ}`. -/
theorem star_kgwEnvelopePsiFun (u p_u : E → ℝ) (τ : ℝ) (x : E) :
    star (kgwEnvelopePsiFun u p_u τ x) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (τ : ℂ)) * ((u x : ℂ) - Complex.I * (p_u x : ℂ)) := by
  simp only [kgwEnvelopePsiFun, star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_conj, map_mul]; ring_nf

/-- Pointwise inversion formula `u(x) = (e^{-i τ} Ψ(τ, x) + e^{i τ} Ψ*(τ, x)) / √2`. -/
theorem ofReal_eq_kgwEnvelopePsiFun (u p_u : E → ℝ) (τ : ℝ) (x : E) :
    (u x : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (τ : ℂ)) * kgwEnvelopePsiFun u p_u τ x +
        Complex.exp (Complex.I * (τ : ℂ)) * star (kgwEnvelopePsiFun u p_u τ x)) := by
  have hexp1 : Complex.exp (-Complex.I * (τ : ℂ)) * Complex.exp (Complex.I * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [star_kgwEnvelopePsiFun, kgwEnvelopePsiFun_def]
  linear_combination (-2 * (u x : ℂ)) * inv_sqrt_two_mul_self_complex -
    ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (2 * (u x : ℂ)) * hexp1

/-- Pointwise oscillator energy density `‖Ψ(τ, x)‖² = (p_u(x)² + u(x)²) / 2` on spatial fields. -/
theorem norm_sq_kgwEnvelopePsiFun (u p_u : E → ℝ) (τ : ℝ) (x : E) :
    ‖kgwEnvelopePsiFun u p_u τ x‖ ^ 2 = ((p_u x) ^ 2 + (u x) ^ 2) / 2 := by
  rw [kgwEnvelopePsiFun_def, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity),
    show Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I from mul_comm _ _,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add, div_pow, one_pow, Real.sq_sqrt zero_le_two]; ring

section EnvelopeSchwartz
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oscillatory complex Klein--Gordon envelope `Ψ(τ) = ((u + i p_u) / √2) e^{i τ}` on Schwartz
fields. -/
def kgwEnvelopePsi (u p_u : 𝓢(E, ℝ)) (τ : ℝ) : 𝓢(E, ℂ) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    Complex.exp (Complex.I * (τ : ℂ)) • (ofRealSchwartz u + Complex.I • ofRealSchwartz p_u)

@[simp, grind =]
theorem kgwEnvelopePsi_coe_eq (u p_u : 𝓢(E, ℝ)) (τ : ℝ) (x : E) :
    kgwEnvelopePsi u p_u τ x = kgwEnvelopePsiFun u p_u τ x := by
  simp only [kgwEnvelopePsi, kgwEnvelopePsiFun, smul_apply, add_apply, ofRealSchwartz_apply,
    smul_eq_mul]; ring

theorem kgwEnvelopePsi_apply (u p_u : 𝓢(E, ℝ)) (τ : ℝ) (x : E) :
    kgwEnvelopePsi u p_u τ x = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (τ : ℂ)) * ((u x : ℂ) + Complex.I * (p_u x : ℂ)) :=
  kgwEnvelopePsi_coe_eq u p_u τ x

/-- Complex conjugate formula `Ψ*(τ) = ((u - i p_u) / √2) e^{-i τ}` on Schwartz fields. -/
theorem conjSchwartz_kgwEnvelopePsi (u p_u : 𝓢(E, ℝ)) (τ : ℝ) :
    conjSchwartz (kgwEnvelopePsi u p_u τ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Complex.exp (-Complex.I * (τ : ℂ)) • (ofRealSchwartz u - Complex.I • ofRealSchwartz p_u) := by
  ext x
  simp only [conjSchwartz_apply, kgwEnvelopePsi_coe_eq, star_kgwEnvelopePsiFun, smul_apply,
    sub_apply, ofRealSchwartz_apply, smul_eq_mul]; ring

/-- Inversion formula `u = (e^{-i τ} Ψ + e^{i τ} Ψ*) / √2` on Schwartz fields. -/
theorem ofRealSchwartz_eq_kgwEnvelopePsi (u p_u : 𝓢(E, ℝ)) (τ : ℝ) :
    ofRealSchwartz u = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (Complex.exp (-Complex.I * (τ : ℂ)) • kgwEnvelopePsi u p_u τ +
        Complex.exp (Complex.I * (τ : ℂ)) • conjSchwartz (kgwEnvelopePsi u p_u τ)) := by
  ext x; simpa only [ofRealSchwartz_apply, smul_apply, add_apply, conjSchwartz_apply,
    kgwEnvelopePsi_coe_eq, smul_eq_mul] using ofReal_eq_kgwEnvelopePsiFun u p_u τ x

/-- Pointwise oscillator energy density `‖Ψ(τ, x)‖² = (p_u(x)² + u(x)²) / 2` on Schwartz fields. -/
theorem norm_sq_kgwEnvelopePsi_apply (u p_u : 𝓢(E, ℝ)) (τ : ℝ) (x : E) :
    ‖kgwEnvelopePsi u p_u τ x‖ ^ 2 = ((p_u x) ^ 2 + (u x) ^ 2) / 2 := by
  rw [kgwEnvelopePsi_coe_eq, norm_sq_kgwEnvelopePsiFun]

end EnvelopeSchwartz

/-- `L²` norm / unperturbed oscillator energy identity on Schwartz fields. -/
theorem integral_norm_sq_kgwEnvelopePsi [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u p_u : 𝓢(E, ℝ)) (τ : ℝ) :
    ∫ x, ‖kgwEnvelopePsi u p_u τ x‖ ^ 2 = ∫ x, ((p_u x) ^ 2 + (u x) ^ 2) / 2 := by
  simp_rw [norm_sq_kgwEnvelopePsi_apply]

end EnvelopeAlgebra

section PdeModels
variable {E : Type*} [NormedAddCommGroup E]

private theorem contDiff_kgwEnvelopePsiFun [NormedSpace ℝ E] {u₀ p₀ : E → ℝ}
    (hu₀ : ContDiff ℝ 2 u₀) (hp₀ : ContDiff ℝ 2 p₀) (τ : ℝ) :
    ContDiff ℝ 2 (kgwEnvelopePsiFun u₀ p₀ τ) := by
  change ContDiff ℝ 2 (fun x ↦
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (τ : ℂ))) *
      (Complex.ofRealCLM (u₀ x) + Complex.I * Complex.ofRealCLM (p₀ x)))
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp hu₀).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hp₀)))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem laplacian_ofReal_comp {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    Δ (fun y ↦ (f y : ℂ)) x = (Δ f x : ℂ) :=
  hf.contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)

/-- Pointwise complex conjugation commutes with the Euclidean Laplacian on spatial fields. -/
theorem laplacian_star_comp (f : E → ℂ) (x : E) : Δ (star ∘ f) x = star (Δ f x) := by
  have h : (star ∘ f : E → ℂ) = Complex.conjCLE ∘ f := funext fun _ ↦ by simp
  rw [h]
  simpa using congrFun (InnerProductSpace.laplacian_CLE_comp_left (l := Complex.conjCLE) (f := f)) x

/-- Dimensionless d'Alembertian `□f(t, x) = Δ(f(t))(x) - ∂_t² f(t, x)` on spatial fields. -/
def dAlembertian (f : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  Δ (f t) x - deriv (fun s ↦ deriv (fun r ↦ f r x) s) t

theorem dAlembertian_def (f : ℝ → E → ℝ) (t : ℝ) (x : E) :
    dAlembertian f t x = Δ (f t) x - deriv (fun s ↦ deriv (fun r ↦ f r x) s) t := by rfl

/-- Dimensionless Klein--Gordon--Wave (KGW) PDE system `□u = μ² u + 2 ϕ u`, `□ϕ = u²` on smooth
spatial fields. -/
def IsKGWSystem (μ : ℝ) (u ϕ : ℝ → E → ℝ) : Prop :=
  (∀ t, ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (ϕ t)) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r x) s) t) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ ϕ s x) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) t) ∧
    (∀ t x, dAlembertian u t x = μ ^ 2 * u t x + 2 * ϕ t x * u t x) ∧
    (∀ t x, dAlembertian ϕ t x = (u t x) ^ 2)

theorem isKGWSystem_def (μ : ℝ) (u ϕ : ℝ → E → ℝ) :
    IsKGWSystem μ u ϕ ↔ (∀ t, ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (ϕ t)) ∧
      (∀ t x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r x) s) t) ∧
      (∀ t x, DifferentiableAt ℝ (fun s ↦ ϕ s x) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) t) ∧
      (∀ t x, dAlembertian u t x = μ ^ 2 * u t x + 2 * ϕ t x * u t x) ∧
      (∀ t x, dAlembertian ϕ t x = (u t x) ^ 2) := by rfl

/-- Stationary KGW / stationary SP system `-Δu₀ + 2 ϕ₀ u₀ = -μ² u₀`, `Δϕ₀ = u₀²` on smooth
spatial fields. -/
def IsStationarySPSystem (μ : ℝ) (u₀ ϕ₀ : E → ℝ) : Prop :=
  (ContDiff ℝ 2 u₀ ∧ ContDiff ℝ 2 ϕ₀) ∧
    (∀ x, -Δ u₀ x + 2 * ϕ₀ x * u₀ x = -μ ^ 2 * u₀ x) ∧ (∀ x, Δ ϕ₀ x = (u₀ x) ^ 2)

theorem isStationarySPSystem_def (μ : ℝ) (u₀ ϕ₀ : E → ℝ) :
    IsStationarySPSystem μ u₀ ϕ₀ ↔ (ContDiff ℝ 2 u₀ ∧ ContDiff ℝ 2 ϕ₀) ∧
      (∀ x, -Δ u₀ x + 2 * ϕ₀ x * u₀ x = -μ ^ 2 * u₀ x) ∧ (∀ x, Δ ϕ₀ x = (u₀ x) ^ 2) := by rfl

/-- Time-independent solutions of `IsKGWSystem μ` coincide with `IsStationarySPSystem μ`. -/
theorem isKGWSystem_const_iff_isStationarySPSystem (μ : ℝ) (u₀ ϕ₀ : E → ℝ) :
    IsKGWSystem μ (fun _ ↦ u₀) (fun _ ↦ ϕ₀) ↔ IsStationarySPSystem μ u₀ ϕ₀ := by
  simp only [isKGWSystem_def, isStationarySPSystem_def, dAlembertian_def, forall_const,
    differentiableAt_const, deriv_const, sub_zero, and_self, true_and]
  exact ⟨fun ⟨hcd, hu, hϕ⟩ ↦ ⟨hcd, fun x ↦ by linarith [hu x], hϕ⟩,
    fun ⟨hcd, hu, hϕ⟩ ↦ ⟨hcd, fun x ↦ by linarith [hu x], hϕ⟩⟩

/-- Fast-time rescaled KGW system `∂_τ² u + u = ε (Δu - 2 ϕ u)`, `∂_τ² ϕ = ε (Δϕ - u²)` on smooth
spatial fields. -/
def IsRescaledKGWSystem (ε : ℝ) (u ϕ : ℝ → E → ℝ) : Prop :=
  (∀ τ, ContDiff ℝ 2 (u τ) ∧ ContDiff ℝ 2 (ϕ τ)) ∧
    (∀ τ x, DifferentiableAt ℝ (fun s ↦ u s x) τ ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r x) s) τ) ∧
    (∀ τ x, DifferentiableAt ℝ (fun s ↦ ϕ s x) τ ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) τ) ∧
    (∀ τ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) τ + u τ x =
      ε * (Δ (u τ) x - 2 * ϕ τ x * u τ x)) ∧
    (∀ τ x, deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) τ = ε * (Δ (ϕ τ) x - (u τ x) ^ 2))

theorem isRescaledKGWSystem_def (ε : ℝ) (u ϕ : ℝ → E → ℝ) :
    IsRescaledKGWSystem ε u ϕ ↔ (∀ τ, ContDiff ℝ 2 (u τ) ∧ ContDiff ℝ 2 (ϕ τ)) ∧
      (∀ τ x, DifferentiableAt ℝ (fun s ↦ u s x) τ ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r x) s) τ) ∧
      (∀ τ x, DifferentiableAt ℝ (fun s ↦ ϕ s x) τ ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) τ) ∧
      (∀ τ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) τ + u τ x =
        ε * (Δ (u τ) x - 2 * ϕ τ x * u τ x)) ∧
      (∀ τ x, deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) τ = ε * (Δ (ϕ τ) x - (u τ x) ^ 2)) := by rfl

/-- Exact equivalence between `IsKGWSystem μ` and `IsRescaledKGWSystem (1 / μ²)` under `τ = μ t`
for `μ > 0`. -/
theorem isKGWSystem_iff_isRescaledKGWSystem {μ : ℝ} (hμ : 0 < μ) (u ϕ : ℝ → E → ℝ) :
    IsKGWSystem μ u ϕ ↔
      IsRescaledKGWSystem (1 / μ ^ 2) (fun τ ↦ u (τ / μ)) (fun τ ↦ ϕ (τ / μ)) := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hdiv : ∀ (g : ℝ → E → ℝ) (x : E), (fun r ↦ g (r / μ) x) = fun r ↦ 1 * g (μ⁻¹ * r) x :=
    fun _ _ ↦ funext fun r ↦ by rw [one_mul, div_eq_inv_mul]
  constructor
  · rintro ⟨hcd, hu, hϕ, hequ, heqϕ⟩
    have hdu := fun τ x ↦ by
      simpa only [← hdiv u x, one_mul, ← div_eq_inv_mul] using
        deriv2_const_mul_comp 1 μ⁻¹ (fun t ↦ (hu t x).1) (fun t ↦ (hu t x).2) τ
    have hdϕ := fun τ x ↦ by
      simpa only [← hdiv ϕ x, one_mul, ← div_eq_inv_mul] using
        deriv2_const_mul_comp 1 μ⁻¹ (fun t ↦ (hϕ t x).1) (fun t ↦ (hϕ t x).2) τ
    refine ⟨fun τ ↦ hcd (τ / μ), fun τ x ↦ ⟨(hdu τ x).1, (hdu τ x).2.1⟩,
      fun τ x ↦ ⟨(hdϕ τ x).1, (hdϕ τ x).2.1⟩, fun τ x ↦ ?_, fun τ x ↦ ?_⟩
    · rw [(hdu τ x).2.2]; have h1 := hequ (τ / μ) x; rw [dAlembertian_def] at h1
      rw [show deriv (fun s ↦ deriv (fun r ↦ u r x) s) (τ / μ) =
        Δ (u (τ / μ)) x - μ ^ 2 * u (τ / μ) x - 2 * ϕ (τ / μ) x * u (τ / μ) x by linarith]
      field_simp [hμ0]; ring
    · rw [(hdϕ τ x).2.2]; have h1 := heqϕ (τ / μ) x; rw [dAlembertian_def] at h1
      rw [show deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) (τ / μ) =
        Δ (ϕ (τ / μ)) x - (u (τ / μ) x) ^ 2 by linarith]; field_simp [hμ0]
  · rintro ⟨hcd, hu, hϕ, hequ, heqϕ⟩
    have hmul : ∀ (g : ℝ → E → ℝ) (x : E), (fun r ↦ g (μ * r / μ) x) = fun r ↦ g r x :=
      fun _ _ ↦ funext fun r ↦ by rw [mul_div_cancel_left₀ r hμ0]
    have hdu := fun t x ↦ by
      simpa only [one_mul, hmul u x] using
        deriv2_const_mul_comp 1 μ (fun τ ↦ (hu τ x).1) (fun τ ↦ (hu τ x).2) t
    have hdϕ := fun t x ↦ by
      simpa only [one_mul, hmul ϕ x] using
        deriv2_const_mul_comp 1 μ (fun τ ↦ (hϕ τ x).1) (fun τ ↦ (hϕ τ x).2) t
    refine ⟨fun t ↦ by simpa only [mul_div_cancel_left₀ t hμ0] using hcd (μ * t),
      fun t x ↦ ⟨(hdu t x).1, (hdu t x).2.1⟩, fun t x ↦ ⟨(hdϕ t x).1, (hdϕ t x).2.1⟩,
      fun t x ↦ ?_, fun t x ↦ ?_⟩
    · rw [dAlembertian_def, (hdu t x).2.2]
      have h1 := hequ (μ * t) x; dsimp only at h1; rw [mul_div_cancel_left₀ t hμ0] at h1
      rw [show deriv (fun s ↦ deriv (fun r ↦ u (r / μ) x) s) (μ * t) =
        (1 / μ ^ 2) * (Δ (u t) x - 2 * ϕ t x * u t x) - u t x by linarith]; field_simp [hμ0]; ring
    · rw [dAlembertian_def, (hdϕ t x).2.2]
      have h1 := heqϕ (μ * t) x; dsimp only at h1; rw [mul_div_cancel_left₀ t hμ0] at h1
      rw [h1]; field_simp [hμ0]; ring

section RealHamiltonEq
variable [MeasurableSpace E] [BorelSpace E]

/-- First-order canonical Hamilton equations on `RealFieldPhaseSpace E` for `kgwRealHam ε`. -/
def IsRealKGWHamiltonEq (ε : ℝ) (r : ℝ → RealFieldPhaseSpace E) : Prop :=
  (∀ τ x, DifferentiableAt ℝ (fun s ↦ (r s).1 x) τ ∧
      DifferentiableAt ℝ (fun s ↦ (r s).2.1 x) τ ∧
      DifferentiableAt ℝ (fun s ↦ (r s).2.2.1 x) τ ∧
      DifferentiableAt ℝ (fun s ↦ (r s).2.2.2 x) τ) ∧
    (∀ τ x, ((deriv (fun s ↦ (r s).1 x) τ : ℝ) : ℂ) =
      (realVarGradAt (kgwRealHam ε) (r τ)).dPU x) ∧
    (∀ τ x, ((deriv (fun s ↦ (r s).2.1 x) τ : ℝ) : ℂ) =
      -(realVarGradAt (kgwRealHam ε) (r τ)).dU x) ∧
    (∀ τ x, ((deriv (fun s ↦ (r s).2.2.1 x) τ : ℝ) : ℂ) =
      (realVarGradAt (kgwRealHam ε) (r τ)).dPPhi x) ∧
    (∀ τ x, ((deriv (fun s ↦ (r s).2.2.2 x) τ : ℝ) : ℂ) =
      -(realVarGradAt (kgwRealHam ε) (r τ)).dPhi x)

/-- Equivalence between `IsRealKGWHamiltonEq ε` and `IsRescaledKGWSystem ε` with `p_u = ∂_τ u` and
`p_ϕ = ∂_τ ϕ`. -/
theorem isRealKGWHamiltonEq_iff_isRescaledKGWSystem (ε : ℝ) (r : ℝ → RealFieldPhaseSpace E) :
    IsRealKGWHamiltonEq ε r ↔
      IsRescaledKGWSystem ε (fun τ x ↦ (r τ).1 x) (fun τ x ↦ (r τ).2.2.1 x) ∧
        (∀ τ x, (r τ).2.1 x = deriv (fun s ↦ (r s).1 x) τ) ∧
        (∀ τ x, (r τ).2.2.2 x = deriv (fun s ↦ (r s).2.2.1 x) τ) := by
  have hgrad : ∀ τ, realVarGradAt (kgwRealHam ε) (r τ) =
      ⟨ofRealSchwartz (r τ).1 - (ε : ℂ) • Δ (ofRealSchwartz (r τ).1) +
          (2 * ε : ℂ) • schwartzMul (ofRealSchwartz (r τ).2.2.1) (ofRealSchwartz (r τ).1),
       ofRealSchwartz (r τ).2.1,
       -(ε : ℂ) • Δ (ofRealSchwartz (r τ).2.2.1) +
          (ε : ℂ) • schwartzMul (ofRealSchwartz (r τ).1) (ofRealSchwartz (r τ).1),
       ofRealSchwartz (r τ).2.2.2⟩ :=
    fun τ ↦ (hasRealVarGradAt_kgwRealHam ε (r τ)).realVarGradAt_eq
  constructor
  · rintro ⟨hdiff, hdU, hdPU, hdPhi, hdPPhi⟩
    have hpu : ∀ τ x, (r τ).2.1 x = deriv (fun s ↦ (r s).1 x) τ := fun τ x ↦
      Complex.ofReal_injective (by simpa [hgrad τ] using (hdU τ x).symm)
    have hpϕ : ∀ τ x, (r τ).2.2.2 x = deriv (fun s ↦ (r s).2.2.1 x) τ := fun τ x ↦
      Complex.ofReal_injective (by simpa [hgrad τ] using (hdPhi τ x).symm)
    have hpu_f : ∀ x, (fun s ↦ (r s).2.1 x) = fun s ↦ deriv (fun q ↦ (r q).1 x) s :=
      fun x ↦ funext fun s ↦ hpu s x
    have hpϕ_f : ∀ x, (fun s ↦ (r s).2.2.2 x) = fun s ↦ deriv (fun q ↦ (r q).2.2.1 x) s :=
      fun x ↦ funext fun s ↦ hpϕ s x
    refine ⟨⟨fun τ ↦ ⟨((r τ).1.smooth ⊤).of_le (by simp), ((r τ).2.2.1.smooth ⊤).of_le (by simp)⟩,
      fun τ x ↦ ⟨(hdiff τ x).1, hpu_f x ▸ (hdiff τ x).2.1⟩,
      fun τ x ↦ ⟨(hdiff τ x).2.2.1, hpϕ_f x ▸ (hdiff τ x).2.2.2⟩,
      fun τ x ↦ ?_, fun τ x ↦ ?_⟩, hpu, hpϕ⟩
    · rw [← hpu_f x]; have hC := hdPU τ x
      simp only [hgrad τ, ← ofRealSchwartz_laplacian, add_apply, sub_apply, smul_apply,
        schwartzMul_apply, ofRealSchwartz_apply, smul_eq_mul] at hC
      have hC' : ((deriv (fun s ↦ (r s).2.1 x) τ : ℝ) : ℂ) =
          ((-((r τ).1 x - ε * Δ ((r τ).1 : E → ℝ) x +
            2 * ε * ((r τ).2.2.1 x * (r τ).1 x)) : ℝ) : ℂ) := by
        rw [← SchwartzMap.laplacian_apply]; push_cast; linear_combination hC
      linarith [Complex.ofReal_injective hC']
    · rw [← hpϕ_f x]; have hC := hdPPhi τ x
      simp only [hgrad τ, ← ofRealSchwartz_laplacian, add_apply, smul_apply,
        schwartzMul_apply, ofRealSchwartz_apply, smul_eq_mul] at hC
      have hC' : ((deriv (fun s ↦ (r s).2.2.2 x) τ : ℝ) : ℂ) =
          ((ε * (Δ ((r τ).2.2.1 : E → ℝ) x - ((r τ).1 x) ^ 2) : ℝ) : ℂ) := by
        rw [← SchwartzMap.laplacian_apply]; push_cast; linear_combination hC
      exact Complex.ofReal_injective hC'
  · rintro ⟨⟨_, hu, hϕ, hequ, heqϕ⟩, hpu, hpϕ⟩
    have hpu_f : ∀ x, (fun s ↦ (r s).2.1 x) = fun s ↦ deriv (fun q ↦ (r q).1 x) s :=
      fun x ↦ funext fun s ↦ hpu s x
    have hpϕ_f : ∀ x, (fun s ↦ (r s).2.2.2 x) = fun s ↦ deriv (fun q ↦ (r q).2.2.1 x) s :=
      fun x ↦ funext fun s ↦ hpϕ s x
    refine ⟨fun τ x ↦ ⟨(hu τ x).1, hpu_f x ▸ (hu τ x).2, (hϕ τ x).1, hpϕ_f x ▸ (hϕ τ x).2⟩,
      fun τ x ↦ by simp [hgrad τ, hpu τ x], fun τ x ↦ ?_,
      fun τ x ↦ by simp [hgrad τ, hpϕ τ x], fun τ x ↦ ?_⟩
    · rw [hpu_f x]
      simp only [hgrad τ, ← ofRealSchwartz_laplacian, add_apply, sub_apply, smul_apply,
        schwartzMul_apply, ofRealSchwartz_apply, smul_eq_mul, SchwartzMap.laplacian_apply]
      rw [show deriv (fun s ↦ deriv (fun q ↦ (r q).1 x) s) τ =
        -((r τ).1 x - ε * Δ ((r τ).1 : E → ℝ) x + 2 * ε * ((r τ).2.2.1 x * (r τ).1 x)) by
          linarith [hequ τ x]]; push_cast; ring
    · rw [hpϕ_f x, heqϕ τ x]
      simp only [hgrad τ, ← ofRealSchwartz_laplacian, add_apply, smul_apply,
        schwartzMul_apply, ofRealSchwartz_apply, smul_eq_mul, SchwartzMap.laplacian_apply]
      push_cast; ring

end RealHamiltonEq

/-- Slow-time oscillatory Schrödinger--Wave-with-remainder system on smooth spatial fields. -/
def IsSWWithRemainder (μ : ℝ) (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ) : Prop :=
  (∀ T, ContDiff ℝ 2 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T)) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T) ∧
    (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T = -(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x +
      Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) *
        (-(1 / 2 : ℂ) * Δ (star ∘ Ψ T) x + (ϕ T x : ℂ) * star (Ψ T x))) ∧
    (∀ T x, ((1 / μ ^ 2 : ℝ) : ℂ) * ((deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T : ℝ) : ℂ) =
      (Δ (ϕ T) x : ℂ) - ((‖Ψ T x‖ ^ 2 : ℝ) : ℂ) -
        (1 / 2 : ℂ) * (Ψ T x) ^ 2 * Complex.exp (-Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) -
        (1 / 2 : ℂ) * (star (Ψ T x)) ^ 2 * Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)))

theorem isSWWithRemainder_def (μ : ℝ) (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ) :
    IsSWWithRemainder μ Ψ ϕ ↔ (∀ T, ContDiff ℝ 2 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T)) ∧
      (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
      (∀ T x, DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T) ∧
      (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T = -(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x +
        Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) *
          (-(1 / 2 : ℂ) * Δ (star ∘ Ψ T) x + (ϕ T x : ℂ) * star (Ψ T x))) ∧
      (∀ T x, ((1 / μ ^ 2 : ℝ) : ℂ) * ((deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T : ℝ) : ℂ) =
        (Δ (ϕ T) x : ℂ) - ((‖Ψ T x‖ ^ 2 : ℝ) : ℂ) -
          (1 / 2 : ℂ) * (Ψ T x) ^ 2 * Complex.exp (-Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) -
          (1 / 2 : ℂ) * (star (Ψ T x)) ^ 2 *
            Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ))) := by rfl

/-- Exact reduction from `IsRescaledKGWSystem (1 / μ²)` to `IsSWWithRemainder μ` under
`T = τ / μ²` on smooth spatial fields. -/
theorem isSWWithRemainder_of_isRescaledKGWSystem {μ : ℝ} (hμ : 0 < μ)
    {u ϕ p_u : ℝ → E → ℝ} (hsys : IsRescaledKGWSystem (1 / μ ^ 2) u ϕ)
    (hp_cd : ∀ τ, ContDiff ℝ 2 (p_u τ)) (hpu : ∀ τ x, HasDerivAt (fun s ↦ u s x) (p_u τ x) τ) :
    IsSWWithRemainder μ
      (fun T ↦ kgwEnvelopePsiFun (u (μ ^ 2 * T)) (p_u (μ ^ 2 * T)) (μ ^ 2 * T))
      (fun T ↦ ϕ (μ ^ 2 * T)) := by
  rcases hsys with ⟨hcd, hu, hϕ, hequ, heqϕ⟩
  have hμ0 : μ ≠ 0 := hμ.ne'; have hc2 := inv_sqrt_two_mul_self_complex
  have hp_eq : ∀ x, (fun s ↦ p_u s x) = fun s ↦ deriv (fun r ↦ u r x) s :=
    fun x ↦ funext fun s ↦ (hpu s x).deriv.symm
  have hdΨ_tau : ∀ (τ : ℝ) (x : E), HasDerivAt (fun s ↦ kgwEnvelopePsiFun (u s) (p_u s) s x)
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) * Complex.I *
        ((1 / μ ^ 2 : ℝ) : ℂ) * ((Δ (u τ) x - 2 * ϕ τ x * u τ x : ℝ) : ℂ)) τ := fun τ x ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * (τ : ℂ)) * Complex.I) τ :=
      (Complex.hasDerivAt_exp _).comp τ
        (by simpa using ((hasDerivAt_id' τ).ofReal_comp).const_mul Complex.I)
    have hpu_d : HasDerivAt (fun s ↦ p_u s x)
        (deriv (fun s ↦ deriv (fun r ↦ u r x) s) τ) τ := hp_eq x ▸ (hu τ x).2.hasDerivAt
    have hprod := (hexp.mul ((hpu τ x).ofReal_comp.add
      (hpu_d.ofReal_comp.const_mul Complex.I))).const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [kgwEnvelopePsiFun_def, Pi.mul_apply, Pi.add_apply]; ring)
    have heq_u : ((deriv (fun s ↦ deriv (fun r ↦ u r x) s) τ : ℝ) : ℂ) + (u τ x : ℂ) =
        ((1 / μ ^ 2 : ℝ) : ℂ) * ((Δ (u τ) x - 2 * ϕ τ x * u τ x : ℝ) : ℂ) := by
      exact_mod_cast hequ τ x
    simp only [Pi.add_apply]; linear_combination
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) *
        ((p_u τ x : ℂ) * Complex.I_mul_I + Complex.I * heq_u)
  have hdΨ_T : ∀ (T : ℝ) (x : E), HasDerivAt
      (fun s ↦ kgwEnvelopePsiFun (u (μ ^ 2 * s)) (p_u (μ ^ 2 * s)) (μ ^ 2 * s) x)
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((μ ^ 2 * T : ℝ) : ℂ)) *
        Complex.I * ((Δ (u (μ ^ 2 * T)) x - 2 * ϕ (μ ^ 2 * T) x * u (μ ^ 2 * T) x : ℝ) : ℂ))
      T := fun T x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ μ ^ 2 * s) (μ ^ 2) T := by
      simpa using (hasDerivAt_id' T).const_mul (μ ^ 2)
    have hcancel : ((1 / μ ^ 2 : ℝ) : ℂ) * ((μ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel (pow_ne_zero 2 hμ0), Complex.ofReal_one]
    refine ((hdΨ_tau (μ ^ 2 * T) x).scomp T hlin).congr_deriv ?_
    simp only [Complex.real_smul]; linear_combination
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((μ ^ 2 * T : ℝ) : ℂ)) * Complex.I *
        ((Δ (u (μ ^ 2 * T)) x - 2 * ϕ (μ ^ 2 * T) x * u (μ ^ 2 * T) x : ℝ) : ℂ) * hcancel
  have hdϕ_T := fun T x ↦ by
    simpa only [one_mul] using
      deriv2_const_mul_comp 1 (μ ^ 2) (fun τ ↦ (hϕ τ x).1) (fun τ ↦ (hϕ τ x).2) T
  refine ⟨fun T ↦ ⟨contDiff_kgwEnvelopePsiFun (hcd (μ ^ 2 * T)).1 (hp_cd (μ ^ 2 * T)) _,
      (hcd (μ ^ 2 * T)).2⟩,
    fun T x ↦ (hdΨ_T T x).differentiableAt, fun T x ↦ ⟨(hdϕ_T T x).1, (hdϕ_T T x).2.1⟩,
    fun T x ↦ ?_, fun T x ↦ ?_⟩
  · rw [(hdΨ_T T x).deriv]
    set τ : ℝ := μ ^ 2 * T; set ΨT : E → ℂ := kgwEnvelopePsiFun (u τ) (p_u τ) τ
    set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ); set ePos : ℂ := Complex.exp (Complex.I * (τ : ℂ))
    set eNeg : ℂ := Complex.exp (-Complex.I * (τ : ℂ))
    have he1 : ePos * eNeg = 1 := by simp [ePos, eNeg, ← Complex.exp_add]
    have he2 : ePos * ePos = Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) := by
      simp only [ePos, ← Complex.exp_add, τ]; congr 1; push_cast; ring
    have hΨ_cd : ContDiff ℝ 2 ΨT := contDiff_kgwEnvelopePsiFun (hcd τ).1 (hp_cd τ) τ
    have hΨ_star_cd : ContDiff ℝ 2 (star ∘ ΨT) := by
      have h : (star ∘ ΨT : E → ℂ) = Complex.conjCLE ∘ ΨT := funext fun _ ↦ by simp
      rw [h]; exact Complex.conjCLE.contDiff.comp hΨ_cd
    have heNeg_cd : ContDiff ℝ 2 (eNeg • ΨT) := hΨ_cd.const_smul eNeg
    have hePos_cd : ContDiff ℝ 2 (ePos • (star ∘ ΨT)) := hΨ_star_cd.const_smul ePos
    have hsum_cd : ContDiff ℝ 2 (eNeg • ΨT + ePos • (star ∘ ΨT)) := heNeg_cd.add hePos_cd
    have hu_fn : (fun y ↦ (u τ y : ℂ)) = c • (eNeg • ΨT + ePos • (star ∘ ΨT)) :=
      funext fun y ↦ ofReal_eq_kgwEnvelopePsiFun (u τ) (p_u τ) τ y
    have hlap_u : (Δ (u τ) x : ℂ) = c * (eNeg * Δ ΨT x + ePos * Δ (star ∘ ΨT) x) := by
      rw [← laplacian_ofReal_comp (hcd τ).1 x, hu_fn,
        InnerProductSpace.laplacian_smul c hsum_cd.contDiffAt,
        heNeg_cd.contDiffAt.laplacian_add hePos_cd.contDiffAt,
        InnerProductSpace.laplacian_smul eNeg hΨ_cd.contDiffAt,
        InnerProductSpace.laplacian_smul ePos hΨ_star_cd.contDiffAt]; rfl
    have hu_val : (u τ x : ℂ) = c * (eNeg * ΨT x + ePos * star (ΨT x)) :=
      ofReal_eq_kgwEnvelopePsiFun (u τ) (p_u τ) τ x
    rw [show ((Δ (u τ) x - 2 * ϕ τ x * u τ x : ℝ) : ℂ) =
        (Δ (u τ) x : ℂ) - 2 * (ϕ τ x : ℂ) * (u τ x : ℂ) by push_cast; ring, hlap_u, hu_val]
    calc Complex.I * (c * ePos * Complex.I * (c * (eNeg * Δ ΨT x + ePos * Δ (star ∘ ΨT) x) -
          2 * (ϕ τ x : ℂ) * (c * (eNeg * ΨT x + ePos * star (ΨT x)))))
        = -(c * c) * ((ePos * eNeg) * Δ ΨT x + (ePos * ePos) * Δ (star ∘ ΨT) x) +
          2 * (c * c) * (ϕ τ x : ℂ) * ((ePos * eNeg) * ΨT x + (ePos * ePos) * star (ΨT x)) :=
          by linear_combination (c * ePos * (c * (eNeg * Δ ΨT x + ePos * Δ (star ∘ ΨT) x) -
              2 * (ϕ τ x : ℂ) * (c * (eNeg * ΨT x + ePos * star (ΨT x))))) * Complex.I_mul_I
      _ = _ := by rw [hc2, he1, he2]; ring
  · change ((1 / μ ^ 2 : ℝ) : ℂ) * ((deriv (fun s ↦ deriv (fun r ↦ ϕ (μ ^ 2 * r) x) s) T : ℝ) : ℂ)
      = _
    rw [(hdϕ_T T x).2.2, heqϕ (μ ^ 2 * T) x]
    set τ : ℝ := μ ^ 2 * T; set ΨT : E → ℂ := kgwEnvelopePsiFun (u τ) (p_u τ) τ
    set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ); set ePos : ℂ := Complex.exp (Complex.I * (τ : ℂ))
    set eNeg : ℂ := Complex.exp (-Complex.I * (τ : ℂ))
    have hlhs : ((1 / μ ^ 2 : ℝ) : ℂ) *
        ((((μ ^ 2) ^ 2 * ((1 / μ ^ 2) * (Δ (ϕ τ) x - (u τ x) ^ 2)) : ℝ)) : ℂ) =
        (Δ (ϕ τ) x : ℂ) - (u τ x : ℂ) ^ 2 := by
      exact_mod_cast (by field_simp [hμ0] :
        (1 / μ ^ 2) * ((μ ^ 2) ^ 2 * ((1 / μ ^ 2) * (Δ (ϕ τ) x - (u τ x) ^ 2))) =
          Δ (ϕ τ) x - (u τ x) ^ 2)
    have hu_val : (u τ x : ℂ) = c * (eNeg * ΨT x + ePos * star (ΨT x)) :=
      ofReal_eq_kgwEnvelopePsiFun (u τ) (p_u τ) τ x
    have he1 : eNeg * ePos = 1 := by simp [ePos, eNeg, ← Complex.exp_add]
    have hePos2 : ePos ^ 2 = Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) := by
      simp only [sq, ePos, ← Complex.exp_add, τ]; congr 1; push_cast; ring
    have heNeg2 : eNeg ^ 2 = Complex.exp (-Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) := by
      simp only [sq, eNeg, ← Complex.exp_add, τ]; congr 1; push_cast; ring
    have hnorm : ΨT x * star (ΨT x) = ((‖ΨT x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    rw [hlhs, hu_val]
    calc (Δ (ϕ τ) x : ℂ) - (c * (eNeg * ΨT x + ePos * star (ΨT x))) ^ 2
        = (Δ (ϕ τ) x : ℂ) - (c * c) * (eNeg ^ 2 * (ΨT x) ^ 2 +
            2 * (eNeg * ePos) * (ΨT x * star (ΨT x)) + ePos ^ 2 * (star (ΨT x)) ^ 2) := by ring
      _ = _ := by rw [hc2, he1, hePos2, heNeg2, hnorm]; ring

/-- Specialization of `isSWWithRemainder_of_isRescaledKGWSystem` to Schwartz-space field curves. -/
theorem isSWWithRemainder_of_isRescaledKGWSystem_schwartz {μ : ℝ} (hμ : 0 < μ)
    {u ϕ p_u : ℝ → 𝓢(E, ℝ)}
    (hsys : IsRescaledKGWSystem (1 / μ ^ 2) (fun τ x ↦ u τ x) (fun τ x ↦ ϕ τ x))
    (hpu : ∀ τ x, HasDerivAt (fun s ↦ u s x) (p_u τ x) τ) :
    IsSWWithRemainder μ
      (fun T x ↦ kgwEnvelopePsi (u (μ ^ 2 * T)) (p_u (μ ^ 2 * T)) (μ ^ 2 * T) x)
      (fun T x ↦ ϕ (μ ^ 2 * T) x) := by
  simpa only [kgwEnvelopePsi_coe_eq] using isSWWithRemainder_of_isRescaledKGWSystem hμ hsys
    (fun τ ↦ ((p_u τ).smooth ⊤).of_le (by simp)) hpu

end PdeModels

/-- Vanishing time average of `e^{i 2 μ² T}` over one rapid oscillation period `π / μ²`. -/
theorem intervalIntegral_exp_pos_two_mu_sq_eq_zero {μ : ℝ} (hμ : μ ≠ 0) :
    ∫ T in (0 : ℝ)..(Real.pi / μ ^ 2), Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) = 0 := by
  set α : ℂ := Complex.I * ((2 * μ ^ 2 : ℝ) : ℂ)
  have hα : α ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast mul_ne_zero two_ne_zero (pow_ne_zero 2 hμ))
  simp_rw [show ∀ T : ℝ, Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) =
      Complex.exp (α * (T : ℂ)) from fun T ↦ by simp only [α, Complex.ofReal_mul]; ring_nf]
  have hd : ∀ T ∈ Set.uIcc (0 : ℝ) (Real.pi / μ ^ 2),
      HasDerivAt (fun s : ℝ ↦ α⁻¹ * Complex.exp (α * (s : ℂ)))
        (Complex.exp (α * (T : ℂ))) T := fun T _ ↦ by
    refine (((Complex.hasDerivAt_exp _).comp T
      (by simpa using ((hasDerivAt_id' T).ofReal_comp).const_mul α)).const_mul α⁻¹).congr_deriv ?_
    rw [← mul_assoc, mul_comm α⁻¹, mul_assoc, inv_mul_cancel₀ hα, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
  have htop : α * ((Real.pi / μ ^ 2 : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I := by
    have hR : (2 * μ ^ 2) * (Real.pi / μ ^ 2) = 2 * Real.pi := by field_simp [hμ]
    calc α * ((Real.pi / μ ^ 2 : ℝ) : ℂ)
        = Complex.I * (((2 * μ ^ 2) * (Real.pi / μ ^ 2) : ℝ) : ℂ) := by
          simp only [α, Complex.ofReal_mul]; ring
      _ = (2 * Real.pi : ℂ) * Complex.I := by rw [hR]; push_cast; ring
  rw [htop, Complex.exp_two_pi_mul_I]; simp

/-- Vanishing time average of `e^{-i 2 μ² T}` over one rapid oscillation period `π / μ²`. -/
theorem intervalIntegral_exp_neg_two_mu_sq_eq_zero {μ : ℝ} (hμ : μ ≠ 0) :
    ∫ T in (0 : ℝ)..(Real.pi / μ ^ 2),
      Complex.exp (-Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) = 0 := by
  let f : ℝ → ℂ := fun T ↦ Complex.exp (Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ))
  have hf : IntervalIntegrable f volume 0 (Real.pi / μ ^ 2) :=
    (by fun_prop : Continuous f).intervalIntegrable _ _
  have hpt : ∀ T : ℝ, Complex.exp (-Complex.I * ((2 * μ ^ 2 * T : ℝ) : ℂ)) =
      Complex.conjCLE.toContinuousLinearMap (f T) := fun T ↦ by
    simp [f, ← Complex.exp_conj, map_ofNat]
  simp_rw [hpt]; rw [Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf,
    show (∫ T in (0 : ℝ)..(Real.pi / μ ^ 2), f T) = 0 from
      intervalIntegral_exp_pos_two_mu_sq_eq_zero hμ, map_zero]

section SWAndSP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Schrödinger--Wave (SW) PDE system `i ∂_T Ψ = -(1/2) ΔΨ + ϕ Ψ`, `ε ∂_T² ϕ = Δϕ - ‖Ψ‖²` on
smooth spatial fields. -/
def IsSWSystem (ε : ℝ) (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ) : Prop :=
  (∀ T, ContDiff ℝ 2 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T)) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T) ∧
    (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
      -(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) ∧
    (∀ T x, ε * deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T = Δ (ϕ T) x - ‖Ψ T x‖ ^ 2)

theorem isSWSystem_def (ε : ℝ) (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ) :
    IsSWSystem ε Ψ ϕ ↔ (∀ T, ContDiff ℝ 2 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T)) ∧
      (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
      (∀ T x, DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T) ∧
      (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
        -(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) ∧
      (∀ T x, ε * deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T = Δ (ϕ T) x - ‖Ψ T x‖ ^ 2) := by rfl

private theorem isSWSystem_gauge_forward (ε θ : ℝ) {Ψ : ℝ → E → ℂ} {ϕ : ℝ → E → ℝ}
    (h : IsSWSystem ε Ψ ϕ) :
    IsSWSystem ε (fun T ↦ Complex.exp (Complex.I * (θ : ℂ)) • Ψ T) ϕ := by
  rcases h with ⟨hcd, hΨ, hϕ, heqΨ, heqϕ⟩
  set uθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have huθ_norm : ‖uθ‖ = 1 := by simp only [uθ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  refine ⟨fun T ↦ ⟨(hcd T).1.const_smul uθ, (hcd T).2⟩,
    fun T x ↦ (hΨ T x).const_mul uθ, hϕ, fun T x ↦ ?_, fun T x ↦ ?_⟩
  · dsimp only
    have hd : deriv (fun s ↦ (uθ • Ψ s) x) T = uθ * deriv (fun s ↦ Ψ s x) T := by
      simpa only [Pi.smul_apply, smul_eq_mul] using deriv_const_mul uθ (hΨ T x)
    rw [hd, InnerProductSpace.laplacian_smul uθ (hcd T).1.contDiffAt, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]; linear_combination uθ * heqΨ T x
  · dsimp only; rw [Pi.smul_apply, smul_eq_mul, norm_mul, huθ_norm, one_mul]; exact heqϕ T x

/-- Global `U(1)` gauge invariance `Ψ ↦ e^{i θ} Ψ` of `IsSWSystem`. -/
theorem isSWSystem_gauge_iff (ε θ : ℝ) (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ) :
    IsSWSystem ε (fun T ↦ Complex.exp (Complex.I * (θ : ℂ)) • Ψ T) ϕ ↔ IsSWSystem ε Ψ ϕ := by
  refine ⟨fun h ↦ ?_, isSWSystem_gauge_forward ε θ⟩
  have hback := isSWSystem_gauge_forward ε (-θ) h
  rwa [show (fun T ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) •
      (Complex.exp (Complex.I * (θ : ℂ)) • Ψ T)) = Ψ by
    ext T x; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    rw [show Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]] at hback

private theorem sw_charge_integrand_eq (ψ : 𝓢(E, ℂ)) (ϕ : E → ℝ) :
    (fun x ↦ star (ψ x) * ((-Complex.I) * (-(1 / 2 : ℂ) * Δ ψ x + (ϕ x : ℂ) * ψ x)) +
      star ((-Complex.I) * (-(1 / 2 : ℂ) * Δ ψ x + (ϕ x : ℂ) * ψ x)) * ψ x) =
    fun x ↦ (Complex.I / 2) * (conjSchwartz ψ x * Δ ψ x - ψ x * Δ (conjSchwartz ψ) x) := by
  ext x; rw [← conjSchwartz_laplacian]
  simp only [conjSchwartz_apply, star_mul', star_add, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]; ring

section NoetherCharge
variable [MeasurableSpace E] [BorelSpace E]

private theorem integrable_mul_schwartz (f g : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ f x * g x) volume :=
  ((schwartzMul f g).integrable (μ := volume)).congr
    (Eventually.of_forall fun x ↦ schwartzMul_apply f g x)

private theorem integrable_star_mul_schwartz (f g : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ star (f x) * g x) volume :=
  ((schwartzMul (conjSchwartz f) g).integrable (μ := volume)).congr
    (Eventually.of_forall fun x ↦ by simp)

/-- Unconditional Green's identity for the Schrödinger--Wave `L²` charge rate against an arbitrary
real-valued potential `ϕ : E → ℝ`. -/
theorem sw_charge_rate_eq_zero (ψ : 𝓢(E, ℂ)) (ϕ : E → ℝ) :
    let ψ' : E → ℂ := fun x ↦ (-Complex.I) * (-(1 / 2 : ℂ) * Δ ψ x + (ϕ x : ℂ) * ψ x)
    ∫ x, (star (ψ x) * ψ' x + star (ψ' x) * ψ x) = 0 := by
  intro ψ'
  rw [sw_charge_integrand_eq ψ ϕ, integral_const_mul,
    integral_sub (integrable_mul_schwartz _ _) (integrable_mul_schwartz _ _),
    integral_mul_laplacian_eq_neg_integral_gradDot,
    integral_mul_laplacian_eq_neg_integral_gradDot, gradDot_comm ψ (conjSchwartz ψ), sub_self,
    mul_zero]

/-- Conservation of the Noether `L²` charge `∫ ‖Ψ(T, x)‖² dx` along Schwartz wavefunctions solving
`IsSWSystem` with any smooth real-valued gravitational potential `ϕ : ℝ → E → ℝ`. -/
theorem sw_l2NormSq_conserved {ε : ℝ} {Ψ : ℝ → 𝓢(E, ℂ)} {ϕ : ℝ → E → ℝ}
    (hsys : IsSWSystem ε (fun T x ↦ Ψ T x) ϕ)
    (hderiv : ∀ T, HasDerivAt (fun s ↦ ∫ x, ‖Ψ s x‖ ^ 2)
      (∫ x, 2 * (star (Ψ T x) * deriv (fun s ↦ Ψ s x) T).re) T)
    (T : ℝ) :
    ∫ x, ‖Ψ T x‖ ^ 2 = ∫ x, ‖Ψ 0 x‖ ^ 2 := by
  have hd0 : ∀ t, HasDerivAt (fun s ↦ ∫ x, ‖Ψ s x‖ ^ 2) 0 t := fun t ↦ by
    refine (hderiv t).congr_deriv ?_
    let ψ' : E → ℂ := fun x ↦ (-Complex.I) * (-(1 / 2 : ℂ) * Δ (Ψ t) x + (ϕ t x : ℂ) * Ψ t x)
    have hdt : ∀ x, deriv (fun s ↦ Ψ s x) t = ψ' x := fun x ↦ by
      rw [show deriv (fun s ↦ Ψ s x) t = (-Complex.I) * (Complex.I * deriv (fun s ↦ Ψ s x) t) by
        rw [← mul_assoc]; simp, hsys.2.2.2.1 t x, ← SchwartzMap.laplacian_apply]
    have hre : (fun x ↦ 2 * (star (Ψ t x) * deriv (fun s ↦ Ψ s x) t).re) =
        fun x ↦ Complex.reCLM (star (Ψ t x) * ψ' x + star (ψ' x) * Ψ t x) := by
      ext x; rw [hdt x, show star (ψ' x) * Ψ t x = star (star (Ψ t x) * ψ' x) by simp [mul_comm],
        Complex.reCLM_apply, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hint : Integrable (fun x ↦ star (Ψ t x) * ψ' x + star (ψ' x) * Ψ t x) volume := by
      rw [show (fun x ↦ star (Ψ t x) * ψ' x + star (ψ' x) * Ψ t x) = _ from
        sw_charge_integrand_eq (Ψ t) (ϕ t)]
      exact ((integrable_mul_schwartz _ _).sub (integrable_mul_schwartz _ _)).const_mul _
    rw [hre, Complex.reCLM.integral_comp_comm hint, sw_charge_rate_eq_zero (Ψ t) (ϕ t), map_zero]
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt) (fun t ↦ (hd0 t).deriv) T 0

/-- Automatic differentiation under the `L²` norm integral for any finite-mode Schwartz curve
`Ψ(t) = ∑ i ∈ s, c_i(t) • f_i`, proved via `hasVarGrad_kgwH`. -/
theorem hasDerivAt_integral_norm_sq_finsetSum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ → ℂ) (f : ι → 𝓢(E, ℂ)) {T : ℝ} (hc : ∀ i ∈ s, DifferentiableAt ℝ (c i) T) :
    let Ψ : ℝ → 𝓢(E, ℂ) := fun t ↦ ∑ i ∈ s, c i t • f i
    HasDerivAt (fun t ↦ ∫ x, ‖Ψ t x‖ ^ 2)
      (∫ x, 2 * (star (Ψ T x) * deriv (fun r ↦ Ψ r x) T).re) T := by
  classical
  intro Ψ
  let e : Fin (s.card * 2) ≃ s × Fin 2 :=
    finProdFinEquiv.symm.trans ((Finset.equivFin s).symm.prodCongr (Equiv.refl (Fin 2)))
  let δw : Fin (s.card * 2) → BirkhoffPhaseSpace E := fun k ↦
    if (e k).2 = 0 then (f (e k).1.1, 0, 0) else (Complex.I • f (e k).1.1, 0, 0)
  let γ : ℝ → Fin (s.card * 2) → ℝ := fun t k ↦
    if (e k).2 = 0 then (c (e k).1.1 t).re - (c (e k).1.1 T).re
    else (c (e k).1.1 t).im - (c (e k).1.1 T).im
  let γ' : Fin (s.card * 2) → ℝ := fun k ↦
    if (e k).2 = 0 then (deriv (c (e k).1.1) T).re else (deriv (c (e k).1.1) T).im
  have hγ0 : γ T = 0 := by ext k; by_cases hk : (e k).2 = 0 <;> simp [γ, hk]
  have hγ : ∀ k, HasDerivAt (fun t ↦ γ t k) (γ' k) T := fun k ↦ by
    have hck := (hc (e k).1.1 (e k).1.2).hasDerivAt
    by_cases hk : (e k).2 = 0 <;> simp only [γ, γ', hk, ↓reduceIte]
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt T hck).sub_const _
    · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt T hck).sub_const _
  have hgrad := hasVarGrad_kgwH (E := E).hasVarGradAt (Ψ T, 0, 0); rw [varGradAt_kgwH] at hgrad
  have hchain := hgrad.hasDerivAt_comp_fin δw γ γ' hγ0 hγ
  have hre_im : ∀ z y : ℂ, (z.re : ℂ) * y + (z.im : ℂ) * (Complex.I * y) = z * y :=
    fun z y ↦ by linear_combination y * Complex.re_add_im z
  have hlin : ∀ (α : ι → ℂ), (∑ k,
      (if (e k).2 = 0 then (α (e k).1.1).re else (α (e k).1.1).im) • δw k) =
      (∑ i ∈ s, α i • f i, 0, 0) := fun α ↦ by
    have hsum := e.sum_comp (fun p : s × Fin 2 ↦
      (if p.2 = 0 then (α p.1.1).re else (α p.1.1).im) •
        (if p.2 = 0 then (f p.1.1, (0 : 𝓢(E, ℝ)), (0 : 𝓢(E, ℝ))) else (Complex.I • f p.1.1, 0, 0)))
    dsimp only [δw]; rw [hsum, Fintype.sum_prod_type]
    have htwo : ∀ a : s, (∑ b : Fin 2,
        (if b = 0 then (α a.1).re else (α a.1).im) •
          (if b = 0 then (f a.1, (0 : 𝓢(E, ℝ)), (0 : 𝓢(E, ℝ))) else (Complex.I • f a.1, 0, 0))) =
        (α a.1 • f a.1, 0, 0) := fun a ↦
      Prod.ext (by ext x; simp [Fin.sum_univ_two, Complex.real_smul, hre_im])
        (by simp [Fin.sum_univ_two])
    simp_rw [htwo]; rw [Finset.univ_eq_attach,
      s.sum_attach (fun i ↦ (α i • f i, (0 : 𝓢(E, ℝ)), (0 : 𝓢(E, ℝ))))]
    exact Prod.ext (Prod.fst_sum) (Prod.ext (by simp [Prod.snd_sum]) (by simp [Prod.snd_sum]))
  have hkgw : (fun t ↦ kgwH ((Ψ T, 0, 0) + ∑ k, γ t k • δw k)) =
      fun t ↦ ((∫ x, ‖Ψ t x‖ ^ 2 : ℝ) : ℂ) := funext fun t ↦ by
    have h1 := hlin (fun i ↦ c i t - c i T); simp only [Complex.sub_re, Complex.sub_im] at h1
    rw [show ∑ k, γ t k • δw k = _ from h1, show (Ψ T, (0 : 𝓢(E, ℝ)), (0 : 𝓢(E, ℝ))) +
      (∑ i ∈ s, (c i t - c i T) • f i, 0, 0) = (Ψ t, 0, 0) from Prod.ext
        (by ext x; simp [Ψ, sum_apply, smul_apply, sub_mul, Finset.sum_sub_distrib]) (by simp),
      kgwH_eq_integral_norm_sq, integral_complex_ofReal]
  rw [hkgw] at hchain
  have hre_chain := Complex.reCLM.hasFDerivAt.comp_hasDerivAt T hchain
  rw [show (Complex.reCLM ∘ fun t : ℝ ↦ ((∫ x, ‖Ψ t x‖ ^ 2 : ℝ) : ℂ)) =
      fun t ↦ ∫ x, ‖Ψ t x‖ ^ 2 from funext fun _ ↦ Complex.ofReal_re _] at hre_chain
  refine hre_chain.congr_deriv ?_
  let dΨT : 𝓢(E, ℂ) := ∑ i ∈ s, deriv (c i) T • f i
  have hsum_pair : (∑ k, (γ' k : ℂ) * varGradPair ⟨conjSchwartz (Ψ T), Ψ T, 0, 0⟩ (δw k)) =
      varGradPair ⟨conjSchwartz (Ψ T), Ψ T, 0, 0⟩ (dΨT, 0, 0) := by
    simp_rw [← varGradPair_smul, ← varGradPair_sum]
    exact congrArg (varGradPair _) (hlin fun i ↦ deriv (c i) T)
  have hdΨ_pt : ∀ x, deriv (fun r ↦ Ψ r x) T = dΨT x := fun x ↦ by
    have hd : HasDerivAt (fun r ↦ ∑ i ∈ s, c i r * f i x) (∑ i ∈ s, deriv (c i) T * f i x) T :=
      HasDerivAt.fun_sum fun i hi ↦ (hc i hi).hasDerivAt.mul_const (f i x)
    rw [show (fun r ↦ Ψ r x) = fun r ↦ ∑ i ∈ s, c i r * f i x from
      funext fun _ ↦ by simp [Ψ, sum_apply, smul_apply], hd.deriv]
    simp [dΨT, sum_apply, smul_apply]
  have hint : Integrable (fun x ↦ star (Ψ T x) * dΨT x + Ψ T x * star (dΨT x)) volume :=
    (integrable_star_mul_schwartz (Ψ T) dΨT).add
      ((integrable_mul_schwartz (Ψ T) (conjSchwartz dΨT)).congr
        (Eventually.of_forall fun x ↦ by simp))
  rw [hsum_pair, varGradPair_def]; simp only [conjSchwartz_apply, zero_apply, zero_mul, add_zero]
  rw [← Complex.reCLM.integral_comp_comm hint]
  congr 1; ext x; change (star (Ψ T x) * dΨT x + Ψ T x * star (dΨT x)).re = _
  rw [hdΨ_pt x, show Ψ T x * star (dΨT x) = star (star (Ψ T x) * dΨT x) by simp [mul_comm],
    Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Unconditional conservation of `∫ ‖Ψ(T, x)‖² dx` for any finite-mode Schwartz solution of
`IsSWSystem` against any smooth real-valued gravitational potential `ϕ : ℝ → E → ℝ`. -/
theorem sw_l2NormSq_conserved_of_finsetSum {ι : Type*} {ε : ℝ} {Ψ : ℝ → 𝓢(E, ℂ)}
    {ϕ : ℝ → E → ℝ} (s : Finset ι) (c : ι → ℝ → ℂ) (f : ι → 𝓢(E, ℂ))
    (hc : ∀ i ∈ s, ∀ T, DifferentiableAt ℝ (c i) T) (hΨ : ∀ T, Ψ T = ∑ i ∈ s, c i T • f i)
    (hsys : IsSWSystem ε (fun T x ↦ Ψ T x) ϕ) (T : ℝ) :
    ∫ x, ‖Ψ T x‖ ^ 2 = ∫ x, ‖Ψ 0 x‖ ^ 2 := by
  have hΨ' : Ψ = fun t ↦ ∑ i ∈ s, c i t • f i := funext hΨ; subst hΨ'
  exact sw_l2NormSq_conserved hsys
    (fun t ↦ hasDerivAt_integral_norm_sq_finsetSum s c f (fun i hi ↦ hc i hi t)) T

end NoetherCharge

/-- Schrödinger--Poisson (SP) PDE system `i ∂_T Ψ = -(1/2) ΔΨ + ϕ Ψ`, `Δϕ = ‖Ψ‖²` on smooth
spatial fields. -/
def IsSPSystem (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ) : Prop :=
  (∀ T, ContDiff ℝ 2 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T)) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
    (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
      -(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) ∧
    (∀ T x, Δ (ϕ T) x = ‖Ψ T x‖ ^ 2)

theorem isSPSystem_def (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ) :
    IsSPSystem Ψ ϕ ↔ (∀ T, ContDiff ℝ 2 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T)) ∧
      (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
      (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
        -(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) ∧
      (∀ T x, Δ (ϕ T) x = ‖Ψ T x‖ ^ 2) := by rfl

/-- At `ε = 0`, `IsSWSystem 0 Ψ ϕ` reduces to `IsSPSystem Ψ ϕ`. -/
theorem isSWSystem_zero_iff_isSPSystem (Ψ : ℝ → E → ℂ) (ϕ : ℝ → E → ℝ)
    (hϕ : ∀ T x, DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T) :
    IsSWSystem 0 Ψ ϕ ↔ IsSPSystem Ψ ϕ := by
  simp only [isSWSystem_def, isSPSystem_def, zero_mul]
  exact ⟨fun ⟨hcd, hΨ, _, heqΨ, heqϕ⟩ ↦ ⟨hcd, hΨ, heqΨ, fun T x ↦ by linarith [heqϕ T x]⟩,
    fun ⟨hcd, hΨ, heqΨ, heqϕ⟩ ↦ ⟨hcd, hΨ, hϕ, heqΨ, fun T x ↦ by linarith [heqϕ T x]⟩⟩

/-- Standing-wave characterization for `IsSPSystem` on `Ψ(T) = e^{-i ω T} χ` and time-independent
potential `ϕ₀ : E → ℝ`. -/
theorem isSPSystem_standingWave_iff (ω : ℝ) (χ : E → ℂ) (ϕ₀ : E → ℝ) :
    IsSPSystem (fun T ↦ Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ)) • χ) (fun _ ↦ ϕ₀) ↔
      (ContDiff ℝ 2 χ ∧ ContDiff ℝ 2 ϕ₀) ∧
        (∀ x, (ω : ℂ) * χ x = -(1 / 2 : ℂ) * Δ χ x + (ϕ₀ x : ℂ) * χ x) ∧
        (∀ x, Δ ϕ₀ x = ‖χ x‖ ^ 2) := by
  have hd : ∀ T x, HasDerivAt (fun s ↦ (Complex.exp (-Complex.I * ((ω * s : ℝ) : ℂ)) • χ) x)
      (-Complex.I * (ω : ℂ) * Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ)) * χ x) T :=
    fun T x ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((ω * s : ℝ) : ℂ))
          (-Complex.I * (ω : ℂ)) T := by
        simpa using (((hasDerivAt_id' T).const_mul ω).ofReal_comp).const_mul (-Complex.I)
      exact (((Complex.hasDerivAt_exp _).comp T harg).mul_const (χ x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [Pi.smul_apply]) |>.congr_deriv (by ring)
  have hnorm : ∀ T x, ‖(Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ)) • χ) x‖ ^ 2 = ‖χ x‖ ^ 2 :=
    fun T x ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul,
        show -Complex.I * ((ω * T : ℝ) : ℂ) = ((-(ω * T) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  constructor
  · rintro ⟨hcd, _, heqΨ, heqϕ⟩
    have hχ_cd : ContDiff ℝ 2 χ := by simpa using (hcd 0).1
    refine ⟨⟨hχ_cd, (hcd 0).2⟩, fun x ↦ ?_, fun x ↦ by simpa [hnorm 0 x] using heqϕ 0 x⟩
    have h0 := heqΨ 0 x; rw [(hd 0 x).deriv] at h0
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul, mul_one] at h0
    linear_combination h0 + ((ω : ℂ) * χ x) * Complex.I_mul_I
  · rintro ⟨⟨hχ_cd, hϕ₀_cd⟩, hχ, hϕ₀⟩
    refine ⟨fun T ↦ ⟨hχ_cd.const_smul (Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ))), hϕ₀_cd⟩,
      fun T x ↦ (hd T x).differentiableAt, fun T x ↦ ?_, fun T x ↦ ?_⟩
    · dsimp only
      rw [(hd T x).deriv, InnerProductSpace.laplacian_smul _ hχ_cd.contDiffAt, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      set eT := Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ))
      rw [show Complex.I * (-Complex.I * (ω : ℂ) * eT * χ x) = eT * ((ω : ℂ) * χ x) by
        linear_combination -((ω : ℂ) * eT * χ x) * Complex.I_mul_I, hχ x]; ring
    · dsimp only; rw [hnorm T x, hϕ₀ x]

/-- Standing-wave characterization for `IsSWSystem ε` on `Ψ(T) = e^{-i ω T} χ` and time-independent
potential `ϕ₀ : E → ℝ`. -/
theorem isSWSystem_standingWave_iff (ε ω : ℝ) (χ : E → ℂ) (ϕ₀ : E → ℝ) :
    IsSWSystem ε (fun T ↦ Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ)) • χ) (fun _ ↦ ϕ₀) ↔
      (ContDiff ℝ 2 χ ∧ ContDiff ℝ 2 ϕ₀) ∧
        (∀ x, (ω : ℂ) * χ x = -(1 / 2 : ℂ) * Δ χ x + (ϕ₀ x : ℂ) * χ x) ∧
        (∀ x, Δ ϕ₀ x = ‖χ x‖ ^ 2) := by
  rw [← isSPSystem_standingWave_iff ω χ ϕ₀]
  simp only [isSWSystem_def, isSPSystem_def, differentiableAt_const, deriv_const, mul_zero,
    and_self, implies_true, true_and]
  exact ⟨fun ⟨hcd, h1, h2, h3⟩ ↦ ⟨hcd, h1, h2, fun T x ↦ by linarith [h3 T x]⟩,
    fun ⟨hcd, h1, h2, h3⟩ ↦ ⟨hcd, h1, h2, fun T x ↦ by linarith [h3 T x]⟩⟩

/-- `IsSWSystem ε` and `IsSPSystem` share the exact same standing-wave solutions. -/
theorem isSWSystem_standingWave_iff_isSPSystem (ε ω : ℝ) (χ : E → ℂ) (ϕ₀ : E → ℝ) :
    IsSWSystem ε (fun T ↦ Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ)) • χ) (fun _ ↦ ϕ₀) ↔
      IsSPSystem (fun T ↦ Complex.exp (-Complex.I * ((ω * T : ℝ) : ℂ)) • χ) (fun _ ↦ ϕ₀) := by
  rw [isSWSystem_standingWave_iff, isSPSystem_standingWave_iff]

/-- First-order spacetime partial derivative `∂_α f` (`0` for `∂_t`, `succ i` for `∂_{e_i}`). -/
def spacetimePartial (f : ℝ → E → ℝ) (α : Fin (Module.finrank ℝ E + 1)) (t : ℝ) (x : E) : ℝ :=
  Fin.cases (deriv (fun s ↦ f s x) t) (fun i ↦ lineDeriv ℝ (f t) x (stdOrthonormalBasis ℝ E i)) α

/-- Second-order spacetime partial derivative `∂_α ∂_β f` on `ℝ × E`. -/
def spacetimePartial2 (f : ℝ → E → ℝ) (α β : Fin (Module.finrank ℝ E + 1))
    (t : ℝ) (x : E) : ℝ :=
  Fin.cases
    (Fin.cases (deriv (fun s ↦ deriv (fun r ↦ f r x) s) t)
      (fun j ↦ deriv (fun s ↦ lineDeriv ℝ (f s) x (stdOrthonormalBasis ℝ E j)) t) β)
    (fun i ↦ Fin.cases (deriv (fun s ↦ lineDeriv ℝ (f s) x (stdOrthonormalBasis ℝ E i)) t)
      (fun j ↦ lineDeriv ℝ (fun y ↦ lineDeriv ℝ (f t) y (stdOrthonormalBasis ℝ E j)) x
        (stdOrthonormalBasis ℝ E i)) β)
    α

/-- Ionescu--Pausader / LeFloch--Ma quadratic Klein--Gordon / wave class on smooth spatial
fields. -/
def IsIonescuPausaderSystem
    (A B : Matrix (Fin (Module.finrank ℝ E + 1)) (Fin (Module.finrank ℝ E + 1)) ℝ)
    (m_sq D E_param : ℝ) (u ϕ : ℝ → E → ℝ) : Prop :=
  (∀ t, ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (ϕ t)) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r x) s) t) ∧
    (∀ t x, DifferentiableAt ℝ (fun s ↦ ϕ s x) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) t) ∧
    (∀ t x, -dAlembertian u t x + m_sq * u t x =
      ϕ t x * (∑ α, ∑ β, B α β * spacetimePartial2 u α β t x) + E_param * ϕ t x * u t x) ∧
    (∀ t x, -dAlembertian ϕ t x =
      (∑ α, ∑ β, A α β * spacetimePartial u α t x * spacetimePartial u β t x) + D * (u t x) ^ 2)

/-- Specialization `A = 0, B = 0, m_sq = μ², D = -1, E_param = -2` recovers `IsKGWSystem μ`. -/
theorem isIonescuPausaderSystem_zero_iff_isKGWSystem (μ : ℝ) (u ϕ : ℝ → E → ℝ) :
    IsIonescuPausaderSystem 0 0 (μ ^ 2) (-1) (-2) u ϕ ↔ IsKGWSystem μ u ϕ := by
  simp only [IsIonescuPausaderSystem, isKGWSystem_def, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, mul_zero, zero_add]
  exact ⟨fun ⟨hcd, hu, hϕ, hequ, heqϕ⟩ ↦
      ⟨hcd, hu, hϕ, fun t x ↦ by linarith [hequ t x], fun t x ↦ by linarith [heqϕ t x]⟩,
    fun ⟨hcd, hu, hϕ, hequ, heqϕ⟩ ↦
      ⟨hcd, hu, hϕ, fun t x ↦ by linarith [hequ t x], fun t x ↦ by linarith [heqϕ t x]⟩⟩

/-- Unit-mass specialization `m_sq = 1` (`μ = 1`) of `IsIonescuPausaderSystem`. -/
theorem isIonescuPausaderSystem_unit_iff_isKGWSystem_one (u ϕ : ℝ → E → ℝ) :
    IsIonescuPausaderSystem 0 0 1 (-1) (-2) u ϕ ↔ IsKGWSystem 1 u ϕ := by
  simpa using isIonescuPausaderSystem_zero_iff_isKGWSystem 1 u ϕ

end SWAndSP

/-! ### Appendix A: Physical KGW System and Dimensionless Reduction -/

section PhysicalKGW

/-- Planck mass `m_P = √(c ħ / G)`. -/
def planckMass (c hbar G : ℝ) : ℝ := Real.sqrt (c * hbar / G)

/-- Characteristic dark-matter length scale `λ = ħ² / (G N m³)`. -/
def kgwLengthScale (hbar G N m : ℝ) : ℝ := hbar ^ 2 / (G * N * m ^ 3)

/-- Dimensionless KGW coupling parameter `μ = (1 / N) (m_P / m)²`. -/
def kgwMuParam (c hbar G N m : ℝ) : ℝ := (1 / N) * (planckMass c hbar G / m) ^ 2

/-- Explicit formula `μ² = (1 / N²) (m_P / m)⁴ = (c ħ / (G N m²))²`. -/
theorem kgwMuParam_sq {c hbar G : ℝ} (hc : 0 ≤ c) (hhbar : 0 ≤ hbar) (hG : 0 ≤ G) (N m : ℝ) :
    (kgwMuParam c hbar G N m) ^ 2 = (1 / N ^ 2) * (planckMass c hbar G / m) ^ 4 ∧
      (0 < G → (kgwMuParam c hbar G N m) ^ 2 = (c * hbar / (G * N * m ^ 2)) ^ 2) := by
  refine ⟨by simp only [kgwMuParam]; ring, fun _ ↦ ?_⟩
  have hmp : (planckMass c hbar G) ^ 2 = c * hbar / G :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hc hhbar) hG)
  rw [show kgwMuParam c hbar G N m = c * hbar / (G * N * m ^ 2) by
    rw [kgwMuParam, div_pow, hmp]; simp only [div_eq_mul_inv, mul_inv]; ring]

/-- Physical d'Alembertian `□F(T, X) = Δ_X(F(T))(X) - c⁻² ∂_T² F(T, X)`. -/
def physDAlembertian (c : ℝ) (F : ℝ → Space3 → ℝ) (T : ℝ) (X : Space3) : ℝ :=
  Δ (F T) X - c⁻¹ ^ 2 * deriv (fun s ↦ deriv (fun r ↦ F r X) s) T

/-- Physical Klein--Gordon--Wave system in dimensional units. -/
def IsPhysicalKGWSystem (m c hbar G : ℝ) (U Φ : ℝ → Space3 → ℝ) : Prop :=
  (∀ T, ContDiff ℝ 2 (U T) ∧ ContDiff ℝ 2 (Φ T)) ∧
    (∀ T X, DifferentiableAt ℝ (fun s ↦ U s X) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ U r X) s) T) ∧
    (∀ T X, DifferentiableAt ℝ (fun s ↦ Φ s X) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ Φ r X) s) T) ∧
    (∀ T X, physDAlembertian c U T X =
      (m ^ 2 * c ^ 2 / hbar ^ 2) * U T X + 2 * (m ^ 2 / hbar ^ 2) * Φ T X * U T X) ∧
    (∀ T X, physDAlembertian c Φ T X = 4 * Real.pi * G * m * (U T X) ^ 2)

/-- Physical massive scalar field rescaling `U(T, X) = √(N / (4 π)) λ^{-3/2} u(c T / λ, λ⁻¹ X)`. -/
def physRescaledU (c hbar G N m : ℝ) (u : ℝ → Space3 → ℝ) (T : ℝ) (X : Space3) : ℝ :=
  let lam := kgwLengthScale hbar G N m
  Real.sqrt (N / (4 * Real.pi)) * lam ^ (-(3 / 2 : ℝ)) * u (c * T / lam) (lam⁻¹ • X)

/-- Physical gravitational mediator rescaling `Φ(T, X) = (G N m / λ) ϕ(c T / λ, λ⁻¹ X)`. -/
def physRescaledPhi (c hbar G N m : ℝ) (ϕ : ℝ → Space3 → ℝ) (T : ℝ) (X : Space3) : ℝ :=
  let lam := kgwLengthScale hbar G N m
  (G * N * m / lam) * ϕ (c * T / lam) (lam⁻¹ • X)

private theorem laplacian_const_mul_comp_smul (a r : ℝ) {f : Space3 → ℝ} (hf2 : ContDiff ℝ 2 f)
    (X : Space3) : Δ (fun Y : Space3 ↦ a * f (r • Y)) X = a * r ^ 2 * (Δ f) (r • X) := by
  have hfL : ContDiff ℝ 2 (fun Y : Space3 ↦ f (r • Y)) :=
    hf2.comp (r • ContinuousLinearMap.id ℝ Space3).contDiff
  rw [show (fun Y : Space3 ↦ a * f (r • Y)) = a • fun Y : Space3 ↦ f (r • Y) from rfl,
    InnerProductSpace.laplacian_smul a hfL.contDiffAt,
    congrFun (TauCeti.laplacian_comp_smul_right r f) X, smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem physRescaled_box_eq {A c lam : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {f : ℝ → Space3 → ℝ} (hf_cd : ∀ t, ContDiff ℝ 2 (f t))
    (hf : ∀ t x, DifferentiableAt ℝ (fun s ↦ f s x) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ f r x) s) t)
    (T : ℝ) (X : Space3) :
    let F : ℝ → Space3 → ℝ := fun s Y ↦ A * f (c * s / lam) (lam⁻¹ • Y)
    ContDiff ℝ 2 (F T) ∧ DifferentiableAt ℝ (fun s ↦ F s X) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ F r X) s) T ∧
      physDAlembertian c F T X = (A / lam ^ 2) * dAlembertian f (c * T / lam) (lam⁻¹ • X) := by
  intro F
  have hcd : ContDiff ℝ 2 (F T) := contDiff_const.mul
    ((hf_cd (c * T / lam)).comp (lam⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff)
  have hF_eq : (fun s ↦ F s X) = fun s ↦ A * f ((c / lam) * s) (lam⁻¹ • X) :=
    funext fun s ↦ by simp only [F]; ring_nf
  have hd := deriv2_const_mul_comp A (c / lam)
    (fun r ↦ (hf r (lam⁻¹ • X)).1) (fun r ↦ (hf r (lam⁻¹ • X)).2) T
  rw [← hF_eq, show (c / lam) * T = c * T / lam by ring] at hd
  refine ⟨hcd, hd.1, hd.2.1, ?_⟩
  rw [physDAlembertian, laplacian_const_mul_comp_smul A lam⁻¹ (hf_cd (c * T / lam)) X, hd.2.2,
    dAlembertian_def]; field_simp [hc, hlam]

/-- Exact equivalence between `IsPhysicalKGWSystem` and `IsKGWSystem (kgwMuParam c hbar G N m)`
for positive physical parameters on smooth spatial fields. -/
theorem isPhysicalKGWSystem_physRescaled_iff {m c hbar G N : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hG : 0 < G) (hN : 0 < N)
    (u ϕ : ℝ → Space3 → ℝ) :
    IsPhysicalKGWSystem m c hbar G
        (physRescaledU c hbar G N m u) (physRescaledPhi c hbar G N m ϕ) ↔
      IsKGWSystem (kgwMuParam c hbar G N m) u ϕ := by
  set lam := kgwLengthScale hbar G N m
  have hlam : 0 < lam := by simp only [lam, kgwLengthScale]; positivity
  set AU : ℝ := Real.sqrt (N / (4 * Real.pi)) * lam ^ (-(3 / 2 : ℝ))
  set APhi : ℝ := G * N * m / lam
  have hAU : 0 < AU := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hlam _)
  have hAPhi : 0 < APhi := by positivity
  have hc0 := hc.ne'; have hlam0 := hlam.ne'; have hAU0 := hAU.ne'; have hAPhi0 := hAPhi.ne'
  have hm0 := hm.ne'; have hhbar0 := hhbar.ne'; have hG0 := hG.ne'; have hN0 := hN.ne'
  have hpi0 := Real.pi_pos.ne'
  have hU_eq : physRescaledU c hbar G N m u = fun s Y ↦ AU * u (c * s / lam) (lam⁻¹ • Y) := rfl
  have hPhi_eq : physRescaledPhi c hbar G N m ϕ =
      fun s Y ↦ APhi * ϕ (c * s / lam) (lam⁻¹ • Y) := rfl
  have hAU_sq : AU ^ 2 = (N / (4 * Real.pi)) * (lam ^ 3)⁻¹ := by
    simp only [AU, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N / (4 * Real.pi))]
    rw [← Real.rpow_natCast (lam ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hlam.le,
      show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
      Real.rpow_natCast]
  have hcoeff1 : (kgwMuParam c hbar G N m) ^ 2 = (m ^ 2 * c ^ 2 / hbar ^ 2) * lam ^ 2 := by
    rw [(kgwMuParam_sq hc.le hhbar.le hG.le N m).2 hG]; simp only [lam, kgwLengthScale]; field_simp
  have hcoeff2 : 2 * (m ^ 2 / hbar ^ 2) * APhi * lam ^ 2 = 2 := by
    simp only [APhi, lam, kgwLengthScale]; field_simp
  have hcoeff3 : 4 * Real.pi * G * m * AU ^ 2 = APhi / lam ^ 2 := by
    rw [hAU_sq]; simp only [APhi]; field_simp
  rw [hU_eq, hPhi_eq]; constructor
  · rintro ⟨hcd_phys, hdU, hdPhi, heqU, heqPhi⟩
    have hunscale : ∀ {A : ℝ} (hA : A ≠ 0) {g : ℝ → Space3 → ℝ}
        (hg_cd : ∀ T, ContDiff ℝ 2 (fun Y ↦ A * g (c * T / lam) (lam⁻¹ • Y)))
        (hg_d : ∀ T X, DifferentiableAt ℝ (fun s ↦ A * g (c * s / lam) (lam⁻¹ • X)) T ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ A * g (c * r / lam) (lam⁻¹ • X)) s) T),
        (∀ t, ContDiff ℝ 2 (g t)) ∧ ∀ t x, DifferentiableAt ℝ (fun s ↦ g s x) t ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ g r x) s) t := by
      intro A hA g hg_cd hg_d; refine ⟨fun t ↦ ?_, fun t x ↦ ?_⟩
      · have hfn : g t = fun x ↦
            A⁻¹ * (A * g (c * ((lam / c) * t) / lam) (lam⁻¹ • (lam • x))) := funext fun x ↦ by
          rw [smul_smul, inv_mul_cancel₀ hlam0, one_smul,
            show c * ((lam / c) * t) / lam = t by field_simp, inv_mul_cancel_left₀ hA]
        rw [hfn]; exact contDiff_const.mul
          ((hg_cd ((lam / c) * t)).comp (lam • ContinuousLinearMap.id ℝ Space3).contDiff)
      · have hd := deriv2_const_mul_comp A⁻¹ (lam / c)
          (fun T ↦ (hg_d T (lam • x)).1) (fun T ↦ (hg_d T (lam • x)).2) t
        have hfn : (fun r ↦ A⁻¹ * (A * g (c * ((lam / c) * r) / lam) (lam⁻¹ • (lam • x)))) =
            fun r ↦ g r x := funext fun r ↦ by
          rw [smul_smul, inv_mul_cancel₀ hlam0, one_smul,
            show c * ((lam / c) * r) / lam = r by field_simp, inv_mul_cancel_left₀ hA]
        exact hfn ▸ ⟨hd.1, hd.2.1⟩
    obtain ⟨hu_cd, hu⟩ := hunscale hAU0 (fun T ↦ (hcd_phys T).1) hdU
    obtain ⟨hϕ_cd, hϕ⟩ := hunscale hAPhi0 (fun T ↦ (hcd_phys T).2) hdPhi
    refine ⟨fun t ↦ ⟨hu_cd t, hϕ_cd t⟩, hu, hϕ, fun t x ↦ ?_, fun t x ↦ ?_⟩
    · have h1 := heqU ((lam / c) * t) (lam • x)
      rw [(physRescaled_box_eq (A := AU) hc0 hlam0 hu_cd hu _ _).2.2.2] at h1; dsimp only at h1
      rw [show c * ((lam / c) * t) / lam = t by field_simp,
        show lam⁻¹ • (lam • x) = x by simp [smul_smul, inv_mul_cancel₀ hlam0]] at h1
      have h2 : (AU / lam ^ 2) * dAlembertian u t x =
          (AU / lam ^ 2) * ((kgwMuParam c hbar G N m) ^ 2 * u t x + 2 * ϕ t x * u t x) := by
        rw [hcoeff1, show (2 : ℝ) * ϕ t x * u t x =
          (2 * (m ^ 2 / hbar ^ 2) * APhi * lam ^ 2) * ϕ t x * u t x by rw [hcoeff2]]
        linear_combination h1 + (by field_simp; ring :
          (m ^ 2 * c ^ 2 / hbar ^ 2 * (AU * u t x) +
            2 * (m ^ 2 / hbar ^ 2) * (APhi * ϕ t x) * (AU * u t x)) -
          (AU / lam ^ 2) * ((m ^ 2 * c ^ 2 / hbar ^ 2 * lam ^ 2) * u t x +
            (2 * (m ^ 2 / hbar ^ 2) * APhi * lam ^ 2) * ϕ t x * u t x) = 0)
      exact mul_left_cancel₀ (div_ne_zero hAU0 (pow_ne_zero 2 hlam0)) h2
    · have h1 := heqPhi ((lam / c) * t) (lam • x)
      rw [(physRescaled_box_eq (A := APhi) hc0 hlam0 hϕ_cd hϕ _ _).2.2.2] at h1; dsimp only at h1
      rw [show c * ((lam / c) * t) / lam = t by field_simp,
        show lam⁻¹ • (lam • x) = x by simp [smul_smul, inv_mul_cancel₀ hlam0]] at h1
      have h2 : (APhi / lam ^ 2) * dAlembertian ϕ t x = (APhi / lam ^ 2) * (u t x) ^ 2 := by
        calc (APhi / lam ^ 2) * dAlembertian ϕ t x = 4 * Real.pi * G * m * (AU * u t x) ^ 2 := h1
          _ = (4 * Real.pi * G * m * AU ^ 2) * (u t x) ^ 2 := by ring
          _ = (APhi / lam ^ 2) * (u t x) ^ 2 := by rw [hcoeff3]
      exact mul_left_cancel₀ (div_ne_zero hAPhi0 (pow_ne_zero 2 hlam0)) h2
  · rintro ⟨hcd, hu, hϕ, hequ, heqϕ⟩
    have hbU := physRescaled_box_eq (A := AU) hc0 hlam0 (fun t ↦ (hcd t).1) hu
    have hbPhi := physRescaled_box_eq (A := APhi) hc0 hlam0 (fun t ↦ (hcd t).2) hϕ
    refine ⟨fun T ↦ ⟨(hbU T 0).1, (hbPhi T 0).1⟩, fun T X ↦ ⟨(hbU T X).2.1, (hbU T X).2.2.1⟩,
      fun T X ↦ ⟨(hbPhi T X).2.1, (hbPhi T X).2.2.1⟩, fun T X ↦ ?_, fun T X ↦ ?_⟩
    · rw [(hbU T X).2.2.2, hequ, hcoeff1,
        show (2 : ℝ) * ϕ (c * T / lam) (lam⁻¹ • X) * u (c * T / lam) (lam⁻¹ • X) =
          (2 * (m ^ 2 / hbar ^ 2) * APhi * lam ^ 2) *
            ϕ (c * T / lam) (lam⁻¹ • X) * u (c * T / lam) (lam⁻¹ • X) by rw [hcoeff2]]
      field_simp
    · rw [(hbPhi T X).2.2.2, heqϕ, ← hcoeff3]; ring

/-- Equivalence of `∫ U(0, X)² d³X = N` and `∫ u(0, x)² d³x = 4 π`. -/
theorem integral_physRescaledU_sq_eq_N_iff {m c hbar G N : ℝ}
    (hm : 0 < m) (hhbar : 0 < hbar) (hG : 0 < G) (hN : 0 < N) (u : ℝ → Space3 → ℝ) :
    ∫ X : Space3, (physRescaledU c hbar G N m u 0 X) ^ 2 = N ↔
      ∫ x : Space3, (u 0 x) ^ 2 = 4 * Real.pi := by
  set lam := kgwLengthScale hbar G N m
  have hlam : 0 < lam := by simp only [lam, kgwLengthScale]; positivity
  have hlam0 := hlam.ne'; have hN0 := hN.ne'; have hpi0 := Real.pi_pos.ne'
  have hpt : (fun X : Space3 ↦ (physRescaledU c hbar G N m u 0 X) ^ 2) =
      fun X ↦ (N / (4 * Real.pi)) * (lam ^ 3)⁻¹ * (u 0 (lam⁻¹ • X)) ^ 2 := by
    ext X; simp only [physRescaledU, lam, mul_zero, zero_div]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N / (4 * Real.pi)),
      ← Real.rpow_natCast (lam ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hlam.le,
      show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
      Real.rpow_natCast]
  rw [hpt, integral_const_mul, Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure Space3)) (fun x : Space3 ↦ (u 0 x) ^ 2) lam⁻¹
    (hR := inv_nonneg.mpr hlam.le),
    show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin, smul_eq_mul,
    show (N / (4 * Real.pi)) * (lam ^ 3)⁻¹ * (((lam⁻¹) ^ 3)⁻¹ * ∫ x : Space3, (u 0 x) ^ 2) =
      (N / (4 * Real.pi)) * ∫ x : Space3, (u 0 x) ^ 2 by field_simp [hlam0, hpi0]]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hpi0]⟩
  have h1 := congrArg ((4 * Real.pi / N) * ·) h
  field_simp [hN0, hpi0] at h1; linarith

end PhysicalKGW

/-! ### Subsection 3.3: Harmonic Oscillators, Free Particles, and 3D Hermite Schwartz Basis -/

section ModeExpansions

section GeneralModes
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `L²`-orthonormal family of real-valued Schwartz functions on `E`. -/
def IsOrthonormalSchwartzFamily {ι : Type*} (φ : ι → 𝓢(E, ℝ)) : Prop :=
  (∀ j, ∫ x, φ j x * φ j x = 1) ∧ Pairwise fun j k ↦ ∫ x, φ j x * φ k x = 0

theorem isOrthonormalSchwartzFamily_iff_ite {ι : Type*} [DecidableEq ι] (φ : ι → 𝓢(E, ℝ)) :
    IsOrthonormalSchwartzFamily φ ↔ ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0 := by
  refine ⟨fun ⟨h1, h2⟩ j k ↦ ?_, fun h ↦
    ⟨fun j ↦ by simpa using h j j, fun {j k} hjk ↦ by simpa [hjk] using h j k⟩⟩
  by_cases hjk : j = k
  · subst hjk; simp [h1 j]
  · simp [hjk, h2 hjk]

/-- Finite-mode phase-space expansion `(∑ z_k φ_k, ∑ q_k φ_k, ∑ p_k φ_k)` in
`BirkhoffPhaseSpace E`. -/
def modeExpansion {ι : Type*} (s : Finset ι) (φ : ι → 𝓢(E, ℝ))
    (z : ι → ℂ) (q p : ι → ℝ) : BirkhoffPhaseSpace E :=
  (∑ k ∈ s, z k • ofRealSchwartz (φ k), ∑ k ∈ s, q k • φ k, ∑ k ∈ s, p k • φ k)

/-- Harmonic-oscillator Hamiltonian `h = ∑_{k ∈ s} ‖z_k‖²` on a finite orthonormal Schwartz mode
expansion. -/
theorem kgwH_modeExpansion {ι : Type*} (s : Finset ι) {φ : ι → 𝓢(E, ℝ)}
    (hφ : IsOrthonormalSchwartzFamily φ) (z : ι → ℂ) (q p : ι → ℝ) :
    kgwH (modeExpansion s φ z q p) = ∑ k ∈ s, ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have horth := (isOrthonormalSchwartzFamily_iff_ite φ).mp hφ
  rw [kgwH_def, modeExpansion]
  have hprod : (fun x ↦ (∑ j ∈ s, z j • ofRealSchwartz (φ j)) x *
        star ((∑ k ∈ s, z k • ofRealSchwartz (φ k)) x)) =
      fun x ↦ ∑ j ∈ s,
        (∑ k ∈ s, (z j * star (z k)) • ofRealSchwartz (schwartzMul (φ j) (φ k))) x := by
    ext x
    simp only [sum_apply, smul_apply, ofRealSchwartz_apply, schwartzMul_apply, smul_eq_mul,
      star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod, integral_finsetSum s fun j _ ↦
    (∑ k ∈ s, (z j * star (z k)) • ofRealSchwartz (schwartzMul (φ j) (φ k))).integrable]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hinner := integral_finsetSum (μ := volume) s fun k _ ↦
    ((z j * star (z k)) • ofRealSchwartz (schwartzMul (φ j) (φ k))).integrable
  rw [show (∫ x, (∑ k ∈ s, (z j * star (z k)) • ofRealSchwartz (schwartzMul (φ j) (φ k))) x) =
      ∫ x, ∑ k ∈ s, ((z j * star (z k)) • ofRealSchwartz (schwartzMul (φ j) (φ k))) x by
    simp_rw [sum_apply], hinner]
  have hterm : ∀ k ∈ s, ∫ x, ((z j * star (z k)) • ofRealSchwartz (schwartzMul (φ j) (φ k))) x =
      if j = k then ((‖z j‖ ^ 2 : ℝ) : ℂ) else 0 := fun k _ ↦ by
    simp only [smul_apply, ofRealSchwartz_apply, schwartzMul_apply, smul_eq_mul,
      integral_const_mul, integral_complex_ofReal, horth j k]
    by_cases hjk : j = k <;> simp [hjk, Complex.mul_conj']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s j]; simp [hj]

/-- Free-particle Hamiltonian `k = ∑_{k ∈ s} p_k² / 2` on a finite orthonormal Schwartz mode
expansion. -/
theorem kgwK_modeExpansion {ι : Type*} (s : Finset ι) {φ : ι → 𝓢(E, ℝ)}
    (hφ : IsOrthonormalSchwartzFamily φ) (z : ι → ℂ) (q p : ι → ℝ) :
    kgwK (modeExpansion s φ z q p) = ∑ k ∈ s, (((p k) ^ 2 / 2 : ℝ) : ℂ) := by
  have heq : kgwK (modeExpansion s φ z q p) =
      (1 / 2 : ℂ) * kgwH (modeExpansion s φ (fun k ↦ (p k : ℂ)) 0 0) := by
    rw [kgwK_def, kgwH_def, modeExpansion, modeExpansion]
    congr 2; ext x; simp [sum_apply, smul_apply]
  rw [heq, kgwH_modeExpansion s hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; ring

/-- Unperturbed Hamiltonian `H_0 = ∑_{k ∈ s} ‖z_k‖² + ∑_{k ∈ s} p_k² / 2` on a finite orthonormal
Schwartz mode expansion. -/
theorem kgwH0_modeExpansion {ι : Type*} (s : Finset ι) {φ : ι → 𝓢(E, ℝ)}
    (hφ : IsOrthonormalSchwartzFamily φ) (z : ι → ℂ) (q p : ι → ℝ) :
    kgwH0 (modeExpansion s φ z q p) =
      (∑ k ∈ s, ((‖z k‖ ^ 2 : ℝ) : ℂ)) + ∑ k ∈ s, (((p k) ^ 2 / 2 : ℝ) : ℂ) := by
  rw [kgwH0_def, kgwH_modeExpansion s hφ, kgwK_modeExpansion s hφ]

end GeneralModes

/-- Action-angle relation `‖√I_k e^{-i θ_k}‖² = I_k` for `I_k ≥ 0`. -/
theorem norm_sq_actionAngle_eq {I_k : ℝ} (hI : 0 ≤ I_k) (θ_k : ℝ) :
    ‖(Real.sqrt I_k : ℂ) * Complex.exp (-Complex.I * (θ_k : ℂ))‖ ^ 2 = I_k := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg I_k),
    show -Complex.I * (θ_k : ℂ) = ((-θ_k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt hI]

/-- Generalized infinite-mode unperturbed Hamiltonian. -/
def generalizedModeH0 {ι : Type*} (ω m : ι → ℝ) (z : ι → ℂ) (p : ι → ℝ) : ℝ :=
  (∑' k, ω k * ‖z k‖ ^ 2) + ∑' k, (p k) ^ 2 / (2 * m k)

/-- Unit-frequency and unit-mass specialization `ω = 1`, `m = 1` of `generalizedModeH0`. -/
theorem generalizedModeH0_ones {ι : Type*} (z : ι → ℂ) (p : ι → ℝ) :
    generalizedModeH0 (fun _ ↦ 1) (fun _ ↦ 1) z p =
      (∑' k, ‖z k‖ ^ 2) + ∑' k, (p k) ^ 2 / 2 := by
  simp [generalizedModeH0]

/-- Three-dimensional real-valued Hermite Schwartz basis function on `Space3`. -/
def hermiteSchwartz3 (α : Fin 3 → ℕ) : 𝓢(Space3, ℝ) :=
  reSchwartz (SchwartzMap.hermitePiSchwartz 3 α)

/-- Complexifying `hermiteSchwartz3 α` recovers `SchwartzMap.hermitePiSchwartz 3 α`. -/
@[simp] theorem ofRealSchwartz_hermiteSchwartz3 (α : Fin 3 → ℕ) :
    ofRealSchwartz (hermiteSchwartz3 α) = SchwartzMap.hermitePiSchwartz 3 α := by
  ext x; simp [hermiteSchwartz3, ← Complex.ofReal_prod]

/-- Pointwise product evaluation of `hermiteSchwartz3 α`. -/
@[simp, grind =] theorem hermiteSchwartz3_apply (α : Fin 3 → ℕ) (x : Space3) :
    hermiteSchwartz3 α x = ∏ i : Fin 3, TauCeti.hermiteFunction (α i) (x i) := by
  simp [hermiteSchwartz3, ← Complex.ofReal_prod]

private theorem hermiteCoeff_ofRealSchwartz (α : Fin 3 → ℕ) (f : 𝓢(Space3, ℝ)) :
    SchwartzMap.hermiteCoeffCLM 3 α (ofRealSchwartz f) =
      ((∫ x : Space3, hermiteSchwartz3 α x * f x : ℝ) : ℂ) := by
  rw [SchwartzMap.hermiteCoeffCLM_apply, show (fun x : Space3 ↦
      SchwartzMap.hermitePiSchwartz 3 α x * ofRealSchwartz f x) =
    fun x : Space3 ↦ ((hermiteSchwartz3 α x * f x : ℝ) : ℂ) by
    ext x; rw [← ofRealSchwartz_hermiteSchwartz3]; simp, integral_complex_ofReal]

/-- The 3D Hermite Schwartz family `hermiteSchwartz3` is `L²`-orthonormal on `Space3`. -/
theorem isOrthonormalSchwartzFamily_hermiteSchwartz3 :
    IsOrthonormalSchwartzFamily hermiteSchwartz3 := by
  rw [isOrthonormalSchwartzFamily_iff_ite]; intro α β
  have h := SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz 3 α β
  rw [ ← ofRealSchwartz_hermiteSchwartz3 β, hermiteCoeff_ofRealSchwartz α (hermiteSchwartz3 β)] at h
  by_cases hαβ : α = β
  · subst hαβ; exact Complex.ofReal_injective (by simpa using h)
  · simpa [hαβ] using Complex.ofReal_injective (by simpa [hαβ] using h)

/-- Unconditional Schwartz-space Hermite expansion of `ψ = w.1`. -/
theorem hasSum_hermiteSchwartz3_psi (w : BirkhoffPhaseSpace Space3) :
    HasSum (fun α : Fin 3 → ℕ ↦
      SchwartzMap.hermiteCoeffCLM 3 α w.1 • ofRealSchwartz (hermiteSchwartz3 α)) w.1 := by
  simpa only [ofRealSchwartz_hermiteSchwartz3] using SchwartzMap.hasSum_hermite_expansion w.1

/-- Unconditional Schwartz-space Hermite expansion of any real Schwartz field `f : 𝓢(Space3, ℝ)`. -/
theorem hasSum_hermiteSchwartz3_real (f : 𝓢(Space3, ℝ)) :
    HasSum (fun α : Fin 3 → ℕ ↦
      (∫ x : Space3, hermiteSchwartz3 α x * f x) • hermiteSchwartz3 α) f := by
  have hmap := (SchwartzMap.hasSum_hermite_expansion (ofRealSchwartz f)).map
    (SchwartzMap.postcompCLM Complex.reCLM) (SchwartzMap.postcompCLM Complex.reCLM).continuous
  rw [show SchwartzMap.postcompCLM Complex.reCLM (ofRealSchwartz f) = f by
    rw [← reSchwartz_def, reSchwartz_ofRealSchwartz]] at hmap
  refine hmap.congr_fun fun α ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hermiteCoeff_ofRealSchwartz, ← ofRealSchwartz_hermiteSchwartz3]
  ext x; simp only [SchwartzMap.postcompCLM_apply, smul_apply, ofRealSchwartz_apply,
    Complex.reCLM_apply, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Unconditional Schwartz-space Hermite expansion of `ϕ = w.2.1`. -/
theorem hasSum_hermiteSchwartz3_phi (w : BirkhoffPhaseSpace Space3) :
    HasSum (fun α : Fin 3 → ℕ ↦
      (∫ x : Space3, hermiteSchwartz3 α x * w.2.1 x) • hermiteSchwartz3 α) w.2.1 :=
  hasSum_hermiteSchwartz3_real w.2.1

/-- Unconditional Schwartz-space Hermite expansion of `p_ϕ = w.2.2`. -/
theorem hasSum_hermiteSchwartz3_pPhi (w : BirkhoffPhaseSpace Space3) :
    HasSum (fun α : Fin 3 → ℕ ↦
      (∫ x : Space3, hermiteSchwartz3 α x * w.2.2 x) • hermiteSchwartz3 α) w.2.2 :=
  hasSum_hermiteSchwartz3_real w.2.2

private theorem hasSum_norm_sq_hermiteCoeff (ψ : 𝓢(Space3, ℂ)) :
    HasSum (fun α : Fin 3 → ℕ ↦ ‖SchwartzMap.hermiteCoeffCLM 3 α ψ‖ ^ 2)
      (∫ x : Space3, ‖ψ x‖ ^ 2) := by
  let L : 𝓢(Space3, ℂ) →L[ℂ] ℂ :=
    (SchwartzMap.integralCLM ℂ (volume : Measure Space3)).comp
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (conjSchwartz ψ).hasTemperateGrowth)
  have hmap := (SchwartzMap.hasSum_hermite_expansion ψ).map L L.continuous
  have hL : ∀ g : 𝓢(Space3, ℂ), L g = ∫ x : Space3, g x * star (ψ x) := fun g ↦ by
    simp [L, SchwartzMap.integralCLM_apply, SchwartzMap.bilinLeftCLM_apply]
  have hterm : ∀ α : Fin 3 → ℕ,
      L (SchwartzMap.hermiteCoeffCLM 3 α ψ • SchwartzMap.hermitePiSchwartz 3 α) =
        ((‖SchwartzMap.hermiteCoeffCLM 3 α ψ‖ ^ 2 : ℝ) : ℂ) := fun α ↦ by
    rw [map_smul, hL, smul_eq_mul]
    have hconj : ∫ x : Space3, SchwartzMap.hermitePiSchwartz 3 α x * star (ψ x) =
        star (SchwartzMap.hermiteCoeffCLM 3 α ψ) := by
      rw [SchwartzMap.hermiteCoeffCLM_apply]
      have hint := integrable_mul_schwartz (SchwartzMap.hermitePiSchwartz 3 α) ψ
      simp_rw [show ∀ x : Space3, SchwartzMap.hermitePiSchwartz 3 α x * star (ψ x) =
          Complex.conjCLE.toContinuousLinearMap
            (SchwartzMap.hermitePiSchwartz 3 α x * ψ x) from fun x ↦ by
        rw [← ofRealSchwartz_hermiteSchwartz3]; simp]
      rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]; rfl
    rw [hconj, Complex.star_def, Complex.mul_conj']; norm_cast
  have hrhs : L ψ = ((∫ x : Space3, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hL, show (fun x : Space3 ↦ ψ x * star (ψ x)) = fun x ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ) by
      ext x; rw [Complex.star_def, Complex.mul_conj']; norm_cast, integral_complex_ofReal]
  rw [Function.comp_def] at hmap; simp_rw [hterm] at hmap; rw [hrhs] at hmap
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    hmap.map Complex.reCLM Complex.reCLM.continuous

/-- Full `L²(ℝ³)` Parseval identity for `kgwH0` on `BirkhoffPhaseSpace Space3`. -/
theorem tsum_hermite_parseval_kgwH0 (w : BirkhoffPhaseSpace Space3) :
    let z : (Fin 3 → ℕ) → ℂ := fun α ↦ SchwartzMap.hermiteCoeffCLM 3 α w.1
    let p : (Fin 3 → ℕ) → ℝ := fun α ↦ ∫ x : Space3, hermiteSchwartz3 α x * w.2.2 x
    Summable (fun α ↦ ‖z α‖ ^ 2) ∧ Summable (fun α ↦ (p α) ^ 2 / 2) ∧
      ((((∑' α, ‖z α‖ ^ 2) + ∑' α, (p α) ^ 2 / 2 : ℝ) : ℂ) = kgwH0 w) := by
  intro z p
  have hz : HasSum (fun α ↦ ‖z α‖ ^ 2) (∫ x : Space3, ‖w.1 x‖ ^ 2) :=
    hasSum_norm_sq_hermiteCoeff w.1
  have hp_raw := hasSum_norm_sq_hermiteCoeff (ofRealSchwartz w.2.2)
  have hp_coeff : ∀ α : Fin 3 → ℕ,
      ‖SchwartzMap.hermiteCoeffCLM 3 α (ofRealSchwartz w.2.2)‖ ^ 2 = (p α) ^ 2 := fun α ↦ by
    rw [hermiteCoeff_ofRealSchwartz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hp_coeff, ofRealSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp_raw
  have hp : HasSum (fun α ↦ (p α) ^ 2 / 2) ((1 / 2) * ∫ x : Space3, (w.2.2 x) ^ 2) := by
    simpa [div_eq_inv_mul, one_div] using hp_raw.mul_left (1 / 2 : ℝ)
  refine ⟨hz.summable, hp.summable, ?_⟩
  rw [hz.tsum_eq, hp.tsum_eq, kgwH0_def, kgwH_eq_integral_norm_sq, kgwK_def,
    integral_complex_ofReal, show (fun x : Space3 ↦ (w.2.2 x : ℂ) * (w.2.2 x : ℂ)) =
      fun x : Space3 ↦ (((w.2.2 x) ^ 2 : ℝ) : ℂ) by ext x; push_cast; ring,
    integral_complex_ofReal]
  push_cast; ring

/-- Three-dimensional Hermite Gaussian ground state `φ_0 : 𝓢(Space3, ℝ)`. -/
def hermiteGroundState3 : 𝓢(Space3, ℝ) := hermiteSchwartz3 0

/-- Unit `L²` normalization `∫ φ_0(x)² d³x = 1`. -/
theorem integral_hermiteGroundState3_sq : ∫ x : Space3, (hermiteGroundState3 x) ^ 2 = 1 := by
  simpa [hermiteGroundState3, sq] using isOrthonormalSchwartzFamily_hermiteSchwartz3.1 0

/-- Pointwise positivity of the 3D Hermite ground state at the origin: `0 < φ_0(0)`. -/
theorem hermiteGroundState3_zero_pos : 0 < hermiteGroundState3 0 := by
  rw [hermiteGroundState3, hermiteSchwartz3_apply]
  refine Finset.prod_pos fun _ _ ↦ ?_
  simp only [Pi.zero_apply, TauCeti.hermiteFunction_zero]; positivity

end ModeExpansions

/-! ### Smooth Compactly Supported Profile and Newtonian Potential Witness on `Space3` -/

section NewtonianWitness

private def rawBump3 : ContDiffBump (0 : Space3) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private theorem integral_rawBump3_sq_pos : 0 < ∫ x : Space3, (rawBump3 x) ^ 2 := by
  have hcs : HasCompactSupport (fun x : Space3 ↦ (rawBump3 x) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2) fun _ hx ↦
      Metric.ball_subset_closedBall (rawBump3.support_eq ▸ (pow_ne_zero_iff two_ne_zero).mp hx)
  have hint : Integrable (fun x : Space3 ↦ (rawBump3 x) ^ 2) :=
    (rawBump3.continuous.pow 2).integrable_of_hasCompactSupport hcs
  have hball : volume.real (Metric.ball (0 : Space3) 1) ≤
      ∫ x in Metric.ball (0 : Space3) 1, (rawBump3 x) ^ 2 := by
    rw [← mul_one (volume.real (Metric.ball (0 : Space3) 1)), ← smul_eq_mul,
      ← setIntegral_const (1 : ℝ)]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hint.integrableOn measurableSet_ball fun x hx ↦ by
        rw [rawBump3.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_pow]
  exact (TauCeti.volume_real_unitBall_pos 3).trans_le
    (hball.trans (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)))

/-- Smooth compactly supported radial profile on `Space3` normalized to unit `L²` norm. -/
def normalizedBump3 (x : Space3) : ℝ :=
  (Real.sqrt (∫ y : Space3, (rawBump3 y) ^ 2))⁻¹ * rawBump3 x

/-- `C^∞` smoothness of `normalizedBump3` on `Space3`. -/
theorem contDiff_normalizedBump3 : ContDiff ℝ (⊤ : ℕ∞) normalizedBump3 :=
  contDiff_const.mul (rawBump3.contDiff (n := (⊤ : ℕ∞)))

private theorem support_normalizedBump3_subset :
    Function.support normalizedBump3 ⊆ Metric.closedBall (0 : Space3) 2 := fun _ hx ↦
  Metric.ball_subset_closedBall (rawBump3.support_eq ▸ right_ne_zero_of_mul hx)

/-- Compact support of `normalizedBump3` on `Space3`. -/
theorem hasCompactSupport_normalizedBump3 : HasCompactSupport normalizedBump3 :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2)
    support_normalizedBump3_subset

/-- Unit `L²` normalization `∫ normalizedBump3(x)² d³x = 1`. -/
theorem integral_normalizedBump3_sq : ∫ x : Space3, (normalizedBump3 x) ^ 2 = 1 := by
  have hI : 0 < ∫ y : Space3, (rawBump3 y) ^ 2 := integral_rawBump3_sq_pos
  have hpt : (fun x : Space3 ↦ (normalizedBump3 x) ^ 2) =
      fun x ↦ (∫ y : Space3, (rawBump3 y) ^ 2)⁻¹ * (rawBump3 x) ^ 2 := funext fun x ↦ by
    rw [normalizedBump3, mul_pow, inv_pow, Real.sq_sqrt hI.le]
  rw [hpt, integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- Strict positivity of `normalizedBump3` at the origin: `0 < normalizedBump3 0`. -/
theorem normalizedBump3_zero_pos : 0 < normalizedBump3 0 := by
  rw [normalizedBump3, rawBump3.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
    mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr integral_rawBump3_sq_pos)

/-- Concrete `Space3` Newtonian potential `ϕ₀ = Δ⁻¹(normalizedBump3²)` satisfying `C^∞`
smoothness, decay `ϕ₀(x) → 0` as `‖x‖ → ∞`, and Poisson's equation `Δϕ₀ = normalizedBump3²`. -/
theorem newtonianPotential_normalizedBump3_sq_spec :
    let ϕ₀ : Space3 → ℝ :=
      KineticTransport.newtonianPotential 3 (fun x ↦ (normalizedBump3 x) ^ 2)
    ContDiff ℝ (⊤ : ℕ∞) ϕ₀ ∧ Tendsto ϕ₀ (Filter.cocompact Space3) (𝓝 0) ∧
      ∀ x : Space3, Δ ϕ₀ x = (normalizedBump3 x) ^ 2 := by
  intro ϕ₀
  let ρ : Space3 → ℝ := fun x ↦ (normalizedBump3 x) ^ 2
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := contDiff_normalizedBump3.pow 2
  have hρ_sub : Function.support ρ ⊆ Metric.closedBall (0 : Space3) 2 := fun _ hx ↦
    support_normalizedBump3_subset (pow_ne_zero_iff two_ne_zero |>.mp hx)
  have hρ_cs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2) hρ_sub
  have hρ_int : Integrable ρ := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
  refine ⟨KineticTransport.contDiff_newtonianPotential hρ_cd hρ_cs, ?_, fun x ↦
    congrFun (KineticTransport.laplacian_newtonianPotential_eq (by decide)
      (hρ_cd.of_le (by simp)) hρ_cs) x⟩
  let C : ℝ := ((3 : ℝ) * ((3 : ℝ) - 2) * volume.real (Metric.ball (0 : Space3) 1))⁻¹
  let M : ℝ := ∫ t : Space3, |ρ t|
  have h_sub : Tendsto (fun x : Space3 ↦ ‖x‖ - 2) (Filter.cocompact Space3) atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (Filter.cocompact Space3) (-2 : ℝ) tendsto_norm_cocompact_atTop
  have h_lim : Tendsto (fun x : Space3 ↦ C * (‖x‖ - 2)⁻¹ * M)
      (Filter.cocompact Space3) (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp h_sub).const_mul C).mul_const M
  refine squeeze_zero_norm' ?_ h_lim
  filter_upwards [Filter.tendsto_atTop.mp tendsto_norm_cocompact_atTop 3] with x hx
  have hbound := KineticTransport.abs_newtonianPotential_le_of_support (d := 3) (by decide)
    hρ_int hρ_sub (by linarith : (2 : ℝ) < ‖x‖)
  rw [show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one] at hbound
  rwa [Real.norm_eq_abs]

end NewtonianWitness

end Papers.arxiv_2504_20576
