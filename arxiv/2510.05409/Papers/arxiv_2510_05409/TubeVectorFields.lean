module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2510_05409.SolvabilityAndTube

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl

/-!
# Phase Conjugation, Constant-Coefficient Normal Form, and Circle-Fourier Bridge

This module formalizes the product unitary dual skeleton, zero-mean phase primitive,
constant-coefficient normal form `Y_0 = \partial_t + a_0 X`, and smooth `2\pi`-periodic
circle-Fourier convolution/multiplier toolkit for Section 5 of
Dattori da Silva and Pedroso Kowacs (`arXiv:2510.05409v1`):

* `tubeProductModel`, `tubeLaplacianEig`: unitary dual `\mathbb{Z} \times \widehat{G}` on
  `\mathbb{T}^1 \times G` with Laplace--Beltrami eigenvalue `k^2 + \nu_\xi`.
* `tubeCircleMean`, `tubeCircleVar`, `tubePhasePrim`, `tubePhaseExp`: circle mean `a_0`,
  sup-norm variance `\mathrm{var}(a)`, `2\pi`-periodic primitive `A(t)`, smoothness
  `contDiff_tubePhasePrim`, and oscillatory phase `e^{-i w A(t)}`.
* `tubeSymbolY0`, `tubeMultiplierY0`, `theo_poincare_tube_Y0_iff`: constant-coefficient
  characterization on `\mathbb{T}^1 \times G` (incorporating the non-vanishing filter
  `k + a_0 \mu_r(\xi) \ne 0` from `main.tex:1118–1121`).
* `circleFourierCoeff`, `circleConvSeq`, `circleFourierCoeff_tubePhaseExp_rapid_decay`,
  `circleFourierCoeff_mul_conv`, `tsum_circleConvSeq_inner_unitary`,
  `tsum_norm_sq_circleConvSeq_le`: rapid-decay bounds uniform in polynomial powers of
  `1 + |w|`, discrete convolution algebra, `\ell^2(\mathbb{Z})` unitarity, and
  `L^\infty`-multiplier bounds.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped InnerProductSpace BigOperators ENNReal ContDiff

namespace Papers.arxiv_2510_05409

/-! ### 1. Product unitary dual skeleton on $\mathbb{T}^1 \times G$ -/

section ProductSkeleton

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  (models : ι → TauCeti.IrrepModel ℂ G)

/-- Continuous representation `(t, x) \mapsto e^{i k t} \xi(x)` on `\mathbb{T}^1 \times G`. -/
noncomputable def tubeProductRep (p : ℤ × ι) :
    ContRepresentation ℂ (CircleGroup × G) (EuclideanSpace ℂ (Fin (models p.2).dim)) where
  toMonoidHom :=
    { toFun := fun tx =>
        (TauCeti.fourierChar (2 * Real.pi) p.1 tx.1 : ℂ) • (models p.2).rep tx.2
      map_one' := ContinuousLinearMap.ext fun v => by simp
      map_mul' := fun tx₁ tx₂ => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }

theorem continuous_tubeProductRep (p : ℤ × ι) : Continuous (tubeProductRep models p) := by
  have hc1 : Continuous fun tx : CircleGroup × G =>
      (TauCeti.fourierChar (2 * Real.pi) p.1 tx.1 : ℂ) :=
    (TauCeti.continuous_coe_fourierChar (2 * Real.pi) p.1).comp continuous_fst
  have hc2 : Continuous fun tx : CircleGroup × G => (models p.2).rep tx.2 :=
    (models p.2).continuous_rep.comp continuous_snd
  exact hc1.smul hc2

theorem isUnitary_tubeProductRep (p : ℤ × ι) :
    ContRepresentation.IsUnitary (tubeProductRep models p) := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro tx v
  change ‖((TauCeti.fourierChar (2 * Real.pi) p.1 tx.1 : ℂ) • (models p.2).rep tx.2) v‖ = ‖v‖
  rw [smul_apply, norm_smul, TauCeti.coe_fourierChar, fourier_apply, Circle.norm_coe, one_mul]
  have hU := (models p.2).isUnitary
  rw [ContRepresentation.isUnitary_iff_norm_map] at hU
  exact hU tx.2 v

theorem isIrreducible_tubeProductRep (p : ℤ × ι) :
    Representation.IsIrreducible (tubeProductRep models p).toRepresentation := by
  have : Nonempty (Fin (models p.2).dim) := ⟨⟨0, (models p.2).dim_pos⟩⟩
  refine ⟨fun W => ?_⟩
  let W' : Subrepresentation (models p.2).rep.toRepresentation :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun g v hv => by
        have h1g := W.apply_mem_toSubmodule (1, g) hv
        have heq : (tubeProductRep models p (1, g)) v = ((models p.2).rep g) v := by
          change ((TauCeti.fourierChar (2 * Real.pi) p.1 (1 : CircleGroup) : ℂ) •
            (models p.2).rep g) v = ((models p.2).rep g) v
          simp
        change ((models p.2).rep g) v ∈ W
        rwa [← heq] }
  rcases (models p.2).isIrreducible.eq_bot_or_eq_top W' with hbot | htop
  · left; ext v; change v ∈ W'.toSubmodule ↔ v ∈ (⊥ : Submodule _ _)
    rw [congrArg Subrepresentation.toSubmodule hbot]; rfl
  · right; ext v; change v ∈ W'.toSubmodule ↔ v ∈ (⊤ : Submodule _ _)
    rw [congrArg Subrepresentation.toSubmodule htop]; rfl

/-- Irreducible unitary representation `(k, [\xi]) \in \mathbb{Z} \times \widehat{G}` on
`\mathbb{T}^1 \times G`, acting by `(t, x) \mapsto e^{i k t} \xi(x)`. -/
@[expose]
noncomputable def tubeProductModel (p : ℤ × ι) : TauCeti.IrrepModel ℂ (CircleGroup × G) where
  dim := (models p.2).dim
  rep := tubeProductRep models p
  continuous_rep := continuous_tubeProductRep models p
  isUnitary := isUnitary_tubeProductRep models p
  isIrreducible := isIrreducible_tubeProductRep models p

@[scoped simp]
theorem tubeProductModel_dim (p : ℤ × ι) :
    (tubeProductModel models p).dim = (models p.2).dim := (rfl)

/-- Laplace--Beltrami eigenvalue `k^2 + \nu_\xi` on `\mathbb{T}^1 \times G`. -/
def tubeLaplacianEig (ν : ι → ℝ) (p : ℤ × ι) : ℝ := (p.1 : ℝ) ^ 2 + ν p.2

theorem tubeLaplacianEig_def (ν : ι → ℝ) (p : ℤ × ι) :
    tubeLaplacianEig ν p = (p.1 : ℝ) ^ 2 + ν p.2 := (rfl)

theorem tubeLaplacianEig_nonneg {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (p : ℤ × ι) :
    0 ≤ tubeLaplacianEig ν p := add_nonneg (sq_nonneg _) (hν p.2)

theorem laplacianWeight_tube_le_add {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (p : ℤ × ι) :
    laplacianWeight (tubeLaplacianEig ν p) ≤ |(p.1 : ℝ)| + laplacianWeight (ν p.2) := by
  rw [laplacianWeight_def, tubeLaplacianEig, laplacianWeight_def]
  have hrhs_nonneg : 0 ≤ |(p.1 : ℝ)| + Real.sqrt (1 + ν p.2) :=
    add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hrhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have hsq : Real.sqrt (1 + ν p.2) ^ 2 = 1 + ν p.2 := Real.sq_sqrt (by linarith [hν p.2])
  have habs_sq : |(p.1 : ℝ)| ^ 2 = (p.1 : ℝ) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (p.1 : ℝ), Real.sqrt_nonneg (1 + ν p.2)]

theorem add_le_two_mul_laplacianWeight_tube {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (p : ℤ × ι) :
    |(p.1 : ℝ)| + laplacianWeight (ν p.2) ≤ 2 * laplacianWeight (tubeLaplacianEig ν p) := by
  rw [laplacianWeight_def, laplacianWeight_def, tubeLaplacianEig]
  have h1 : |(p.1 : ℝ)| ≤ Real.sqrt (1 + ((p.1 : ℝ) ^ 2 + ν p.2)) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [hν p.2])
  have h2 : Real.sqrt (1 + ν p.2) ≤ Real.sqrt (1 + ((p.1 : ℝ) ^ 2 + ν p.2)) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1 : ℝ)])
  linarith

end ProductSkeleton

/-! ### 2. Phase primitive and oscillatory conjugation factors on $\mathbb{T}^1$ -/

section TubePhaseFunctions

/-- Mean `a_0 = \frac{1}{2\pi} \int_0^{2\pi} a(t)\,dt` of a `2\pi`-periodic function. -/
noncomputable def tubeCircleMean (a : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), a t

theorem tubeCircleMean_def (a : ℝ → ℝ) :
    tubeCircleMean a = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), a t := (rfl)

/-- Variance `\mathrm{var}(a) = \sup_{0 \le s \le 2\pi} (a(s) - a_0)^2`. -/
noncomputable def tubeCircleVar (a : ℝ → ℝ) : ℝ :=
  sSup ((fun s => (a s - tubeCircleMean a) ^ 2) '' Set.Icc 0 (2 * Real.pi))

theorem tubeCircleVar_def (a : ℝ → ℝ) :
    tubeCircleVar a =
      sSup ((fun s => (a s - tubeCircleMean a) ^ 2) '' Set.Icc 0 (2 * Real.pi)) := (rfl)

/-- Zero-mean primitive `A(t) = \int_0^t a(\tau)\,d\tau - a_0 t`. -/
noncomputable def tubePhasePrim (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..t, a τ) - tubeCircleMean a * t

theorem tubeCircleVar_nonneg (a : ℝ → ℝ) : 0 ≤ tubeCircleVar a :=
  Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact sq_nonneg _)

theorem sq_sub_mean_le_tubeCircleVar {a : ℝ → ℝ} (ha : Continuous a)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (2 * Real.pi)) :
    (a s - tubeCircleMean a) ^ 2 ≤ tubeCircleVar a := by
  have hbdd : BddAbove ((fun t => (a t - tubeCircleMean a) ^ 2) '' Set.Icc 0 (2 * Real.pi)) :=
    (isCompact_Icc.image ((ha.sub continuous_const).pow 2)).bddAbove
  exact le_csSup hbdd ⟨s, hs, rfl⟩

theorem hasDerivAt_tubePhasePrim {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (tubePhasePrim a) (a t - tubeCircleMean a) t := by
  have h1 : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, a τ) (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter volume (nhds t)) ha.continuousAt
  have h2 : HasDerivAt (fun u => tubeCircleMean a * u) (tubeCircleMean a) t := by
    simpa using (hasDerivAt_id t).const_mul (tubeCircleMean a)
  exact h1.sub h2

theorem contDiff_tubePhasePrim {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (tubePhasePrim a) := by
  rw [contDiff_infty_iff_deriv]
  have hdiff : Differentiable ℝ (tubePhasePrim a) :=
    fun t => (hasDerivAt_tubePhasePrim ha.continuous t).differentiableAt
  have hderiv : deriv (tubePhasePrim a) = fun t => a t - tubeCircleMean a :=
    funext fun t => (hasDerivAt_tubePhasePrim ha.continuous t).deriv
  exact ⟨hdiff, hderiv ▸ ha.sub contDiff_const⟩

theorem tubePhasePrim_periodic {a : ℝ → ℝ} (ha : Continuous a)
    (ha_per : Function.Periodic a (2 * Real.pi)) :
    Function.Periodic (tubePhasePrim a) (2 * Real.pi) := by
  intro t
  dsimp only [tubePhasePrim]
  have hsplit : (∫ τ in (0 : ℝ)..(t + 2 * Real.pi), a τ) =
      (∫ τ in (0 : ℝ)..t, a τ) + ∫ τ in t..(t + 2 * Real.pi), a τ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (ha.intervalIntegrable 0 t) (ha.intervalIntegrable t (t + 2 * Real.pi))).symm
  have hshift : (∫ τ in t..(t + 2 * Real.pi), a τ) = ∫ τ in (0 : ℝ)..(2 * Real.pi), a τ := by
    simpa using ha_per.intervalIntegral_add_eq t 0
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hsplit, hshift]
  dsimp only [tubeCircleMean]
  field_simp [hpi_ne]
  ring

theorem tubeCircleMean_neg (a : ℝ → ℝ) : tubeCircleMean (-a) = -tubeCircleMean a := by
  simp only [tubeCircleMean, Pi.neg_apply, intervalIntegral.integral_neg]; ring

theorem tubeCircleVar_neg (a : ℝ → ℝ) : tubeCircleVar (-a) = tubeCircleVar a := by
  simp only [tubeCircleVar, Pi.neg_apply, tubeCircleMean_neg]
  congr 1; ext y; simp only [Set.mem_image]
  constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by ring⟩

theorem tubePhasePrim_neg (a : ℝ → ℝ) (t : ℝ) :
    tubePhasePrim (-a) t = -tubePhasePrim a t := by
  simp only [tubePhasePrim, Pi.neg_apply, intervalIntegral.integral_neg, tubeCircleMean_neg]
  ring

/-- Oscillatory phase factor `e_w(t) = \exp(-i w A(t))` on `\mathbb{T}^1`. -/
noncomputable def tubePhaseExp (a : ℝ → ℝ) (w : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (w : ℂ) * (tubePhasePrim a t : ℂ))

theorem tubePhaseExp_def (a : ℝ → ℝ) (w : ℝ) (t : ℝ) :
    tubePhaseExp a w t = Complex.exp (-Complex.I * (w : ℂ) * (tubePhasePrim a t : ℂ)) := (rfl)

theorem tubePhaseExp_neg_coeff (a : ℝ → ℝ) (w : ℝ) (t : ℝ) :
    tubePhaseExp (-a) w t = Complex.exp (Complex.I * (w : ℂ) * (tubePhasePrim a t : ℂ)) := by
  simp only [tubePhaseExp, tubePhasePrim_neg, Complex.ofReal_neg]
  congr 1; ring

theorem tubePhaseExp_neg_freq (a : ℝ → ℝ) (w : ℝ) (t : ℝ) :
    tubePhaseExp a (-w) t = tubePhaseExp (-a) w t := by
  rw [tubePhaseExp, tubePhaseExp_neg_coeff, Complex.ofReal_neg]
  congr 1; ring

theorem tubePhaseExp_zero_freq (a : ℝ → ℝ) (t : ℝ) :
    tubePhaseExp a 0 t = 1 := by
  simp [tubePhaseExp]

theorem norm_tubePhaseExp (a : ℝ → ℝ) (w : ℝ) (t : ℝ) :
    ‖tubePhaseExp a w t‖ = 1 := by
  rw [tubePhaseExp, show -Complex.I * (w : ℂ) * (tubePhasePrim a t : ℂ) =
      ((-(w * tubePhasePrim a t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem star_tubePhaseExp (a : ℝ → ℝ) (w : ℝ) (t : ℝ) :
    star (tubePhaseExp a w t) = tubePhaseExp (-a) w t := by
  rw [tubePhaseExp, tubePhaseExp_neg_coeff, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal]

theorem tubePhaseExp_mul_neg (a : ℝ → ℝ) (w : ℝ) (t : ℝ) :
    tubePhaseExp (-a) w t * tubePhaseExp a w t = 1 := by
  rw [tubePhaseExp_neg_coeff, tubePhaseExp, ← Complex.exp_add]
  have h0 : Complex.I * (w : ℂ) * (tubePhasePrim a t : ℂ) +
      (-Complex.I * (w : ℂ) * (tubePhasePrim a t : ℂ)) = 0 := by ring
  rw [h0, Complex.exp_zero]

theorem tubePhaseExp_periodic {a : ℝ → ℝ} (ha : Continuous a)
    (ha_per : Function.Periodic a (2 * Real.pi)) (w : ℝ) :
    Function.Periodic (tubePhaseExp a w) (2 * Real.pi) := fun t => by
  simp only [tubePhaseExp, tubePhasePrim_periodic ha ha_per t]

theorem hasDerivAt_tubePhaseExp {a : ℝ → ℝ} (ha : Continuous a) (w : ℝ) (t : ℝ) :
    HasDerivAt (tubePhaseExp a w)
      (-Complex.I * (w : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ) * tubePhaseExp a w t) t := by
  have h1 := ((hasDerivAt_tubePhasePrim ha t).ofReal_comp).const_mul (-Complex.I * (w : ℂ))
  convert h1.cexp using 1
  · ext x; simp only [tubePhaseExp]
  · simp only [tubePhaseExp]; ring

theorem contDiff_tubePhaseExp {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (w : ℝ) :
    ContDiff ℝ ∞ (tubePhaseExp a w) := by
  have hA : ContDiff ℝ ∞ fun t : ℝ => (tubePhasePrim a t : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_tubePhasePrim ha)
  exact Complex.contDiff_exp.comp (contDiff_const.mul hA)

end TubePhaseFunctions

/-! ### 3. Constant-coefficient symbol $\sigma_{Y_0}$ and characterization
(Theorem 5.1) -/

section TubeConstantCoeff

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Diagonal matrix symbol
`\sigma_{Y_0}(k, \xi) = i k \mathrm{Id}_{d_\xi} + a_0 \sigma_X(\xi)` (Eq. (5.4))
of the averaged tube vector field `Y_0 = \partial_t + a_0 X` on `\mathbb{T}^1 \times G`. -/
noncomputable def tubeSymbolY0 (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) (p : ℤ × ι) :
    Matrix (Fin (tubeProductModel models p).dim) (Fin (tubeProductModel models p).dim) ℂ :=
  Matrix.diagonal fun r =>
    Complex.I *
      ((p.1 : ℂ) + (a₀ : ℂ) * (μ p.2 ⟨r.1, by rw [← tubeProductModel_dim models p]; exact r.2⟩ : ℂ))

theorem tubeSymbolY0_def (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) (p : ℤ × ι) :
    tubeSymbolY0 (models := models) a₀ μ p = Matrix.diagonal fun r =>
      Complex.I * ((p.1 : ℂ) +
        (a₀ : ℂ) * (μ p.2 ⟨r.1, by rw [← tubeProductModel_dim models p]; exact r.2⟩ : ℂ)) := (rfl)

private theorem toEuclideanLin_tubeSymbolY0_apply (a₀ : ℝ)
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) (p : ℤ × ι)
    (v : EuclideanSpace ℂ (Fin (tubeProductModel models p).dim))
    (r : Fin (tubeProductModel models p).dim) :
    Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p) v r =
      Complex.I *
        ((p.1 : ℂ) +
          (a₀ : ℂ) * (μ p.2 ⟨r.1, by rw [← tubeProductModel_dim models p]; exact r.2⟩ : ℂ)) *
        v r := by
  simp only [tubeSymbolY0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Bundled `FourierMultiplierSymbol` of order `1` for `Y_0 = \partial_t + a_0 X` on
`\mathbb{T}^1 \times G`, whenever `\sigma_X(\xi) = \mathrm{diag}(i \mu_r(\xi))` is of
order `1` (`|\mu_r(\xi)| \le B \langle \xi \rangle`). -/
@[expose] noncomputable def tubeMultiplierY0 {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i)) :
    FourierMultiplierSymbol (tubeProductModel models) (tubeLaplacianEig ν) 1 where
  symbol := tubeSymbolY0 a₀ μ
  bound := by
    obtain ⟨B, hB, hμ⟩ := hμ_bound
    let C : ℝ := (1 + |a₀| * B) * 2
    have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨C, by dsimp only [C]; positivity, fun p => ?_⟩
    have hw_pos : 0 ≤ laplacianWeight (tubeLaplacianEig ν p) :=
      (laplacianWeight_pos (tubeLaplacianEig_nonneg hν p)).le
    rw [Real.rpow_one, ContinuousLinearMap.opNorm_le_iff (mul_nonneg hC_nonneg hw_pos)]
    intro v
    have hnorm_sq :
        ‖(Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p)).toContinuousLinearMap v‖ ^ 2 ≤
          (C * laplacianWeight (tubeLaplacianEig ν p)) ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_tubeSymbolY0_apply]
      simp only [norm_mul, Complex.norm_I, one_mul]
      let r0 : Fin (models p.2).dim := ⟨r.1, by rw [← tubeProductModel_dim models p]; exact r.2⟩
      have hcast : ((p.1 : ℂ) + (a₀ : ℂ) * (μ p.2 r0 : ℂ)) =
          (((p.1 : ℝ) + a₀ * μ p.2 r0 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
      rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (mul_nonneg hC_nonneg hw_pos)]
      have hw_two := add_le_two_mul_laplacianWeight_tube hν p
      have htri : |(p.1 : ℝ) + a₀ * μ p.2 r0| ≤ |(p.1 : ℝ)| + |a₀| * |μ p.2 r0| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul])
      have hstep1 : |(p.1 : ℝ)| + |a₀| * |μ p.2 r0| ≤
          |(p.1 : ℝ)| + |a₀| * (B * laplacianWeight (ν p.2)) := by
        have := hμ p.2 r0; gcongr
      have hlin : |(p.1 : ℝ)| + |a₀| * (B * laplacianWeight (ν p.2)) ≤
          (1 + |a₀| * B) * (|(p.1 : ℝ)| + laplacianWeight (ν p.2)) := by
        have : 0 ≤ |a₀| * B * |(p.1 : ℝ)| := by positivity
        linarith [(laplacianWeight_pos (hν p.2)).le]
      have hmul_two :
          (1 + |a₀| * B) * (|(p.1 : ℝ)| + laplacianWeight (ν p.2)) ≤
            C * laplacianWeight (tubeLaplacianEig ν p) := by
        dsimp only [C]
        exact (mul_le_mul_of_nonneg_left hw_two (by positivity)).trans_eq (by ring)
      exact htri.trans (hstep1.trans (hlin.trans hmul_two))
    have hrhs_nonneg : 0 ≤ C * laplacianWeight (tubeLaplacianEig ν p) * ‖v‖ :=
      mul_nonneg (mul_nonneg hC_nonneg hw_pos) (norm_nonneg v)
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p)).toContinuousLinearMap v)]

theorem tubeMultiplierY0_def {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i)) :
    (tubeMultiplierY0 (models := models) hν a₀ μ hμ_bound).symbol = tubeSymbolY0 a₀ μ := (rfl)

/-- Smallest positive singular value of the diagonal matrix `\sigma_{Y_0}(k, i)` equals the
minimum of `|k + a_0 \mu_r(i)|` over all nonzero modes `r` with `k + a_0 \mu_r(i) \ne 0`. -/
theorem tubeSymbolY0_smallestPosSingularValue_ge_iff (a₀ : ℝ)
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) (p : ℤ × ι) (M : ℝ) (hM : 0 < M) :
    (tubeSymbolY0 a₀ μ p ≠ 0 → M ≤ smallestPosSingularValue (tubeSymbolY0 a₀ μ p)) ↔
      ∀ r : Fin (models p.2).dim, (p.1 : ℝ) + a₀ * μ p.2 r ≠ 0 →
        M ≤ |(p.1 : ℝ) + a₀ * μ p.2 r| := by
  let d : ℕ := (tubeProductModel models p).dim
  have hd_eq : d = (models p.2).dim := tubeProductModel_dim models p
  constructor
  · intro h r hr
    let r' : Fin d := ⟨r.1, by rw [hd_eq]; exact r.2⟩
    have hr'_eq : (⟨r'.1, by rw [← tubeProductModel_dim models p]; exact r'.2⟩ :
        Fin (models p.2).dim) = r := Fin.ext rfl
    have hdiag_ne :
        Complex.I *
          ((p.1 : ℂ) +
            (a₀ : ℂ) * (μ p.2 ⟨r'.1, by rw [← tubeProductModel_dim models p]; exact r'.2⟩ : ℂ)) ≠
          0 := by
      rw [hr'_eq]
      exact mul_ne_zero Complex.I_ne_zero fun h0 => hr (by exact_mod_cast h0)
    have hσ_ne : tubeSymbolY0 a₀ μ p ≠ 0 := fun h0 => by
      have h0r : tubeSymbolY0 a₀ μ p r' r' = 0 := congrFun (congrFun h0 r') r'
      rw [tubeSymbolY0, Matrix.diagonal_apply_eq] at h0r
      exact hdiag_ne h0r
    have hsv := h hσ_ne
    have hsingle_eq : ∀ b : Fin (tubeProductModel models p).dim,
        (EuclideanSpace.single r' (1 : ℂ) :
          EuclideanSpace ℂ (Fin (tubeProductModel models p).dim)) b =
          if b = r' then 1 else 0 := fun b => by
      rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    have happly := smallestPosSingularValue_mul_norm_le_of_mem_orthKer hσ_ne
      (v := EuclideanSpace.single r' 1) (by
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [LinearMap.mem_ker] at hw
        have hwr := congrArg (fun z : EuclideanSpace ℂ (Fin d) => z r') hw
        rw [toEuclideanLin_tubeSymbolY0_apply, PiLp.zero_apply, mul_eq_zero] at hwr
        have hwr0 : w r' = 0 := hwr.resolve_left hdiag_ne
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single r']
        · rw [hsingle_eq]; simp only [↓reduceIte, one_mul]
          exact (congrArg star hwr0).trans (star_zero ℂ)
        · intro b _ hb; rw [hsingle_eq]; simp only [hb, ↓reduceIte, zero_mul]
        · intro hr'; exact absurd (Finset.mem_univ r') hr')
    have hnorm_e : ‖(EuclideanSpace.single r' (1 : ℂ) : EuclideanSpace ℂ (Fin d))‖ = 1 := by
      have hsq1 : ‖(EuclideanSpace.single r' (1 : ℂ) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single r']
        · rw [hsingle_eq]; simp only [↓reduceIte, norm_one, one_pow]
        · intro b _ hb
          rw [hsingle_eq]
          simp only [hb, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
        · intro hr'; exact absurd (Finset.mem_univ r') hr'
      nlinarith [norm_nonneg (EuclideanSpace.single r' (1 : ℂ) : EuclideanSpace ℂ (Fin d))]
    have hnorm_Te : ‖Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p)
        (EuclideanSpace.single r' (1 : ℂ))‖ = |(p.1 : ℝ) + a₀ * μ p.2 r| := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single r']
      · rw [toEuclideanLin_tubeSymbolY0_apply, hr'_eq, hsingle_eq]
        simp only [↓reduceIte, mul_one, norm_mul, Complex.norm_I, one_mul]
        have hcast : ((p.1 : ℂ) + (a₀ : ℂ) * (μ p.2 r : ℂ)) =
            (((p.1 : ℝ) + a₀ * μ p.2 r : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
      · intro b _ hb
        rw [toEuclideanLin_tubeSymbolY0_apply, hsingle_eq]
        simp only [hb, ↓reduceIte, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · intro hr'; exact absurd (Finset.mem_univ r') hr'
    rw [hnorm_e, mul_one, hnorm_Te] at happly
    exact hsv.trans happly
  · intro h hσ_ne
    obtain ⟨v, hv_orth, hv_norm, hv_apply⟩ :=
      exists_unit_mem_orthKer_norm_apply_eq_smallestPosSingularValue (n := d) hσ_ne
    rw [← hv_apply]
    have hsq : M ^ 2 ≤ ‖Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p) v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hv_sq : ∑ r : Fin d, ‖v r‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hv_norm, one_pow]
      calc M ^ 2 = M ^ 2 * ∑ r : Fin d, ‖v r‖ ^ 2 := by rw [hv_sq, mul_one]
        _ = ∑ r : Fin d, M ^ 2 * ‖v r‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ r : Fin d, ‖Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p) v r‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            let r0 : Fin (models p.2).dim :=
              ⟨r.1, by rw [← tubeProductModel_dim models p]; exact r.2⟩
            by_cases hr0 : (p.1 : ℝ) + a₀ * μ p.2 r0 = 0
            · have hv_r : v r = 0 := by
                have her_ker : EuclideanSpace.single r (1 : ℂ) ∈
                    LinearMap.ker (Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p)) := by
                  rw [LinearMap.mem_ker]; ext b
                  rw [toEuclideanLin_tubeSymbolY0_apply, PiLp.zero_apply]
                  by_cases hbr : b = r
                  · rw [hbr, show ((p.1 : ℂ) + (a₀ : ℂ) * (μ p.2 r0 : ℂ)) = 0 by exact_mod_cast hr0]
                    simp
                  · simp [EuclideanSpace.single, hbr]
                have horth := (Submodule.mem_orthogonal _ _).mp hv_orth _ her_ker
                rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
                  Finset.sum_eq_single r] at horth
                · simpa [EuclideanSpace.single] using horth
                · intro b _ hb; simp [EuclideanSpace.single, hb]
                · intro hr'; exact absurd (Finset.mem_univ r) hr'
              simp [hv_r]
            · have hMr := h r0 hr0
              have happly_r :
                  ‖Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p) v r‖ =
                    |(p.1 : ℝ) + a₀ * μ p.2 r0| * ‖v r‖ := by
                rw [toEuclideanLin_tubeSymbolY0_apply]
                simp only [norm_mul, Complex.norm_I, one_mul]
                have hcast : ((p.1 : ℂ) + (a₀ : ℂ) * (μ p.2 r0 : ℂ)) =
                    (((p.1 : ℝ) + a₀ * μ p.2 r0 : ℝ) : ℂ) := by push_cast; rfl
                rw [hcast, Complex.norm_real, Real.norm_eq_abs]
              rw [happly_r, mul_pow]
              exact mul_le_mul_of_nonneg_right
                (sq_le_sq.mpr (by rw [abs_of_pos hM, abs_of_nonneg (abs_nonneg _)]; exact hMr))
                (sq_nonneg _)
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (tubeSymbolY0 a₀ μ p) v)]

/-- **Theorem 5.1, constant-coefficient characterization**:
Given `\delta \ge 1`, `Y_0 = \partial_t + a_0 X` satisfies the directional Poincaré inequality on
`(\ker Y_0|_{H^1(\mathbb{T}^1 \times G)})^\perp` if and only if there exists `C > 0` such that
`|k + a_0 \mu_r(\xi)| \ge C (|k| + \langle \xi \rangle)^{-(\delta - 1)}` for every
`(k, [\xi]) \in \mathbb{Z} \times \widehat{G}` and every `1 \le r \le d_\xi` with
`k + a_0 \mu_r(\xi) \ne 0`. -/
theorem theo_poincare_tube_Y0_iff {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {νMin : ℝ} (hνMin_pos : 0 < νMin) (hνMin : ∀ i ≠ i₀, νMin ≤ ν i)
    (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hZeroMode_G : μ i₀ = 0)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {δ : ℝ} (hδ : 1 ≤ δ) :
    (∃ c₀ > 0, ∀ u ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 a₀ μ),
      c₀ * (sobolevNorm (tubeLaplacianEig ν) 0 u) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) u) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (multiplierApply (tubeSymbolY0 a₀ μ) u)) ↔
    ∃ C > 0, ∀ (k : ℤ) (i : ι) (r : Fin (models i).dim),
      (k : ℝ) + a₀ * μ i r ≠ 0 →
      C * (|(k : ℝ)| + laplacianWeight (ν i)) ^ (-(δ - 1)) ≤ |(k : ℝ) + a₀ * μ i r| := by
  have hgap_tube : ∀ p ≠ ((0, i₀) : ℤ × ι), min 1 νMin ≤ tubeLaplacianEig ν p := by
    intro p hp
    by_cases hk : p.1 = 0
    · have hi : p.2 ≠ i₀ := fun hi => hp (Prod.ext hk hi)
      calc min 1 νMin ≤ νMin := min_le_right 1 νMin
        _ ≤ ν p.2 := hνMin p.2 hi
        _ ≤ (p.1 : ℝ) ^ 2 + ν p.2 := by linarith [sq_nonneg (p.1 : ℝ)]
    · have hk1 : (1 : ℤ) ≤ p.1 ^ 2 := by
        have : 1 ≤ |p.1| := Int.one_le_abs hk
        nlinarith [abs_nonneg p.1, sq_abs p.1]
      have hk1' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by exact_mod_cast hk1
      calc min 1 νMin ≤ 1 := min_le_left 1 νMin
        _ ≤ (p.1 : ℝ) ^ 2 := hk1'
        _ ≤ (p.1 : ℝ) ^ 2 + ν p.2 := by linarith [hν p.2]
  have hZeroMode_tube : (tubeMultiplierY0 hν a₀ μ hμ_bound).symbol (0, i₀) = 0 := by
    ext r s; simp [tubeMultiplierY0, tubeSymbolY0, hZeroMode_G]
  have hmult := directional_poincare_multiplier_iff (tubeLaplacianEig_nonneg hν)
    (lt_min zero_lt_one hνMin_pos) hgap_tube
    (tubeMultiplierY0 hν a₀ μ hμ_bound) le_rfl hδ (Or.inr hZeroMode_tube)
  have hsym : (tubeMultiplierY0 hν a₀ μ hμ_bound).symbol = tubeSymbolY0 a₀ μ := rfl
  simp only [hsym] at hmult
  rw [hmult]
  have hexp_nonneg : 0 ≤ δ - 1 := sub_nonneg.mpr hδ
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun k i r hr => ?_⟩
    have hw_ki_pos : 0 < laplacianWeight (tubeLaplacianEig ν (k, i)) :=
      laplacianWeight_pos (tubeLaplacianEig_nonneg hν (k, i))
    have hpos : 0 < C * laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-(δ - 1)) :=
      mul_pos hC (Real.rpow_pos_of_pos hw_ki_pos _)
    have h1 := (tubeSymbolY0_smallestPosSingularValue_ge_iff a₀ μ (k, i) _ hpos).mp
      (hbound (k, i)) r hr
    have hrpow :
        (|(k : ℝ)| + laplacianWeight (ν i)) ^ (-(δ - 1)) ≤
          laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-(δ - 1)) :=
      Real.rpow_le_rpow_of_nonpos hw_ki_pos
        (laplacianWeight_tube_le_add hν (k, i)) (neg_nonpos.mpr hexp_nonneg)
    exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans h1
  · rintro ⟨C, hC, hbound⟩
    have htwo_rpow_pos : 0 < (2 : ℝ) ^ (-(δ - 1)) := Real.rpow_pos_of_pos zero_lt_two _
    refine ⟨C * (2 : ℝ) ^ (-(δ - 1)), mul_pos hC htwo_rpow_pos, fun p => ?_⟩
    have hw_p_pos : 0 < laplacianWeight (tubeLaplacianEig ν p) :=
      laplacianWeight_pos (tubeLaplacianEig_nonneg hν p)
    have hpos : 0 < C * (2 : ℝ) ^ (-(δ - 1)) *
        laplacianWeight (tubeLaplacianEig ν p) ^ (-(δ - 1)) :=
      mul_pos (mul_pos hC htwo_rpow_pos) (Real.rpow_pos_of_pos hw_p_pos _)
    rw [tubeSymbolY0_smallestPosSingularValue_ge_iff a₀ μ p _ hpos]
    intro r hr
    have hrpow :
        ((2 : ℝ) * laplacianWeight (tubeLaplacianEig ν p)) ^ (-(δ - 1)) ≤
          (|(p.1 : ℝ)| + laplacianWeight (ν p.2)) ^ (-(δ - 1)) :=
      Real.rpow_le_rpow_of_nonpos
        (add_pos_of_nonneg_of_pos (abs_nonneg _) (laplacianWeight_pos (hν p.2)))
        (add_le_two_mul_laplacianWeight_tube hν p) (neg_nonpos.mpr hexp_nonneg)
    rw [Real.mul_rpow zero_le_two hw_p_pos.le] at hrpow
    calc C * (2 : ℝ) ^ (-(δ - 1)) * laplacianWeight (tubeLaplacianEig ν p) ^ (-(δ - 1))
        = C * ((2 : ℝ) ^ (-(δ - 1)) * laplacianWeight (tubeLaplacianEig ν p) ^ (-(δ - 1))) := by
          ring
      _ ≤ C * (|(p.1 : ℝ)| + laplacianWeight (ν p.2)) ^ (-(δ - 1)) :=
          mul_le_mul_of_nonneg_left hrpow hC.le
      _ ≤ |(p.1 : ℝ) + a₀ * μ p.2 r| := hbound p.1 p.2 r hr

/-- Contragredient involution `(k, [\xi]) \mapsto (-k, [\bar{\xi}])` on
`\mathbb{Z} \times \widehat{G}`. -/
def tubeConjIdx (conjIdx_G : ι ≃ ι) : (ℤ × ι) ≃ (ℤ × ι) where
  toFun p := (-p.1, conjIdx_G p.2)
  invFun p := (-p.1, conjIdx_G.symm p.2)
  left_inv p := Prod.ext (neg_neg p.1) (conjIdx_G.symm_apply_apply p.2)
  right_inv p := Prod.ext (neg_neg p.1) (conjIdx_G.apply_symm_apply p.2)

theorem tubeConjIdx_def (conjIdx_G : ι ≃ ι) (p : ℤ × ι) :
    tubeConjIdx conjIdx_G p = (-p.1, conjIdx_G p.2) := (rfl)

end TubeConstantCoeff

/-! ### 4. Smooth circle-Fourier coefficients, rapid decay, and discrete convolution -/

section CircleFourierBridge

local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Lift of `f : \mathbb{R} \to \mathbb{C}` from `(0, 2\pi]` to `\mathrm{AddCircle}(2\pi)`. -/
noncomputable def circleLift (f : ℝ → ℂ) : AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) 0 f

/-- `n`-th Fourier coefficient `\frac{1}{2\pi}\int_0^{2\pi} e^{-i n t} f(t)\,dt` on
`\mathbb{T}^1 = \mathbb{R} / 2\pi\mathbb{Z}`. -/
noncomputable def circleFourierCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  _root_.fourierCoeff (circleLift f) n

theorem circleLift_continuous {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Continuous (circleLift f) := by
  dsimp only [circleLift]
  exact AddCircle.liftIoc_zero_continuous (by simpa using (hper 0).symm) hf.continuousOn

theorem circleLift_mul (f g : ℝ → ℂ) (q : AddCircle (2 * Real.pi)) :
    circleLift (fun t => f t * g t) q = circleLift f q * circleLift g q := by
  simp only [circleLift, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]

theorem circleLift_star (f : ℝ → ℂ) (q : AddCircle (2 * Real.pi)) :
    circleLift (fun t => star (f t)) q = star (circleLift f q) := by
  simp only [circleLift, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]

theorem circleFourierCoeff_eq_intervalIntegral (f : ℝ → ℂ) (n : ℤ) :
    circleFourierCoeff f n =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t := by
  rw [circleFourierCoeff, _root_.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp only [one_div, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  dsimp only [circleLift]
  rw [AddCircle.liftIoc_zero_coe_apply ht]

theorem circleFourierCoeff_const (c : ℂ) (n : ℤ) :
    circleFourierCoeff (fun _ => c) n = if n = 0 then c else 0 := by
  have hc : circleLift (fun _ => c) = fun _ : AddCircle (2 * Real.pi) => c := by
    ext q; simp only [circleLift, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
  rw [circleFourierCoeff, hc, congrFun (_root_.fourierCoeff_const (T := 2 * Real.pi) c) n,
    Pi.single_apply, eq_comm]

theorem circleFourierCoeff_star (f : ℝ → ℂ) (n : ℤ) :
    circleFourierCoeff (fun t => star (f t)) (-n) = star (circleFourierCoeff f n) := by
  rw [circleFourierCoeff_eq_intervalIntegral, circleFourierCoeff_eq_intervalIntegral, neg_neg,
    Complex.star_def, map_mul]
  have hinv_star : (starRingEnd ℂ) (((2 * Real.pi : ℝ)⁻¹ : ℂ)) = ((2 * Real.pi : ℝ)⁻¹ : ℂ) := by
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hinv_star]
  congr 1
  rw [intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity), ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [map_mul, ← Complex.star_def]
  congr 1
  simp

theorem norm_circleFourierCoeff_le {f : ℝ → ℂ} (hf : Continuous f) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖f t‖ ≤ B) (n : ℤ) :
    ‖circleFourierCoeff f n‖ ≤ B := by
  rw [circleFourierCoeff_eq_intervalIntegral, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_le : ‖∫ t in (0 : ℝ)..(2 * Real.pi),
      (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t‖ ≤ B * (2 * Real.pi) := by
    have hcont : Continuous fun t : ℝ =>
        (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t :=
      ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).mul hf
    calc ‖∫ t in (0 : ℝ)..(2 * Real.pi),
            (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t‖
        ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpi.le
      _ ≤ ∫ _t in (0 : ℝ)..(2 * Real.pi), B := by
          refine intervalIntegral.integral_mono_on hpi.le
            (hcont.norm.intervalIntegrable _ _) intervalIntegrable_const fun t ht => ?_
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
          exact hB t ht
      _ = B * (2 * Real.pi) := by simp [mul_comm]
  calc (2 * Real.pi)⁻¹ *
          ‖∫ t in (0 : ℝ)..(2 * Real.pi),
            (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t‖
      ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = B := by field_simp [hpi.ne']

theorem circleFourierCoeff_deriv {f : ℝ → ℂ} (hf_diff : Differentiable ℝ f)
    (hf_cderiv : Continuous (deriv f)) (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    circleFourierCoeff (deriv f) n = Complex.I * (n : ℂ) * circleFourierCoeff f n := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hper0 : f (2 * Real.pi) = f 0 := by simpa using hper 0
  rw [circleFourierCoeff_eq_intervalIntegral, circleFourierCoeff_eq_intervalIntegral]
  by_cases hn : n = 0
  · subst hn
    simp only [neg_zero, fourier_zero, one_mul, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hf_diff x).hasDerivAt) (hf_cderiv.intervalIntegrable _ _),
      hper0, sub_self, mul_zero]
  · have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    let u : ℝ → ℂ := fun t => -(Complex.I * (n : ℂ))⁻¹ *
      (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ)
    have hu_deriv : ∀ t : ℝ,
        HasDerivAt u ((fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ)) t := fun t => by
      have hd := (hasDerivAt_fourier_neg (2 * Real.pi) n t).const_mul (-(Complex.I * (n : ℂ))⁻¹)
      convert hd using 1
      field_simp [hpi_ne, hn_ne, Complex.I_ne_zero]
      push_cast; ring
    have hu_per : u (2 * Real.pi) = u 0 := by
      dsimp only [u]; congr 2
      simp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
      (u := u) (v := f)
      (fun x _ => hu_deriv x) (fun x _ => (hf_diff x).hasDerivAt)
      (((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _)
      (hf_cderiv.intervalIntegrable _ _)
    have hbdry : u (2 * Real.pi) * f (2 * Real.pi) - u 0 * f 0 = 0 := by
      rw [hu_per, hper0, sub_self]
    have hmul_eq :
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * deriv f t) =
        Complex.I * (n : ℂ) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t := by
      have hlhs :
          (∫ t in (0 : ℝ)..(2 * Real.pi), u t * deriv f t) =
            -(Complex.I * (n : ℂ))⁻¹ *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * deriv f t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => mul_assoc _ _ _
      rw [hlhs, hbdry, zero_sub] at hibp
      have hneg := neg_eq_iff_eq_neg.mp hibp.symm
      calc (∫ t in (0 : ℝ)..(2 * Real.pi),
              (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * deriv f t)
          = (Complex.I * (n : ℂ)) * ((Complex.I * (n : ℂ))⁻¹ *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * deriv f t) := by
            rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero hn_ne), one_mul]
        _ = Complex.I * (n : ℂ) *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t := by
            have h1 : (Complex.I * (n : ℂ))⁻¹ *
                (∫ t in (0 : ℝ)..(2 * Real.pi),
                  (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * deriv f t) =
                ∫ t in (0 : ℝ)..(2 * Real.pi),
                  (fourier (-n) (t : AddCircle (2 * Real.pi)) : ℂ) * f t := by
              linear_combination -hneg
            rw [h1]
    rw [hmul_eq]; ring

private lemma periodic_deriv_of_periodic {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun t => by
  have hcomp : (fun τ => f (τ + 2 * Real.pi)) = f := funext hper
  rw [← deriv_comp_add_const f (2 * Real.pi) t, hcomp]

private lemma circleFourierCoeff_iterate_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f (2 * Real.pi)) (N : ℕ) (n : ℤ) :
    ContDiff ℝ ∞ (deriv^[N] f) ∧
    Function.Periodic (deriv^[N] f) (2 * Real.pi) ∧
    circleFourierCoeff (deriv^[N] f) n =
      (Complex.I * (n : ℂ)) ^ N * circleFourierCoeff f n := by
  induction N with
  | zero => exact ⟨hf, hper, by simp⟩
  | succ N ih =>
    obtain ⟨hcd, hp, hfc⟩ := ih
    obtain ⟨hdiff, hcd'⟩ := contDiff_infty_iff_deriv.mp hcd
    have hp' := periodic_deriv_of_periodic hp
    refine ⟨by simpa [Function.iterate_succ_apply'] using hcd',
      by simpa [Function.iterate_succ_apply'] using hp', ?_⟩
    rw [Function.iterate_succ_apply', circleFourierCoeff_deriv hdiff hcd'.continuous hp,
      hfc, pow_succ']
    ring

private lemma one_add_abs_pow_le_two_pow_mul (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) ^ N ≤ (2 : ℝ) ^ N * (1 + x ^ N) := by
  have hmax : 1 + x ≤ 2 * max 1 x := by
    rcases le_total 1 x with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (1 + x) ^ N ≤ (2 * max 1 x) ^ N := pow_le_pow_left₀ (by positivity) hmax N
    _ = (2 : ℝ) ^ N * (max 1 x) ^ N := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ N * (1 + x ^ N) := by
        gcongr
        rcases le_total 1 x with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hx N]

/-- Rapid decay of circle Fourier coefficients for any `2\pi`-periodic `C^\infty` function. -/
theorem circleFourierCoeff_rapid_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f (2 * Real.pi)) (N : ℕ) :
    ∃ K > 0, ∀ n : ℤ, ‖circleFourierCoeff f n‖ ≤ K * (1 + |(n : ℝ)|) ^ (-(N : ℝ)) := by
  obtain ⟨hcdN, _, _⟩ := circleFourierCoeff_iterate_deriv hf hper N 0
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hf.continuous.continuousOn
  obtain ⟨BN, hBN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hcdN.continuous.continuousOn
  let M : ℝ := max 1 (max B₀ 0 + max BN 0)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ N * M, by positivity, fun n => ?_⟩
  have hfcN := (circleFourierCoeff_iterate_deriv hf hper N n).2.2
  have hb0 : ‖circleFourierCoeff f n‖ ≤ max B₀ 0 :=
    norm_circleFourierCoeff_le hf.continuous (le_max_right _ _)
      (fun t ht => (hB₀ t ht).trans (le_max_left _ _)) n
  have hbN : |(n : ℝ)| ^ N * ‖circleFourierCoeff f n‖ ≤ max BN 0 := by
    have hnorm := norm_circleFourierCoeff_le hcdN.continuous (le_max_right _ _)
      (fun t ht => (hBN t ht).trans (le_max_left _ _)) n
    rwa [hfcN, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hnorm
  have hsum : (1 + |(n : ℝ)| ^ N) * ‖circleFourierCoeff f n‖ ≤ M := by
    have : 0 ≤ max B₀ 0 + max BN 0 := by positivity
    have hleM : max B₀ 0 + max BN 0 ≤ M := le_max_right _ _
    nlinarith
  have hw_pos : 0 < 1 + |(n : ℝ)| := by positivity
  rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast]
  rw [le_mul_inv_iff₀ (pow_pos hw_pos N)]
  calc ‖circleFourierCoeff f n‖ * (1 + |(n : ℝ)|) ^ N
      ≤ ‖circleFourierCoeff f n‖ * ((2 : ℝ) ^ N * (1 + |(n : ℝ)| ^ N)) :=
        mul_le_mul_of_nonneg_left (one_add_abs_pow_le_two_pow_mul N _ (abs_nonneg _))
          (norm_nonneg _)
    _ = (2 : ℝ) ^ N * ((1 + |(n : ℝ)| ^ N) * ‖circleFourierCoeff f n‖) := by ring
    _ ≤ (2 : ℝ) ^ N * M := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Explicit polynomial-in-`w` coefficient sequence for `\partial_t^N e^{-i w A(t)}`. -/
private noncomputable def phaseDerivCoeff (a : ℝ → ℝ) : ℕ → ℕ → ℝ → ℂ
  | 0, 0 => fun _ => 1
  | 0, _ + 1 => fun _ => 0
  | N + 1, 0 => deriv (phaseDerivCoeff a N 0)
  | N + 1, j + 1 => fun t =>
      deriv (phaseDerivCoeff a N (j + 1)) t -
        Complex.I * ((a t - tubeCircleMean a : ℝ) : ℂ) * phaseDerivCoeff a N j t

private lemma contDiff_phaseDerivCoeff {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∀ N j : ℕ, ContDiff ℝ ∞ (phaseDerivCoeff a N j)
  | 0, 0 => contDiff_const
  | 0, _ + 1 => contDiff_const
  | N + 1, 0 => (contDiff_infty_iff_deriv.mp (contDiff_phaseDerivCoeff ha N 0)).2
  | N + 1, j + 1 => by
      have h1 := (contDiff_infty_iff_deriv.mp (contDiff_phaseDerivCoeff ha N (j + 1))).2
      have h2 := contDiff_phaseDerivCoeff ha N j
      have ha_c : ContDiff ℝ ∞ fun t : ℝ => ((a t - tubeCircleMean a : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (ha.sub contDiff_const)
      exact h1.sub ((contDiff_const.mul ha_c).mul h2)

private lemma phaseDerivCoeff_eq_zero_of_gt (a : ℝ → ℝ) :
    ∀ {N j : ℕ}, N < j → phaseDerivCoeff a N j = fun _ => 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, j + 1, h => by
      have h1 := phaseDerivCoeff_eq_zero_of_gt a (N := N) (j := j + 1) (by omega)
      have h2 := phaseDerivCoeff_eq_zero_of_gt a (N := N) (j := j) (Nat.lt_of_succ_lt_succ h)
      ext t
      simp [phaseDerivCoeff, h1, h2]

private lemma iterate_deriv_tubePhaseExp {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (w : ℝ) :
    ∀ N : ℕ, deriv^[N] (tubePhaseExp a w) = fun t =>
      (∑ j ∈ Finset.range (N + 1), phaseDerivCoeff a N j t * (w : ℂ) ^ j) * tubePhaseExp a w t
  | 0 => by ext t; simp [phaseDerivCoeff]
  | N + 1 => by
      rw [Function.iterate_succ_apply', iterate_deriv_tubePhaseExp ha w N]
      ext t
      have hpoly_deriv :
          HasDerivAt
            (fun τ : ℝ => ∑ j ∈ Finset.range (N + 1), phaseDerivCoeff a N j τ * (w : ℂ) ^ j)
            (∑ j ∈ Finset.range (N + 1), deriv (phaseDerivCoeff a N j) t * (w : ℂ) ^ j) t := by
        have hsum : ∀ s : Finset ℕ,
            HasDerivAt (fun τ : ℝ => ∑ j ∈ s, phaseDerivCoeff a N j τ * (w : ℂ) ^ j)
              (∑ j ∈ s, deriv (phaseDerivCoeff a N j) t * (w : ℂ) ^ j) t := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [hasDerivAt_const]
          | @insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            have hd :=
              ((contDiff_infty_iff_deriv.mp (contDiff_phaseDerivCoeff ha N j)).1 t).hasDerivAt
            exact (hd.mul_const _).add ih
        exact hsum (Finset.range (N + 1))
      have hexp_deriv := hasDerivAt_tubePhaseExp ha.continuous w t
      have hprod_deriv :
          HasDerivAt
            (fun τ : ℝ =>
              (∑ j ∈ Finset.range (N + 1), phaseDerivCoeff a N j τ * (w : ℂ) ^ j) *
                tubePhaseExp a w τ)
            ((∑ j ∈ Finset.range (N + 1), deriv (phaseDerivCoeff a N j) t * (w : ℂ) ^ j) *
                tubePhaseExp a w t +
              (∑ j ∈ Finset.range (N + 1), phaseDerivCoeff a N j t * (w : ℂ) ^ j) *
                (-Complex.I * (w : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ) *
                  tubePhaseExp a w t)) t :=
        hpoly_deriv.mul hexp_deriv
      rw [hprod_deriv.deriv]
      have hN1_zero : deriv (phaseDerivCoeff a N (N + 1)) t = 0 := by
        rw [phaseDerivCoeff_eq_zero_of_gt a (Nat.lt_succ_self N), deriv_const]
      rw [Finset.sum_range_succ' _ (N + 1)]
      simp only [phaseDerivCoeff, sub_mul, Finset.sum_sub_distrib]
      have hsplit1 :
          (∑ k ∈ Finset.range (N + 1),
            deriv (phaseDerivCoeff a N (k + 1)) t * (w : ℂ) ^ (k + 1)) +
            deriv (phaseDerivCoeff a N 0) t * (w : ℂ) ^ 0 =
          ∑ j ∈ Finset.range (N + 1), deriv (phaseDerivCoeff a N j) t * (w : ℂ) ^ j := by
        rw [← Finset.sum_range_succ' (fun j => deriv (phaseDerivCoeff a N j) t * (w : ℂ) ^ j)
          (N + 1), Finset.sum_range_succ (fun j =>
          deriv (phaseDerivCoeff a N j) t * (w : ℂ) ^ j) (N + 1), hN1_zero, zero_mul, add_zero]
      have hsplit2 :
          ∑ x ∈ Finset.range (N + 1),
            Complex.I * ((a t - tubeCircleMean a : ℝ) : ℂ) *
              phaseDerivCoeff a N x t * (w : ℂ) ^ (x + 1) =
          (∑ j ∈ Finset.range (N + 1), phaseDerivCoeff a N j t * (w : ℂ) ^ j) *
            (Complex.I * (w : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
      rw [pow_zero] at hsplit1
      rw [hsplit2]
      linear_combination -(tubePhaseExp a w t) * hsplit1

/-- Uniform-in-`w` rapid decay of the Fourier coefficients of `e^{-i w A(t)}`:
for every `N \in \mathbb{N}`, there exists `K > 0` depending only on `(a, N)` such that
`\|\widehat{e_w}(n)\| \le K (1 + |w|)^N (1 + |n|)^{-N}` for all `w \in \mathbb{R}`
and `n \in \mathbb{Z}`. -/
theorem circleFourierCoeff_tubePhaseExp_rapid_decay {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_per : Function.Periodic a (2 * Real.pi)) (N : ℕ) :
    ∃ K > 0, ∀ (w : ℝ) (n : ℤ),
      ‖circleFourierCoeff (tubePhaseExp a w) n‖ ≤
        K * (1 + |w|) ^ N * (1 + |(n : ℝ)|) ^ (-(N : ℝ)) := by
  have hbound_j : ∀ j : ℕ, ∃ M ≥ (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖phaseDerivCoeff a N j t‖ ≤ M := fun j => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) (2 * Real.pi)) (contDiff_phaseDerivCoeff ha N j).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun t ht => (hB t ht).trans (le_max_left _ _)⟩
  choose Mj hMj0 hMj using hbound_j
  let C_poly : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), Mj j
  have hC_pos : 0 < C_poly := by
    have : 0 ≤ ∑ j ∈ Finset.range (N + 1), Mj j := Finset.sum_nonneg fun j _ => hMj0 j
    dsimp [C_poly]; linarith
  refine ⟨(2 : ℝ) ^ N * (1 + C_poly), by positivity, fun w n => ?_⟩
  have h1w : 1 ≤ 1 + |w| := by linarith [abs_nonneg w]
  have hb0 : ‖circleFourierCoeff (tubePhaseExp a w) n‖ ≤ (1 + |w|) ^ N := by
    have hle1 : ‖circleFourierCoeff (tubePhaseExp a w) n‖ ≤ 1 :=
      norm_circleFourierCoeff_le (contDiff_tubePhaseExp ha w).continuous zero_le_one
        (fun t _ => (norm_tubePhaseExp a w t).le) n
    exact hle1.trans (one_le_pow₀ h1w)
  have hbN : |(n : ℝ)| ^ N * ‖circleFourierCoeff (tubePhaseExp a w) n‖ ≤
      C_poly * (1 + |w|) ^ N := by
    obtain ⟨hcdN, _, hfcN⟩ := circleFourierCoeff_iterate_deriv (contDiff_tubePhaseExp ha w)
      (tubePhaseExp_periodic ha.continuous ha_per w) N n
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖deriv^[N] (tubePhaseExp a w) t‖ ≤ C_poly * (1 + |w|) ^ N := by
      intro t ht
      rw [iterate_deriv_tubePhaseExp ha w N, norm_mul, norm_tubePhaseExp, mul_one]
      calc ‖∑ j ∈ Finset.range (N + 1), phaseDerivCoeff a N j t * (w : ℂ) ^ j‖
          ≤ ∑ j ∈ Finset.range (N + 1), ‖phaseDerivCoeff a N j t * (w : ℂ) ^ j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (N + 1), Mj j * (1 + |w|) ^ N := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            have hwj : |w| ^ j ≤ (1 + |w|) ^ N :=
              (pow_le_pow_left₀ (abs_nonneg w) (by linarith) j).trans
                (pow_le_pow_right₀ h1w (Nat.le_of_lt_succ hj))
            exact mul_le_mul (hMj j t ht) hwj (pow_nonneg (abs_nonneg w) j) (hMj0 j)
        _ = (∑ j ∈ Finset.range (N + 1), Mj j) * (1 + |w|) ^ N := (Finset.sum_mul _ _ _).symm
        _ ≤ C_poly * (1 + |w|) ^ N := by
            dsimp [C_poly]
            nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + |w|) N]
    have hnorm := norm_circleFourierCoeff_le hcdN.continuous (by positivity) hpt n
    rwa [hfcN, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hnorm
  have hsum : (1 + |(n : ℝ)| ^ N) * ‖circleFourierCoeff (tubePhaseExp a w) n‖ ≤
      (1 + C_poly) * (1 + |w|) ^ N := by nlinarith
  have hw_pos : 0 < 1 + |(n : ℝ)| := by positivity
  rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast, le_mul_inv_iff₀ (pow_pos hw_pos N)]
  calc ‖circleFourierCoeff (tubePhaseExp a w) n‖ * (1 + |(n : ℝ)|) ^ N
      ≤ ‖circleFourierCoeff (tubePhaseExp a w) n‖ * ((2 : ℝ) ^ N * (1 + |(n : ℝ)| ^ N)) :=
        mul_le_mul_of_nonneg_left (one_add_abs_pow_le_two_pow_mul N _ (abs_nonneg _))
          (norm_nonneg _)
    _ = (2 : ℝ) ^ N * ((1 + |(n : ℝ)| ^ N) * ‖circleFourierCoeff (tubePhaseExp a w) n‖) := by ring
    _ ≤ (2 : ℝ) ^ N * ((1 + C_poly) * (1 + |w|) ^ N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 : ℝ) ^ N * (1 + C_poly) * (1 + |w|) ^ N := by ring

/-- Summability of `(1 + |n|)^{-p}` over `n \in \mathbb{Z}` whenever `1 < p`. -/
theorem summable_int_one_add_abs_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ (-p) := by
  have hnat : Summable fun k : ℕ => (1 + (k : ℝ)) ^ (-p) := by
    have hp_series : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-p) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
    exact hp_series.congr fun k => by push_cast; rw [add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr (fun k => by simp), hnat.congr (fun k => by simp)⟩

/-- Absolute summability of `circleFourierCoeff f` for smooth `2\pi`-periodic `f`. -/
theorem summable_norm_circleFourierCoeff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Summable fun n : ℤ => ‖circleFourierCoeff f n‖ := by
  obtain ⟨K, _, hK⟩ := circleFourierCoeff_rapid_decay hf hper 2
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
    ((summable_int_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)).mul_left K)

/-- Discrete circle convolution `(f \star c)_k = \sum_{m \in \mathbb{Z}} \widehat{f}(k - m) c_m`. -/
noncomputable def circleConvSeq (f : ℝ → ℂ) (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑' m : ℤ, circleFourierCoeff f (k - m) * c m

theorem circleConvSeq_def (f : ℝ → ℂ) (c : ℤ → ℂ) (k : ℤ) :
    circleConvSeq f c k = ∑' m : ℤ, circleFourierCoeff f (k - m) * c m := (rfl)

@[scoped simp]
theorem circleConvSeq_zero_right (f : ℝ → ℂ) (k : ℤ) :
    circleConvSeq f (fun _ => 0) k = 0 := by
  simp [circleConvSeq]

/-- Discrete convolution of smooth `2\pi`-periodic Fourier series corresponds to pointwise
multiplication: `\sum_{n \in \mathbb{Z}} \widehat{f}(k - n)\widehat{g}(n - m) =
\widehat{f g}(k - m)`. -/
theorem circleFourierCoeff_mul_conv {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg : ContDiff ℝ ∞ g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (k m : ℤ) :
    (∑' n : ℤ, circleFourierCoeff f (k - n) * circleFourierCoeff g (n - m)) =
      circleFourierCoeff (fun t => f t * g t) (k - m) := by
  let Fc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨circleLift f, circleLift_continuous hf.continuous hf_per⟩
  let Gc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨circleLift g, circleLift_continuous hg.continuous hg_per⟩
  have hsum_F : Summable (_root_.fourierCoeff Fc) :=
    (summable_norm_circleFourierCoeff hf hf_per).of_norm
  have hsum_G : Summable (_root_.fourierCoeff Gc) :=
    (summable_norm_circleFourierCoeff hg hg_per).of_norm
  have hpt_F := fun q => has_pointwise_sum_fourier_series_of_summable hsum_F q
  have hpt_G := fun q => has_pointwise_sum_fourier_series_of_summable hsum_G q
  have hshift_F : ∀ (r l : ℤ),
      _root_.fourierCoeff (fun q : AddCircle (2 * Real.pi) => Fc q * (fourier r q : ℂ)) l =
        circleFourierCoeff f (l - r) := by
    intro r l
    have hhas : ∀ q : AddCircle (2 * Real.pi),
        HasSum (fun j : ℤ => (fourier j q : ℂ) • circleFourierCoeff f (j - r))
          (Fc q * (fourier r q : ℂ)) := by
      intro q
      have hmul := (hpt_F q).mul_right (fourier r q : ℂ)
      refine ((Equiv.addRight r).hasSum_iff
        (f := fun j : ℤ => (fourier j q : ℂ) • circleFourierCoeff f (j - r))).mp ?_
      refine hmul.congr_fun fun i => ?_
      simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, smul_eq_mul,
        fourier_add]
      change _ = circleFourierCoeff f i * (fourier i q : ℂ) * (fourier r q : ℂ)
      ring
    have hnorm : Summable fun j : ℤ => ‖circleFourierCoeff f (j - r)‖ :=
      (Equiv.subRight r).summable_iff.mpr (summable_norm_circleFourierCoeff hf hf_per)
    exact congrFun (_root_.fourierCoeff_eq_of_hasSum_of_summable_norm hhas hnorm) l
  have hprod_sum : ∀ l : ℤ,
      circleFourierCoeff (fun t => f t * g t) l =
        ∑' r : ℤ, circleFourierCoeff f (l - r) * circleFourierCoeff g r := by
    intro l
    have hhas : ∀ q : AddCircle (2 * Real.pi),
        HasSum (fun r : ℤ =>
          (fourier (-l) q : ℂ) * (Fc q * (circleFourierCoeff g r * (fourier r q : ℂ))))
          ((fourier (-l) q : ℂ) * (Fc q * Gc q)) := fun q =>
      ((hpt_G q).mul_left (Fc q)).mul_left (fourier (-l) q : ℂ)
    have htsum_eq : ∀ q : AddCircle (2 * Real.pi),
        (fourier (-l) q : ℂ) * (circleLift (fun t => f t * g t) q) =
          ∑' r : ℤ, circleFourierCoeff g r *
            ((fourier (-l) q : ℂ) * (Fc q * (fourier r q : ℂ))) := fun q => by
      rw [circleLift_mul]
      change (fourier (-l) q : ℂ) * (Fc q * Gc q) = _
      rw [← (hhas q).tsum_eq]
      exact tsum_congr fun r => by ring
    have hint_r : ∀ r : ℤ, Integrable (fun q : AddCircle (2 * Real.pi) =>
        circleFourierCoeff g r * ((fourier (-l) q : ℂ) * (Fc q * (fourier r q : ℂ))))
        AddCircle.haarAddCircle := fun r =>
      Continuous.integrable_of_hasCompactSupport
        (continuous_const.mul ((map_continuous (fourier (-l))).mul
          (Fc.continuous.mul (map_continuous (fourier r)))))
        (.of_compactSpace _)
    have hsum_int : Summable fun r : ℤ => ∫ q : AddCircle (2 * Real.pi),
        ‖circleFourierCoeff g r * ((fourier (-l) q : ℂ) * (Fc q * (fourier r q : ℂ)))‖
        ∂AddCircle.haarAddCircle := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun r => ?_) ((summable_norm_circleFourierCoeff hg hg_per).mul_right ‖Fc‖)
      calc ∫ q : AddCircle (2 * Real.pi),
              ‖circleFourierCoeff g r * ((fourier (-l) q : ℂ) * (Fc q * (fourier r q : ℂ)))‖
              ∂AddCircle.haarAddCircle
          ≤ ∫ _q : AddCircle (2 * Real.pi),
              ‖circleFourierCoeff g r‖ * ‖Fc‖ ∂AddCircle.haarAddCircle := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun q => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul,
              fourier_apply, Circle.norm_coe, mul_one]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm Fc q) (norm_nonneg _)
        _ = ‖circleFourierCoeff g r‖ * ‖Fc‖ := by
            rw [MeasureTheory.integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_smul]
    rw [circleFourierCoeff, _root_.fourierCoeff]
    simp_rw [smul_eq_mul, htsum_eq]
    rw [(integral_tsum_of_summable_integral_norm hint_r hsum_int).symm]
    refine tsum_congr fun r => ?_
    rw [integral_const_mul, ← hshift_F r l, _root_.fourierCoeff]
    simp only [smul_eq_mul, mul_comm (circleFourierCoeff g r)]
  rw [hprod_sum (k - m)]
  have heq := (Equiv.subRight m).tsum_eq
    (fun r : ℤ => circleFourierCoeff f ((k - m) - r) * circleFourierCoeff g r)
  refine (tsum_congr fun n => ?_).trans heq
  simp only [Equiv.subRight_apply]
  congr 2; omega

/-- Every `\ell^2(\mathbb{Z})` sequence is bounded by its `\ell^2` norm, so discrete convolution
with an `\ell^1(\mathbb{Z})` Fourier sequence converges absolutely at every frequency `k`. -/
theorem summable_norm_circleFourierCoeff_mul_of_l2 {f : ℝ → ℂ}
    (hf : Summable fun n : ℤ => ‖circleFourierCoeff f n‖) {c : ℤ → ℂ}
    (hc : Summable fun m : ℤ => ‖c m‖ ^ 2) (k : ℤ) :
    Summable fun m : ℤ => ‖circleFourierCoeff f (k - m) * c m‖ := by
  let M : ℝ := Real.sqrt (∑' j : ℤ, ‖c j‖ ^ 2)
  have hM : ∀ m : ℤ, ‖c m‖ ≤ M := fun m => by
    rw [← Real.sqrt_sq (norm_nonneg (c m))]
    exact Real.sqrt_le_sqrt (hc.le_tsum m fun _ _ => sq_nonneg _)
  have hshift : Summable fun m : ℤ => ‖circleFourierCoeff f (k - m)‖ :=
    (Equiv.subLeft k).summable_iff.mpr hf
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hshift.mul_right M)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM m) (norm_nonneg _)

private lemma summable_triple_circleConv {f g : ℝ → ℂ}
    (hf : Summable fun n : ℤ => ‖circleFourierCoeff f n‖)
    (hg : Summable fun n : ℤ => ‖circleFourierCoeff g n‖)
    {c₁ c₂ : ℤ → ℂ} (hc₁ : Summable fun m : ℤ => ‖c₁ m‖ ^ 2)
    (hc₂ : Summable fun m : ℤ => ‖c₂ m‖ ^ 2) :
    Summable fun p : ℤ × (ℤ × ℤ) =>
      ‖circleFourierCoeff f (p.1 - p.2.1)‖ * ‖circleFourierCoeff g (p.1 - p.2.2)‖ *
        ‖c₁ p.2.1‖ * ‖c₂ p.2.2‖ := by
  let e₁ : (ℤ × (ℤ × ℤ)) ≃ (ℤ × (ℤ × ℤ)) :=
    { toFun := fun p => (p.2.1, (p.1 - p.2.1, p.1 - p.2.2))
      invFun := fun q => (q.1 + q.2.1, (q.1, q.1 + q.2.1 - q.2.2))
      left_inv := fun p => by ext <;> dsimp <;> omega
      right_inv := fun q => by ext <;> dsimp <;> omega }
  let e₂ : (ℤ × (ℤ × ℤ)) ≃ (ℤ × (ℤ × ℤ)) :=
    { toFun := fun p => (p.2.2, (p.1 - p.2.1, p.1 - p.2.2))
      invFun := fun q => (q.1 + q.2.2, (q.1 + q.2.2 - q.2.1, q.1))
      left_inv := fun p => by ext <;> dsimp <;> omega
      right_inv := fun q => by ext <;> dsimp <;> omega }
  have hprod_fg : Summable fun ab : ℤ × ℤ =>
      ‖circleFourierCoeff f ab.1‖ * ‖circleFourierCoeff g ab.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs₁ : Summable fun p : ℤ × (ℤ × ℤ) =>
      ‖c₁ p.2.1‖ ^ 2 * (‖circleFourierCoeff f (p.1 - p.2.1)‖ *
        ‖circleFourierCoeff g (p.1 - p.2.2)‖) :=
    e₁.summable_iff.mpr (hc₁.mul_of_nonneg hprod_fg (fun _ => sq_nonneg _)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hs₂ : Summable fun p : ℤ × (ℤ × ℤ) =>
      ‖c₂ p.2.2‖ ^ 2 * (‖circleFourierCoeff f (p.1 - p.2.1)‖ *
        ‖circleFourierCoeff g (p.1 - p.2.2)‖) :=
    e₂.summable_iff.mpr (hc₂.mul_of_nonneg hprod_fg (fun _ => sq_nonneg _)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    ((hs₁.add hs₂).mul_left (1 / 2 : ℝ))
  have hamgm : 2 * (‖c₁ p.2.1‖ * ‖c₂ p.2.2‖) ≤ ‖c₁ p.2.1‖ ^ 2 + ‖c₂ p.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖c₁ p.2.1‖ - ‖c₂ p.2.2‖)]
  have hw : 0 ≤ ‖circleFourierCoeff f (p.1 - p.2.1)‖ * ‖circleFourierCoeff g (p.1 - p.2.2)‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Unitarity of discrete convolution on `\ell^2(\mathbb{Z})` for any smooth `2\pi`-periodic
phase `f` satisfying `|f(t)| = 1` everywhere. -/
theorem tsum_circleConvSeq_inner_unitary {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hunit : ∀ t : ℝ, star (f t) * f t = 1)
    {c₁ c₂ : ℤ → ℂ} (hc₁ : Summable fun m : ℤ => ‖c₁ m‖ ^ 2)
    (hc₂ : Summable fun m : ℤ => ‖c₂ m‖ ^ 2) :
    Summable (fun k : ℤ => star (circleConvSeq f c₁ k) * circleConvSeq f c₂ k) ∧
    (∑' k : ℤ, star (circleConvSeq f c₁ k) * circleConvSeq f c₂ k) =
      ∑' m : ℤ, star (c₁ m) * c₂ m := by
  have hf_l1 := summable_norm_circleFourierCoeff hf hf_per
  have htriple_norm := summable_triple_circleConv hf_l1 hf_l1 hc₁ hc₂
  let term : ℤ × (ℤ × ℤ) → ℂ := fun p =>
    star (circleFourierCoeff f (p.1 - p.2.1) * c₁ p.2.1) *
      (circleFourierCoeff f (p.1 - p.2.2) * c₂ p.2.2)
  have htriple : Summable term := Summable.of_norm (htriple_norm.congr fun p => by
    dsimp only [term]; rw [norm_mul, norm_star, norm_mul, norm_mul]; ring)
  have hrow_k : ∀ k : ℤ,
      star (circleConvSeq f c₁ k) * circleConvSeq f c₂ k = ∑' m : ℤ × ℤ, term (k, m) := fun k => by
    have hst : star (circleConvSeq f c₁ k) =
        ∑' m₁ : ℤ, star (circleFourierCoeff f (k - m₁) * c₁ m₁) := by
      dsimp only [circleConvSeq, star]; exact Complex.conjCLE.map_tsum
    have hprod_k : Summable fun m : ℤ × ℤ => term (k, m) := by
      have hm := (summable_norm_circleFourierCoeff_mul_of_l2 hf_l1 hc₁ k).mul_of_nonneg
        (summable_norm_circleFourierCoeff_mul_of_l2 hf_l1 hc₂ k)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      refine Summable.of_norm (hm.congr fun m => ?_)
      dsimp only [term]; rw [norm_mul (star _), norm_star]
    rw [hst, ← tsum_mul_right]; simp_rw [circleConvSeq, ← tsum_mul_left]
    exact hprod_k.tsum_prod.symm
  have hsumm_lhs : Summable fun k : ℤ => star (circleConvSeq f c₁ k) * circleConvSeq f c₂ k :=
    htriple.prod.congr fun k => (hrow_k k).symm
  refine ⟨hsumm_lhs, ?_⟩
  simp_rw [hrow_k]
  have hswap : Summable fun p : (ℤ × ℤ) × ℤ => term (p.2, p.1) :=
    (Equiv.prodComm (ℤ × ℤ) ℤ).summable_iff.mpr htriple
  rw [← htriple.tsum_prod, ← (Equiv.prodComm (ℤ × ℤ) ℤ).tsum_eq term]
  change ∑' p : (ℤ × ℤ) × ℤ, term (p.2, p.1) = _
  rw [hswap.tsum_prod]
  have hstar_cd : ContDiff ℝ ∞ fun t : ℝ => star (f t) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hf
  have hstar_per : Function.Periodic (fun t : ℝ => star (f t)) (2 * Real.pi) :=
    fun t => congrArg star (hf_per t)
  have hcol_m : ∀ m : ℤ × ℤ,
      (∑' k : ℤ, term (k, m)) = if m.1 = m.2 then star (c₁ m.1) * c₂ m.2 else 0 := fun m => by
    have hterm_eq : ∀ k : ℤ, term (k, m) = (star (c₁ m.1) * c₂ m.2) *
        (circleFourierCoeff (fun t => star (f t)) (m.1 - k) *
          circleFourierCoeff f (k - m.2)) := fun k => by
      dsimp only [term]; rw [star_mul', ← circleFourierCoeff_star f (k - m.1), neg_sub]; ring
    simp_rw [hterm_eq, tsum_mul_left, circleFourierCoeff_mul_conv hstar_cd hstar_per hf hf_per]
    simp_rw [hunit, circleFourierCoeff_const, sub_eq_zero]; split_ifs <;> simp
  simp_rw [hcol_m]
  have hc_inner : Summable fun m : ℤ => star (c₁ m) * c₂ m := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((hc₁.add hc₂).mul_left (1 / 2 : ℝ)))
    rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖c₁ m‖ - ‖c₂ m‖)]
  have hprod_diag : Summable fun m : ℤ × ℤ =>
      if m.1 = m.2 then star (c₁ m.1) * c₂ m.2 else 0 := by
    have hinj : Function.Injective (fun n : ℤ => ((n, n) : ℤ × ℤ)) :=
      fun a b h => (Prod.mk.inj h).1
    refine (hinj.summable_iff fun m hm => ?_).mp (hc_inner.congr fun n => by simp)
    have hne : m.1 ≠ m.2 := fun heq => hm ⟨m.1, Prod.ext rfl heq⟩
    simp [hne]
  rw [hprod_diag.tsum_prod' fun m₁ => summable_of_ne_finset_zero (s := {m₁}) fun m₂ hm₂ => by
    rw [Finset.mem_singleton] at hm₂; simp [Ne.symm hm₂]]
  refine tsum_congr fun m₁ => ?_
  rw [tsum_eq_single m₁] <;> simp (config := { contextual := true }) [Ne.symm]

/-- Exact `\ell^2(\mathbb{Z})` norm preservation under smooth unitary phase convolution. -/
theorem tsum_norm_sq_circleConvSeq_unitary {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hunit : ∀ t : ℝ, star (f t) * f t = 1)
    {c : ℤ → ℂ} (hc : Summable fun m : ℤ => ‖c m‖ ^ 2) :
    Summable (fun k : ℤ => ‖circleConvSeq f c k‖ ^ 2) ∧
    (∑' k : ℤ, ‖circleConvSeq f c k‖ ^ 2) = ∑' m : ℤ, ‖c m‖ ^ 2 := by
  obtain ⟨hs, heq⟩ := tsum_circleConvSeq_inner_unitary hf hf_per hunit hc hc
  have hre : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hs_re : Summable fun k : ℤ => ‖circleConvSeq f c k‖ ^ 2 :=
    (Complex.reCLM.summable hs).congr fun k => hre _
  refine ⟨hs_re, ?_⟩
  have hsc : Summable fun m : ℤ => star (c m) * c m :=
    Summable.of_norm (hc.congr fun m => by rw [norm_mul, norm_star, sq])
  have h1 := congrArg (fun z : ℂ => Complex.reCLM z) heq
  rw [Complex.reCLM.map_tsum hs, Complex.reCLM.map_tsum hsc] at h1
  simpa only [Complex.reCLM_apply, hre] using h1

/-- Bounded `L^\infty`-multiplier inequality on `\ell^2(\mathbb{Z})`: if `f` is `C^\infty`,
`2\pi`-periodic, and `\|f(t)\|^2 \le B` on `[0, 2\pi]`, then
`\sum_{k \in \mathbb{Z}} \|(f \star c)_k\|^2 \le B \sum_{m \in \mathbb{Z}} \|c_m\|^2`. -/
theorem tsum_norm_sq_circleConvSeq_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hf_per : Function.Periodic f (2 * Real.pi)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖f t‖ ^ 2 ≤ B)
    {c : ℤ → ℂ} (hc : Summable fun m : ℤ => ‖c m‖ ^ 2) :
    Summable (fun k : ℤ => ‖circleConvSeq f c k‖ ^ 2) ∧
    (∑' k : ℤ, ‖circleConvSeq f c k‖ ^ 2) ≤ B * ∑' m : ℤ, ‖c m‖ ^ 2 := by
  have hf_l1 := summable_norm_circleFourierCoeff hf hf_per
  have hsumm_conv : Summable fun k : ℤ => ‖circleConvSeq f c k‖ ^ 2 := by
    have htr := summable_triple_circleConv hf_l1 hf_l1 hc hc
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) htr.prod
    have hs_k := summable_norm_circleFourierCoeff_mul_of_l2 hf_l1 hc k
    have hnorm_le : ‖circleConvSeq f c k‖ ≤ ∑' m : ℤ, ‖circleFourierCoeff f (k - m) * c m‖ :=
      norm_tsum_le_tsum_norm hs_k
    have hsq : ‖circleConvSeq f c k‖ ^ 2 ≤
        (∑' m : ℤ, ‖circleFourierCoeff f (k - m) * c m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hprod_k : Summable fun m : ℤ × ℤ =>
        ‖circleFourierCoeff f (k - m.1) * c m.1‖ * ‖circleFourierCoeff f (k - m.2) * c m.2‖ :=
      hs_k.mul_of_nonneg hs_k (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hprod_eq : (∑' m : ℤ, ‖circleFourierCoeff f (k - m) * c m‖) ^ 2 =
        ∑' m : ℤ × ℤ, ‖circleFourierCoeff f (k - m.1)‖ * ‖circleFourierCoeff f (k - m.2)‖ *
          ‖c m.1‖ * ‖c m.2‖ := by
      rw [sq, ← tsum_mul_right]; simp_rw [← tsum_mul_left]
      exact hprod_k.tsum_prod.symm.trans (tsum_congr fun m => by simp only [norm_mul]; ring)
    exact hsq.trans (le_of_eq hprod_eq)
  refine ⟨hsumm_conv, hsumm_conv.tsum_le_of_sum_le fun K => ?_⟩
  have hfin_bound : ∀ S : Finset ℤ,
      (∑ k ∈ K, ‖∑ m ∈ S, circleFourierCoeff f (k - m) * c m‖ ^ 2) ≤
        B * ∑' m : ℤ, ‖c m‖ ^ 2 := by
    intro S
    let gS : AddCircle (2 * Real.pi) → ℂ := fun q => ∑ m ∈ S, c m * (fourier m q : ℂ)
    let Fc : AddCircle (2 * Real.pi) → ℂ := circleLift f
    have hgS_cont : Continuous gS :=
      continuous_finsetSum S fun m _ => continuous_const.mul (map_continuous (fourier m))
    have hFc_cont : Continuous Fc := circleLift_continuous hf.continuous hf_per
    let prodC : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun q => Fc q * gS q, hFc_cont.mul hgS_cont⟩
    let gSC : C(AddCircle (2 * Real.pi), ℂ) := ⟨gS, hgS_cont⟩
    have hsum_F : Summable (_root_.fourierCoeff
        (⟨Fc, hFc_cont⟩ : C(AddCircle (2 * Real.pi), ℂ))) := hf_l1.of_norm
    have hpt_F := fun q => has_pointwise_sum_fourier_series_of_summable hsum_F q
    have hshift_F : ∀ (m k : ℤ),
        _root_.fourierCoeff
          (fun q : AddCircle (2 * Real.pi) => Fc q * (c m * (fourier m q : ℂ))) k =
          circleFourierCoeff f (k - m) * c m := by
      intro m k
      have hhas : ∀ q : AddCircle (2 * Real.pi),
          HasSum (fun j : ℤ => (fourier j q : ℂ) • (circleFourierCoeff f (j - m) * c m))
            (Fc q * (c m * (fourier m q : ℂ))) := fun q => by
        have hmul := (hpt_F q).mul_right (c m * (fourier m q : ℂ))
        refine ((Equiv.addRight m).hasSum_iff
          (f := fun j : ℤ => (fourier j q : ℂ) • (circleFourierCoeff f (j - m) * c m))).mp ?_
        refine hmul.congr_fun fun i => ?_
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, smul_eq_mul,
          fourier_add]
        change _ = circleFourierCoeff f i * (fourier i q : ℂ) * (c m * (fourier m q : ℂ)); ring
      have hnorm : Summable fun j : ℤ => ‖circleFourierCoeff f (j - m) * c m‖ :=
        ((Equiv.subRight m).summable_iff.mpr (hf_l1.mul_right ‖c m‖)).congr
          fun j => (norm_mul _ _).symm
      exact congrFun (_root_.fourierCoeff_eq_of_hasSum_of_summable_norm hhas hnorm) k
    have hfc_prod : ∀ k : ℤ, _root_.fourierCoeff prodC k =
        ∑ m ∈ S, circleFourierCoeff f (k - m) * c m := fun k => by
      have heq_fn : (prodC : AddCircle (2 * Real.pi) → ℂ) =
          ∑ m ∈ S, fun q : AddCircle (2 * Real.pi) => Fc q * (c m * (fourier m q : ℂ)) := by
        ext q; simp [prodC, gS, Finset.mul_sum]
      rw [heq_fn, congrFun (_root_.fourierCoeff.sum S
        (fun m q => Fc q * (c m * (fourier m q : ℂ))) fun m _ =>
        Continuous.integrable_of_hasCompactSupport
          (hFc_cont.mul (continuous_const.mul (map_continuous (fourier m))))
          (.of_compactSpace _)) k]
      simp only [Finset.sum_apply, hshift_F]
    have hfc_gS : ∀ k : ℤ, _root_.fourierCoeff gSC k = if k ∈ S then c k else 0 := fun k => by
      have heq_fn : (gSC : AddCircle (2 * Real.pi) → ℂ) =
          ∑ m ∈ S, fun q : AddCircle (2 * Real.pi) => c m * (fourier m q : ℂ) := by
        ext q; simp [gSC, gS]
      rw [heq_fn, congrFun (_root_.fourierCoeff.sum S
        (fun m q => c m * (fourier m q : ℂ)) fun m _ =>
        Continuous.integrable_of_hasCompactSupport
          (continuous_const.mul (map_continuous (fourier m))) (.of_compactSpace _)) k]
      simp only [Finset.sum_apply, _root_.fourierCoeff.const_mul,
        congrFun (_root_.fourierCoeff_fourier (T := 2 * Real.pi) _) k, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq]
    have hp_prod := hasSum_sq_fourierCoeff
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ prodC)
    simp_rw [_root_.fourierCoeff_toLp, hfc_prod] at hp_prod
    have hp_gS := hasSum_sq_fourierCoeff
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ gSC)
    simp_rw [_root_.fourierCoeff_toLp, hfc_gS] at hp_gS
    have hFc_norm : ∀ q : AddCircle (2 * Real.pi), ‖Fc q‖ ^ 2 ≤ B := fun q => by
      dsimp only [Fc, circleLift, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
      have hx1 : (0 : ℝ) < ((AddCircle.equivIoc (2 * Real.pi) 0 q) : ℝ) :=
        (AddCircle.equivIoc (2 * Real.pi) 0 q).2.1
      have hx2 : ((AddCircle.equivIoc (2 * Real.pi) 0 q) : ℝ) ≤ 0 + 2 * Real.pi :=
        (AddCircle.equivIoc (2 * Real.pi) 0 q).2.2
      exact hB _ ⟨hx1.le, by linarith⟩
    have hint_prod_eq : (∫ q : AddCircle (2 * Real.pi),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ prodC) q‖ ^ 2
          ∂AddCircle.haarAddCircle) =
        ∫ q : AddCircle (2 * Real.pi), ‖Fc q * gS q‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        AddCircle.haarAddCircle prodC] with q hq
      rw [hq]; rfl
    have hint_gS_eq : (∫ q : AddCircle (2 * Real.pi),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ gSC) q‖ ^ 2
          ∂AddCircle.haarAddCircle) =
        ∫ q : AddCircle (2 * Real.pi), ‖gS q‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        AddCircle.haarAddCircle gSC] with q hq
      rw [hq]; rfl
    have hint_le : (∫ q : AddCircle (2 * Real.pi), ‖Fc q * gS q‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        B * ∫ q : AddCircle (2 * Real.pi), ‖gS q‖ ^ 2 ∂AddCircle.haarAddCircle := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (Continuous.integrable_of_hasCompactSupport
          (continuous_const.mul (hgS_cont.norm.pow 2)) (.of_compactSpace _))
        (Eventually.of_forall fun q => ?_)
      dsimp only; rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (hFc_norm q) (sq_nonneg _)
    have hgS_sum : (∫ q : AddCircle (2 * Real.pi), ‖gS q‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∑ m ∈ S, ‖c m‖ ^ 2 := by
      rw [← hint_gS_eq, ← hp_gS.tsum_eq, tsum_eq_sum (s := S) fun k hk => by simp [hk]]
      exact Finset.sum_congr rfl fun m hm => by simp [hm]
    calc (∑ k ∈ K, ‖∑ m ∈ S, circleFourierCoeff f (k - m) * c m‖ ^ 2)
        ≤ ∑' k : ℤ, ‖∑ m ∈ S, circleFourierCoeff f (k - m) * c m‖ ^ 2 :=
          hp_prod.summable.sum_le_tsum K fun _ _ => sq_nonneg _
      _ = ∫ q : AddCircle (2 * Real.pi), ‖Fc q * gS q‖ ^ 2 ∂AddCircle.haarAddCircle := by
          rw [hp_prod.tsum_eq, hint_prod_eq]
      _ ≤ B * ∑ m ∈ S, ‖c m‖ ^ 2 := by rw [← hgS_sum]; exact hint_le
      _ ≤ B * ∑' m : ℤ, ‖c m‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hc.sum_le_tsum S fun _ _ => sq_nonneg _) hB0
  have htend : Tendsto (fun S : Finset ℤ =>
      ∑ k ∈ K, ‖∑ m ∈ S, circleFourierCoeff f (k - m) * c m‖ ^ 2)
      atTop (nhds (∑ k ∈ K, ‖circleConvSeq f c k‖ ^ 2)) := by
    refine tendsto_finsetSum K fun k _ => ?_
    have hhas : HasSum (fun m : ℤ => circleFourierCoeff f (k - m) * c m)
        (circleConvSeq f c k) :=
      (summable_norm_circleFourierCoeff_mul_of_l2 hf_l1 hc k).of_norm.hasSum
    exact hhas.norm.pow 2
  exact le_of_tendsto htend (Eventually.of_forall hfin_bound)

end CircleFourierBridge

/-! ### 4. Global symbol of the genuine vector field $Y_0 = \partial_t + a_0 X$ on
$\mathbb{T}^1 \times G$ -/

section TubeLieVectorField

open scoped ContDiff Manifold

attribute [local instance] instFactTwoPi circleGroupChartedSpace circleGroupIsManifold
  circleGroupLieGroup

/-- Matrix symbol of `Y_0 = \partial_t + a_0 X` on `tubeProductModel models`:
`\sigma_{Y_0}(k, i) = i k I + a_0 \sigma_X(i)`. -/
theorem lieVectorFieldSymbol_tubeLieVectorField0 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G ι : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [CompactSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (models : ι → TauCeti.IrrepModel ℂ G) (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (a₀ : ℝ) (k : ℤ) (i : ι) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    lieVectorFieldSymbol (tubeProductModel models) (tubeLieVectorField0 a₀ X) (k, i) =
      (Complex.I * (k : ℂ)) • (1 : Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) +
        (a₀ : ℂ) • lieVectorFieldSymbol models X i := by
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  have hT_entry : ∀ r c : Fin (tubeProductModel models (k, i)).dim,
      lieVectorFieldSymbol (tubeProductModel models) (tubePartialT (E := E) (G := G)) (k, i) r c =
        if r = c then Complex.I * (k : ℂ) else 0 := fun r c => by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hinf : ∀ v, infinitesimalRep (tubeProductModel models (k, i)).rep
        (tubePartialT (E := E) (G := G)) v = (Complex.I * (k : ℂ)) • v := fun v => by
      have hcurve : (fun t : ℝ => (tubeProductModel models (k, i)).rep
          (lieExp (I := 𝓘(ℝ, ℝ × E)) (t • tubePartialT (E := E) (G := G))) v) =
          fun t : ℝ => Complex.exp ((t : ℂ) * (Complex.I * (k : ℂ))) • v := funext fun t => by
        rw [lieExp_smul_tubePartialT]
        change (TauCeti.fourierChar (2 * Real.pi) k (Multiplicative.ofAdd
          (t : AddCircle (2 * Real.pi))) : ℂ) • ((models i).rep 1 v) = _
        simp [TauCeti.coe_fourierChar]; congr 1; field_simp [hpi]
      have hd1 := hasDerivAt_comp_lieExp_smul_apply (tubeProductModel models (k, i)).rep
        (tubeProductModel models (k, i)).continuous_rep (tubePartialT (E := E) (G := G)) v
      rw [hcurve] at hd1
      have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * (Complex.I * (k : ℂ)))
          (Complex.I * (k : ℂ)) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I * (k : ℂ))
      exact hd1.unique (by simpa using hd.cexp.smul_const v)
    rw [lieVectorFieldSymbol_apply, hinf]
    simp only [PiLp.smul_apply, smul_eq_mul, TauCeti.IrrepModel.basis_def,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply]
    split_ifs <;> simp
  have hX_entry : ∀ r c : Fin (models i).dim,
      lieVectorFieldSymbol (tubeProductModel models) (tubeLiftX X) (k, i) r c =
        lieVectorFieldSymbol models X i r c := fun r c => by
    have hinf : ∀ v, infinitesimalRep (tubeProductModel models (k, i)).rep (tubeLiftX X) v =
        infinitesimalRep (models i).rep X v := fun v => by
      have hcurve : (fun t : ℝ => (tubeProductModel models (k, i)).rep
          (lieExp (I := 𝓘(ℝ, ℝ × E)) (t • tubeLiftX X)) v) =
          fun t : ℝ => (models i).rep (lieExp (I := 𝓘(ℝ, E)) (t • X)) v := funext fun t => by
        rw [lieExp_smul_tubeLiftX]
        change (TauCeti.fourierChar (2 * Real.pi) k 1 : ℂ) • ((models i).rep _ v) = _; simp
      have hd1 := hasDerivAt_comp_lieExp_smul_apply (tubeProductModel models (k, i)).rep
        (tubeProductModel models (k, i)).continuous_rep (tubeLiftX X) v
      rw [hcurve] at hd1
      exact hd1.unique (hasDerivAt_comp_lieExp_smul_apply (models i).rep
        (models i).continuous_rep X v)
    have hl := lieVectorFieldSymbol_apply (tubeProductModel models) (tubeLiftX X) (k, i) r c
    rw [hl, hinf, lieVectorFieldSymbol_apply]
    refine congrArg (fun v => (infinitesimalRep (models i).rep X v).ofLp r) ?_
    ext j; simp only [TauCeti.IrrepModel.basis_def]; rfl
  dsimp only
  rw [tubeLieVectorField0_eq, lieVectorFieldSymbol_add, lieVectorFieldSymbol_smul]
  have h_lhs : ∀ r c : Fin (tubeProductModel models (k, i)).dim,
      (lieVectorFieldSymbol (tubeProductModel models) (tubePartialT (E := E) (G := G)) (k, i) +
        (a₀ : ℂ) • lieVectorFieldSymbol (tubeProductModel models) (tubeLiftX X) (k, i)) r c =
        (if r = c then Complex.I * (k : ℂ) else 0) +
          (a₀ : ℂ) * lieVectorFieldSymbol models X i r c := fun r c => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hT_entry r c, hX_entry r c]
  symm; ext r c; symm
  rw [h_lhs r c]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]; rfl

/-- When `\sigma_X(i) = \mathrm{diag}(i\mu_r(i))`, `lieVectorFieldSymbol` of
`tubeLieVectorField0 a₀ X` equals `tubeSymbolY0 a₀ μ (k, i)`. -/
theorem lieVectorFieldSymbol_tubeLieVectorField0_eq_tubeSymbolY0 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G ι : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [CompactSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (models : ι → TauCeti.IrrepModel ℂ G) (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hX : ∀ i : ι, lieVectorFieldSymbol models X i =
      Matrix.diagonal fun r => Complex.I * (μ i r : ℂ)) (k : ℤ) (i : ι) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    lieVectorFieldSymbol (tubeProductModel models) (tubeLieVectorField0 a₀ X) (k, i) =
      tubeSymbolY0 a₀ μ (k, i) := by
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  dsimp only; rw [lieVectorFieldSymbol_tubeLieVectorField0, hX i, tubeSymbolY0_def]
  change ((Complex.I * (k : ℂ)) • (1 : Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) +
      (a₀ : ℂ) • Matrix.diagonal fun r => Complex.I * (μ i r : ℂ)) =
    Matrix.diagonal fun r : Fin (models i).dim =>
      Complex.I * ((k : ℂ) + (a₀ : ℂ) * (μ i r : ℂ))
  ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul]; (split_ifs <;> simp); ring
end TubeLieVectorField
end Papers.arxiv_2510_05409
