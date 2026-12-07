module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Dispersive equations with
   invariant measures", arXiv:2509.23466 (v1), https://arxiv.org/abs/2509.23466. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23466.SchrodingerEvolution

import PaperLib.Analysis.Fourier.BecknerHardy.BecknerHypercontractivity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Semigroup Identification, Bargmann–Fourier Formula, and $\mathscr{K}$-Stability

This module identifies the explicit oscillatory integral kernel `ouSchrodingerKernel φ · t` with the
Ornstein–Uhlenbeck unitary group $e^{it\mathscr{L}} \varphi$ on $J = J^+ \cup J^-$
(Proposition 1.2), establishes the Bargmann–Fourier intertwining representation Eq. (1.24) both
on $\mathscr{K}(\mathbb{R}^m)$ and for general initial data $f_0 \in L^2(\mathbb{R}^m, d\gamma)$
whose Bargmann transform lies in $L^1(\mathbb{R}^m)$, and proves global invariance of
$\mathscr{K}(\mathbb{R}^m)$ under $e^{it\mathscr{L}}$ for all $t \in \mathbb{R}$ (Remark 1.3),
from Sections 1 and 2 of Nicola Garofalo, *Dispersive equations with invariant measures*
(`arXiv:2509.23466v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.23466».ouSchrodingerKernel_ouHermitePoly_pi_div_two`
- `Papers.«arxiv-2509.23466».ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_JPos`
- `Papers.«arxiv-2509.23466».ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_J`
- `Papers.«arxiv-2509.23466».coeFn_ouUnitaryGroup_eq_ouSchrodingerKernel_volume`
- `Papers.«arxiv-2509.23466».bargmannPsi_ouUnitaryGroup_of_mem_JPos`
- `Papers.«arxiv-2509.23466».bargmannPsi_ouUnitaryGroup_of_mem_JNeg`
- `Papers.«arxiv-2509.23466».exists_isInClassK_ouUnitaryGroup`
- `Papers.«arxiv-2509.23466».bargmannPsi_ouUnitaryGroup_lp_of_integrable`

## Source correspondence

- `Schrodinger_OU.tex`, Sections 1 and 2, lines 511–525 and 711–735
  (Proposition 1.2, Eq. (1.24), Remark 1.3, Eq. (1.25)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Laplacian
open scoped RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2509_23466

/-! ### 1. Quarter-Period Hermite Action and Hermite Coordinate ODE on $J^+$ -/

private lemma integrable_norm_sq_mul_schwartz' {m : ℕ}
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2 * ‖ψ y‖) volume := by
  have hpoly : (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin m)))
  have hint : Integrable
      (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) ψ) volume :=
    (SchwartzMap.smulLeftCLM ℂ
      (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) ψ).integrable
  refine hint.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hpoly, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

private lemma integrable_norm_mul_schwartz' {m : ℕ}
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ * ‖ψ y‖) volume := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖ψ y‖ + ‖y‖ ^ 2 * ‖ψ y‖) volume :=
    ψ.integrable.norm.add (integrable_norm_sq_mul_schwartz' ψ)
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ * ‖ψ y‖) :=
    continuous_norm.mul ψ.continuous.norm
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg y, norm_nonneg (ψ y), sq_nonneg (‖y‖ - 1)]

private lemma integral_one_dim_hermite_quarter_pi (k : ℕ) (z : ℝ) :
    (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (∫ y : ℝ,
        Complex.exp (-((y ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((z * y / 2 : ℝ) : ℂ)) *
          (normHermite k y : ℂ)) =
    (-Complex.I) ^ k * (normHermite k z : ℂ) *
      Complex.exp (-((z ^ 2 / 4 : ℝ) : ℂ)) := by
  set σ : ℝ := Real.sqrt (4 * Real.pi)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 4 * Real.pi := Real.sq_sqrt (by positivity)
  let f : ℝ → ℂ := fun y ↦
    Complex.exp (-((y ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((z * y / 2 : ℝ) : ℂ)) *
      (normHermite k y : ℂ)
  have hdil := Measure.integral_comp_smul (volume : Measure ℝ) f σ
  rw [Module.finrank_self ℝ, pow_one, abs_of_pos (inv_pos.mpr hσ_pos), Complex.real_smul] at hdil
  have hpref : (4 * Real.pi) ^ (-(1 : ℝ) / 2) = σ⁻¹ := by
    dsimp [σ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hlhs : (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (∫ y : ℝ, f y) =
      ∫ u : ℝ, f (σ • u) := by
    rw [hpref, ← hdil]
  change (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (∫ y : ℝ, f y) = _
  rw [hlhs]
  have h2p : Real.sqrt (2 * Real.pi * (2 : ℝ)) = σ := by
    dsimp [σ]; congr 1; ring
  have hft : (∫ u : ℝ, f (σ • u)) =
      𝓕 (fun u : ℝ ↦ (normHermite k (Real.sqrt (2 * Real.pi * (2 : ℝ)) * u) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) (z / σ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [f, smul_eq_mul]
    have hexp_eq : Complex.exp (-(((σ * u) ^ 2 / 4 : ℝ) : ℂ) -
        Complex.I * ((z * (σ * u) / 2 : ℝ) : ℂ)) =
        Complex.exp (((-2 * Real.pi * u * (z / σ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      have h1 : (σ * u) ^ 2 / 4 = Real.pi * u ^ 2 := by
        rw [mul_pow, hσ_sq]; ring
      have h2 : -2 * Real.pi * u * (z / σ) = -(z * (σ * u) / 2) := by
        have hpi : Real.pi = σ ^ 2 / 4 := by linarith [hσ_sq]
        rw [hpi]; field_simp [hσ_pos.ne']; ring
      rw [h1, h2]; push_cast; ring
    rw [h2p, hexp_eq]; ring
  rw [hft, fourier_normHermite_gaussian (p := (2 : ℝ)) one_lt_two k (z / σ)]
  have hsub1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hsub1, Real.sqrt_one, Complex.ofReal_one, mul_one, div_one, h2p,
    mul_div_cancel₀ z hσ_pos.ne']
  congr 1
  congr 1
  have hsq_c : (σ : ℂ) ^ 2 = 4 * (Real.pi : ℂ) := by exact_mod_cast hσ_sq
  have hpi_c : (Real.pi : ℂ) = (σ : ℂ) ^ 2 / 4 := by rw [hsq_c]; ring
  have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  push_cast
  rw [hpi_c]
  field_simp [hσ_c]

/-- Exact action of `ouSchrodingerKernel` at the quarter-period $t = \pi/2 \in J^+$ on every
normalized multivariate Hermite polynomial $\Phi_\alpha$:
`ouSchrodingerKernel (ouHermitePoly α) x (π / 2) = (-i)^{|α|} ouHermitePoly α x`. -/
theorem ouSchrodingerKernel_ouHermitePoly_pi_div_two {m : ℕ} (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ouSchrodingerKernel (ouHermitePoly α) x (Real.pi / 2) =
      (-Complex.I) ^ (∑ j, α j) * ouHermitePoly α x := by
  have ht : Real.pi / 2 ∈ timeIntervalJPos := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  rw [ouSchrodingerKernel_of_mem_JPos (ouHermitePoly α) x ht]
  have hexp_pref : Complex.exp (Complex.I * (m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) / 2) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) := by
    congr 1; push_cast; ring
  have hpref : ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) / 2) /
      (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
        ((Real.sin (Real.pi / 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) =
      (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ^ m := by
    rw [hexp_pref, Real.sin_pi_div_two, Real.one_rpow, Complex.ofReal_one, mul_one,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), ← Complex.ofReal_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rw [hpref, Real.sin_pi_div_two, Complex.ofReal_one, mul_one]
  have hei_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hei_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hou_poly : ∀ y : EuclideanSpace ℝ (Fin m),
      ouHermitePoly α y = ∏ j : Fin m, (normHermite (α j) (y j) : ℂ) := fun y ↦ by
    rw [ouHermitePoly_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [normHermite_eq_eval_hermiteℝ, TauCeti.eval_hermiteℝ]
  let F : Fin m → ℝ → ℂ := fun j u ↦
    Complex.exp (-((u ^ 2 / 4 : ℝ) : ℂ) - Complex.I * (((x j) * u / 2 : ℝ) : ℂ)) *
      (normHermite (α j) u : ℂ)
  have hint_rew : (∫ y : EuclideanSpace ℝ (Fin m),
      Complex.exp (Complex.I * ouPhaseQuad (Real.pi / 2) x y / 4) * ouHermitePoly α y) =
      Complex.exp ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) *
        ∫ y : EuclideanSpace ℝ (Fin m), ∏ j : Fin m, F j (y j) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [ouPhaseQuad_apply, hei_pos, hei_neg, hou_poly y, Finset.prod_mul_distrib,
      ← Complex.exp_sum]
    have hny : ((‖y‖ : ℂ) ^ 2) = ∑ j : Fin m, ((y j : ℝ) : ℂ) ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq y
      exact_mod_cast h
    have hxy : (⟪x, y⟫_ℝ : ℂ) = ∑ j : Fin m, ((x j : ℝ) : ℂ) * ((y j : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    have hsum_arg : ∑ j : Fin m,
        (-(((y j) ^ 2 / 4 : ℝ) : ℂ) - Complex.I * (((x j) * (y j) / 2 : ℝ) : ℂ)) =
        -((‖y‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * (⟪x, y⟫_ℝ : ℂ) / 2 := by
      push_cast
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, hny]
      congr 1
      rw [← Finset.mul_sum, ← Finset.sum_div, hxy, mul_div_assoc]
    rw [hsum_arg, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination (((‖y‖ : ℂ) ^ 2 - (‖x‖ : ℂ) ^ 2) / 4) * Complex.I_sq
  have hpi_int : (∫ y : EuclideanSpace ℝ (Fin m), ∏ j : Fin m, F j (y j)) =
      ∏ j : Fin m, ∫ u : ℝ, F j u := by
    rw [← (PiLp.volume_preserving_toLp (Fin m)).map_eq,
      ← MeasurableEquiv.coe_toLp 2 (Fin m → ℝ),
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding.integral_map]
    exact integral_fintype_prod_volume_eq_prod F
  rw [hint_rew, hpi_int, mul_left_comm,
    show (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ^ m =
      ∏ _j : Fin m, (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_mul_distrib]
  have hprod_eval : (∏ j : Fin m,
      (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ u : ℝ, F j u) =
      (-Complex.I) ^ (∑ j, α j) * ouHermitePoly α x *
        Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    have h1 : ∀ j : Fin m,
        (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (∫ u : ℝ, F j u) =
          ((-Complex.I) ^ (α j) * (normHermite (α j) (x j) : ℂ)) *
            Complex.exp (-(((x j) ^ 2 / 4 : ℝ) : ℂ)) :=
      fun j ↦ integral_one_dim_hermite_quarter_pi (α j) (x j)
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← hou_poly x, ← Complex.exp_sum]
    congr 2
    rw [EuclideanSpace.real_norm_sq_eq]; push_cast
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [hprod_eval, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

private lemma conj_bargmannPsi_ouHermitePoly {m : ℕ} (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    starRingEnd ℂ (bargmannPsi (ouHermitePoly α) x) = bargmannPsi (ouHermitePoly α) x := by
  rw [bargmannPsi_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, ouHermitePoly_apply,
    map_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ Complex.conj_ofReal _

private lemma coeFn_toLp_volume_of_isInClassK {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ) :
    ((hφ.memLp_two_ouGaussianMeasure).toLp φ : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] φ := by
  have h_ac : (volume : Measure (EuclideanSpace ℝ (Fin m))) ≪ ouGaussianMeasure m := by
    rw [ouGaussianMeasure_eq_withDensity]
    exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
      (measurable_ouGaussianDensity m).aemeasurable
      (Filter.Eventually.of_forall (ouGaussianDensity_pos m))
  exact (hφ.memLp_two_ouGaussianMeasure).coeFn_toLp.filter_mono h_ac.ae_le

private lemma ouHermiteBasis_repr_isInClassK_eq_integral {m : ℕ}
    {fn : EuclideanSpace ℝ (Fin m) → ℂ} (hfn : IsInClassK fn) (α : Fin m → ℕ) :
    (ouHermiteBasis m).repr ((hfn.memLp_two_ouGaussianMeasure).toLp fn) α =
      (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin m),
          bargmannPsi (ouHermitePoly α) x * bargmannPsi fn x := by
  let U := bargmannL2Equiv ℂ (E := ℂ) m
  rw [(ouHermiteBasis m).repr_apply_apply, ouHermiteBasis_eq_toLp m α, ← U.inner_map_map]
  set c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 4)
  have hU_coe : ∀ (g : EuclideanSpace ℝ (Fin m) → ℂ) (hg : IsInClassK g),
      (U ((hg.memLp_two_ouGaussianMeasure).toLp g) : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
        fun x ↦ (c : ℂ) * bargmannPsi g x := by
    intro g hg
    filter_upwards [coeFn_bargmannL2Equiv ℂ (E := ℂ) m ((hg.memLp_two_ouGaussianMeasure).toLp g),
      coeFn_toLp_volume_of_isInClassK hg] with x hx1 hx2
    rw [hx1, Complex.real_smul, bargmannPsi_apply, hx2, ← bargmannPsi_apply]
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(U ((isInClassK_ouHermitePoly α).memLp_two_ouGaussianMeasure.toLp
        (ouHermitePoly α)) : EuclideanSpace ℝ (Fin m) → ℂ) x,
      (U ((hfn.memLp_two_ouGaussianMeasure).toLp fn) : EuclideanSpace ℝ (Fin m) → ℂ) x⟫_ℂ)
      =ᵐ[volume]
      fun x ↦ (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        (bargmannPsi (ouHermitePoly α) x * bargmannPsi fn x) := by
    filter_upwards [hU_coe (ouHermitePoly α) (isInClassK_ouHermitePoly α), hU_coe fn hfn] with
      x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      conj_bargmannPsi_ouHermitePoly]
    have hc2 : (c : ℂ) * (c : ℂ) = (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
      dsimp [c]
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
      congr 2; ring
    calc ((c : ℂ) * bargmannPsi fn x) * ((c : ℂ) * bargmannPsi (ouHermitePoly α) x)
        = ((c : ℂ) * (c : ℂ)) * (bargmannPsi (ouHermitePoly α) x * bargmannPsi fn x) := by ring
      _ = _ := by rw [hc2]
  rw [integral_congr_ae hae, integral_const_mul]

private lemma ouHermiteBasis_repr_ouSchrodingerKernel_pi_div_two {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ) (α : Fin m → ℕ) :
    let ht : Real.pi / 2 ∈ timeIntervalJ :=
      Or.inl ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    (ouHermiteBasis m).repr
        ((isInClassK_ouSchrodingerKernel hφ ht).memLp_two_ouGaussianMeasure.toLp
          (fun x ↦ ouSchrodingerKernel φ x (Real.pi / 2))) α =
      (-Complex.I) ^ (∑ j, α j) *
        (ouHermiteBasis m).repr ((hφ.memLp_two_ouGaussianMeasure).toLp φ) α := by
  intro ht
  have ht_pos : Real.pi / 2 ∈ timeIntervalJPos := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  rw [ouHermiteBasis_repr_isInClassK_eq_integral (isInClassK_ouSchrodingerKernel hφ ht) α,
    ouHermiteBasis_repr_isInClassK_eq_integral hφ α]
  obtain ⟨_, ψ_α, hψ_α⟩ := id (isInClassK_ouHermitePoly α)
  obtain ⟨_, ψ, hψ⟩ := id hφ
  have hcot_pi2 : Real.cot (Real.pi / 2) = 0 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  have hker_pt : ∀ (g : EuclideanSpace ℝ (Fin m) → ℂ) (hg : IsInClassK g)
      (x : EuclideanSpace ℝ (Fin m)),
      bargmannPsi (fun z ↦ ouSchrodingerKernel g z (Real.pi / 2)) x =
        (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∫ y : EuclideanSpace ℝ (Fin m),
            Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / 2) * bargmannPsi g y := by
    intro g hg x
    rw [bargmannPsi_ouSchrodingerKernel_of_mem_JPos hg ht_pos x]
    have hexp_pref : Complex.exp (Complex.I * (m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) / 2) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) := by
      congr 1; push_cast; ring
    rw [hexp_pref, Real.sin_pi_div_two, Real.one_rpow, Complex.ofReal_one, mul_one,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), hcot_pi2,
      Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one, mul_one]
    congr 1
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [zero_mul, zero_div, Complex.exp_zero, one_mul, smul_eq_mul, inner_smul_right,
      real_inner_comm]
    congr 2
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi_c]; ring
  let G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℂ := fun p ↦
    bargmannPsi (ouHermitePoly α) p.1 *
      Complex.exp (-Complex.I * ((⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) / 2) * bargmannPsi φ p.2
  have hG_int : Integrable G (volume.prod volume) := by
    have hdom : Integrable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ‖ψ_α p.1‖ * ‖ψ p.2‖)
        (volume.prod volume) :=
      ψ_α.integrable.norm.mul_prod ψ.integrable.norm
    have hG_cont : Continuous G := by
      have h1 : bargmannPsi (ouHermitePoly α) = ψ_α := (funext hψ_α).symm
      have h2 : bargmannPsi φ = ψ := (funext hψ).symm
      dsimp only [G]; rw [h1, h2]
      exact ((ψ_α.continuous.comp continuous_fst).mul
        (Complex.continuous_exp.comp
          (((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.inner continuous_snd))).div_const 2)))).mul
        (ψ.continuous.comp continuous_snd)
    refine hdom.mono' hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, ← hψ_α p.1, ← hψ p.2]
    have hphase : ‖Complex.exp (-Complex.I * ((⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) / 2)‖ = 1 := by
      have harg : -Complex.I * ((⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) / 2 =
          ((-⟪p.1, p.2⟫_ℝ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hphase, mul_one]
  have hlhs_int : (∫ x : EuclideanSpace ℝ (Fin m),
      bargmannPsi (ouHermitePoly α) x *
        bargmannPsi (fun z ↦ ouSchrodingerKernel φ z (Real.pi / 2)) x) =
      (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin m), ∫ y : EuclideanSpace ℝ (Fin m), G (x, y) := by
    simp_rw [hker_pt φ hφ]
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only [G]; ring)
  have hswap : (∫ x : EuclideanSpace ℝ (Fin m), ∫ y : EuclideanSpace ℝ (Fin m), G (x, y)) =
      ∫ y : EuclideanSpace ℝ (Fin m), ∫ x : EuclideanSpace ℝ (Fin m), G (x, y) :=
    (integral_prod G hG_int).symm.trans (integral_prod_symm G hG_int)
  have hrhs_int : (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      (∫ y : EuclideanSpace ℝ (Fin m), ∫ x : EuclideanSpace ℝ (Fin m), G (x, y)) =
      (-Complex.I) ^ (∑ j, α j) *
        ∫ y : EuclideanSpace ℝ (Fin m),
          bargmannPsi (ouHermitePoly α) y * bargmannPsi φ y := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hinner_y : (∫ x : EuclideanSpace ℝ (Fin m), G (x, y)) =
        bargmannPsi φ y *
          ∫ x : EuclideanSpace ℝ (Fin m),
            Complex.exp (-Complex.I * ((⟪y, x⟫_ℝ : ℝ) : ℂ) / 2) *
              bargmannPsi (ouHermitePoly α) x := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [G]
      rw [real_inner_comm y x]
      ring
    rw [hinner_y, mul_left_comm _ (bargmannPsi φ y),
      ← hker_pt (ouHermitePoly α) (isInClassK_ouHermitePoly α) y]
    have hpoly_val : bargmannPsi
        (fun z ↦ ouSchrodingerKernel (ouHermitePoly α) z (Real.pi / 2)) y =
        (-Complex.I) ^ (∑ j, α j) * bargmannPsi (ouHermitePoly α) y := by
      rw [bargmannPsi_apply, ouSchrodingerKernel_ouHermitePoly_pi_div_two α y,
        bargmannPsi_apply, Complex.real_smul, Complex.real_smul]
      ring
    rw [hpoly_val]
    ring
  rw [hlhs_int, hswap, hrhs_int]
  ring

private lemma hasDerivAt_repr_ouSchrodingerKernel_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ) (α : Fin m → ℕ)
    {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    let H : ℝ → ℂ := fun s ↦
      (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin m),
          bargmannPsi (ouHermitePoly α) x *
            bargmannPsi (fun z ↦ ouSchrodingerKernel φ z s) x
    HasDerivAt H (-Complex.I * ((∑ j, α j : ℕ) : ℂ) * H t) t := by
  intro H
  set a : ℝ := t / 2
  set b : ℝ := (t + Real.pi) / 2
  have ha_pos : 0 < a := half_pos ht.1
  have hb_lt : b < Real.pi := by dsimp [b]; linarith [ht.2]
  have ht_mem : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩
  have hsub_JPos : ∀ s ∈ Set.Ioo a b, s ∈ timeIntervalJPos :=
    fun s hs ↦ ⟨ha_pos.trans hs.1, hs.2.trans hb_lt⟩
  obtain ⟨_, ψ_α, hψ_α⟩ := id (isInClassK_ouHermitePoly α)
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    exists_bound_ouOperator_ouSchrodingerKernel_JPos hφ (a := a) (b := b) ha_pos hb_lt
  let F : ℝ → EuclideanSpace ℝ (Fin m) → ℂ := fun s x ↦
    bargmannPsi (ouHermitePoly α) x * bargmannPsi (fun z ↦ ouSchrodingerKernel φ z s) x
  let F' : ℝ → EuclideanSpace ℝ (Fin m) → ℂ := fun s x ↦
    bargmannPsi (ouHermitePoly α) x *
      (Complex.I * bargmannPsi (ouOperator (fun z ↦ ouSchrodingerKernel φ z s)) x)
  have hF_int : ∀ s ∈ Set.Ioo a b, Integrable (F s) volume := by
    intro s hs
    obtain ⟨_, ψ_s, hψ_s⟩ := isInClassK_ouSchrodingerKernel hφ (Or.inl (hsub_JPos s hs))
    refine ((ψ_α.memLp 2 volume).integrable_mul (ψ_s.memLp 2 volume)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, F]
    rw [hψ_α x, hψ_s x]
  have hdiff : ∀ (x : EuclideanSpace ℝ (Fin m)), ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F u x) (F' s x) s := by
    intro x s hs
    have hd := (hasDerivAt_ouSchrodingerKernel_JPos hφ x (hsub_JPos s hs)).const_mul
      (bargmannPsi (ouHermitePoly α) x * ((Real.exp (-‖x‖ ^ 2 / 4) : ℝ) : ℂ))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp only [F]
      nth_rw 2 [bargmannPsi_apply]
      rw [Complex.real_smul]; ring
    · change _ = bargmannPsi (ouHermitePoly α) x *
        (Complex.I * (Real.exp (-‖x‖ ^ 2 / 4) •
          ouOperator (fun z ↦ ouSchrodingerKernel φ z s) x))
      rw [Complex.real_smul]; ring
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
    C * (‖ψ_α x‖ + ‖x‖ * ‖ψ_α x‖ + ‖x‖ ^ 2 * ‖ψ_α x‖)
  have hbound_int : Integrable bound volume :=
    ((ψ_α.integrable.norm.add (integrable_norm_mul_schwartz' ψ_α)).add
      (integrable_norm_sq_mul_schwartz' ψ_α)).const_mul C
  have hbound_pt : ∀ (x : EuclideanSpace ℝ (Fin m)), ∀ s ∈ Set.Ioo a b,
      ‖F' s x‖ ≤ bound x := by
    intro x s hs
    dsimp only [F', bound]
    rw [← hψ_α x, norm_mul, norm_mul, Complex.norm_I, one_mul, bargmannPsi_apply, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hC_bd' : ‖ouOperator (fun y ↦ ouSchrodingerKernel φ y s) x‖ ≤
        C * (1 + ‖x‖ + ‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 / 4) := by
      simpa only [norm_mul, Complex.norm_I, one_mul] using hC_bd x s hs
    have h1 := mul_le_mul_of_nonneg_left hC_bd' (Real.exp_pos (-‖x‖ ^ 2 / 4)).le
    have hexp_cancel : Real.exp (-‖x‖ ^ 2 / 4) *
        (C * (1 + ‖x‖ + ‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 / 4)) =
        C * (1 + ‖x‖ + ‖x‖ ^ 2) := by
      calc Real.exp (-‖x‖ ^ 2 / 4) * (C * (1 + ‖x‖ + ‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 / 4))
          = C * (1 + ‖x‖ + ‖x‖ ^ 2) *
              (Real.exp (-‖x‖ ^ 2 / 4) * Real.exp (‖x‖ ^ 2 / 4)) := by ring
        _ = C * (1 + ‖x‖ + ‖x‖ ^ 2) * 1 := by
              rw [← Real.exp_add, show -‖x‖ ^ 2 / 4 + ‖x‖ ^ 2 / 4 = 0 by ring, Real.exp_zero]
        _ = C * (1 + ‖x‖ + ‖x‖ ^ 2) := mul_one _
    rw [hexp_cancel] at h1
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg (ψ_α x))).trans_eq (by ring)
  have hF't_meas : AEStronglyMeasurable (F' t) volume := by
    have hKt := (isInClassK_ouSchrodingerKernel hφ (Or.inl ht)).ouOperator
    obtain ⟨_, ψ_op, hψ_op⟩ := hKt
    have hcont : Continuous (F' t) := by
      have heq : F' t = fun x ↦ ψ_α x * (Complex.I * ψ_op x) := by
        ext x; dsimp only [F']; rw [hψ_α x, hψ_op x]
      rw [heq]
      exact ψ_α.continuous.mul (continuous_const.mul ψ_op.continuous)
    exact hcont.aestronglyMeasurable
  have hnhds : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo a b := isOpen_Ioo.mem_nhds ht_mem
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ht_mem)
    (hnhds.mono fun s hs ↦ (hF_int s hs).aestronglyMeasurable)
    (hF_int t ht_mem) hF't_meas
    (Filter.Eventually.of_forall fun x s hs ↦ hbound_pt x s hs)
    hbound_int
    (Filter.Eventually.of_forall fun x s hs ↦ hdiff x s hs)).2
  refine (hint_deriv.const_mul (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ)).congr_deriv ?_
  have hpull_I : (∫ x : EuclideanSpace ℝ (Fin m), F' t x) =
      Complex.I * ∫ x : EuclideanSpace ℝ (Fin m),
        bargmannPsi (ouHermitePoly α) x *
          bargmannPsi (ouOperator (fun z ↦ ouSchrodingerKernel φ z t)) x := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only [F']; ring)
  have hKt : IsInClassK (fun z ↦ ouSchrodingerKernel φ z t) :=
    isInClassK_ouSchrodingerKernel hφ (Or.inl ht)
  have hrepr_op := ouHermiteBasis_repr_isInClassK_eq_integral hKt.ouOperator α
  have hrepr_t := ouHermiteBasis_repr_isInClassK_eq_integral hKt α
  have heig := ouHermiteBasis_repr_ouOperator hKt α
  rw [hpull_I, mul_left_comm _ Complex.I, ← hrepr_op, heig, hrepr_t]
  dsimp only [H]
  ring

/-! ### 2. Identification of `ouUnitaryGroup` with `ouSchrodingerKernel` on $J$ -/

/-- Semigroup identification on $J^+ = (0, \pi)$: for every $\varphi \in \mathscr{K}(\mathbb{R}^m)$
and $t \in J^+$, $e^{it\mathscr{L}} \varphi$ coincides in $L^2(\mathbb{R}^m, d\gamma)$ with the
explicit oscillatory integral kernel `x ↦ ouSchrodingerKernel φ x t`. -/
theorem ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ) =
      (isInClassK_ouSchrodingerKernel hφ (Or.inl ht)).memLp_two_ouGaussianMeasure.toLp
        (fun x ↦ ouSchrodingerKernel φ x t) := by
  apply (ouHermiteBasis m).repr.injective
  ext α
  rw [ouHermiteBasis_repr_ouUnitaryGroup,
    ouHermiteBasis_repr_isInClassK_eq_integral
      (isInClassK_ouSchrodingerKernel hφ (Or.inl ht)) α]
  let H : ℝ → ℂ := fun s ↦
    (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : EuclideanSpace ℝ (Fin m),
        bargmannPsi (ouHermitePoly α) x *
          bargmannPsi (fun z ↦ ouSchrodingerKernel φ z s) x
  change Complex.exp (-Complex.I * (t : ℂ) * ((∑ j, α j : ℕ) : ℂ)) *
      (ouHermiteBasis m).repr ((hφ.memLp_two_ouGaussianMeasure).toLp φ) α = H t
  set k : ℂ := ((∑ j, α j : ℕ) : ℂ)
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ) * k) * H s
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt g 0 s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * k))
        (Complex.I * k * Complex.exp (Complex.I * (s : ℂ) * k)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ) * k) (Complex.I * k) s := by
        simpa [mul_assoc, mul_comm k] using
          ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const k
      simpa only [Function.comp_def, mul_comm (Complex.exp _)] using
        (Complex.hasDerivAt_exp (Complex.I * (s : ℂ) * k)).comp s hlin
    exact (hexp.mul (hasDerivAt_repr_ouSchrodingerKernel_JPos hφ α hs)).congr_deriv (by ring)
  have hpi2 : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hg_const : g t = g (Real.pi / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 Real.pi).isPreconnected
      (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hg_deriv s hs).deriv)
      ht hpi2
  have hH_pi2 : H (Real.pi / 2) =
      (-Complex.I) ^ (∑ j, α j) *
        (ouHermiteBasis m).repr ((hφ.memLp_two_ouGaussianMeasure).toLp φ) α := by
    dsimp only [H]
    rw [← ouHermiteBasis_repr_isInClassK_eq_integral
      (isInClassK_ouSchrodingerKernel hφ (Or.inl hpi2)) α]
    exact ouHermiteBasis_repr_ouSchrodingerKernel_pi_div_two hφ α
  have hexp_pi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * k) *
      (-Complex.I) ^ (∑ j, α j) = 1 := by
    have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * k =
        ((∑ j, α j : ℕ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [k]; ring
    have hei : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [h1, Complex.exp_nat_mul, hei, ← mul_pow]
    have hI : Complex.I * (-Complex.I) = 1 := by
      linear_combination -Complex.I_sq
    rw [hI, one_pow]
  have hg_pi2 : g (Real.pi / 2) =
      (ouHermiteBasis m).repr ((hφ.memLp_two_ouGaussianMeasure).toLp φ) α := by
    dsimp only [g]
    rw [hH_pi2, ← mul_assoc, hexp_pi2, one_mul]
  rw [hg_pi2] at hg_const
  calc Complex.exp (-Complex.I * (t : ℂ) * k) *
          (ouHermiteBasis m).repr ((hφ.memLp_two_ouGaussianMeasure).toLp φ) α
      = Complex.exp (-Complex.I * (t : ℂ) * k) * g t := by rw [hg_const]
    _ = H t := by
          dsimp only [g]
          rw [← mul_assoc, ← Complex.exp_add,
            show -Complex.I * (t : ℂ) * k + Complex.I * (t : ℂ) * k = 0 by ring,
            Complex.exp_zero, one_mul]

/-- Semigroup identification on $J = J^+ \cup J^- = (0, 2\pi) \setminus \{\pi\}$: for every
$\varphi \in \mathscr{K}(\mathbb{R}^m)$ and $t \in J$, $e^{it\mathscr{L}} \varphi$ coincides in
$L^2(\mathbb{R}^m, d\gamma)$ with `x ↦ ouSchrodingerKernel φ x t`. -/
theorem ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_J {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJ) :
    ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ) =
      (isInClassK_ouSchrodingerKernel hφ ht).memLp_two_ouGaussianMeasure.toLp
        (fun x ↦ ouSchrodingerKernel φ x t) := by
  rcases ht with ht_pos | ht_neg
  · exact ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_JPos hφ ht_pos
  · set s : ℝ := t - Real.pi
    have hs : s ∈ timeIntervalJPos := ⟨sub_pos.mpr ht_neg.1, by dsimp [s]; linarith [ht_neg.2]⟩
    have ht_eq : t = Real.pi + s := by dsimp [s]; ring
    have hsplit : ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ) =
        ouUnitaryGroup m Real.pi
          (ouUnitaryGroup m s ((hφ.memLp_two_ouGaussianMeasure).toLp φ)) := by
      nth_rw 1 [ht_eq]
      exact ouUnitaryGroup_add m Real.pi s _
    rw [hsplit, ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_JPos hφ hs]
    let negLIE : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
      LinearIsometryEquiv.neg ℝ
    have hmp_neg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin m) ↦ -x)
        (ouGaussianMeasure m) (ouGaussianMeasure m) :=
      ⟨measurable_neg, stdGaussian_map negLIE⟩
    apply Lp.ext
    have h1 := coeFn_ouUnitaryGroup_pi m
      ((isInClassK_ouSchrodingerKernel hφ (Or.inl hs)).memLp_two_ouGaussianMeasure.toLp
        (fun x ↦ ouSchrodingerKernel φ x s))
    have h2 := hmp_neg.quasiMeasurePreserving.ae_eq_comp
      (isInClassK_ouSchrodingerKernel hφ (Or.inl hs)).memLp_two_ouGaussianMeasure.coeFn_toLp
    have h3 := (isInClassK_ouSchrodingerKernel hφ (Or.inr ht_neg)).memLp_two_ouGaussianMeasure
      |>.coeFn_toLp
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx3]
    have hx2' : ((isInClassK_ouSchrodingerKernel hφ (Or.inl hs)).memLp_two_ouGaussianMeasure.toLp
        (fun z ↦ ouSchrodingerKernel φ z s) : EuclideanSpace ℝ (Fin m) → ℂ) (-x) =
        ouSchrodingerKernel φ (-x) s := hx2
    rw [hx2', ← ouSchrodingerKernel_add_pi φ x hs, show s + Real.pi = t by dsimp [s]; ring]

/-- Pointwise Lebesgue-almost-everywhere agreement of $e^{it\mathscr{L}} \varphi$ with the
explicit oscillatory kernel `ouSchrodingerKernel φ · t` for $\varphi \in \mathscr{K}(\mathbb{R}^m)$
and $t \in J$. -/
theorem coeFn_ouUnitaryGroup_eq_ouSchrodingerKernel_volume {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJ) :
    ⇑(ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ)) =ᵐ[volume]
      fun x ↦ ouSchrodingerKernel φ x t := by
  rw [ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_J hφ ht]
  exact coeFn_toLp_volume_of_isInClassK (isInClassK_ouSchrodingerKernel hφ ht)

/-- Bargmann–Fourier intertwining representation (Proposition 1.2, Eq. (1.24)) for
$e^{it\mathscr{L}} \varphi$ when $\varphi \in \mathscr{K}(\mathbb{R}^m)$ and
$t \in J^+ = (0, \pi)$: almost everywhere on $\mathbb{R}^m$,
$e^{-|x|^2/4} (e^{it\mathscr{L}} \varphi)(x) =
\frac{(4\pi)^{-m/2} e^{imt/2}}{e^{i\pi m/4} (\sin t)^{m/2}} e^{i \cot t |x|^2 / 4}
\mathscr{F}(e^{i \cot t |\cdot|^2 / 4} \psi)(\frac{x}{4\pi \sin t})$. -/
theorem bargmannPsi_ouUnitaryGroup_of_mem_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    bargmannPsi (ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ)) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin m) ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
              bargmannPsi φ z)
            ((1 / (4 * Real.pi * Real.sin t)) • x) := by
  filter_upwards [coeFn_ouUnitaryGroup_eq_ouSchrodingerKernel_volume hφ (Or.inl ht)] with x hx
  rw [bargmannPsi_apply, hx]
  exact bargmannPsi_ouSchrodingerKernel_of_mem_JPos hφ ht x

/-- Bargmann–Fourier intertwining representation for $e^{it\mathscr{L}} \varphi$ when
$\varphi \in \mathscr{K}(\mathbb{R}^m)$ and $t \in J^- = (\pi, 2\pi)$. -/
theorem bargmannPsi_ouUnitaryGroup_of_mem_JNeg {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : t ∈ timeIntervalJNeg) :
    bargmannPsi (ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ)) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin m) ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * 3 * (Real.pi : ℂ) * (m : ℂ) / 4) *
              (((abs (Real.sin t) : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
              bargmannPsi φ z)
            ((1 / (4 * Real.pi * Real.sin t)) • x) := by
  filter_upwards [coeFn_ouUnitaryGroup_eq_ouSchrodingerKernel_volume hφ (Or.inr ht)] with x hx
  rw [bargmannPsi_apply, hx]
  exact bargmannPsi_ouSchrodingerKernel_of_mem_JNeg hφ ht x

private lemma ouUnitaryGroup_add_int_mul_two_pi' (m : ℕ) (t : ℝ) (k : ℤ) :
    ouUnitaryGroup m (t + (k : ℝ) * (2 * Real.pi)) = ouUnitaryGroup m t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show t + ((k : ℝ) + 1) * (2 * Real.pi) =
      (t + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, ouUnitaryGroup_periodic, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have hper := ouUnitaryGroup_periodic m (t + (-(k : ℝ) - 1) * (2 * Real.pi))
    rw [show (t + (-(k : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
      t + (-(k : ℝ)) * (2 * Real.pi) by ring, ih] at hper
    exact hper.symm

private lemma isInClassK_comp_neg {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hφ : IsInClassK φ) : IsInClassK (fun x ↦ φ (-x)) := by
  obtain ⟨hφ_sm, ψ, hψ⟩ := hφ
  refine ⟨hφ_sm.comp contDiff_neg,
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ, fun x ↦ ?_⟩
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.neg_apply, hψ (-x), bargmannPsi_apply, bargmannPsi_apply, norm_neg]

/-- Global invariance of Garofalo's class $\mathscr{K}(\mathbb{R}^m)$ under the unitary group
$e^{it\mathscr{L}}$ for all $t \in \mathbb{R}$ (Remark 1.3): for every
$\varphi \in \mathscr{K}(\mathbb{R}^m)$ and every $t \in \mathbb{R}$, there exists a smooth
representative $\varphi_t \in \mathscr{K}(\mathbb{R}^m)$ whose $L^2(\mathbb{R}^m, d\gamma)$
class equals $e^{it\mathscr{L}} \varphi$. -/
theorem exists_isInClassK_ouUnitaryGroup {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ) (t : ℝ) :
    ∃ (φ_t : EuclideanSpace ℝ (Fin m) → ℂ) (hφ_t : IsInClassK φ_t),
      ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ) =
        (hφ_t.memLp_two_ouGaussianMeasure).toLp φ_t := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  let t₁ : ℝ := t - (k : ℝ) * (2 * Real.pi)
  have ht_eq : t = t₁ + (k : ℝ) * (2 * Real.pi) := by dsimp only [t₁]; ring
  have ht₁_nn : 0 ≤ t₁ := by
    dsimp only [t₁, k]
    linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))]
  have ht₁_lt : t₁ < 2 * Real.pi := by
    dsimp only [t₁, k]
    linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]
  rw [ht_eq, ouUnitaryGroup_add_int_mul_two_pi']
  by_cases ht0 : t₁ = 0
  · rw [ht0]
    exact ⟨φ, hφ, by simp⟩
  · by_cases htpi : t₁ = Real.pi
    · rw [htpi]
      have hnegK := isInClassK_comp_neg hφ
      refine ⟨fun x ↦ φ (-x), hnegK, ?_⟩
      let negLIE : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
        LinearIsometryEquiv.neg ℝ
      have hmp_neg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin m) ↦ -x)
          (ouGaussianMeasure m) (ouGaussianMeasure m) :=
        ⟨measurable_neg, stdGaussian_map negLIE⟩
      apply Lp.ext
      filter_upwards [coeFn_ouUnitaryGroup_pi m ((hφ.memLp_two_ouGaussianMeasure).toLp φ),
        hmp_neg.quasiMeasurePreserving.ae_eq_comp hφ.memLp_two_ouGaussianMeasure.coeFn_toLp,
        hnegK.memLp_two_ouGaussianMeasure.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, hx3]
      exact hx2
    · have htJ : t₁ ∈ timeIntervalJ := by
        rcases lt_trichotomy t₁ Real.pi with hlt | heq | hgt
        · exact Or.inl ⟨lt_of_le_of_ne ht₁_nn (Ne.symm ht0), hlt⟩
        · exact absurd heq htpi
        · exact Or.inr ⟨hgt, ht₁_lt⟩
      exact ⟨fun x ↦ ouSchrodingerKernel φ x t₁, isInClassK_ouSchrodingerKernel hφ htJ,
        ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_J hφ htJ⟩

/-! ### 3. Density Extension of Eq. (1.24) to $L^2(\mathbb{R}^m, d\gamma)$ -/

private lemma memLp_unit_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w : X → ℂ} (hw_meas : AEStronglyMeasurable w μ) (hw_norm : ∀ x, ‖w x‖ = 1)
    (g : Lp ℂ 2 μ) : MemLp (fun x ↦ w x * (g : X → ℂ) x) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ w x * (g : X → ℂ) x) μ :=
    hw_meas.mul (Lp.aestronglyMeasurable g)
  have heq : eLpNorm (fun x ↦ w x * (g : X → ℂ) x) 2 μ = eLpNorm g 2 μ :=
    eLpNorm_congr_norm_ae hmeas (Lp.aestronglyMeasurable g)
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, hw_norm x, one_mul])
  rw [memLp_iff, heq]
  exact Lp.eLpNorm_lt_top g

private noncomputable def unitMulL2LI {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℂ) (hw_meas : AEStronglyMeasurable w μ) (hw_norm : ∀ x, ‖w x‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun g := (memLp_unit_mul μ hw_meas hw_norm g).toLp (fun x ↦ w x * (g : X → ℂ) x)
  map_add' g₁ g₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
    simp only [Pi.add_apply, hx, mul_add]
  map_smul' z g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [Lp.coeFn_smul z g] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul, mul_left_comm]
  norm_map' g := (Lp.norm_toLp _ (memLp_unit_mul μ hw_meas hw_norm g)).trans <| by
    rw [Lp.norm_def, eLpNorm_congr_norm_ae (f := fun x ↦ w x * (g : X → ℂ) x)
      (hw_meas.mul (Lp.aestronglyMeasurable g)) (Lp.aestronglyMeasurable g)
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, hw_norm x, one_mul])]

private lemma coeFn_unitMulL2LI {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℂ) (hw_meas : AEStronglyMeasurable w μ) (hw_norm : ∀ x, ‖w x‖ = 1)
    (g : Lp ℂ 2 μ) :
    (unitMulL2LI μ w hw_meas hw_norm g : X → ℂ) =ᵐ[μ] fun x ↦ w x * (g : X → ℂ) x :=
  (memLp_unit_mul μ hw_meas hw_norm g).coeFn_toLp

private def chirpWeight {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.exp (Complex.I * (c : ℂ) * (‖x‖ ^ 2 : ℝ) / 4)

private lemma continuous_chirpWeight {m : ℕ} (c : ℝ) :
    Continuous (chirpWeight (m := m) c) := by
  unfold chirpWeight; fun_prop

private lemma norm_chirpWeight {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖chirpWeight c x‖ = 1 := by
  dsimp only [chirpWeight]
  have harg : Complex.I * (c : ℂ) * (‖x‖ ^ 2 : ℝ) / 4 =
      ((c * ‖x‖ ^ 2 / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma quasiMeasurePreserving_inv_smul_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : 0 < α) :
    QuasiMeasurePreserving (fun x : E ↦ α⁻¹ • x) volume volume := by
  refine ⟨(measurable_const_smul α⁻¹).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hα.ne')]
  exact Measure.smul_absolutelyContinuous

private lemma eLpNorm_dilateL2_eq_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : 0 < α) {g : E → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x : E ↦ (α ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (α⁻¹ • x)) 2 volume =
      eLpNorm g 2 volume := by
  have hg_comp : AEStronglyMeasurable (fun x : E ↦ g (α⁻¹ • x)) volume :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_smul_space hα)
  change eLpNorm ((α ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    fun x : E ↦ g (α⁻¹ • x)) 2 volume = eLpNorm g 2 volume
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hα.le _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_comp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    Measure.lintegral_comp_inv_smul volume
      (fun y : E ↦ ‖g y‖ₑ ^ (2 : ℝ≥0∞).toReal) hα.ne',
    abs_of_pos (pow_pos hα (Module.finrank ℝ E)),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (pow_pos hα (Module.finrank ℝ E)),
    ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hα.le _)]
  have hprod : α ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ((α ^ Module.finrank ℝ E) ^ (1 / (2 : ℝ≥0∞).toReal)) = 1 := by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      ← Real.rpow_natCast α (Module.finrank ℝ E),
      ← Real.rpow_mul hα.le, ← Real.rpow_add hα,
      show -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) * (1 / 2) = 0 by ring,
      Real.rpow_zero]
  rw [hprod, ENNReal.ofReal_one, one_mul]

private lemma memLp_dilateL2_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : 0 < α) (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun x : E ↦ (α ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
      (g : E → ℂ) (α⁻¹ • x)) 2 volume := by
  rw [memLp_iff, eLpNorm_dilateL2_eq_space hα (Lp.aestronglyMeasurable g)]
  exact Lp.eLpNorm_lt_top g

private noncomputable def dilateL2LI (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) (hα : 0 < α) :
    Lp ℂ 2 (volume : Measure E) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun g := (memLp_dilateL2_space hα g).toLp
    (fun x : E ↦ (α ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • (g : E → ℂ) (α⁻¹ • x))
  map_add' g₁ g₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(quasiMeasurePreserving_inv_smul_space (E := E) hα).ae_eq_comp
      (Lp.coeFn_add g₁ g₂)] with x hx
    dsimp only [Pi.add_apply, Function.comp_apply] at hx ⊢
    rw [hx, smul_add]
  map_smul' z g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(quasiMeasurePreserving_inv_smul_space (E := E) hα).ae_eq_comp
      (Lp.coeFn_smul z g)] with x hx
    dsimp only [Pi.smul_apply, Function.comp_apply] at hx ⊢
    rw [hx, smul_comm]
  norm_map' g := (Lp.norm_toLp _ (memLp_dilateL2_space hα g)).trans <| by
    rw [Lp.norm_def, eLpNorm_dilateL2_eq_space hα (Lp.aestronglyMeasurable g)]

private lemma coeFn_dilateL2LI {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : 0 < α) (g : Lp ℂ 2 (volume : Measure E)) :
    (dilateL2LI E α hα g : E → ℂ) =ᵐ[volume]
      fun x : E ↦ (α ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • (g : E → ℂ) (α⁻¹ • x) :=
  (memLp_dilateL2_space hα g).coeFn_toLp

/-- Bargmann–Fourier intertwining representation (Eq. (1.24)) for general initial data
$f_0 \in L^2(\mathbb{R}^m, d\gamma)$ whose Bargmann transform $\psi = e^{-|\cdot|^2/4} f_0$ is
Bochner integrable on $\mathbb{R}^m$: for every $t \in J^+ = (0, \pi)$, almost everywhere with
respect to Lebesgue measure,
$e^{-|x|^2/4} (e^{it\mathscr{L}} f_0)(x) =
\frac{(4\pi)^{-m/2} e^{imt/2}}{e^{i\pi m/4} (\sin t)^{m/2}} e^{i \cot t |x|^2 / 4}
\mathscr{F}(e^{i \cot t |\cdot|^2 / 4} \psi)(\frac{x}{4\pi \sin t})$. -/
theorem bargmannPsi_ouUnitaryGroup_lp_of_integrable {m : ℕ}
    (f₀ : Lp ℂ 2 (ouGaussianMeasure m)) {t : ℝ} (ht : t ∈ timeIntervalJPos)
    (hint_psi : Integrable (bargmannPsi f₀) volume) :
    bargmannPsi (ouUnitaryGroup m t f₀) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin m) ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
              bargmannPsi f₀ z)
            ((1 / (4 * Real.pi * Real.sin t)) • x) := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  set α : ℝ := 4 * Real.pi * Real.sin t
  have hα_pos : 0 < α := mul_pos (mul_pos four_pos Real.pi_pos) hsin_pos
  let U := bargmannL2Equiv ℂ (E := ℂ) m
  let phase_c : ℂ := Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
    Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)
  let M_cot := unitMulL2LI (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (chirpWeight (Real.cot t)) (continuous_chirpWeight (Real.cot t)).aestronglyMeasurable
    (norm_chirpWeight (Real.cot t))
  let D_α := dilateL2LI (EuclideanSpace ℝ (Fin m)) α hα_pos
  let F_L2 := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ
  let T₁ : Lp ℂ 2 (ouGaussianMeasure m) → Lp ℂ 2 volume := fun f ↦ U (ouUnitaryGroup m t f)
  let T₂ : Lp ℂ 2 (ouGaussianMeasure m) → Lp ℂ 2 volume :=
    fun f ↦ phase_c • M_cot (D_α (F_L2 (M_cot (U f))))
  have hT₁_cont : Continuous T₁ := U.continuous.comp (ouUnitaryGroup m t).continuous
  have hT₂_cont : Continuous T₂ :=
    (M_cot.continuous.comp (D_α.continuous.comp
      (F_L2.continuous.comp (M_cot.continuous.comp U.continuous)))).const_smul phase_c
  set c_m : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 4)
  have hc_m_pos : 0 < c_m := Real.rpow_pos_of_pos (by positivity) _
  have hc_m_ne : (c_m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_m_pos.ne'
  have hT₂_eval : ∀ (g₀ : Lp ℂ 2 (ouGaussianMeasure m)),
      Integrable (bargmannPsi g₀) volume →
      (T₂ g₀ : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin m) ↦
          (c_m : ℂ) *
            (((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
                (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
                  ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
              𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
                Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
                  bargmannPsi g₀ z)
                ((1 / (4 * Real.pi * Real.sin t)) • x)) := by
    intro g₀ hg₀_int
    let h_fn : EuclideanSpace ℝ (Fin m) → ℂ := fun z ↦ chirpWeight (Real.cot t) z * bargmannPsi g₀ z
    have hh_int : Integrable h_fn volume := by
      refine hg₀_int.norm.mono'
        ((continuous_chirpWeight (Real.cot t)).aestronglyMeasurable.mul
          hg₀_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [h_fn]
      rw [norm_mul, norm_chirpWeight, one_mul]
    have hMcot_ae : (M_cot (U g₀) : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
        fun z ↦ (c_m : ℂ) * h_fn z := by
      filter_upwards [coeFn_unitMulL2LI volume (chirpWeight (Real.cot t))
        (continuous_chirpWeight (Real.cot t)).aestronglyMeasurable
        (norm_chirpWeight (Real.cot t)) (U g₀),
        coeFn_bargmannL2Equiv ℂ (E := ℂ) m g₀] with z hz1 hz2
      rw [hz1, hz2, Complex.real_smul]
      dsimp only [h_fn, c_m]
      ring
    have hh_L2 : MemLp h_fn 2 volume := by
      have hscaled : MemLp (fun z ↦ (c_m : ℂ)⁻¹ • (M_cot (U g₀) : _ → ℂ) z) 2 volume :=
        (Lp.memLp (M_cot (U g₀))).const_smul (c_m : ℂ)⁻¹
      refine hscaled.ae_eq ?_
      filter_upwards [hMcot_ae] with z hz
      rw [hz, smul_eq_mul, inv_mul_cancel_left₀ hc_m_ne]
    have hMcot_eq : M_cot (U g₀) = (c_m : ℂ) • hh_L2.toLp h_fn := by
      apply Lp.ext
      filter_upwards [hMcot_ae, Lp.coeFn_smul (c_m : ℂ) (hh_L2.toLp h_fn),
        hh_L2.coeFn_toLp] with z hz1 hz2 hz3
      rw [hz1, hz2, Pi.smul_apply, hz3, smul_eq_mul]
    have hF_eq : F_L2 (M_cot (U g₀)) = (c_m : ℂ) • (𝓕 (hh_L2.toLp h_fn) : Lp ℂ 2 volume) := by
      rw [hMcot_eq, map_smul]
      rfl
    have hF_ae : (F_L2 (M_cot (U g₀)) : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
        fun y ↦ (c_m : ℂ) * 𝓕 h_fn y := by
      rw [hF_eq]
      filter_upwards [Lp.coeFn_smul (c_m : ℂ) (𝓕 (hh_L2.toLp h_fn) : Lp ℂ 2 volume),
        hh_int.coeFn_fourier_toLp hh_L2] with y hy1 hy2
      rw [hy1, Pi.smul_apply, hy2, smul_eq_mul]
    have hD_comp := (quasiMeasurePreserving_inv_smul_space
      (E := EuclideanSpace ℝ (Fin m)) hα_pos).ae_eq_comp hF_ae
    filter_upwards [Lp.coeFn_smul phase_c (M_cot (D_α (F_L2 (M_cot (U g₀))))),
      coeFn_unitMulL2LI volume (chirpWeight (Real.cot t))
        (continuous_chirpWeight (Real.cot t)).aestronglyMeasurable
        (norm_chirpWeight (Real.cot t)) (D_α (F_L2 (M_cot (U g₀)))),
      coeFn_dilateL2LI hα_pos (F_L2 (M_cot (U g₀))),
      hD_comp] with x hx1 hx2 hx3 hx4
    change ((phase_c • M_cot (D_α (F_L2 (M_cot (U g₀)))) : Lp ℂ 2 volume) : _ → ℂ) x = _
    rw [hx1, Pi.smul_apply, hx2, hx3]
    have hx4' : (F_L2 (M_cot (U g₀)) : EuclideanSpace ℝ (Fin m) → ℂ) (α⁻¹ • x) =
        (c_m : ℂ) * 𝓕 h_fn (α⁻¹ • x) := hx4
    rw [hx4', finrank_euclideanSpace_fin, Complex.real_smul, smul_eq_mul]
    have hpow_α : ((α ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * phase_c =
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) := by
      have hrpow : α ^ (-(m : ℝ) / 2) =
          (4 * Real.pi) ^ (-(m : ℝ) / 2) / (Real.sin t ^ ((m : ℝ) / 2)) := by
        dsimp only [α]
        rw [Real.mul_rpow (by positivity) hsin_pos.le, neg_div,
          Real.rpow_neg hsin_pos.le, ← neg_div, ← div_eq_mul_inv]
      rw [hrpow, Complex.ofReal_div]
      dsimp only [phase_c]
      ring
    dsimp only [chirpWeight, h_fn]
    rw [one_div]
    calc phase_c * (Complex.exp (Complex.I * (Real.cot t : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
            (((α ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
              ((c_m : ℂ) * 𝓕 (fun z ↦
                Complex.exp (Complex.I * (Real.cot t : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
                  bargmannPsi g₀ z) (α⁻¹ • x))))
        = (c_m : ℂ) * ((((α ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * phase_c) *
            Complex.exp (Complex.I * (Real.cot t : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
            𝓕 (fun z ↦
              Complex.exp (Complex.I * (Real.cot t : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
                bargmannPsi g₀ z) (α⁻¹ • x)) := by ring
      _ = _ := by rw [hpow_α]
  have hT_eq : ∀ f : Lp ℂ 2 (ouGaussianMeasure m), T₁ f = T₂ f := by
    have heq_on : Set.EqOn T₁ T₂
        {f : Lp ℂ 2 (ouGaussianMeasure m) |
          ∃ (φ : EuclideanSpace ℝ (Fin m) → ℂ) (hφ : IsInClassK φ),
            (hφ.memLp_two_ouGaussianMeasure).toLp φ = f} := by
      rintro _ ⟨φ, hφ, rfl⟩
      set f_φ := (hφ.memLp_two_ouGaussianMeasure).toLp φ
      have hf_φ_ae : (f_φ : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] φ :=
        coeFn_toLp_volume_of_isInClassK hφ
      have hbarg_ae : bargmannPsi f_φ =ᵐ[volume] bargmannPsi φ := by
        filter_upwards [hf_φ_ae] with z hz
        rw [bargmannPsi_apply, hz, ← bargmannPsi_apply]
      obtain ⟨_, ψ, hψ⟩ := id hφ
      have hint_f_φ : Integrable (bargmannPsi f_φ) volume :=
        (ψ.integrable.congr (Filter.Eventually.of_forall hψ)).congr hbarg_ae.symm
      have hF_congr : ∀ y : EuclideanSpace ℝ (Fin m),
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
              bargmannPsi f_φ z) y =
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
              bargmannPsi φ z) y := by
        intro y
        rw [Real.fourier_eq, Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [hbarg_ae] with z hz
        rw [hz]
      apply Lp.ext
      filter_upwards [coeFn_bargmannL2Equiv ℂ (E := ℂ) m (ouUnitaryGroup m t f_φ),
        bargmannPsi_ouUnitaryGroup_of_mem_JPos hφ ht,
        hT₂_eval f_φ hint_f_φ] with x hx1 hx2 hx3
      change (U (ouUnitaryGroup m t f_φ) : _ → ℂ) x = (T₂ f_φ : _ → ℂ) x
      rw [hx1, Complex.real_smul, hx2, hx3, hF_congr]
    exact fun f ↦ closure_minimal heq_on (isClosed_eq hT₁_cont hT₂_cont) (dense_classK_toLp m f)
  have hf₀_eq : T₁ f₀ = T₂ f₀ := hT_eq f₀
  filter_upwards [coeFn_bargmannL2Equiv ℂ (E := ℂ) m (ouUnitaryGroup m t f₀),
    hT₂_eval f₀ hint_psi] with x hx1 hx2
  change (T₁ f₀ : _ → ℂ) x = _ at hx1
  rw [hf₀_eq, hx2, Complex.real_smul] at hx1
  exact mul_left_cancel₀ hc_m_ne hx1.symm

end Papers.arxiv_2509_23466
