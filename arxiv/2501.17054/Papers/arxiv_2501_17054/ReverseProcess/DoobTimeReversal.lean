module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.DoobTimeReversal
public import Papers.arxiv_2501_17054.ReverseProcess.CevVAndPDE

import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovViscosity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Doob Time-Reversal Semigroups and Reverse Fokker--Planck PDE

Formalization in Lean 4 under standard Lean axioms of the detailed balance of the
Ornstein--Uhlenbeck transition density, its `ProbabilityTheory.DoobTimeReversal` semigroup duality
wrt the standard Gaussian equilibrium $F$, the Fokker--Planck product rule for $R^*$, the reverse
Fokker--Planck equation $\partial_s q = R^*[q, s]$ (Eq. (2.36)), and classical uniqueness
of solutions from `reverse_diff.tex` (`arXiv:2501.17054`).

## Main declarations

* `Papers.arxiv_2501_17054.ouTransitionDensity_detailedBalance`,
  `Papers.arxiv_2501_17054.reverseFokkerPlanckOp_mul_eq`.
* `Papers.arxiv_2501_17054.ouSemigroupOp`,
  `Papers.arxiv_2501_17054.isPositiveOperatorSemigroup_ouSemigroupOp`,
  `Papers.arxiv_2501_17054.ouDualSemigroupOp`,
  `Papers.arxiv_2501_17054.isDualIntegrableSemigroup_ouDualSemigroupOp`,
  `Papers.arxiv_2501_17054.areMeasureDualOperators_ouSemigroupOp`,
  `Papers.arxiv_2501_17054.ouDualSemigroupOp_gaussian`,
  `Papers.arxiv_2501_17054.doobReversedOp_ouDualSemigroupOp_eq`,
  `Papers.arxiv_2501_17054.ouTwoParamCylinderExpectation_eq`.
* `Papers.arxiv_2501_17054.ouReverseDensityFromRatio`,
  `Papers.arxiv_2501_17054.ouReverseDensityFromRatio_one`,
  `Papers.arxiv_2501_17054.contDiff_two_ouBackwardSol_of_integrable_mul_gaussian`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouBackwardSol_of_integrable_mul_gaussian`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouReverseDensityFromRatio`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouReverseDensityFromRatio_of_integrable`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouReverseDensityFromRatio_one`,
  `Papers.arxiv_2501_17054.ouReverseDensity_eq_ouReverseDensityFromRatio_of_hasDerivAt`,
  `Papers.arxiv_2501_17054.ouReverseDensity_eq_ouForwardDensity_of_hasDerivAt`.

## Source correspondence

`reverse_diff.tex`:
* Section 2.2.2 (Eq. (2.36), Eq. (2.37)):
  `ouReverseDensityFromRatio`, `reverseFokkerPlanckOp_mul_eq`,
  `hasDerivAt_ouReverseDensityFromRatio`,
  `ouReverseDensity_eq_ouReverseDensityFromRatio_of_hasDerivAt`,
  `ouTwoParamCylinderExpectation_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open Topology WithLp
open scoped ENNReal Gradient NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Detailed Balance and Reverse Fokker--Planck Product Rule -/

section DetailedBalanceAndProduct

private lemma integrable_ouTransitionDensity_mul_right {d : ℕ} {t : ℝ} (ht : 0 < t)
    {φ : Euc(d) → ℝ} (hφ : IsBoundedMeasurable φ) (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ ouTransitionDensity t x y * φ y) volume := by
  rcases hφ.exists_abs_le with ⟨M, hM⟩
  refine ((integrable_ouTransitionDensity ht x).const_mul M).mono'
    ((continuous_ouTransitionDensity_right ht x).measurable.mul hφ.measurable).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg t x y), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM y) (ouTransitionDensity_nonneg t x y)

private lemma integrable_stdGaussPDF (d : ℕ) :
    Integrable (multivariateGaussianPDFReal (0 : Euc(d)) 1) volume := by
  refine ⟨(measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable, ?_⟩
  have hm : (volume.withDensity fun y : Euc(d) ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 1 y)) Set.univ = 1 := by
    rw [show (volume.withDensity fun y : Euc(d) ↦
        ENNReal.ofReal (multivariateGaussianPDFReal 0 1 y)) = stdGaussian (Euc(d)) from by
      rw [stdGaussian_eq_withDensity]
      exact withDensity_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [multivariateGaussianPDFReal_zero_one_eq, Fintype.card_fin])]
    exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
  rw [HasFiniteIntegral, show (fun y : Euc(d) ↦ ‖multivariateGaussianPDFReal 0 1 y‖ₑ) =
      fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 1 y) from funext fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_pos (multivariateGaussianPDFReal_zero_one_pos d y)], hm]
  exact ENNReal.one_lt_top

/-- **Detailed balance of the OU transition density** wrt standard Gaussian $F$:
$F(x)\,p_r(x, y) = F(y)\,p_r(y, x)$ for $r > 0$. -/
theorem ouTransitionDensity_detailedBalance {d : ℕ} {r : ℝ} (hr : 0 < r) (x y : Euc(d)) :
    multivariateGaussianPDFReal (0 : Euc(d)) 1 x * ouTransitionDensity r x y =
      multivariateGaussianPDFReal (0 : Euc(d)) 1 y * ouTransitionDensity r y x := by
  have hv := ouVariance_pos hr
  rw [multivariateGaussianPDFReal_zero_one_eq d x, multivariateGaussianPDFReal_zero_one_eq d y,
    ouTransitionDensity_of_pos hr x y, ouTransitionDensity_of_pos hr y x]
  have hn : ∀ a b : Euc(d), ‖a - Real.exp (-r) • b‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * Real.exp (-r) * ⟪a, b⟫ + Real.exp (-2 * r) * ‖b‖ ^ 2 := fun a b ↦ by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul, inner_smul_right]; ring_nf
  have hexp : -‖x‖ ^ 2 / 2 + -‖y - Real.exp (-r) • x‖ ^ 2 / (2 * ouVariance r) =
      -‖y‖ ^ 2 / 2 + -‖x - Real.exp (-r) • y‖ ^ 2 / (2 * ouVariance r) := by
    rw [hn y x, hn x y, show Real.exp (-2 * r) = 1 - ouVariance r by simp [ouVariance_apply],
      real_inner_comm x y]; field_simp [hv.ne']; ring
  calc _ = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi * ouVariance r) ^ (-(d : ℝ) / 2)) *
          Real.exp (-‖x‖ ^ 2 / 2 + -‖y - Real.exp (-r) • x‖ ^ 2 / (2 * ouVariance r)) := by
          rw [Real.exp_add]; ring
    _ = _ := by rw [hexp, Real.exp_add]; ring

private lemma eucDiv_add_smul {d : ℕ} (a b : ℝ) {F G : Euc(d) → Euc(d)} {x : Euc(d)}
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    eucDiv (fun y ↦ a • F y + b • G y) x = a * eucDiv F x + b * eucDiv G x := by
  rw [eucDiv_apply, eucDiv_apply, eucDiv_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (a • F y + b • G y) i) = fun y ↦ a * F y i + b * G y i from
    funext fun y ↦ by simp [smul_eq_mul], eucPartial_apply]
  change fderiv ℝ ((fun y ↦ a * F y i) + fun y ↦ b * G y i) x (EuclideanSpace.single i 1) = _
  rw [(((hF i).hasFDerivAt.const_mul a).add ((hG i).hasFDerivAt.const_mul b)).fderiv]
  simp [eucPartial_apply, smul_eq_mul]

private lemma ouFokkerPlanckOp_sub_local {d : ℕ} {f g : Euc(d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : Euc(d)) :
    ouFokkerPlanckOp (fun y ↦ f y - g y) x = ouFokkerPlanckOp f x - ouFokkerPlanckOp g x := by
  have hd : ∀ h : Euc(d) → ℝ, ContDiff ℝ 2 h → ∀ y, DifferentiableAt ℝ h y := fun _ hh y ↦
    (hh.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hgd : ∀ h : Euc(d) → ℝ, ContDiff ℝ 2 h → ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ eucGrad h y i) x := fun _ hh i ↦ by
    simpa only [eucGrad_coord] using
      ((contDiff_one_eucPartial hh i).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hc : ∀ i : Fin d, DifferentiableAt ℝ (fun y : Euc(d) ↦ y i) x := fun i ↦
    (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).differentiableAt
  have hg_eq : eucGrad (fun y ↦ f y - g y) =
      fun y ↦ (1 : ℝ) • eucGrad f y + (-1 : ℝ) • eucGrad g y := by
    ext y i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eucGrad_coord,
      eucPartial_apply]
    change fderiv ℝ (f - g) y (EuclideanSpace.single i 1) = _
    rw [fderiv_sub (hd f hf y) (hd g hg y)]; simp; ring
  rw [ouFokkerPlanckOp_apply, ouFokkerPlanckOp_apply, ouFokkerPlanckOp_apply,
    show (fun y ↦ (f y - g y) • y) = fun y ↦ (1 : ℝ) • (f y • y) + (-1 : ℝ) • (g y • y) from by
      ext y i; simp [sub_smul]; ring,
    eucDiv_add_smul 1 (-1)
      (fun i ↦ by simpa [PiLp.smul_apply, smul_eq_mul] using (hd f hf x).fun_mul (hc i))
      (fun i ↦ by simpa [PiLp.smul_apply, smul_eq_mul] using (hd g hg x).fun_mul (hc i)),
    eucLaplacian_eq_eucDiv_eucGrad _ x, eucLaplacian_eq_eucDiv_eucGrad f x,
    eucLaplacian_eq_eucDiv_eucGrad g x, hg_eq, eucDiv_add_smul 1 (-1) (hgd f hf) (hgd g hg)]
  ring

/-- Reverse Fokker--Planck product identity:
$R^*[\rho(\cdot, T_* - s)\,u, s](x) = -L^*[\rho(\cdot, T_* - s)](x)\,u(x) +
\rho(x, T_* - s)\,L[u](x)$. -/
theorem reverseFokkerPlanckOp_mul_eq {d : ℕ} {ρ : Euc(d) → ℝ → ℝ} {T_star s : ℝ}
    {u : Euc(d) → ℝ} (x : Euc(d)) (hp : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) (hu : ContDiff ℝ 2 u) :
    reverseFokkerPlanckOp ρ T_star (fun y ↦ ρ y (T_star - s) * u y) s x =
      -ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x * u x +
        ρ x (T_star - s) * ouGenerator u x := by
  let p : Euc(d) → ℝ := fun y ↦ ρ y (T_star - s)
  have hd : ∀ h : Euc(d) → ℝ, ContDiff ℝ 2 h → ∀ y, DifferentiableAt ℝ h y := fun _ hh y ↦
    (hh.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hgd : ∀ h : Euc(d) → ℝ, ContDiff ℝ 2 h → ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ eucGrad h y i) x := fun _ hh i ↦ by
    simpa only [eucGrad_coord] using
      ((contDiff_one_eucPartial hh i).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hc : ∀ i : Fin d, DifferentiableAt ℝ (fun y : Euc(d) ↦ y i) x := fun i ↦
    (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).differentiableAt
  have hd2 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (u y • eucGrad p y) i) x := fun i ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using (hd u hu x).fun_mul (hgd p hp i)
  have hd_pu2 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p y • eucGrad u y) i) x := fun i ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using (hd p hp x).fun_mul (hgd u hu i)
  have hsum_op : reverseFokkerPlanckOp ρ T_star (fun y ↦ p y * u y) s x +
      ouFokkerPlanckOp (fun y ↦ p y * u y) x = 2 * eucDiv (fun y ↦ p y • eucGrad u y) x := by
    rw [reverseFokkerPlanckOp_apply, ouFokkerPlanckOp_apply,
      show (fun y ↦ (p y * u y) • (-y - (2 : ℝ) • eucGrad (fun z ↦ Real.log (p z)) y)) =
        fun y ↦ (-1 : ℝ) • ((p y * u y) • y) + (-2 : ℝ) • (u y • eucGrad p y) from by
        ext y i; have hi : p y * eucGrad (fun z ↦ Real.log (p z)) y i = eucGrad p y i := by
          simpa [PiLp.smul_apply, smul_eq_mul] using
            congrArg (fun v : Euc(d) ↦ v i) (smul_eucGrad_log (hd p hp y) (hpos y))
        simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
        linear_combination -2 * u y * hi,
      eucDiv_add_smul (-1) (-2) (fun i ↦ by
        simpa [PiLp.smul_apply, smul_eq_mul] using ((hd p hp x).fun_mul (hd u hu x)).fun_mul (hc i))
        hd2,
      eucDiv_smul (hd u hu x) (hgd p hp), ← eucLaplacian_eq_eucDiv_eucGrad p x,
      eucLaplacian_eq_eucDiv_eucGrad (fun y ↦ p y * u y) x,
      show eucGrad (fun y ↦ p y * u y) = fun y ↦ (1 : ℝ) • (u y • eucGrad p y) +
          (1 : ℝ) • (p y • eucGrad u y) from by ext y i; simp only [PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, eucGrad_coord, eucPartial_mul i (hd p hp y) (hd u hu y)]; ring,
      eucDiv_add_smul 1 1 hd2 hd_pu2, eucDiv_smul (hd u hu x) (hgd p hp),
      eucDiv_smul (hd p hp x) (hgd u hu), ← eucLaplacian_eq_eucDiv_eucGrad p x,
      ← eucLaplacian_eq_eucDiv_eucGrad u x, real_inner_comm (eucGrad u x) (eucGrad p x)]; ring
  have hfp_mul := ouFokkerPlanckOp_mul hp hu x
  have hdiv_pu : eucDiv (fun y ↦ p y • eucGrad u y) x =
      ⟪eucGrad p x, eucGrad u x⟫ + p x * eucLaplacian u x := by
    rw [eucDiv_smul (hd p hp x) (hgd u hu), ← eucLaplacian_eq_eucDiv_eucGrad u x]
  rw [ouGenerator_apply, inner_add_left, inner_smul_left, inner_smul_left] at *
  simp only [RCLike.conj_to_real] at *; linarith [hsum_op, hfp_mul, hdiv_pu]

end DetailedBalanceAndProduct

/-! ### 2. Doob Time-Reversal Semigroups and Reverse Fokker--Planck PDE -/

section DoobTimeReversalSection

/-- Forward OU semigroup $(P_t \varphi)(x) = \int p_t(x, y)\,\varphi(y)\,\mathrm{d}y$ for $t > 0$
and $\varphi(x)$ for $t \le 0$. -/
def ouSemigroupOp {d : ℕ} (t : ℝ) (φ : Euc(d) → ℝ) (x : Euc(d)) : ℝ :=
  if 0 < t then ∫ y : Euc(d), ouTransitionDensity t x y * φ y ∂volume else φ x

/-- Definitional unfolding of `ouSemigroupOp`. -/
theorem ouSemigroupOp_def {d : ℕ} (t : ℝ) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouSemigroupOp t φ x =
      if 0 < t then ∫ y : Euc(d), ouTransitionDensity t x y * φ y ∂volume else φ x := by
  unfold ouSemigroupOp; rfl

/-- Integral representation of `ouSemigroupOp` for `t > 0`. -/
theorem ouSemigroupOp_of_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouSemigroupOp t φ x = ∫ y : Euc(d), ouTransitionDensity t x y * φ y ∂volume := ite_eq_left ht

/-- Identity behavior of `ouSemigroupOp` for `t ≤ 0`. -/
theorem ouSemigroupOp_of_nonpos {d : ℕ} {t : ℝ} (ht : t ≤ 0) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouSemigroupOp t φ x = φ x := ite_eq_right (not_lt_of_ge ht)

/-- Zero-time identity `ouSemigroupOp 0 φ = φ`. -/
@[simp, grind =]
theorem ouSemigroupOp_zero {d : ℕ} (φ : Euc(d) → ℝ) : ouSemigroupOp 0 φ = φ :=
  funext (ouSemigroupOp_of_nonpos le_rfl φ)

/-- Identification of `ouSemigroupOp t φ` with `ouBackwardSol φ t` for `t ≥ 0`. -/
theorem ouSemigroupOp_eq_ouBackwardSol {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {φ : Euc(d) → ℝ}
    (hφ : Measurable φ) (x : Euc(d)) : ouSemigroupOp t φ x = ouBackwardSol φ t x := by
  rcases lt_or_eq_of_le ht with hpos | rfl
  · rw [ouSemigroupOp_of_pos hpos, ouBackwardSol_eq_integral_density hφ hpos]
  · simp

/-- Markov mass preservation `ouSemigroupOp t 1 x = 1` for `t ≥ 0`. -/
theorem ouSemigroupOp_one {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    ouSemigroupOp t (fun _ ↦ (1 : ℝ)) x = 1 := by
  rcases lt_or_eq_of_le ht with hpos | rfl
  · rw [ouSemigroupOp_of_pos hpos]; simpa using integral_ouTransitionDensity_eq_one hpos x
  · simp

/-- `ouSemigroupOp` is a `ProbabilityTheory.IsPositiveOperatorSemigroup`. -/
theorem isPositiveOperatorSemigroup_ouSemigroupOp (d : ℕ) :
    IsPositiveOperatorSemigroup (ouSemigroupOp (d := d)) := by
  refine ⟨fun φ _ ↦ ouSemigroupOp_zero φ, fun t ht φ hφ ↦ ?_,
    fun s hs t ht φ hφ ↦ ?_, fun t ht a b φ ψ hφ hψ ↦ ?_, fun t ht φ _ hnn x ↦ ?_⟩
  · rcases hφ.exists_abs_le with ⟨M, hM⟩; refine ⟨?_, M, fun x ↦ ?_⟩
    · rcases lt_or_eq_of_le ht with hp | rfl
      · rw [show ouSemigroupOp t φ = fun x ↦ ∫ y, ouTransitionDensity t x y * φ y ∂volume from
          funext (ouSemigroupOp_of_pos hp φ)]
        exact ((measurable_ouTransitionDensity_pair t).mul
          (hφ.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
      · simpa using hφ.measurable
    · rcases lt_or_eq_of_le ht with hp | rfl
      · rw [ouSemigroupOp_of_pos hp]
        calc |∫ y, ouTransitionDensity t x y * φ y ∂volume|
            ≤ ∫ y, |ouTransitionDensity t x y * φ y| ∂volume := abs_integral_le_integral_abs
          _ ≤ ∫ y, ouTransitionDensity t x y * M ∂volume :=
              integral_mono (integrable_ouTransitionDensity_mul_right hp hφ x).abs
                ((integrable_ouTransitionDensity hp x).mul_const M) fun y ↦ by
                  rw [abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg t x y)]
                  exact mul_le_mul_of_nonneg_left (hM y) (ouTransitionDensity_nonneg t x y)
          _ = M := by rw [integral_mul_const, integral_ouTransitionDensity_eq_one hp x, one_mul]
      · simpa using hM x
  · rcases lt_or_eq_of_le hs with hs_pos | rfl
    · rcases lt_or_eq_of_le ht with ht_pos | rfl
      · ext x; rcases hφ.exists_abs_le with ⟨M, hM⟩
        have hm_p : StronglyMeasurable (fun p : Euc(d) × Euc(d) ↦
            ouTransitionDensity s x p.1 * (ouTransitionDensity t p.1 p.2 * φ p.2)) :=
          (((continuous_ouTransitionDensity_right hs_pos x).measurable.comp measurable_fst).mul
            ((measurable_ouTransitionDensity_pair t).mul
              (hφ.measurable.comp measurable_snd))).stronglyMeasurable
        have hint_prod : Integrable (fun p : Euc(d) × Euc(d) ↦
            ouTransitionDensity s x p.1 * (ouTransitionDensity t p.1 p.2 * φ p.2))
            (volume.prod volume) := by
          refine (integrable_prod_iff hm_p.aestronglyMeasurable).mpr ⟨.of_forall fun z ↦ by
            dsimp only
            exact (integrable_ouTransitionDensity_mul_right ht_pos hφ z).const_mul _, ?_⟩
          refine ((integrable_ouTransitionDensity hs_pos x).mul_const M).mono'
            hm_p.norm.integral_prod_right.aestronglyMeasurable (.of_forall fun z ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc ∫ y, ‖ouTransitionDensity s x z * (ouTransitionDensity t z y * φ y)‖ ∂volume
              ≤ ∫ y, (ouTransitionDensity s x z * M) * ouTransitionDensity t z y ∂volume :=
                integral_mono ((integrable_ouTransitionDensity_mul_right ht_pos hφ z).const_mul
                  _).norm ((integrable_ouTransitionDensity ht_pos z).const_mul _) fun y ↦ by
                    rw [norm_mul, norm_mul, Real.norm_of_nonneg (ouTransitionDensity_nonneg _ _ _),
                      Real.norm_of_nonneg (ouTransitionDensity_nonneg _ _ _), Real.norm_eq_abs]
                    nlinarith [ouTransitionDensity_nonneg s x z,
                      mul_le_mul_of_nonneg_left (hM y) (ouTransitionDensity_nonneg t z y)]
            _ = ouTransitionDensity s x z * M := by
                rw [integral_const_mul, integral_ouTransitionDensity_eq_one ht_pos z, mul_one]
        rw [ouSemigroupOp_of_pos (add_pos hs_pos ht_pos), ouSemigroupOp_of_pos hs_pos]
        exact (calc ∫ z, ouTransitionDensity s x z * ouSemigroupOp t φ z ∂volume
            = ∫ z, ∫ y, ouTransitionDensity s x z * (ouTransitionDensity t z y * φ y)
                ∂volume ∂volume := integral_congr_ae (.of_forall fun z ↦ by
                dsimp only; rw [ouSemigroupOp_of_pos ht_pos, integral_const_mul])
          _ = ∫ y, ∫ z, ouTransitionDensity s x z * (ouTransitionDensity t z y * φ y)
                ∂volume ∂volume := integral_integral_swap hint_prod
          _ = ∫ y, ouTransitionDensity (s + t) x y * φ y ∂volume :=
              integral_congr_ae (.of_forall fun y ↦ by
                simp_rw [← mul_assoc]
                rw [integral_mul_const,
                  ouTransitionDensity_chapmanKolmogorov hs_pos ht_pos x y])).symm
      · simp
    · simp
  · rcases lt_or_eq_of_le ht with ht_pos | rfl
    · ext x; simp only [ouSemigroupOp_of_pos ht_pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (fun y ↦ ouTransitionDensity t x y * (a * φ y + b * ψ y)) = fun y ↦
          a * (ouTransitionDensity t x y * φ y) + b * (ouTransitionDensity t x y * ψ y) from
        funext fun y ↦ by ring,
        integral_add ((integrable_ouTransitionDensity_mul_right ht_pos hφ x).const_mul a)
          ((integrable_ouTransitionDensity_mul_right ht_pos hψ x).const_mul b),
        integral_const_mul, integral_const_mul]
    · simp
  · rcases lt_or_eq_of_le ht with ht_pos | rfl
    · rw [ouSemigroupOp_of_pos ht_pos]
      exact integral_nonneg fun y ↦ mul_nonneg (ouTransitionDensity_nonneg t x y) (hnn y)
    · simpa using hnn x

/-- Lebesgue-dual OU semigroup $(P_t^* g)(y) = \int p_t(x, y)\,g(x)\,\mathrm{d}x$ for $t > 0$. -/
def ouDualSemigroupOp {d : ℕ} (t : ℝ) (g : Euc(d) → ℝ) (y : Euc(d)) : ℝ :=
  if 0 < t then ∫ x : Euc(d), ouTransitionDensity t x y * g x ∂volume else g y

/-- Definitional unfolding of `ouDualSemigroupOp`. -/
theorem ouDualSemigroupOp_def {d : ℕ} (t : ℝ) (g : Euc(d) → ℝ) (y : Euc(d)) :
    ouDualSemigroupOp t g y =
      if 0 < t then ∫ x : Euc(d), ouTransitionDensity t x y * g x ∂volume else g y := by
  unfold ouDualSemigroupOp; rfl

/-- Integral representation of `ouDualSemigroupOp` for `t > 0`. -/
theorem ouDualSemigroupOp_of_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (g : Euc(d) → ℝ) (y : Euc(d)) :
    ouDualSemigroupOp t g y = ∫ x : Euc(d), ouTransitionDensity t x y * g x ∂volume :=
  ite_eq_left ht

/-- Zero-time identity `ouDualSemigroupOp 0 g = g`. -/
@[simp, grind =]
theorem ouDualSemigroupOp_zero {d : ℕ} (g : Euc(d) → ℝ) : ouDualSemigroupOp 0 g = g :=
  funext fun _ ↦ ite_eq_right (not_lt_of_ge le_rfl)

private lemma integrable_ouTransitionDensity_mul_left {d : ℕ} {t : ℝ} (ht : 0 < t)
    {g : Euc(d) → ℝ} (hg : Integrable g volume) (y : Euc(d)) :
    Integrable (fun x : Euc(d) ↦ ouTransitionDensity t x y * g x) volume := by
  refine (hg.abs.const_mul ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2))).mono'
    ((continuous_ouTransitionDensity_left ht y).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg t x y)]
  exact mul_le_mul_of_nonneg_right (ouTransitionDensity_le ht x y) (abs_nonneg _)

private lemma integrable_ouTransitionDensity_prod_integrable {d : ℕ} {t : ℝ} (ht : 0 < t)
    {g : Euc(d) → ℝ} (hg : Integrable g volume) :
    Integrable (fun p : Euc(d) × Euc(d) ↦ ouTransitionDensity t p.1 p.2 * g p.1)
      (volume.prod volume) := by
  refine (integrable_prod_iff ?_).mpr ⟨.of_forall fun x ↦
    (integrable_ouTransitionDensity ht x).mul_const (g x), ?_⟩
  · exact (measurable_ouTransitionDensity_pair t).aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_fst
  · refine hg.norm.congr (.of_forall fun x ↦ ?_); dsimp only
    rw [show (fun y : Euc(d) ↦ ‖ouTransitionDensity t x y * g x‖) =
        fun y ↦ ouTransitionDensity t x y * ‖g x‖ from funext fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (ouTransitionDensity_nonneg t x y)],
      integral_mul_const, integral_ouTransitionDensity_eq_one ht x, one_mul, Real.norm_eq_abs]

/-- `ouDualSemigroupOp` is a `ProbabilityTheory.IsDualIntegrableSemigroup` on Lebesgue volume. -/
theorem isDualIntegrableSemigroup_ouDualSemigroupOp (d : ℕ) :
    IsDualIntegrableSemigroup (volume : Measure (Euc(d))) (ouDualSemigroupOp (d := d)) := by
  refine ⟨fun g _ ↦ ouDualSemigroupOp_zero g, fun t ht g hg ↦ ?_,
    fun t ht g hgm _ ↦ ?_, fun s hs t ht g hg ↦ ?_,
    fun t ht a b g₁ g₂ hg₁ hg₂ ↦ ?_, fun t ht g _ hnn y ↦ ?_⟩
  · rcases lt_or_eq_of_le ht with hp | rfl
    · rw [show ouDualSemigroupOp t g = fun y ↦ ∫ x, ouTransitionDensity t x y * g x ∂volume from
        funext (ouDualSemigroupOp_of_pos hp g)]
      exact (integrable_ouTransitionDensity_prod_integrable hp hg).integral_prod_right
    · simpa using hg
  · rcases lt_or_eq_of_le ht with hp | rfl
    · rw [show ouDualSemigroupOp t g = fun y ↦ ∫ x, ouTransitionDensity t x y * g x ∂volume from
        funext (ouDualSemigroupOp_of_pos hp g)]
      exact ((measurable_ouTransitionDensity_pair t).mul
        (hgm.comp measurable_fst)).stronglyMeasurable.integral_prod_left.measurable
    · simpa using hgm
  · rcases lt_or_eq_of_le hs with hs_pos | rfl
    · rcases lt_or_eq_of_le ht with ht_pos | rfl
      · ext y; have hp2 := (integrable_ouTransitionDensity_prod_integrable ht_pos hg).swap
        have hint_prod : Integrable (fun p : Euc(d) × Euc(d) ↦
            ouTransitionDensity s p.1 y * (ouTransitionDensity t p.2 p.1 * g p.2))
            (volume.prod volume) := by
          refine (hp2.abs.const_mul ((2 * Real.pi * ouVariance s) ^ (-(d : ℝ) / 2))).mono'
            (((continuous_ouTransitionDensity_left hs_pos y).measurable.comp
              measurable_fst).aestronglyMeasurable.mul hp2.aestronglyMeasurable)
            (.of_forall fun p ↦ ?_)
          simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (ouTransitionDensity_nonneg s p.1 y)]
          exact mul_le_mul_of_nonneg_right (ouTransitionDensity_le hs_pos p.1 y)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        rw [ouDualSemigroupOp_of_pos (add_pos hs_pos ht_pos), ouDualSemigroupOp_of_pos hs_pos]
        exact (calc ∫ z, ouTransitionDensity s z y * ouDualSemigroupOp t g z ∂volume
            = ∫ z, ∫ x, ouTransitionDensity s z y * (ouTransitionDensity t x z * g x)
                ∂volume ∂volume := integral_congr_ae (.of_forall fun z ↦ by
                dsimp only; rw [ouDualSemigroupOp_of_pos ht_pos, integral_const_mul])
          _ = ∫ x, ∫ z, ouTransitionDensity s z y * (ouTransitionDensity t x z * g x)
                ∂volume ∂volume := integral_integral_swap hint_prod
          _ = ∫ x, ouTransitionDensity (s + t) x y * g x ∂volume :=
              integral_congr_ae (.of_forall fun x ↦ by
                dsimp only
                rw [show (fun z ↦ ouTransitionDensity s z y * (ouTransitionDensity t x z * g x)) =
                    fun z ↦ (ouTransitionDensity t x z * ouTransitionDensity s z y) * g x from
                  funext fun z ↦ by ring, integral_mul_const,
                  ouTransitionDensity_chapmanKolmogorov ht_pos hs_pos x y, add_comm t s])).symm
      · simp
    · simp
  · rcases lt_or_eq_of_le ht with ht_pos | rfl
    · ext y; simp only [ouDualSemigroupOp_of_pos ht_pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (fun x ↦ ouTransitionDensity t x y * (a * g₁ x + b * g₂ x)) = fun x ↦
          a * (ouTransitionDensity t x y * g₁ x) + b * (ouTransitionDensity t x y * g₂ x) from
        funext fun x ↦ by ring,
        integral_add ((integrable_ouTransitionDensity_mul_left ht_pos hg₁ y).const_mul a)
          ((integrable_ouTransitionDensity_mul_left ht_pos hg₂ y).const_mul b),
        integral_const_mul, integral_const_mul]
    · simp
  · rcases lt_or_eq_of_le ht with ht_pos | rfl
    · rw [ouDualSemigroupOp_of_pos ht_pos]
      exact integral_nonneg fun x ↦ mul_nonneg (ouTransitionDensity_nonneg t x y) (hnn x)
    · simpa using hnn y

/-- `ouSemigroupOp` and `ouDualSemigroupOp` are `ProbabilityTheory.AreMeasureDualOperators`. -/
theorem areMeasureDualOperators_ouSemigroupOp (d : ℕ) :
    AreMeasureDualOperators (volume : Measure (Euc(d)))
      (ouSemigroupOp (d := d)) (ouDualSemigroupOp (d := d)) := by
  intro t ht φ hφ g hg
  refine ⟨(isDualIntegrableSemigroup_ouDualSemigroupOp d).integrable ht hg, ?_⟩
  rcases lt_or_eq_of_le ht with ht_pos | rfl
  · simp only [ouSemigroupOp_of_pos ht_pos, ouDualSemigroupOp_of_pos ht_pos]
    rcases hφ.exists_abs_le with ⟨Mφ, hMφ⟩
    have hint_prod : Integrable (fun p : Euc(d) × Euc(d) ↦
        (ouTransitionDensity t p.1 p.2 * g p.1) * φ p.2) (volume.prod volume) := by
      refine ((integrable_ouTransitionDensity_prod_integrable ht_pos hg).abs.const_mul Mφ).mono'
        ((integrable_ouTransitionDensity_prod_integrable ht_pos hg).aestronglyMeasurable.mul
          (hφ.measurable.comp measurable_snd).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mφ]
      exact mul_le_mul_of_nonneg_left (hMφ p.2) (abs_nonneg _)
    calc ∫ x, (∫ y, ouTransitionDensity t x y * φ y ∂volume) * g x ∂volume
        = ∫ x, ∫ y, (ouTransitionDensity t x y * g x) * φ y ∂volume ∂volume :=
          integral_congr_ae (.of_forall fun x ↦ by
            dsimp only; rw [← integral_mul_const]
            exact integral_congr_ae (.of_forall fun y ↦ by ring))
      _ = ∫ y, ∫ x, (ouTransitionDensity t x y * g x) * φ y ∂volume ∂volume :=
          integral_integral_swap hint_prod
      _ = ∫ y, φ y * (∫ x, ouTransitionDensity t x y * g x ∂volume) ∂volume :=
          integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [integral_mul_const, mul_comm])
  · simp

/-- Invariance of the standard Gaussian density under `ouDualSemigroupOp` via detailed balance. -/
theorem ouDualSemigroupOp_gaussian (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ouDualSemigroupOp r (multivariateGaussianPDFReal (0 : Euc(d)) 1) =
      multivariateGaussianPDFReal (0 : Euc(d)) 1 := by
  rcases lt_or_eq_of_le hr with hr_pos | rfl
  · ext y; rw [ouDualSemigroupOp_of_pos hr_pos,
      show (fun x : Euc(d) ↦ ouTransitionDensity r x y *
        multivariateGaussianPDFReal (0 : Euc(d)) 1 x) = fun x ↦
          multivariateGaussianPDFReal (0 : Euc(d)) 1 y * ouTransitionDensity r y x from
        funext fun x ↦ by rw [mul_comm, ouTransitionDensity_detailedBalance hr_pos x y],
      integral_const_mul, integral_ouTransitionDensity_eq_one hr_pos y, mul_one]
  · simp

/-- Self-reversal of the stationary Doob $F$-transform. -/
theorem doobReversedOp_ouDualSemigroupOp_eq (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (φ : Euc(d) → ℝ) :
    doobReversedOp (ouDualSemigroupOp (d := d)) (multivariateGaussianPDFReal (0 : Euc(d)) 1) r φ =
      ouSemigroupOp r φ := by
  rcases lt_or_eq_of_le hr with hr_pos | rfl
  · ext x; rw [doobReversedOp_apply, ouDualSemigroupOp_of_pos hr_pos, ouSemigroupOp_of_pos hr_pos,
      show (fun y : Euc(d) ↦ ouTransitionDensity r y x *
          (multivariateGaussianPDFReal (0 : Euc(d)) 1 y * φ y)) = fun y ↦
          multivariateGaussianPDFReal (0 : Euc(d)) 1 x *
            (ouTransitionDensity r x y * φ y) from funext fun y ↦ by
        linear_combination (φ y) * ouTransitionDensity_detailedBalance hr_pos y x,
      integral_const_mul, mul_div_cancel_left₀ _ (multivariateGaussianPDFReal_zero_one_pos d x).ne']
  · ext x; simp [doobReversedOp_apply, (multivariateGaussianPDFReal_zero_one_pos d x).ne']

/-- **Stationary OU time-reversal duality via `ProbabilityTheory.DoobTimeReversal`**. -/
theorem ouTwoParamCylinderExpectation_eq (d : ℕ) {T : ℝ} (lam : ℝ) {n : ℕ}
    (u : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → Euc(d) → ℝ)
    (hu0 : 0 ≤ u 0) (humono : Monotone u) (huT : u (Fin.last n) ≤ T)
    (hφ : ∀ k, IsBoundedMeasurable (φ k)) :
    let F : Euc(d) → ℝ := multivariateGaussianPDFReal (0 : Euc(d)) 1
    let w : ℝ → Euc(d) → ℝ := fun s x ↦ ouSemigroupOp (T - s) (fun _ ↦ 1) x
    twoParamCylinderExpectation volume (doobInhomogOp ouSemigroupOp w)
        (fun x ↦ lam⁻¹ * w 0 x * F x) (fun k ↦ T - u k.rev) (fun k ↦ φ k.rev) =
      twoParamCylinderExpectation volume (fun u₁ u₂ ↦ doobReversedOp ouDualSemigroupOp F (u₂ - u₁))
        (fun x ↦ lam⁻¹ * F x) u φ :=
  twoParamCylinderExpectation_doobInhomogOp_eq_doobReversedOp
    (isPositiveOperatorSemigroup_ouSemigroupOp d)
    (isDualIntegrableSemigroup_ouDualSemigroupOp d) (areMeasureDualOperators_ouSemigroupOp d)
    (fun t ht x ↦ by rw [ouSemigroupOp_one ht.1 x]; exact zero_lt_one)
    (measurable_multivariateGaussianPDFReal 0 1) (integrable_stdGaussPDF d)
    (multivariateGaussianPDFReal_zero_one_pos d)
    (fun r hr ↦ ouDualSemigroupOp_gaussian d hr) lam u φ hu0 humono huT hφ

/-- Reverse-time density constructed from a ratio `w = q₀ / ρ(·, T_*)`:
$q(x, s) = \rho(x, T_* - s)\,(P_s w)(x)$. -/
def ouReverseDensityFromRatio {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star : ℝ)
    (w : Euc(d) → ℝ) (s : ℝ) (x : Euc(d)) : ℝ :=
  ouForwardDensity μ₀ (T_star - s) x * ouBackwardSol w s x

/-- Definitional unfolding of `ouReverseDensityFromRatio`. -/
theorem ouReverseDensityFromRatio_def {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star : ℝ)
    (w : Euc(d) → ℝ) (s : ℝ) (x : Euc(d)) :
    ouReverseDensityFromRatio μ₀ T_star w s x =
      ouForwardDensity μ₀ (T_star - s) x * ouBackwardSol w s x := by
  unfold ouReverseDensityFromRatio; rfl

/-- When `w ≡ 1`, `ouReverseDensityFromRatio` reduces to `ouForwardDensity μ₀ (T_star - s)`. -/
theorem ouReverseDensityFromRatio_one {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (x : Euc(d)) :
    ouReverseDensityFromRatio μ₀ T_star (fun _ ↦ 1) s x =
      ouForwardDensity μ₀ (T_star - s) x := by
  rw [ouReverseDensityFromRatio_def, ← ouSemigroupOp_eq_ouBackwardSol hs measurable_const,
    ouSemigroupOp_one hs, mul_one]

private lemma ouBackwardSol_signed_parts {d : ℕ} {w : Euc(d) → ℝ} (hw_m : Measurable w)
    (hw_int : Integrable (fun y : Euc(d) ↦ w y * multivariateGaussianPDFReal (0 : Euc(d)) 1 y)
      volume) :
    ∃ (μPos μNeg : Measure (Euc(d))), IsFiniteMeasure μPos ∧ IsFiniteMeasure μNeg ∧
      (∀ {s : ℝ}, 0 < s → ∀ x : Euc(d),
        ouBackwardSol w s x = (ouForwardDensity μPos s x - ouForwardDensity μNeg s x) /
          multivariateGaussianPDFReal (0 : Euc(d)) 1 x) := by
  let F : Euc(d) → ℝ := multivariateGaussianPDFReal (0 : Euc(d)) 1
  have mkPart : ∀ g : Euc(d) → ℝ, Measurable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ |w y * F y|) →
      ∃ μ : Measure (Euc(d)), IsFiniteMeasure μ ∧ (∀ {s : ℝ}, 0 < s → ∀ x : Euc(d),
        ouForwardDensity μ s x = ∫ y : Euc(d), ouTransitionDensity s y x * g y ∂volume) ∧
        Integrable g volume := fun g hgm hgnn hgbd ↦ by
    have hgi : Integrable g volume := hw_int.norm.mono' hgm.aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hgnn y)]; exact hgbd y)
    refine ⟨volume.withDensity fun y ↦ ENNReal.ofReal (g y), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, show (fun y : Euc(d) ↦
          ENNReal.ofReal (g y)) = fun y ↦ ‖g y‖ₑ from funext fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgnn y)]]; exact hgi.hasFiniteIntegral⟩,
      fun {s} hs x ↦ ?_, hgi⟩
    rw [ouForwardDensity_apply, integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hgnn y), smul_eq_mul, mul_comm])
  obtain ⟨μPos, hfp, hdp, hip⟩ := mkPart (fun y ↦ max (w y) 0 * F y)
    ((hw_m.max measurable_const).mul (measurable_multivariateGaussianPDFReal 0 1))
    (fun y ↦ mul_nonneg (le_max_right _ _) (multivariateGaussianPDFReal_zero_one_pos d y).le)
    (fun y ↦ by
      rw [abs_mul, abs_of_pos (multivariateGaussianPDFReal_zero_one_pos d y)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
        (multivariateGaussianPDFReal_zero_one_pos d y).le)
  obtain ⟨μNeg, hfn, hdn, hin⟩ := mkPart (fun y ↦ max (-w y) 0 * F y)
    ((hw_m.neg.max measurable_const).mul (measurable_multivariateGaussianPDFReal 0 1))
    (fun y ↦ mul_nonneg (le_max_right _ _) (multivariateGaussianPDFReal_zero_one_pos d y).le)
    (fun y ↦ by
      rw [abs_mul, abs_of_pos (multivariateGaussianPDFReal_zero_one_pos d y)]
      exact mul_le_mul_of_nonneg_right
        (max_le (by simpa [abs_neg] using le_abs_self (-w y)) (abs_nonneg _))
        (multivariateGaussianPDFReal_zero_one_pos d y).le)
  refine ⟨μPos, μNeg, hfp, hfn, fun {s} hs x ↦ ?_⟩
  rw [ouBackwardSol_eq_integral_density hw_m hs x, hdp hs x, hdn hs x,
    ← integral_sub (integrable_ouTransitionDensity_mul_left hs hip x)
      (integrable_ouTransitionDensity_mul_left hs hin x),
    eq_div_iff (multivariateGaussianPDFReal_zero_one_pos d x).ne', mul_comm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hw_split : max (w y) 0 - max (-w y) 0 = w y := by
    rcases le_total 0 (w y) with hw0 | hw0 <;> simp [hw0]
  calc F x * (ouTransitionDensity s x y * w y)
      = (F x * ouTransitionDensity s x y) * w y := by ring
    _ = (F y * ouTransitionDensity s y x) * (max (w y) 0 - max (-w y) 0) := by
        rw [ouTransitionDensity_detailedBalance hs x y, hw_split]
    _ = _ := by ring

/-- Spatial $C^2$ regularity of `ouBackwardSol w s` for `s > 0` whenever `w * F` is integrable. -/
theorem contDiff_two_ouBackwardSol_of_integrable_mul_gaussian {d : ℕ} {w : Euc(d) → ℝ}
    (hw_m : Measurable w)
    (hw_int : Integrable (fun y : Euc(d) ↦ w y * multivariateGaussianPDFReal (0 : Euc(d)) 1 y)
      volume) {s : ℝ} (hs : 0 < s) : ContDiff ℝ 2 (ouBackwardSol w s) := by
  obtain ⟨μPos, μNeg, _, _, hrep⟩ := ouBackwardSol_signed_parts hw_m hw_int
  rw [show ouBackwardSol w s = fun x ↦ (ouForwardDensity μPos s x - ouForwardDensity μNeg s x) /
      multivariateGaussianPDFReal (0 : Euc(d)) 1 x from funext (hrep hs)]
  exact ((contDiff_two_ouForwardDensity μPos hs).sub (contDiff_two_ouForwardDensity μNeg hs)).div
    (contDiff_multivariateGaussianPDFReal_zero_one d)
    (fun x ↦ (multivariateGaussianPDFReal_zero_one_pos d x).ne')

/-- Kolmogorov backward PDE $\partial_s u = L[u]$ for `ouBackwardSol w s` at `s > 0`. -/
theorem hasDerivAt_ouBackwardSol_of_integrable_mul_gaussian {d : ℕ} {w : Euc(d) → ℝ}
    (hw_m : Measurable w)
    (hw_int : Integrable (fun y : Euc(d) ↦ w y * multivariateGaussianPDFReal (0 : Euc(d)) 1 y)
      volume) {s : ℝ} (hs : 0 < s) (x : Euc(d)) :
    HasDerivAt (fun u ↦ ouBackwardSol w u x) (ouGenerator (ouBackwardSol w s) x) s := by
  obtain ⟨μPos, μNeg, _, _, hrep⟩ := ouBackwardSol_signed_parts hw_m hw_int
  let F : Euc(d) → ℝ := multivariateGaussianPDFReal (0 : Euc(d)) 1
  have hd_u := (((hasDerivAt_ouForwardDensity μPos hs x).sub
    (hasDerivAt_ouForwardDensity μNeg hs x)).div_const (F x)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun _ hu ↦ hrep hu x)
  have hFu_eq : (fun y ↦ F y * ouBackwardSol w s y) =
      fun y ↦ ouForwardDensity μPos s y - ouForwardDensity μNeg s y := funext fun y ↦ by
    rw [hrep hs y]; exact mul_div_cancel₀ _ (multivariateGaussianPDFReal_zero_one_pos d y).ne'
  have hmul_op := ouFokkerPlanckOp_mul (contDiff_multivariateGaussianPDFReal_zero_one d)
    (contDiff_two_ouBackwardSol_of_integrable_mul_gaussian hw_m hw_int hs) x
  rw [hFu_eq, ouFokkerPlanckOp_sub_local (contDiff_two_ouForwardDensity μPos hs)
    (contDiff_two_ouForwardDensity μNeg hs) x,
    ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one d x, zero_mul,
    zero_add, eucGrad_multivariateGaussianPDFReal_zero_one d x,
    show F x • x + (2 : ℝ) • (-(F x • x)) = -(F x • x) by ext i; simp; ring,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real] at hmul_op
  refine hd_u.congr_deriv ?_
  rw [ouGenerator_apply, show ouFokkerPlanckOp (ouForwardDensity μPos s) x -
      ouFokkerPlanckOp (ouForwardDensity μNeg s) x =
      F x * (-⟪x, eucGrad (ouBackwardSol w s) x⟫ + eucLaplacian (ouBackwardSol w s) x) from by
      linarith [hmul_op], mul_div_cancel_left₀ _ (multivariateGaussianPDFReal_zero_one_pos d x).ne']

/-- **Reverse Fokker--Planck PDE**:
$\partial_s q(x, s) = R^*[q(\cdot, s), s](x)$ for $0 < s < T_*$. -/
theorem hasDerivAt_ouReverseDensityFromRatio {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star s : ℝ} (hs0 : 0 < s) (hsT : s < T_star) {w : Euc(d) → ℝ}
    (hw_m : Measurable w)
    (hw_int : Integrable (fun y : Euc(d) ↦ w y * multivariateGaussianPDFReal (0 : Euc(d)) 1 y)
      volume) (x : Euc(d)) :
    HasDerivAt (fun u ↦ ouReverseDensityFromRatio μ₀ T_star w u x)
      (reverseFokkerPlanckOp (fun y t ↦ ouForwardDensity μ₀ t y) T_star
        (ouReverseDensityFromRatio μ₀ T_star w s) s x) s := by
  have ht : 0 < T_star - s := sub_pos.mpr hsT
  have heq_op := reverseFokkerPlanckOp_mul_eq (ρ := fun y t ↦ ouForwardDensity μ₀ t y)
    (T_star := T_star) (s := s) (u := ouBackwardSol w s) x
    (contDiff_two_ouForwardDensity μ₀ ht) (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht)
    (contDiff_two_ouBackwardSol_of_integrable_mul_gaussian hw_m hw_int hs0)
  refine ((hasDerivAt_ouForwardDensity_sub μ₀ hsT x).mul
    (hasDerivAt_ouBackwardSol_of_integrable_mul_gaussian hw_m hw_int hs0 x)).congr_deriv ?_
  rw [show ouReverseDensityFromRatio μ₀ T_star w s =
      fun y ↦ ouForwardDensity μ₀ (T_star - s) y * ouBackwardSol w s y from rfl, heq_op]

/-- Specialization of `hasDerivAt_ouReverseDensityFromRatio` to `Integrable w volume`. -/
theorem hasDerivAt_ouReverseDensityFromRatio_of_integrable {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {T_star s : ℝ} (hs0 : 0 < s) (hsT : s < T_star)
    {w : Euc(d) → ℝ} (hw_m : Measurable w) (hw_int : Integrable w volume) (x : Euc(d)) :
    HasDerivAt (fun u ↦ ouReverseDensityFromRatio μ₀ T_star w u x)
      (reverseFokkerPlanckOp (fun y t ↦ ouForwardDensity μ₀ t y) T_star
        (ouReverseDensityFromRatio μ₀ T_star w s) s x) s := by
  refine hasDerivAt_ouReverseDensityFromRatio μ₀ hμ₀ hs0 hsT hw_m
    ((hw_int.abs.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mono'
      (hw_int.aestronglyMeasurable.mul
        (measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)) x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (multivariateGaussianPDFReal_zero_one_pos d y),
    mul_comm ((2 * Real.pi) ^ (-(d : ℝ) / 2)), multivariateGaussianPDFReal_zero_one_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      zero_le_two))) (abs_nonneg _)

/-- Stationary case `w ≡ 1` ($q_0 = \rho(\cdot, T_*)$) of the reverse Fokker--Planck PDE. -/
theorem hasDerivAt_ouReverseDensityFromRatio_one {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {T_star s : ℝ} (hs0 : 0 < s) (hsT : s < T_star)
    (x : Euc(d)) :
    HasDerivAt (fun u ↦ ouForwardDensity μ₀ (T_star - u) x)
      (reverseFokkerPlanckOp (fun y t ↦ ouForwardDensity μ₀ t y) T_star
        (ouForwardDensity μ₀ (T_star - s)) s x) s := by
  have hw1 : Integrable (fun y : Euc(d) ↦ (1 : ℝ) * multivariateGaussianPDFReal (0 : Euc(d)) 1 y)
      volume := by
    rw [show (fun y : Euc(d) ↦ (1 : ℝ) * multivariateGaussianPDFReal (0 : Euc(d)) 1 y) =
        multivariateGaussianPDFReal (0 : Euc(d)) 1 from funext fun _ ↦ one_mul _]
    exact integrable_stdGaussPDF d
  have hd := hasDerivAt_ouReverseDensityFromRatio μ₀ hμ₀ hs0 hsT measurable_const hw1 x
  have hev : (fun u ↦ ouForwardDensity μ₀ (T_star - u) x) =ᶠ[𝓝 s]
      fun u ↦ ouReverseDensityFromRatio μ₀ T_star (fun _ ↦ 1) u x :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs0) fun _ hu ↦
      (ouReverseDensityFromRatio_one μ₀ T_star hu.le x).symm
  rw [show ouReverseDensityFromRatio μ₀ T_star (fun _ ↦ 1) s =
      ouForwardDensity μ₀ (T_star - s) from
    funext (ouReverseDensityFromRatio_one μ₀ T_star hs0.le)] at hd
  exact (hd.congr_of_eventuallyEq hev).congr_deriv rfl

/-- Negation on `Euc(d)` is `1`-Lipschitz. -/
private lemma lipschitzWith_neg_id_rev {d : ℕ} :
    LipschitzWith 1 (fun y : Euc(d) ↦ -y) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [dist_eq_norm, show (-x - -y : Euc(d)) = y - x by abel, norm_sub_rev]

/-- Agreement of `kolmogorovOperator 1 (fun y ↦ -y)` with `ouGenerator` on $C^2$ slices. -/
lemma ouGenerator_eq_kolmogorovOp_rev {d : ℕ} {u : ℝ → Euc(d) → ℝ} {t : ℝ}
    (hf : ContDiff ℝ 2 (u t)) (x : Euc(d)) :
    kolmogorovOperator (1 : Matrix (Fin d) (Fin d) ℝ) (fun y ↦ -y) t x (u t x) (∇ (u t) x)
        (TauCeti.PDE.spatialHessianMatrix u t x) =
      ouGenerator (u t) x := by
  have hgrad : ∇ (u t) x = eucGrad (u t) x := by
    apply ext_inner_right ℝ; intro w
    rw [inner_eucGrad, gradient, InnerProductSpace.toDual_symm_apply]
  have hfd_fderiv : DifferentiableAt ℝ (fderiv ℝ (u t)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hhess (i : Fin d) :
      TauCeti.PDE.spatialHessianMatrix u t x i i = eucHessian i i (u t) x := by
    have hcomp : fderiv ℝ (fun y : Euc(d) ↦ fderiv ℝ (u t) y (EuclideanSpace.single i (1 : ℝ))) x =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (u t)) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
        hfd_fderiv.hasFDerivAt).fderiv
    have heuc : eucPartial i (u t) =
        fun y : Euc(d) ↦ fderiv ℝ (u t) y (EuclideanSpace.single i (1 : ℝ)) :=
      funext fun y ↦ eucPartial_apply i (u t) y
    rw [TauCeti.PDE.spatialHessianMatrix_apply, eucHessian_apply, eucPartial_apply, heuc, hcomp]
    rfl
  rw [kolmogorovOperator_apply, hgrad, inner_neg_right, ouGenerator_apply,
    real_inner_comm (eucGrad (u t) x) x]
  congr 1
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, eucLaplacian_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hhess i

private lemma continuousOn_ouForwardDensity_sub {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {T_star s₁ : ℝ} (hs₁T : s₁ < T_star) :
    ContinuousOn (fun a : ℝ × Euc(d) ↦ ouForwardDensity μ₀ (T_star - a.1) a.2)
      (Icc 0 s₁ ×ˢ univ) := by
  have ht0 : 0 < T_star - s₁ := sub_pos.mpr hs₁T
  let Ct : ℝ := (2 * Real.pi * ouVariance (T_star - s₁)) ^ (-(d : ℝ) / 2)
  rw [continuousOn_iff_continuous_domRestrict]
  simp_rw [ouForwardDensity_apply]
  refine continuous_of_dominated (bound := fun _ ↦ Ct) (fun q ↦ ?_) (fun q ↦ .of_forall fun y ↦ ?_)
    (integrable_const Ct) (.of_forall fun y ↦ ?_)
  · have htq : 0 < T_star - q.1.1 := lt_of_lt_of_le ht0 (sub_le_sub_left q.2.1.2 T_star)
    exact (continuous_ouTransitionDensity_left htq q.1.2).aestronglyMeasurable
  · have htq : 0 < T_star - q.1.1 := lt_of_lt_of_le ht0 (sub_le_sub_left q.2.1.2 T_star)
    have hvar : ouVariance (T_star - s₁) ≤ ouVariance (T_star - q.1.1) := by
      simp only [ouVariance_apply, sub_le_sub_iff_left]
      exact Real.exp_le_exp.mpr (by linarith [q.2.1.2])
    have hpow : (2 * Real.pi * ouVariance (T_star - q.1.1)) ^ (-(d : ℝ) / 2) ≤ Ct :=
      Real.rpow_le_rpow_of_nonpos
        (mul_pos (mul_pos two_pos Real.pi_pos) (ouVariance_pos ht0))
        (mul_le_mul_of_nonneg_left hvar (by positivity))
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
    rw [Real.norm_of_nonneg (ouTransitionDensity_nonneg _ y q.1.2)]
    exact (ouTransitionDensity_le htq y q.1.2).trans hpow
  · have hmap : Continuous (fun q : (Icc (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
        ((T_star - q.1.1, (y, q.1.2)) : ℝ × Euc(d) × Euc(d))) :=
      (continuous_const.sub (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
    refine continuousOn_ouTransitionDensity.comp_continuous hmap fun q ↦ ?_
    exact ⟨lt_of_lt_of_le ht0 (sub_le_sub_left q.2.1.2 T_star), trivial⟩

/-- Continuity of a linear functional family on `Euc(d)` from coordinate evaluations. -/
lemma continuousOn_clm_of_basis {α : Type*} [TopologicalSpace α] {d : ℕ}
    {S : Set α} {L : α → (Euc(d) →L[ℝ] ℝ)}
    (hL : ∀ i : Fin d, ContinuousOn (fun a ↦ L a (EuclideanSpace.single i (1 : ℝ))) S) :
    ContinuousOn L S := by
  let Φ : (Fin d → ℝ) →L[ℝ] (Euc(d) →L[ℝ] ℝ) :=
    ∑ i : Fin d, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).smulRight
      (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ)
  have heq : L = fun a ↦ Φ (fun i ↦ L a (EuclideanSpace.single i (1 : ℝ))) := by
    ext a u
    have hu : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      smul_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change u i * L a (EuclideanSpace.single i (1 : ℝ)) =
      L a (EuclideanSpace.single i (1 : ℝ)) * u i
    ring
  rw [heq]
  exact Φ.continuous.comp_continuousOn (continuousOn_pi.mpr hL)

/-- Continuity of a bilinear-form family on `Euc(d)` from coordinate evaluations. -/
lemma continuousOn_clm2_of_basis {α : Type*} [TopologicalSpace α] {d : ℕ}
    {S : Set α} {L : α → (Euc(d) →L[ℝ] (Euc(d) →L[ℝ] ℝ))}
    (hL : ∀ i j : Fin d,
      ContinuousOn
        (fun a ↦ L a (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) S) :
    ContinuousOn L S := by
  let Φ : (Fin d × Fin d → ℝ) →L[ℝ] (Euc(d) →L[ℝ] (Euc(d) →L[ℝ] ℝ)) :=
    ∑ p : Fin d × Fin d,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d × Fin d ↦ ℝ) p).smulRight
        ((EuclideanSpace.proj p.1 : Euc(d) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj p.2 : Euc(d) →L[ℝ] ℝ))
  have heq : L = fun a ↦ Φ (fun p ↦ L a (EuclideanSpace.single p.1 (1 : ℝ))
      (EuclideanSpace.single p.2 (1 : ℝ))) := by
    ext a u v
    have hu : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, hv]
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      smul_apply, map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v j * (u i * L a (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      L a (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) * (u i * v j)
    ring
  rw [heq]
  exact Φ.continuous.comp_continuousOn (continuousOn_pi.mpr fun p ↦ hL p.1 p.2)

private lemma isParabolicC12On_ouForwardDensity_sub {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {T_star s₁ : ℝ} (hs₁T : s₁ < T_star) :
    IsParabolicC12On (Ioo 0 s₁) univ
      (fun s x ↦ ouForwardDensity μ₀ (T_star - s) x) := by
  have ht0 : 0 < T_star - s₁ := sub_pos.mpr hs₁T
  let Ct : ℝ := (2 * Real.pi * ouVariance (T_star - s₁)) ^ (-(d : ℝ) / 2)
  rw [isParabolicC12On_iff]
  refine ⟨(continuousOn_ouForwardDensity_sub μ₀ hs₁T).mono
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs x _
    exact (hasDerivAt_ouForwardDensity_sub μ₀ (hs.2.trans hs₁T) x).differentiableAt
  · intro a ha
    have ha_mem : a ∈ Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1 :=
      ⟨ha.1, Metric.mem_ball_self zero_lt_one⟩
    have hopen : IsOpen (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1) := isOpen_Ioo.prod Metric.isOpen_ball
    refine (ContinuousOn.continuousAt ?_ (hopen.mem_nhds ha_mem)).continuousWithinAt
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1).domRestrict
        (fun b : ℝ × Euc(d) ↦ deriv (fun r ↦ ouForwardDensity μ₀ (T_star - r) b.2) b.1) =
        fun q : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1) ↦
          -∫ y : Euc(d), ouFokkerPlanckOp (ouTransitionDensity (T_star - q.1.1) y) q.1.2 ∂μ₀ := by
      ext q
      have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
      change deriv (fun r ↦ ouForwardDensity μ₀ (T_star - r) q.1.2) q.1.1 = _
      rw [(hasDerivAt_ouForwardDensity_sub μ₀ (q.2.1.2.trans hs₁T) q.1.2).deriv,
        ouFokkerPlanckOp_ouForwardDensity μ₀ htq q.1.2]
    rw [hres]
    refine Continuous.neg ?_
    refine continuous_of_dominated
      (bound := fun _ ↦ Ct * ((d : ℝ) + (‖a.2‖ + 1) / Real.sqrt (ouVariance (T_star - s₁)) +
        (2 + (d : ℝ)) / ouVariance (T_star - s₁)))
      (fun q ↦ ?_) (fun q ↦ .of_forall fun y ↦ ?_) (integrable_const _) (.of_forall fun y ↦ ?_)
    · have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
      have heq_y : (fun y ↦ ouFokkerPlanckOp (ouTransitionDensity (T_star - q.1.1) y) q.1.2) =
          fun y ↦ ouTransitionDensity (T_star - q.1.1) y q.1.2 *
            ((d : ℝ) - ⟪q.1.2 - Real.exp (-(T_star - q.1.1)) • y, q.1.2⟫ /
              ouVariance (T_star - q.1.1) +
              ‖q.1.2 - Real.exp (-(T_star - q.1.1)) • y‖ ^ 2 /
                ouVariance (T_star - q.1.1) ^ 2 - (d : ℝ) / ouVariance (T_star - q.1.1)) :=
        funext fun y ↦ ouFokkerPlanckOp_ouTransitionDensity htq y q.1.2
      rw [heq_y]; fun_prop
    · have htq : T_star - s₁ ≤ T_star - q.1.1 := sub_le_sub_left q.2.1.2.le T_star
      have hball : ‖q.1.2‖ ≤ ‖a.2‖ + 1 := by
        have hd : dist q.1.2 a.2 < 1 := q.2.2
        rw [dist_eq_norm] at hd
        linarith [norm_sub_norm_le q.1.2 a.2]
      rw [Real.norm_eq_abs]
      refine (abs_ouFokkerPlanckOp_ouTransitionDensity_le ht0 htq y q.1.2).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
        (div_le_div_of_nonneg_right hball (Real.sqrt_nonneg _))) le_rfl)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
          (ouVariance_pos ht0).le) _)
    · have heq_q : (fun q : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1) ↦
          ouFokkerPlanckOp (ouTransitionDensity (T_star - q.1.1) y) q.1.2) =
          fun q ↦ ouTransitionDensity (T_star - q.1.1) y q.1.2 *
            ((d : ℝ) - ⟪q.1.2 - Real.exp (-(T_star - q.1.1)) • y, q.1.2⟫ /
              ouVariance (T_star - q.1.1) +
              ‖q.1.2 - Real.exp (-(T_star - q.1.1)) • y‖ ^ 2 /
                ouVariance (T_star - q.1.1) ^ 2 - (d : ℝ) / ouVariance (T_star - q.1.1)) :=
        funext fun q ↦
          ouFokkerPlanckOp_ouTransitionDensity (sub_pos.mpr (q.2.1.2.trans hs₁T)) y q.1.2
      rw [heq_q]
      have hmap : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1) ↦
          ((T_star - q.1.1, (y, q.1.2)) : ℝ × Euc(d) × Euc(d))) :=
        (continuous_const.sub (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
      have htd : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1) ↦
          ouTransitionDensity (T_star - q.1.1) y q.1.2) :=
        continuousOn_ouTransitionDensity.comp_continuous hmap fun q ↦
          ⟨sub_pos.mpr (q.2.1.2.trans hs₁T), trivial⟩
      have hvar_c : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1) ↦
          ouVariance (T_star - q.1.1)) := by
        simp only [ouVariance_apply]; fun_prop
      have hvar_ne : ∀ q : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1),
          ouVariance (T_star - q.1.1) ≠ 0 := fun q ↦
        (ouVariance_pos (sub_pos.mpr (q.2.1.2.trans hs₁T))).ne'
      have hsub_c : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ Metric.ball a.2 1) ↦
          q.1.2 - Real.exp (-(T_star - q.1.1)) • y) := by fun_prop
      exact htd.mul (((continuous_const.sub ((hsub_c.inner
        (continuous_snd.comp continuous_subtype_val)).div hvar_c hvar_ne)).add
        ((hsub_c.norm.pow 2).div (hvar_c.pow 2) fun q ↦ pow_ne_zero 2 (hvar_ne q))).sub
        (continuous_const.div hvar_c hvar_ne))
  · intro s hs x _
    exact (contDiff_two_ouForwardDensity μ₀ (sub_pos.mpr (hs.2.trans hs₁T))).contDiffAt
  · refine continuousOn_clm_of_basis fun i ↦ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))).domRestrict
        (fun a : ℝ × Euc(d) ↦ fderiv ℝ (fun x ↦ ouForwardDensity μ₀ (T_star - a.1) x) a.2
          (EuclideanSpace.single i (1 : ℝ))) =
        fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ∫ y : Euc(d), eucPartial i (ouTransitionDensity (T_star - q.1.1) y) q.1.2 ∂μ₀ := by
      ext q
      have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
      change fderiv ℝ (ouForwardDensity μ₀ (T_star - q.1.1)) q.1.2
        (EuclideanSpace.single i (1 : ℝ)) = _
      rw [← eucPartial_apply, eucPartial_ouForwardDensity μ₀ htq i q.1.2]
    rw [hres]
    refine continuous_of_dominated (bound := fun _ ↦ Ct / Real.sqrt (ouVariance (T_star - s₁)))
      (fun q ↦ ?_) (fun q ↦ .of_forall fun y ↦ ?_) (integrable_const _) (.of_forall fun y ↦ ?_)
    · have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
      have heq_y : (fun y ↦ eucPartial i (ouTransitionDensity (T_star - q.1.1) y) q.1.2) =
          fun y ↦ -(ouTransitionDensity (T_star - q.1.1) y q.1.2 / ouVariance (T_star - q.1.1)) *
            (q.1.2 i - Real.exp (-(T_star - q.1.1)) * y i) := funext fun y ↦ by
        rw [eucPartial_apply, (hasFDerivAt_ouTransitionDensity htq y q.1.2).fderiv]
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul]
      rw [heq_y]; fun_prop
    · have htq : T_star - s₁ ≤ T_star - q.1.1 := sub_le_sub_left q.2.1.2.le T_star
      rw [eucPartial_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [h1, mul_one]
      exact norm_fderiv_ouTransitionDensity_le ht0 htq y q.1.2
    · have heq_q : (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          eucPartial i (ouTransitionDensity (T_star - q.1.1) y) q.1.2) =
          fun q ↦ -(ouTransitionDensity (T_star - q.1.1) y q.1.2 / ouVariance (T_star - q.1.1)) *
            (q.1.2 i - Real.exp (-(T_star - q.1.1)) * y i) := funext fun q ↦ by
        have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
        rw [eucPartial_apply, (hasFDerivAt_ouTransitionDensity htq y q.1.2).fderiv]
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul]
      rw [heq_q]
      have hmap : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ((T_star - q.1.1, (y, q.1.2)) : ℝ × Euc(d) × Euc(d))) :=
        (continuous_const.sub (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
      have htd : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ouTransitionDensity (T_star - q.1.1) y q.1.2) :=
        continuousOn_ouTransitionDensity.comp_continuous hmap fun q ↦
          ⟨sub_pos.mpr (q.2.1.2.trans hs₁T), trivial⟩
      have hvar_c : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ouVariance (T_star - q.1.1)) := by
        simp only [ouVariance_apply]; fun_prop
      have hvar_ne : ∀ q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))),
          ouVariance (T_star - q.1.1) ≠ 0 := fun q ↦
        (ouVariance_pos (sub_pos.mpr (q.2.1.2.trans hs₁T))).ne'
      have hcoord : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦ q.1.2 i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (continuous_snd.comp continuous_subtype_val)
      exact ((htd.div hvar_c hvar_ne).neg).mul (hcoord.sub (by fun_prop))
  · refine continuousOn_clm2_of_basis fun i j ↦ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))).domRestrict
        (fun a : ℝ × Euc(d) ↦
          fderiv ℝ (fderiv ℝ (fun x ↦ ouForwardDensity μ₀ (T_star - a.1) x)) a.2
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
        fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ∫ y : Euc(d), eucHessian i j (ouTransitionDensity (T_star - q.1.1) y) q.1.2 ∂μ₀ := by
      ext q
      have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
      have hfd_fderiv : DifferentiableAt ℝ
          (fderiv ℝ (ouForwardDensity μ₀ (T_star - q.1.1))) q.1.2 :=
        (((contDiff_two_ouForwardDensity μ₀ htq).fderiv_right (m := 1) (by norm_num)).contDiffAt
          (x := q.1.2)).differentiableAt one_ne_zero
      have hcomp : fderiv ℝ (fun z : Euc(d) ↦
            fderiv ℝ (ouForwardDensity μ₀ (T_star - q.1.1)) z (EuclideanSpace.single j (1 : ℝ)))
            q.1.2 =
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ (ouForwardDensity μ₀ (T_star - q.1.1))) q.1.2) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp q.1.2
          hfd_fderiv.hasFDerivAt).fderiv
      have heuc : eucPartial j (ouForwardDensity μ₀ (T_star - q.1.1)) =
          fun z : Euc(d) ↦
            fderiv ℝ (ouForwardDensity μ₀ (T_star - q.1.1)) z (EuclideanSpace.single j (1 : ℝ)) :=
        funext fun z ↦ eucPartial_apply j _ z
      change fderiv ℝ (fderiv ℝ (ouForwardDensity μ₀ (T_star - q.1.1))) q.1.2
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = _
      have h1 : fderiv ℝ (fderiv ℝ (ouForwardDensity μ₀ (T_star - q.1.1))) q.1.2
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
          eucHessian i j (ouForwardDensity μ₀ (T_star - q.1.1)) q.1.2 := by
        rw [eucHessian_apply, eucPartial_apply, heuc, hcomp]; rfl
      rw [h1, eucHessian_ouForwardDensity μ₀ htq i j q.1.2]
    rw [hres]
    refine continuous_of_dominated
      (bound := fun _ ↦ Ct * (3 / ouVariance (T_star - s₁)))
      (fun q ↦ ?_) (fun q ↦ .of_forall fun y ↦ ?_) (integrable_const _) (.of_forall fun y ↦ ?_)
    · have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
      have heq_y : (fun y ↦ eucHessian i j (ouTransitionDensity (T_star - q.1.1) y) q.1.2) =
          fun y ↦ (ouTransitionDensity (T_star - q.1.1) y q.1.2 /
              ouVariance (T_star - q.1.1) ^ 2) *
              (q.1.2 j - Real.exp (-(T_star - q.1.1)) * y j) *
              (q.1.2 i - Real.exp (-(T_star - q.1.1)) * y i) -
            (ouTransitionDensity (T_star - q.1.1) y q.1.2 / ouVariance (T_star - q.1.1)) *
              (EuclideanSpace.single i (1 : ℝ) j) := funext fun y ↦ by
        rw [eucHessian_apply, eucPartial_apply,
          (hasFDerivAt_eucPartial_ouTransitionDensity htq j y q.1.2).fderiv]
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul,
          EuclideanSpace.proj, PiLp.proj_apply]
      rw [heq_y]; fun_prop
    · have htq : T_star - s₁ ≤ T_star - q.1.1 := sub_le_sub_left q.2.1.2.le T_star
      rw [eucHessian_apply, eucPartial_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [h1, mul_one]
      exact norm_fderiv_eucPartial_ouTransitionDensity_le ht0 htq j y q.1.2
    · have heq_q : (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          eucHessian i j (ouTransitionDensity (T_star - q.1.1) y) q.1.2) =
          fun q ↦ (ouTransitionDensity (T_star - q.1.1) y q.1.2 /
              ouVariance (T_star - q.1.1) ^ 2) *
              (q.1.2 j - Real.exp (-(T_star - q.1.1)) * y j) *
              (q.1.2 i - Real.exp (-(T_star - q.1.1)) * y i) -
            (ouTransitionDensity (T_star - q.1.1) y q.1.2 / ouVariance (T_star - q.1.1)) *
              (EuclideanSpace.single i (1 : ℝ) j) := funext fun q ↦ by
        have htq : 0 < T_star - q.1.1 := sub_pos.mpr (q.2.1.2.trans hs₁T)
        rw [eucHessian_apply, eucPartial_apply,
          (hasFDerivAt_eucPartial_ouTransitionDensity htq j y q.1.2).fderiv]
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul,
          EuclideanSpace.proj, PiLp.proj_apply]
      rw [heq_q]
      have hmap : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ((T_star - q.1.1, (y, q.1.2)) : ℝ × Euc(d) × Euc(d))) :=
        (continuous_const.sub (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
      have htd : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ouTransitionDensity (T_star - q.1.1) y q.1.2) :=
        continuousOn_ouTransitionDensity.comp_continuous hmap fun q ↦
          ⟨sub_pos.mpr (q.2.1.2.trans hs₁T), trivial⟩
      have hvar_c : Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦
          ouVariance (T_star - q.1.1)) := by
        simp only [ouVariance_apply]; fun_prop
      have hvar_ne : ∀ q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))),
          ouVariance (T_star - q.1.1) ≠ 0 := fun q ↦
        (ouVariance_pos (sub_pos.mpr (q.2.1.2.trans hs₁T))).ne'
      have hcoord (k : Fin d) :
          Continuous (fun q : (Ioo (0 : ℝ) s₁ ×ˢ (univ : Set (Euc(d)))) ↦ q.1.2 k) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp
          (continuous_snd.comp continuous_subtype_val)
      exact (((htd.div (hvar_c.pow 2) fun q ↦ pow_ne_zero 2 (hvar_ne q)).mul
        ((hcoord j).sub (by fun_prop))).mul ((hcoord i).sub (by fun_prop))).sub
        ((htd.div hvar_c hvar_ne).mul continuous_const)

private lemma hasFDerivAt_inv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hfx : f x ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • f') x := by
  have hcomp := (hasDerivAt_inv hfx).hasFDerivAt.comp x hf
  refine hcomp.congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hmul := hf.mul (hasFDerivAt_inv_real hg hgx)
  refine (hmul.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [div_eq_mul_inv])).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hgx]; ring

/-- Parabolic $C^{1,2}$ regularity of a quotient $q / p$ on `I ×ˢ univ` when `p` is nonvanishing.
-/
lemma isParabolicC12On_div_univ {d : ℕ} {I : Set ℝ}
    {q p : ℝ → Euc(d) → ℝ} (hq : IsParabolicC12On I univ q) (hp : IsParabolicC12On I univ p)
    (hp0 : ∀ s ∈ I, ∀ x : Euc(d), p s x ≠ 0) :
    IsParabolicC12On I univ (fun s x ↦ q s x / p s x) := by
  obtain ⟨hq_c, hq_dt, hq_dtc, hq_c2, hq_fd1, hq_fd2⟩ := isParabolicC12On_iff.mp hq
  obtain ⟨hp_c, hp_dt, hp_dtc, hp_c2, hp_fd1, hp_fd2⟩ := isParabolicC12On_iff.mp hp
  have hp0_pair : ∀ a ∈ I ×ˢ (univ : Set (Euc(d))), p a.1 a.2 ≠ 0 := fun a ha ↦ hp0 a.1 ha.1 a.2
  rw [isParabolicC12On_iff]
  refine ⟨hq_c.div hp_c hp0_pair, fun s hs x _ ↦
      ((hq_dt s hs x trivial).div (hp_dt s hs x trivial) (hp0 s hs x)), ?_,
    fun s hs x _ ↦ (hq_c2 s hs x trivial).div (hp_c2 s hs x trivial) (hp0 s hs x), ?_, ?_⟩
  · have hcongr : EqOn (fun a : ℝ × Euc(d) ↦ deriv (fun r ↦ q r a.2 / p r a.2) a.1)
        (fun a ↦ (deriv (fun r ↦ q r a.2) a.1 * p a.1 a.2 -
          q a.1 a.2 * deriv (fun r ↦ p r a.2) a.1) / (p a.1 a.2) ^ 2) (I ×ˢ univ) := by
      intro a ha
      exact (((hq_dt a.1 ha.1 a.2 trivial).hasDerivAt).div
        ((hp_dt a.1 ha.1 a.2 trivial).hasDerivAt) (hp0 a.1 ha.1 a.2)).deriv
    exact (((hq_dtc.mul hp_c).sub (hq_c.mul hp_dtc)).div (hp_c.pow 2)
      fun a ha ↦ pow_ne_zero 2 (hp0_pair a ha)).congr hcongr
  · have hfd1_eq : ∀ s ∈ I, ∀ y : Euc(d), fderiv ℝ (fun z ↦ q s z / p s z) y =
        (p s y)⁻¹ • fderiv ℝ (q s) y - (q s y / (p s y) ^ 2) • fderiv ℝ (p s) y := by
      intro s hs y
      have hdq := ((hq_c2 s hs y trivial).differentiableAt (by norm_num)).hasFDerivAt
      have hdp := ((hp_c2 s hs y trivial).differentiableAt (by norm_num)).hasFDerivAt
      exact (hasFDerivAt_div_real hdq hdp (hp0 s hs y)).fderiv
    have hcongr : EqOn (fun a : ℝ × Euc(d) ↦ fderiv ℝ (fun z ↦ q a.1 z / p a.1 z) a.2)
        (fun a ↦ (p a.1 a.2)⁻¹ • fderiv ℝ (q a.1) a.2 -
          (q a.1 a.2 / (p a.1 a.2) ^ 2) • fderiv ℝ (p a.1) a.2) (I ×ˢ univ) :=
      fun a ha ↦ hfd1_eq a.1 ha.1 a.2
    exact (((hp_c.inv₀ hp0_pair).smul hq_fd1).sub
      ((hq_c.div (hp_c.pow 2) fun a ha ↦ pow_ne_zero 2 (hp0_pair a ha)).smul hp_fd1)).congr hcongr
  · refine continuousOn_clm2_of_basis fun i j ↦ ?_
    let ei : Euc(d) := EuclideanSpace.single i (1 : ℝ)
    let ej : Euc(d) := EuclideanSpace.single j (1 : ℝ)
    have hfd2_ij : ∀ s ∈ I, ∀ x : Euc(d),
        fderiv ℝ (fderiv ℝ (fun z ↦ q s z / p s z)) x ei ej =
          (p s x)⁻¹ * fderiv ℝ (fderiv ℝ (q s)) x ei ej -
            ((p s x) ^ 2)⁻¹ * (fderiv ℝ (p s) x ei * fderiv ℝ (q s) x ej) -
            ((p s x) ^ 2)⁻¹ * (fderiv ℝ (q s) x ei * fderiv ℝ (p s) x ej) -
            (q s x / (p s x) ^ 2) * fderiv ℝ (fderiv ℝ (p s)) x ei ej +
            (2 * q s x / (p s x) ^ 3) * (fderiv ℝ (p s) x ei * fderiv ℝ (p s) x ej) := by
      intro s hs x
      have hfun : fderiv ℝ (fun z ↦ q s z / p s z) =
          (fun y ↦ (p s y)⁻¹) • fderiv ℝ (q s) -
            (fun y ↦ q s y / (p s y) ^ 2) • fderiv ℝ (p s) := by
        ext y v
        have hdq := ((hq_c2 s hs y trivial).differentiableAt (by norm_num)).hasFDerivAt
        have hdp := ((hp_c2 s hs y trivial).differentiableAt (by norm_num)).hasFDerivAt
        rw [(hasFDerivAt_div_real hdq hdp (hp0 s hs y)).fderiv]
        rfl
      have hdq1 := ((hq_c2 s hs x trivial).differentiableAt (by norm_num)).hasFDerivAt
      have hdp1 := ((hp_c2 s hs x trivial).differentiableAt (by norm_num)).hasFDerivAt
      have hdq2 : HasFDerivAt (fderiv ℝ (q s)) (fderiv ℝ (fderiv ℝ (q s)) x) x :=
        (((hq_c2 s hs x trivial).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hdp2 : HasFDerivAt (fderiv ℝ (p s)) (fderiv ℝ (fderiv ℝ (p s)) x) x :=
        (((hp_c2 s hs x trivial).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hinv1 : HasFDerivAt (fun y ↦ (p s y)⁻¹) (-((p s x) ^ 2)⁻¹ • fderiv ℝ (p s) x) x :=
        hasFDerivAt_inv_real hdp1 (hp0 s hs x)
      have hcoef2 : HasFDerivAt (fun y ↦ q s y / (p s y) ^ 2)
          (((p s x) ^ 2)⁻¹ • fderiv ℝ (q s) x -
            (2 * q s x / (p s x) ^ 3) • fderiv ℝ (p s) x) x := by
        have hdiv := hasFDerivAt_div_real hdq1 (hdp1.pow 2) (pow_ne_zero 2 (hp0 s hs x))
        refine hdiv.congr_fderiv ?_
        ext v
        simp only [sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          Nat.reduceSub, pow_one]
        field_simp [hp0 s hs x]
      have ht1 := hinv1.smul hdq2
      have ht2 := hcoef2.smul hdp2
      rw [hfun, (ht1.sub ht2).fderiv]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]
      ring
    have hcongr : EqOn
        (fun a : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (fun z ↦ q a.1 z / p a.1 z)) a.2 ei ej)
        (fun a ↦ (p a.1 a.2)⁻¹ * fderiv ℝ (fderiv ℝ (q a.1)) a.2 ei ej -
          ((p a.1 a.2) ^ 2)⁻¹ * (fderiv ℝ (p a.1) a.2 ei * fderiv ℝ (q a.1) a.2 ej) -
          ((p a.1 a.2) ^ 2)⁻¹ * (fderiv ℝ (q a.1) a.2 ei * fderiv ℝ (p a.1) a.2 ej) -
          (q a.1 a.2 / (p a.1 a.2) ^ 2) * fderiv ℝ (fderiv ℝ (p a.1)) a.2 ei ej +
          (2 * q a.1 a.2 / (p a.1 a.2) ^ 3) *
            (fderiv ℝ (p a.1) a.2 ei * fderiv ℝ (p a.1) a.2 ej)) (I ×ˢ univ) :=
      fun a ha ↦ hfd2_ij a.1 ha.1 a.2
    have hp2_ne : ∀ a ∈ I ×ˢ (univ : Set (Euc(d))), (p a.1 a.2) ^ 2 ≠ 0 :=
      fun a ha ↦ pow_ne_zero 2 (hp0_pair a ha)
    have hp3_ne : ∀ a ∈ I ×ˢ (univ : Set (Euc(d))), (p a.1 a.2) ^ 3 ≠ 0 :=
      fun a ha ↦ pow_ne_zero 3 (hp0_pair a ha)
    have hq_fd1_i : ContinuousOn (fun a : ℝ × Euc(d) ↦ fderiv ℝ (q a.1) a.2 ei) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp_continuousOn hq_fd1
    have hq_fd1_j : ContinuousOn (fun a : ℝ × Euc(d) ↦ fderiv ℝ (q a.1) a.2 ej) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp_continuousOn hq_fd1
    have hp_fd1_i : ContinuousOn (fun a : ℝ × Euc(d) ↦ fderiv ℝ (p a.1) a.2 ei) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp_continuousOn hp_fd1
    have hp_fd1_j : ContinuousOn (fun a : ℝ × Euc(d) ↦ fderiv ℝ (p a.1) a.2 ej) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp_continuousOn hp_fd1
    have hq_fd2_i : ContinuousOn
        (fun a : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (q a.1)) a.2 ei) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ) ei).continuous.comp_continuousOn hq_fd2
    have hq_fd2_ij : ContinuousOn
        (fun a : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (q a.1)) a.2 ei ej) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp_continuousOn hq_fd2_i
    have hp_fd2_i : ContinuousOn
        (fun a : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (p a.1)) a.2 ei) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ) ei).continuous.comp_continuousOn hp_fd2
    have hp_fd2_ij : ContinuousOn
        (fun a : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (p a.1)) a.2 ei ej) (I ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp_continuousOn hp_fd2_i
    exact ((((((hp_c.inv₀ hp0_pair).mul hq_fd2_ij).sub
      (((hp_c.pow 2).inv₀ hp2_ne).mul (hp_fd1_i.mul hq_fd1_j))).sub
      (((hp_c.pow 2).inv₀ hp2_ne).mul (hq_fd1_i.mul hp_fd1_j))).sub
      ((hq_c.div (hp_c.pow 2) hp2_ne).mul hp_fd2_ij)).add
      (((continuousOn_const.mul hq_c).div (hp_c.pow 3) hp3_ne).mul
        (hp_fd1_i.mul hp_fd1_j))).congr hcongr

/-- **Classical uniqueness for the reverse Fokker--Planck initial-value problem**:
for $0 < s_1 < T_*$, any classical $C^{1,2}((0, s_1) \times \mathbb{R}^d)$ solution $q(s, x)$ of
$\partial_s q(s, x) = R^*[q(s, \cdot), s](x)$ whose ratio $u(s, x) = q(s, x) / \rho(x, T_* - s)$
has polynomial spatial growth on $[0, s_1] \times \mathbb{R}^d$ coincides on $[0, s_1] \times
\mathbb{R}^d$ with `ouReverseDensityFromRatio μ₀ T_star` applied to the initial ratio
`fun y ↦ q 0 y / ouForwardDensity μ₀ T_star y`. -/
theorem ouReverseDensity_eq_ouReverseDensityFromRatio_of_hasDerivAt {d : ℕ}
    (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {T_star s₁ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁T : s₁ < T_star) {q : ℝ → Euc(d) → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Icc 0 s₁ ×ˢ univ))
    (hq_c12 : IsParabolicC12On (Ioo 0 s₁) univ q)
    (hq_pde : ∀ s ∈ Ioo 0 s₁, ∀ x : Euc(d),
      HasDerivAt (fun r ↦ q r x)
        (reverseFokkerPlanckOp (fun y t ↦ ouForwardDensity μ₀ t y) T_star (q s) s x) s)
    {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hu_poly : ∀ s ∈ Icc 0 s₁, ∀ x : Euc(d),
      |q s x / ouForwardDensity μ₀ (T_star - s) x| ≤ C₀ * (1 + ‖x‖ ^ θ)) :
    ∀ s ∈ Icc 0 s₁, ∀ x : Euc(d),
      q s x = ouReverseDensityFromRatio μ₀ T_star
        (fun y ↦ q 0 y / ouForwardDensity μ₀ T_star y) s x := by
  let p : ℝ → Euc(d) → ℝ := fun s x ↦ ouForwardDensity μ₀ (T_star - s) x
  let u : ℝ → Euc(d) → ℝ := fun s x ↦ q s x / p s x
  let φ₀ : Euc(d) → ℝ := fun y ↦ q 0 y / ouForwardDensity μ₀ T_star y
  have hp_pos : ∀ s ∈ Icc 0 s₁, ∀ x : Euc(d), 0 < p s x := fun s hs x ↦
    ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ (sub_pos.mpr (lt_of_le_of_lt hs.2 hs₁T)) x
  have hp_cont := continuousOn_ouForwardDensity_sub μ₀ hs₁T
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 s₁ ×ˢ univ) :=
    hq_cont.div hp_cont fun a ha ↦ (hp_pos a.1 ha.1 a.2).ne'
  have hφ₀_cont : Continuous φ₀ := by
    have h0 : ContinuousOn (fun y : Euc(d) ↦ Function.uncurry u (0, y)) univ :=
      hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦
        ⟨⟨le_rfl, hs₁0.le⟩, trivial⟩
    simpa [φ₀, u, p, Function.uncurry] using continuousOn_univ.mp h0
  have hφ₀_poly : ∀ y : Euc(d), |φ₀ y| ≤ C₀ * (1 + ‖y‖ ^ θ) := fun y ↦ by
    simpa [φ₀, p] using hu_poly 0 ⟨le_rfl, hs₁0.le⟩ y
  have hu_c12 : IsParabolicC12On (Ioo 0 s₁) univ u :=
    isParabolicC12On_div_univ hq_c12 (isParabolicC12On_ouForwardDensity_sub μ₀ hs₁T)
      fun s hs x ↦ (hp_pos s (Ioo_subset_Icc_self hs) x).ne'
  have hu_visc : IsKolmogorovViscositySolution s₁ (1 : Matrix (Fin d) (Fin d) ℝ)
      φ₀ (fun y ↦ -y) u := by
    refine isKolmogorovViscositySolution_of_classical Matrix.PosSemidef.one hu_cont
      (fun x ↦ by simp [u, p, φ₀]) hu_c12 fun s hs x ↦ ?_
    have hs_icc : s ∈ Icc 0 s₁ := Ioo_subset_Icc_self hs
    have hps_pos : 0 < p s x := hp_pos s hs_icc x
    have hps_c2 : ContDiff ℝ 2 (p s) :=
      contDiff_two_ouForwardDensity μ₀ (sub_pos.mpr (hs.2.trans hs₁T))
    have hus_c2 : ContDiff ℝ 2 (u s) := by
      have hqs_c2 : ContDiff ℝ 2 (q s) :=
        contDiff_iff_contDiffAt.mpr fun y ↦ (isParabolicC12On_iff.mp hq_c12).2.2.2.1 s hs y trivial
      exact hqs_c2.div hps_c2 fun y ↦ (hp_pos s hs_icc y).ne'
    have hmul_op := reverseFokkerPlanckOp_mul_eq (ρ := fun y t ↦ ouForwardDensity μ₀ t y)
      (T_star := T_star) (s := s) (u := u s) x hps_c2
      (fun y ↦ hp_pos s hs_icc y) hus_c2
    have hqs_eq : (fun y ↦ p s y * u s y) = q s := funext fun y ↦
      mul_div_cancel₀ _ (hp_pos s hs_icc y).ne'
    rw [hqs_eq] at hmul_op
    have hdt_u : HasDerivAt (fun r ↦ u r x) (ouGenerator (u s) x) s := by
      have hd_div := (hq_pde s hs x).div (hasDerivAt_ouForwardDensity_sub μ₀ (hs.2.trans hs₁T) x)
        hps_pos.ne'
      refine hd_div.congr_deriv ?_
      have hq_val : q s x = p s x * u s x := (mul_div_cancel₀ _ hps_pos.ne').symm
      rw [hmul_op, hq_val]
      dsimp only [p] at hps_pos ⊢
      field_simp [hps_pos.ne']
      ring
    rw [hdt_u.deriv, ouGenerator_eq_kolmogorovOp_rev hus_c2 x]
  have hu_poly' : HasSpaceTimePolynomialGrowth s₁ u :=
    hasSpaceTimePolynomialGrowth_iff.mpr ⟨C₀, θ, hC₀, hθ, hu_poly⟩
  have huniq := eq_kolmogorovExpectationSolution_of_isKolmogorovViscositySolution hs₁0
    Matrix.PosSemidef.one hφ₀_cont hC₀ hθ hφ₀_poly lipschitzWith_neg_id_rev hu_visc hu_poly'
  intro s hs x
  have h1 := huniq s hs x
  rw [ouReverseDensityFromRatio_def, ouBackwardSol_def, ← h1]
  exact (mul_div_cancel₀ _ (hp_pos s hs x).ne').symm

/-- **Uniqueness of the time-reversed forward density $\rho(\cdot, T_* - s)$**:
any classical $C^{1,2}((0, s_1) \times \mathbb{R}^d)$ solution $q(s, x)$ of
$\partial_s q(s, x) = R^*[q(s, \cdot), s](x)$ with $q(0, \cdot) = \rho(\cdot, T_*)$ and
polynomially bounded ratio $q(s, x) / \rho(x, T_* - s)$ equals $\rho(x, T_* - s)$ everywhere on
$[0, s_1] \times \mathbb{R}^d$. -/
theorem ouReverseDensity_eq_ouForwardDensity_of_hasDerivAt {d : ℕ}
    (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {T_star s₁ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁T : s₁ < T_star) {q : ℝ → Euc(d) → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Icc 0 s₁ ×ˢ univ))
    (hq_c12 : IsParabolicC12On (Ioo 0 s₁) univ q)
    (hq_pde : ∀ s ∈ Ioo 0 s₁, ∀ x : Euc(d),
      HasDerivAt (fun r ↦ q r x)
        (reverseFokkerPlanckOp (fun y t ↦ ouForwardDensity μ₀ t y) T_star (q s) s x) s)
    (hq_init : ∀ y : Euc(d), q 0 y = ouForwardDensity μ₀ T_star y)
    {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hu_poly : ∀ s ∈ Icc 0 s₁, ∀ x : Euc(d),
      |q s x / ouForwardDensity μ₀ (T_star - s) x| ≤ C₀ * (1 + ‖x‖ ^ θ)) :
    ∀ s ∈ Icc 0 s₁, ∀ x : Euc(d),
      q s x = ouForwardDensity μ₀ (T_star - s) x := by
  have hT : 0 < T_star := hs₁0.trans hs₁T
  have hw_one : (fun y : Euc(d) ↦ q 0 y / ouForwardDensity μ₀ T_star y) = fun _ ↦ 1 :=
    funext fun y ↦ by
      rw [hq_init y, div_self (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ hT y).ne']
  intro s hs x
  rw [ouReverseDensity_eq_ouReverseDensityFromRatio_of_hasDerivAt μ₀ hμ₀ hs₁0 hs₁T
      hq_cont hq_c12 hq_pde hC₀ hθ hu_poly s hs x, hw_one,
    ouReverseDensityFromRatio_one μ₀ T_star hs.1 x]

end DoobTimeReversalSection

end Papers.arxiv_2501_17054
