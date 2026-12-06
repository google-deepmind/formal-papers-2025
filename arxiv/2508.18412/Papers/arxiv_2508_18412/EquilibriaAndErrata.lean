module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_18412.FourierLaplace
public import Papers.arxiv_2508_18412.LinearizedControl
public import Papers.arxiv_2508_18412.MomentSystem
public import Papers.arxiv_2508_18412.MultiscaleAnalysis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2508_18412.LinearizedPerturbationWitnesses

/-!
# Section 5 Equilibria, Initial Conditions, Joint Witnesses, and Verified Source Discrepancies

This module formalizes the Section 5 plasma equilibria, perturbed initial distributions, and
trigonometric control basis (`main_v1.tex:834–845, 945–949`), the homogeneous equilibrium theorem
for the infinite moment hierarchy (`main_v1.tex:449–451`), unconditional joint non-vacuity
witnesses for Proposition 3.1 and Corollary 3.2 (`main_v1.tex:528–542, 566–571`), and compiling
counterexamples for all four verified mathematical discrepancies in `arXiv:2508.18412v1`
(`main_v1.tex:259, 314, 413, 681`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_18412.twoStreamEquilibrium`,
  `Papers.arxiv_2508_18412.twoStreamInitial`: Section 5.1 two-stream equilibrium and
  cosine-perturbed initial distribution with charge neutrality, $10\pi$-periodicity, Parseval
  identity, and $L^2$ perturbation bound.
- `Papers.arxiv_2508_18412.bumpOnTailEquilibrium`,
  `Papers.arxiv_2508_18412.bumpOnTailInitial`: Section 5.2 bump-on-tail equilibrium and
  sine-perturbed initial distribution with total mass $\omega_1 + \omega_2$, $10\pi$-periodicity,
  and weighted $L^2$ integrability.
- `Papers.arxiv_2508_18412.trigControlField`,
  `Papers.arxiv_2508_18412.trigControlField_periodic`: trigonometric external control expansion
  and $10\pi$-periodicity.
- `Papers.arxiv_2508_18412.homogeneous_equilibrium_isInfiniteMomentSol`: stationary homogeneous
  equilibrium theorem for the infinite moment hierarchy.
- `Papers.arxiv_2508_18412.exists_joint_prop_3_1_gaussian_witness`,
  `Papers.arxiv_2508_18412.exists_joint_cor_3_2_witness`: unconditional joint non-vacuity
  witnesses for Proposition 3.1 and Corollary 3.2 at $N = 2, k = 1$.
- `Papers.arxiv_2508_18412.erratum_eulerPoisson_energy_balance_counterexample`,
  `Papers.arxiv_2508_18412.not_integrable_normProbHermite_zero_mul_invGaussianWeight`,
  `Papers.arxiv_2508_18412.lintegral_normProbHermite_zero_mul_invGaussianWeight_eq_top`,
  `Papers.arxiv_2508_18412.convectionSubmatrix`,
  `Papers.arxiv_2508_18412.det_convectionSubmatrix_add_two`,
  `Papers.arxiv_2508_18412.erratum_footnote_minor_sign_counterexample`,
  `Papers.arxiv_2508_18412.erratum_closed_loop_hermite_index_ne`,
  `Papers.arxiv_2508_18412.erratum_closed_loop_laplace_hermite_index_ne`,
  `Papers.arxiv_2508_18412.erratum_closed_loop_perturb_formula_counterexample`: compiling
  counterexamples for the four verified source discrepancies.

## Source correspondence

- Two-stream equilibrium and initial distribution (`main_v1.tex:834–840`):
  `twoStreamEquilibrium`, `macroDensity_twoStreamEquilibrium`,
  `twoStreamEquilibrium_isVlasovPoisson1DSol`, `twoStreamInitial`, `twoStreamInitial_periodic`,
  `twoStreamInitial_total_mass`, `twoStreamPerturb_l2_le_tsum_moment_sq`.
- Bump-on-tail equilibrium and initial distribution (`main_v1.tex:945–949`):
  `bumpOnTailEquilibrium`, `macroDensity_bumpOnTailEquilibrium`,
  `bumpOnTailEquilibrium_isVlasovPoisson1DSol`, `bumpOnTailInitial`, `bumpOnTailInitial_periodic`,
  `bumpOnTailInitial_total_mass`.
- Trigonometric control basis (`eq:H expansion`, `main_v1.tex:844`):
  `trigControlField`, `trigControlField_periodic`.
- Infinite moment hierarchy homogeneous equilibrium (`eq:optimization with moments`,
  `main_v1.tex:449–451`): `homogeneous_equilibrium_isInfiniteMomentSol`.
- Proposition 3.1 (`prop1`, `main_v1.tex:528–542`) and Corollary 3.2 (`col`, `main_v1.tex:566–571`)
  joint witnesses: `exists_joint_prop_3_1_gaussian_witness`, `exists_joint_cor_3_2_witness`.
- Verified source discrepancies (`main_v1.tex:259, 314, 413, 681`):
  `erratum_eulerPoisson_energy_balance_counterexample`,
  `not_integrable_normProbHermite_zero_mul_invGaussianWeight`,
  `lintegral_normProbHermite_zero_mul_invGaussianWeight_eq_top`,
  `erratum_footnote_minor_sign_counterexample`, `erratum_closed_loop_hermite_index_ne`,
  `erratum_closed_loop_laplace_hermite_index_ne`,
  `erratum_closed_loop_perturb_formula_counterexample`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix

/-! ### 0. Reusable Shifted-Gaussian Helpers -/

private lemma integrable_pow_mul_exp_neg_half_sq (d : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) volume := by
  have hrpow := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : (-1 : ℝ) < d)
  have hIoi : IntegrableOn (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) (Set.Ioi 0) volume :=
    hrpow.integrableOn.congr_fun (fun v _ ↦ by
      dsimp only; rw [Real.rpow_natCast]; congr 2; ring) measurableSet_Ioi
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext v; simp
  have hneg : IntegrableOn ((fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) ∘ Neg.neg)
      (Set.Iio 0) volume := by
    rw [← hpre]
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hIoi
  have hIio : IntegrableOn (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) (Set.Iio 0) volume :=
    IntegrableOn.congr_fun (hneg.const_mul ((-1 : ℝ) ^ d)) (fun v _ ↦ by
      dsimp only [Function.comp_apply]
      have h1 : (-1 : ℝ) ^ d * (-v) ^ d = v ^ d := by rw [← mul_pow]; simp
      rw [show (-v) ^ 2 / 2 = v ^ 2 / 2 by ring, ← mul_assoc, h1]) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma integrable_eval_mul_exp_neg_half_sq (P : Polynomial ℝ) :
    Integrable (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-(v ^ 2 / 2))) volume := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun v : ℝ ↦ Polynomial.eval v (p + q) * Real.exp (-(v ^ 2 / 2))) = fun v : ℝ ↦
      Polynomial.eval v p * Real.exp (-(v ^ 2 / 2)) +
        Polynomial.eval v q * Real.exp (-(v ^ 2 / 2)) from
      funext fun v ↦ by rw [Polynomial.eval_add, add_mul]]
    exact hp.add hq
  | monomial d c =>
    rw [show (fun v : ℝ ↦ Polynomial.eval v (Polynomial.monomial d c) * Real.exp (-(v ^ 2 / 2))) =
      fun v : ℝ ↦ c * (v ^ d * Real.exp (-(v ^ 2 / 2))) from
      funext fun v ↦ by rw [Polynomial.eval_monomial, mul_assoc]]
    exact (integrable_pow_mul_exp_neg_half_sq d).const_mul c

private lemma integrable_eval_mul_exp_neg_half_sq_shift (P : Polynomial ℝ) (c : ℝ) :
    Integrable (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-((v - c) ^ 2 / 2))) volume := by
  let Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C c)
  rw [show (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-((v - c) ^ 2 / 2))) =
    fun v : ℝ ↦ Polynomial.eval (v - c) Q * Real.exp (-((v - c) ^ 2 / 2)) from
    funext fun v ↦ by simp [Q]]
  exact (integrable_eval_mul_exp_neg_half_sq Q).comp_sub_right c

private lemma integrable_exp_neg_half_sq_shift_mul_normProbHermite (c : ℝ) (n : ℕ) :
    Integrable (fun v : ℝ ↦ Real.exp (-((v - c) ^ 2 / 2)) * normProbHermite n v) volume := by
  let P : Polynomial ℝ := Polynomial.map (algebraMap ℤ ℝ) (Polynomial.hermite n)
  rw [show (fun v : ℝ ↦ Real.exp (-((v - c) ^ 2 / 2)) * normProbHermite n v) = fun v : ℝ ↦
    (Real.sqrt (hermiteNormConst n))⁻¹ *
      (Polynomial.eval v P * Real.exp (-((v - c) ^ 2 / 2))) from funext fun v ↦ by
    rw [normProbHermite_def, probHermite_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp only [P]; ring]
  exact (integrable_eval_mul_exp_neg_half_sq_shift P c).const_mul _

private lemma integrable_exp_neg_sq_shift_mul_invGaussianWeight (c : ℝ) :
    Integrable
      (fun v : ℝ ↦ Real.exp (-((v - c) ^ 2 / 2)) ^ 2 * invGaussianWeight v) volume := by
  rw [show (fun v : ℝ ↦ Real.exp (-((v - c) ^ 2 / 2)) ^ 2 * invGaussianWeight v) =
    fun v : ℝ ↦ Real.exp (c ^ 2) * Real.exp (-(1 / 2 : ℝ) * (v - 2 * c) ^ 2) from
    funext fun v ↦ by
      rw [invGaussianWeight_def, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right
    (2 * c)).const_mul (Real.exp (c ^ 2))

private lemma tendsto_eval_mul_exp_neg_half_sq_atTop (P : Polynomial ℝ) :
    Tendsto (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-(v ^ 2 / 2))) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun v : ℝ ↦ Polynomial.eval v (p + q) * Real.exp (-(v ^ 2 / 2))) = fun v : ℝ ↦
      Polynomial.eval v p * Real.exp (-(v ^ 2 / 2)) +
        Polynomial.eval v q * Real.exp (-(v ^ 2 / 2)) from
      funext fun v ↦ by rw [Polynomial.eval_add, add_mul]]
    simpa using hp.add hq
  | monomial d c =>
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) (d : ℝ)
    have hexp : Tendsto (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id)
    have hd : Tendsto (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) atTop (𝓝 0) := by
      refine (ho.tendsto_zero_of_tendsto hexp).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v _
      rw [Real.rpow_natCast v d]; congr 2; ring
    rw [show (fun v : ℝ ↦ Polynomial.eval v (Polynomial.monomial d c) * Real.exp (-(v ^ 2 / 2))) =
      fun v : ℝ ↦ c * (v ^ d * Real.exp (-(v ^ 2 / 2))) from
      funext fun v ↦ by rw [Polynomial.eval_monomial, mul_assoc]]
    simpa using hd.const_mul c

private lemma tendsto_eval_mul_exp_neg_half_sq_shift_atTop (P : Polynomial ℝ) (c : ℝ) :
    Tendsto (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-((v - c) ^ 2 / 2))) atTop (𝓝 0) := by
  let Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C c)
  rw [show (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-((v - c) ^ 2 / 2))) =
    fun v : ℝ ↦ Polynomial.eval (v - c) Q * Real.exp (-((v - c) ^ 2 / 2)) from
    funext fun v ↦ by simp [Q]]
  exact (tendsto_eval_mul_exp_neg_half_sq_atTop Q).comp
    (tendsto_atTop_add_const_right atTop (-c) tendsto_id)

private lemma tendsto_eval_mul_exp_neg_half_sq_shift_atBot (P : Polynomial ℝ) (c : ℝ) :
    Tendsto (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-((v - c) ^ 2 / 2))) atBot (𝓝 0) := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C c - Polynomial.X)
  rw [show (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-((v - c) ^ 2 / 2))) =
    (fun u : ℝ ↦ Polynomial.eval u Q * Real.exp (-(u ^ 2 / 2))) ∘ (fun v : ℝ ↦ c + -v) from
    funext fun v ↦ by
      have hsq : (c + -v) ^ 2 / 2 = (v - c) ^ 2 / 2 := by ring
      simp only [Function.comp_apply, Q, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, hsq]; congr 2; ring]
  exact (tendsto_eval_mul_exp_neg_half_sq_atTop Q).comp
    (tendsto_atTop_add_const_left atBot c tendsto_neg_atBot_atTop)

private lemma add_sq_mul_le (a b w : ℝ) (hw : 0 ≤ w) :
    (a + b) ^ 2 * w ≤ 2 * (a ^ 2 * w) + 2 * (b ^ 2 * w) := by
  have hsq : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  calc (a + b) ^ 2 * w ≤ (2 * a ^ 2 + 2 * b ^ 2) * w := mul_le_mul_of_nonneg_right hsq hw
    _ = 2 * (a ^ 2 * w) + 2 * (b ^ 2 * w) := by ring

/-! ### 1. Section 5 Plasma Equilibria and Control Basis (`main_v1.tex:834, 844, 945`) -/

/-- Two-stream velocity equilibrium (`main_v1.tex:834`):
$\mu_{\mathrm{TS}}(v) = \frac{1}{2\sqrt{2\pi}}\exp\bigl(-\frac{(v - \bar v)^2}{2}\bigr)
+ \frac{1}{2\sqrt{2\pi}}\exp\bigl(-\frac{(v + \bar v)^2}{2}\bigr)$. -/
noncomputable def twoStreamEquilibrium (vbar v : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-((v - vbar) ^ 2 / 2)) +
    (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-((v + vbar) ^ 2 / 2))

theorem twoStreamEquilibrium_def (vbar v : ℝ) :
    twoStreamEquilibrium vbar v =
      (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-((v - vbar) ^ 2 / 2)) +
        (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-((v + vbar) ^ 2 / 2)) := by
  unfold twoStreamEquilibrium; rfl

private lemma twoStreamEquilibrium_eq_gaussianPDFReal (vbar v : ℝ) :
    twoStreamEquilibrium vbar v =
      (1 / 2 : ℝ) * gaussianPDFReal vbar 1 v + (1 / 2 : ℝ) * gaussianPDFReal (-vbar) 1 v := by
  rw [twoStreamEquilibrium_def, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_neg_eq_add]
  rw [show -((v - vbar) ^ 2 / 2) = -(v - vbar) ^ 2 / 2 by ring,
    show -((v + vbar) ^ 2 / 2) = -(v + vbar) ^ 2 / 2 by ring]; ring

/-- Integrability of the two-stream velocity equilibrium on $\mathbb{R}$. -/
theorem integrable_twoStreamEquilibrium (vbar : ℝ) :
    Integrable (twoStreamEquilibrium vbar) volume := by
  rw [show twoStreamEquilibrium vbar = fun v ↦ (1 / 2 : ℝ) * gaussianPDFReal vbar 1 v +
    (1 / 2 : ℝ) * gaussianPDFReal (-vbar) 1 v from
    funext (twoStreamEquilibrium_eq_gaussianPDFReal vbar)]
  exact ((integrable_gaussianPDFReal vbar 1).const_mul _).add
    ((integrable_gaussianPDFReal (-vbar) 1).const_mul _)

/-- Charge neutrality $\int_{\mathbb{R}} \mu_{\mathrm{TS}}(v)\,dv = 1$ (`main_v1.tex:834, 840`). -/
theorem macroDensity_twoStreamEquilibrium (vbar : ℝ) :
    macroDensity (twoStreamEquilibrium vbar) = 1 := by
  rw [macroDensity_def, show twoStreamEquilibrium vbar = fun v ↦
    (1 / 2 : ℝ) * gaussianPDFReal vbar 1 v + (1 / 2 : ℝ) * gaussianPDFReal (-vbar) 1 v from
    funext (twoStreamEquilibrium_eq_gaussianPDFReal vbar),
    integral_add ((integrable_gaussianPDFReal vbar 1).const_mul _)
      ((integrable_gaussianPDFReal (-vbar) 1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one vbar one_ne_zero,
    integral_gaussianPDFReal_eq_one (-vbar) one_ne_zero]
  norm_num

/-- Stationary homogeneous solution property of $\mu_{\mathrm{TS}}$ for 1D Vlasov–Poisson
with $\rho_{\mathrm{ion}} = 1$ (`main_v1.tex:206-210, 832-840`). -/
theorem twoStreamEquilibrium_isVlasovPoisson1DSol (vbar : ℝ) :
    isVlasovPoisson1DSol
      (fun _ v _ ↦ twoStreamEquilibrium vbar v) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 :=
  homogeneous_equilibrium_isVlasovPoisson1DSol
    (fun v ↦ by
      rw [show twoStreamEquilibrium vbar = fun u ↦
        (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-((u - vbar) ^ 2 / 2)) +
          (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-((u + vbar) ^ 2 / 2))
        from funext (twoStreamEquilibrium_def vbar)]
      exact
        (((((differentiableAt_id.sub_const vbar).pow 2).div_const 2).fun_neg).exp.const_mul _).add
          (((((differentiableAt_id.add_const vbar).pow 2).div_const 2).fun_neg).exp.const_mul _))
    (integrable_twoStreamEquilibrium vbar) (macroDensity_twoStreamEquilibrium vbar)

/-- Membership of the two-stream equilibrium in $L^2(\mathbb{R}, e^{v^2/2}\,dv)$. -/
theorem integrable_sq_twoStreamEquilibrium_mul_invGaussianWeight (vbar : ℝ) :
    Integrable (fun v : ℝ ↦ twoStreamEquilibrium vbar v ^ 2 * invGaussianWeight v) volume := by
  let c : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi))
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ twoStreamEquilibrium vbar v ^ 2 * invGaussianWeight v) volume := by
    have h1 : Continuous (twoStreamEquilibrium vbar) := by
      rw [show twoStreamEquilibrium vbar = fun v ↦ c * Real.exp (-((v - vbar) ^ 2 / 2)) +
        c * Real.exp (-((v + vbar) ^ 2 / 2)) from funext (twoStreamEquilibrium_def vbar)]
      fun_prop
    have h2 : Continuous invGaussianWeight := by
      rw [show invGaussianWeight = fun v ↦ Real.exp (v ^ 2 / 2) from
        funext invGaussianWeight_def]
      fun_prop
    exact ((h1.pow 2).mul h2).aestronglyMeasurable
  have hdom : Integrable (fun v : ℝ ↦
      (2 * c ^ 2) * (Real.exp (-((v - vbar) ^ 2 / 2)) ^ 2 * invGaussianWeight v) +
        (2 * c ^ 2) * (Real.exp (-((v - (-vbar)) ^ 2 / 2)) ^ 2 * invGaussianWeight v)) volume :=
    ((integrable_exp_neg_sq_shift_mul_invGaussianWeight vbar).const_mul _).add
      ((integrable_exp_neg_sq_shift_mul_invGaussianWeight (-vbar)).const_mul _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (invGaussianWeight_pos v).le),
    twoStreamEquilibrium_def]
  calc
    (c * Real.exp (-((v - vbar) ^ 2 / 2)) +
        c * Real.exp (-((v + vbar) ^ 2 / 2))) ^ 2 * invGaussianWeight v
        ≤ 2 * ((c * Real.exp (-((v - vbar) ^ 2 / 2))) ^ 2 * invGaussianWeight v) +
            2 * ((c * Real.exp (-((v + vbar) ^ 2 / 2))) ^ 2 * invGaussianWeight v) :=
          add_sq_mul_le _ _ _ (invGaussianWeight_pos v).le
    _ = (2 * c ^ 2) * (Real.exp (-((v - vbar) ^ 2 / 2)) ^ 2 * invGaussianWeight v) +
          (2 * c ^ 2) * (Real.exp (-((v - (-vbar)) ^ 2 / 2)) ^ 2 * invGaussianWeight v) := by
        simp only [sub_neg_eq_add]; ring

/-- Joint Parseval inhabitation of `tsum_sq_hermiteMoment_eq` on $\mu_{\mathrm{TS}}$. -/
theorem twoStreamEquilibrium_tsum_sq_hermiteMoment_eq (vbar : ℝ) :
    ∑' n : ℕ, hermiteMoment n (twoStreamEquilibrium vbar) ^ 2 =
      weightedVelNormSq (twoStreamEquilibrium vbar) :=
  tsum_sq_hermiteMoment_eq
    (integrable_twoStreamEquilibrium vbar).aestronglyMeasurable
    (integrable_sq_twoStreamEquilibrium_mul_invGaussianWeight vbar)

/-- Joint inhabitation of `l2_perturb_le_tsum_moment_sq` on the Section 5.1 two-stream setup
$f_0(x, v) = (1 + \varepsilon\cos(0.2 x))\mu_{\mathrm{TS}}(v)$ over $[0, 10\pi]$
(`main_v1.tex:431-439, 834-838`). -/
theorem twoStreamPerturb_l2_le_tsum_moment_sq (ε vbar : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) (10 * Real.pi),
      ∫ v : ℝ, ((1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v -
        twoStreamEquilibrium vbar v) ^ 2 ≤
      ∑' n : ℕ, ∫ x in Set.Icc (0 : ℝ) (10 * Real.pi),
        (hermiteMoment n (fun v ↦ (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v) -
          hermiteMoment n (twoStreamEquilibrium vbar)) ^ 2 := by
  let c : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi))
  have hmom_eq : ∀ n : ℕ,
      Integrable (fun v : ℝ ↦ twoStreamEquilibrium vbar v * normProbHermite n v) volume :=
    fun n ↦ by
      rw [show (fun v : ℝ ↦ twoStreamEquilibrium vbar v * normProbHermite n v) = fun v : ℝ ↦
        c * (Real.exp (-((v - vbar) ^ 2 / 2)) * normProbHermite n v) +
          c * (Real.exp (-((v - (-vbar)) ^ 2 / 2)) * normProbHermite n v) from
        funext fun v ↦ by rw [twoStreamEquilibrium_def]; simp only [sub_neg_eq_add, c]; ring]
      exact ((integrable_exp_neg_half_sq_shift_mul_normProbHermite vbar n).const_mul c).add
        ((integrable_exp_neg_half_sq_shift_mul_normProbHermite (-vbar) n).const_mul c)
  have hf_mom : ∀ x : ℝ, ∀ n : ℕ, Integrable
      (fun v : ℝ ↦ ((1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v) *
        normProbHermite n v) volume := fun x n ↦ by
    simpa [mul_assoc] using (hmom_eq n).const_mul (1 + ε * Real.cos (0.2 * x))
  have hdiff_meas : ∀ x : ℝ, AEStronglyMeasurable
      (fun v : ℝ ↦ (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v -
        twoStreamEquilibrium vbar v) volume := fun x ↦ by
    rw [show (fun v : ℝ ↦ (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v -
      twoStreamEquilibrium vbar v) =
      fun v : ℝ ↦ (ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v from
      funext fun v ↦ by ring]
    exact (integrable_twoStreamEquilibrium vbar).aestronglyMeasurable.const_mul _
  have hdiff_int : ∀ x : ℝ, Integrable
      (fun v : ℝ ↦ ((1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v -
        twoStreamEquilibrium vbar v) ^ 2 * invGaussianWeight v) volume := fun x ↦ by
    rw [show (fun v : ℝ ↦ ((1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v -
      twoStreamEquilibrium vbar v) ^ 2 * invGaussianWeight v) =
      fun v : ℝ ↦ (ε * Real.cos (0.2 * x)) ^ 2 *
        (twoStreamEquilibrium vbar v ^ 2 * invGaussianWeight v) from funext fun v ↦ by ring]
    exact (integrable_sq_twoStreamEquilibrium_mul_invGaussianWeight vbar).const_mul _
  have hspatial_int : IntegrableOn (fun x : ℝ ↦ weightedVelNormSq
      (fun v : ℝ ↦ (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v -
        twoStreamEquilibrium vbar v)) (Set.Icc (0 : ℝ) (10 * Real.pi)) := by
    rw [show (fun x : ℝ ↦ weightedVelNormSq
      (fun v : ℝ ↦ (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v -
        twoStreamEquilibrium vbar v)) = fun x : ℝ ↦ (ε * Real.cos (0.2 * x)) ^ 2 *
      weightedVelNormSq (twoStreamEquilibrium vbar) from funext fun x ↦ by
        rw [weightedVelNormSq_def, weightedVelNormSq_def, ← integral_const_mul]
        congr 1 with v; ring]
    exact (by fun_prop : Continuous fun x : ℝ ↦ (ε * Real.cos (0.2 * x)) ^ 2 *
      weightedVelNormSq (twoStreamEquilibrium vbar)).integrableOn_Icc
  have hmom_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x : ℝ ↦
      (hermiteMoment n (fun v ↦ (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v) -
        hermiteMoment n (twoStreamEquilibrium vbar)) ^ 2)
      (volume.restrict (Set.Icc (0 : ℝ) (10 * Real.pi))) := fun n ↦ by
    rw [show (fun x : ℝ ↦ (hermiteMoment n (fun v ↦ (1 + ε * Real.cos (0.2 * x)) *
      twoStreamEquilibrium vbar v) - hermiteMoment n (twoStreamEquilibrium vbar)) ^ 2) =
      fun x : ℝ ↦ (ε * Real.cos (0.2 * x) * hermiteMoment n (twoStreamEquilibrium vbar)) ^ 2 from
      funext fun x ↦ by
        have hmul : hermiteMoment n (fun v ↦ (1 + ε * Real.cos (0.2 * x)) *
            twoStreamEquilibrium vbar v) =
            (1 + ε * Real.cos (0.2 * x)) * hermiteMoment n (twoStreamEquilibrium vbar) := by
          rw [hermiteMoment_def, hermiteMoment_def, ← integral_const_mul]
          congr 1 with v; ring
        rw [hmul]; ring]
    exact (by fun_prop : Continuous fun x : ℝ ↦ (ε * Real.cos (0.2 * x) *
      hermiteMoment n (twoStreamEquilibrium vbar)) ^ 2).aestronglyMeasurable
  exact l2_perturb_le_tsum_moment_sq hf_mom (fun _ ↦ hmom_eq)
    hdiff_meas hdiff_int hspatial_int hmom_meas

/-- Cosine-perturbed two-stream initial distribution (`main_v1.tex:838`):
$f_0(x, v) = (1 + \varepsilon\cos(0.2 x))\mu_{\mathrm{TS}}(v)$. -/
noncomputable def twoStreamInitial (ε vbar x v : ℝ) : ℝ :=
  (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v

theorem twoStreamInitial_def (ε vbar x v : ℝ) :
    twoStreamInitial ε vbar x v =
      (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v := by
  unfold twoStreamInitial; rfl

/-- Spatial $10\pi$-periodicity of `twoStreamInitial` (`main_v1.tex:838, 840`). -/
theorem twoStreamInitial_periodic (ε vbar v : ℝ) :
    Function.Periodic (fun x ↦ twoStreamInitial ε vbar x v) (10 * Real.pi) := by
  intro x
  dsimp only
  rw [twoStreamInitial_def, twoStreamInitial_def]
  have harg : 0.2 * (x + 10 * Real.pi) = 0.2 * x + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

/-- Total spatial mass of `twoStreamInitial` over $[0, 10\pi]$ equals $10\pi$
(`main_v1.tex:838, 840`). -/
theorem twoStreamInitial_total_mass (ε vbar : ℝ) :
    ∫ x in (0 : ℝ)..(10 * Real.pi), macroDensity (twoStreamInitial ε vbar x) = 10 * Real.pi := by
  have hrho : (fun x : ℝ ↦ macroDensity (twoStreamInitial ε vbar x)) =
      fun x : ℝ ↦ 1 + ε * Real.cos (0.2 * x) := by
    ext x
    have hfn : twoStreamInitial ε vbar x =
        fun v ↦ (1 + ε * Real.cos (0.2 * x)) * twoStreamEquilibrium vbar v :=
      funext (twoStreamInitial_def ε vbar x)
    rw [macroDensity_def, hfn, integral_const_mul, ← macroDensity_def,
      macroDensity_twoStreamEquilibrium vbar, mul_one]
  rw [hrho]
  have hd : ∀ x ∈ Set.uIcc 0 (10 * Real.pi),
      HasDerivAt (fun y : ℝ ↦ y + 5 * ε * Real.sin (0.2 * y)) (1 + ε * Real.cos (0.2 * x)) x :=
    fun x _ ↦ by
      have harg : HasDerivAt (fun y : ℝ ↦ (0.2 : ℝ) * y) 0.2 x := by
        simpa using (hasDerivAt_id x).const_mul (0.2 : ℝ)
      have hsin := ((Real.hasDerivAt_sin (0.2 * x)).comp x harg).const_mul (5 * ε)
      refine ((hasDerivAt_id x).fun_add hsin).congr_deriv ?_
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 + ε * Real.cos (0.2 * x)).intervalIntegrable _ _)]
  have h2pi : Real.sin (0.2 * (10 * Real.pi)) = 0 := by
    rw [show (0.2 : ℝ) * (10 * Real.pi) = 2 * Real.pi by ring, Real.sin_two_pi]
  simp [h2pi]

/-- Bump-on-tail velocity equilibrium (`main_v1.tex:945`):
$\mu_{\mathrm{BoT}}(v) = \frac{\omega_1}{\sqrt{2\pi}} e^{-v^2/2}
+ \frac{\omega_2}{\sqrt{2\pi v_t}} e^{-(v - u)^2 / (2 v_t)}$. -/
noncomputable def bumpOnTailEquilibrium (w1 w2 u vt v : ℝ) : ℝ :=
  (w1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(v ^ 2 / 2)) +
    (w2 / Real.sqrt (2 * Real.pi * vt)) * Real.exp (-((v - u) ^ 2 / (2 * vt)))

theorem bumpOnTailEquilibrium_def (w1 w2 u vt v : ℝ) :
    bumpOnTailEquilibrium w1 w2 u vt v =
      (w1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(v ^ 2 / 2)) +
        (w2 / Real.sqrt (2 * Real.pi * vt)) * Real.exp (-((v - u) ^ 2 / (2 * vt))) := by
  unfold bumpOnTailEquilibrium; rfl

/-- Total mass density $\int_{\mathbb{R}} \mu_{\mathrm{BoT}}(v)\,dv = \omega_1 + \omega_2$
for positive tail temperature $v_t > 0$ (`main_v1.tex:945`). -/
theorem macroDensity_bumpOnTailEquilibrium {w1 w2 u vt : ℝ} (hvt : 0 < vt) :
    macroDensity (bumpOnTailEquilibrium w1 w2 u vt) = w1 + w2 := by
  let vtNN : NNReal := ⟨vt, hvt.le⟩
  have hvt_ne : vtNN ≠ 0 := NNReal.coe_ne_zero.mp hvt.ne'
  have hrew : bumpOnTailEquilibrium w1 w2 u vt =
      fun v ↦ w1 * gaussianPDFReal 0 1 v + w2 * gaussianPDFReal u vtNN v := by
    ext v
    rw [bumpOnTailEquilibrium_def, gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, show (vtNN : ℝ) = vt from rfl]
    rw [show -(v ^ 2 / 2) = -v ^ 2 / 2 by ring,
      show -((v - u) ^ 2 / (2 * vt)) = -(v - u) ^ 2 / (2 * vt) by ring]; ring
  rw [macroDensity_def, hrew,
    integral_add ((integrable_gaussianPDFReal 0 1).const_mul w1)
      ((integrable_gaussianPDFReal u vtNN).const_mul w2),
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, integral_gaussianPDFReal_eq_one u hvt_ne]
  ring

/-- Stationary homogeneous solution property of the Section 5.2 bump-on-tail profile
($\omega_1 = 0.8, \omega_2 = 0.2, u = 3.5, v_t = 0.5$) with $\rho_{\mathrm{ion}} = 1$. -/
theorem bumpOnTailEquilibrium_isVlasovPoisson1DSol :
    isVlasovPoisson1DSol
      (fun _ v _ ↦ bumpOnTailEquilibrium 0.8 0.2 3.5 0.5 v)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 := by
  refine homogeneous_equilibrium_isVlasovPoisson1DSol ?_ ?_
    (by rw [macroDensity_bumpOnTailEquilibrium (by norm_num)]; norm_num)
  · rw [show bumpOnTailEquilibrium 0.8 0.2 3.5 0.5 = fun v ↦
        (0.8 / Real.sqrt (2 * Real.pi)) * Real.exp (-(v ^ 2 / 2)) +
          (0.2 / Real.sqrt (2 * Real.pi * 0.5)) * Real.exp (-((v - 3.5) ^ 2 / (2 * 0.5))) from
        funext (bumpOnTailEquilibrium_def 0.8 0.2 3.5 0.5)]
    exact fun v ↦ (((((differentiableAt_id.pow 2).div_const 2).fun_neg).exp).const_mul _).add
      ((((((differentiableAt_id.sub_const 3.5).pow 2).div_const _).fun_neg).exp).const_mul _)
  · let vtNN : NNReal := ⟨0.5, by norm_num⟩
    rw [show bumpOnTailEquilibrium 0.8 0.2 3.5 0.5 = fun v ↦
        0.8 * gaussianPDFReal 0 1 v + 0.2 * gaussianPDFReal 3.5 vtNN v from funext fun v ↦ by
      rw [bumpOnTailEquilibrium_def, gaussianPDFReal_def, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, show (vtNN : ℝ) = 0.5 from rfl]
      rw [show -(v ^ 2 / 2) = -v ^ 2 / 2 by ring,
        show -((v - 3.5) ^ 2 / (2 * 0.5)) = -(v - 3.5) ^ 2 / (2 * 0.5) by ring]; ring]
    exact ((integrable_gaussianPDFReal 0 1).const_mul _).add
      ((integrable_gaussianPDFReal 3.5 vtNN).const_mul _)

/-- Membership of the bump-on-tail equilibrium in $L^2(\mathbb{R}, e^{v^2/2}\,dv)$ whenever
$0 < v_t < 2$ (covering the Section 5.2 parameter $v_t = 0.5$). -/
theorem integrable_sq_bumpOnTailEquilibrium_mul_invGaussianWeight
    {w1 w2 u vt : ℝ} (hvt_pos : 0 < vt) (hvt_lt : vt < 2) :
    Integrable (fun v : ℝ ↦ bumpOnTailEquilibrium w1 w2 u vt v ^ 2 * invGaussianWeight v)
      volume := by
  let c1 : ℝ := w1 / Real.sqrt (2 * Real.pi)
  let c2 : ℝ := w2 / Real.sqrt (2 * Real.pi * vt)
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ bumpOnTailEquilibrium w1 w2 u vt v ^ 2 * invGaussianWeight v) volume := by
    have h1 : Continuous (bumpOnTailEquilibrium w1 w2 u vt) := by
      rw [show bumpOnTailEquilibrium w1 w2 u vt = fun v ↦
        c1 * Real.exp (-(v ^ 2 / 2)) + c2 * Real.exp (-((v - u) ^ 2 / (2 * vt))) from
        funext (bumpOnTailEquilibrium_def w1 w2 u vt)]
      fun_prop
    have h2 : Continuous invGaussianWeight := by
      rw [show invGaussianWeight = fun v ↦ Real.exp (v ^ 2 / 2) from
        funext invGaussianWeight_def]
      fun_prop
    exact ((h1.pow 2).mul h2).aestronglyMeasurable
  have hint1 : Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 2)) ^ 2 * invGaussianWeight v)
      volume := by simpa using integrable_exp_neg_sq_shift_mul_invGaussianWeight 0
  have hb_pos : 0 < (2 - vt) / (2 * vt) :=
    div_pos (sub_pos.mpr hvt_lt) (mul_pos two_pos hvt_pos)
  have hint2 : Integrable
      (fun v : ℝ ↦ Real.exp (-((v - u) ^ 2 / (2 * vt))) ^ 2 * invGaussianWeight v) volume := by
    rw [show (fun v : ℝ ↦ Real.exp (-((v - u) ^ 2 / (2 * vt))) ^ 2 * invGaussianWeight v) =
      fun v : ℝ ↦ Real.exp (u ^ 2 / (2 - vt)) *
        Real.exp (-((2 - vt) / (2 * vt)) * (v - 2 * u / (2 - vt)) ^ 2) from funext fun v ↦ by
      rw [invGaussianWeight_def, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [hvt_pos.ne', (sub_pos.mpr hvt_lt).ne']; ring]
    exact ((integrable_exp_neg_mul_sq hb_pos).comp_sub_right
      (2 * u / (2 - vt))).const_mul (Real.exp (u ^ 2 / (2 - vt)))
  have hdom : Integrable (fun v : ℝ ↦
      (2 * c1 ^ 2) * (Real.exp (-(v ^ 2 / 2)) ^ 2 * invGaussianWeight v) +
        (2 * c2 ^ 2) * (Real.exp (-((v - u) ^ 2 / (2 * vt))) ^ 2 * invGaussianWeight v))
      volume := (hint1.const_mul _).add (hint2.const_mul _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (invGaussianWeight_pos v).le),
    bumpOnTailEquilibrium_def]
  calc (c1 * Real.exp (-(v ^ 2 / 2)) + c2 * Real.exp (-((v - u) ^ 2 / (2 * vt)))) ^ 2 *
      invGaussianWeight v
      ≤ 2 * ((c1 * Real.exp (-(v ^ 2 / 2))) ^ 2 * invGaussianWeight v) +
          2 * ((c2 * Real.exp (-((v - u) ^ 2 / (2 * vt)))) ^ 2 * invGaussianWeight v) :=
        add_sq_mul_le _ _ _ (invGaussianWeight_pos v).le
    _ = (2 * c1 ^ 2) * (Real.exp (-(v ^ 2 / 2)) ^ 2 * invGaussianWeight v) +
          (2 * c2 ^ 2) * (Real.exp (-((v - u) ^ 2 / (2 * vt))) ^ 2 * invGaussianWeight v) := by
      ring

/-- Sine-perturbed bump-on-tail initial distribution (`main_v1.tex:949`):
$f_0(x, v) = (1 + \varepsilon\sin(0.2 x))\mu_{\mathrm{BoT}}(v)$. -/
noncomputable def bumpOnTailInitial (w1 w2 u vt ε x v : ℝ) : ℝ :=
  (1 + ε * Real.sin (0.2 * x)) * bumpOnTailEquilibrium w1 w2 u vt v

theorem bumpOnTailInitial_def (w1 w2 u vt ε x v : ℝ) :
    bumpOnTailInitial w1 w2 u vt ε x v =
      (1 + ε * Real.sin (0.2 * x)) * bumpOnTailEquilibrium w1 w2 u vt v := by
  unfold bumpOnTailInitial; rfl

/-- Spatial $10\pi$-periodicity of `bumpOnTailInitial` (`main_v1.tex:949`). -/
theorem bumpOnTailInitial_periodic (w1 w2 u vt ε v : ℝ) :
    Function.Periodic (fun x ↦ bumpOnTailInitial w1 w2 u vt ε x v) (10 * Real.pi) := by
  intro x
  dsimp only
  rw [bumpOnTailInitial_def, bumpOnTailInitial_def]
  have harg : 0.2 * (x + 10 * Real.pi) = 0.2 * x + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

/-- Total spatial mass of `bumpOnTailInitial` over $[0, 10\pi]$ equals
$10\pi(\omega_1 + \omega_2)$ (`main_v1.tex:945, 949`). -/
theorem bumpOnTailInitial_total_mass {w1 w2 u vt : ℝ} (hvt : 0 < vt) (ε : ℝ) :
    ∫ x in (0 : ℝ)..(10 * Real.pi), macroDensity (bumpOnTailInitial w1 w2 u vt ε x) =
      10 * Real.pi * (w1 + w2) := by
  have hrho : (fun x : ℝ ↦ macroDensity (bumpOnTailInitial w1 w2 u vt ε x)) =
      fun x : ℝ ↦ (1 + ε * Real.sin (0.2 * x)) * (w1 + w2) := by
    ext x
    have hfn : bumpOnTailInitial w1 w2 u vt ε x =
        fun v ↦ (1 + ε * Real.sin (0.2 * x)) * bumpOnTailEquilibrium w1 w2 u vt v :=
      funext (bumpOnTailInitial_def w1 w2 u vt ε x)
    rw [macroDensity_def, hfn, integral_const_mul, ← macroDensity_def,
      macroDensity_bumpOnTailEquilibrium hvt]
  rw [hrho]
  have hd : ∀ x ∈ Set.uIcc 0 (10 * Real.pi),
      HasDerivAt (fun y : ℝ ↦ (y - 5 * ε * Real.cos (0.2 * y)) * (w1 + w2))
        ((1 + ε * Real.sin (0.2 * x)) * (w1 + w2)) x := fun x _ ↦ by
    have harg : HasDerivAt (fun y : ℝ ↦ (0.2 : ℝ) * y) 0.2 x := by
      simpa using (hasDerivAt_id x).const_mul (0.2 : ℝ)
    have hcos := ((Real.hasDerivAt_cos (0.2 * x)).comp x harg).const_mul (5 * ε)
    refine (((hasDerivAt_id x).sub hcos).mul_const (w1 + w2)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦
      (1 + ε * Real.sin (0.2 * x)) * (w1 + w2)).intervalIntegrable _ _)]
  have h2pi : Real.cos (0.2 * (10 * Real.pi)) = 1 := by
    rw [show (0.2 : ℝ) * (10 * Real.pi) = 2 * Real.pi by ring, Real.cos_two_pi]
  simp [h2pi]; ring

/-- Trigonometric external control basis expansion (`eq:H expansion`, `main_v1.tex:844`):
$H(x) = \sum_{k=1}^{K} \alpha_k \sin\bigl(\frac{k}{5} x\bigr)
+ \sum_{k=0}^{K} \beta_k \cos\bigl(\frac{k}{5} x\bigr)$. -/
noncomputable def trigControlField (K : ℕ) (α β : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, α k * Real.sin ((k : ℝ) / 5 * x)) +
    ∑ k ∈ Finset.range (K + 1), β k * Real.cos ((k : ℝ) / 5 * x)

theorem trigControlField_def (K : ℕ) (α β : ℕ → ℝ) (x : ℝ) :
    trigControlField K α β x =
      (∑ k ∈ Finset.Icc 1 K, α k * Real.sin ((k : ℝ) / 5 * x)) +
        ∑ k ∈ Finset.range (K + 1), β k * Real.cos ((k : ℝ) / 5 * x) := by
  unfold trigControlField; rfl

/-- Spatial $10\pi$-periodicity of `trigControlField` on $[0, 10\pi]$ (`main_v1.tex:838, 844`). -/
theorem trigControlField_periodic (K : ℕ) (α β : ℕ → ℝ) (x : ℝ) :
    trigControlField K α β (x + 10 * Real.pi) = trigControlField K α β x := by
  rw [trigControlField_def, trigControlField_def]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [show (k : ℝ) / 5 * (x + 10 * Real.pi) = (k : ℝ) / 5 * x + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  · rw [show (k : ℝ) / 5 * (x + 10 * Real.pi) = (k : ℝ) / 5 * x + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]

/-- Any spatially homogeneous velocity profile $\mu(v)$ with moments $\bar{m}_k = m_k(\mu)$
and $(2\pi)^{1/4} \bar{m}_0 = \rho_{\mathrm{ion}}$ solves `isInfiniteMomentSol` with
$E = \phi = H = 0$ (`eq:optimization with moments`, `main_v1.tex:449–451`). -/
theorem homogeneous_equilibrium_isInfiniteMomentSol {μ : ℝ → ℝ} {ρ_ion : ℝ}
    (hneutral : (2 * Real.pi) ^ ((1 : ℝ) / 4) * hermiteMoment 0 μ = ρ_ion) :
    isInfiniteMomentSol (fun k _ _ ↦ hermiteMoment k μ) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) ρ_ion := by
  rw [isInfiniteMomentSol_def]
  refine ⟨fun _ _ _ ↦ differentiableAt_const _, fun _ _ _ ↦ differentiableAt_const _,
    fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ differentiableAt_const _,
    fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ ?_⟩
  rw [deriv_const, eq_comm, sub_eq_zero]
  exact hneutral

/-! ### 2. Unconditional Joint Non-Vacuity Witnesses for Proposition 3.1 and Corollary 3.2 -/

/-- Unconditional joint-satisfiability witness for Proposition 3.1
(`tsum_tail_sq_hermiteMoment_le_pow`, `main_v1.tex:528-542`) on $g(v) = e^{-(v-1)^2/2}$
at $N = 2, k = 1$, discharging all hypotheses with strictly positive weighted norm. -/
theorem exists_joint_prop_3_1_gaussian_witness :
    ∃ g : ℝ → ℝ,
      g = (fun v : ℝ ↦ Real.exp (-((v - 1) ^ 2 / 2))) ∧
      (∀ j < 1, Differentiable ℝ (iterLadderOp j g)) ∧
      (∀ m : ℕ, ∀ j < 1,
        Integrable (fun v ↦ iterLadderOp j g v * normProbHermite (2 + 1 + m - j) v) volume) ∧
      (∀ m : ℕ, ∀ j < 1,
        Integrable
          (fun v ↦ iterLadderOp (j + 1) g v * normProbHermite (2 + 1 + m - (j + 1)) v)
          volume) ∧
      (∀ m : ℕ, ∀ j < 1,
        Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (2 + 1 + m - (j + 1)) v)
          atTop (𝓝 0)) ∧
      (∀ m : ℕ, ∀ j < 1,
        Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (2 + 1 + m - (j + 1)) v)
          atBot (𝓝 0)) ∧
      AEStronglyMeasurable (iterLadderOp 1 g) volume ∧
      Integrable (fun v ↦ iterLadderOp 1 g v ^ 2 * invGaussianWeight v) volume ∧
      0 < weightedVelNormSq (iterLadderOp 1 g) ∧
      ∑' m : ℕ, hermiteMoment (2 + 1 + m) g ^ 2 ≤
        (1 : ℝ) ^ 1 * (2 : ℝ) ^ (-(1 : ℤ)) * weightedVelNormSq (iterLadderOp 1 g) := by
  let g : ℝ → ℝ := fun v ↦ Real.exp (-((v - 1) ^ 2 / 2))
  have hg_diff : Differentiable ℝ g :=
    (by fun_prop : Differentiable ℝ fun v : ℝ ↦ -((v - 1) ^ 2 / 2)).exp
  have hg_ladder : ladderOp g = g := by
    ext v
    have hpoly : HasDerivAt (fun u : ℝ ↦ -((u - 1) ^ 2 / 2)) (-(v - 1)) v :=
      (((((hasDerivAt_id' v).sub_const 1).pow 2).div_const 2).fun_neg).congr_deriv (by ring)
    have hd : HasDerivAt g (-(v - 1) * g v) v := (hpoly.exp).congr_deriv (by dsimp [g]; ring)
    rw [ladderOp_def, hd.deriv]; ring
  have hiter0 : iterLadderOp 0 g = g := iterLadderOp_zero g
  have hiter1 : iterLadderOp 1 g = g := by rw [iterLadderOp_succ 0 g, hg_ladder, hiter0]
  have hdiff : ∀ j < 1, Differentiable ℝ (iterLadderOp j g) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [hiter0]
    exact hg_diff
  have hint₀ : ∀ m : ℕ, ∀ j < 1,
      Integrable (fun v ↦ iterLadderOp j g v * normProbHermite (2 + 1 + m - j) v) volume :=
    fun m j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [hiter0]; exact integrable_exp_neg_half_sq_shift_mul_normProbHermite 1 _
  have hint₁ : ∀ m : ℕ, ∀ j < 1,
      Integrable (fun v ↦ iterLadderOp (j + 1) g v * normProbHermite (2 + 1 + m - (j + 1)) v)
        volume := fun m j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [hiter1]; exact integrable_exp_neg_half_sq_shift_mul_normProbHermite 1 _
  have hrew_prod : ∀ kIdx : ℕ, (fun v : ℝ ↦ g v * normProbHermite kIdx v) =
      fun v : ℝ ↦ (Real.sqrt (hermiteNormConst kIdx))⁻¹ *
        (Polynomial.eval v (Polynomial.map (algebraMap ℤ ℝ) (Polynomial.hermite kIdx)) *
          Real.exp (-((v - 1) ^ 2 / 2))) := fun kIdx ↦ funext fun v ↦ by
    rw [normProbHermite_def, probHermite_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp only [g]; ring
  have htop : ∀ m : ℕ, ∀ j < 1,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (2 + 1 + m - (j + 1)) v)
        atTop (𝓝 0) := fun m j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [hiter0, hrew_prod]
    simpa using (tendsto_eval_mul_exp_neg_half_sq_shift_atTop _ 1).const_mul _
  have hbot : ∀ m : ℕ, ∀ j < 1,
      Tendsto (fun v ↦ iterLadderOp j g v * normProbHermite (2 + 1 + m - (j + 1)) v)
        atBot (𝓝 0) := fun m j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [hiter0, hrew_prod]
    simpa using (tendsto_eval_mul_exp_neg_half_sq_shift_atBot _ 1).const_mul _
  have hAk_meas : AEStronglyMeasurable (iterLadderOp 1 g) volume := by
    rw [hiter1]; exact hg_diff.continuous.aestronglyMeasurable
  have hAk_int : Integrable (fun v ↦ iterLadderOp 1 g v ^ 2 * invGaussianWeight v) volume := by
    rw [hiter1]; exact integrable_exp_neg_sq_shift_mul_invGaussianWeight 1
  have hnorm_pos : 0 < weightedVelNormSq (iterLadderOp 1 g) := by
    rw [weightedVelNormSq_def, hiter1, show (fun v : ℝ ↦ g v ^ 2 * invGaussianWeight v) =
      fun v : ℝ ↦ Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (v - 2) ^ 2) from funext fun v ↦ by
        rw [invGaussianWeight_def, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring,
      integral_const_mul, integral_sub_right_eq_self (μ := volume)
        (fun u ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) 2, integral_gaussian]
    positivity
  have hbound := tsum_tail_sq_hermiteMoment_le_pow (N := 2) (k := 1) (by omega) (by omega)
    hdiff hint₀ hint₁ htop hbot hAk_meas hAk_int
  exact ⟨g, rfl, hdiff, hint₀, hint₁, htop, hbot, hAk_meas, hAk_int, hnorm_pos,
    by simpa using hbound⟩

/-- Unconditional joint-satisfiability witness for Corollary 3.2
(`tsum_tail_spatial_moment_sq_le`, `main_v1.tex:566–571`) on $s = [0, 10\pi]$ at $N = 2, k = 1$,
with strictly positive spatial-velocity ladder norm on the RHS. -/
theorem exists_joint_cor_3_2_witness :
    ∃ (s : Set ℝ) (f : ℝ → ℝ → ℝ) (μ : ℝ → ℝ),
      MeasurableSet s ∧
      (∀ x ∈ s, ∀ m : ℕ,
        Integrable (fun v ↦ f x v * normProbHermite (2 + 1 + m) v) volume) ∧
      (∀ m : ℕ, Integrable (fun v ↦ μ v * normProbHermite (2 + 1 + m) v) volume) ∧
      (∀ x ∈ s, ∀ j < 1, Differentiable ℝ (iterLadderOp j (fun v ↦ f x v - μ v))) ∧
      (∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
        Integrable (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
          normProbHermite (2 + 1 + m - j) v) volume) ∧
      (∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
        Integrable (fun v ↦ iterLadderOp (j + 1) (fun u ↦ f x u - μ u) v *
          normProbHermite (2 + 1 + m - (j + 1)) v) volume) ∧
      (∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
        Tendsto (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
          normProbHermite (2 + 1 + m - (j + 1)) v) atTop (𝓝 0)) ∧
      (∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
        Tendsto (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
          normProbHermite (2 + 1 + m - (j + 1)) v) atBot (𝓝 0)) ∧
      (∀ x ∈ s, AEStronglyMeasurable (iterLadderOp 1 (fun v ↦ f x v - μ v)) volume) ∧
      (∀ x ∈ s,
        Integrable
          (fun v ↦ iterLadderOp 1 (fun u ↦ f x u - μ u) v ^ 2 * invGaussianWeight v)
          volume) ∧
      (∀ m : ℕ, IntegrableOn
        (fun x ↦ (hermiteMoment (2 + 1 + m) (f x) - hermiteMoment (2 + 1 + m) μ) ^ 2) s) ∧
      IntegrableOn (fun x ↦ weightedVelNormSq (iterLadderOp 1 (fun v ↦ f x v - μ v))) s ∧
      0 < ∫ x in s, weightedVelNormSq (iterLadderOp 1 (fun v ↦ f x v - μ v)) ∧
      ∑' m : ℕ,
        ∫ x in s, (hermiteMoment (2 + 1 + m) (f x) - hermiteMoment (2 + 1 + m) μ) ^ 2 ≤
          (1 : ℝ) ^ 1 * (2 : ℝ) ^ (-(1 : ℤ)) *
            ∫ x in s, weightedVelNormSq (iterLadderOp 1 (fun v ↦ f x v - μ v)) := by
  let s : Set ℝ := Set.Icc (0 : ℝ) (10 * Real.pi)
  let μ : ℝ → ℝ := twoStreamEquilibrium 2.4
  let g : ℝ → ℝ := fun v ↦ Real.exp (-((v - 1) ^ 2 / 2))
  let f : ℝ → ℝ → ℝ := fun x v ↦ μ v + Real.cos (0.2 * x) * g v
  let c : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi))
  have hs : MeasurableSet s := measurableSet_Icc
  have hμ_mom : ∀ m : ℕ, Integrable (fun v ↦ μ v * normProbHermite (2 + 1 + m) v) volume :=
    fun m ↦ by
      rw [show (fun v : ℝ ↦ μ v * normProbHermite (2 + 1 + m) v) = fun v : ℝ ↦
        c * (Real.exp (-((v - 2.4) ^ 2 / 2)) * normProbHermite (2 + 1 + m) v) +
          c * (Real.exp (-((v - (-2.4)) ^ 2 / 2)) * normProbHermite (2 + 1 + m) v) from
        funext fun v ↦ by simp only [μ, twoStreamEquilibrium_def, sub_neg_eq_add, c]; ring]
      exact ((integrable_exp_neg_half_sq_shift_mul_normProbHermite 2.4 _).const_mul c).add
        ((integrable_exp_neg_half_sq_shift_mul_normProbHermite (-2.4) _).const_mul c)
  have hf_mom_all : ∀ x : ℝ, ∀ m : ℕ,
      Integrable (fun v ↦ f x v * normProbHermite (2 + 1 + m) v) volume := fun x m ↦ by
    rw [show (fun v : ℝ ↦ f x v * normProbHermite (2 + 1 + m) v) = fun v : ℝ ↦
      μ v * normProbHermite (2 + 1 + m) v +
        Real.cos (0.2 * x) * (g v * normProbHermite (2 + 1 + m) v) from
      funext fun v ↦ by dsimp only [f]; ring]
    exact (hμ_mom m).add ((integrable_exp_neg_half_sq_shift_mul_normProbHermite 1 _).const_mul _)
  have hf_mom : ∀ x ∈ s, ∀ m : ℕ,
      Integrable (fun v ↦ f x v * normProbHermite (2 + 1 + m) v) volume :=
    fun x _ m ↦ hf_mom_all x m
  have hg_diff : Differentiable ℝ g :=
    (by fun_prop : Differentiable ℝ fun v : ℝ ↦ -((v - 1) ^ 2 / 2)).exp
  have hg_ladder : ladderOp g = g := by
    ext v
    have hpoly : HasDerivAt (fun u : ℝ ↦ -((u - 1) ^ 2 / 2)) (-(v - 1)) v :=
      (((((hasDerivAt_id' v).sub_const 1).pow 2).div_const 2).fun_neg).congr_deriv (by ring)
    have hd : HasDerivAt g (-(v - 1) * g v) v := (hpoly.exp).congr_deriv (by dsimp [g]; ring)
    rw [ladderOp_def, hd.deriv]; ring
  have hsub_eq : ∀ x : ℝ, (fun v ↦ f x v - μ v) = fun v ↦ Real.cos (0.2 * x) * g v :=
    fun x ↦ funext fun v ↦ by dsimp only [f]; ring
  have hiter0 : ∀ x : ℝ,
      iterLadderOp 0 (fun v ↦ f x v - μ v) = fun v ↦ Real.cos (0.2 * x) * g v :=
    fun x ↦ by rw [iterLadderOp_zero, hsub_eq x]
  have hladder_x : ∀ x : ℝ,
      ladderOp (fun v ↦ Real.cos (0.2 * x) * g v) = fun v ↦ Real.cos (0.2 * x) * g v :=
    fun x ↦ by
      ext v
      rw [ladderOp_def, deriv_const_mul _ hg_diff.differentiableAt]
      have hv := congrFun hg_ladder v
      rw [ladderOp_def] at hv
      calc Real.cos (0.2 * x) * deriv g v + v * (Real.cos (0.2 * x) * g v)
          = Real.cos (0.2 * x) * (deriv g v + v * g v) := by ring
        _ = Real.cos (0.2 * x) * g v := by rw [hv]
  have hiter1 : ∀ x : ℝ,
      iterLadderOp 1 (fun v ↦ f x v - μ v) = fun v ↦ Real.cos (0.2 * x) * g v :=
    fun x ↦ by rw [iterLadderOp_succ 0, hsub_eq x, hladder_x x, iterLadderOp_zero]
  have hdiff : ∀ x ∈ s, ∀ j < 1, Differentiable ℝ (iterLadderOp j (fun v ↦ f x v - μ v)) :=
    fun x _ j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [hiter0 x]
      exact hg_diff.const_mul _
  have hint₀ : ∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
      Integrable (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
        normProbHermite (2 + 1 + m - j) v) volume := fun x _ m j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [hiter0 x]
    rw [show (fun v : ℝ ↦ Real.cos (0.2 * x) * g v * normProbHermite (2 + 1 + m - 0) v) =
      fun v : ℝ ↦ Real.cos (0.2 * x) * (g v * normProbHermite (2 + 1 + m - 0) v) from
      funext fun v ↦ by ring]
    exact (integrable_exp_neg_half_sq_shift_mul_normProbHermite 1 _).const_mul _
  have hint₁ : ∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
      Integrable (fun v ↦ iterLadderOp (j + 1) (fun u ↦ f x u - μ u) v *
        normProbHermite (2 + 1 + m - (j + 1)) v) volume := fun x _ m j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [zero_add, hiter1 x]
    rw [show (fun v : ℝ ↦ Real.cos (0.2 * x) * g v * normProbHermite (2 + 1 + m - 1) v) =
      fun v : ℝ ↦ Real.cos (0.2 * x) * (g v * normProbHermite (2 + 1 + m - 1) v) from
      funext fun v ↦ by ring]
    exact (integrable_exp_neg_half_sq_shift_mul_normProbHermite 1 _).const_mul _
  have hrew_prod : ∀ x : ℝ, ∀ kIdx : ℕ, (fun v : ℝ ↦ (Real.cos (0.2 * x) * g v) *
      normProbHermite kIdx v) =
      fun v : ℝ ↦ (Real.cos (0.2 * x) * (Real.sqrt (hermiteNormConst kIdx))⁻¹) *
        (Polynomial.eval v (Polynomial.map (algebraMap ℤ ℝ) (Polynomial.hermite kIdx)) *
          Real.exp (-((v - 1) ^ 2 / 2))) := fun x kIdx ↦ funext fun v ↦ by
    rw [normProbHermite_def, probHermite_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp only [g]; ring
  have htop : ∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
      Tendsto (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
        normProbHermite (2 + 1 + m - (j + 1)) v) atTop (𝓝 0) := fun x _ m j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [hiter0 x, hrew_prod]
    simpa using (tendsto_eval_mul_exp_neg_half_sq_shift_atTop _ 1).const_mul _
  have hbot : ∀ x ∈ s, ∀ m : ℕ, ∀ j < 1,
      Tendsto (fun v ↦ iterLadderOp j (fun u ↦ f x u - μ u) v *
        normProbHermite (2 + 1 + m - (j + 1)) v) atBot (𝓝 0) := fun x _ m j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [hiter0 x, hrew_prod]
    simpa using (tendsto_eval_mul_exp_neg_half_sq_shift_atBot _ 1).const_mul _
  have hAk_meas : ∀ x ∈ s, AEStronglyMeasurable (iterLadderOp 1 (fun v ↦ f x v - μ v)) volume :=
    fun x _ ↦ by
      rw [hiter1 x]
      exact (hg_diff.continuous.const_mul _).aestronglyMeasurable
  have hAk_int : ∀ x ∈ s,
      Integrable (fun v ↦ iterLadderOp 1 (fun u ↦ f x u - μ u) v ^ 2 * invGaussianWeight v)
        volume := fun x _ ↦ by
    rw [hiter1 x]
    rw [show (fun v : ℝ ↦ (Real.cos (0.2 * x) * g v) ^ 2 * invGaussianWeight v) =
      fun v : ℝ ↦ Real.cos (0.2 * x) ^ 2 * (g v ^ 2 * invGaussianWeight v) from
      funext fun v ↦ by ring]
    exact (integrable_exp_neg_sq_shift_mul_invGaussianWeight 1).const_mul _
  have h_int_sq : ∀ m : ℕ, IntegrableOn
      (fun x ↦ (hermiteMoment (2 + 1 + m) (f x) - hermiteMoment (2 + 1 + m) μ) ^ 2) s := by
    intro m
    have hmom_diff : (fun x : ℝ ↦
        (hermiteMoment (2 + 1 + m) (f x) - hermiteMoment (2 + 1 + m) μ) ^ 2) =
        fun x : ℝ ↦ (Real.cos (0.2 * x) * hermiteMoment (2 + 1 + m) g) ^ 2 := by
      ext x
      have hsub : hermiteMoment (2 + 1 + m) (f x) - hermiteMoment (2 + 1 + m) μ =
          Real.cos (0.2 * x) * hermiteMoment (2 + 1 + m) g := by
        have hrew : (fun v ↦ f x v * normProbHermite (2 + 1 + m) v -
            μ v * normProbHermite (2 + 1 + m) v) =
            fun v ↦ Real.cos (0.2 * x) * (g v * normProbHermite (2 + 1 + m) v) := by
          ext v; dsimp only [f]; ring
        rw [hermiteMoment_def, hermiteMoment_def, hermiteMoment_def,
          ← integral_sub (hf_mom_all x m) (hμ_mom m), hrew, integral_const_mul]
      rw [hsub]
    rw [hmom_diff]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      (Real.cos (0.2 * x) * hermiteMoment (2 + 1 + m) g) ^ 2).integrableOn_Icc
  have hrhs_fn : (fun x : ℝ ↦ weightedVelNormSq (iterLadderOp 1 (fun v ↦ f x v - μ v))) =
      fun x : ℝ ↦ Real.cos (0.2 * x) ^ 2 * weightedVelNormSq g := funext fun x ↦ by
    rw [hiter1 x, weightedVelNormSq_def, weightedVelNormSq_def, ← integral_const_mul]
    congr 1 with v; ring
  have h_int_rhs :
      IntegrableOn (fun x ↦ weightedVelNormSq (iterLadderOp 1 (fun v ↦ f x v - μ v))) s := by
    rw [hrhs_fn]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      Real.cos (0.2 * x) ^ 2 * weightedVelNormSq g).integrableOn_Icc
  have hg_norm_pos : 0 < weightedVelNormSq g := by
    rw [weightedVelNormSq_def, show (fun v : ℝ ↦ g v ^ 2 * invGaussianWeight v) =
      fun v : ℝ ↦ Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (v - 2) ^ 2) from funext fun v ↦ by
        rw [invGaussianWeight_def, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring,
      integral_const_mul, integral_sub_right_eq_self (μ := volume)
        (fun u ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) 2, integral_gaussian]
    positivity
  have hcos_int : ∫ x in s, Real.cos (0.2 * x) ^ 2 = 5 * Real.pi := by
    dsimp only [s]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 10 * Real.pi)]
    have hd : ∀ x ∈ Set.uIcc 0 (10 * Real.pi),
        HasDerivAt (fun y : ℝ ↦ y / 2 + (5 / 4 : ℝ) * Real.sin (0.4 * y))
          (Real.cos (0.2 * x) ^ 2) x := fun x _ ↦ by
      have harg : HasDerivAt (fun y : ℝ ↦ (0.4 : ℝ) * y) 0.4 x := by
        simpa using (hasDerivAt_id x).const_mul (0.4 : ℝ)
      have hsin := ((Real.hasDerivAt_sin (0.4 * x)).comp x harg).const_mul (5 / 4 : ℝ)
      refine (((hasDerivAt_id x).div_const 2).fun_add hsin).congr_deriv ?_
      have h2m : Real.cos (0.4 * x) = 2 * Real.cos (0.2 * x) ^ 2 - 1 := by
        rw [show (0.4 : ℝ) * x = 2 * (0.2 * x) by ring, Real.cos_two_mul]
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (0.2 * x) ^ 2).intervalIntegrable _ _)]
    have h4pi : Real.sin (0.4 * (10 * Real.pi)) = 0 := by
      rw [show (0.4 : ℝ) * (10 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp [h4pi]; ring
  have hrhs_pos : 0 < ∫ x in s, weightedVelNormSq (iterLadderOp 1 (fun v ↦ f x v - μ v)) := by
    rw [hrhs_fn, integral_mul_const, hcos_int]
    exact mul_pos (by positivity) hg_norm_pos
  have hbound := tsum_tail_spatial_moment_sq_le hs (N := 2) (k := 1) (by omega) (by omega)
    hf_mom hμ_mom hdiff hint₀ hint₁ htop hbot hAk_meas hAk_int h_int_sq h_int_rhs
  exact ⟨s, f, μ, hs, hf_mom, hμ_mom, hdiff, hint₀, hint₁, htop, hbot, hAk_meas, hAk_int,
    h_int_sq, h_int_rhs, hrhs_pos, by simpa using hbound⟩

/-! ### 3. Verified Source Discrepancy Counterexamples -/

/-- Drifting unit-variance Maxwellian distribution (`main_v1.tex:259`):
$f(x, v, t) = \frac{1}{\sqrt{2\pi}}\exp\bigl(-\frac{(v - t)^2}{2}\bigr)$. -/
noncomputable def driftingMaxwellian (_x v t : ℝ) : ℝ :=
  Real.exp (-((v - t) ^ 2 / 2)) / Real.sqrt (2 * Real.pi)

theorem driftingMaxwellian_def (x v t : ℝ) :
    driftingMaxwellian x v t = Real.exp (-((v - t) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
  unfold driftingMaxwellian; rfl

private lemma driftingMaxwellian_eq_gaussianPDFReal (x v t : ℝ) :
    driftingMaxwellian x v t = gaussianPDFReal t 1 v := by
  rw [driftingMaxwellian_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [show -((v - t) ^ 2 / 2) = -(v - t) ^ 2 / 2 by ring, div_eq_inv_mul]

private lemma integrable_pow_mul_driftingMaxwellian (d : ℕ) (y s : ℝ) :
    Integrable (fun v : ℝ ↦ v ^ d * driftingMaxwellian y v s) volume := by
  have hrew : (fun v : ℝ ↦ v ^ d * driftingMaxwellian y v s) =
      fun v : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (Polynomial.eval v (Polynomial.X ^ d) * Real.exp (-((v - s) ^ 2 / 2))) := by
    ext v; rw [driftingMaxwellian_def, Polynomial.eval_pow, Polynomial.eval_X]; ring
  rw [hrew]; exact (integrable_eval_mul_exp_neg_half_sq_shift (Polynomial.X ^ d) s).const_mul _

private lemma hermiteMoment_gaussianPDFReal_zero_one (n : ℕ) :
    hermiteMoment n (gaussianPDFReal 0 1) =
      if 0 = n then (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ else 0 := by
  let c0 : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
  have hc0_sq : c0 * c0 = Real.sqrt (2 * Real.pi) :=
    Real.mul_self_sqrt (Real.sqrt_nonneg (2 * Real.pi))
  have hc0_ne : c0 ≠ 0 := by positivity
  have hrew : (fun v : ℝ ↦ gaussianPDFReal 0 1 v * normProbHermite n v) =
      fun v : ℝ ↦ c0⁻¹ * (normProbHermite 0 v * normProbHermite n v * Real.exp (-(v ^ 2 / 2))) := by
    ext v
    rw [gaussianPDFReal_def, normProbHermite_def 0 v, probHermite_zero, hermiteNormConst_def 0]
    simp only [NNReal.coe_one, mul_one, sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    change _ = c0⁻¹ * (1 / c0 * normProbHermite n v * _)
    rw [← hc0_sq, show -v ^ 2 / 2 = -(v ^ 2 / 2) by ring]
    field_simp [hc0_ne]
  rw [hermiteMoment_def, hrew, integral_const_mul, integral_normProbHermite_mul_gaussian]
  split_ifs <;> simp [c0]

/-- Macroscopic density $\rho = 1$ of `driftingMaxwellian`. -/
theorem macroDensity_driftingMaxwellian (x t : ℝ) :
    macroDensity (fun v ↦ driftingMaxwellian x v t) = 1 := by
  have hfn : (fun v ↦ driftingMaxwellian x v t) = gaussianPDFReal t 1 := by
    ext v; exact driftingMaxwellian_eq_gaussianPDFReal x v t
  rw [macroDensity_def, hfn, integral_gaussianPDFReal_eq_one t one_ne_zero]

/-- Macroscopic momentum $J = t$ of `driftingMaxwellian`. -/
theorem macroMomentum_driftingMaxwellian (x t : ℝ) :
    macroMomentum (fun v ↦ driftingMaxwellian x v t) = t := by
  have hfn : (fun v ↦ v * driftingMaxwellian x v t) = fun v ↦ gaussianPDFReal t 1 v • v := by
    ext v; rw [driftingMaxwellian_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
  rw [macroMomentum_def, hfn,
    ← integral_gaussianReal_eq_integral_smul (μ := t) (v := 1) one_ne_zero,
    integral_id_gaussianReal]

/-- Macroscopic energy $\mathcal{E} = \frac{1 + t^2}{2}$ of `driftingMaxwellian`. -/
theorem macroEnergy_driftingMaxwellian (x t : ℝ) :
    macroEnergy (fun v ↦ driftingMaxwellian x v t) = (1 + t ^ 2) / 2 := by
  have h0int := integrable_gaussianPDFReal 0 1
  have h1int : Integrable (fun v : ℝ ↦ v * gaussianPDFReal 0 1 v) volume := by
    simpa [driftingMaxwellian_eq_gaussianPDFReal] using integrable_pow_mul_driftingMaxwellian 1 0 0
  have h2int : Integrable (fun v : ℝ ↦ v ^ 2 * gaussianPDFReal 0 1 v) volume := by
    simpa [driftingMaxwellian_eq_gaussianPDFReal] using integrable_pow_mul_driftingMaxwellian 2 0 0
  have h1mean : ∫ v : ℝ, v * gaussianPDFReal 0 1 v = 0 := by
    have hm := macroMomentum_driftingMaxwellian 0 0; rw [macroMomentum_def] at hm
    simpa [driftingMaxwellian_eq_gaussianPDFReal] using hm
  have hvar : ∫ v : ℝ, v ^ 2 * gaussianPDFReal 0 1 v = 1 := by
    have hm2 := hermiteMoment_gaussianPDFReal_zero_one 2
    rw [hermiteMoment_two_eq_energy h0int h2int] at hm2
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte] at hm2
    have hE := (mul_eq_zero.mp hm2).resolve_left
      (by positivity : (Real.sqrt (2 * Real.sqrt (2 * Real.pi)))⁻¹ ≠ 0)
    have hd : macroDensity (gaussianPDFReal 0 1) = 1 := by
      rw [macroDensity_def, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    rw [macroEnergy_def, ← integral_const_mul] at hE
    rw [show (fun v : ℝ ↦ 2 * ((v ^ 2 / 2) * gaussianPDFReal 0 1 v)) =
      fun v ↦ v ^ 2 * gaussianPDFReal 0 1 v from funext fun v ↦ by ring] at hE
    linarith
  have hshift : ∫ v : ℝ, v ^ 2 * driftingMaxwellian x v t =
      ∫ v : ℝ, (v + t) ^ 2 * gaussianPDFReal 0 1 v := by
    rw [← integral_add_right_eq_self (μ := volume)
      (fun v : ℝ ↦ v ^ 2 * driftingMaxwellian x v t) t]
    congr 1 with v; rw [driftingMaxwellian_eq_gaussianPDFReal, gaussianPDFReal_add, sub_self]
  have hexpand : ∫ v : ℝ, (v + t) ^ 2 * gaussianPDFReal 0 1 v = 1 + t ^ 2 := by
    have hadd12 : Integrable (fun v : ℝ ↦ v ^ 2 * gaussianPDFReal 0 1 v +
        2 * t * (v * gaussianPDFReal 0 1 v)) volume := h2int.add (h1int.const_mul _)
    rw [show (fun v : ℝ ↦ (v + t) ^ 2 * gaussianPDFReal 0 1 v) = fun v : ℝ ↦
      (v ^ 2 * gaussianPDFReal 0 1 v + 2 * t * (v * gaussianPDFReal 0 1 v)) +
        t ^ 2 * gaussianPDFReal 0 1 v from funext fun v ↦ by ring,
      integral_add hadd12 (h0int.const_mul _), integral_add h2int (h1int.const_mul _),
      integral_const_mul, integral_const_mul, hvar, h1mean,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]; ring
  rw [macroEnergy_def, show (fun v : ℝ ↦ (v ^ 2 / 2) * driftingMaxwellian x v t) = fun v : ℝ ↦
    (1 / 2 : ℝ) * (v ^ 2 * driftingMaxwellian x v t) from funext fun v ↦ by ring,
    integral_const_mul, hshift, hexpand]; ring

/-- `driftingMaxwellian` is a global classical solution of 1D Vlasov–Poisson with
$E = 0, \phi = 0, H = 1, \rho_{\mathrm{ion}} = 1$. -/
theorem driftingMaxwellian_isVlasovPoisson1DSol :
    isVlasovPoisson1DSol driftingMaxwellian (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 := by
  have hdt (x v t : ℝ) : HasDerivAt (fun s ↦ driftingMaxwellian x v s)
      ((v - t) * driftingMaxwellian x v t) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ -((v - s) ^ 2 / 2)) (v - t) t :=
      ((((hasDerivAt_id' t).const_sub v).pow 2).div_const 2).fun_neg.congr_deriv (by ring)
    rw [show (fun s ↦ driftingMaxwellian x v s) = fun s ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-((v - s) ^ 2 / 2)) from funext fun s ↦ by
        rw [driftingMaxwellian_def, div_eq_inv_mul, mul_comm]]
    refine (hp.exp.const_mul _).congr_deriv ?_; rw [driftingMaxwellian_def, div_eq_inv_mul]; ring
  have hdx_const (x v t : ℝ) :
      (fun y ↦ driftingMaxwellian y v t) = fun _ ↦ driftingMaxwellian x v t :=
    funext fun y ↦ by simp [driftingMaxwellian_def]
  have hdv (x v t : ℝ) : HasDerivAt (fun w ↦ driftingMaxwellian x w t)
      (-(v - t) * driftingMaxwellian x v t) v := by
    have hp : HasDerivAt (fun w : ℝ ↦ -((w - t) ^ 2 / 2)) (-(v - t)) v :=
      ((((hasDerivAt_id' v).sub_const t).pow 2).div_const 2).fun_neg.congr_deriv (by ring)
    rw [show (fun w ↦ driftingMaxwellian x w t) = fun w ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-((w - t) ^ 2 / 2)) from funext fun w ↦ by
        rw [driftingMaxwellian_def, div_eq_inv_mul, mul_comm]]
    refine (hp.exp.const_mul _).congr_deriv ?_; rw [driftingMaxwellian_def, div_eq_inv_mul]; ring
  rw [isVlasovPoisson1DSol_def]
  refine ⟨fun x v t ↦ (hdt x v t).differentiableAt,
    fun x v t ↦ by rw [hdx_const x v t]; exact differentiableAt_const _,
    fun x v t ↦ (hdv x v t).differentiableAt, fun _ _ ↦ differentiableAt_const _,
    fun _ _ ↦ differentiableAt_const _,
    fun x t ↦ by simpa using integrable_pow_mul_driftingMaxwellian 0 x t,
    fun x v t ↦ by rw [(hdt x v t).deriv, hdx_const x v t, deriv_const, (hdv x v t).deriv]; ring,
    fun _ _ ↦ by simp, fun x t ↦ by simp [macroDensity_driftingMaxwellian]⟩

/-- **Erratum 1 counterexample (`eq:Euler Poisson`, `main_v1.tex:259`).**
For `driftingMaxwellian` with $E = 0, \phi = 0, H = 1, \rho_{\mathrm{ion}} = 1$, all hypotheses of
`eulerPoisson_energy_balance` hold at $(x, t) = (0, 1)$, and the LHS evaluates to $1 \ne 0$,
matching the corrected RHS $\rho u (E + H) = 1$. -/
theorem erratum_eulerPoisson_energy_balance_counterexample :
    isVlasovPoisson1DSol driftingMaxwellian (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 ∧
    (∀ s : ℝ, Integrable (fun v ↦ driftingMaxwellian 0 v s) volume) ∧
    (∀ s : ℝ, Integrable (fun v ↦ v ^ 2 * driftingMaxwellian 0 v s) volume) ∧
    (∀ y : ℝ, Integrable (fun v ↦ driftingMaxwellian y v 1) volume) ∧
    (∀ y : ℝ, Integrable (fun v ↦ v * driftingMaxwellian y v 1) volume) ∧
    (∀ y : ℝ, Integrable (fun v ↦ v ^ 2 * driftingMaxwellian y v 1) volume) ∧
    (∀ y : ℝ, Integrable (fun v ↦ v ^ 3 * driftingMaxwellian y v 1) volume) ∧
    DifferentiableAt ℝ (fun s ↦ hermiteMoment 0 (fun v ↦ driftingMaxwellian 0 v s)) 1 ∧
    DifferentiableAt ℝ (fun s ↦ hermiteMoment 2 (fun v ↦ driftingMaxwellian 0 v s)) 1 ∧
    DifferentiableAt ℝ (fun y ↦ hermiteMoment 1 (fun v ↦ driftingMaxwellian y v 1)) 0 ∧
    DifferentiableAt ℝ (fun y ↦ hermiteMoment 3 (fun v ↦ driftingMaxwellian y v 1)) 0 ∧
    deriv (fun s ↦ macroEnergy (fun v ↦ driftingMaxwellian 0 v s)) 1 +
      deriv (fun y ↦
        (macroEnergy (fun v ↦ driftingMaxwellian y v 1) +
          macroPressure (fun v ↦ driftingMaxwellian y v 1) 1) * 1 +
          macroHeatFlux (fun v ↦ driftingMaxwellian y v 1) 1) 0 = 1 ∧
    (1 : ℝ) ≠ 0 ∧
    macroDensity (fun v ↦ driftingMaxwellian 0 v 1) * 1 * ((0 : ℝ) + 1) = 1 := by
  have h0_t (s : ℝ) : Integrable (fun v ↦ driftingMaxwellian 0 v s) volume := by
    simpa using integrable_pow_mul_driftingMaxwellian 0 0 s
  have h2_t (s : ℝ) := integrable_pow_mul_driftingMaxwellian 2 0 s
  have h0_x (y : ℝ) : Integrable (fun v ↦ driftingMaxwellian y v 1) volume := by
    simpa using integrable_pow_mul_driftingMaxwellian 0 y 1
  have h1_x (y : ℝ) : Integrable (fun v ↦ v * driftingMaxwellian y v 1) volume := by
    simpa using integrable_pow_mul_driftingMaxwellian 1 y 1
  have h2_x (y : ℝ) := integrable_pow_mul_driftingMaxwellian 2 y 1
  have h3_x (y : ℝ) := integrable_pow_mul_driftingMaxwellian 3 y 1
  have hm0_fn : (fun s : ℝ ↦ hermiteMoment 0 (fun v ↦ driftingMaxwellian 0 v s)) =
      fun _ ↦ (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * 1 := funext fun s ↦ by
    rw [hermiteMoment_zero_eq_mass, macroDensity_driftingMaxwellian]
  have hm2_fn : (fun s : ℝ ↦ hermiteMoment 2 (fun v ↦ driftingMaxwellian 0 v s)) =
      fun s ↦ (Real.sqrt (2 * Real.sqrt (2 * Real.pi)))⁻¹ * s ^ 2 := funext fun s ↦ by
    rw [hermiteMoment_two_eq_energy (h0_t s) (h2_t s),
      macroEnergy_driftingMaxwellian, macroDensity_driftingMaxwellian]; ring_nf
  have hm1_const : (fun y : ℝ ↦ hermiteMoment 1 (fun v ↦ driftingMaxwellian y v 1)) =
      fun _ ↦ hermiteMoment 1 (fun v ↦ driftingMaxwellian 0 v 1) :=
    funext fun y ↦ by simp [hermiteMoment_def, driftingMaxwellian_def]
  have hm3_const : (fun y : ℝ ↦ hermiteMoment 3 (fun v ↦ driftingMaxwellian y v 1)) =
      fun _ ↦ hermiteMoment 3 (fun v ↦ driftingMaxwellian 0 v 1) :=
    funext fun y ↦ by simp [hermiteMoment_def, driftingMaxwellian_def]
  have ht0 : DifferentiableAt ℝ (fun s ↦ hermiteMoment 0 (fun v ↦ driftingMaxwellian 0 v s)) 1 :=
    by rw [hm0_fn]; exact differentiableAt_const _
  have ht2 : DifferentiableAt ℝ (fun s ↦ hermiteMoment 2 (fun v ↦ driftingMaxwellian 0 v s)) 1 :=
    by rw [hm2_fn]; exact (differentiableAt_id.pow 2).const_mul _
  have hx1 : DifferentiableAt ℝ (fun y ↦ hermiteMoment 1 (fun v ↦ driftingMaxwellian y v 1)) 0 :=
    by rw [hm1_const]; exact differentiableAt_const _
  have hx3 : DifferentiableAt ℝ (fun y ↦ hermiteMoment 3 (fun v ↦ driftingMaxwellian y v 1)) 0 :=
    by rw [hm3_const]; exact differentiableAt_const _
  have hm0_eqn : deriv (fun s ↦ hermiteMoment 0 (fun v ↦ driftingMaxwellian 0 v s)) 1 +
      deriv (fun y ↦ hermiteMoment 1 (fun v ↦ driftingMaxwellian y v 1)) 0 = 0 := by
    rw [hm0_fn, hm1_const, deriv_const, deriv_const, add_zero]
  have hm2_eqn : deriv (fun s ↦ hermiteMoment 2 (fun v ↦ driftingMaxwellian 0 v s)) 1 +
      Real.sqrt 2 * deriv (fun y ↦ hermiteMoment 1 (fun v ↦ driftingMaxwellian y v 1)) 0 +
      Real.sqrt 3 * deriv (fun y ↦ hermiteMoment 3 (fun v ↦ driftingMaxwellian y v 1)) 0 =
      Real.sqrt 2 * ((0 : ℝ) + 1) * hermiteMoment 1 (fun v ↦ driftingMaxwellian 0 v 1) := by
    have hd2 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (2 * Real.sqrt (2 * Real.pi)))⁻¹ * s ^ 2)
        ((Real.sqrt (2 * Real.sqrt (2 * Real.pi)))⁻¹ * 2) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).const_mul _
    rw [hm2_fn, hm1_const, hm3_const, hd2.deriv, deriv_const, deriv_const,
      hermiteMoment_one_eq_momentum, macroMomentum_driftingMaxwellian,
      Real.sqrt_mul (by positivity)]
    field_simp [(by positivity : Real.sqrt (Real.sqrt (2 * Real.pi)) ≠ 0),
      (by positivity : Real.sqrt 2 ≠ 0)]
    linarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have henergy := eulerPoisson_energy_balance
    (E := fun _ _ ↦ 0) (H := fun _ _ ↦ 1) (u := fun _ s ↦ s) hm0_eqn hm2_eqn
    (fun y ↦ by rw [macroMomentum_driftingMaxwellian, macroDensity_driftingMaxwellian]; simp)
    h0_t h2_t h0_x h1_x h2_x h3_x ht0 ht2 hx1 hx3
  rw [macroDensity_driftingMaxwellian] at henergy
  exact ⟨driftingMaxwellian_isVlasovPoisson1DSol, h0_t, h2_t, h0_x, h1_x, h2_x, h3_x, ht0, ht2,
    hx1, hx3, by simpa using henergy, one_ne_zero,
      by rw [macroDensity_driftingMaxwellian]; norm_num⟩

/-- **Erratum 2 counterexample (Part 1, `main_v1.tex:314`).**
The product $\widetilde{\mathrm{He}}_0(v)^2 w(v) = (2\pi)^{-1/2} e^{v^2/2}$ is not integrable on
$\mathbb{R}$ because $w(v) = e^{v^2/2} \ge 1$. -/
theorem not_integrable_normProbHermite_zero_mul_invGaussianWeight :
    ¬ Integrable (fun v : ℝ ↦ normProbHermite 0 v * normProbHermite 0 v * invGaussianWeight v)
      volume := by
  intro hint
  have hnot : ¬ Integrable invGaussianWeight volume := by
    have hiff := integrable_exp_neg_mul_sq_iff (b := -(1 / 2 : ℝ))
    rw [show (fun v : ℝ ↦ Real.exp (-(-(1 / 2 : ℝ)) * v ^ 2)) = invGaussianWeight from
      funext fun v ↦ by rw [invGaussianWeight_def]; congr 1; ring] at hiff
    exact (by norm_num : ¬ (0 < -(1 / 2 : ℝ))) ∘ hiff.mp
  have hrew : (fun v : ℝ ↦ Real.sqrt (hermiteNormConst 0) ^ 2 *
      (normProbHermite 0 v * normProbHermite 0 v * invGaussianWeight v)) = invGaussianWeight := by
    ext v; rw [normProbHermite_def, probHermite_zero]
    field_simp [(Real.sqrt_pos.mpr (hermiteNormConst_pos 0)).ne']
  apply hnot; have hint' := hint.const_mul (Real.sqrt (hermiteNormConst 0) ^ 2); rwa [hrew] at hint'

/-- **Discrepancy 2 counterexample (Part 2, `main_v1.tex:314`).**
As a Lebesgue integral of a nonnegative function, the divergent integral evaluates to $\top \ne 1$
(avoiding Bochner totalization). -/
theorem lintegral_normProbHermite_zero_mul_invGaussianWeight_eq_top :
    (∫⁻ v : ℝ, ENNReal.ofReal
      (normProbHermite 0 v * normProbHermite 0 v * invGaussianWeight v)) = ⊤ ∧
      (⊤ : ENNReal) ≠ 1 := by
  let c : ℝ := (hermiteNormConst 0)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (hermiteNormConst_pos 0)
  have hconst_top : (∫⁻ _ : ℝ, ENNReal.ofReal c) = ⊤ := by
    rw [lintegral_const, Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
  refine ⟨top_unique (hconst_top ▸ lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal ?_),
    ENNReal.top_ne_one⟩
  rw [normProbHermite_def, probHermite_zero, invGaussianWeight_def]
  calc c ≤ c * Real.exp (v ^ 2 / 2) :=
    le_mul_of_one_le_right hc_pos.le (Real.one_le_exp (by positivity))
    _ = 1 / Real.sqrt (hermiteNormConst 0) * (1 / Real.sqrt (hermiteNormConst 0)) *
          Real.exp (v ^ 2 / 2) := by
        dsimp [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (hermiteNormConst_pos 0).le,
          one_div]

/-- Tridiagonal top-left submatrix $A_{k:k+n-1} \in \mathbb{R}^{n \times n}$ (`main_v1.tex:413`)
with zero diagonal and off-diagonal entries $\sqrt{k + i}$. -/
noncomputable def convectionSubmatrix (k n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.tridiagonalMatrix
    (fun i ↦ Real.sqrt ((k : ℝ) + i)) (fun _ ↦ 0) (fun i ↦ Real.sqrt ((k : ℝ) + i)) n

theorem convectionSubmatrix_def (k n : ℕ) :
    convectionSubmatrix k n =
      Matrix.tridiagonalMatrix
        (fun i ↦ Real.sqrt ((k : ℝ) + i)) (fun _ ↦ 0) (fun i ↦ Real.sqrt ((k : ℝ) + i)) n := by
  unfold convectionSubmatrix; rfl

/-- Exact top-left minor determinant recurrence (`main_v1.tex:413` corrected):
$\det(A_{k:k+n+1}) = -k\,\det(A_{k+2:k+n+1})$. -/
theorem det_convectionSubmatrix_add_two (k n : ℕ) :
    (convectionSubmatrix k (n + 2)).det = -(k : ℝ) * (convectionSubmatrix (k + 2) n).det := by
  let T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := convectionSubmatrix k (n + 2)
  let j1 : Fin (n + 2) := ⟨1, by omega⟩
  have h0_val : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
  have hT_row0 : T.det =
      (-1 : ℝ) ^ (j1 : ℕ) * T 0 j1 * (T.submatrix Fin.succ j1.succAbove).det := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_eq_single j1 (fun j _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j1) h)
    have hj_ne : (j : ℕ) ≠ 1 := fun h ↦ hne (Fin.ext (by omega))
    have hT0j : T 0 j = 0 := by
      dsimp only [T]; rw [convectionSubmatrix_def, Matrix.tridiagonalMatrix_apply, h0_val]
      split_ifs with h0 h1 <;> first | rfl | exact absurd h1.symm hj_ne | (exfalso; omega)
    simp [hT0j]
  have hT01 : T 0 j1 = Real.sqrt (k : ℝ) := by
    dsimp only [T]; rw [convectionSubmatrix_def, Matrix.tridiagonalMatrix_apply]
    simp [show (j1 : ℕ) = 1 from rfl]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := T.submatrix Fin.succ j1.succAbove
  have hj1_succ0 : j1.succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt j1 0 (by change (0 : ℕ) < 1; omega)
  have hM_col0 : Mᵀ.det =
      (-1 : ℝ) ^ (0 : ℕ) * M 0 0 * (Mᵀ.submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_eq_single 0 (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)
    have hi_ne : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext (by simp [h]))
    have hi_s : ((i.succ : Fin (n + 2)) : ℕ) = (i : ℕ) + 1 := rfl
    have hMi0 : M i 0 = 0 := by
      dsimp only [M, T]; rw [Matrix.submatrix_apply, hj1_succ0, convectionSubmatrix_def,
        Matrix.tridiagonalMatrix_apply, hi_s, h0_val]
      split_ifs <;> first | rfl | (exfalso; omega)
    simp [Matrix.transpose_apply, hMi0]
  have hM00 : M 0 0 = Real.sqrt (k : ℝ) := by
    dsimp only [M, T]; rw [Matrix.submatrix_apply, hj1_succ0, convectionSubmatrix_def,
      Matrix.tridiagonalMatrix_apply]; simp
  have hsub_eq : (Mᵀ.submatrix Fin.succ (0 : Fin (n + 1)).succAbove) =
      (convectionSubmatrix (k + 2) n)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.transpose_apply]
    dsimp only [M, T]; rw [Matrix.submatrix_apply, Fin.succAbove_of_le_castSucc j1 i.succ
      (by change 1 ≤ (i : ℕ) + 1; omega), convectionSubmatrix_def, convectionSubmatrix_def,
      Matrix.tridiagonalMatrix_apply, Matrix.tridiagonalMatrix_apply]
    have h1 : ∀ a b : ℕ, (a + 2 = b + 2 ↔ a = b) := fun a b ↦ by omega
    simp only [show ((j.succ.succ : Fin (n + 2)) : ℕ) = (j : ℕ) + 2 from rfl,
      show ((i.succ.succ : Fin (n + 2)) : ℕ) = (i : ℕ) + 2 from rfl, h1]
    split_ifs <;> first | rfl | (congr 1; push_cast; ring)
  have hM_det : M.det = Real.sqrt (k : ℝ) * (convectionSubmatrix (k + 2) n).det := by
    rw [← Matrix.det_transpose M, hM_col0, hM00, hsub_eq, Matrix.det_transpose]; norm_num
  change T.det = -(k : ℝ) * (convectionSubmatrix (k + 2) n).det
  rw [hT_row0, show (j1 : ℕ) = 1 from rfl, hT01, hM_det, ← mul_assoc, mul_assoc ((-1 : ℝ) ^ 1),
    Real.mul_self_sqrt (Nat.cast_nonneg k)]; ring

/-- **Erratum 3 counterexample (Section 2 footnote, `main_v1.tex:413`).**
For $N = 3$ and $k = 1$, $\det(A_3) = 3$, whereas the sign-omitted recurrence yields
$1 \cdot \det(A_{3:3}) = 1 \cdot (-3) = -3 \ne 3$. -/
theorem erratum_footnote_minor_sign_counterexample :
    Matrix.det (convectionMatrix 3) = 3 ∧
      Matrix.det (convectionMatrix 3) ≠ (1 : ℝ) * Matrix.det (convectionSubmatrix 3 2) := by
  have hA3 : Matrix.det (convectionMatrix 3) = 3 := by
    rw [det_convectionMatrix_add_two 1, det_convectionMatrix_one]; norm_num
  have hsub32 : Matrix.det (convectionSubmatrix 3 2) = -3 := by
    rw [det_convectionSubmatrix_add_two 3 0, convectionSubmatrix_def,
      Matrix.det_tridiagonalMatrix_zero]
    norm_num
  exact ⟨hA3, by rw [hA3, hsub32]; norm_num⟩

private lemma ofReal_two_pi_pow_quarter :
    (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) = (((2 * Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- **Erratum 4 counterexample (Section 3.2 closed-loop Hermite index typo, `main_v1.tex:681`).**
At $N = 0$ and $\omega = 1$, $\widehat{\mathcal{H}}_0(1) = (2\pi)^{1/4} e^{-1/2} > 0$ is real
while $\widehat{\mathcal{H}}_1(1) = -i(2\pi)^{1/4} e^{-1/2}$ is purely imaginary and non-zero. -/
theorem erratum_closed_loop_hermite_index_ne :
    (∫ v : ℝ, (hermiteBasisFn 0 v : ℂ) * Complex.exp (-Complex.I * v)) ≠
      (∫ v : ℝ, (hermiteBasisFn 1 v : ℂ) * Complex.exp (-Complex.I * v)) := by
  obtain ⟨h0, h1, _⟩ := spaceFourier_hermiteBasisFn_nonvacuity 1
  simp only [spaceFourier_def, Complex.ofReal_one, mul_one] at h0 h1
  rw [h0, h1]; intro heq
  have hpi : (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp (-((1 : ℝ) ^ 2 / 2 : ℝ)) ≠ 0 :=
    mul_ne_zero (by rw [ofReal_two_pi_pow_quarter, Complex.ofReal_ne_zero]; positivity)
      (Complex.exp_ne_zero _)
  have hmul : ((2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp (-((1 : ℝ) ^ 2 / 2 : ℝ))) *
      (1 + Complex.I) = 0 := by linear_combination heq
  have hre := congrArg Complex.re ((mul_eq_zero.mp hmul).resolve_left hpi); simp at hre

private lemma integrableOn_pow_mul_exp_neg_half_sq_add (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(t ^ 2 / 2 + t))) (Set.Ioi 0) volume := by
  refine (integrable_pow_mul_exp_neg_half_sq n).integrableOn.mono'
    (by fun_prop : Continuous fun t : ℝ ↦
      t ^ n * Real.exp (-(t ^ 2 / 2 + t))).aestronglyMeasurable.restrict
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt ht) n) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_of_lt ht]))
    (pow_nonneg (le_of_lt ht) n)

private lemma integral_Ioi_pow_mul_exp_pos (n : ℕ) :
    0 < ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(t ^ 2 / 2 + t)) := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun t : ℝ ↦ t ^ n * Real.exp (-(t ^ 2 / 2 + t))) ∩ Set.Ioi 0 :=
      fun t ht ↦ ⟨ne_of_gt (mul_pos (pow_pos ht n) (Real.exp_pos _)), ht⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsub)
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (pow_nonneg (le_of_lt ht) n) (Real.exp_pos _).le
  · exact integrableOn_pow_mul_exp_neg_half_sq_add n

private lemma timeLaplace_hermite_val (n : ℕ) :
    timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) ((1 : ℝ) * t)) 1 =
      (-Complex.I) ^ n * (((2 * Real.pi) ^ ((1 : ℝ) / 4) / Real.sqrt (n.factorial : ℝ) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(t ^ 2 / 2 + t)) : ℝ) : ℂ) := by
  let c : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 4) / Real.sqrt (n.factorial : ℝ)
  have hrew : (fun t : ℝ ↦ spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) ((1 : ℝ) * t) *
        Complex.exp (-(1 : ℂ) * t)) = fun t : ℝ ↦
      (-Complex.I) ^ n * (c : ℂ) * ((t ^ n * Real.exp (-(t ^ 2 / 2 + t)) : ℝ) : ℂ) := by
    ext t; rw [spaceFourier_hermiteBasisFn_eq, ofReal_two_pi_pow_quarter]
    calc (((2 * Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          ((-Complex.I * ((1 * t : ℝ) : ℂ)) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) *
          Complex.exp (-((1 * t) ^ 2 / 2 : ℝ)) * Complex.exp (-(1 : ℂ) * (t : ℂ))
        = (-Complex.I) ^ n * (c : ℂ) * ((t : ℂ) ^ n *
            (Complex.exp (-((1 * t) ^ 2 / 2 : ℝ)) * Complex.exp (-(1 : ℂ) * (t : ℂ)))) := by
          dsimp only [c]; rw [one_mul, mul_pow]; push_cast; ring
      _ = (-Complex.I) ^ n * (c : ℂ) * ((t ^ n * Real.exp (-(t ^ 2 / 2 + t)) : ℝ) : ℂ) := by
          rw [← Complex.exp_add]; push_cast
          rw [show -((1 * (t : ℂ)) ^ 2 / 2) + -(1 : ℂ) * (t : ℂ) =
            -((t : ℂ) ^ 2 / 2 + (t : ℂ)) by ring]
  have hcomm := Complex.ofRealCLM.integral_comp_comm (integrableOn_pow_mul_exp_neg_half_sq_add n)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [timeLaplace_def, hrew, integral_const_mul, hcomm, mul_assoc, ← Complex.ofReal_mul]

/-- **Erratum 4 Laplace counterexample (`main_v1.tex:681`).**
At $N = 0$, $\xi = 1$, and $s = 1$, $\mathcal{L}[t \mapsto \widehat{\mathcal{H}}_0(t)](1)$ is
strictly positive real while $\mathcal{L}[t \mapsto \widehat{\mathcal{H}}_1(t)](1)$ is purely
imaginary, so
$\mathcal{L}[\widehat{\mathcal{H}}_0](1) \ne \mathcal{L}[\widehat{\mathcal{H}}_1](1)$. -/
theorem erratum_closed_loop_laplace_hermite_index_ne :
    timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn 0 v : ℂ)) ((1 : ℝ) * t)) 1 ≠
      timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn 1 v : ℂ)) ((1 : ℝ) * t)) 1 := by
  intro heq; rw [timeLaplace_hermite_val 0, timeLaplace_hermite_val 1] at heq
  have hre := congrArg Complex.re heq
  simp only [pow_zero, one_mul, Complex.ofReal_re, pow_one, neg_mul, Complex.neg_re,
    Complex.I_mul_re, Complex.ofReal_im, neg_zero] at hre
  have hpos := mul_pos (by positivity : 0 < (2 * Real.pi) ^ ((1 : ℝ) / 4) /
    Real.sqrt ((0 : ℕ).factorial : ℝ)) (integral_Ioi_pow_mul_exp_pos 0)
  simp only [pow_zero, one_mul] at hpos; linarith

private noncomputable def laplaceHermiteWitness (Z : ℂ) (x t : ℝ) : ℝ :=
  let r0 : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ)) / 2
  ((Z.re / r0) * hermiteBasisFn 0 x - (Z.im / r0) * hermiteBasisFn 1 x) * Real.exp (-t)

private lemma timeLaplace_spaceFourier_laplaceHermiteWitness (Z : ℂ) :
    timeLaplace
      (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (laplaceHermiteWitness Z x t : ℂ)) 1) 1 = Z := by
  let r0 : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ)) / 2
  have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp only [r0]; positivity)
  have hint_fn (k : ℕ) : Integrable
      (fun x : ℝ ↦ (hermiteBasisFn k x : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * x))
      volume := (integrable_hermiteBasisFn_complex k).norm.mono'
    (((Complex.continuous_ofReal.comp (differentiable_hermiteBasisFn k).continuous).mul
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (1 : ℝ) * x))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, Complex.norm_exp]; simp)
  have hH0 : spaceFourier (fun x ↦ (hermiteBasisFn 0 x : ℂ)) 1 = (2 * r0 : ℂ) := by
    rw [spaceFourier_hermiteBasisFn_eq, ofReal_two_pi_pow_quarter]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      div_one, mul_one, one_pow, r0]; push_cast; ring
  have hH1 : spaceFourier (fun x ↦ (hermiteBasisFn 1 x : ℂ)) 1 = -Complex.I * (2 * r0 : ℂ) := by
    rw [spaceFourier_hermiteBasisFn_eq, ofReal_two_pi_pow_quarter]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      div_one, one_pow, r0]; push_cast; ring
  have hsf (t : ℝ) : spaceFourierOn Set.univ
      (fun x ↦ (laplaceHermiteWitness Z x t : ℂ)) 1 = (2 * Z) * (Real.exp (-t) : ℂ) := by
    rw [spaceFourierOn_univ, spaceFourier_def]
    have hrew : (fun x : ℝ ↦ (laplaceHermiteWitness Z x t : ℂ) *
        Complex.exp (-Complex.I * (1 : ℝ) * x)) = fun x : ℝ ↦
        ((Z.re / r0 * Real.exp (-t) : ℝ) : ℂ) *
          ((hermiteBasisFn 0 x : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * x)) +
        ((-(Z.im / r0) * Real.exp (-t) : ℝ) : ℂ) *
          ((hermiteBasisFn 1 x : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * x)) :=
      funext fun x ↦ by simp only [laplaceHermiteWitness, r0]; push_cast; ring
    rw [hrew, integral_add ((hint_fn 0).const_mul _) ((hint_fn 1).const_mul _),
      integral_const_mul, integral_const_mul, ← spaceFourier_def, ← spaceFourier_def, hH0, hH1]
    conv_rhs => rw [← Complex.re_add_im Z]
    push_cast; field_simp [hr0_ne]
  simp_rw [hsf, timeLaplace_def]
  have hrew : (fun t : ℝ ↦ (2 * Z) * (Real.exp (-t) : ℂ) * Complex.exp (-(1 : ℂ) * t)) =
      fun t : ℝ ↦ (2 * Z) * ((Real.exp ((-2 : ℝ) * t) : ℝ) : ℂ) := funext fun t ↦ by
    rw [show -(1 : ℂ) * (t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hrew, integral_const_mul, hcomm, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0,
    mul_zero, Real.exp_zero]; norm_num; ring

/-- **Erratum 4 closed-loop counterexample (`main_v1.tex:681`).**
At $N = 1$, $\xi = 1$, $s = 1$, $I = \mathbb{R}$, standard Gaussian equilibrium $\mu$, and
$\bar{m}_n = m_n(\mu)$ (so $\mu_0 = \mu$), there exist $\delta\rho, \delta\rho_F, H_{\mathrm{mom}},
m_N$ satisfying all hypotheses of `vp_perturb_with_moment_control` with non-vanishing
$\mathcal{L}[\widehat{U}](1)$, $1 + \mathcal{L}[\widehat{U}](1)$, and
$\mathcal{L}[\widehat{m_N}](1)$ such that the corrected closed-loop formula with
$\mathcal{L}[\widehat{\mathcal{H}}_2](1)$ holds while the printed `main_v1.tex:681` formula
with $\mathcal{L}[\widehat{\mathcal{H}}_1](1)$ fails. -/
theorem erratum_closed_loop_perturb_formula_counterexample :
    ∃ (μ : ℝ → ℝ) (mbar : ℕ → ℝ) (δρ δρF Hmom mN : ℝ → ℝ → ℝ),
      μ = (fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) ∧
      mbar = (fun n ↦ hermiteMoment n μ) ∧
      timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1 ≠ 0 ∧
      timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (mN x t : ℂ)) 1) 1 ≠ 0 ∧
      (timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρ x t : ℂ)) 1) 1 =
        timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρF x t : ℂ)) 1) 1 -
          (Complex.I * (1 : ℝ) *
              timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (Hmom x t : ℂ)) 1) 1 +
            timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρF x t : ℂ)) 1) 1) /
            (1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1) *
            timeLaplace (fun t ↦ hatUKernel μ 1 t) 1) ∧
      (Complex.I * (1 : ℝ) *
          timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (Hmom x t : ℂ)) 1) 1 =
        -timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρF x t : ℂ)) 1) 1 +
          (Complex.I * (1 : ℝ) * Real.sqrt ((1 : ℕ) + 1) /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1) *
            timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (mN x t : ℂ)) 1) 1 *
            timeLaplace (fun t ↦ spaceFourier
              (fun v ↦ (hermiteBasisFn (1 + 1) v : ℂ)) ((1 : ℝ) * t)) 1) ∧
      (timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρ x t : ℂ)) 1) 1 =
        timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρF x t : ℂ)) 1) 1 -
          (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 /
            (1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1)) *
            (Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourier
                (fun v ↦ (hermiteBasisFn (1 + 1) v : ℂ)) ((1 : ℝ) * t)) 1 /
              timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1) *
            Real.sqrt ((1 : ℕ) + 1) *
            timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (mN x t : ℂ)) 1) 1) ∧
      (timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρ x t : ℂ)) 1) 1 ≠
        timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (δρF x t : ℂ)) 1) 1 -
          (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 /
            (1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1)) *
            (Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourier
                (fun v ↦ (hermiteBasisFn 1 v : ℂ)) ((1 : ℝ) * t)) 1 /
              timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1) *
            Real.sqrt ((1 : ℕ) + 1) *
            timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (mN x t : ℂ)) 1) 1) := by
  let μ : ℝ → ℝ := fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)
  let mbar : ℕ → ℝ := fun n ↦ hermiteMoment n μ
  let c0 : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
  have hμ_gauss : μ = gaussianPDFReal 0 1 := funext fun v ↦ by
    dsimp only [μ]; rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, show -v ^ 2 / 2 = -(v ^ 2 / 2) by ring]; ring
  have htrunc_eq : truncatedEquilibrium 1 mbar = μ := funext fun v ↦ by
    rw [truncatedEquilibrium_def, Finset.sum_range_one]
    simp only [mbar, hμ_gauss, hermiteMoment_gaussianPDFReal_zero_one, ↓reduceIte]
    rw [hermiteBasisFn_def, normProbHermite_def, probHermite_zero, hermiteNormConst_def,
      gaussianPDFReal_def]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, one_div, NNReal.coe_one, mul_one,
      sub_zero]
    rw [← mul_assoc, ← mul_inv]; change (c0 * c0)⁻¹ * _ = _
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg (2 * Real.pi)),
      show -v ^ 2 / 2 = -(v ^ 2 / 2) by ring]
  let U₀ : ℂ := timeLaplace (fun t ↦ hatUKernel μ 1 t) 1
  have hU_re : 0 < U₀.re := timeLaplace_hatUKernel_gaussian_pos
  have hU_ne : U₀ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hU_re; exact lt_irrefl 0 hU_re
  have h1U_ne : 1 + U₀ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  let H₁ : ℂ :=
    timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn 1 v : ℂ)) ((1 : ℝ) * t)) 1
  let H₂ : ℂ :=
    timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn 2 v : ℂ)) ((1 : ℝ) * t)) 1
  let F (g : ℝ → ℝ → ℝ) : ℂ :=
    timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (g x t : ℂ)) 1) 1
  let δρF := laplaceHermiteWitness 1; let mN := laplaceHermiteWitness 1
  let Hmom := laplaceHermiteWitness ((-1 + (Complex.I * Real.sqrt 2 / U₀) * H₂) / Complex.I)
  let δρ := laplaceHermiteWitness (1 - (U₀ / (1 + U₀)) * (Complex.I * H₂ / U₀) * Real.sqrt 2)
  have hmom_ctrl : Complex.I * (1 : ℝ) * F Hmom = -F δρF +
      (Complex.I * (1 : ℝ) * Real.sqrt ((1 : ℕ) + 1) /
        timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1) * F mN * H₂ := by
    simp only [F, δρF, mN, Hmom, timeLaplace_spaceFourier_laplaceHermiteWitness, htrunc_eq]
    change Complex.I * 1 * ((-1 + (Complex.I * ↑(Real.sqrt 2) / U₀) * H₂) / Complex.I) =
      -1 + (Complex.I * 1 * ↑(Real.sqrt ((1 : ℕ) + 1)) / U₀) * 1 * H₂
    norm_num; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hvp : F δρ = F δρF - (Complex.I * (1 : ℝ) * F Hmom + F δρF) / (1 + U₀) * U₀ := by
    simp only [F, δρ, δρF, Hmom, timeLaplace_spaceFourier_laplaceHermiteWitness]
    change 1 - (U₀ / (1 + U₀)) * (Complex.I * H₂ / U₀) * ↑(Real.sqrt 2) =
      1 - (Complex.I * 1 * ((-1 + (Complex.I * ↑(Real.sqrt 2) / U₀) * H₂) / Complex.I) + 1) /
        (1 + U₀) * U₀
    field_simp [Complex.I_ne_zero, hU_ne, h1U_ne]; ring
  have hcorr := vp_perturb_with_moment_control (N := 1) (I := Set.univ) (ξ := 1) (s := 1)
    (δρ := δρ) (δρF := δρF) (Hmom := Hmom) (mN := mN) (μ := μ) (mbar := mbar) hvp hmom_ctrl
  refine ⟨μ, mbar, δρ, δρF, Hmom, mN, rfl, rfl, hU_ne, h1U_ne, by rw [htrunc_eq]; exact hU_ne,
    by simp only [mN, timeLaplace_spaceFourier_laplaceHermiteWitness]; exact one_ne_zero,
    hvp, hmom_ctrl, hcorr, fun hbad ↦ ?_⟩
  rw [hcorr] at hbad
  simp only [δρF, mN, timeLaplace_spaceFourier_laplaceHermiteWitness, htrunc_eq] at hbad
  have hbad' : (U₀ / (1 + U₀)) * (Complex.I * 1 * H₂ / U₀) * Real.sqrt 2 * 1 =
      (U₀ / (1 + U₀)) * (Complex.I * 1 * H₁ / U₀) * Real.sqrt 2 * 1 := by
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Complex.ofReal_one] at hbad
    linear_combination -hbad
  field_simp [hU_ne, h1U_ne] at hbad'
  have hre := congrArg Complex.re hbad'; dsimp only [H₁, H₂] at hre
  rw [timeLaplace_hermite_val 1, timeLaplace_hermite_val 2] at hre
  simp only [pow_one, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
    even_two, Even.neg_pow, Complex.I_sq, one_mul, Complex.ofReal_re] at hre
  linarith [mul_pos (by positivity : 0 < (2 * Real.pi) ^ ((1 : ℝ) / 4) /
    Real.sqrt ((2 : ℕ).factorial : ℝ)) (integral_Ioi_pow_mul_exp_pos 2)]

end Papers.arxiv_2508_18412
