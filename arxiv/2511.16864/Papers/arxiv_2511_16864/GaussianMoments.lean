module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton Barnes, Alex Dytso, "Functional
   uniqueness and stability of Gaussian priors in optimal L1 estimation", arXiv:2511.16864 (v2),
   https://arxiv.org/abs/2511.16864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16864.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Scaled Hermite Regularity and Gaussian Absolute Moments

This module establishes regularity and positivity properties of the scaled Hermite parameters and
functions (`hermiteVar`, `hermiteStd`, `hermiteNormConst`, `scaledHermite`), together with the
Gamma evaluation of Gaussian absolute moments $I_m$ (Eq. (30)) and the uniform
$\mathcal{O}(n^{1/4})$ Gamma ratio bound (Eq. (33)) from Barnes and Dytso,
*Functional uniqueness and stability of Gaussian priors in optimal $L^1$ estimation*
(`arXiv:2511.16864v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_16864.hermiteVar_pos`, `Papers.arxiv_2511_16864.hermiteStd_pos`,
  `Papers.arxiv_2511_16864.sq_hermiteStd`, `Papers.arxiv_2511_16864.hermiteNormConst_pos`,
  `Papers.arxiv_2511_16864.iteratedDeriv_exp_neg_sq_div_hermiteVar`,
  `Papers.arxiv_2511_16864.hermiteNormConst_eq`,
  `Papers.arxiv_2511_16864.scaledHermite_eq_hermiteFunction`,
  `Papers.arxiv_2511_16864.scaledHermite_zero`,
  `Papers.arxiv_2511_16864.continuous_scaledHermite`,
  `Papers.arxiv_2511_16864.integrable_scaledHermite`:
  parameter positivity, Hermite polynomial identity, continuity, and integrability of $H_n$.
* `Papers.arxiv_2511_16864.gaussianAbsMoment`,
  `Papers.arxiv_2511_16864.gaussianAbsMoment_eq_rpow_mul_Gamma`,
  `Papers.arxiv_2511_16864.exists_const_two_rpow_div_sqrt_factorial_mul_Gamma_le`:
  Gaussian absolute moments $I_m(\beta) = \beta^{-(m+1)/2} \Gamma((m+1)/2)$ and the uniform
  $\mathcal{O}(n^{1/4})$ Gamma/factorial ratio bound.

## Source correspondence

* Section 2.3 (Scaled Hermite Functions, Eqs. (14)–(15)) and Section 2.4
  (`\label{prop:Hermite_output}`, Eqs. (30) & (33)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_16864

/-! ### 1. Scaled Hermite Parameters and Regularity (Section 2.3) -/

/-- For `a ∈ (0, 1)`, `0 < hermiteVar a`. -/
theorem hermiteVar_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < hermiteVar a := by
  rw [hermiteVar_apply]
  exact div_pos ha0 (sub_pos.mpr ha1)

/-- For `a ∈ (0, 1)`, `hermiteVar a ≠ 0`. -/
theorem hermiteVar_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : hermiteVar a ≠ 0 :=
  (hermiteVar_pos ha0 ha1).ne'

/-- For `a ∈ (0, 1)`, `0 < hermiteStd a`. -/
theorem hermiteStd_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < hermiteStd a := by
  rw [hermiteStd_apply]
  exact Real.sqrt_pos.mpr (hermiteVar_pos ha0 ha1)

/-- For `a ∈ (0, 1)`, `hermiteStd a ≠ 0`. -/
theorem hermiteStd_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : hermiteStd a ≠ 0 :=
  (hermiteStd_pos ha0 ha1).ne'

/-- For `a ∈ (0, 1)`, `(hermiteStd a) ^ 2 = hermiteVar a`. -/
theorem sq_hermiteStd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    hermiteStd a ^ 2 = hermiteVar a := by
  rw [hermiteStd_apply]
  exact Real.sq_sqrt (hermiteVar_pos ha0 ha1).le

/-- For `a ∈ (0, 1)` and any `n : ℕ`, `0 < hermiteNormConst a n`. -/
theorem hermiteNormConst_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    0 < hermiteNormConst a n := by
  rw [hermiteNormConst_apply]
  have hpi : 0 < Real.pi ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  have h2 : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  have hfac : 0 < Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)
  have hstd : 0 < (hermiteStd a) ^ ((n : ℝ) - 1 / 2) :=
    Real.rpow_pos_of_pos (hermiteStd_pos ha0 ha1) _
  positivity

/-- For `a ∈ (0, 1)` and any `n : ℕ`, `hermiteNormConst a n ≠ 0`. -/
theorem hermiteNormConst_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    hermiteNormConst a n ≠ 0 :=
  (hermiteNormConst_pos ha0 ha1 n).ne'

/-- Explicit evaluation of `iteratedDeriv n (fun u ↦ exp(-(u² / σ²))) x` in terms of
`Polynomial.hermite n` for `a ∈ (0, 1)`. -/
theorem iteratedDeriv_exp_neg_sq_div_hermiteVar {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / hermiteVar a))) x =
      (-1 : ℝ) ^ n * (Real.sqrt 2 / hermiteStd a) ^ n *
        Polynomial.aeval (x * Real.sqrt 2 / hermiteStd a) (Polynomial.hermite n) *
        Real.exp (-(x ^ 2 / hermiteVar a)) := by
  let c : ℝ := Real.sqrt 2 / hermiteStd a
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
  have hstd_sq : hermiteStd a ^ 2 = hermiteVar a := sq_hermiteStd ha0 ha1
  have hvar_ne : hermiteVar a ≠ 0 := hermiteVar_ne_zero ha0 ha1
  have hsq : ∀ u : ℝ, (c * u) ^ 2 / 2 = u ^ 2 / hermiteVar a := fun u ↦ by
    dsimp [c]
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hstd_sq]
    field_simp
  have hfun : (fun u : ℝ ↦ Real.exp (-(u ^ 2 / hermiteVar a))) = fun u : ℝ ↦ g (c * u) := by
    ext u; dsimp [g]; rw [hsq u]
  have hg_smooth : ContDiff ℝ n g := by dsimp [g]; fun_prop
  rw [hfun, congrFun (iteratedDeriv_comp_const_mul hg_smooth c) x,
    iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian n (c * x), hsq x]
  have hcx : c * x = x * Real.sqrt 2 / hermiteStd a := by dsimp [c]; ring
  rw [hcx]
  dsimp only [c]
  ring

/-- Factorization of `hermiteNormConst a n` into `(√2 / σ)^n * √(n! √π) * √σ`. -/
theorem hermiteNormConst_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    hermiteNormConst a n =
      (Real.sqrt 2 / hermiteStd a) ^ n *
        Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) *
        Real.sqrt (hermiteStd a) := by
  have hstd_pos : 0 < hermiteStd a := hermiteStd_pos ha0 ha1
  have hpi : Real.pi ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt Real.pi) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt 2) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hstd_pow : (hermiteStd a) ^ ((n : ℝ) - 1 / 2) =
      (hermiteStd a) ^ n / Real.sqrt (hermiteStd a) := by
    rw [Real.rpow_sub hstd_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hfac_pi : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (n.factorial : ℝ) =
      Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg n.factorial)]
  rw [hermiteNormConst_apply, hpi, h2, hstd_pow, div_pow]
  have h1 : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2 ^ n * Real.sqrt (n.factorial : ℝ) =
      Real.sqrt 2 ^ n * (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (n.factorial : ℝ)) := by ring
  rw [h1, hfac_pi]
  have hstd_ne : (hermiteStd a) ^ n ≠ 0 := pow_ne_zero n hstd_pos.ne'
  have hsqrt_ne : Real.sqrt (hermiteStd a) ≠ 0 := (Real.sqrt_pos.mpr hstd_pos).ne'
  field_simp

/-- Exact bridge between `scaledHermite a n` and `TauCeti.hermiteFunction n`: for `a ∈ (0, 1)`,
`scaledHermite a n x = (-1)^n / √σ * TauCeti.hermiteFunction n (x / σ)`. -/
theorem scaledHermite_eq_hermiteFunction {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (x : ℝ) :
    scaledHermite a n x =
      (-1 : ℝ) ^ n / Real.sqrt (hermiteStd a) *
        TauCeti.hermiteFunction n (x / hermiteStd a) := by
  have hstd_pos : 0 < hermiteStd a := hermiteStd_pos ha0 ha1
  have hstd_sq : hermiteStd a ^ 2 = hermiteVar a := sq_hermiteStd ha0 ha1
  have hvar_ne : hermiteVar a ≠ 0 := hermiteVar_ne_zero ha0 ha1
  rw [scaledHermite_apply, iteratedDeriv_exp_neg_sq_div_hermiteVar ha0 ha1 n x,
    hermiteNormConst_eq ha0 ha1 n, TauCeti.hermiteFunction_def]
  have hexp : Real.exp (x ^ 2 / (2 * hermiteVar a)) * Real.exp (-(x ^ 2 / hermiteVar a)) =
      Real.exp (-((x / hermiteStd a) ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; rw [div_pow, hstd_sq]; field_simp; ring
  rw [show x * Real.sqrt 2 / hermiteStd a = Real.sqrt 2 * x / hermiteStd a by ring]
  set P : ℝ := Polynomial.aeval (Real.sqrt 2 * x / hermiteStd a) (Polynomial.hermite n)
  have hrearrange :
      1 / ((Real.sqrt 2 / hermiteStd a) ^ n *
        Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (hermiteStd a)) *
        Real.exp (x ^ 2 / (2 * hermiteVar a)) *
        ((-1 : ℝ) ^ n * (Real.sqrt 2 / hermiteStd a) ^ n * P *
          Real.exp (-(x ^ 2 / hermiteVar a))) =
      1 / ((Real.sqrt 2 / hermiteStd a) ^ n *
        Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (hermiteStd a)) *
        ((-1 : ℝ) ^ n * (Real.sqrt 2 / hermiteStd a) ^ n * P) *
        (Real.exp (x ^ 2 / (2 * hermiteVar a)) * Real.exp (-(x ^ 2 / hermiteVar a))) := by
    ring
  rw [hrearrange, hexp]
  have hc_ne : (Real.sqrt 2 / hermiteStd a) ^ n ≠ 0 :=
    pow_ne_zero n (div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' hstd_pos.ne')
  have hnorm_ne : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  have hsqrt_ne : Real.sqrt (hermiteStd a) ≠ 0 := (Real.sqrt_pos.mpr hstd_pos).ne'
  field_simp
  rfl

/-- Explicit formula for the zeroth scaled Hermite function `H_0(x)` when `a ∈ (0, 1)`. -/
theorem scaledHermite_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    scaledHermite a 0 x =
      1 / (Real.sqrt (hermiteStd a) * Real.sqrt (Real.sqrt Real.pi)) *
        Real.exp (-(x ^ 2 / (2 * hermiteVar a))) := by
  rw [scaledHermite_eq_hermiteFunction ha0 ha1 0 x, TauCeti.hermiteFunction_zero]
  have hexp : -((x / hermiteStd a) ^ 2 / 2) = -(x ^ 2 / (2 * hermiteVar a)) := by
    rw [div_pow, sq_hermiteStd ha0 ha1]; ring
  rw [hexp, pow_zero]
  ring

/-- Every scaled Hermite function `scaledHermite a n` is continuous for `a ∈ (0, 1)`. -/
@[fun_prop]
theorem continuous_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Continuous (scaledHermite a n) := by
  rw [funext (scaledHermite_eq_hermiteFunction ha0 ha1 n)]
  exact continuous_const.mul ((TauCeti.continuous_hermiteFunction n).comp
    (continuous_id.div_const _))

/-- For `a ∈ (0, 1)`, `scaledHermite a n` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Integrable (scaledHermite a n) volume := by
  rw [funext (scaledHermite_eq_hermiteFunction ha0 ha1 n)]
  exact ((TauCeti.integrable_hermiteFunction n).comp_div
    (hermiteStd_pos ha0 ha1).ne').const_mul _

/-! ### 2. Gaussian Absolute Moments $I_m$ (Eq. (30)) and Gamma Growth Bound (Eq. (33)) -/

/-- The `m`-th absolute Gaussian moment `I_m(β) = ∫ ω : ℝ, |ω|^m * exp(-β ω²)`. -/
noncomputable def gaussianAbsMoment (β : ℝ) (m : ℕ) : ℝ :=
  ∫ ω : ℝ, |ω| ^ m * Real.exp (-β * ω ^ 2)

/-- Function-level unfolding of `gaussianAbsMoment`. -/
theorem gaussianAbsMoment_def (β : ℝ) :
    gaussianAbsMoment β = fun m : ℕ ↦ ∫ ω : ℝ, |ω| ^ m * Real.exp (-β * ω ^ 2) := by rfl

/-- Pointwise evaluation of `gaussianAbsMoment`. -/
@[simp, grind =]
theorem gaussianAbsMoment_apply (β : ℝ) (m : ℕ) :
    gaussianAbsMoment β m = ∫ ω : ℝ, |ω| ^ m * Real.exp (-β * ω ^ 2) := by rfl

/-- For `0 < β` and `m : ℕ`, `ω ↦ |ω|^m * exp(-β ω²)` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_exp_neg_mul_sq {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Integrable (fun ω : ℝ ↦ |ω| ^ m * Real.exp (-β * ω ^ 2)) volume := by
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hint := integrable_rpow_mul_exp_neg_mul_sq hβ hm
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  have hIoi : IntegrableOn (fun ω : ℝ ↦ |ω| ^ m * Real.exp (-β * ω ^ 2)) (Ioi 0) volume := by
    refine hint.integrableOn.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, abs_of_pos hω]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iio, neg_zero]
  exact hIoi

/-- Explicit evaluation of the `m`-th absolute Gaussian moment `I_m(β)`: for `0 < β`,
`gaussianAbsMoment β m = β ^ (-((m + 1) / 2)) * Real.Gamma ((m + 1) / 2)`. -/
theorem gaussianAbsMoment_eq_rpow_mul_Gamma {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    gaussianAbsMoment β m = β ^ (-(((m : ℝ) + 1) / 2)) * Real.Gamma (((m : ℝ) + 1) / 2) := by
  rw [gaussianAbsMoment_apply]
  let f : ℝ → ℝ := fun ω ↦ |ω| ^ m * Real.exp (-β * ω ^ 2)
  have hf_int : Integrable f volume := integrable_abs_pow_mul_exp_neg_mul_sq hβ m
  have hsplit := (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf_int).symm
  have hIic : (∫ ω in (Ioi (0 : ℝ))ᶜ, f ω) = ∫ ω in Ioi (0 : ℝ), f ω := by
    rw [compl_Ioi, show (∫ ω in Iic (0 : ℝ), f ω) = ∫ ω in Ioi (0 : ℝ), f (-ω) by simp]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by simp [f]
  have htwo : (∫ ω : ℝ, f ω) = 2 * ∫ ω in Ioi (0 : ℝ), f ω := by rw [hsplit, hIic, two_mul]
  have hgamma :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < ((m : ℝ) + 1) / 2) hβ
  rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two] at hgamma
  have hcongr : (∫ ω in Ioi (0 : ℝ),
      (2 * ω ^ (2 - 1 : ℝ)) •
        ((ω ^ (2 : ℝ)) ^ (((m : ℝ) + 1) / 2 - 1) * Real.exp (-(β * ω ^ (2 : ℝ))))) =
      2 * ∫ ω in Ioi (0 : ℝ), f ω := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
    have hω_pos : 0 < ω := hω
    dsimp only [f, smul_eq_mul]
    rw [abs_of_pos hω_pos, ← Real.rpow_natCast ω m, Real.rpow_two, ← Real.rpow_two,
      ← Real.rpow_mul hω_pos.le, ← neg_mul]
    have hpow : ω ^ (2 - 1 : ℝ) * ω ^ (2 * (((m : ℝ) + 1) / 2 - 1)) = ω ^ (m : ℝ) := by
      rw [← Real.rpow_add hω_pos]; congr 1; ring
    rw [← hpow]; ring
  change ∫ ω : ℝ, f ω = _
  rw [htwo, ← hcongr, hgamma, one_div, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le]

private noncomputable def gammaFactor (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n.factorial : ℝ) * Real.Gamma (((n : ℝ) + 2) / 2)

private lemma gammaFactor_pos (n : ℕ) : 0 < gammaFactor n := by
  dsimp [gammaFactor]
  have : 0 < Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)
  positivity

private lemma gammaFactor_add_two (n : ℕ) :
    gammaFactor (n + 2) =
      ((n : ℝ) + 2) / Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 1)) * gammaFactor n := by
  dsimp [gammaFactor]
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hpow : (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [hcast, show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring, Real.rpow_add_one two_pos.ne',
      mul_comm]
  have hgamma : Real.Gamma ((((n + 2 : ℕ) : ℝ) + 2) / 2) =
      (((n : ℝ) + 2) / 2) * Real.Gamma (((n : ℝ) + 2) / 2) := by
    rw [hcast, show ((n : ℝ) + 2 + 2) / 2 = ((n : ℝ) + 2) / 2 + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hfac : ((n + 2).factorial : ℝ) =
      (((n : ℝ) + 2) * ((n : ℝ) + 1)) * (n.factorial : ℝ) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [hpow, hgamma, hfac, Real.sqrt_mul (by positivity)]
  ring

private lemma gammaFactor_pow_four_add_two_le {n : ℕ} (hn : 1 ≤ n) :
    (gammaFactor (n + 2)) ^ 4 ≤ (((n : ℝ) + 2) / (n : ℝ)) * (gammaFactor n) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have h12_pos : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
  rw [gammaFactor_add_two, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (((n : ℝ) + 2) / Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 1))) ^ 2 =
      ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
    rw [div_pow, Real.sq_sqrt h12_pos.le, sq]; field_simp
  have hsq : (((n : ℝ) + 2) / Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 1))) ^ 4 =
      ((n : ℝ) + 2) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, div_pow]
  rw [hsq, div_le_div_iff₀ (by positivity) hn_pos]
  nlinarith

/-- Uniform $\mathcal{O}(n^{1/4})$ upper bound on `2^{n/2} / √(n!) * Γ((n + 2) / 2)` for `n ≥ 1`. -/
theorem exists_const_two_rpow_div_sqrt_factorial_mul_Gamma_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n.factorial : ℝ) *
        Real.Gamma (((n : ℝ) + 2) / 2) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  let C₀ : ℝ := max ((gammaFactor 1) ^ 4) ((gammaFactor 2) ^ 4 / 2)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (pow_pos (gammaFactor_pos 1) 4) (le_max_left _ _)
  have hpow4 : ∀ n : ℕ, 1 ≤ n → (gammaFactor n) ^ 4 ≤ C₀ * (n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases n with _ | _ | _ | m
      · omega
      · push_cast; rw [mul_one]; exact le_max_left _ _
      · have h2 : (gammaFactor 2) ^ 4 / 2 ≤ C₀ := le_max_right _ _; push_cast; linarith
      · have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
        have hih := ih (m + 1) (by omega) hm1
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep := (gammaFactor_pow_four_add_two_le hm1).trans
          (mul_le_mul_of_nonneg_left hih (by positivity))
        refine hstep.trans_eq ?_
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hne]; push_cast; ring
  refine ⟨C₀ ^ (1 / 4 : ℝ), Real.rpow_pos_of_pos hC₀_pos _, fun n hn ↦ ?_⟩
  change gammaFactor n ≤ C₀ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
  have h1 : gammaFactor n = ((gammaFactor n) ^ 4) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (gammaFactor_pos n).le]; norm_num
  rw [h1, ← Real.mul_rpow hC₀_pos.le (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow (by positivity) (hpow4 n hn) (by positivity)

end Papers.arxiv_2511_16864
