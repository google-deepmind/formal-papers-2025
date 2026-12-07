module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diego García-Pérez, Emilio Parrado-Hernández,
John Shawe-Taylor, "Some theoretical improvements on the tightness of PAC-Bayes risk certificates
for neural networks", arXiv:2510.07935 (v2), https://arxiv.org/abs/2510.07935v2. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_07935.ImplicitDiff
public import Papers.arxiv_2510_07935.Regimes
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Surrogate Chain Rule, Gradient Weight Ratios, and KL Modulation

This module formalizes Sections 4.1, 4.2, and 5.1 of Diego García-Pérez, Emilio Parrado-Hernández,
and John Shawe-Taylor, *"Some theoretical improvements on the tightness of PAC-Bayes risk
certificates for neural networks"* (`arXiv:2510.07935v2`):

1. **Section 4.1 & Section 5.1.1 (`subsect.: insights`, `eq: maurer acc objective`,
   `subsection: optim4acc`)**:
   - Surrogate-loss chain rule (`eq: maurer acc objective`) both directly for
     `θ ↦ binaryKLInvReal (r (p_d θ)) (K θ)` (`hasFDerivAt_binaryKLInvReal_surrogate`, without any
     external `hq_t` assumption) and for general implicit curves (`hasFDerivAt_maurer_surrogate`),
     plus the Section 5.1.1 linear estimator `r(p_d) = m * p_d`.
2. **Gradient weight ratios (`c_K / c_L`)**:
   - Partial derivatives (`c_L`, `c_K`) of `rtsObjective` (`= refinedTolstikhinSeldinBound`) and
     `pbqObjective` (`= refinedPinskerBound`) on `p > 0, K > 0`.
   - Universal strict orderings `rtsGradientRatio p K < pbqGradientRatio p K` and
     `maurerGradientRatio p q < pbqGradientRatio p (binaryKLDiv p q)` (`inputs/sec5.tex`
     line 54).
   - Regime separation between `rtsGradientRatio` and `maurerGradientRatio`: small-`p` regime
     (`exists_params_rtsGradientRatio_lt_maurer_lt_pbq`) vs. moderate-`p` regime where
     `maurer < rts` (`exists_params_maurerGradientRatio_lt_rts`).
3. **Section 4.2 (`subsect: kl mod method`)**:
   - KL-modulating coefficient `klModulatingCoeff cL cK bL bK := (cK * bL) / (cL * bK)`,
     gradient proportionality and critical-point equivalence in any real vector space,
     local-minimum stationarity alignment (`IsLocalMin`), and concrete PAC-Bayes witnesses for
     both `0 < η < 1` (attenuation) and `1 < η` (amplification).

## Main declarations

* `Papers.arxiv_2510_07935.hasFDerivAt_binaryKLInvReal_surrogate`,
  `Papers.arxiv_2510_07935.hasFDerivAt_binaryKLInvReal_linear_surrogate`,
  `Papers.arxiv_2510_07935.hasFDerivAt_maurer_surrogate`
* `Papers.arxiv_2510_07935.rtsObjective`, `Papers.arxiv_2510_07935.pbqObjective`,
  `Papers.arxiv_2510_07935.rtsGradientRatio`, `Papers.arxiv_2510_07935.pbqGradientRatio`,
  `Papers.arxiv_2510_07935.maurerGradientRatio`
* `Papers.arxiv_2510_07935.rtsGradientRatio_lt_pbqGradientRatio`,
  `Papers.arxiv_2510_07935.maurerGradientRatio_lt_pbqGradientRatio`,
  `Papers.arxiv_2510_07935.exists_params_rtsGradientRatio_lt_maurer_lt_pbq`,
  `Papers.arxiv_2510_07935.exists_params_maurerGradientRatio_lt_rts`
* `Papers.arxiv_2510_07935.klModulatingCoeff`,
  `Papers.arxiv_2510_07935.klModulating_gradient_proportional`,
  `Papers.arxiv_2510_07935.klModulating_isLocalMin_critical`,
  `Papers.arxiv_2510_07935.exists_klModulatingCoeff_lt_one`,
  `Papers.arxiv_2510_07935.exists_one_lt_klModulatingCoeff`

## Source correspondence

* Section 4.1 & Section 5.1.1 (`\label{subsect.: insights}`, `inputs/sec4_1.tex` and
  `inputs/sec5.tex` line 81):
  `hasFDerivAt_binaryKLInvReal_surrogate`, `hasDerivAt_binaryKLInvReal_surrogate`,
  `hasFDerivAt_binaryKLInvReal_linear_surrogate`, `hasFDerivAt_maurer_surrogate`.
* Section 5.1 (`inputs/sec5.tex` line 54): `rtsObjective`, `pbqObjective`,
  `rtsGradientRatio_lt_pbqGradientRatio`, `maurerGradientRatio_lt_pbqGradientRatio`,
  `exists_params_rtsGradientRatio_lt_maurer_lt_pbq`, `exists_params_maurerGradientRatio_lt_rts`.
* Section 4.2 (`\label{subsect: kl mod method}`, `inputs/sec4_2.tex`): `klModulatingCoeff`,
  `klModulating_gradient_proportional`, `klModulating_gradient_eq_zero_iff`,
  `klModulating_isLocalMin_critical`, `klModulating_surrogate_hasFDerivAt_zero`,
  `exists_klModulatingCoeff_lt_one`, `exists_one_lt_klModulatingCoeff`.

## Formalization Notes

* Section 5.1 (`inputs/sec5.tex` line 54): the prose states that $f_{\mathrm{pbq}}$ overestimates
  Maurer's ratio $c_K / c_L$ (universally true, `maurerGradientRatio_lt_pbqGradientRatio`) while
  $f_{\mathrm{rts}}$ underestimates it (true in small-$p$ regimes such as $p = 1/100, q = 1/2$,
  `exists_params_rtsGradientRatio_lt_maurer_lt_pbq`, but false in moderate-$p$ regimes such as
  $p = 1/4, q = 1/2$, `exists_params_maurerGradientRatio_lt_rts`).
-/

public section

namespace Papers.arxiv_2510_07935

open InformationTheory Real Set ContinuousLinearMap

/-! ### Section 4.1 & Section 5.1.1: Surrogate estimators and gradient ratios -/

section SurrogateAndRatios

/-- **Section 4.1, Equation (9)** for `binaryKLInvReal`
directly (no external `hq_t` hypothesis): given a differentiable surrogate empirical risk
`p_d : E → ℝ`, differentiable estimator `r : ℝ → ℝ` with `0 < r (p_d θ) < 1`, and `0 < K θ`,
`q_t θ' := binaryKLInvReal (r (p_d θ')) (K θ')` has exact Fréchet derivative Eq. (9). -/
theorem hasFDerivAt_binaryKLInvReal_surrogate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p_d K : E → ℝ} {r : ℝ → ℝ} {θ : E}
    {dp_d dK : StrongDual ℝ E} {r' : ℝ}
    (hp_d : HasFDerivAt p_d dp_d θ) (hr : HasDerivAt r r' (p_d θ))
    (hK : HasFDerivAt K dK θ)
    (hp_t0 : 0 < r (p_d θ)) (hp_t1 : r (p_d θ) < 1) (hK0 : 0 < K θ) :
    let q_t : E → ℝ := fun x ↦ binaryKLInvReal (r (p_d x)) (K x)
    HasFDerivAt q_t
      (maurerScalingFactor (r (p_d θ)) (q_t θ) •
        (((Real.log ((1 - r (p_d θ)) / (1 - q_t θ)) -
          Real.log (r (p_d θ) / q_t θ)) * r') • dp_d + dK)) θ := by
  have hp_t : HasFDerivAt (fun x ↦ r (p_d x)) (r' • dp_d) θ := hr.comp_hasFDerivAt θ hp_d
  have hfd := hasFDerivAt_binaryKLInvReal_comp hp_t hK hp_t0 hp_t1 hK0
  simpa only [maurerGradientFormula_def, smul_smul] using hfd

/-- One-dimensional `HasDerivAt` version of Section 4.1 Eq. (9) for `binaryKLInvReal`. -/
theorem hasDerivAt_binaryKLInvReal_surrogate {p_d K : ℝ → ℝ} {r : ℝ → ℝ}
    {θ dp_d dK r' : ℝ}
    (hp_d : HasDerivAt p_d dp_d θ) (hr : HasDerivAt r r' (p_d θ))
    (hK : HasDerivAt K dK θ)
    (hp_t0 : 0 < r (p_d θ)) (hp_t1 : r (p_d θ) < 1) (hK0 : 0 < K θ) :
    let q_t : ℝ → ℝ := fun x ↦ binaryKLInvReal (r (p_d x)) (K x)
    HasDerivAt q_t
      (maurerScalingFactor (r (p_d θ)) (q_t θ) *
        ((Real.log ((1 - r (p_d θ)) / (1 - q_t θ)) -
          Real.log (r (p_d θ) / q_t θ)) * r' * dp_d + dK)) θ := by
  have hfd := hasFDerivAt_binaryKLInvReal_surrogate hp_d.hasFDerivAt hr hK.hasFDerivAt
    hp_t0 hp_t1 hK0
  have h1 := hfd.hasDerivAt
  simp only [smul_apply, add_apply, toSpanSingleton_apply, one_mul, smul_eq_mul] at h1
  convert h1 using 1

/-- **Section 5.1.1 linear estimator specialization** for
`binaryKLInvReal` directly with `r(p_d) = m * p_d`. -/
theorem hasFDerivAt_binaryKLInvReal_linear_surrogate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℝ) {p_d K : E → ℝ} {θ : E} {dp_d dK : StrongDual ℝ E}
    (hp_d : HasFDerivAt p_d dp_d θ) (hK : HasFDerivAt K dK θ)
    (hp_t0 : 0 < m * p_d θ) (hp_t1 : m * p_d θ < 1) (hK0 : 0 < K θ) :
    let q_t : E → ℝ := fun x ↦ binaryKLInvReal (m * p_d x) (K x)
    HasFDerivAt q_t
      (maurerScalingFactor (m * p_d θ) (q_t θ) •
        (((Real.log ((1 - m * p_d θ) / (1 - q_t θ)) -
          Real.log ((m * p_d θ) / q_t θ)) * m) • dp_d + dK)) θ :=
  hasFDerivAt_binaryKLInvReal_surrogate hp_d
    (by simpa using (hasDerivAt_id (p_d θ)).const_mul m) hK hp_t0 hp_t1 hK0

/-- General implicit-curve version of **Section 4.1, Equation (9)**. -/
theorem hasFDerivAt_maurer_surrogate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p_d K q_t : E → ℝ} {r : ℝ → ℝ} {θ : E} {dp_d dK dq_t : StrongDual ℝ E} {r' : ℝ}
    (hp_d : HasFDerivAt p_d dp_d θ) (hr : HasDerivAt r r' (p_d θ))
    (hK : HasFDerivAt K dK θ) (hq_t : HasFDerivAt q_t dq_t θ)
    (himp : ∀ θ', maurerImplicitFun (r (p_d θ')) (K θ') (q_t θ') = 0)
    (hp_t0 : 0 < r (p_d θ)) (hp_tq : r (p_d θ) < q_t θ) (hq_t1 : q_t θ < 1) :
    dq_t = maurerScalingFactor (r (p_d θ)) (q_t θ) •
      (((Real.log ((1 - r (p_d θ)) / (1 - q_t θ)) -
        Real.log (r (p_d θ) / q_t θ)) * r') • dp_d + dK) := by
  have hp_t : HasFDerivAt (fun x ↦ r (p_d x)) (r' • dp_d) θ := hr.comp_hasFDerivAt θ hp_d
  have h8 := hasFDerivAt_maurer_implicit hp_t hK hq_t himp hp_t0 hp_tq hq_t1
  rw [maurerGradientFormula_def, smul_smul] at h8
  exact h8

/-- One-dimensional `HasDerivAt` version of `hasFDerivAt_maurer_surrogate`. -/
theorem hasDerivAt_maurer_surrogate {p_d K q_t : ℝ → ℝ} {r : ℝ → ℝ} {θ dp_d dK dq_t r' : ℝ}
    (hp_d : HasDerivAt p_d dp_d θ) (hr : HasDerivAt r r' (p_d θ))
    (hK : HasDerivAt K dK θ) (hq_t : HasDerivAt q_t dq_t θ)
    (himp : ∀ θ', maurerImplicitFun (r (p_d θ')) (K θ') (q_t θ') = 0)
    (hp_t0 : 0 < r (p_d θ)) (hp_tq : r (p_d θ) < q_t θ) (hq_t1 : q_t θ < 1) :
    dq_t = maurerScalingFactor (r (p_d θ)) (q_t θ) *
      ((Real.log ((1 - r (p_d θ)) / (1 - q_t θ)) -
        Real.log (r (p_d θ) / q_t θ)) * r' * dp_d + dK) := by
  have hfd := hasFDerivAt_maurer_surrogate hp_d.hasFDerivAt hr hK.hasFDerivAt hq_t.hasFDerivAt
    himp hp_t0 hp_tq hq_t1
  have h1 := DFunLike.congr_fun hfd (1 : ℝ)
  simp only [smul_apply, add_apply, smul_eq_mul, toSpanSingleton_apply, one_mul] at h1
  simpa only [mul_assoc] using h1

/-- General implicit-curve **Section 5.1.1 linear estimator specialization**. -/
theorem hasFDerivAt_maurer_linear_surrogate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) {p_d K q_t : E → ℝ} {θ : E} {dp_d dK dq_t : StrongDual ℝ E}
    (hp_d : HasFDerivAt p_d dp_d θ) (hK : HasFDerivAt K dK θ) (hq_t : HasFDerivAt q_t dq_t θ)
    (himp : ∀ θ', maurerImplicitFun (m * p_d θ') (K θ') (q_t θ') = 0)
    (hp_t0 : 0 < m * p_d θ) (hp_tq : m * p_d θ < q_t θ) (hq_t1 : q_t θ < 1) :
    dq_t = maurerScalingFactor (m * p_d θ) (q_t θ) •
      (((Real.log ((1 - m * p_d θ) / (1 - q_t θ)) -
        Real.log ((m * p_d θ) / q_t θ)) * m) • dp_d + dK) :=
  hasFDerivAt_maurer_surrogate hp_d (by simpa using (hasDerivAt_id (p_d θ)).const_mul m)
    hK hq_t himp hp_t0 hp_tq hq_t1

/-- The Refined Tolstikhin–Seldin (RTS) training objective $f_{\mathrm{rts}}(p, K)$. -/
noncomputable def rtsObjective (p K : ℝ) : ℝ :=
  refinedTolstikhinSeldinBound p K

/-- Definitional equality linking `rtsObjective` to `refinedTolstikhinSeldinBound`. -/
theorem rtsObjective_eq_refinedTolstikhinSeldinBound (p K : ℝ) :
    rtsObjective p K = refinedTolstikhinSeldinBound p K := by rfl

/-- Explicit formula `rtsObjective p K = p + K + √(2 * p * K)`. -/
theorem rtsObjective_def (p K : ℝ) :
    rtsObjective p K = p + K + Real.sqrt (2 * p * K) := by
  rw [rtsObjective_eq_refinedTolstikhinSeldinBound, refinedTolstikhinSeldinBound_def]

/-- The PBQ / Refined Pinsker training objective $f_{\mathrm{pbq}}(p, K)$. -/
noncomputable def pbqObjective (p K : ℝ) : ℝ :=
  refinedPinskerBound p K

/-- Definitional equality linking `pbqObjective` to `refinedPinskerBound`. -/
theorem pbqObjective_eq_refinedPinskerBound (p K : ℝ) :
    pbqObjective p K = refinedPinskerBound p K := by rfl

/-- Explicit formula `pbqObjective p K = (√(p + K / 2) + √(K / 2)) ^ 2`. -/
theorem pbqObjective_def (p K : ℝ) :
    pbqObjective p K = (Real.sqrt (p + K / 2) + Real.sqrt (K / 2)) ^ 2 := by
  rw [pbqObjective_eq_refinedPinskerBound, refinedPinskerBound_def]

/-- Empirical-risk gradient coefficient `c_L^{rts}(p, K) = 1 + √(K / (2p))`. -/
noncomputable def rtsGradL (p K : ℝ) : ℝ :=
  1 + Real.sqrt (K / (2 * p))

/-- Definitional unfolding of `rtsGradL`. -/
theorem rtsGradL_def (p K : ℝ) :
    rtsGradL p K = 1 + Real.sqrt (K / (2 * p)) := by rfl

/-- Penalty gradient coefficient `c_K^{rts}(p, K) = 1 + √(p / (2K))`. -/
noncomputable def rtsGradK (p K : ℝ) : ℝ :=
  1 + Real.sqrt (p / (2 * K))

/-- Definitional unfolding of `rtsGradK`. -/
theorem rtsGradK_def (p K : ℝ) :
    rtsGradK p K = 1 + Real.sqrt (p / (2 * K)) := by rfl

/-- Empirical-risk gradient coefficient `c_L^{pbq}(p, K) = 1 + √(K / 2) / √(p + K / 2)`. -/
noncomputable def pbqGradL (p K : ℝ) : ℝ :=
  1 + Real.sqrt (K / 2) / Real.sqrt (p + K / 2)

/-- Definitional unfolding of `pbqGradL`. -/
theorem pbqGradL_def (p K : ℝ) :
    pbqGradL p K = 1 + Real.sqrt (K / 2) / Real.sqrt (p + K / 2) := by rfl

/-- Penalty gradient coefficient
`c_K^{pbq}(p, K) = (√(p + K / 2) + √(K / 2)) ^ 2 / (2 * √(p + K / 2) * √(K / 2))`. -/
noncomputable def pbqGradK (p K : ℝ) : ℝ :=
  (Real.sqrt (p + K / 2) + Real.sqrt (K / 2)) ^ 2 /
    (2 * Real.sqrt (p + K / 2) * Real.sqrt (K / 2))

/-- Definitional unfolding of `pbqGradK`. -/
theorem pbqGradK_def (p K : ℝ) :
    pbqGradK p K = (Real.sqrt (p + K / 2) + Real.sqrt (K / 2)) ^ 2 /
      (2 * Real.sqrt (p + K / 2) * Real.sqrt (K / 2)) := by rfl

private lemma sqrt_div_two_mul_eq_div_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / (2 * b)) = a / Real.sqrt (2 * b * a) := by
  have hs : a / Real.sqrt (2 * b * a) = Real.sqrt (a ^ 2 / (2 * b * a)) := by
    rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [hs]
  congr 1
  field_simp [ha.ne', hb.ne']

/-- Partial derivative `∂f_rts/∂p = rtsGradL p K` for `p > 0, K > 0`. -/
theorem hasDerivAt_rtsObjective_p {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    HasDerivAt (fun p' ↦ rtsObjective p' K) (rtsGradL p K) p := by
  have hlin : HasDerivAt (fun p' ↦ p' + K) 1 p := by
    simpa using (hasDerivAt_id p).add_const K
  have hprod : HasDerivAt (fun p' ↦ 2 * p' * K) (2 * K) p := by
    have h1 := (hasDerivAt_id p).const_mul (2 : ℝ)
    simpa [mul_comm, mul_assoc] using h1.mul_const K
  have hsum := hlin.fun_add (hprod.sqrt (by positivity))
  have hfun : (fun p' ↦ p' + K + Real.sqrt (2 * p' * K)) = fun p' ↦ rtsObjective p' K := by
    ext p'; rw [rtsObjective_def]
  rw [hfun] at hsum
  convert hsum using 1
  rw [rtsGradL_def, sqrt_div_two_mul_eq_div_sqrt hK hp, show 2 * p * K = 2 * K * p by ring]
  have hne : Real.sqrt (2 * K * p) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

/-- Partial derivative `∂f_rts/∂K = rtsGradK p K` for `p > 0, K > 0`. -/
theorem hasDerivAt_rtsObjective_K {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    HasDerivAt (fun K' ↦ rtsObjective p K') (rtsGradK p K) K := by
  have hlin : HasDerivAt (fun K' ↦ p + K') 1 K := by
    simpa using (hasDerivAt_id K).const_add p
  have hprod : HasDerivAt (fun K' ↦ 2 * p * K') (2 * p) K := by
    simpa using (hasDerivAt_id K).const_mul (2 * p)
  have hsum := hlin.fun_add (hprod.sqrt (by positivity))
  have hfun : (fun K' ↦ p + K' + Real.sqrt (2 * p * K')) = fun K' ↦ rtsObjective p K' := by
    ext K'; rw [rtsObjective_def]
  rw [hfun] at hsum
  convert hsum using 1
  rw [rtsGradK_def, sqrt_div_two_mul_eq_div_sqrt hp hK]
  have hne : Real.sqrt (2 * p * K) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

/-- Partial derivative `∂f_pbq/∂p = pbqGradL p K` for `p > 0, K > 0`. -/
theorem hasDerivAt_pbqObjective_p {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    HasDerivAt (fun p' ↦ pbqObjective p' K) (pbqGradL p K) p := by
  have harg : HasDerivAt (fun p' ↦ p' + K / 2) 1 p := by
    simpa using (hasDerivAt_id p).add_const (K / 2)
  have hu_pos : 0 < p + K / 2 := by positivity
  have hsum := (harg.sqrt hu_pos.ne').add_const (Real.sqrt (K / 2))
  have hpow := hsum.fun_pow 2
  have hfun : (fun p' ↦ (Real.sqrt (p' + K / 2) + Real.sqrt (K / 2)) ^ 2) =
      fun p' ↦ pbqObjective p' K := by
    ext p'; rw [pbqObjective_def]
  rw [hfun] at hpow
  convert hpow using 1
  rw [pbqGradL_def]
  have hu_ne : Real.sqrt (p + K / 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hu_ne]

/-- Partial derivative `∂f_pbq/∂K = pbqGradK p K` for `p > 0, K > 0`. -/
theorem hasDerivAt_pbqObjective_K {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    HasDerivAt (fun K' ↦ pbqObjective p K') (pbqGradK p K) K := by
  have hhalf : HasDerivAt (fun K' ↦ K' / 2) (1 / 2) K := by
    simpa using (hasDerivAt_id K).div_const (2 : ℝ)
  have harg1 : HasDerivAt (fun K' ↦ p + K' / 2) (1 / 2) K := hhalf.const_add p
  have hu_pos : 0 < p + K / 2 := by positivity
  have hv_pos : 0 < K / 2 := by positivity
  have hpow := ((harg1.sqrt hu_pos.ne').fun_add (hhalf.sqrt hv_pos.ne')).fun_pow 2
  have hfun : (fun K' ↦ (Real.sqrt (p + K' / 2) + Real.sqrt (K' / 2)) ^ 2) =
      fun K' ↦ pbqObjective p K' := by
    ext K'; rw [pbqObjective_def]
  rw [hfun] at hpow
  convert hpow using 1
  rw [pbqGradK_def]
  have hu_ne : Real.sqrt (p + K / 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hv_ne : Real.sqrt (K / 2) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hu_ne, hv_ne]
  ring

/-- Positivity of `rtsGradL p K`. -/
theorem rtsGradL_pos {p K : ℝ} : 0 < rtsGradL p K := by rw [rtsGradL_def]; positivity

/-- Positivity of `rtsGradK p K`. -/
theorem rtsGradK_pos {p K : ℝ} : 0 < rtsGradK p K := by rw [rtsGradK_def]; positivity

/-- Positivity of `pbqGradL p K`. -/
theorem pbqGradL_pos {p K : ℝ} : 0 < pbqGradL p K := by rw [pbqGradL_def]; positivity

/-- Positivity of `pbqGradK p K` for `p > 0, K > 0`. -/
theorem pbqGradK_pos {p K : ℝ} (hp : 0 < p) (hK : 0 < K) : 0 < pbqGradK p K := by
  rw [pbqGradK_def]
  have hu : 0 < Real.sqrt (p + K / 2) := Real.sqrt_pos.mpr (by positivity)
  have hv : 0 < Real.sqrt (K / 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- KL-to-empirical gradient weight ratio `c_K^{rts} / c_L^{rts}`. -/
noncomputable def rtsGradientRatio (p K : ℝ) : ℝ :=
  rtsGradK p K / rtsGradL p K

/-- Definitional unfolding of `rtsGradientRatio`. -/
theorem rtsGradientRatio_def (p K : ℝ) :
    rtsGradientRatio p K = rtsGradK p K / rtsGradL p K := by rfl

/-- KL-to-empirical gradient weight ratio `c_K^{pbq} / c_L^{pbq}`. -/
noncomputable def pbqGradientRatio (p K : ℝ) : ℝ :=
  pbqGradK p K / pbqGradL p K

/-- Definitional unfolding of `pbqGradientRatio`. -/
theorem pbqGradientRatio_def (p K : ℝ) :
    pbqGradientRatio p K = pbqGradK p K / pbqGradL p K := by rfl

/-- Maurer's exact KL-to-empirical gradient weight ratio
`c_K^{mb}(p, q) / c_L^{mb}(p, q) = (log ((1 - p)/(1 - q)) - log (p/q))⁻¹`. -/
noncomputable def maurerGradientRatio (p q : ℝ) : ℝ :=
  (Real.log ((1 - p) / (1 - q)) - Real.log (p / q))⁻¹

/-- Definitional unfolding of `maurerGradientRatio`. -/
theorem maurerGradientRatio_def (p q : ℝ) :
    maurerGradientRatio p q = (Real.log ((1 - p) / (1 - q)) - Real.log (p / q))⁻¹ := by rfl

/-- Closed form of `rtsGradientRatio`. -/
theorem rtsGradientRatio_eq (p K : ℝ) :
    rtsGradientRatio p K = (1 + Real.sqrt (p / (2 * K))) / (1 + Real.sqrt (K / (2 * p))) := by
  rw [rtsGradientRatio_def, rtsGradK_def, rtsGradL_def]

/-- Closed form `pbqGradientRatio p K = √((p + K / 2) / (2 * K)) + 1 / 2` for `p > 0, K > 0`. -/
theorem pbqGradientRatio_eq {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    pbqGradientRatio p K = Real.sqrt ((p + K / 2) / (2 * K)) + 1 / 2 := by
  rw [pbqGradientRatio_def, pbqGradK_def, pbqGradL_def]
  set u := Real.sqrt (p + K / 2)
  set v := Real.sqrt (K / 2)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have hsqrt_ratio : Real.sqrt ((p + K / 2) / (2 * K)) = u / (2 * v) := by
    have hdiv : (p + K / 2) / (2 * K) = (p + K / 2) / (4 * (K / 2)) := by ring
    rw [hdiv, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt_ratio]
  field_simp [hu.ne', hv.ne', huv]

private lemma sqrt_K_div_two_p_eq {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    Real.sqrt (K / (2 * p)) = 1 / (2 * Real.sqrt (p / (2 * K))) := by
  rw [eq_div_iff (by positivity)]
  calc Real.sqrt (K / (2 * p)) * (2 * Real.sqrt (p / (2 * K)))
      = 2 * (Real.sqrt (K / (2 * p)) * Real.sqrt (p / (2 * K))) := by ring
    _ = 2 * Real.sqrt ((K / (2 * p)) * (p / (2 * K))) := by rw [← Real.sqrt_mul (by positivity)]
    _ = 2 * Real.sqrt (1 / 4) := by congr 2; field_simp [hp.ne', hK.ne']; norm_num
    _ = 1 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num

/-- Upper bound `rtsGradientRatio p K < √(p / (2 * K)) + 1 / 2` for `p > 0, K > 0`. -/
theorem rtsGradientRatio_lt_add_half {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    rtsGradientRatio p K < Real.sqrt (p / (2 * K)) + 1 / 2 := by
  rw [rtsGradientRatio_eq, sqrt_K_div_two_p_eq hp hK]
  set t := Real.sqrt (p / (2 * K))
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 1 + 1 / (2 * t) := by positivity
  rw [div_lt_iff₀ hden]
  have hcross : (1 + t) < (t + 1 / 2) * (1 + 1 / (2 * t)) := by
    have hexp : (t + 1 / 2) * (1 + 1 / (2 * t)) = (1 + t) + 1 / (4 * t) := by
      field_simp [ht.ne']
      ring
    linarith [show (0 : ℝ) < 1 / (4 * t) by positivity]
  linarith

/-- Upper bound `rtsGradientRatio p K < 2 * √(p / (2 * K))` for `p > 0, K > 0`. -/
theorem rtsGradientRatio_lt_two_mul_sqrt {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    rtsGradientRatio p K < 2 * Real.sqrt (p / (2 * K)) := by
  rw [rtsGradientRatio_eq, sqrt_K_div_two_p_eq hp hK]
  set t := Real.sqrt (p / (2 * K))
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 1 + 1 / (2 * t) := by positivity
  rw [div_lt_iff₀ hden]
  have hexp : (2 * t) * (1 + 1 / (2 * t)) = 2 * t + 1 := by field_simp [ht.ne']
  linarith

/-- Universal strict dominance `rtsGradientRatio p K < pbqGradientRatio p K` (`p > 0, K > 0`). -/
theorem rtsGradientRatio_lt_pbqGradientRatio {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    rtsGradientRatio p K < pbqGradientRatio p K := by
  have h1 := rtsGradientRatio_lt_add_half hp hK
  have h2 : Real.sqrt (p / (2 * K)) < Real.sqrt ((p + K / 2) / (2 * K)) :=
    Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) (by positivity))
  rw [pbqGradientRatio_eq hp hK]
  linarith

/-- Positivity of `maurerGradientRatio p q` for `0 < p < q < 1`. -/
theorem maurerGradientRatio_pos {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    0 < maurerGradientRatio p q := by
  rw [maurerGradientRatio_def]
  have hpq_lt : p / q < 1 := (div_lt_one (hp0.trans hpq)).mpr hpq
  have h1pq_gt : 1 < (1 - p) / (1 - q) := (one_lt_div (sub_pos.mpr hq1)).mpr (by linarith)
  have hlog1 : Real.log (p / q) < 0 := Real.log_neg (div_pos hp0 (hp0.trans hpq)) hpq_lt
  have hlog2 : 0 < Real.log ((1 - p) / (1 - q)) := Real.log_pos h1pq_gt
  exact inv_pos.mpr (sub_pos.mpr (lt_trans hlog1 hlog2))

/-- Single-logarithm form of `maurerGradientRatio` for `0 < p < q < 1`. -/
theorem maurerGradientRatio_eq_div_log {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    maurerGradientRatio p q = (Real.log ((q * (1 - p)) / (p * (1 - q))))⁻¹ := by
  have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr (hpq.trans hq1).ne'
  have hq0 : q ≠ 0 := (hp0.trans hpq).ne'
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  rw [maurerGradientRatio_def, ← Real.log_div (div_ne_zero hp1 h1q) (div_ne_zero hp0.ne' hq0)]
  congr 2
  field_simp [hp0.ne', hp1, hq0, h1q]

private lemma two_mul_add_sq_lt_log_sq {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    2 * p * binaryKLDiv p q + (binaryKLDiv p q) ^ 2 <
      (Real.log ((1 - p) / (1 - q))) ^ 2 := by
  let L : ℝ → ℝ := fun t ↦ Real.log ((1 - p) / (1 - t))
  let K : ℝ → ℝ := fun t ↦ binaryKLDiv p t
  let h : ℝ → ℝ := fun t ↦ (L t) ^ 2 - (2 * p * K t + (K t) ^ 2)
  have hp1 : p < 1 := hpq.trans hq1
  have hL_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt L ((1 - t)⁻¹) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hinv : HasDerivAt (fun x ↦ (1 - p) / (1 - x)) ((1 - p) * (1 - t)⁻¹ ^ 2) t := by
      have hd := (hasDerivAt_inv h1t).comp t ((hasDerivAt_id t).const_sub (1 : ℝ))
      have hd' : HasDerivAt (fun x ↦ (1 - p) * (1 - x)⁻¹) ((1 - p) * (-((1 - t) ^ 2)⁻¹ * -1))
          t := hd.const_mul (1 - p)
      convert hd' using 1
      · ext x; rw [div_eq_mul_inv]
      · simp [inv_pow]
    have hlog := hinv.log (div_pos (sub_pos.mpr hp1) (sub_pos.mpr ht.2)).ne'
    convert hlog using 1
    have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp [h1p, h1t]
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h
        (2 * L t * (1 - t)⁻¹ - 2 * (p + K t) * ((1 - p) / (1 - t) - p / t)) t :=
    fun t ht ↦ by
      have hL2 := (hL_deriv t ht).fun_pow 2
      have hK := hasDerivAt_binaryKLDiv_right p ht.1 ht.2
      have hcomb := hL2.fun_sub ((hK.const_mul (2 * p)).fun_add (hK.fun_pow 2))
      convert hcomb using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  have hh_cont : ContinuousOn h (Set.Icc p q) := fun t ht ↦
    (hh_deriv t ⟨hp0.trans_le ht.1, ht.2.trans_lt hq1⟩).continuousAt.continuousWithinAt
  have hh_diff : ∀ t ∈ Set.Ioo p q,
      HasDerivAt h (2 * L t * (1 - t)⁻¹ - 2 * (p + K t) * ((1 - p) / (1 - t) - p / t)) t :=
    fun t ht ↦ hh_deriv t ⟨hp0.trans ht.1, ht.2.trans hq1⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ hpq hh_cont hh_diff
  have hc_pos : 0 < c := hp0.trans hc.1
  have hc1 : c < 1 := hc.2.trans hq1
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hL_pos : 0 < L c := Real.log_pos ((one_lt_div h1c).mpr (by linarith [hc.1]))
  have hK_pos : 0 < K c := (binaryKLDiv_pos_iff ⟨hp0.le, hp1.le⟩ ⟨hc_pos, hc1⟩).mpr hc.1.ne
  have hlog_cp : 1 - p / c ≤ Real.log (c / p) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hp0 hc_pos)
    have hrev : Real.log (c / p) = -Real.log (p / c) := by rw [← Real.log_inv, inv_div]
    linarith
  have hLK : L c - K c = p * (L c + Real.log (c / p)) := by
    dsimp [L, K]
    have hrev : Real.log (c / p) = -Real.log (p / c) := by rw [← Real.log_inv, inv_div]
    rw [binaryKLDiv_def, hrev]
    ring
  have hderiv_pos :
      0 < 2 * L c * (1 - c)⁻¹ - 2 * (p + K c) * ((1 - p) / (1 - c) - p / c) := by
    have hmul : (1 - c) * ((1 - p) / (1 - c) - p / c) = 1 - p / c := by
      field_simp [h1c.ne', hc_pos.ne']
      ring
    have hterm1 : (1 - c) * (2 * L c * (1 - c)⁻¹) = 2 * L c := by field_simp [h1c.ne']
    have hnum : (1 - c) *
        (2 * L c * (1 - c)⁻¹ - 2 * (p + K c) * ((1 - p) / (1 - c) - p / c)) =
        2 * p * (L c + (Real.log (c / p) - (1 - p / c)) + K c / c) := by
      calc (1 - c) * (2 * L c * (1 - c)⁻¹ - 2 * (p + K c) * ((1 - p) / (1 - c) - p / c))
          = 2 * L c - 2 * (p + K c) * ((1 - c) * ((1 - p) / (1 - c) - p / c)) := by
              rw [mul_sub, hterm1]; ring
        _ = 2 * L c - 2 * (p + K c) * (1 - p / c) := by rw [hmul]
        _ = 2 * (L c - K c) - 2 * p * (1 - p / c) + 2 * (p * K c / c) := by
              field_simp [hc_pos.ne']; ring
        _ = 2 * p * (L c + (Real.log (c / p) - (1 - p / c)) + K c / c) := by
              rw [hLK]; ring
    have hrhs : 0 < 2 * p * (L c + (Real.log (c / p) - (1 - p / c)) + K c / c) :=
      mul_pos (mul_pos two_pos hp0) (by linarith [hL_pos, hlog_cp, div_pos hK_pos hc_pos])
    have hprod_pos : 0 < (1 - c) *
        (2 * L c * (1 - c)⁻¹ - 2 * (p + K c) * ((1 - p) / (1 - c) - p / c)) := hnum ▸ hrhs
    exact pos_of_mul_pos_right hprod_pos h1c.le
  have hp_zero : h p = 0 := by simp [h, L, K]
  have hslope_pos : 0 < (h q - h p) / (q - p) := hslope ▸ hderiv_pos
  rw [hp_zero, sub_zero, lt_div_iff₀ (sub_pos.mpr hpq)] at hslope_pos
  have hhq_pos : 0 < h q := by linarith
  exact sub_pos.mp hhq_pos

/-- **Universal PBQ overestimation of Maurer's gradient weight ratio** (`inputs/sec5.tex`
line 54): for every `0 < p < q < 1` with `K = binaryKLDiv p q`,
`maurerGradientRatio p q < pbqGradientRatio p (binaryKLDiv p q)`. -/
theorem maurerGradientRatio_lt_pbqGradientRatio {p q : ℝ}
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    maurerGradientRatio p q < pbqGradientRatio p (binaryKLDiv p q) := by
  set K := binaryKLDiv p q
  have hp1 : p < 1 := hpq.trans hq1
  have hK_pos : 0 < K := (binaryKLDiv_pos_iff ⟨hp0.le, hp1.le⟩ ⟨hp0.trans hpq, hq1⟩).mpr hpq.ne
  have hm_pos : 0 < maurerGradientRatio p q := maurerGradientRatio_pos hp0 hpq hq1
  have hpbq_eq : pbqGradientRatio p K = (Real.sqrt (2 * p * K + K ^ 2) + K) / (2 * K) := by
    rw [pbqGradientRatio_eq hp0 hK_pos]
    have hs : Real.sqrt ((p + K / 2) / (2 * K)) = Real.sqrt (2 * p * K + K ^ 2) / (2 * K) := by
      have hdiv : (p + K / 2) / (2 * K) = (2 * p * K + K ^ 2) / (2 * K) ^ 2 := by
        field_simp [hK_pos.ne']
      rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [hs]
    field_simp [hK_pos.ne']
  have hK_lt : K < Real.sqrt (2 * p * K + K ^ 2) := by
    rw [Real.lt_sqrt hK_pos.le]
    linarith [mul_pos (mul_pos two_pos hp0) hK_pos]
  have hs_pos : 0 < Real.sqrt (2 * p * K + K ^ 2) - K := sub_pos.mpr hK_lt
  have hpbq_inv : (pbqGradientRatio p K)⁻¹ = (Real.sqrt (2 * p * K + K ^ 2) - K) / p := by
    rw [hpbq_eq, inv_div, div_eq_div_iff (by positivity) hp0.ne']
    have hsq : Real.sqrt (2 * p * K + K ^ 2) ^ 2 = 2 * p * K + K ^ 2 := Real.sq_sqrt (by positivity)
    calc (2 * K) * p = Real.sqrt (2 * p * K + K ^ 2) ^ 2 - K ^ 2 := by linarith [hsq]
      _ = (Real.sqrt (2 * p * K + K ^ 2) - K) * (Real.sqrt (2 * p * K + K ^ 2) + K) := by ring
  have hL_pos : 0 < Real.log ((1 - p) / (1 - q)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr hq1)).mpr (by linarith))
  have hL_gt : Real.sqrt (2 * p * K + K ^ 2) < Real.log ((1 - p) / (1 - q)) := by
    rw [← Real.sqrt_sq hL_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) (two_mul_add_sq_lt_log_sq hp0 hpq hq1)
  have hid : p * (Real.log ((1 - p) / (1 - q)) - Real.log (p / q)) =
      Real.log ((1 - p) / (1 - q)) - K := by
    dsimp [K]
    rw [binaryKLDiv_def]
    ring
  have hinv_lt : (pbqGradientRatio p K)⁻¹ < (maurerGradientRatio p q)⁻¹ := by
    rw [hpbq_inv, maurerGradientRatio_def, inv_inv, div_lt_iff₀ hp0,
      mul_comm (Real.log ((1 - p) / (1 - q)) - Real.log (p / q)) p, hid]
    linarith
  have hpbq_pos : 0 < pbqGradientRatio p K := by
    rw [pbqGradientRatio_eq hp0 hK_pos]
    positivity
  exact (inv_lt_inv₀ hpbq_pos hm_pos).mp hinv_lt

/-- **Small-`p` regime (`inputs/sec5.tex` line 54)**: at `p = 1/100, q = 1/2`,
`rtsGradientRatio p K < maurerGradientRatio p q < pbqGradientRatio p K`. -/
theorem exists_params_rtsGradientRatio_lt_maurer_lt_pbq :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧ 0 < binaryKLDiv p q ∧
      rtsGradientRatio p (binaryKLDiv p q) < maurerGradientRatio p q ∧
      maurerGradientRatio p q < pbqGradientRatio p (binaryKLDiv p q) := by
  let p : ℝ := 1 / 100
  let q : ℝ := 1 / 2
  have hp0 : 0 < p := by norm_num [p]
  have hpq : p < q := by norm_num [p, q]
  have hq1 : q < 1 := by norm_num [q]
  have hK_eq : binaryKLDiv p q =
      Real.log 2 + (99 / 100 : ℝ) * Real.log (99 / 100) +
        (1 / 100 : ℝ) * Real.log (1 / 100) := by
    rw [binaryKLDiv_def]
    have h1 : p / q = (1 / 100 : ℝ) * 2 := by norm_num [p, q]
    have h2 : (1 - p) / (1 - q) = (99 / 100 : ℝ) * 2 := by norm_num [p, q]
    rw [h1, h2, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    have hp_val : p = 1 / 100 := rfl
    have h1p_val : 1 - p = 99 / 100 := by norm_num [p]
    rw [hp_val, h1p_val]
    ring
  have hlog99_neg : -(1 / 99 : ℝ) ≤ Real.log (99 / 100) := by
    have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
    have hrev : Real.log (99 / 100 : ℝ) = -Real.log (100 / 99 : ℝ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hexp5 : (100 : ℝ) < Real.exp 5 := by
    have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (27 / 10 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hexp_eq : Real.exp (5 : ℕ) = Real.exp 1 ^ 5 := by rw [Real.exp_one_pow]
    exact lt_trans (by norm_num : (100 : ℝ) < (27 / 10 : ℝ) ^ 5) (by simpa [hexp_eq] using hpow)
  have hlog100_neg : -(5 : ℝ) < Real.log (1 / 100) := by
    have hlog100 : Real.log 100 < 5 := by
      calc Real.log 100 < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) hexp5
        _ = 5 := Real.log_exp 5
    have hrev : Real.log (1 / 100 : ℝ) = -Real.log 100 := by simp
    linarith
  have hK_gt : (1 / 2 : ℝ) < binaryKLDiv p q := by
    have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    linarith
  have hK_pos : 0 < binaryKLDiv p q := lt_trans (by norm_num) hK_gt
  have hm_eq : maurerGradientRatio p q = (Real.log 99)⁻¹ := by
    rw [maurerGradientRatio_eq_div_log hp0 hpq hq1]
    norm_num [p, q]
  have hlog99_lt : Real.log 99 < 5 := by
    calc Real.log 99 < Real.log (Real.exp 5) :=
        Real.log_lt_log (by norm_num) (lt_trans (by norm_num) hexp5)
      _ = 5 := Real.log_exp 5
  have hm_gt : (1 / 5 : ℝ) < maurerGradientRatio p q := by
    rw [hm_eq, ← one_div]
    exact one_div_lt_one_div_of_lt (by
      have hlog99_pos : 0 < Real.log 99 := Real.log_pos (by norm_num)
      exact hlog99_pos) hlog99_lt
  have hrts_lt : rtsGradientRatio p (binaryKLDiv p q) < 1 / 5 := by
    have h1 := rtsGradientRatio_lt_two_mul_sqrt hp0 hK_pos
    have hdiv : p / (2 * binaryKLDiv p q) < 1 / 100 := by
      have hden : (1 : ℝ) < 2 * binaryKLDiv p q := by linarith
      simpa [p] using div_lt_div_of_pos_left hp0 (by norm_num) hden
    have h10 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt : Real.sqrt (p / (2 * binaryKLDiv p q)) < 1 / 10 := by
      rw [← h10]
      exact Real.sqrt_lt_sqrt (by positivity) hdiv
    linarith
  exact ⟨p, q, hp0, hpq, hq1, hK_pos, lt_trans hrts_lt hm_gt,
    maurerGradientRatio_lt_pbqGradientRatio hp0 hpq hq1⟩

/-- Moderate-`p` witness showing `rtsGradientRatio` does not universally underestimate
`maurerGradientRatio`: at `p = 1/4, q = 1/2`, `maurerGradientRatio p q < 1 < rtsGradientRatio`. -/
theorem exists_params_maurerGradientRatio_lt_rts :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧ 0 < binaryKLDiv p q ∧
      maurerGradientRatio p q < rtsGradientRatio p (binaryKLDiv p q) := by
  let p : ℝ := 1 / 4
  let q : ℝ := 1 / 2
  have hp0 : 0 < p := by norm_num [p]
  have hpq : p < q := by norm_num [p, q]
  have hq1 : q < 1 := by norm_num [q]
  have hK_pos : 0 < binaryKLDiv p q :=
    (binaryKLDiv_pos_iff ⟨hp0.le, (hpq.trans hq1).le⟩ ⟨hp0.trans hpq, hq1⟩).mpr hpq.ne
  have hm_lt : maurerGradientRatio p q < 1 := by
    rw [maurerGradientRatio_eq_div_log hp0 hpq hq1]
    have hratio : (q * (1 - p)) / (p * (1 - q)) = 3 := by norm_num [p, q]
    rw [hratio]
    have h1_lt_log3 : 1 < Real.log 3 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    exact inv_lt_one_of_one_lt₀ h1_lt_log3
  have hK_lt_p : binaryKLDiv p q < p := by
    rw [binaryKLDiv_def]
    have hlog_half : Real.log ((1 / 4 : ℝ) / (1 / 2)) = -Real.log 2 := by
      rw [show (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ by norm_num, Real.log_inv]
    have hlog32 : Real.log ((1 - 1 / 4 : ℝ) / (1 - 1 / 2)) ≤ 1 / 2 := by
      have h32 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      rw [show (1 - 1 / 4 : ℝ) / (1 - 1 / 2) = 3 / 2 by norm_num]
      linarith
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hp_val : p = 1 / 4 := rfl
    have hq_val : q = 1 / 2 := rfl
    rw [hp_val, hq_val, hlog_half]
    linarith
  have hrts_gt : 1 < rtsGradientRatio p (binaryKLDiv p q) := by
    rw [rtsGradientRatio_eq]
    have hden_pos : 0 < 1 + Real.sqrt (binaryKLDiv p q / (2 * p)) := by positivity
    rw [one_lt_div hden_pos]
    gcongr
  exact ⟨p, q, hp0, hpq, hq1, hK_pos, lt_trans hm_lt hrts_gt⟩

end SurrogateAndRatios

/-! ### Section 4.2: The KL-modulating method -/

section KLModulating

/-- The KL-modulating coefficient `η := (cK * bL) / (cL * bK)`. -/
noncomputable def klModulatingCoeff (cL cK bL bK : ℝ) : ℝ :=
  (cK * bL) / (cL * bK)

/-- Definitional unfolding of `klModulatingCoeff`. -/
theorem klModulatingCoeff_def (cL cK bL bK : ℝ) :
    klModulatingCoeff cL cK bL bK = (cK * bL) / (cL * bK) := by rfl

/-- **Section 4.2 exact gradient proportionality**. -/
theorem klModulating_gradient_proportional {V : Type*} [AddCommGroup V] [Module ℝ V]
    (cL cK bL bK : ℝ) (gradL gradK : V) (hcL : cL ≠ 0) (hbL : bL ≠ 0) (hbK : bK ≠ 0) :
    cL • gradL + cK • gradK =
      (cL / bL) • (bL • gradL + klModulatingCoeff cL cK bL bK • bK • gradK) := by
  rw [klModulatingCoeff_def, smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : (cL / bL) * bL = cL := by field_simp [hbL]
  have h2 : ((cL / bL) * ((cK * bL) / (cL * bK))) * bK = cK := by field_simp [hcL, hbL, hbK]
  rw [h1, h2]

/-- **Section 4.2 critical-point equivalence**. -/
theorem klModulating_gradient_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (cL cK bL bK : ℝ) (gradL gradK : V) (hcL : cL ≠ 0) (hbL : bL ≠ 0) (hbK : bK ≠ 0) :
    cL • gradL + cK • gradK = 0 ↔
      bL • gradL + klModulatingCoeff cL cK bL bK • bK • gradK = 0 := by
  rw [klModulating_gradient_proportional cL cK bL bK gradL gradK hcL hbL hbK,
    smul_eq_zero_iff_right (div_ne_zero hcL hbL)]

/-- **Section 4.2 local-minimum critical-point alignment**: a local minimum of the target
objective with derivative `cL • dL + cK • dK` is a critical point of the KL-modulated surrogate
gradient `bL • dL + η • bK • dK`. -/
theorem klModulating_isLocalMin_critical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ : E → ℝ} {θ₀ : E} {dL dK : StrongDual ℝ E} {cL cK bL bK : ℝ}
    (hcL : cL ≠ 0) (hbL : bL ≠ 0) (hbK : bK ≠ 0)
    (hmin : IsLocalMin F₁ θ₀) (hF₁ : HasFDerivAt F₁ (cL • dL + cK • dK) θ₀) :
    bL • dL + klModulatingCoeff cL cK bL bK • bK • dK = 0 :=
  (klModulating_gradient_eq_zero_iff cL cK bL bK dL dK hcL hbL hbK).mp
    (hmin.hasFDerivAt_eq_zero hF₁)

/-- Surrogate `HasFDerivAt F₂ 0 θ₀` specialization of `klModulating_isLocalMin_critical`. -/
theorem klModulating_surrogate_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F₁ F₂ : E → ℝ} {θ₀ : E} {dL dK : StrongDual ℝ E} {cL cK bL bK : ℝ}
    (hcL : cL ≠ 0) (hbL : bL ≠ 0) (hbK : bK ≠ 0)
    (hmin : IsLocalMin F₁ θ₀) (hF₁ : HasFDerivAt F₁ (cL • dL + cK • dK) θ₀)
    (hF₂ : HasFDerivAt F₂ (bL • dL + klModulatingCoeff cL cK bL bK • bK • dK) θ₀) :
    HasFDerivAt F₂ (0 : StrongDual ℝ E) θ₀ := by
  rwa [klModulating_isLocalMin_critical hcL hbL hbK hmin hF₁] at hF₂

/-- KL attenuation `0 < η < 1` whenever `cK / cL < bK / bL` (positive coefficients). -/
theorem klModulatingCoeff_lt_one_of_ratio_lt {cL cK bL bK : ℝ}
    (hcL : 0 < cL) (hcK : 0 < cK) (hbL : 0 < bL) (hbK : 0 < bK)
    (hratio : cK / cL < bK / bL) :
    0 < klModulatingCoeff cL cK bL bK ∧ klModulatingCoeff cL cK bL bK < 1 := by
  rw [klModulatingCoeff_def]
  refine ⟨div_pos (mul_pos hcK hbL) (mul_pos hcL hbK), ?_⟩
  rw [div_lt_one (mul_pos hcL hbK)]
  rw [div_lt_div_iff₀ hcL hbL] at hratio
  linarith

/-- KL amplification `1 < η` whenever `bK / bL < cK / cL` (positive coefficients). -/
theorem one_lt_klModulatingCoeff_of_lt_ratio {cL cK bL bK : ℝ}
    (hcL : 0 < cL) (hbL : 0 < bL) (hbK : 0 < bK)
    (hratio : bK / bL < cK / cL) :
    1 < klModulatingCoeff cL cK bL bK := by
  rw [klModulatingCoeff_def, one_lt_div (mul_pos hcL hbK)]
  rw [div_lt_div_iff₀ hbL hcL] at hratio
  linarith

/-- Concrete PAC-Bayes witness of `0 < η < 1` (attenuation, modulating `pbqObjective` to Maurer's
bound at `p = 1/100, q = 1/2`). -/
theorem exists_klModulatingCoeff_lt_one :
    ∃ cL cK bL bK : ℝ, 0 < cL ∧ 0 < cK ∧ 0 < bL ∧ 0 < bK ∧
      0 < klModulatingCoeff cL cK bL bK ∧ klModulatingCoeff cL cK bL bK < 1 := by
  obtain ⟨p, q, hp0, hpq, hq1, hK_pos, _, hmp⟩ :=
    exists_params_rtsGradientRatio_lt_maurer_lt_pbq
  let K := binaryKLDiv p q
  let cL := maurerScalingFactor p q * (Real.log ((1 - p) / (1 - q)) - Real.log (p / q))
  let cK := maurerScalingFactor p q
  let bL := pbqGradL p K
  let bK := pbqGradK p K
  have hxi : 0 < cK := maurerScalingFactor_pos hpq (hp0.trans hpq) hq1
  have hm_pos : 0 < maurerGradientRatio p q := maurerGradientRatio_pos hp0 hpq hq1
  have hcL_pos : 0 < cL :=
    mul_pos hxi (by simpa [maurerGradientRatio_def] using inv_pos.mp hm_pos)
  have hratio : cK / cL < bK / bL := by
    have hc_eq : cK / cL = maurerGradientRatio p q := by
      rw [maurerGradientRatio_def]
      dsimp [cK, cL]
      rw [div_mul_eq_div_div, div_self hxi.ne', one_div]
    rw [hc_eq, ← pbqGradientRatio_def]
    exact hmp
  obtain ⟨hpos, hlt⟩ :=
    klModulatingCoeff_lt_one_of_ratio_lt hcL_pos hxi pbqGradL_pos (pbqGradK_pos hp0 hK_pos) hratio
  exact ⟨cL, cK, bL, bK, hcL_pos, hxi, pbqGradL_pos, pbqGradK_pos hp0 hK_pos, hpos, hlt⟩

/-- Concrete PAC-Bayes witness of `1 < η` (amplification, modulating `rtsObjective` to Maurer's
bound at `p = 1/100, q = 1/2`). -/
theorem exists_one_lt_klModulatingCoeff :
    ∃ cL cK bL bK : ℝ, 0 < cL ∧ 0 < cK ∧ 0 < bL ∧ 0 < bK ∧
      1 < klModulatingCoeff cL cK bL bK := by
  obtain ⟨p, q, hp0, hpq, hq1, _, hrm, _⟩ :=
    exists_params_rtsGradientRatio_lt_maurer_lt_pbq
  let K := binaryKLDiv p q
  let cL := maurerScalingFactor p q * (Real.log ((1 - p) / (1 - q)) - Real.log (p / q))
  let cK := maurerScalingFactor p q
  let bL := rtsGradL p K
  let bK := rtsGradK p K
  have hxi : 0 < cK := maurerScalingFactor_pos hpq (hp0.trans hpq) hq1
  have hm_pos : 0 < maurerGradientRatio p q := maurerGradientRatio_pos hp0 hpq hq1
  have hcL_pos : 0 < cL :=
    mul_pos hxi (by simpa [maurerGradientRatio_def] using inv_pos.mp hm_pos)
  have hratio : bK / bL < cK / cL := by
    have hc_eq : cK / cL = maurerGradientRatio p q := by
      rw [maurerGradientRatio_def]
      dsimp [cK, cL]
      rw [div_mul_eq_div_div, div_self hxi.ne', one_div]
    rw [hc_eq, ← rtsGradientRatio_def]
    exact hrm
  exact ⟨cL, cK, bL, bK, hcL_pos, hxi, rtsGradL_pos, rtsGradK_pos,
    one_lt_klModulatingCoeff_of_lt_ratio hcL_pos rtsGradL_pos rtsGradK_pos hratio⟩

end KLModulating

end Papers.arxiv_2510_07935
