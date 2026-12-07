module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import Papers.arxiv_2505_05199.GaussianCLT
public import Papers.arxiv_2505_05199.NonDegeneracyMoments
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.Probability.Distributions.Rayleigh

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Consequences of the Gaussian CLT and Lyapunov Violation Examples

Formalizes consequences (i)–(v) of Theorem 2 (`thm_CLT_lyapunovplus`) and the two Lyapunov
violation examples (a) and (b) from Campos Venuti, Odavić, and Hamma (`arXiv:2505.05199v3`):

- Consequence (ii): `‖Y‖² ~ Exp(1)` (`map_norm_sq_stdComplexGaussian`, `expOneProbMeasure`,
  `tendsto_torusLaw_norm_sq_expOne`).
- Consequence (i): `E[‖Y‖^{2q}] = q!`, `E[‖Y_n‖^{2q}] → q!`, and time-average convergence
  `timeAvg (‖rescaledWalk (d n) (E n)‖^{2q}) → q!`
  (`integral_norm_pow_two_mul_stdComplexGaussian`, `integral_torusWalk_norm_pow_two_mul`,
  `tendsto_integral_torusRescaledWalk_norm_pow_two_mul`,
  `tendsto_timeAvg_rescaledWalk_norm_pow_two_mul`).
- Consequence (iii): `‖Y‖ ~ rayleighMeasure (1 / √2)` with density `2 r exp (-r^2)` and moments
  `Γ(1 + q / 2)` (`rayleighPDFReal_inv_sqrt_two`, `map_norm_stdComplexGaussian`,
  `tendsto_torusLaw_norm_rayleigh`, `integral_norm_rpow_stdComplexGaussian`).
- Consequence (iv): Standard and unscaled Gaussian densities `π⁻¹ exp (-‖z‖²)`,
  `(π σ²)⁻¹ exp (-‖z‖² / σ²)`, and `‖σ Y‖² ~ Exp(σ⁻²)`
  (`stdComplexGaussianMeasure_eq_withDensity`, `map_mul_stdComplexGaussian_eq_withDensity`,
  `map_norm_sq_mul_stdComplexGaussian`).
- Consequence (v): Equal-weight walk `d_j = 1` (`walkScale_const_one`, `lyapunovRatio_const_one`,
  `tendsto_lyapunovRatio_const_one`, `tendsto_torusLaw_const_one_stdComplexGaussian`).
- Violations (a) and (b): finitely many active weights (`sparseWeights`,
  `lyapunovRatio_sparseWeights`, `not_tendsto_isGaussian_sparseWeights`) and power-law weights
  (`powerLawWeights`, `tendsto_lyapunovRatio_powerLaw`, `not_tendsto_isGaussian_powerLaw`).

## Source correspondence

- `SFF_v5.tex` §II (L520–522, L542–568) and Appendix B (L1009–1020).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal Nat
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Consequence (ii): Exponential law for the squared modulus -/

private lemma norm_sq_equivRealProdCLM_symm (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

/-- The squared modulus `‖z‖ ^ 2` of the standard isotropic complex Gaussian `stdComplexGaussian`
follows the unit-rate exponential distribution `expMeasure 1`. -/
theorem map_norm_sq_stdComplexGaussian :
    (stdComplexGaussian : Measure ℂ).map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure 1 := by
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hm : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  have hcomp :
      (stdComplexGaussian : Measure ℂ).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
        ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
          (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by
    rw [coe_stdComplexGaussian, stdComplexGaussianMeasure_def,
      Measure.map_map hm Complex.equivRealProdCLM.symm.continuous.measurable]
    congr 1
    exact funext norm_sq_equivRealProdCLM_symm
  rw [hcomp, ← (measurePreserving_finTwoArrow (gaussianReal 0 (1 / 2 : ℝ≥0))).map_eq,
    Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable]
  have hsum :
      ((fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) ∘ MeasurableEquiv.finTwoArrow) =
        fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2 := funext fun y ↦ by
    simp [Fin.sum_univ_two]
  rw [hsum, TauCeti.Probability.map_sum_sq_pi_gaussianReal (1 / 2 : ℝ≥0),
    Fintype.card_fin, Nat.cast_ofNat, TauCeti.Probability.chiSquaredMeasure_two,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    TauCeti.Probability.expMeasure_map_const_mul hhalf_pos, div_self hhalf_pos.ne']

/-- The unit-rate exponential distribution `expMeasure 1` packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def expOneProbMeasure : ProbabilityMeasure ℝ :=
  ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩

lemma expOneProbMeasure_def :
    expOneProbMeasure = ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ :=
  rfl

@[simp]
lemma coe_expOneProbMeasure : (expOneProbMeasure : Measure ℝ) = expMeasure 1 :=
  rfl

private lemma tendsto_torusLaw_comp {N : ℕ → ℕ} {d : ∀ n, Fin (N n) → ℝ}
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    {g : ℂ → ℝ} (hg : Continuous g) {μ : ProbabilityMeasure ℝ}
    (hmap_eq : (stdComplexGaussian : Measure ℂ).map g = (μ : Measure ℝ)) :
    Tendsto
      (fun n ↦ torusLaw (fun θ ↦ g (torusRescaledWalk (d n) θ))
        (hg.comp (continuous_torusRescaledWalk (d n))).measurable)
      atTop (𝓝 μ) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (thm_CLT_lyapunovplus d hd hlyap) hg
  have hlim : stdComplexGaussian.map g = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa [ProbabilityMeasure.toMeasure_map] using hmap_eq
  rw [hlim] at hmap
  refine hmap.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map, coe_torusLaw, coe_torusLaw,
    Measure.map_map hg.measurable (continuous_torusRescaledWalk (d n)).measurable]
  rfl

/-- Under the Lyapunov condition, the torus pushforward laws of the squared modulus
`‖torusRescaledWalk (d n) θ‖ ^ 2` converge weakly to `expOneProbMeasure`. -/
theorem tendsto_torusLaw_norm_sq_expOne {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ torusLaw (fun θ ↦ ‖torusRescaledWalk (d n) θ‖ ^ 2)
        ((continuous_torusRescaledWalk (d n)).norm.pow 2).measurable)
      atTop (𝓝 expOneProbMeasure) :=
  tendsto_torusLaw_comp hd hlyap (continuous_norm.pow 2) map_norm_sq_stdComplexGaussian

/-! ### Consequence (i): Moments of the squared modulus and asymptotic convergence to `q!` -/

/-- The `2q`-th norm moment of `stdComplexGaussian` equals `q !`. -/
theorem integral_norm_pow_two_mul_stdComplexGaussian (q : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * q) ∂(stdComplexGaussian : Measure ℂ) = (q ! : ℝ) := by
  have hpow : (fun z : ℂ ↦ ‖z‖ ^ (2 * q)) = fun z : ℂ ↦ (‖z‖ ^ 2) ^ q :=
    funext fun z ↦ pow_mul ‖z‖ 2 q
  rw [hpow, ← integral_map (f := fun x : ℝ ↦ x ^ q)
      (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2)).aemeasurable (by fun_prop),
    map_norm_sq_stdComplexGaussian, TauCeti.Probability.integral_pow_expMeasure one_pos q,
    one_pow, div_one]

private lemma exists_linearIndependent_rat :
    ∀ N : ℕ, ∃ E : Fin N → ℝ, LinearIndependent ℚ E
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | N + 1 => by
    obtain ⟨E, hE⟩ := exists_linearIndependent_rat N
    let S : Set ℝ := Set.range (fun c : Fin N → ℚ ↦ ∑ i : Fin N, (c i : ℝ) * E i)
    have hnot : ∃ x : ℝ, x ∉ S := by
      by_contra hall
      push Not at hall
      have hc : Countable ℝ := Set.countable_univ_iff.mp
        (Set.eq_univ_of_forall hall ▸ Set.countable_range _)
      exact not_uncountable (α := ℝ) inferInstance
    obtain ⟨x, hx⟩ := hnot
    refine ⟨Fin.snoc E x, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Rat.smul_def] at hc
    have hc_last : c (Fin.last N) = 0 := by
      by_contra hne0
      have hne0R : (c (Fin.last N) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne0
      refine hx ⟨fun i ↦ -(c i.castSucc / c (Fin.last N)), ?_⟩
      apply eq_of_sub_eq_zero
      dsimp only
      have hsum :
          ∑ i : Fin N, ((-(c i.castSucc / c (Fin.last N)) : ℚ) : ℝ) * E i =
            -((c (Fin.last N) : ℝ)⁻¹ * ∑ i : Fin N, (c i.castSucc : ℝ) * E i) := by
        simp only [Rat.cast_neg, Rat.cast_div, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hlin : ∑ i : Fin N, (c i.castSucc : ℝ) * E i = -(c (Fin.last N) : ℝ) * x := by
        linarith
      rw [hsum, hlin]
      field_simp [hne0R]
      ring
    rw [hc_last, Rat.cast_zero, zero_mul, add_zero] at hc
    have h0 := Fintype.linearIndependent_iff.mp hE (fun i ↦ c i.castSucc)
      (by simpa [Rat.smul_def] using hc)
    exact Fin.lastCases hc_last (fun i ↦ h0 i)

/-- Exact `2q`-th norm moment of the unrescaled torus walk `torusWalk d`. -/
theorem integral_torusWalk_norm_pow_two_mul {N : ℕ} (d : Fin N → ℝ) (q : ℕ) :
    ∫ θ : UnitAddTorus (Fin N), ‖torusWalk d θ‖ ^ (2 * q) ∂(torusHaarMeasure N) =
      exactSffMoment d q := by
  obtain ⟨E, hE⟩ := exists_linearIndependent_rat N
  let F : C(UnitAddTorus (Fin N), ℝ) :=
    ⟨fun θ ↦ ‖torusWalk d θ‖ ^ (2 * q), (continuous_torusWalk d).norm.pow (2 * q)⟩
  have h1 := hasTimeAvg_continuous_torusFlow_real hE F
  have h2 := thm_moments_formula (d := d)
    (isNonDegenerateAtOrder_of_linearIndependent hE q) le_rfl
  rw [show (fun t : ℝ ↦ F (torusFlow E t)) = fun t : ℝ ↦ sff d E t ^ q from
    funext fun t ↦ by simp only [F, ContinuousMap.coe_mk, torusWalk_torusFlow, sff_def, pow_mul]]
    at h1
  exact h1.unique h2

/-- Under the Lyapunov condition, the `2q`-th norm moment of the rescaled torus walk converges to
`q !` for every `q : ℕ`. -/
theorem tendsto_integral_torusRescaledWalk_norm_pow_two_mul
    {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (q : ℕ) :
    Tendsto
      (fun n ↦ ∫ θ : UnitAddTorus (Fin (N n)),
        ‖torusRescaledWalk (d n) θ‖ ^ (2 * q) ∂(torusHaarMeasure (N n)))
      atTop (𝓝 (q ! : ℝ)) := by
  have hd' : ∀ n, 0 < weightPowerSum (d n) 1 := fun n ↦ by rw [weightPowerSum_one]; exact hd n
  have heq : ∀ n : ℕ,
      (∫ θ : UnitAddTorus (Fin (N n)),
          ‖torusRescaledWalk (d n) θ‖ ^ (2 * q) ∂(torusHaarMeasure (N n))) =
        exactSffMoment (d n) q / (weightPowerSum (d n) 1) ^ q := fun n ↦ by
    have hnorm : ∀ θ : UnitAddTorus (Fin (N n)),
        ‖torusRescaledWalk (d n) θ‖ ^ (2 * q) =
          ((weightPowerSum (d n) 1) ^ q)⁻¹ * ‖torusWalk (d n) θ‖ ^ (2 * q) := fun θ ↦ by
      rw [torusRescaledWalk_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (walkScale_nonneg (d n)), mul_pow, inv_pow,
        show walkScale (d n) ^ (2 * q) = (weightPowerSum (d n) 1) ^ q by
          rw [pow_mul, walkScale_sq, weightPowerSum_one]]
    simp_rw [hnorm, integral_const_mul, integral_torusWalk_norm_pow_two_mul, div_eq_inv_mul]
  simp_rw [heq]
  exact tendsto_exactSffMoment_div_pow_factorial d hd' hlyap q

/-- Under `q`-order spectral non-degeneracy and the Lyapunov condition, the infinite time average
of `‖rescaledWalk (d n) (E n) t‖ ^ (2 * q)` equals `exactSffMoment (d n) q / X_1^q` for every `n`
and converges to `q !` as `n → ∞`. -/
theorem tendsto_timeAvg_rescaledWalk_norm_pow_two_mul
    {N : ℕ → ℕ} (d E : ∀ n, Fin (N n) → ℝ) {q : ℕ}
    (hnd : ∀ n, IsNonDegenerateAtOrder (E n) q)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ r > 1, Tendsto (fun n ↦ lyapunovRatio (d n) r) atTop (𝓝 0)) :
    (∀ n, HasTimeAvg (fun t : ℝ ↦ ‖rescaledWalk (d n) (E n) t‖ ^ (2 * q))
        (exactSffMoment (d n) q / (weightPowerSum (d n) 1) ^ q)) ∧
      Tendsto (fun n ↦ timeAvg (fun t : ℝ ↦ ‖rescaledWalk (d n) (E n) t‖ ^ (2 * q)))
        atTop (𝓝 (q ! : ℝ)) := by
  have hd' : ∀ n, 0 < weightPowerSum (d n) 1 := fun n ↦ by rw [weightPowerSum_one]; exact hd n
  have havg : ∀ n, HasTimeAvg (fun t : ℝ ↦ ‖rescaledWalk (d n) (E n) t‖ ^ (2 * q))
      (exactSffMoment (d n) q / (weightPowerSum (d n) 1) ^ q) := fun n ↦ by
    have hsmul := (thm_moments_formula (d := d n) (hnd n) le_rfl).smul
      (((weightPowerSum (d n) 1) ^ q)⁻¹)
    have hfun : (fun t : ℝ ↦ ((weightPowerSum (d n) 1) ^ q)⁻¹ • sff (d n) (E n) t ^ q) =
        fun t : ℝ ↦ ‖rescaledWalk (d n) (E n) t‖ ^ (2 * q) := funext fun t ↦ by
      rw [rescaledWalk_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (walkScale_nonneg (d n)), mul_pow, inv_pow, pow_mul, pow_mul,
        walkScale_sq, weightPowerSum_one, sff_def, smul_eq_mul]
    rw [hfun, smul_eq_mul, ← div_eq_inv_mul] at hsmul
    exact hsmul
  refine ⟨havg, ?_⟩
  simp_rw [fun n ↦ (havg n).timeAvg_eq]
  exact tendsto_exactSffMoment_div_pow_factorial d hd' hlyap q

/-! ### Consequence (iii): Rayleigh distribution for the modulus -/

/-- At scale `σ = 1 / √2`, `ProbabilityTheory.rayleighPDFReal (1 / √2) r` equals
`2 r exp (-r^2)` for `r > 0`. -/
theorem rayleighPDFReal_inv_sqrt_two {r : ℝ} (hr : 0 < r) :
    rayleighPDFReal (1 / Real.sqrt 2) r = 2 * r * Real.exp (-r ^ 2) := by
  have hσ : (0 : ℝ) < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  rw [rayleighPDFReal_of_pos hσ hr, hsq]
  ring_nf

private lemma rayleighMeasure_inv_sqrt_two_eq_map_sqrt_expMeasure :
    rayleighMeasure (1 / Real.sqrt 2) = (expMeasure 1).map Real.sqrt := by
  have hσ : (0 : ℝ) < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hvar : 2 * (1 / Real.sqrt 2) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hsq := rayleighMeasure_map_sq hσ
  rw [hvar, inv_one] at hsq
  rw [← hsq, Measure.map_map Real.continuous_sqrt.measurable (continuous_pow 2).measurable]
  have hae : (Real.sqrt ∘ fun r : ℝ ↦ r ^ 2) =ᵐ[rayleighMeasure (1 / Real.sqrt 2)] id :=
    (ae_pos_rayleighMeasure hσ).mono fun r hr ↦ Real.sqrt_sq hr.le
  rw [Measure.map_congr hae, Measure.map_id]

/-- The modulus `‖z‖` of `stdComplexGaussian` follows `rayleighMeasure (1 / √2)`. -/
theorem map_norm_stdComplexGaussian :
    (stdComplexGaussian : Measure ℂ).map (fun z : ℂ ↦ ‖z‖) =
      rayleighMeasure (1 / Real.sqrt 2) := by
  have hfn : (fun z : ℂ ↦ ‖z‖) = Real.sqrt ∘ (fun z : ℂ ↦ ‖z‖ ^ 2) :=
    funext fun z ↦ (Real.sqrt_sq (norm_nonneg z)).symm
  rw [hfn, ← Measure.map_map Real.continuous_sqrt.measurable
      (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2)),
    map_norm_sq_stdComplexGaussian, rayleighMeasure_inv_sqrt_two_eq_map_sqrt_expMeasure]

/-- Under the Lyapunov condition, the torus pushforward laws of `‖torusRescaledWalk (d n) θ‖`
converge weakly to `rayleighProbabilityMeasure (1 / √2)`. -/
theorem tendsto_torusLaw_norm_rayleigh {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ torusLaw (fun θ ↦ ‖torusRescaledWalk (d n) θ‖)
        (continuous_torusRescaledWalk (d n)).norm.measurable)
      atTop
      (𝓝 (rayleighProbabilityMeasure (1 / Real.sqrt 2)
        (one_div_pos.mpr (Real.sqrt_pos.mpr two_pos)))) :=
  tendsto_torusLaw_comp hd hlyap continuous_norm <| by
    simpa only [coe_rayleighProbabilityMeasure] using map_norm_stdComplexGaussian

/-- All real-power norm moments `E[‖z‖ ^ q]` (`q > -2`) under `stdComplexGaussian` equal
`Real.Gamma (1 + q / 2)`. -/
theorem integral_norm_rpow_stdComplexGaussian {q : ℝ} (hq : -2 < q) :
    ∫ z : ℂ, ‖z‖ ^ q ∂(stdComplexGaussian : Measure ℂ) = Real.Gamma (1 + q / 2) := by
  have hσ : (0 : ℝ) < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hmul : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
    mul_one_div_cancel (Real.sqrt_ne_zero'.mpr two_pos)
  have hg : AEStronglyMeasurable (fun r : ℝ ↦ r ^ q)
      ((stdComplexGaussian : Measure ℂ).map (fun z : ℂ ↦ ‖z‖)) :=
    (by fun_prop : Measurable (fun r : ℝ ↦ r ^ q)).aestronglyMeasurable
  rw [← integral_map continuous_norm.measurable.aemeasurable hg, map_norm_stdComplexGaussian,
    integral_rpow_rayleighMeasure hσ hq, hmul, Real.one_rpow, one_mul]

/-! ### Consequence (iv): Unscaled Gaussian and exponential density scaling -/

/-- The standard isotropic complex Gaussian measure `stdComplexGaussianMeasure` has Lebesgue
density `π⁻¹ exp (-‖z‖²)` on `ℂ`. -/
theorem stdComplexGaussianMeasure_eq_withDensity :
    stdComplexGaussianMeasure =
      (volume : Measure ℂ).withDensity
        (fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) := by
  have hprod :
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) =
        (volume : Measure (ℝ × ℝ)).withDensity
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
      prod_withDensity (measurable_gaussianPDF 0 (1 / 2)) (measurable_gaussianPDF 0 (1 / 2))]
    refine withDensity_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have h1d : ∀ x : ℝ, gaussianPDFReal 0 (1 / 2 : ℝ≥0) x =
        (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := fun x ↦ by
      rw [gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
        show -(x ^ 2) / (2 * (1 / 2 : ℝ)) = -x ^ 2 by ring]
    rw [gaussianPDF_def]; dsimp only
    rw [h1d p.1, h1d p.2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (Real.sqrt Real.pi)⁻¹ * Real.exp (-p.1 ^ 2) *
          ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.2 ^ 2)) =
        ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)) by ring,
      ← mul_inv, Real.mul_self_sqrt Real.pi_nonneg, ← Real.exp_add]
    congr 2; ring
  rw [stdComplexGaussianMeasure_def, hprod]
  let e : (ℝ × ℝ) ≃ᵐ ℂ := Complex.measurableEquivRealProd.symm
  have he : (e : ℝ × ℝ → ℂ) = Complex.equivRealProdCLM.symm := rfl
  rw [← he, e.map_withDensity, Complex.volume_preserving_equiv_real_prod.symm.map_eq]
  refine withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hesymm : ∀ y : ℂ, e.symm y = Complex.equivRealProdCLM y := fun _ ↦ rfl
  simp_rw [hesymm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.equivRealProdCLM_apply]
  congr 3; ring

/-- Rescaling `stdComplexGaussian` by `σ > 0` yields the complex Gaussian measure with density
`(π σ²)⁻¹ exp (-‖z‖² / σ²)` with respect to Lebesgue measure on `ℂ`. -/
theorem map_mul_stdComplexGaussian_eq_withDensity {σ : ℝ} (hσ : 0 < σ) :
    ((stdComplexGaussian : Measure ℂ).map (fun y : ℂ ↦ (σ : ℂ) * y)) =
      (volume : Measure ℂ).withDensity
        (fun z : ℂ ↦ ENNReal.ofReal ((Real.pi * σ ^ 2)⁻¹ * Real.exp (-(‖z‖ ^ 2 / σ ^ 2)))) := by
  have hsig : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  let A : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun y ↦ (σ : ℂ) * y
      invFun := fun y ↦ (σ : ℂ)⁻¹ * y
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c y ↦ by simp [Complex.real_smul]; ring
      left_inv := fun y ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hsig, one_mul]
      right_inv := fun y ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hsig, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  rw [coe_stdComplexGaussian, stdComplexGaussianMeasure_eq_withDensity,
    show (fun y : ℂ ↦ (σ : ℂ) * y) = fun y : ℂ ↦ (0 : ℂ) + A y from funext fun y ↦ by simp [A],
    Measure.map_affine_withDensity (volume : Measure ℂ) A 0]
  have hAlin : (A : ℂ →ₗ[ℝ] ℂ) = σ • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
    ext y; simp [A, Complex.real_smul]
  have hdet : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = σ ^ 2 := by
    rw [hAlin, LinearMap.det_smul, LinearMap.det_id, mul_one, Complex.finrank_real_complex]
  refine withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hnorm : ‖A.symm (z - 0)‖ ^ 2 = ‖z‖ ^ 2 / σ ^ 2 := by
    change ‖(σ : ℂ)⁻¹ * (z - 0)‖ ^ 2 = ‖z‖ ^ 2 / σ ^ 2
    rw [sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hσ, mul_pow, inv_pow, div_eq_inv_mul]
  dsimp only
  rw [hdet, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ)), hnorm,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg σ))]
  congr 1; rw [mul_inv, ← mul_assoc, mul_comm (σ ^ 2)⁻¹ Real.pi⁻¹]

/-- The squared modulus `‖σ Y‖ ^ 2` of the `σ`-rescaled standard complex Gaussian follows
`expMeasure (σ ^ 2)⁻¹`. -/
theorem map_norm_sq_mul_stdComplexGaussian {σ : ℝ} (hσ : 0 < σ) :
    ((stdComplexGaussian : Measure ℂ).map (fun y : ℂ ↦ ‖(σ : ℂ) * y‖ ^ 2)) =
      expMeasure (σ ^ 2)⁻¹ := by
  have hcomp : (fun y : ℂ ↦ ‖(σ : ℂ) * y‖ ^ 2) = (σ ^ 2 * ·) ∘ (fun y : ℂ ↦ ‖y‖ ^ 2) :=
    funext fun y ↦ by
      simp only [Function.comp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hσ, mul_pow]
  rw [hcomp, ← Measure.map_map (continuous_const_mul (σ ^ 2)).measurable
      (by fun_prop : Measurable (fun y : ℂ ↦ ‖y‖ ^ 2)),
    map_norm_sq_stdComplexGaussian,
    TauCeti.Probability.expMeasure_map_const_mul (sq_pos_of_pos hσ), one_div]

/-! ### Consequence (v): Equal-weight walk `d_j = 1` -/

/-- Root-mean-square scale of the `n`-step equal-weight walk equals `√n`. -/
theorem walkScale_const_one (n : ℕ) :
    walkScale (fun _ : Fin n ↦ (1 : ℝ)) = Real.sqrt n := by
  rw [walkScale_def]; simp

/-- Squared scale of the `n`-step equal-weight walk equals `n`. -/
theorem walkScale_const_one_sq (n : ℕ) :
    walkScale (fun _ : Fin n ↦ (1 : ℝ)) ^ 2 = n := by
  rw [walkScale_sq]; simp

/-- Exact Lyapunov ratio `R_q^n = n ^ (-(q - 1))` for equal weights `d_j = 1` (`0 < n`). -/
theorem lyapunovRatio_const_one {n : ℕ} (hn : 0 < n) (q : ℝ) :
    lyapunovRatio (fun _ : Fin n ↦ (1 : ℝ)) q = (n : ℝ) ^ (-(q - 1)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lyapunovRatio_def]
  simp only [one_pow, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  nth_rw 1 [← Real.rpow_one (n : ℝ)]
  rw [div_eq_mul_inv, ← Real.rpow_neg hnR.le, ← Real.rpow_add hnR]
  congr 1; ring

/-- For every `q > 1`, the equal-weight Lyapunov ratio vanishes as `n → ∞`. -/
theorem tendsto_lyapunovRatio_const_one {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ lyapunovRatio (fun _ : Fin (n + 1) ↦ (1 : ℝ)) q) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ lyapunovRatio (fun _ : Fin (n + 1) ↦ (1 : ℝ)) q) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(q - 1)) from
    funext fun n ↦ lyapunovRatio_const_one (Nat.succ_pos n) q]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- Rescaled equal-weight torus walks converge weakly to `stdComplexGaussian`. -/
theorem tendsto_torusLaw_const_one_stdComplexGaussian :
    Tendsto
      (fun n : ℕ ↦
        torusLaw (torusRescaledWalk (fun _ : Fin (n + 1) ↦ (1 : ℝ)))
          (continuous_torusRescaledWalk _).measurable)
      atTop (𝓝 stdComplexGaussian) :=
  thm_CLT_lyapunovplus (fun _ _ ↦ (1 : ℝ))
    (fun n ↦ by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      positivity)
    ⟨2, by norm_num, tendsto_lyapunovRatio_const_one (by norm_num)⟩

/-! ### Lyapunov violation examples: (a) finitely many active weights and (b) power-law weights -/

/-- General lower bound for finitely supported weights: if at most `M` weights are nonzero
and the total squared mass is positive, then `M ^ (1 - q) ≤ lyapunovRatio d q` for `1 ≤ q`. -/
theorem lyapunovRatio_ge_of_card_support_le {N M : ℕ} (d : Fin N → ℝ)
    (hd : 0 < ∑ j : Fin N, d j ^ 2)
    (hcard : (Finset.univ.filter fun j : Fin N ↦ d j ≠ 0).card ≤ M)
    {q : ℝ} (hq : 1 ≤ q) :
    (M : ℝ) ^ (1 - q) ≤ lyapunovRatio d q := by
  classical
  set S : ℝ := ∑ j : Fin N, d j ^ 2
  set supp : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ d j ≠ 0
  have hsupp_pos : 0 < supp.card := by
    by_contra h0
    simp only [supp, Nat.not_lt, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_not] at h0
    exact hd.ne' (Finset.sum_eq_zero fun j _ ↦ by rw [h0 (x := j), sq, mul_zero])
  have hk_pos : (0 : ℝ) < supp.card := Nat.cast_pos.mpr hsupp_pos
  have hsum_supp : ∑ j ∈ supp, d j ^ 2 = S := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hw_nn : ∀ j ∈ supp, (0 : ℝ) ≤ (supp.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hk_pos.le
  have hw_sum : ∑ _j ∈ supp, (supp.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have hjensen := (convexOn_rpow hq).map_sum_le hw_nn hw_sum
    (fun j _ ↦ div_nonneg (sq_nonneg (d j)) hd.le)
  have hlhs : (∑ j ∈ supp, (supp.card : ℝ)⁻¹ • (d j ^ 2 / S)) ^ q = (supp.card : ℝ) ^ (-q) := by
    rw [show ∑ j ∈ supp, (supp.card : ℝ)⁻¹ • (d j ^ 2 / S) =
        (supp.card : ℝ)⁻¹ * ((∑ j ∈ supp, d j ^ 2) / S) by
      simp only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_div],
      hsum_supp, div_self hd.ne', mul_one, Real.inv_rpow hk_pos.le, Real.rpow_neg hk_pos.le]
  have hrhs : ∑ j ∈ supp, (supp.card : ℝ)⁻¹ • (d j ^ 2 / S) ^ q ≤
      (supp.card : ℝ)⁻¹ * lyapunovRatio d q := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk_pos.le)
    dsimp only [S]
    rw [lyapunovRatio_def, Finset.sum_div]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
      Real.rpow_nonneg (div_nonneg (sq_nonneg _) hd.le) q).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ Real.div_rpow (sq_nonneg (d j)) hd.le q
  have hmul := mul_le_mul_of_nonneg_left (hlhs ▸ hjensen.trans hrhs) hk_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul,
    ← show (supp.card : ℝ) ^ (1 - q) = (supp.card : ℝ) * (supp.card : ℝ) ^ (-q) by
      conv_lhs => rw [show (1 - q : ℝ) = 1 + (-q) by ring, Real.rpow_add hk_pos, Real.rpow_one]]
    at hmul
  exact (Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast hcard) (sub_nonpos.mpr hq)).trans
    hmul

/-- Weights with `M` active components equal to `c` followed by `n` zero components. -/
def sparseWeights (M n : ℕ) (c : ℝ) : Fin (M + n) → ℝ :=
  fun j ↦ if (j : ℕ) < M then c else 0

lemma sparseWeights_def (M n : ℕ) (c : ℝ) (j : Fin (M + n)) :
    sparseWeights M n c j = if (j : ℕ) < M then c else 0 :=
  rfl

private lemma sum_ite_lt_add (M n : ℕ) (a : ℝ) :
    ∑ j : Fin (M + n), (if (j : ℕ) < M then a else 0) = (M : ℝ) * a := by
  rw [Fin.sum_univ_add]
  have h1 : ∑ j : Fin M, (if ((Fin.castAdd n j : Fin (M + n)) : ℕ) < M then a else 0) =
      (M : ℝ) * a := by simp
  have h2 : ∑ j : Fin n, (if ((Fin.natAdd M j : Fin (M + n)) : ℕ) < M then a else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp only [Fin.val_natAdd]; split_ifs with h <;> [omega; rfl]
  rw [h1, h2, add_zero]

/-- Total squared weight of `sparseWeights M n c` equals `M * c ^ 2`. -/
lemma sum_sq_sparseWeights (M n : ℕ) (c : ℝ) :
    ∑ j : Fin (M + n), sparseWeights M n c j ^ 2 = (M : ℝ) * c ^ 2 := by
  simp_rw [sparseWeights_def, apply_ite (· ^ 2), zero_pow two_ne_zero]
  exact sum_ite_lt_add M n (c ^ 2)

/-- For `M > 0`, `c ≠ 0`, and `q ≠ 0`, the Lyapunov ratio of `sparseWeights M n c` is constant in
`n` and equals `M ^ (1 - q)`. -/
theorem lyapunovRatio_sparseWeights {M : ℕ} (hM : 0 < M) (n : ℕ) {c : ℝ} (hc : c ≠ 0)
    {q : ℝ} (hq : q ≠ 0) :
    lyapunovRatio (sparseWeights M n c) q = (M : ℝ) ^ (1 - q) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hnum : ∑ j : Fin (M + n), (sparseWeights M n c j ^ 2) ^ q =
      (M : ℝ) * (c ^ 2) ^ q := by
    simp_rw [sparseWeights_def, apply_ite (fun x : ℝ ↦ (x ^ 2) ^ q),
      zero_pow two_ne_zero, Real.zero_rpow hq]
    exact sum_ite_lt_add M n ((c ^ 2) ^ q)
  rw [lyapunovRatio_def, hnum, sum_sq_sparseWeights,
    Real.mul_rpow hM_pos.le hc2_pos.le,
    mul_div_mul_right _ _ (Real.rpow_pos_of_pos hc2_pos q).ne']
  nth_rw 1 [← Real.rpow_one (M : ℝ)]
  rw [div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, ← Real.rpow_add hM_pos, sub_eq_add_neg]

/-- The sparse-weight sequence `sparseWeights M n c` (`0 < M`, `c ≠ 0`) violates the Lyapunov
condition, and its rescaled torus walks do not converge weakly to any Gaussian distribution on
`ℂ`. -/
theorem not_tendsto_isGaussian_sparseWeights {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : c ≠ 0)
    (μ : ProbabilityMeasure ℂ) (hG : IsGaussian (μ : Measure ℂ)) :
    ¬ Tendsto
      (fun n ↦ torusLaw (torusRescaledWalk (sparseWeights M n c))
        (continuous_torusRescaledWalk _).measurable)
      atTop (𝓝 μ) := by
  have hd : ∀ n, 0 < ∑ j : Fin (M + n), sparseWeights M n c j ^ 2 := fun n ↦ by
    rw [sum_sq_sparseWeights]; exact mul_pos (Nat.cast_pos.mpr hM) (sq_pos_of_ne_zero hc)
  have hnot : ¬ ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (sparseWeights M n c) q) atTop (𝓝 0) := by
    rintro ⟨q, hq, hlim⟩
    rw [show (fun n ↦ lyapunovRatio (sparseWeights M n c) q) = fun _ ↦ (M : ℝ) ^ (1 - q) from
      funext fun n ↦ lyapunovRatio_sparseWeights hM n hc (by linarith)] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) (1 - q)).ne' heq.symm
  exact not_tendsto_isGaussian_of_not_lyapunov (fun n ↦ sparseWeights M n c) hd hnot μ hG

/-- Power-law weights `d_j = ((j + 1) / (n + 1)) ^ (-α)` for `j : Fin (n + 1)`. -/
noncomputable def powerLawWeights (α : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun j ↦ (((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ (-α)

lemma powerLawWeights_def (α : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    powerLawWeights α n j = (((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ^ (-α) :=
  rfl

private lemma hasSum_nat_add_one_rpow_neg_eq_riemannZeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-s)) (riemannZeta (s : ℂ)).re := by
  have hsumm1 : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-s)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)).congr fun j ↦ by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  have hC : HasSum (fun j : ℕ ↦ ((((j : ℝ) + 1) ^ (-s) : ℝ) : ℂ))
      ((∑' j : ℕ, ((j : ℝ) + 1) ^ (-s) : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum hsumm1.hasSum
  have hterm : (fun j : ℕ ↦ ((((j : ℝ) + 1) ^ (-s) : ℝ) : ℂ)) =
      fun j : ℕ ↦ (1 : ℂ) / ((j : ℂ) + 1) ^ (s : ℂ) := funext fun j ↦ by
    rw [Real.rpow_neg (by positivity), ← one_div, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_cpow (by positivity) s, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
  rw [hterm] at hC
  have hre : ((∑' j : ℕ, ((j : ℝ) + 1) ^ (-s) : ℝ) : ℂ) = riemannZeta (s : ℂ) := by
    rw [← hC.tsum_eq, zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  rw [← show ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s) = (riemannZeta (s : ℂ)).re by
    simpa using congrArg Complex.re hre]
  exact hsumm1.hasSum

private lemma riemannZeta_ofReal_re_ge_one {s : ℝ} (hs : 1 < s) :
    1 ≤ (riemannZeta (s : ℂ)).re := by
  simpa using le_hasSum (hasSum_nat_add_one_rpow_neg_eq_riemannZeta hs) 0
    fun j _ ↦ Real.rpow_nonneg (by positivity) _

private lemma lyapunovRatio_powerLawWeights (α : ℝ) (n : ℕ) (q : ℝ) :
    lyapunovRatio (powerLawWeights α n) q =
      (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (-(2 * q * α))) /
        (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (-(2 * α))) ^ q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : ∀ j : Fin (n + 1),
      powerLawWeights α n j ^ 2 =
        ((n : ℝ) + 1) ^ (2 * α) * (((j : ℕ) : ℝ) + 1) ^ (-(2 * α)) := fun j ↦ by
    have hj_pos : (0 : ℝ) < ((j : ℕ) : ℝ) + 1 := by positivity
    have hpow2 : (-α) * (2 : ℕ) = -(2 * α) := by push_cast; ring
    rw [powerLawWeights_def, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (div_nonneg hj_pos.le hn_pos.le), hpow2,
      Real.div_rpow hj_pos.le hn_pos.le, Real.rpow_neg hj_pos.le,
      Real.rpow_neg hn_pos.le, div_inv_eq_mul, mul_comm]
  have hsq_q : ∀ j : Fin (n + 1),
      (powerLawWeights α n j ^ 2) ^ q =
        ((n : ℝ) + 1) ^ (2 * q * α) * (((j : ℕ) : ℝ) + 1) ^ (-(2 * q * α)) := fun j ↦ by
    have hj_pos : (0 : ℝ) < ((j : ℕ) : ℝ) + 1 := by positivity
    rw [hsq j, Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hj_pos.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hj_pos.le]
    congr 2 <;> ring
  have hnum : ∑ j : Fin (n + 1), (powerLawWeights α n j ^ 2) ^ q =
      ((n : ℝ) + 1) ^ (2 * q * α) *
        ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (-(2 * q * α)) := by
    simp_rw [hsq_q, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(2 * q * α)))]
  have hden : (∑ j : Fin (n + 1), powerLawWeights α n j ^ 2) ^ q =
      ((n : ℝ) + 1) ^ (2 * q * α) *
        (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (-(2 * α))) ^ q := by
    simp_rw [hsq, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(2 * α)))]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (-(2 * α)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hsum_nn, ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  rw [lyapunovRatio_def, hnum, hden,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hn_pos (2 * q * α)).ne']

/-- For `α > 1 / 2` and `q > 1`, the Lyapunov ratios of the power-law weights `powerLawWeights α`
converge to `ζ(2 q α) / ζ(2 α) ^ q`. -/
theorem tendsto_lyapunovRatio_powerLaw {α q : ℝ} (hα : 1 / 2 < α) (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ lyapunovRatio (powerLawWeights α n) q) atTop
      (𝓝 ((riemannZeta ((2 * q * α : ℝ) : ℂ)).re /
        ((riemannZeta ((2 * α : ℝ) : ℂ)).re) ^ q)) := by
  have h2α : 1 < 2 * α := by linarith
  have h2qα : 1 < 2 * q * α := by nlinarith
  have hnum := (hasSum_nat_add_one_rpow_neg_eq_riemannZeta h2qα).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hden_base := (hasSum_nat_add_one_rpow_neg_eq_riemannZeta h2α).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hden_pos : 0 < (riemannZeta ((2 * α : ℝ) : ℂ)).re :=
    lt_of_lt_of_le zero_lt_one (riemannZeta_ofReal_re_ge_one h2α)
  have hden := (Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousAt.tendsto.comp
    hden_base
  simp_rw [lyapunovRatio_powerLawWeights]
  exact hnum.div hden (Real.rpow_pos_of_pos hden_pos q).ne'

/-- For `α > 1 / 2` and `q > 1`, the limiting zeta ratio `ζ(2 q α) / ζ(2 α) ^ q` is strictly
positive. -/
lemma powerLaw_zeta_ratio_pos {α q : ℝ} (hα : 1 / 2 < α) (hq : 1 < q) :
    0 < (riemannZeta ((2 * q * α : ℝ) : ℂ)).re / ((riemannZeta ((2 * α : ℝ) : ℂ)).re) ^ q :=
  div_pos (lt_of_lt_of_le zero_lt_one (riemannZeta_ofReal_re_ge_one (by nlinarith)))
    (Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (riemannZeta_ofReal_re_ge_one (by linarith))) q)

/-- For `α > 1 / 2`, the power-law weights `powerLawWeights α` violate the Lyapunov condition, and
their rescaled torus walks do not converge weakly to any Gaussian distribution on `ℂ`. -/
theorem not_tendsto_isGaussian_powerLaw {α : ℝ} (hα : 1 / 2 < α)
    (μ : ProbabilityMeasure ℂ) (hG : IsGaussian (μ : Measure ℂ)) :
    ¬ Tendsto
      (fun n ↦ torusLaw (torusRescaledWalk (powerLawWeights α n))
        (continuous_torusRescaledWalk _).measurable)
      atTop (𝓝 μ) := by
  have hd : ∀ n, 0 < ∑ j : Fin (n + 1), powerLawWeights α n j ^ 2 := fun n ↦ by
    refine Finset.sum_pos (fun j _ ↦ sq_pos_of_pos ?_) Finset.univ_nonempty
    rw [powerLawWeights_def]; exact Real.rpow_pos_of_pos (by positivity) _
  have hnot : ¬ ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (powerLawWeights α n) q) atTop (𝓝 0) := by
    rintro ⟨q, hq, hlim⟩
    have heq := tendsto_nhds_unique hlim (tendsto_lyapunovRatio_powerLaw hα hq)
    exact (powerLaw_zeta_ratio_pos hα hq).ne' heq.symm
  exact not_tendsto_isGaussian_of_not_lyapunov (powerLawWeights α) hd hnot μ hG

end Papers.arxiv_2505_05199
