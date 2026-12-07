module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Juan Felipe Gomez, Shahab
   Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar, "Optimizing Noise Distributions for
   Differential Privacy", arXiv:2504.14730 (v2), https://arxiv.org/abs/2504.14730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2504_14730.CostAndVariance

/-!
# Gaussian Initialization, Variance Bisection, and Optimal Gaussian Moments Accountant Order

This module formalizes the standard normal CDF $\Phi$, symmetric Gaussian bin-mass initialization
and variance bisection, the moments accountant objective in the Rényi order $\alpha$, the unique
optimal Gaussian order $\alpha^*$, and the Newton $\alpha$-update step of Gilani et al.
(`arXiv:2504.14730v2`).

## Main declarations

- `Papers.arxiv_2504_14730.stdNormalCDF`: standard normal CDF $\Phi$, with positivity, strict
  monotonicity, upper bound $< 1$, and reflection symmetry (`stdNormalCDF_neg`).
- `Papers.arxiv_2504_14730.gaussianInitWeights`, `isNormalizedWeights_gaussianInitWeights`:
  Gaussian bin-mass initialization vector $\mathbf{p}$ in $(0, 1)^{N+1}$ with normalization.
- `Papers.arxiv_2504_14730.NoiseDomainType`, `initNoiseVariance`, `bisectionStep`,
  `bisectionLoop`, `bisectionMidpoint`, `algInitWeights`: variance bisection and invariants.
- `Papers.arxiv_2504_14730.momentsAccountantAlphaObj`, `gaussianMomentsAccountant`,
  `optimalGaussianAlpha`, `newtonAlphaStep`: moments accountant soundness, unique optimal Gaussian
  order $\alpha^* > 1$, Hellinger shift formula, Newton fixed point, and non-vacuity witness.

## Source correspondence

From `main.tex` (`arXiv:2504.14730v2`):
- Notation $\Phi$ (`main.tex:231-232`): `stdNormalCDF`, `stdNormalCDF_pos`, `stdNormalCDF_lt_one`,
  `stdNormalCDF_strictMono`, `stdNormalCDF_neg`, `stdNormalCDF_zero`.
- Algorithm 2 (`alg:init`, `main.tex:539-593, 819-829`): `gaussianInitWeights`,
  `gaussianInitWeights_pos`, `gaussianInitWeights_lt_one`,
  `isNormalizedWeights_gaussianInitWeights`, `NoiseDomainType`, `initNoiseVariance`,
  `initNoiseVariance_continuous_eq_variance`, `initNoiseVariance_discrete_eq_variance`,
  `bisectionStep`, `bisectionLoop`, `bisectionMidpoint`, `algInitWeights`,
  `bisectionLoop_fst_nonneg`, `bisectionLoop_fst_lt_snd`, `bisectionLoop_snd_le`,
  `bisectionMidpoint_pos`, `bisectionLoop_width`, `algInitWeights_pos`, `algInitWeights_lt_one`,
  `isNormalizedWeights_algInitWeights`.
- Equation (27) (`def:f-mc`), optimal Gaussian $\alpha^*$ (`main.tex:615, 851-862`), and Newton
  step (`main.tex:652-658, 863`): `momentsAccountantAlphaObj`,
  `isEpsilonDeltaDP_pi_of_momentsAccountantAlphaObj`, `gaussianMomentsAccountant`,
  `optimalGaussianAlpha`, `optimalGaussianAlpha_gt_one`, `gaussianMomentsAccountant_sub_opt`,
  `gaussianMomentsAccountant_min`, `gaussianMomentsAccountant_eq_min_iff`,
  `deriv_gaussianMomentsAccountant_optimalGaussianAlpha`, `hellingerIntegral_gaussianReal_shift`,
  `isEpsilonDeltaDP_pi_gaussian_optimalAlpha`, `newtonAlphaStep`,
  `newtonAlphaStep_eq_self_of_deriv_eq_zero`, `newtonAlphaStep_quadratic`,
  `newtonAlphaStep_gaussianMomentsAccountant_opt`, `exists_gaussianInit_and_optimalAlpha_witness`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_14730

section StandardNormalCDF

/-- Cumulative distribution function $\Phi(x) = \mathbb{P}(Z \le x)$ of $\mathcal{N}(0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Unfolding formula for `stdNormalCDF`. -/
lemma stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

private lemma ofReal_stdNormalCDF (x : ℝ) :
    ENNReal.ofReal (stdNormalCDF x) = gaussianReal 0 1 (Iic x) := by
  have : IsProbabilityMeasure (gaussianReal 0 1) := instIsProbabilityMeasureGaussianReal 0 1
  rw [stdNormalCDF_def, ofReal_cdf]

private lemma gaussianReal_std_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Ioo a b) := by
  have hvol : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact pos_iff_ne_zero.mpr fun h0 ↦
    hvol (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h0)

/-- Strict positivity $0 < \Phi(x)$ for all $x \in \mathbb{R}$. -/
theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  rw [← ENNReal.ofReal_pos, ofReal_stdNormalCDF]
  exact (gaussianReal_std_Ioo_pos (sub_one_lt x)).trans_le (measure_mono fun _ hz ↦ hz.2.le)

/-- Strict monotonicity of the standard normal CDF: $x < y \implies \Phi(x) < \Phi(y)$. -/
theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF := fun x y hxy ↦ by
  have : IsProbabilityMeasure (gaussianReal 0 1) := instIsProbabilityMeasureGaussianReal 0 1
  have hdisj : Disjoint (Iic x) (Ioc x y) :=
    disjoint_left.mpr fun _ hzx hzy ↦ not_lt_of_ge hzx hzy.1
  have hpos : 0 < gaussianReal 0 1 (Ioc x y) :=
    (gaussianReal_std_Ioo_pos hxy).trans_le (measure_mono Ioo_subset_Ioc_self)
  refine (ENNReal.ofReal_lt_ofReal_iff (stdNormalCDF_pos y)).mp ?_
  rw [ofReal_stdNormalCDF, ofReal_stdNormalCDF, ← Iic_union_Ioc_eq_Iic hxy.le,
    measure_union hdisj measurableSet_Ioc]
  exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'

/-- Strict upper bound $\Phi(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  refine (stdNormalCDF_strictMono (lt_add_one x)).trans_le ?_
  rw [stdNormalCDF_def]; exact cdf_le_one (gaussianReal 0 1) (x + 1)

/-- Reflection symmetry $\Phi(-x) = 1 - \Phi(x)$ for all $x \in \mathbb{R}$. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  have : IsProbabilityMeasure (gaussianReal 0 1) := instIsProbabilityMeasureGaussianReal 0 1
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_meas : gaussianReal 0 1 (Iic (-x)) = gaussianReal 0 1 (Ioi x) := by
    nth_rw 1 [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Iic,
      show (fun z : ℝ ↦ -z) ⁻¹' Iic (-x) = {x} ∪ Ioi x by ext z; simp [le_iff_eq_or_lt],
      measure_union (disjoint_singleton_left.mpr (lt_irrefl x)) measurableSet_Ioi,
      measure_singleton, zero_add]
  have hnn := fun y ↦ (stdNormalCDF_pos y).le
  have hsum_enn : ENNReal.ofReal (stdNormalCDF x + stdNormalCDF (-x)) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_add (hnn x) (hnn (-x)), ofReal_stdNormalCDF, ofReal_stdNormalCDF,
      hneg_meas, ← measure_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2)
        measurableSet_Ioi, Iic_union_Ioi, measure_univ, ENNReal.ofReal_one]
  linarith [(ENNReal.ofReal_eq_ofReal_iff (add_nonneg (hnn x) (hnn (-x))) zero_le_one).mp hsum_enn]

/-- Value at the origin: $\Phi(0) = \frac{1}{2}$. -/
@[simp] theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h := stdNormalCDF_neg 0; rw [neg_zero] at h; linarith

end StandardNormalCDF

section GaussianInitializationAndBisection

/-- Symmetric Gaussian bin-mass initialization vector $\mathbf{p} \in \mathbb{R}^{N+1}$ with bin
width $\Delta$, tail decay ratio $r$, and Gaussian variance parameter $\hat{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianInitWeights (N : ℕ) (r Δ C_hat : ℝ) (i : Fin (N + 1)) : ℝ :=
  if i.1 < N then
    stdNormalCDF (((i.1 : ℝ) + 1 / 2) * Δ / Real.sqrt C_hat) -
      stdNormalCDF (((i.1 : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)
  else (1 - r) * (1 - stdNormalCDF (((N : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat))

/-- Unfolding formula for `gaussianInitWeights`. -/
lemma gaussianInitWeights_def (N : ℕ) (r Δ C_hat : ℝ) (i : Fin (N + 1)) :
    gaussianInitWeights N r Δ C_hat i =
      if i.1 < N then
        stdNormalCDF (((i.1 : ℝ) + 1 / 2) * Δ / Real.sqrt C_hat) -
          stdNormalCDF (((i.1 : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)
      else (1 - r) * (1 - stdNormalCDF (((N : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)) := by rfl

/-- Evaluation of `gaussianInitWeights` at interior indices $i < N$. -/
@[simp] lemma gaussianInitWeights_of_lt {N : ℕ} (r Δ C_hat : ℝ) {i : Fin (N + 1)} (hi : i.1 < N) :
    gaussianInitWeights N r Δ C_hat i =
      stdNormalCDF (((i.1 : ℝ) + 1 / 2) * Δ / Real.sqrt C_hat) -
        stdNormalCDF (((i.1 : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat) := by
  rw [gaussianInitWeights_def, ite_eq_left_iff.mpr fun hn ↦ absurd hi hn]

/-- Evaluation of `gaussianInitWeights` at the tail boundary index $i = N$. -/
@[simp] lemma gaussianInitWeights_last (N : ℕ) (r Δ C_hat : ℝ) :
    gaussianInitWeights N r Δ C_hat ⟨N, Nat.lt_succ_self N⟩ =
      (1 - r) * (1 - stdNormalCDF (((N : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)) := by
  rw [gaussianInitWeights_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.lt_irrefl N)]

/-- Strict positivity $0 < p_i$ for every coordinate when $r < 1$, $\Delta > 0$, $\hat{C} > 0$. -/
theorem gaussianInitWeights_pos {N : ℕ} {r Δ C_hat : ℝ}
    (hr1 : r < 1) (hΔ : 0 < Δ) (hC : 0 < C_hat) (i : Fin (N + 1)) :
    0 < gaussianInitWeights N r Δ C_hat i := by
  rw [gaussianInitWeights_def]; split_ifs with hi
  · exact sub_pos.mpr (stdNormalCDF_strictMono (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by linarith) hΔ) (Real.sqrt_pos.mpr hC)))
  · exact mul_pos (sub_pos.mpr hr1) (sub_pos.mpr (stdNormalCDF_lt_one _))

/-- Strict upper bound $p_i < 1$ for every coordinate when $0 \le r$. -/
theorem gaussianInitWeights_lt_one {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (Δ C_hat : ℝ)
    (i : Fin (N + 1)) : gaussianInitWeights N r Δ C_hat i < 1 := by
  rw [gaussianInitWeights_def]; split_ifs with hi
  · linarith [stdNormalCDF_lt_one (((i.1 : ℝ) + 1 / 2) * Δ / Real.sqrt C_hat),
      stdNormalCDF_pos (((i.1 : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)]
  · nlinarith [sub_pos.mpr (stdNormalCDF_lt_one (((N : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)),
      stdNormalCDF_pos (((N : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)]

/-- For $N \ge 1$ and $r \ne 1$, `gaussianInitWeights N r Δ C_hat` satisfies the symmetric
probability normalization constraint $p_0 + 2 \sum_{j=1}^{N-1} p_j + \frac{2 p_N}{1 - r} = 1$. -/
theorem isNormalizedWeights_gaussianInitWeights {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ≠ 1)
    (Δ C_hat : ℝ) : IsNormalizedWeights N r (gaussianInitWeights N r Δ C_hat) := by
  rw [isNormalizedWeights_iff]
  let a : ℕ → ℝ := fun k ↦ stdNormalCDF (((k : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat)
  have hp0 : gaussianInitWeights N r Δ C_hat ⟨0, Nat.zero_lt_succ N⟩ = 2 * a 1 - 1 := by
    rw [gaussianInitWeights_of_lt r Δ C_hat hN,
      show (((0 : ℕ) : ℝ) + 1 / 2) * Δ / Real.sqrt C_hat =
        (((1 : ℕ) : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat by push_cast; ring,
      show (((0 : ℕ) : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat =
        -((((1 : ℕ) : ℝ) - 1 / 2) * Δ / Real.sqrt C_hat) by push_cast; ring, stdNormalCDF_neg]
    dsimp only [a]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hmid : (∑ j : Fin (m + 1),
      if j.1 = 0 then (0 : ℝ) else gaussianInitWeights (m + 1) r Δ C_hat j.castSucc) =
      a (m + 1) - a 1 := by
    trans ∑ j : Fin (m + 1), if j.1 = 0 then (0 : ℝ) else (a (j.1 + 1) - a j.1)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 = 0
      · simp [hj]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
          gaussianInitWeights_of_lt r Δ C_hat (by simp [Fin.val_castSucc, j.2])]
        simp only [Fin.val_castSucc, a, Nat.cast_add, Nat.cast_one]; ring_nf
    · rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then (0 : ℝ) else a (k + 1) - a k) (m + 1),
        Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
      exact Finset.sum_range_sub (fun k ↦ a (k + 1)) m
  have hpN : 2 * gaussianInitWeights (m + 1) r Δ C_hat ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ /
      (1 - r) = 2 * (1 - a (m + 1)) := by
    rw [gaussianInitWeights_last]; dsimp only [a]; field_simp [sub_ne_zero.mpr hr.symm]
  rw [hp0, hmid, hpN]; ring

/-- Domain selector distinguishing continuous real-valued noise from discrete integer noise. -/
inductive NoiseDomainType where
  | /-- Continuous real-valued noise domain. -/ continuous
  | /-- Discrete integer-valued noise domain. -/ discrete

/-- Decidable equality for `NoiseDomainType`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqNoiseDomainType : DecidableEq NoiseDomainType
  | .continuous, .continuous => isTrue rfl
  | .discrete, .discrete => isTrue rfl
  | .continuous, .discrete => isFalse (fun h ↦ NoiseDomainType.noConfusion h)
  | .discrete, .continuous => isFalse (fun h ↦ NoiseDomainType.noConfusion h)

/-- `Repr` instance for `NoiseDomainType`. -/
@[nolint defsWithUnderscore]
instance instReprNoiseDomainType : Repr NoiseDomainType where
  reprPrec
    | .continuous, _ => "Papers.arxiv_2504_14730.NoiseDomainType.continuous"
    | .discrete, _ => "Papers.arxiv_2504_14730.NoiseDomainType.discrete"

/-- Closed-form variance functional associated with $\mathbf{p} \in \mathbb{R}^{N+1}$ in the
continuous or discrete noise domain. -/
@[nolint defsWithUnderscore]
noncomputable def initNoiseVariance (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ)
    (p : Fin (N + 1) → ℝ) : ℝ := match kind with
  | .continuous => Δ ^ 2 / 12 +
      2 * Δ ^ 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
      2 * p ⟨N, Nat.lt_succ_self N⟩ * Δ ^ 2 * tailSqMoment N r
  | .discrete => 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
      2 * p ⟨N, Nat.lt_succ_self N⟩ * tailSqMoment N r

/-- Continuous-domain evaluation of `initNoiseVariance`. -/
@[simp] lemma initNoiseVariance_continuous (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    initNoiseVariance .continuous N r Δ p = Δ ^ 2 / 12 +
      2 * Δ ^ 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
      2 * p ⟨N, Nat.lt_succ_self N⟩ * Δ ^ 2 * tailSqMoment N r := by rfl

/-- Discrete-domain evaluation of `initNoiseVariance`. -/
@[simp] lemma initNoiseVariance_discrete (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    initNoiseVariance .discrete N r Δ p =
      2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * tailSqMoment N r := by rfl

/-- Agreement between `initNoiseVariance .continuous` and `continuousNoiseMeasure` variance. -/
theorem initNoiseVariance_continuous_eq_variance {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) :
    initNoiseVariance .continuous N r Δ p =
      variance (id : ℝ → ℝ) (continuousNoiseMeasure N r Δ p) := by
  rw [initNoiseVariance_continuous, variance_continuousNoiseMeasure hN hr0 hr1 hΔ hp hp_norm]

/-- Discrete-domain agreement between `initNoiseVariance` and `discreteNoiseMeasure` variance. -/
theorem initNoiseVariance_discrete_eq_variance {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (Δ : ℝ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) :
    initNoiseVariance .discrete N r Δ p =
      variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure N r p) := by
  rw [initNoiseVariance_discrete, variance_discreteNoiseMeasure hN hr0 hr1 hp]

/-- One variance-matching bisection step updating $(\hat{C}_{\min}, \hat{C}_{\max})$ around
target variance $\sigma^2$ via midpoint $\hat{C} = (\hat{C}_{\min} + \hat{C}_{\max}) / 2$. -/
@[nolint defsWithUnderscore]
noncomputable def bisectionStep (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ)
    (bracket : ℝ × ℝ) : ℝ × ℝ :=
  let C_hat := (bracket.1 + bracket.2) / 2
  @ite (ℝ × ℝ) (initNoiseVariance kind N r Δ (gaussianInitWeights N r Δ C_hat) < σ ^ 2)
    (Classical.propDecidable _) (C_hat, bracket.2) (bracket.1, C_hat)

/-- Unfolding formula for `bisectionStep`. -/
lemma bisectionStep_def (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) (bracket : ℝ × ℝ) :
    bisectionStep kind N r Δ σ bracket =
      let C_hat := (bracket.1 + bracket.2) / 2
      @ite (ℝ × ℝ) (initNoiseVariance kind N r Δ (gaussianInitWeights N r Δ C_hat) < σ ^ 2)
        (Classical.propDecidable _) (C_hat, bracket.2) (bracket.1, C_hat) := by rfl

/-- $k$-step variance bisection trajectory starting from $(0, 2\sigma^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def bisectionLoop (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 2 * σ ^ 2)
  | k + 1 => bisectionStep kind N r Δ σ (bisectionLoop kind N r Δ σ k)

/-- Initial bracket $(0, 2\sigma^2)$ of `bisectionLoop`. -/
@[simp] lemma bisectionLoop_zero (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) :
    bisectionLoop kind N r Δ σ 0 = (0, 2 * σ ^ 2) := by rfl

/-- Step recurrence of `bisectionLoop`. -/
@[simp] lemma bisectionLoop_succ (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) (k : ℕ) :
    bisectionLoop kind N r Δ σ (k + 1) =
      bisectionStep kind N r Δ σ (bisectionLoop kind N r Δ σ k) := by rfl

/-- Midpoint $\hat{C}_k = (\hat{C}_{\min, k} + \hat{C}_{\max, k}) / 2$ of step $k$. -/
@[nolint defsWithUnderscore]
noncomputable def bisectionMidpoint (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) (k : ℕ) : ℝ :=
  ((bisectionLoop kind N r Δ σ k).1 + (bisectionLoop kind N r Δ σ k).2) / 2

/-- Unfolding formula for `bisectionMidpoint`. -/
lemma bisectionMidpoint_def (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) (k : ℕ) :
    bisectionMidpoint kind N r Δ σ k =
      ((bisectionLoop kind N r Δ σ k).1 + (bisectionLoop kind N r Δ σ k).2) / 2 := by rfl

/-- Output Gaussian-initialized weight vector $\mathbf{p}_0$ at bisection step $k$. -/
@[nolint defsWithUnderscore]
noncomputable def algInitWeights (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) (k : ℕ) :
    Fin (N + 1) → ℝ := gaussianInitWeights N r Δ (bisectionMidpoint kind N r Δ σ k)

/-- Unfolding formula for `algInitWeights`. -/
lemma algInitWeights_def (kind : NoiseDomainType) (N : ℕ) (r Δ σ : ℝ) (k : ℕ) :
    algInitWeights kind N r Δ σ k =
      gaussianInitWeights N r Δ (bisectionMidpoint kind N r Δ σ k) := by rfl

private lemma bisectionLoop_invariants (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (k : ℕ) :
    0 ≤ (bisectionLoop kind N r Δ σ k).1 ∧
    (bisectionLoop kind N r Δ σ k).1 < (bisectionLoop kind N r Δ σ k).2 ∧
    (bisectionLoop kind N r Δ σ k).2 ≤ 2 * σ ^ 2 ∧
    (bisectionLoop kind N r Δ σ k).2 - (bisectionLoop kind N r Δ σ k).1 =
      (2 * σ ^ 2) / (2 : ℝ) ^ k := by
  induction k with
  | zero =>
      simp only [bisectionLoop_zero, pow_zero, div_one, sub_zero, le_refl, true_and]
      exact ⟨by positivity, trivial⟩
  | succ k ih =>
      classical
      rcases ih with ⟨hlo, hlt, hhi, hwidth⟩
      rw [bisectionLoop_succ, bisectionStep_def]; dsimp only
      split_ifs with hcond <;> dsimp only
      · exact ⟨by linarith, by linarith, hhi, by rw [pow_succ (2 : ℝ) k, ← div_div, ← hwidth]; ring⟩
      · exact ⟨hlo, by linarith, by linarith, by rw [pow_succ (2 : ℝ) k, ← div_div, ← hwidth]; ring⟩

/-- Lower endpoint nonnegativity $0 \le \hat{C}_{\min, k}$ at every bisection step $k$. -/
theorem bisectionLoop_fst_nonneg (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (k : ℕ) : 0 ≤ (bisectionLoop kind N r Δ σ k).1 :=
  (bisectionLoop_invariants kind N r Δ hσ k).1

/-- Strict bracket ordering $\hat{C}_{\min, k} < \hat{C}_{\max, k}$ for $\sigma > 0$. -/
theorem bisectionLoop_fst_lt_snd (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (k : ℕ) : (bisectionLoop kind N r Δ σ k).1 < (bisectionLoop kind N r Δ σ k).2 :=
  (bisectionLoop_invariants kind N r Δ hσ k).2.1

/-- Upper endpoint bound $\hat{C}_{\max, k} \le 2\sigma^2$ at every bisection step $k$. -/
theorem bisectionLoop_snd_le (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (k : ℕ) : (bisectionLoop kind N r Δ σ k).2 ≤ 2 * σ ^ 2 :=
  (bisectionLoop_invariants kind N r Δ hσ k).2.2.1

/-- Dyadic bracket contraction $\hat{C}_{\max, k} - \hat{C}_{\min, k} = 2\sigma^2 / 2^k$. -/
theorem bisectionLoop_width (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k : ℕ) : (bisectionLoop kind N r Δ σ k).2 - (bisectionLoop kind N r Δ σ k).1 =
      (2 * σ ^ 2) / (2 : ℝ) ^ k := (bisectionLoop_invariants kind N r Δ hσ k).2.2.2

/-- Strict positivity of the midpoint $0 < (\hat{C}_{\min, k} + \hat{C}_{\max, k}) / 2$. -/
theorem bisectionMidpoint_pos (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (k : ℕ) : 0 < bisectionMidpoint kind N r Δ σ k := by
  rw [bisectionMidpoint_def]
  linarith [bisectionLoop_fst_nonneg kind N r Δ hσ k, bisectionLoop_fst_lt_snd kind N r Δ hσ k]

/-- Strict positivity of every coordinate of `algInitWeights` when $r < 1$, $\Delta, \sigma > 0$. -/
theorem algInitWeights_pos (kind : NoiseDomainType) {N : ℕ} {r Δ σ : ℝ}
    (hr1 : r < 1) (hΔ : 0 < Δ) (hσ : 0 < σ) (k : ℕ) (i : Fin (N + 1)) :
    0 < algInitWeights kind N r Δ σ k i := by
  rw [algInitWeights_def]
  exact gaussianInitWeights_pos hr1 hΔ (bisectionMidpoint_pos kind N r Δ hσ k) i

/-- Strict upper bound `algInitWeights kind N r Δ σ k i < 1` when $0 \le r$. -/
theorem algInitWeights_lt_one (kind : NoiseDomainType) {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (Δ σ : ℝ)
    (k : ℕ) (i : Fin (N + 1)) : algInitWeights kind N r Δ σ k i < 1 := by
  rw [algInitWeights_def]; exact gaussianInitWeights_lt_one hr0 Δ _ i

/-- For $N \ge 1$ and $r \ne 1$, `algInitWeights` satisfies `IsNormalizedWeights N r`. -/
theorem isNormalizedWeights_algInitWeights (kind : NoiseDomainType) {N : ℕ} (hN : 0 < N)
    {r : ℝ} (hr : r ≠ 1) (Δ σ : ℝ) (k : ℕ) :
    IsNormalizedWeights N r (algInitWeights kind N r Δ σ k) := by
  rw [algInitWeights_def]; exact isNormalizedWeights_gaussianInitWeights hN hr Δ _

end GaussianInitializationAndBisection

section MomentsAccountantAndOptimalGaussianOrder

/-- Moments accountant privacy objective in the Rényi order $\alpha$:
$\gamma(\alpha) = \frac{N_c}{\alpha - 1} \log g + \frac{\log(1/\delta)}{\alpha - 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def momentsAccountantAlphaObj (g_val : ℝ) (N_c : ℕ) (δ α : ℝ) : ℝ :=
  ((N_c : ℝ) / (α - 1)) * Real.log g_val + Real.log (1 / δ) / (α - 1)

/-- Unfolding formula for `momentsAccountantAlphaObj`. -/
lemma momentsAccountantAlphaObj_def (g_val : ℝ) (N_c : ℕ) (δ α : ℝ) :
    momentsAccountantAlphaObj g_val N_c δ α =
      ((N_c : ℝ) / (α - 1)) * Real.log g_val + Real.log (1 / δ) / (α - 1) := by rfl

/-- Soundness of `momentsAccountantAlphaObj`: if $\mathcal{M}(d) = q(d) + Z$ has query sensitivity
$s$ and worst-case shifted Hellinger integral $g_\alpha(P_Z) \le g_{\mathrm{val}}$ over
$\{\Vert t\Vert \le s\}$ with $g_{\mathrm{val}} \ge 1$, $\alpha > 1$, and $\delta > 0$, then its
$N_c$-fold composition satisfies $(\gamma(\alpha), \delta)$-differential privacy. -/
theorem isEpsilonDeltaDP_pi_of_momentsAccountantAlphaObj {D Z : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup Z] [BorelSpace Z] {Adj : D → D → Prop} {q : D → Z} {s : ℝ}
    (hs : HasQuerySensitivity Adj q s) (P_Z : Measure Z) [IsProbabilityMeasure P_Z]
    {α g_val δ : ℝ} (hα : 1 < α) (hg : 1 ≤ g_val) (hδ : 0 < δ)
    (hgMax : gMax α {t : Z | ‖t‖ ≤ s} P_Z ≤ ENNReal.ofReal g_val) (N_c : ℕ) :
    IsEpsilonDeltaDP Adj (fun d ↦ Measure.pi fun _ : Fin N_c ↦ additiveMechanism q P_Z d)
      (momentsAccountantAlphaObj g_val N_c δ α) δ := by
  have hg_pos : 0 < g_val := zero_lt_one.trans_le hg
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  have hrdp : IsAlphaGammaRDP Adj (additiveMechanism q P_Z) α
      (ENNReal.ofReal (Real.log g_val / (α - 1))) :=
    isAlphaGammaRDP_additiveMechanism_of_forall_shift hs P_Z α _ fun t ht ↦ by
      have hle : gPointwise α P_Z t ≤ gMax α {u : Z | ‖u‖ ≤ s} P_Z := by
        rw [gMax_def]
        exact le_iSup₂ (f := fun u (_ : u ∈ {u : Z | ‖u‖ ≤ s}) ↦ gPointwise α P_Z u) t ht
      have hlog : ENNReal.log (hellingerIntegral α P_Z (shiftMeasure t P_Z)) ≤
          (Real.log g_val : EReal) := by
        simpa [ENNReal.log_ofReal_of_pos hg_pos] using ENNReal.log_monotone (hle.trans hgMax)
      have hmul : (((α - 1)⁻¹ : ℝ) : EReal) *
          ENNReal.log (hellingerIntegral α P_Z (shiftMeasure t P_Z)) ≤
          (((Real.log g_val / (α - 1) : ℝ) : EReal)) := by
        rw [div_eq_inv_mul, EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_nonneg.mpr hα_pos.le))
      rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne']
      simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hmul
  have hcomp := moments_accountant_pi_fixed_alpha hα
    (div_nonneg (Real.log_nonneg hg) hα_pos.le) hδ hrdp N_c
  rwa [show (N_c : ℝ) * (Real.log g_val / (α - 1)) + Real.log (1 / δ) / (α - 1) =
    momentsAccountantAlphaObj g_val N_c δ α by rw [momentsAccountantAlphaObj_def]; ring] at hcomp

/-- Moments accountant objective specialized to Gaussian noise of scale $\sigma > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMomentsAccountant (s σ : ℝ) (N_c : ℕ) (δ α : ℝ) : ℝ :=
  (N_c : ℝ) * (s ^ 2 * α / (2 * σ ^ 2)) + Real.log (1 / δ) / (α - 1)

/-- Unfolding formula for `gaussianMomentsAccountant`. -/
lemma gaussianMomentsAccountant_def (s σ : ℝ) (N_c : ℕ) (δ α : ℝ) :
    gaussianMomentsAccountant s σ N_c δ α =
      (N_c : ℝ) * (s ^ 2 * α / (2 * σ ^ 2)) + Real.log (1 / δ) / (α - 1) := by rfl

/-- Closed-form globally optimal Rényi order for Gaussian noise:
$\alpha^* = \sqrt{\frac{2 \log(1/\delta)}{N_c}} \frac{\sigma}{s} + 1$. -/
@[nolint defsWithUnderscore]
noncomputable def optimalGaussianAlpha (s σ : ℝ) (N_c : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (1 / δ) / (N_c : ℝ)) * (σ / s) + 1

/-- Unfolding formula for `optimalGaussianAlpha`. -/
lemma optimalGaussianAlpha_def (s σ : ℝ) (N_c : ℕ) (δ : ℝ) :
    optimalGaussianAlpha s σ N_c δ =
      Real.sqrt (2 * Real.log (1 / δ) / (N_c : ℝ)) * (σ / s) + 1 := by rfl

/-- For $s > 0$, $\sigma > 0$, $N_c \ge 1$, and $\delta \in (0, 1)$, $\alpha^* > 1$. -/
theorem optimalGaussianAlpha_gt_one {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {N_c : ℕ} (hNc : 0 < N_c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < optimalGaussianAlpha s σ N_c δ := by
  rw [optimalGaussianAlpha_def]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hNc_pos : (0 : ℝ) < (N_c : ℝ) := Nat.cast_pos.mpr hNc
  linarith [mul_pos (Real.sqrt_pos.mpr (show 0 < 2 * Real.log (1 / δ) / (N_c : ℝ) by positivity))
    (div_pos hσ hs)]

/-- Square-completion identity around $\alpha^*$ for $s, \sigma > 0$, $N_c \ge 1$,
$\delta \in (0, 1)$, and $\alpha > 1$. -/
theorem gaussianMomentsAccountant_sub_opt {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {N_c : ℕ} (hNc : 0 < N_c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {α : ℝ} (hα : 1 < α) :
    gaussianMomentsAccountant s σ N_c δ α -
        gaussianMomentsAccountant s σ N_c δ (optimalGaussianAlpha s σ N_c δ) =
      ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2 * (α - 1))) *
        (α - optimalGaussianAlpha s σ N_c δ) ^ 2 := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hNc_pos : (0 : ℝ) < (N_c : ℝ) := Nat.cast_pos.mpr hNc
  set u : ℝ := Real.sqrt (2 * Real.log (1 / δ) / (N_c : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = 2 * Real.log (1 / δ) / (N_c : ℝ) := Real.sq_sqrt (by positivity)
  have hlog_eq : Real.log (1 / δ) = (N_c : ℝ) * u ^ 2 / 2 := by
    field_simp [hNc_pos.ne'] at hu_sq ⊢; linarith
  have hden : u * (σ / s) + 1 - 1 ≠ 0 := by
    rw [add_sub_cancel_right]; exact mul_ne_zero hu_pos.ne' (div_pos hσ hs).ne'
  rw [gaussianMomentsAccountant_def, gaussianMomentsAccountant_def, optimalGaussianAlpha_def,
    show Real.sqrt (2 * Real.log (1 / δ) / (N_c : ℝ)) = u from rfl, hlog_eq]
  field_simp [hs.ne', hσ.ne', (sub_pos.mpr hα).ne', hden]; ring

/-- Global optimality $\gamma_{\mathrm{Gauss}}(\alpha^*) \le \gamma_{\mathrm{Gauss}}(\alpha)$ for
all $\alpha > 1$. -/
theorem gaussianMomentsAccountant_min {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {N_c : ℕ} (hNc : 0 < N_c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {α : ℝ} (hα : 1 < α) :
    gaussianMomentsAccountant s σ N_c δ (optimalGaussianAlpha s σ N_c δ) ≤
      gaussianMomentsAccountant s σ N_c δ α := by
  have hNc_pos : (0 : ℝ) < (N_c : ℝ) := Nat.cast_pos.mpr hNc
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  linarith [gaussianMomentsAccountant_sub_opt hs hσ hNc hδ0 hδ1 hα, show 0 ≤
    ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2 * (α - 1))) * (α - optimalGaussianAlpha s σ N_c δ) ^ 2
      by positivity]

/-- Strict uniqueness of the minimizer $\alpha^*$ on $(1, \infty)$. -/
theorem gaussianMomentsAccountant_eq_min_iff {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {N_c : ℕ} (hNc : 0 < N_c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {α : ℝ} (hα : 1 < α) :
    gaussianMomentsAccountant s σ N_c δ α =
        gaussianMomentsAccountant s σ N_c δ (optimalGaussianAlpha s σ N_c δ) ↔
      α = optimalGaussianAlpha s σ N_c δ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiff := gaussianMomentsAccountant_sub_opt hs hσ hNc hδ0 hδ1 hα
  rw [heq, sub_self] at hdiff
  have hNc_pos : (0 : ℝ) < (N_c : ℝ) := Nat.cast_pos.mpr hNc
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff.symm).resolve_left
    (by positivity : 0 < (N_c : ℝ) * s ^ 2 / (2 * σ ^ 2 * (α - 1))).ne'))

private lemma hasDerivAt_gaussianMomentsAccountant (s σ : ℝ) (N_c : ℕ) (δ : ℝ) {α : ℝ}
    (hα : α ≠ 1) :
    HasDerivAt (gaussianMomentsAccountant s σ N_c δ)
      ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2) - Real.log (1 / δ) / (α - 1) ^ 2) α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2)) * x)
      ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2)) α := by
    simpa using (hasDerivAt_id' α).const_mul ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2))
  have h2 := (((hasDerivAt_id' α).sub_const (1 : ℝ)).fun_inv
    (sub_ne_zero.mpr hα)).const_mul (Real.log (1 / δ))
  have hsum := h1.fun_add h2
  rw [show (fun x : ℝ ↦ ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2)) * x + Real.log (1 / δ) * (x - 1)⁻¹) =
    gaussianMomentsAccountant s σ N_c δ by ext x; rw [gaussianMomentsAccountant_def]; ring,
    show (N_c : ℝ) * s ^ 2 / (2 * σ ^ 2) + Real.log (1 / δ) * (-1 / (α - 1) ^ 2) =
      (N_c : ℝ) * s ^ 2 / (2 * σ ^ 2) - Real.log (1 / δ) / (α - 1) ^ 2 by ring] at hsum
  exact hsum

private lemma deriv_gaussianMomentsAccountant (s σ : ℝ) (N_c : ℕ) (δ : ℝ) {α : ℝ} (hα : α ≠ 1) :
    deriv (gaussianMomentsAccountant s σ N_c δ) α =
      (N_c : ℝ) * s ^ 2 / (2 * σ ^ 2) - Real.log (1 / δ) / (α - 1) ^ 2 :=
  (hasDerivAt_gaussianMomentsAccountant s σ N_c δ hα).deriv

/-- First-order stationarity $\gamma_{\mathrm{Gauss}}'(\alpha^*) = 0$. -/
theorem deriv_gaussianMomentsAccountant_optimalGaussianAlpha {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {N_c : ℕ} (hNc : 0 < N_c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    deriv (gaussianMomentsAccountant s σ N_c δ) (optimalGaussianAlpha s σ N_c δ) = 0 := by
  rw [deriv_gaussianMomentsAccountant s σ N_c δ (optimalGaussianAlpha_gt_one hs hσ hNc hδ0 hδ1).ne']
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hNc_pos : (0 : ℝ) < (N_c : ℝ) := Nat.cast_pos.mpr hNc
  rw [show (optimalGaussianAlpha s σ N_c δ - 1) ^ 2 =
    (2 * Real.log (1 / δ) / (N_c : ℝ)) * (σ / s) ^ 2 by
      rw [optimalGaussianAlpha_def, add_sub_cancel_right, mul_pow, Real.sq_sqrt (by positivity)]]
  field_simp [hs.ne', hσ.ne', hNc_pos.ne', hlog.ne']; ring

private lemma deriv_deriv_gaussianMomentsAccountant_pos (s σ : ℝ) (N_c : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {α : ℝ} (hα : 1 < α) :
    0 < deriv (deriv (gaussianMomentsAccountant s σ N_c δ)) α := by
  have heq : Filter.EventuallyEq (nhds α) (deriv (gaussianMomentsAccountant s σ N_c δ))
      (fun x ↦ (N_c : ℝ) * s ^ 2 / (2 * σ ^ 2) - Real.log (1 / δ) / (x - 1) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hα] with x hx
    exact deriv_gaussianMomentsAccountant s σ N_c δ (ne_of_gt hx)
  rw [heq.deriv_eq]
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  have hsq : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (α - 1)) α := by
    simpa using ((hasDerivAt_id' α).sub_const (1 : ℝ)).fun_pow 2
  have hterm := (hasDerivAt_const α ((N_c : ℝ) * s ^ 2 / (2 * σ ^ 2))).fun_sub
    ((hsq.fun_inv (pow_ne_zero 2 hα_pos.ne')).const_mul (Real.log (1 / δ)))
  rw [show (fun x : ℝ ↦ (N_c : ℝ) * s ^ 2 / (2 * σ ^ 2) - Real.log (1 / δ) * ((x - 1) ^ 2)⁻¹) =
    fun x ↦ (N_c : ℝ) * s ^ 2 / (2 * σ ^ 2) - Real.log (1 / δ) / (x - 1) ^ 2 by ext x; ring,
    show 0 - Real.log (1 / δ) * (-(2 * (α - 1)) / ((α - 1) ^ 2) ^ 2) =
      2 * Real.log (1 / δ) / (α - 1) ^ 3 by field_simp [hα_pos.ne']; ring] at hterm
  rw [hterm.deriv]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  positivity

/-- Exact Hellinger integral of a shifted centered Gaussian measure: for $\sigma > 0$ and
$\alpha > 1$, $H_\alpha(\mathcal{N}(0, \sigma^2) \Vert T_t \mathcal{N}(0, \sigma^2)) =
\exp\bigl(\frac{\alpha(\alpha - 1) t^2}{2\sigma^2}\bigr)$. -/
theorem hellingerIntegral_gaussianReal_shift {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (hα : 1 < α) (t : ℝ) :
    hellingerIntegral α (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
        (shiftMeasure t (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)) =
      ENNReal.ofReal (Real.exp (α * (α - 1) * t ^ 2 / (2 * σ ^ 2))) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  rw [shiftMeasure_def, gaussianReal_map_add_const, zero_add,
    gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero t hv]
  simp only [gaussianPDF_def]
  rw [hellingerIntegral_withDensity_pos (measurable_gaussianPDFReal 0 v)
    (measurable_gaussianPDFReal t v) (fun x ↦ gaussianPDFReal_pos 0 v x hv)
    (fun x ↦ gaussianPDFReal_pos t v x hv) hα]
  have hpoint : ∀ x : ℝ, gaussianPDFReal 0 v x ^ α * gaussianPDFReal t v x ^ (1 - α) =
      Real.exp (α * (α - 1) * t ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal ((1 - α) * t) v x := fun x ↦ by
    have hv_real : (0 : ℝ) < (v : ℝ) := sq_pos_of_pos hσ
    set c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
    have hc_pos : 0 < c := by positivity
    rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
    change (c * Real.exp (-(x - 0) ^ 2 / (2 * σ ^ 2))) ^ α *
        (c * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2))) ^ (1 - α) =
      Real.exp (α * (α - 1) * t ^ 2 / (2 * σ ^ 2)) *
        (c * Real.exp (-(x - (1 - α) * t) ^ 2 / (2 * σ ^ 2)))
    rw [Real.mul_rpow hc_pos.le (Real.exp_pos _).le, Real.mul_rpow hc_pos.le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add hc_pos, add_sub_cancel,
      Real.rpow_one, ← Real.exp_add, show -(x - 0) ^ 2 / (2 * σ ^ 2) * α +
        -(x - t) ^ 2 / (2 * σ ^ 2) * (1 - α) = α * (α - 1) * t ^ 2 / (2 * σ ^ 2) +
        -(x - (1 - α) * t) ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']; ring, Real.exp_add]
    ring
  simp_rw [hpoint, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (measurable_gaussianPDFReal ((1 - α) * t) v).ennreal_ofReal,
    lintegral_gaussianPDFReal_eq_one ((1 - α) * t) hv, mul_one]

/-- End-to-end $(\varepsilon, \delta)$-DP of $N_c$-fold composed Gaussian additive mechanisms at
$\alpha^*$. -/
theorem isEpsilonDeltaDP_pi_gaussian_optimalAlpha {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {s σ : ℝ} (hs_pos : 0 < s) (hσ : 0 < σ) (hs : HasQuerySensitivity Adj q s)
    {N_c : ℕ} (hNc : 0 < N_c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsEpsilonDeltaDP Adj
      (fun d ↦ Measure.pi fun _ : Fin N_c ↦
        additiveMechanism q (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) d)
      (gaussianMomentsAccountant s σ N_c δ (optimalGaussianAlpha s σ N_c δ)) δ := by
  have : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal 0 _
  set α := optimalGaussianAlpha s σ N_c δ
  have hα : 1 < α := optimalGaussianAlpha_gt_one hs_pos hσ hNc hδ0 hδ1
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  set g_val := Real.exp (α * (α - 1) * s ^ 2 / (2 * σ ^ 2))
  have hgMax : gMax α {t : ℝ | ‖t‖ ≤ s} (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      ENNReal.ofReal g_val := iSup₂_le fun t ht ↦ by
    rw [gPointwise_apply, hellingerIntegral_gaussianReal_shift hσ hα t]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have htsq : t ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hs_pos, ← Real.norm_eq_abs])
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left htsq (mul_pos (zero_lt_one.trans hα) hα_pos).le) (by positivity)
  have hdp := isEpsilonDeltaDP_pi_of_momentsAccountantAlphaObj hs
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) hα (Real.one_le_exp (by positivity)) hδ0 hgMax N_c
  rwa [show momentsAccountantAlphaObj g_val N_c δ α = gaussianMomentsAccountant s σ N_c δ α by
    rw [momentsAccountantAlphaObj_def, gaussianMomentsAccountant_def]
    dsimp only [g_val]; rw [Real.log_exp]; field_simp [hα_pos.ne', hσ.ne']] at hdp

/-- One-dimensional Newton step $\alpha_{\mathrm{next}} = \alpha - f'(\alpha) / f''(\alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def newtonAlphaStep (f : ℝ → ℝ) (α : ℝ) : ℝ := α - deriv f α / deriv (deriv f) α

/-- Unfolding formula for `newtonAlphaStep`. -/
lemma newtonAlphaStep_def (f : ℝ → ℝ) (α : ℝ) :
    newtonAlphaStep f α = α - deriv f α / deriv (deriv f) α := by rfl

/-- Any stationary point $\alpha^*$ where $f$ is differentiable, $f'(\alpha^*) = 0$, and
$f''(\alpha^*) \ne 0$ is fixed by `newtonAlphaStep f`. -/
theorem newtonAlphaStep_eq_self_of_deriv_eq_zero {f : ℝ → ℝ} {α_star : ℝ}
    (hdiff : DifferentiableAt ℝ f α_star) (hstat : deriv f α_star = 0)
    (h2 : deriv (deriv f) α_star ≠ 0) : newtonAlphaStep f α_star = α_star := by
  have hf : HasDerivAt f 0 α_star := hstat ▸ hdiff.hasDerivAt
  rw [newtonAlphaStep_def, (div_eq_iff h2).mpr (by rw [hf.deriv, zero_mul]), sub_zero]

/-- On any quadratic $q(\alpha) = \frac{1}{2} a (\alpha - \alpha^*)^2 + c$ with $a \ne 0$,
`newtonAlphaStep` has $q''(\alpha) = a$ and reaches $\alpha^*$ in one step from every $\alpha$. -/
theorem newtonAlphaStep_quadratic {a α_star c : ℝ} (ha : a ≠ 0) (α : ℝ) :
    deriv (deriv (fun x : ℝ ↦ (a / 2) * (x - α_star) ^ 2 + c)) α = a ∧
      newtonAlphaStep (fun x : ℝ ↦ (a / 2) * (x - α_star) ^ 2 + c) α = α_star := by
  let q : ℝ → ℝ := fun x ↦ (a / 2) * (x - α_star) ^ 2 + c
  have hq' : ∀ x : ℝ, deriv q x = a * (x - α_star) := fun x ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - α_star) ^ 2) (2 * (x - α_star)) x := by
      simpa using ((hasDerivAt_id' x).sub_const α_star).fun_pow 2
    have hm := (hsq.const_mul (a / 2)).add_const c
    rw [show a / 2 * (2 * (x - α_star)) = a * (x - α_star) by ring] at hm; exact hm.deriv
  have hq'' : deriv (deriv q) α = a := by
    rw [funext hq']; simp [(((hasDerivAt_id' α).sub_const α_star).const_mul a).deriv]
  exact ⟨hq'', by rw [newtonAlphaStep_def, hq' α, hq'']; field_simp [ha]; ring⟩

/-- At $\alpha^*$, `gaussianMomentsAccountant` has strictly positive second derivative and is a
fixed point of `newtonAlphaStep`. -/
theorem newtonAlphaStep_gaussianMomentsAccountant_opt {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {N_c : ℕ} (hNc : 0 < N_c) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < deriv (deriv (gaussianMomentsAccountant s σ N_c δ)) (optimalGaussianAlpha s σ N_c δ) ∧
      newtonAlphaStep (gaussianMomentsAccountant s σ N_c δ)
        (optimalGaussianAlpha s σ N_c δ) = optimalGaussianAlpha s σ N_c δ := by
  have hgt := optimalGaussianAlpha_gt_one hs hσ hNc hδ0 hδ1
  have hpos := deriv_deriv_gaussianMomentsAccountant_pos s σ N_c hδ0 hδ1 hgt
  have hdiff := (hasDerivAt_gaussianMomentsAccountant s σ N_c δ hgt.ne').differentiableAt
  exact ⟨hpos, newtonAlphaStep_eq_self_of_deriv_eq_zero hdiff
    (deriv_gaussianMomentsAccountant_optimalGaussianAlpha hs hσ hNc hδ0 hδ1) hpos.ne'⟩

end MomentsAccountantAndOptimalGaussianOrder

section NonVacuityWitness

/-- Concrete non-vacuity witness ($N = 2$, $r = 1/2$, $\Delta = \sigma = s = 1$, $N_c = 10$,
$\delta = 1/100$, $k = 4$): `algInitWeights` lies in $(0, 1)$, satisfies `IsNormalizedWeights`,
induces a probability measure with matching `initNoiseVariance`, and $\alpha^* > 1$ is fixed by
`newtonAlphaStep` and certifies $(\varepsilon, \delta)$-DP of $10$-fold Gaussian composition. -/
theorem exists_gaussianInit_and_optimalAlpha_witness :
    ∃ (p : Fin 3 → ℝ) (α_star : ℝ),
      (∀ i, 0 < p i ∧ p i < 1) ∧ IsNormalizedWeights 2 (1 / 2) p ∧
      IsProbabilityMeasure (continuousNoiseMeasure 2 (1 / 2) 1 p) ∧
      initNoiseVariance .continuous 2 (1 / 2) 1 p =
        variance (id : ℝ → ℝ) (continuousNoiseMeasure 2 (1 / 2) 1 p) ∧
      1 < α_star ∧ newtonAlphaStep (gaussianMomentsAccountant 1 1 10 (1 / 100)) α_star = α_star ∧
      IsEpsilonDeltaDP (fun d d' : ℝ ↦ ‖d - d'‖ ≤ 1)
        (fun d ↦ Measure.pi fun _ : Fin 10 ↦ additiveMechanism id (gaussianReal 0 1) d)
        (gaussianMomentsAccountant 1 1 10 (1 / 100) α_star) (1 / 100) := by
  let p := algInitWeights .continuous 2 (1 / 2) 1 1 4
  have hp_pos : ∀ i : Fin 3, 0 < p i :=
    algInitWeights_pos .continuous (by norm_num) zero_lt_one zero_lt_one 4
  have hp_nn : ∀ i : Fin 3, 0 ≤ p i := fun i ↦ (hp_pos i).le
  have hp_norm : IsNormalizedWeights 2 (1 / 2) p :=
    isNormalizedWeights_algInitWeights .continuous (by norm_num) (by norm_num) 1 1 4
  have hdp := isEpsilonDeltaDP_pi_gaussian_optimalAlpha zero_lt_one zero_lt_one
    (Adj := fun d d' : ℝ ↦ ‖d - d'‖ ≤ 1) (q := id) (fun _ _ h ↦ h)
    (N_c := 10) (by norm_num) (δ := 1 / 100) (by norm_num) (by norm_num)
  rw [show (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = (1 : ℝ≥0) by ext; norm_num] at hdp
  exact ⟨p, optimalGaussianAlpha 1 1 10 (1 / 100),
    fun i ↦ ⟨hp_pos i, algInitWeights_lt_one .continuous (by norm_num) 1 1 4 i⟩, hp_norm,
    isProbabilityMeasure_continuousNoiseMeasure (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hp_nn hp_norm,
    initNoiseVariance_continuous_eq_variance (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hp_nn hp_norm,
    optimalGaussianAlpha_gt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num),
    (newtonAlphaStep_gaussianMomentsAccountant_opt zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by norm_num)).2, hdp⟩

end NonVacuityWitness

end Papers.arxiv_2504_14730
