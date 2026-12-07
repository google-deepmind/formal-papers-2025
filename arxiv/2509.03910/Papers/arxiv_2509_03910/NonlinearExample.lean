module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Brune, Marcello Carioni, Tristan
   van Leeuwen, Lasse Veenstra, "An invertible generative model for forward and inverse
   problems", arXiv:2509.03910 (v2), https://arxiv.org/abs/2509.03910. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03910.ReversibleSimulator
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.Basic.Real.Sign
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Nonlinear Two-Dimensional Reversible Simulator Example

This module formalizes Section 4.2 (lines 820–857) of Brune,
Carioni, van Leeuwen, and Veenstra (`arXiv:2509.03910v2`) under standard Lean axioms. For fixed
parameters $a, b > 0$ and standard bivariate normal reference $\mu_{X,Y} = \mathcal{N}(0, I_2)$,
the lower-triangular Knothe–Rosenblatt map $\widecheck{F}(x, y) = (a x, \mathrm{sign}(x) + b y)$
pushes $\mu_{X,Y}$ forward to a bimodal joint target $\mu_{U,F} = \widecheck{F}_\# \mu_{X,Y}$.
We derive the second marginal CDF $C_F$, the logistic posterior weight $\psi$, the closed-form
upper-triangular Knothe–Rosenblatt map $\widehat{F}$, and the resulting Reversible Simulator
$S = U \circ L$, instantiated at the benchmark parameters $a = 1$, $b = 1/3$.

## Main definitions

* `Papers.arxiv_2509_03910.stdNormal`, `stdNormalCDF`, `stdNormalQuantile`: standard normal
  law $\mathcal{N}(0, 1)$, its cumulative distribution function $\Phi$, and its quantile
  $\Phi^{-1}$.
* `Papers.arxiv_2509_03910.nonlinearLowerKR`: the lower-triangular Knothe–Rosenblatt
  equivalence $\widecheck{F}(x, y) = (a x, \mathrm{sign}(x) + b y)$.
* `Papers.arxiv_2509_03910.nonlinearTargetMeasure`: the pushforward joint measure
  $\mu_{U,F} = \widecheck{F}_\# (\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1))$.
* `Papers.arxiv_2509_03910.logisticWeight` and `nonlinearMarginalCDF`: the logistic weight
  $\psi(f) = (1 + \exp(-2f / b^2))^{-1}$ and marginal CDF
  $C_F(f) = \frac{1}{2}(\Phi((f + 1)/b) + \Phi((f - 1)/b))$.
* `Papers.arxiv_2509_03910.nonlinearPostCDF`, `nonlinearPostMap`, and `nonlinearUpperKR`:
  the conditional posterior CDF $C_{U \mid F = f}(u)$, the posterior transport $F_{\mathrm{post}}$,
  and the upper-triangular Knothe–Rosenblatt equivalence $\widehat{F}$.
* `Papers.arxiv_2509_03910.nonlinearRS`: the Reversible Simulator constructed from
  $\widecheck{F}$ and $\widehat{F}$.

## Main statements

* `Papers.arxiv_2509_03910.cdf_nonlinearTargetMeasure_snd`: the second marginal CDF of
  $\mu_{U,F}$ equals $C_F$.
* `Papers.arxiv_2509_03910.map_nonlinearUpperKR`: $\widehat{F}_\# (\mathcal{N}(0, 1) \otimes
  \mathcal{N}(0, 1)) = \mu_{U,F}$.
* `Papers.arxiv_2509_03910.nonlinearRS_eq_trans` and `isReversibleSimulator_nonlinearRS`:
  factorization $S = U \circ L$ and verification of the Reversible Simulator axioms.
* `Papers.arxiv_2509_03910.exists_nonlinearRS_benchmark_witness`: non-vacuity witness at the
  benchmark parameter choice $a = 1$, $b = 1/3$.

## Source correspondence

* Section 4.2 (lines 822–826): `nonlinearLowerKR`,
  `nonlinearTargetMeasure`.
* Section 4.2 (lines 826–835): `logisticWeight`, `nonlinearMarginalCDF`,
  `cdf_nonlinearTargetMeasure_snd`, `nonlinearUpperKR`, `map_nonlinearUpperKR`.
* Section 4.2 (lines 837–847): `nonlinearPostCDF`, `nonlinearRS`, `nonlinearRS_eq_trans`,
  `isReversibleSimulator_nonlinearRS`.
* Section 4.2 (line 849, Figure 3): `exists_nonlinearRS_benchmark_witness`.

## Formalization Notes

* On line 823 of `reversible_simulator.tex` (`arXiv:2509.03910v2`), after introducing "the lower
  triangular map $\widecheck{F}: \mathbb{R}^2 \rightarrow \mathbb{R}^2$", the displayed formula
  prints $\widehat{F}(x, y) = (ax, \mathrm{sign}(x) + by)$ with a widehat instead of a widecheck
  (whereas $\widehat{F}$ denotes the upper-triangular map on line 826). `nonlinearLowerKR`
  formalizes $\widecheck{F}$.
* `nonlinSign` sets `nonlinSign 0 = 1` (binary sign $\{-1, 1\}$), whereas Mathlib's `Real.sign`
  satisfies `Real.sign 0 = 0`. Since $\mathcal{N}(0, 1)(\{0\}) = 0$, the two agree almost
  everywhere; `nonlinearTargetMeasure_eq_map_realSign` and
  `isReversibleSimulator_nonlinearRS_realSign` verify that `Real.sign` induces the exact same
  target measure $\mu_{U,F}$ and Reversible Simulator property.
-/

public section

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_03910

section StandardNormal

/-- Standard normal probability measure $\mathcal{N}(0, 1)$ on $\mathbb{R}$. -/
noncomputable def stdNormal : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

/-- Definitional equation for `stdNormal`. -/
theorem stdNormal_def : stdNormal = ProbabilityTheory.gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasure_stdNormal : IsProbabilityMeasure stdNormal :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1

/-- Standard normal cumulative distribution function
$\Phi(x) = \mathrm{cdf}(\mathcal{N}(0, 1), x)$. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ := ProbabilityTheory.cdf stdNormal x

/-- Definitional equation for `stdNormalCDF`. -/
theorem stdNormalCDF_def : stdNormalCDF = ProbabilityTheory.cdf stdNormal := by rfl

/-- Standard normal quantile function
$\Phi^{-1}(p) = \mathcal{N}(0, 1).\mathrm{quantile}(p)$. -/
noncomputable def stdNormalQuantile (p : ℝ) : ℝ := stdNormal.quantile p

/-- Definitional equation for `stdNormalQuantile`. -/
theorem stdNormalQuantile_def : stdNormalQuantile = stdNormal.quantile := by rfl

section
open TauCeti.Probability

theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  strictMono_cdf_gaussianReal 0 one_ne_zero

theorem continuous_stdNormalCDF : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

theorem measurable_stdNormalCDF : Measurable stdNormalCDF := continuous_stdNormalCDF.measurable

theorem measurable_stdNormalQuantile : Measurable stdNormalQuantile := stdNormal.measurable_quantile

theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x :=
  cdf_gaussianReal_pos 0 one_ne_zero x

theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 :=
  cdf_gaussianReal_lt_one 0 one_ne_zero x

@[simp]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 :=
  cdf_gaussianReal_self 0 one_ne_zero

theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x :=
  cdf_gaussianReal_zero_one_neg x

end

theorem stdNormalQuantile_stdNormalCDF (x : ℝ) : stdNormalQuantile (stdNormalCDF x) = x :=
  stdNormal.quantile_cdf (strictMono_stdNormalCDF.strictMonoOn _)
    ⟨stdNormalCDF_pos x, stdNormalCDF_lt_one x⟩

theorem stdNormalCDF_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalCDF (stdNormalQuantile p) = p :=
  stdNormal.cdf_quantile continuous_stdNormalCDF hp0 hp1

theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Ioo 0 1) :=
  stdNormal.strictMonoOn_quantile continuous_stdNormalCDF

private theorem stdNormal_real_Iic (x : ℝ) : stdNormal.real (Iic x) = stdNormalCDF x :=
  (ProbabilityTheory.cdf_eq_real (μ := stdNormal) x).symm

private theorem stdNormal_real_Ioi (x : ℝ) : stdNormal.real (Ioi x) = 1 - stdNormalCDF x :=
  MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf stdNormal x

private theorem stdNormal_real_Iio (x : ℝ) : stdNormal.real (Iio x) = stdNormalCDF x := by
  have h0 : stdNormal {x} = 0 :=
    (stdNormal.continuousAt_cdf_iff x).mp continuous_stdNormalCDF.continuousAt
  have hadd := measureReal_union (μ := stdNormal)
    (Set.disjoint_singleton_right.mpr (Set.mem_Iio.not.mpr (lt_irrefl x)))
    (measurableSet_singleton x) (measure_ne_top stdNormal _) (measure_ne_top stdNormal _)
  rw [Iio_union_right, stdNormal_real_Iic] at hadd
  simp only [Measure.real_def, h0, ENNReal.toReal_zero, add_zero] at hadd
  exact hadd.symm

private theorem stdNormal_real_Ici (x : ℝ) : stdNormal.real (Ici x) = 1 - stdNormalCDF x := by
  have h0 : stdNormal {x} = 0 :=
    (stdNormal.continuousAt_cdf_iff x).mp continuous_stdNormalCDF.continuousAt
  have hadd := measureReal_union (μ := stdNormal)
    (Set.disjoint_singleton_left.mpr (Set.mem_Ioi.not.mpr (lt_irrefl x)))
    measurableSet_Ioi (measure_ne_top stdNormal _) (measure_ne_top stdNormal _)
  rw [(union_comm {x} (Ioi x)).trans Ioi_union_left, stdNormal_real_Ioi] at hadd
  simp only [Measure.real_def, h0, ENNReal.toReal_zero, zero_add] at hadd
  exact hadd

end StandardNormal

section LowerTriangularKR

/-- Binary sign function $\mathrm{sign}(x) \in \{-1, 1\}$ with $\mathrm{sign}(0) = 1$, matching
the standard sign function $\mathcal{N}(0, 1)$-almost everywhere while remaining invariant under
positive rescaling $\mathrm{sign}(a x) = \mathrm{sign}(x)$ for all $x \in \mathbb{R}$. -/
noncomputable def nonlinSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

@[simp]
theorem nonlinSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : nonlinSign x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem nonlinSign_of_neg {x : ℝ} (hx : x < 0) : nonlinSign x = -1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_ge h)

theorem nonlinSign_mul_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    nonlinSign (a * x) = nonlinSign x := by
  simp only [nonlinSign, mul_nonneg_iff_of_pos_left ha]

theorem nonlinSign_div_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    nonlinSign (u / a) = nonlinSign u := by
  rw [div_eq_inv_mul]; exact nonlinSign_mul_pos (inv_pos.mpr ha) u

theorem measurable_nonlinSign : Measurable nonlinSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Lower-triangular Knothe–Rosenblatt equivalence
$\widecheck{F}(x, y) = (a x, \mathrm{sign}(x) + b y)$ with inverse
$\widecheck{G}(u, f) = (u / a, (f - \mathrm{sign}(u)) / b)$ (Section 4.2, lines 822–825). -/
noncomputable def nonlinearLowerKR (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    LowerTriangularEquiv ℝ ℝ ℝ ℝ :=
  LowerTriangularEquiv.mkOfComponents
    (fun x ↦ a * x) (fun x y ↦ nonlinSign x + b * y)
    (fun u ↦ u / a) (fun u f ↦ (f - nonlinSign u) / b)
    (measurable_const.mul measurable_id)
    ((measurable_nonlinSign.comp measurable_fst).add (measurable_const.mul measurable_snd))
    (measurable_id.div_const a)
    (((measurable_snd.sub (measurable_nonlinSign.comp measurable_fst)).div_const b))
    (fun x ↦ mul_div_cancel_left₀ x ha.ne') (fun u ↦ mul_div_cancel₀ u ha.ne')
    (fun u y ↦ by rw [nonlinSign_div_pos ha u]; field_simp [hb.ne']; ring)
    (fun x f ↦ by rw [nonlinSign_mul_pos ha x]; field_simp [hb.ne']; ring)

@[simp]
theorem nonlinearLowerKR_fst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (nonlinearLowerKR a b ha hb).fst x = a * x :=
  congrFun (LowerTriangularEquiv.mkOfComponents_fst _ _ _ _ _ _ _ _ _ _ _ _) x

@[simp]
theorem nonlinearLowerKR_snd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (nonlinearLowerKR a b ha hb).snd x y = nonlinSign x + b * y :=
  congrFun (congrFun (LowerTriangularEquiv.mkOfComponents_snd _ _ _ _ _ _ _ _ _ _ _ _) x) y

@[simp]
theorem nonlinearLowerKR_invFst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    (nonlinearLowerKR a b ha hb).invFst u = u / a :=
  congrFun (LowerTriangularEquiv.mkOfComponents_invFst _ _ _ _ _ _ _ _ _ _ _ _) u

@[simp]
theorem nonlinearLowerKR_invSnd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u f : ℝ) :
    (nonlinearLowerKR a b ha hb).invSnd u f = (f - nonlinSign u) / b :=
  congrFun (congrFun (LowerTriangularEquiv.mkOfComponents_invSnd _ _ _ _ _ _ _ _ _ _ _ _) u) f

/-- Target joint measure
$\mu_{U,F} = \widecheck{F}_\# (\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1))$
(Section 4.2, line 825). -/
noncomputable def nonlinearTargetMeasure (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Measure (ℝ × ℝ) :=
  (stdNormal.prod stdNormal).map (nonlinearLowerKR a b ha hb).toEquiv

instance instIsProbabilityMeasure_nonlinearTargetMeasure
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (nonlinearTargetMeasure a b ha hb) :=
  (Measure.isProbabilityMeasure_map_iff
    (nonlinearLowerKR a b ha hb).toEquiv.measurable.aemeasurable).mpr inferInstance

end LowerTriangularKR

section MarginalAndPosterior

/-- Logistic posterior mixture weight $\psi(f) = \frac{1}{1 + \exp(-2 f / b^2)}$
(Section 4.2, line 826). -/
noncomputable def logisticWeight (b f : ℝ) : ℝ := 1 / (1 + Real.exp (-2 * f / b ^ 2))

theorem logisticWeight_pos (b f : ℝ) : 0 < logisticWeight b f := by
  unfold logisticWeight; positivity

theorem logisticWeight_lt_one (b f : ℝ) : logisticWeight b f < 1 := by
  unfold logisticWeight; rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-2 * f / b ^ 2)]

theorem one_sub_logisticWeight (b f : ℝ) : 1 - logisticWeight b f = logisticWeight b (-f) := by
  unfold logisticWeight
  have hexp : Real.exp (-2 * -f / b ^ 2) = (Real.exp (-2 * f / b ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hpos := Real.exp_pos (-2 * f / b ^ 2)
  rw [hexp]; field_simp [hpos.ne']; ring

theorem continuous_logisticWeight (b : ℝ) : Continuous (logisticWeight b) := by
  unfold logisticWeight
  refine continuous_const.div (continuous_const.add ?_) fun f ↦ by positivity
  exact Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _)

theorem measurable_logisticWeight (b : ℝ) : Measurable (logisticWeight b) :=
  (continuous_logisticWeight b).measurable

/-- Second marginal cumulative distribution function
$C_F(f) = \frac{1}{2} \left[\Phi\left(\frac{f + 1}{b}\right) +
\Phi\left(\frac{f - 1}{b}\right)\right]$ (Section 4.2, line 834). -/
noncomputable def nonlinearMarginalCDF (b f : ℝ) : ℝ :=
  (1 / 2) * (stdNormalCDF ((f + 1) / b) + stdNormalCDF ((f - 1) / b))

theorem strictMono_nonlinearMarginalCDF {b : ℝ} (hb : 0 < b) :
    StrictMono (nonlinearMarginalCDF b) := by
  intro f₁ f₂ hf
  unfold nonlinearMarginalCDF
  have h1 := strictMono_stdNormalCDF (div_lt_div_of_pos_right (by linarith : f₁ + 1 < f₂ + 1) hb)
  have h2 := strictMono_stdNormalCDF (div_lt_div_of_pos_right (by linarith : f₁ - 1 < f₂ - 1) hb)
  linarith

theorem continuous_nonlinearMarginalCDF (b : ℝ) : Continuous (nonlinearMarginalCDF b) := by
  unfold nonlinearMarginalCDF
  exact continuous_const.mul
    ((continuous_stdNormalCDF.comp ((continuous_id.add continuous_const).div_const b)).add
      (continuous_stdNormalCDF.comp ((continuous_id.sub continuous_const).div_const b)))

theorem nonlinearMarginalCDF_pos (b f : ℝ) : 0 < nonlinearMarginalCDF b f := by
  unfold nonlinearMarginalCDF
  linarith [stdNormalCDF_pos ((f + 1) / b), stdNormalCDF_pos ((f - 1) / b)]

theorem nonlinearMarginalCDF_lt_one (b f : ℝ) : nonlinearMarginalCDF b f < 1 := by
  unfold nonlinearMarginalCDF
  linarith [stdNormalCDF_lt_one ((f + 1) / b), stdNormalCDF_lt_one ((f - 1) / b)]

/-- The cumulative distribution function of the second marginal $(\mu_{U,F}).\mathrm{snd}$ equals
$C_F$ (Section 4.2, line 834). -/
theorem cdf_nonlinearTargetMeasure_snd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.cdf (nonlinearTargetMeasure a b ha hb).snd = nonlinearMarginalCDF b := by
  ext f
  have hsnd : (nonlinearTargetMeasure a b ha hb).snd =
      (stdNormal.prod stdNormal).map (fun p : ℝ × ℝ ↦ nonlinSign p.1 + b * p.2) := by
    rw [nonlinearTargetMeasure, Measure.snd,
      Measure.map_map _root_.measurable_snd (nonlinearLowerKR a b ha hb).toEquiv.measurable]
    congr 1; ext ⟨x, y⟩; simp [(nonlinearLowerKR a b ha hb).toEquiv_apply]
  have hg : Measurable (fun p : ℝ × ℝ ↦ nonlinSign p.1 + b * p.2) :=
    (measurable_nonlinSign.comp _root_.measurable_fst).add
      (measurable_const.mul _root_.measurable_snd)
  rw [hsnd, (stdNormal.prod stdNormal).cdf_map _ hg.aemeasurable f]
  have hpre : (fun p : ℝ × ℝ ↦ nonlinSign p.1 + b * p.2) ⁻¹' Iic f =
      ((Ici (0 : ℝ)) ×ˢ Iic ((f - 1) / b)) ∪ ((Iio (0 : ℝ)) ×ˢ Iic ((f + 1) / b)) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_Iic, mem_union, mem_prod, mem_Ici, mem_Iio]
    by_cases hx : 0 ≤ x
    · simp only [hx, nonlinSign_of_nonneg, true_and, not_lt.mpr hx, false_and, or_false,
        le_div_iff₀ hb]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · have hx' : x < 0 := lt_of_not_ge hx
      simp only [hx, hx', nonlinSign_of_neg, false_and, true_and, false_or, le_div_iff₀ hb]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hdisj : Disjoint ((Ici (0 : ℝ)) ×ˢ Iic ((f - 1) / b))
      ((Iio (0 : ℝ)) ×ˢ Iic ((f + 1) / b)) :=
    Disjoint.set_prod_left (Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1 hx2) _ _
  rw [hpre, measureReal_union hdisj (measurableSet_Iio.prod measurableSet_Iic)
    (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
  have h1 : (stdNormal (Ici (0 : ℝ))).toReal = 1 / 2 := by
    have h1' : stdNormal.real (Ici (0 : ℝ)) = 1 / 2 := by
      rw [stdNormal_real_Ici 0, stdNormalCDF_zero]; norm_num
    simpa [Measure.real_def] using h1'
  have h2 : (stdNormal (Iio (0 : ℝ))).toReal = 1 / 2 := by
    simpa [Measure.real_def] using stdNormal_real_Iio 0
  have h3 : (stdNormal (Iic ((f - 1) / b))).toReal = stdNormalCDF ((f - 1) / b) := by
    simpa [Measure.real_def] using stdNormal_real_Iic ((f - 1) / b)
  have h4 : (stdNormal (Iic ((f + 1) / b))).toReal = stdNormalCDF ((f + 1) / b) := by
    simpa [Measure.real_def] using stdNormal_real_Iic ((f + 1) / b)
  rw [h1, h2, h3, h4, nonlinearMarginalCDF]; ring

/-- Quantile function $C_F^{-1}(p) = (\mu_{U,F}).\mathrm{snd}.\mathrm{quantile}(p)$
(Section 4.2, line 833). -/
noncomputable def nonlinearMarginalQuantile (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (p : ℝ) : ℝ :=
  (nonlinearTargetMeasure a b ha hb).snd.quantile p

theorem nonlinearMarginalCDF_nonlinearMarginalQuantile
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    nonlinearMarginalCDF b (nonlinearMarginalQuantile a b ha hb p) = p := by
  have hcdf := cdf_nonlinearTargetMeasure_snd a b ha hb
  have hcont : Continuous (ProbabilityTheory.cdf (nonlinearTargetMeasure a b ha hb).snd) := by
    rw [hcdf]; exact continuous_nonlinearMarginalCDF b
  have h := (nonlinearTargetMeasure a b ha hb).snd.cdf_quantile hcont hp0 hp1
  rwa [hcdf] at h

theorem nonlinearMarginalQuantile_nonlinearMarginalCDF
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (f : ℝ) :
    nonlinearMarginalQuantile a b ha hb (nonlinearMarginalCDF b f) = f := by
  have hcdf := cdf_nonlinearTargetMeasure_snd a b ha hb
  have hmono : StrictMono (ProbabilityTheory.cdf (nonlinearTargetMeasure a b ha hb).snd) := by
    rw [hcdf]; exact strictMono_nonlinearMarginalCDF hb
  have h := (nonlinearTargetMeasure a b ha hb).snd.quantile_cdf (hmono.strictMonoOn _)
    (by rw [hcdf]; exact ⟨nonlinearMarginalCDF_pos b f, nonlinearMarginalCDF_lt_one b f⟩)
  rwa [hcdf] at h

/-- Conditional posterior cumulative distribution function $C_{U \mid F = f}(u)$
(Section 4.2, lines 844–847). -/
noncomputable def nonlinearPostCDF (a b f u : ℝ) : ℝ :=
  if 0 ≤ u then
    1 - 2 * logisticWeight b f + 2 * logisticWeight b f * stdNormalCDF (u / a)
  else
    2 * (1 - logisticWeight b f) * stdNormalCDF (u / a)

theorem nonlinearPostCDF_pos {a : ℝ} (ha : 0 < a) (b f u : ℝ) :
    0 < nonlinearPostCDF a b f u := by
  unfold nonlinearPostCDF
  have hψ0 := logisticWeight_pos b f
  have hψ1 := logisticWeight_lt_one b f
  split_ifs with hu
  · have hΦ : 1 / 2 ≤ stdNormalCDF (u / a) := by
      rw [← stdNormalCDF_zero]; exact strictMono_stdNormalCDF.monotone (div_nonneg hu ha.le)
    nlinarith
  · have hΦ := stdNormalCDF_pos (u / a); nlinarith

theorem nonlinearPostCDF_lt_one {a : ℝ} (ha : 0 < a) (b f u : ℝ) :
    nonlinearPostCDF a b f u < 1 := by
  unfold nonlinearPostCDF
  have hψ0 := logisticWeight_pos b f
  have hψ1 := logisticWeight_lt_one b f
  split_ifs with hu
  · have hΦ := stdNormalCDF_lt_one (u / a); nlinarith
  · have hΦ : stdNormalCDF (u / a) < 1 / 2 := by
      rw [← stdNormalCDF_zero]
      exact strictMono_stdNormalCDF (div_neg_of_neg_of_pos (not_le.mp hu) ha)
    nlinarith

theorem nonlinearPostCDF_lt_threshold_iff {a : ℝ} (ha : 0 < a) (b f u : ℝ) :
    nonlinearPostCDF a b f u < 1 - logisticWeight b f ↔ u < 0 := by
  unfold nonlinearPostCDF
  have hψ0 := logisticWeight_pos b f
  have hψ1 := logisticWeight_lt_one b f
  split_ifs with hu
  · have hΦ : 1 / 2 ≤ stdNormalCDF (u / a) := by
      rw [← stdNormalCDF_zero]; exact strictMono_stdNormalCDF.monotone (div_nonneg hu ha.le)
    exact ⟨fun hlt ↦ absurd hlt (by nlinarith), fun hlt ↦ absurd hu (not_le.mpr hlt)⟩
  · have hu' : u < 0 := not_le.mp hu
    have hΦ : stdNormalCDF (u / a) < 1 / 2 := by
      rw [← stdNormalCDF_zero]; exact strictMono_stdNormalCDF (div_neg_of_neg_of_pos hu' ha)
    exact ⟨fun _ ↦ hu', fun _ ↦ by nlinarith⟩

/-- Conditional posterior transport map $F_{\mathrm{post}}(x; f)$ (Section 4.2, lines 828–831). -/
noncomputable def nonlinearPostMap (a b f x : ℝ) : ℝ :=
  if stdNormalCDF x < 1 - logisticWeight b f then
    a * stdNormalQuantile (stdNormalCDF x / (2 * (1 - logisticWeight b f)))
  else
    a * stdNormalQuantile ((stdNormalCDF x - 1 + 2 * logisticWeight b f) / (2 * logisticWeight b f))

/-- Inverse conditional posterior transport map $F_{\mathrm{post}}^{-1}(u; f) =
\Phi^{-1}(C_{U \mid F = f}(u))$ (Section 4.2, line 844). -/
noncomputable def nonlinearPostInvMap (a b f u : ℝ) : ℝ :=
  stdNormalQuantile (nonlinearPostCDF a b f u)

private theorem postMap_left_arg_bounds {b f x : ℝ}
    (hx : stdNormalCDF x < 1 - logisticWeight b f) :
    0 < stdNormalCDF x / (2 * (1 - logisticWeight b f)) ∧
      stdNormalCDF x / (2 * (1 - logisticWeight b f)) < 1 / 2 := by
  have hψ1 := logisticWeight_lt_one b f
  refine ⟨div_pos (stdNormalCDF_pos x) (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith

private theorem postMap_right_arg_bounds {b f x : ℝ}
    (hx : ¬ stdNormalCDF x < 1 - logisticWeight b f) :
    1 / 2 ≤ (stdNormalCDF x - 1 + 2 * logisticWeight b f) / (2 * logisticWeight b f) ∧
      (stdNormalCDF x - 1 + 2 * logisticWeight b f) / (2 * logisticWeight b f) < 1 := by
  have hx' : 1 - logisticWeight b f ≤ stdNormalCDF x := not_lt.mp hx
  have hψ0 := logisticWeight_pos b f
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ zero_lt_two (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith [stdNormalCDF_lt_one x]

private theorem nonlinearPostMap_lt_zero {a : ℝ} (ha : 0 < a) {b f x : ℝ}
    (hx : stdNormalCDF x < 1 - logisticWeight b f) :
    nonlinearPostMap a b f x < 0 := by
  have hmap : nonlinearPostMap a b f x =
      a * stdNormalQuantile (stdNormalCDF x / (2 * (1 - logisticWeight b f))) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hx h
  obtain ⟨hq0, hqhalf⟩ := postMap_left_arg_bounds hx
  rw [hmap]
  refine mul_neg_of_pos_of_neg ha ?_
  rw [← strictMono_stdNormalCDF.lt_iff_lt, stdNormalCDF_stdNormalQuantile hq0 (by linarith),
    stdNormalCDF_zero]
  exact hqhalf

private theorem nonlinearPostMap_nonneg {a : ℝ} (ha : 0 < a) {b f x : ℝ}
    (hx : ¬ stdNormalCDF x < 1 - logisticWeight b f) :
    0 ≤ nonlinearPostMap a b f x := by
  have hmap : nonlinearPostMap a b f x =
      a * stdNormalQuantile
        ((stdNormalCDF x - 1 + 2 * logisticWeight b f) / (2 * logisticWeight b f)) :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hx
  obtain ⟨hqhalf, hq1⟩ := postMap_right_arg_bounds hx
  rw [hmap]
  refine mul_nonneg ha.le ?_
  rw [← strictMono_stdNormalCDF.le_iff_le, stdNormalCDF_stdNormalQuantile (by linarith) hq1,
    stdNormalCDF_zero]
  exact hqhalf

theorem nonlinearPostCDF_nonlinearPostMap {a : ℝ} (ha : 0 < a) (b f x : ℝ) :
    nonlinearPostCDF a b f (nonlinearPostMap a b f x) = stdNormalCDF x := by
  have hψ0 := logisticWeight_pos b f
  have hψ1 := logisticWeight_lt_one b f
  by_cases hx : stdNormalCDF x < 1 - logisticWeight b f
  · obtain ⟨hq0, hqhalf⟩ := postMap_left_arg_bounds hx
    have hmap : nonlinearPostMap a b f x =
        a * stdNormalQuantile (stdNormalCDF x / (2 * (1 - logisticWeight b f))) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hx h
    have hcdf : nonlinearPostCDF a b f (nonlinearPostMap a b f x) =
        2 * (1 - logisticWeight b f) * stdNormalCDF (nonlinearPostMap a b f x / a) :=
      ite_eq_right_iff.mpr fun h ↦ absurd (nonlinearPostMap_lt_zero ha hx) (not_lt_of_ge h)
    rw [hcdf, hmap, mul_div_cancel_left₀ _ ha.ne',
      stdNormalCDF_stdNormalQuantile hq0 (by linarith)]
    field_simp [(show 1 - logisticWeight b f ≠ 0 by linarith)]
  · obtain ⟨hqhalf, hq1⟩ := postMap_right_arg_bounds hx
    have hmap : nonlinearPostMap a b f x =
        a * stdNormalQuantile
          ((stdNormalCDF x - 1 + 2 * logisticWeight b f) / (2 * logisticWeight b f)) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hx
    have hcdf : nonlinearPostCDF a b f (nonlinearPostMap a b f x) =
        1 - 2 * logisticWeight b f +
          2 * logisticWeight b f * stdNormalCDF (nonlinearPostMap a b f x / a) :=
      ite_eq_left_iff.mpr fun h ↦ absurd (nonlinearPostMap_nonneg ha hx) h
    rw [hcdf, hmap, mul_div_cancel_left₀ _ ha.ne',
      stdNormalCDF_stdNormalQuantile (by linarith) hq1]
    field_simp [hψ0.ne']; ring

theorem nonlinearPostInvMap_nonlinearPostMap {a : ℝ} (ha : 0 < a) (b f x : ℝ) :
    nonlinearPostInvMap a b f (nonlinearPostMap a b f x) = x := by
  rw [nonlinearPostInvMap, nonlinearPostCDF_nonlinearPostMap ha, stdNormalQuantile_stdNormalCDF]

theorem nonlinearPostMap_nonlinearPostInvMap {a : ℝ} (ha : 0 < a) (b f u : ℝ) :
    nonlinearPostMap a b f (nonlinearPostInvMap a b f u) = u := by
  have hψ0 := logisticWeight_pos b f
  have hψ1 := logisticWeight_lt_one b f
  have hcdf : stdNormalCDF (nonlinearPostInvMap a b f u) = nonlinearPostCDF a b f u :=
    stdNormalCDF_stdNormalQuantile
      (nonlinearPostCDF_pos ha b f u) (nonlinearPostCDF_lt_one ha b f u)
  by_cases hu : 0 ≤ u
  · have hnotlt : ¬ stdNormalCDF (nonlinearPostInvMap a b f u) < 1 - logisticWeight b f := by
      rw [hcdf, nonlinearPostCDF_lt_threshold_iff ha]; exact not_lt.mpr hu
    have hmap : nonlinearPostMap a b f (nonlinearPostInvMap a b f u) =
        a * stdNormalQuantile
          ((stdNormalCDF (nonlinearPostInvMap a b f u) - 1 + 2 * logisticWeight b f) /
            (2 * logisticWeight b f)) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt
    have hcval : nonlinearPostCDF a b f u =
        1 - 2 * logisticWeight b f + 2 * logisticWeight b f * stdNormalCDF (u / a) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hu h
    rw [hmap, hcdf, hcval]
    have hsimp : (1 - 2 * logisticWeight b f +
        2 * logisticWeight b f * stdNormalCDF (u / a) - 1 + 2 * logisticWeight b f) /
        (2 * logisticWeight b f) = stdNormalCDF (u / a) := by field_simp [hψ0.ne']; ring
    rw [hsimp, stdNormalQuantile_stdNormalCDF, mul_div_cancel₀ _ ha.ne']
  · have hu' : u < 0 := not_le.mp hu
    have hlt : stdNormalCDF (nonlinearPostInvMap a b f u) < 1 - logisticWeight b f := by
      rw [hcdf, nonlinearPostCDF_lt_threshold_iff ha]; exact hu'
    have hmap : nonlinearPostMap a b f (nonlinearPostInvMap a b f u) =
        a * stdNormalQuantile
          (stdNormalCDF (nonlinearPostInvMap a b f u) / (2 * (1 - logisticWeight b f))) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hcval : nonlinearPostCDF a b f u =
        2 * (1 - logisticWeight b f) * stdNormalCDF (u / a) :=
      ite_eq_right_iff.mpr fun h ↦ absurd hu' (not_lt_of_ge h)
    rw [hmap, hcdf, hcval]
    have hsimp : (2 * (1 - logisticWeight b f) * stdNormalCDF (u / a)) /
        (2 * (1 - logisticWeight b f)) = stdNormalCDF (u / a) := by
      field_simp [(show 1 - logisticWeight b f ≠ 0 by linarith)]
    rw [hsimp, stdNormalQuantile_stdNormalCDF, mul_div_cancel₀ _ ha.ne']

private theorem strictMono_nonlinearPostMap {a : ℝ} (ha : 0 < a) (b f : ℝ) :
    StrictMono (nonlinearPostMap a b f) := by
  intro x₁ x₂ hx
  have hψ0 := logisticWeight_pos b f
  have hψ1 := logisticWeight_lt_one b f
  have hΦ := strictMono_stdNormalCDF hx
  by_cases h1 : stdNormalCDF x₁ < 1 - logisticWeight b f
  · by_cases h2 : stdNormalCDF x₂ < 1 - logisticWeight b f
    · obtain ⟨ha0, hahalf⟩ := postMap_left_arg_bounds h1
      obtain ⟨hb0, hbhalf⟩ := postMap_left_arg_bounds h2
      have hm1 : nonlinearPostMap a b f x₁ =
          a * stdNormalQuantile (stdNormalCDF x₁ / (2 * (1 - logisticWeight b f))) :=
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h
      have hm2 : nonlinearPostMap a b f x₂ =
          a * stdNormalQuantile (stdNormalCDF x₂ / (2 * (1 - logisticWeight b f))) :=
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h
      rw [hm1, hm2]
      exact mul_lt_mul_of_pos_left (strictMonoOn_stdNormalQuantile ⟨ha0, by linarith⟩
        ⟨hb0, by linarith⟩ (div_lt_div_of_pos_right hΦ (by linarith))) ha
    · exact lt_of_lt_of_le (nonlinearPostMap_lt_zero ha h1) (nonlinearPostMap_nonneg ha h2)
  · have h2 : ¬ stdNormalCDF x₂ < 1 - logisticWeight b f := fun hlt ↦ h1 (hΦ.trans hlt)
    obtain ⟨hahalf, ha1⟩ := postMap_right_arg_bounds h1
    obtain ⟨hbhalf, hb1⟩ := postMap_right_arg_bounds h2
    have hm1 : nonlinearPostMap a b f x₁ =
        a * stdNormalQuantile
          ((stdNormalCDF x₁ - 1 + 2 * logisticWeight b f) / (2 * logisticWeight b f)) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h h1
    have hm2 : nonlinearPostMap a b f x₂ =
        a * stdNormalQuantile
          ((stdNormalCDF x₂ - 1 + 2 * logisticWeight b f) / (2 * logisticWeight b f)) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h h2
    rw [hm1, hm2]
    exact mul_lt_mul_of_pos_left (strictMonoOn_stdNormalQuantile ⟨by linarith, ha1⟩
      ⟨by linarith, hb1⟩ (div_lt_div_of_pos_right (by linarith) (by linarith))) ha

private theorem measurable_nonlinearPostCDF (a b : ℝ) :
    Measurable (Function.uncurry (nonlinearPostCDF a b)) := by
  change Measurable fun p : ℝ × ℝ ↦
    if 0 ≤ p.2 then
      1 - 2 * logisticWeight b p.1 + 2 * logisticWeight b p.1 * stdNormalCDF (p.2 / a)
    else
      2 * (1 - logisticWeight b p.1) * stdNormalCDF (p.2 / a)
  have hψ := (measurable_logisticWeight b).comp
    (_root_.measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  have hΦ := measurable_stdNormalCDF.comp
    ((_root_.measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).div_const a)
  exact Measurable.ite (measurableSet_Ici.preimage _root_.measurable_snd)
    ((measurable_const.sub (measurable_const.mul hψ)).add ((measurable_const.mul hψ).mul hΦ))
    ((measurable_const.mul (measurable_const.sub hψ)).mul hΦ)

private theorem measurable_nonlinearPostMap (a b : ℝ) :
    Measurable (Function.uncurry (nonlinearPostMap a b)) := by
  change Measurable fun p : ℝ × ℝ ↦
    if stdNormalCDF p.2 < 1 - logisticWeight b p.1 then
      a * stdNormalQuantile (stdNormalCDF p.2 / (2 * (1 - logisticWeight b p.1)))
    else
      a * stdNormalQuantile
        ((stdNormalCDF p.2 - 1 + 2 * logisticWeight b p.1) / (2 * logisticWeight b p.1))
  have hψ := (measurable_logisticWeight b).comp
    (_root_.measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  have hΦ := measurable_stdNormalCDF.comp
    (_root_.measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  exact Measurable.ite (measurableSet_lt hΦ (measurable_const.sub hψ))
    (measurable_const.mul
      (measurable_stdNormalQuantile.comp (hΦ.div (measurable_const.mul (measurable_const.sub hψ)))))
    (measurable_const.mul
      (measurable_stdNormalQuantile.comp
        (((hΦ.sub measurable_const).add (measurable_const.mul hψ)).div (measurable_const.mul hψ))))

/-- Second component $\widehat{F}_2(y) = C_F^{-1}(\Phi(y))$ of the upper-triangular
Knothe–Rosenblatt map (Section 4.2, line 833). -/
noncomputable def nonlinearUpperSnd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) : ℝ :=
  nonlinearMarginalQuantile a b ha hb (stdNormalCDF y)

/-- Inverse second component $\widehat{G}_2(f) = \Phi^{-1}(C_F(f))$ of the upper-triangular
Knothe–Rosenblatt map. -/
noncomputable def nonlinearUpperInvSnd (b f : ℝ) : ℝ :=
  stdNormalQuantile (nonlinearMarginalCDF b f)

/-- First component $\widehat{F}_1(x, y) = F_{\mathrm{post}}(x; \widehat{F}_2(y))$ of the
upper-triangular Knothe–Rosenblatt map (Section 4.2, lines 828–831). -/
noncomputable def nonlinearUpperFst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) : ℝ :=
  nonlinearPostMap a b (nonlinearUpperSnd a b ha hb y) x

private theorem nonlinearUpperSnd_le_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y f : ℝ) :
    nonlinearUpperSnd a b ha hb y ≤ f ↔ y ≤ nonlinearUpperInvSnd b f := by
  simp only [nonlinearUpperSnd, nonlinearUpperInvSnd]
  constructor
  · intro hy
    have h1 := (strictMono_nonlinearMarginalCDF hb).monotone hy
    rw [nonlinearMarginalCDF_nonlinearMarginalQuantile a b ha hb
      (stdNormalCDF_pos y) (stdNormalCDF_lt_one y)] at h1
    rw [← strictMono_stdNormalCDF.le_iff_le, stdNormalCDF_stdNormalQuantile
      (nonlinearMarginalCDF_pos b f) (nonlinearMarginalCDF_lt_one b f)]
    exact h1
  · intro hy
    have h1 := strictMono_stdNormalCDF.monotone hy
    rw [stdNormalCDF_stdNormalQuantile
      (nonlinearMarginalCDF_pos b f) (nonlinearMarginalCDF_lt_one b f)] at h1
    rw [← (strictMono_nonlinearMarginalCDF hb).le_iff_le,
      nonlinearMarginalCDF_nonlinearMarginalQuantile a b ha hb
        (stdNormalCDF_pos y) (stdNormalCDF_lt_one y)]
    exact h1

private theorem measurable_nonlinearUpperSnd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Measurable (nonlinearUpperSnd a b ha hb) :=
  (nonlinearTargetMeasure a b ha hb).snd.measurable_quantile.comp measurable_stdNormalCDF

private theorem measurable_nonlinearUpperFst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Measurable (Function.uncurry (nonlinearUpperFst a b ha hb)) := by
  change Measurable fun p : ℝ × ℝ ↦ nonlinearPostMap a b (nonlinearUpperSnd a b ha hb p.2) p.1
  exact (measurable_nonlinearPostMap a b).comp
    (((measurable_nonlinearUpperSnd a b ha hb).comp _root_.measurable_snd).prodMk
      _root_.measurable_fst)

private theorem measurable_nonlinearPostInvMap (a b : ℝ) :
    Measurable (Function.uncurry fun u f ↦ nonlinearPostInvMap a b f u) := by
  change Measurable fun p : ℝ × ℝ ↦ stdNormalQuantile (nonlinearPostCDF a b p.2 p.1)
  exact measurable_stdNormalQuantile.comp
    ((measurable_nonlinearPostCDF a b).comp (_root_.measurable_snd.prodMk _root_.measurable_fst))

/-- Upper-triangular Knothe–Rosenblatt equivalence $\widehat{F}(x, y) = (\widehat{F}_1(x, y),
\widehat{F}_2(y))$ with inverse $\widehat{G}(u, f) = (F_{\mathrm{post}}^{-1}(u; f),
\widehat{G}_2(f))$ (Section 4.2, lines 826–834). -/
noncomputable def nonlinearUpperKR (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    UpperTriangularEquiv ℝ ℝ ℝ ℝ :=
  UpperTriangularEquiv.mkOfComponents
    (nonlinearUpperFst a b ha hb) (nonlinearUpperSnd a b ha hb)
    (fun u f ↦ nonlinearPostInvMap a b f u) (nonlinearUpperInvSnd b)
    (measurable_nonlinearUpperFst a b ha hb) (measurable_nonlinearUpperSnd a b ha hb)
    (measurable_nonlinearPostInvMap a b)
    (measurable_stdNormalQuantile.comp (continuous_nonlinearMarginalCDF b).measurable)
    (fun y ↦ by
      simp only [nonlinearUpperInvSnd, nonlinearUpperSnd]
      rw [nonlinearMarginalCDF_nonlinearMarginalQuantile a b ha hb
        (stdNormalCDF_pos y) (stdNormalCDF_lt_one y), stdNormalQuantile_stdNormalCDF])
    (fun f ↦ by
      simp only [nonlinearUpperSnd, nonlinearUpperInvSnd]
      rw [stdNormalCDF_stdNormalQuantile
        (nonlinearMarginalCDF_pos b f) (nonlinearMarginalCDF_lt_one b f),
        nonlinearMarginalQuantile_nonlinearMarginalCDF])
    (fun x f ↦ by
      have hsnd : nonlinearUpperSnd a b ha hb (nonlinearUpperInvSnd b f) = f := by
        simp only [nonlinearUpperSnd, nonlinearUpperInvSnd]
        rw [stdNormalCDF_stdNormalQuantile
          (nonlinearMarginalCDF_pos b f) (nonlinearMarginalCDF_lt_one b f),
          nonlinearMarginalQuantile_nonlinearMarginalCDF]
      simp only [nonlinearUpperFst, hsnd]
      exact nonlinearPostInvMap_nonlinearPostMap ha b f x)
    (fun u y ↦ by
      simp only [nonlinearUpperFst]
      exact nonlinearPostMap_nonlinearPostInvMap ha b (nonlinearUpperSnd a b ha hb y) u)

@[simp]
theorem nonlinearUpperKR_fst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (nonlinearUpperKR a b ha hb).fst x y = nonlinearUpperFst a b ha hb x y :=
  congrFun (congrFun (UpperTriangularEquiv.mkOfComponents_fst _ _ _ _ _ _ _ _ _ _ _ _) x) y

@[simp]
theorem nonlinearUpperKR_snd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (nonlinearUpperKR a b ha hb).snd y = nonlinearUpperSnd a b ha hb y :=
  congrFun (UpperTriangularEquiv.mkOfComponents_snd _ _ _ _ _ _ _ _ _ _ _ _) y

@[simp]
theorem nonlinearUpperKR_invFst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u f : ℝ) :
    (nonlinearUpperKR a b ha hb).invFst u f = nonlinearPostInvMap a b f u :=
  congrFun (congrFun (UpperTriangularEquiv.mkOfComponents_invFst _ _ _ _ _ _ _ _ _ _ _ _) u) f

@[simp]
theorem nonlinearUpperKR_invSnd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (f : ℝ) :
    (nonlinearUpperKR a b ha hb).invSnd f = nonlinearUpperInvSnd b f :=
  congrFun (UpperTriangularEquiv.mkOfComponents_invSnd _ _ _ _ _ _ _ _ _ _ _ _) f

private noncomputable def nonlinearMarginalDensity (b f : ℝ) : ℝ :=
  (1 / (2 * b)) *
    (ProbabilityTheory.gaussianPDFReal 0 1 ((f + 1) / b) +
      ProbabilityTheory.gaussianPDFReal 0 1 ((f - 1) / b))

private theorem nonlinearMarginalDensity_nonneg {b : ℝ} (hb : 0 < b) (f : ℝ) :
    0 ≤ nonlinearMarginalDensity b f := by
  unfold nonlinearMarginalDensity
  have h1 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 ((f + 1) / b)
  have h2 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 ((f - 1) / b)
  positivity

private noncomputable def nonlinearMarginalDensityNN {b : ℝ} (hb : 0 < b) (f : ℝ) : ℝ≥0 :=
  ⟨nonlinearMarginalDensity b f, nonlinearMarginalDensity_nonneg hb f⟩

private theorem measurable_nonlinearMarginalDensity (b : ℝ) :
    Measurable (nonlinearMarginalDensity b) := by
  unfold nonlinearMarginalDensity
  exact measurable_const.mul
    (((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp
        ((measurable_id.add measurable_const).div_const b)).add
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp
        ((measurable_id.sub measurable_const).div_const b)))

private theorem integrableOn_gaussianPDFReal_shift {b : ℝ} (hb : 0 < b) (c f : ℝ) :
    IntegrableOn (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 ((t + c) / b)) (Iic f) := by
  let v : ℝ≥0 := ⟨b ^ 2, sq_nonneg b⟩
  have hv_coe : (v : ℝ) = b ^ 2 := rfl
  have hrel : (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 ((t + c) / b)) =
      fun t ↦ b * ProbabilityTheory.gaussianPDFReal (-c) v t := by
    ext t
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (-c) v t, hv_coe,
      Real.sqrt_sq hb.le]
    have hsub : (t - -c) / b = (t + c) / b := by ring
    rw [hsub]; field_simp [hb.ne']
  rw [hrel]
  exact ((ProbabilityTheory.integrable_gaussianPDFReal (-c) v).const_mul b).integrableOn

private theorem setIntegral_Iic_div_gaussianPDFReal_shift {b : ℝ} (hb : 0 < b) (c f : ℝ) :
    ∫ t in Iic f, (1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((t + c) / b) =
      stdNormalCDF ((f + c) / b) := by
  let v : ℝ≥0 := ⟨b ^ 2, sq_nonneg b⟩
  have hv_coe : (v : ℝ) = b ^ 2 := rfl
  have hv : v ≠ 0 := fun h ↦ by
    have : b ^ 2 = 0 := by rw [← hv_coe, h, NNReal.coe_zero]
    nlinarith
  have hrel : (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 ((t + c) / b)) =
      fun t ↦ b * ProbabilityTheory.gaussianPDFReal (-c) v t := by
    ext t
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (-c) v t, hv_coe,
      Real.sqrt_sq hb.le]
    have hsub : (t - -c) / b = (t + c) / b := by ring
    rw [hsub]; field_simp [hb.ne']
  rw [integral_const_mul, hrel, integral_const_mul,
    TauCeti.Probability.integral_Iic_gaussianPDFReal (-c) hv f,
    stdNormalCDF, stdNormal, TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hsqrt2 : √(2 * (v : ℝ)) = √2 * b := by
    rw [hv_coe, Real.sqrt_mul zero_le_two, Real.sqrt_sq hb.le]
  have harg : (f - -c) / (√2 * b) = ((f + c) / b) / √2 := by field_simp [hb.ne']; ring
  rw [hsqrt2, harg]; field_simp [hb.ne']

private theorem snd_eq_withDensity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (nonlinearTargetMeasure a b ha hb).snd =
      volume.withDensity (fun f ↦ (nonlinearMarginalDensityNN hb f : ℝ≥0∞)) := by
  let ν : Measure ℝ := volume.withDensity (fun f ↦ (nonlinearMarginalDensityNN hb f : ℝ≥0∞))
  have hmeas : Measurable (fun f ↦ (nonlinearMarginalDensityNN hb f : ℝ≥0∞)) :=
    (measurable_nonlinearMarginalDensity b).subtype_mk.coe_nnreal_ennreal
  have hIic : ∀ f : ℝ, ν (Iic f) = ENNReal.ofReal (nonlinearMarginalCDF b f) := by
    intro f
    rw [withDensity_apply _ measurableSet_Iic]
    have hint1 := integrableOn_gaussianPDFReal_shift hb 1 f
    have hint2 : IntegrableOn
        (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 ((t - 1) / b)) (Iic f) := by
      convert integrableOn_gaussianPDFReal_shift hb (-1) f using 2 with t
    have hint : ∫ t in Iic f, nonlinearMarginalDensity b t = nonlinearMarginalCDF b f := by
      unfold nonlinearMarginalDensity nonlinearMarginalCDF
      have h1 := setIntegral_Iic_div_gaussianPDFReal_shift hb 1 f
      have h2 : ∫ t in Iic f,
          (1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((t - 1) / b) =
          stdNormalCDF ((f - 1) / b) := by
        convert setIntegral_Iic_div_gaussianPDFReal_shift hb (-1) f using 2 with t
      rw [integral_const_mul] at h1 h2
      have h1' : ∫ t in Iic f, ProbabilityTheory.gaussianPDFReal 0 1 ((t + 1) / b) =
          b * stdNormalCDF ((f + 1) / b) := by rw [← h1]; field_simp [hb.ne']
      have h2' : ∫ t in Iic f, ProbabilityTheory.gaussianPDFReal 0 1 ((t - 1) / b) =
          b * stdNormalCDF ((f - 1) / b) := by rw [← h2]; field_simp [hb.ne']
      rw [integral_const_mul, integral_add hint1 hint2, h1', h2']; field_simp [hb.ne']
    have heq_enn : (fun t ↦ (nonlinearMarginalDensityNN hb t : ℝ≥0∞)) =
        fun t ↦ ENNReal.ofReal (nonlinearMarginalDensity b t) :=
      funext fun t ↦ (ENNReal.ofReal_eq_coe_nnreal (nonlinearMarginalDensity_nonneg hb t)).symm
    rw [heq_enn]
    have hfin : (∫⁻ t in Iic f, ENNReal.ofReal (nonlinearMarginalDensity b t)) ≠ ⊤ := by
      intro htop
      have hzero : ∫ t in Iic f, nonlinearMarginalDensity b t = 0 := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall (nonlinearMarginalDensity_nonneg hb))
          (measurable_nonlinearMarginalDensity b).aestronglyMeasurable, htop]; rfl
      rw [hint] at hzero; linarith [nonlinearMarginalCDF_pos b f]
    have hconv : ∫ t in Iic f, nonlinearMarginalDensity b t =
        (∫⁻ t in Iic f, ENNReal.ofReal (nonlinearMarginalDensity b t)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (nonlinearMarginalDensity_nonneg hb))
        (measurable_nonlinearMarginalDensity b).aestronglyMeasurable
    rw [hint] at hconv; rw [hconv, ENNReal.ofReal_toReal hfin]
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hc : Filter.Tendsto (nonlinearMarginalCDF b) Filter.atTop (nhds 1) := by
      rw [← cdf_nonlinearTargetMeasure_snd a b ha hb]
      exact ProbabilityTheory.tendsto_cdf_atTop (nonlinearTargetMeasure a b ha hb).snd
    have htend1' : Filter.Tendsto (fun x : ℝ ↦ ENNReal.ofReal (nonlinearMarginalCDF b x))
        Filter.atTop (nhds (ν univ)) := by
      simpa only [hIic] using MeasureTheory.tendsto_measure_Iic_atTop ν
    exact tendsto_nhds_unique htend1'
      (by simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc)
  refine Measure.eq_of_cdf (nonlinearTargetMeasure a b ha hb).snd ν ?_
  ext f
  rw [cdf_nonlinearTargetMeasure_snd a b ha hb, ProbabilityTheory.cdf_eq_real (μ := ν),
    Measure.real, hIic, ENNReal.toReal_ofReal (nonlinearMarginalCDF_pos b f).le]

private theorem density_mul_one_sub_logisticWeight {b : ℝ} (hb : 0 < b) (f : ℝ) :
    nonlinearMarginalDensity b f * (2 * (1 - logisticWeight b f)) =
      (1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f + 1) / b) := by
  unfold nonlinearMarginalDensity logisticWeight
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp_ratio : Real.exp (-(((f - 1) / b) ^ 2 / 2)) =
      Real.exp (-(((f + 1) / b) ^ 2 / 2)) * Real.exp (2 * f / b ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hb.ne']; ring
  have hexp_inv : Real.exp (-2 * f / b ^ 2) = (Real.exp (2 * f / b ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have he1 := Real.exp_pos (-(((f + 1) / b) ^ 2 / 2))
  have he2 := Real.exp_pos (2 * f / b ^ 2)
  rw [hexp_ratio, hexp_inv]; field_simp [hb.ne', hsqrt.ne', he1.ne', he2.ne']; ring

private theorem density_mul_logisticWeight {b : ℝ} (hb : 0 < b) (f : ℝ) :
    nonlinearMarginalDensity b f * (2 * logisticWeight b f) =
      (1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f - 1) / b) := by
  unfold nonlinearMarginalDensity logisticWeight
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp_ratio : Real.exp (-(((f + 1) / b) ^ 2 / 2)) =
      Real.exp (-(((f - 1) / b) ^ 2 / 2)) * Real.exp (-2 * f / b ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hb.ne']; ring
  have he1 := Real.exp_pos (-(((f - 1) / b) ^ 2 / 2))
  have he2 := Real.exp_pos (-2 * f / b ^ 2)
  rw [hexp_ratio]; field_simp [hb.ne', hsqrt.ne', he1.ne', he2.ne']; ring

private theorem setIntegral_snd_nonlinearPostCDF (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u f : ℝ) :
    ∫ f' in Iic f, nonlinearPostCDF a b f' u ∂(nonlinearTargetMeasure a b ha hb).snd =
      if u < 0 then
        stdNormalCDF (u / a) * stdNormalCDF ((f + 1) / b)
      else
        (1 / 2) * stdNormalCDF ((f + 1) / b) +
          (stdNormalCDF (u / a) - 1 / 2) * stdNormalCDF ((f - 1) / b) := by
  rw [snd_eq_withDensity a b ha hb,
    setIntegral_withDensity_eq_setIntegral_smul (μ := volume) (f := nonlinearMarginalDensityNN hb)
      ((measurable_nonlinearMarginalDensity b).subtype_mk)
      (fun f' ↦ nonlinearPostCDF a b f' u) measurableSet_Iic]
  have hint_pos := integrableOn_gaussianPDFReal_shift hb 1 f
  have hint_neg : IntegrableOn
      (fun f' ↦ ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b)) (Iic f) := by
    convert integrableOn_gaussianPDFReal_shift hb (-1) f using 2 with t
  have hint1 := setIntegral_Iic_div_gaussianPDFReal_shift hb 1 f
  have hint2 : ∫ f' in Iic f,
      (1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b) =
      stdNormalCDF ((f - 1) / b) := by
    convert setIntegral_Iic_div_gaussianPDFReal_shift hb (-1) f using 2 with t
  by_cases hu : u < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hfun : (fun f' ↦ nonlinearMarginalDensityNN hb f' • nonlinearPostCDF a b f' u) =
        fun f' ↦ stdNormalCDF (u / a) *
          ((1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b)) := by
      ext f'
      have hcval : nonlinearPostCDF a b f' u =
          2 * (1 - logisticWeight b f') * stdNormalCDF (u / a) :=
        ite_eq_right_iff.mpr fun h ↦ absurd hu (not_lt_of_ge h)
      rw [NNReal.smul_def, smul_eq_mul, hcval]
      change nonlinearMarginalDensity b f' *
          (2 * (1 - logisticWeight b f') * stdNormalCDF (u / a)) = _
      calc nonlinearMarginalDensity b f' * (2 * (1 - logisticWeight b f') * stdNormalCDF (u / a))
          = (nonlinearMarginalDensity b f' * (2 * (1 - logisticWeight b f'))) *
              stdNormalCDF (u / a) := by ring
        _ = stdNormalCDF (u / a) *
              ((1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b)) := by
            rw [density_mul_one_sub_logisticWeight hb f']; ring
    rw [hfun, integral_const_mul, hint1]
  · have hu' : 0 ≤ u := not_lt.mp hu
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    have hfun : (fun f' ↦ nonlinearMarginalDensityNN hb f' • nonlinearPostCDF a b f' u) =
        fun f' ↦ (1 / 2) * ((1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b)) +
          (stdNormalCDF (u / a) - 1 / 2) *
            ((1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b)) := by
      ext f'
      have hcval : nonlinearPostCDF a b f' u =
          1 - 2 * logisticWeight b f' + 2 * logisticWeight b f' * stdNormalCDF (u / a) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hu' h
      rw [NNReal.smul_def, smul_eq_mul, hcval]
      have h1 := density_mul_logisticWeight hb f'
      change nonlinearMarginalDensity b f' *
          (1 - 2 * logisticWeight b f' + 2 * logisticWeight b f' * stdNormalCDF (u / a)) = _
      unfold nonlinearMarginalDensity at h1 ⊢
      calc ((1 / (2 * b)) * (ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b) +
              ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b))) *
            (1 - 2 * logisticWeight b f' + 2 * logisticWeight b f' * stdNormalCDF (u / a))
          = ((1 / (2 * b)) * (ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b) +
              ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b))) *
              (2 * logisticWeight b f') * (stdNormalCDF (u / a) - 1) +
            (1 / (2 * b)) * (ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b) +
              ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b)) := by ring
        _ = ((1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b)) *
              (stdNormalCDF (u / a) - 1) +
            (1 / (2 * b)) * (ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b) +
              ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b)) := by rw [h1]
        _ = (1 / 2) * ((1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' + 1) / b)) +
              (stdNormalCDF (u / a) - 1 / 2) *
                ((1 / b) * ProbabilityTheory.gaussianPDFReal 0 1 ((f' - 1) / b)) := by ring
    rw [hfun, integral_add ((hint_pos.const_mul _).const_mul _)
        ((hint_neg.const_mul _).const_mul _),
      integral_const_mul (1 / 2 : ℝ), integral_const_mul (stdNormalCDF (u / a) - 1 / 2),
      hint1, hint2]

private theorem map_nonlinearUpperSnd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    stdNormal.map (nonlinearUpperSnd a b ha hb) = (nonlinearTargetMeasure a b ha hb).snd := by
  have : IsProbabilityMeasure (stdNormal.map (nonlinearUpperSnd a b ha hb)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_nonlinearUpperSnd a b ha hb).aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext f
  rw [stdNormal.cdf_map _ (measurable_nonlinearUpperSnd a b ha hb).aemeasurable f,
    cdf_nonlinearTargetMeasure_snd a b ha hb]
  have hpre : nonlinearUpperSnd a b ha hb ⁻¹' Iic f = Iic (nonlinearUpperInvSnd b f) := by
    ext y; exact nonlinearUpperSnd_le_iff ha hb y f
  rw [hpre, stdNormal_real_Iic, nonlinearUpperInvSnd, stdNormalCDF_stdNormalQuantile
    (nonlinearMarginalCDF_pos b f) (nonlinearMarginalCDF_lt_one b f)]

private theorem map_nonlinearUpperKR_real_Iic_prod
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u f : ℝ) :
    ((stdNormal.prod stdNormal).map (nonlinearUpperKR a b ha hb).toEquiv).real (Iic u ×ˢ Iic f) =
      ∫ f' in Iic f, nonlinearPostCDF a b f' u ∂(nonlinearTargetMeasure a b ha hb).snd := by
  have hm_up := (nonlinearUpperKR a b ha hb).toEquiv.measurable
  have hrect : MeasurableSet (Iic u ×ˢ Iic f) := measurableSet_Iic.prod measurableSet_Iic
  rw [Measure.real_def, Measure.map_apply hm_up hrect, Measure.prod_apply_symm (hm_up hrect)]
  have hslice : ∀ y : ℝ,
      (fun x ↦ (x, y)) ⁻¹' ((nonlinearUpperKR a b ha hb).toEquiv ⁻¹' (Iic u ×ˢ Iic f)) =
      if y ≤ nonlinearUpperInvSnd b f then
        Iic (nonlinearPostInvMap a b (nonlinearUpperSnd a b ha hb y) u) else ∅ := by
    intro y; ext x
    simp only [mem_preimage, (nonlinearUpperKR a b ha hb).toEquiv_apply,
      nonlinearUpperKR_fst, nonlinearUpperKR_snd, mem_prod, mem_Iic, nonlinearUpperSnd_le_iff ha hb]
    by_cases hy : y ≤ nonlinearUpperInvSnd b f
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      simp only [hy, and_true, nonlinearUpperFst, mem_Iic]
      constructor
      · intro hx
        rw [← (strictMono_nonlinearPostMap ha b (nonlinearUpperSnd a b ha hb y)).le_iff_le,
          nonlinearPostMap_nonlinearPostInvMap ha]
        exact hx
      · intro hx
        rw [← (strictMono_nonlinearPostMap ha b (nonlinearUpperSnd a b ha hb y)).le_iff_le,
          nonlinearPostMap_nonlinearPostInvMap ha] at hx
        exact hx
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      simp [hy]
  have hinner : ∀ y : ℝ,
      stdNormal ((fun x ↦ (x, y)) ⁻¹' ((nonlinearUpperKR a b ha hb).toEquiv ⁻¹'
        (Iic u ×ˢ Iic f))) =
      ENNReal.ofReal (if y ≤ nonlinearUpperInvSnd b f then
        nonlinearPostCDF a b (nonlinearUpperSnd a b ha hb y) u else 0) := by
    intro y; rw [hslice y]
    split_ifs with hy
    · rw [← ProbabilityTheory.ofReal_cdf (μ := stdNormal), nonlinearPostInvMap,
        ← stdNormalCDF_def, stdNormalCDF_stdNormalQuantile
          (nonlinearPostCDF_pos ha b (nonlinearUpperSnd a b ha hb y) u)
          (nonlinearPostCDF_lt_one ha b (nonlinearUpperSnd a b ha hb y) u)]
    · simp
  simp_rw [hinner]
  have hmeas_g : Measurable (fun y : ℝ ↦ if y ≤ nonlinearUpperInvSnd b f then
      nonlinearPostCDF a b (nonlinearUpperSnd a b ha hb y) u else 0) :=
    Measurable.ite measurableSet_Iic
      ((measurable_nonlinearPostCDF a b).comp
        ((measurable_nonlinearUpperSnd a b ha hb).prodMk measurable_const)) measurable_const
  have hnn_g : ∀ y : ℝ, 0 ≤ if y ≤ nonlinearUpperInvSnd b f then
      nonlinearPostCDF a b (nonlinearUpperSnd a b ha hb y) u else 0 := by
    intro y; split_ifs
    · exact (nonlinearPostCDF_pos ha b (nonlinearUpperSnd a b ha hb y) u).le
    · exact le_rfl
  rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_g)
    hmeas_g.aestronglyMeasurable]
  have hind : (fun y : ℝ ↦ if y ≤ nonlinearUpperInvSnd b f then
      nonlinearPostCDF a b (nonlinearUpperSnd a b ha hb y) u else 0) =
      (Iic (nonlinearUpperInvSnd b f)).indicator
        (fun y ↦ nonlinearPostCDF a b (nonlinearUpperSnd a b ha hb y) u) := by
    ext y; simp [indicator]
  have hpre_f : nonlinearUpperSnd a b ha hb ⁻¹' Iic f = Iic (nonlinearUpperInvSnd b f) := by
    ext y; exact nonlinearUpperSnd_le_iff ha hb y f
  rw [hind, integral_indicator measurableSet_Iic, ← hpre_f, ← map_nonlinearUpperSnd a b ha hb]
  exact (setIntegral_map measurableSet_Iic
    ((measurable_nonlinearPostCDF a b).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (measurable_nonlinearUpperSnd a b ha hb).aemeasurable).symm

private theorem nonlinearTargetMeasure_real_Iic_prod
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u f : ℝ) :
    (nonlinearTargetMeasure a b ha hb).real (Iic u ×ˢ Iic f) =
      if u < 0 then
        stdNormalCDF (u / a) * stdNormalCDF ((f + 1) / b)
      else
        (1 / 2) * stdNormalCDF ((f + 1) / b) +
          (stdNormalCDF (u / a) - 1 / 2) * stdNormalCDF ((f - 1) / b) := by
  have hm_lo := (nonlinearLowerKR a b ha hb).toEquiv.measurable
  have hrect : MeasurableSet (Iic u ×ˢ Iic f) := measurableSet_Iic.prod measurableSet_Iic
  rw [nonlinearTargetMeasure, Measure.real_def, Measure.map_apply hm_lo hrect,
    Measure.prod_apply (hm_lo hrect)]
  have hinner : ∀ x : ℝ,
      stdNormal (Prod.mk x ⁻¹' ((nonlinearLowerKR a b ha hb).toEquiv ⁻¹'
        (Iic u ×ˢ Iic f))) =
      ENNReal.ofReal (if x ≤ u / a then
        stdNormalCDF ((f - nonlinSign x) / b) else 0) := by
    intro x
    have hset : Prod.mk x ⁻¹' ((nonlinearLowerKR a b ha hb).toEquiv ⁻¹' (Iic u ×ˢ Iic f)) =
        if x ≤ u / a then Iic ((f - nonlinSign x) / b) else ∅ := by
      ext y
      simp only [mem_preimage, (nonlinearLowerKR a b ha hb).toEquiv_apply,
        nonlinearLowerKR_fst, nonlinearLowerKR_snd, mem_prod, mem_Iic]
      by_cases hx : x ≤ u / a
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        have hax : a * x ≤ u := by rw [mul_comm]; exact (le_div_iff₀ ha).mp hx
        simp only [hax, true_and, mem_Iic, le_div_iff₀ hb]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        have hax : ¬ a * x ≤ u := fun h ↦ hx (by rw [le_div_iff₀ ha, mul_comm]; exact h)
        simp [hax]
    rw [hset]
    split_ifs with hx
    · rw [← ProbabilityTheory.ofReal_cdf (μ := stdNormal)]; rfl
    · simp
  simp_rw [hinner]
  have hmeas_h : Measurable (fun x : ℝ ↦ if x ≤ u / a then
      stdNormalCDF ((f - nonlinSign x) / b) else 0) :=
    Measurable.ite measurableSet_Iic
      (measurable_stdNormalCDF.comp ((measurable_const.sub measurable_nonlinSign).div_const b))
      measurable_const
  have hnn_h : ∀ x : ℝ, 0 ≤ if x ≤ u / a then
      stdNormalCDF ((f - nonlinSign x) / b) else 0 := by
    intro x; split_ifs
    · exact (stdNormalCDF_pos _).le
    · exact le_rfl
  rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_h)
    hmeas_h.aestronglyMeasurable]
  have hind : (fun x : ℝ ↦ if x ≤ u / a then
      stdNormalCDF ((f - nonlinSign x) / b) else 0) =
      (Iic (u / a)).indicator (fun x ↦ stdNormalCDF ((f - nonlinSign x) / b)) := by
    ext x; simp [indicator]
  rw [hind, integral_indicator measurableSet_Iic]
  by_cases hu : u < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hcongr : EqOn (fun x ↦ stdNormalCDF ((f - nonlinSign x) / b))
        (fun _ ↦ stdNormalCDF ((f + 1) / b)) (Iic (u / a)) := by
      intro x hx; dsimp only
      rw [nonlinSign_of_neg (lt_of_le_of_lt hx (div_neg_of_neg_of_pos hu ha))]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, setIntegral_const, smul_eq_mul,
      stdNormal_real_Iic]
  · have hu' : 0 ≤ u := not_lt.mp hu
    have hua : 0 ≤ u / a := div_nonneg hu' ha.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    have hunion : Iic (u / a) = Iio 0 ∪ Icc 0 (u / a) := (Iio_union_Icc_eq_Iic hua).symm
    have hint_on : IntegrableOn (fun x ↦ stdNormalCDF ((f - nonlinSign x) / b))
        (Iic (u / a)) stdNormal :=
      Integrable.integrableOn (Integrable.of_bound
        (measurable_stdNormalCDF.comp
          ((measurable_const.sub measurable_nonlinSign).div_const b)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_pos _).le]
          exact (stdNormalCDF_lt_one _).le))
    have hdisj0 : Disjoint (Iio (0 : ℝ)) (Icc 0 (u / a)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1
    rw [hunion, setIntegral_union hdisj0 measurableSet_Icc
      (hint_on.mono_set (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hua)))
      (hint_on.mono_set Icc_subset_Iic_self)]
    have hcongr1 : EqOn (fun x ↦ stdNormalCDF ((f - nonlinSign x) / b))
        (fun _ ↦ stdNormalCDF ((f + 1) / b)) (Iio 0) := by
      intro x hx; dsimp only; rw [nonlinSign_of_neg hx]; ring_nf
    have hcongr2 : EqOn (fun x ↦ stdNormalCDF ((f - nonlinSign x) / b))
        (fun _ ↦ stdNormalCDF ((f - 1) / b)) (Icc 0 (u / a)) := by
      intro x hx; dsimp only; rw [nonlinSign_of_nonneg hx.1]
    rw [setIntegral_congr_fun measurableSet_Iio hcongr1,
      setIntegral_congr_fun measurableSet_Icc hcongr2,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, stdNormal_real_Iio 0,
      stdNormalCDF_zero]
    have hIcc : stdNormal.real (Icc 0 (u / a)) = stdNormalCDF (u / a) - 1 / 2 := by
      have hadd := measureReal_union (μ := stdNormal) hdisj0 measurableSet_Icc
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [← hunion, stdNormal_real_Iic, stdNormal_real_Iio 0, stdNormalCDF_zero] at hadd
      linarith
    rw [hIcc]

/-- Pushing $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ forward along the upper-triangular
Knothe–Rosenblatt map $\widehat{F}$ yields the target joint measure $\mu_{U,F}$
(Section 4.2, lines 826–834). -/
theorem map_nonlinearUpperKR (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (stdNormal.prod stdNormal).map (nonlinearUpperKR a b ha hb).toEquiv =
      nonlinearTargetMeasure a b ha hb := by
  let C : Set (Set ℝ) := range Set.Iic
  have hspan : IsCountablySpanning C :=
    ⟨fun n : ℕ ↦ Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩,
      iUnion_Iic_of_not_bddAbove_range fun ⟨B, hB⟩ ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt B
        exact not_lt.mpr (hB ⟨n, rfl⟩) hn⟩
  have hpi : IsPiSystem (image2 (· ×ˢ ·) C C) :=
    IsPiSystem.prod isPiSystem_Iic isPiSystem_Iic
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      generateFrom (image2 (· ×ˢ ·) C C) := by
    have hb1 : (inferInstance : MeasurableSpace ℝ) = generateFrom C :=
      BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)
    rw [← generateFrom_prod_eq hspan hspan, ← hb1]
  have : IsProbabilityMeasure
      ((stdNormal.prod stdNormal).map (nonlinearUpperKR a b ha hb).toEquiv) :=
    (Measure.isProbabilityMeasure_map_iff
      (nonlinearUpperKR a b ha hb).toEquiv.measurable.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite (image2 (· ×ˢ ·) C C) hgen hpi ?_ ?_
  · rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨f, rfl⟩, rfl⟩
    dsimp only
    refine (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
      ((congrArg ENNReal.ofReal ?_).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))
    exact (map_nonlinearUpperKR_real_Iic_prod a b ha hb u f).trans
      ((setIntegral_snd_nonlinearPostCDF a b ha hb u f).trans
        (nonlinearTargetMeasure_real_Iic_prod a b ha hb u f).symm)
  · simp

end MarginalAndPosterior

section ReversibleSimulatorInstance

/-- Reversible Simulator $S = \mathrm{reversibleSimulatorOfTriangular}\ \widecheck{F}\ \widehat{F}$
for the nonlinear two-dimensional model (Section 4.2, line 837). -/
noncomputable def nonlinearRS (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  reversibleSimulatorOfTriangular (nonlinearLowerKR a b ha hb) (nonlinearUpperKR a b ha hb)

/-- Explicit formula for the lower-triangular factor $L(u, y) = (u, \mathrm{sign}(u) + b y)$
(Section 4.2, lines 840–842). -/
theorem lowerLikelihoodLift_nonlinearLowerKR_apply
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u y : ℝ) :
    lowerLikelihoodLift (nonlinearLowerKR a b ha hb) (u, y) =
      (u, nonlinSign u + b * y) := by
  simp [nonlinSign_div_pos ha u]

/-- Explicit formula for the upper-triangular factor
$U(u, f) = (\Phi^{-1}(C_{U \mid F = f}(u)), f)$ (Section 4.2, lines 838–847). -/
theorem upperPosteriorLift_nonlinearUpperKR_apply
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u f : ℝ) :
    upperPosteriorLift (nonlinearUpperKR a b ha hb) (u, f) =
      (stdNormalQuantile (nonlinearPostCDF a b f u), f) := by
  rw [upperPosteriorLift_apply, UpperTriangularEquiv.posteriorEquiv_symm_apply,
    nonlinearUpperKR_invFst]
  rfl

/-- Decomposition $S = U \circ L$ for the nonlinear Reversible Simulator
(Section 4.2, line 837). -/
theorem nonlinearRS_eq_trans (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    nonlinearRS a b ha hb =
      (lowerLikelihoodLift (nonlinearLowerKR a b ha hb)).trans
        (upperPosteriorLift (nonlinearUpperKR a b ha hb)) :=
  reversibleSimulatorOfTriangular_eq_trans (nonlinearLowerKR a b ha hb) (nonlinearUpperKR a b ha hb)

/-- Verification that `nonlinearRS a b ha hb` is a Reversible Simulator for
$\mu_X = \mathcal{N}(0, 1)$, $\mu_Y = \mathcal{N}(0, 1)$, and
$\mu_{U,F} = \widecheck{F}_\# (\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1))$
(Section 4.2, line 837). -/
theorem isReversibleSimulator_nonlinearRS (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsReversibleSimulator (nonlinearRS a b ha hb)
      stdNormal stdNormal (nonlinearTargetMeasure a b ha hb) :=
  isReversibleSimulator_of_triangular
    (nonlinearLowerKR a b ha hb) (nonlinearUpperKR a b ha hb)
    rfl (map_nonlinearUpperKR a b ha hb)

/-- Concrete non-vacuity witness at the benchmark parameters $a = 1$, $b = 1/3$
(Section 4.2, line 849, Figure 3). -/
theorem exists_nonlinearRS_benchmark_witness :
    let ha : (0 : ℝ) < 1 := zero_lt_one
    let hb : (0 : ℝ) < 1 / 3 := by norm_num
    ∃ S : ℝ × ℝ ≃ᵐ ℝ × ℝ,
      IsReversibleSimulator S stdNormal stdNormal (nonlinearTargetMeasure 1 (1 / 3) ha hb) ∧
        S = (lowerLikelihoodLift (nonlinearLowerKR 1 (1 / 3) ha hb)).trans
          (upperPosteriorLift (nonlinearUpperKR 1 (1 / 3) ha hb)) := by
  intro ha hb
  exact ⟨nonlinearRS 1 (1 / 3) ha hb,
    isReversibleSimulator_nonlinearRS 1 (1 / 3) ha hb,
    nonlinearRS_eq_trans 1 (1 / 3) ha hb⟩

private theorem realSign_mul_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Real.sign (a * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hx)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos ha hx)]

private theorem realSign_div_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Real.sign (u / a) = Real.sign u := by
  rw [div_eq_inv_mul]; exact realSign_mul_pos (inv_pos.mpr ha) u

private theorem measurable_realSign : Measurable Real.sign := by
  change Measurable (fun x : ℝ ↦ if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0)
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Lower-triangular Knothe–Rosenblatt equivalence using Mathlib's `Real.sign` (`Real.sign 0 = 0`)
instead of `nonlinSign`. -/
noncomputable def nonlinearLowerKRRealSign (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    LowerTriangularEquiv ℝ ℝ ℝ ℝ :=
  LowerTriangularEquiv.mkOfComponents
    (fun x ↦ a * x) (fun x y ↦ Real.sign x + b * y)
    (fun u ↦ u / a) (fun u f ↦ (f - Real.sign u) / b)
    (measurable_const.mul measurable_id)
    ((measurable_realSign.comp measurable_fst).add (measurable_const.mul measurable_snd))
    (measurable_id.div_const a)
    ((measurable_snd.sub (measurable_realSign.comp measurable_fst)).div_const b)
    (fun x ↦ mul_div_cancel_left₀ x ha.ne') (fun u ↦ mul_div_cancel₀ u ha.ne')
    (fun u y ↦ by rw [realSign_div_pos ha u]; field_simp [hb.ne']; ring)
    (fun x f ↦ by rw [realSign_mul_pos ha x]; field_simp [hb.ne']; ring)

private theorem nonlinearLowerKRRealSign_fst (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (nonlinearLowerKRRealSign a b ha hb).fst x = a * x :=
  congrFun (LowerTriangularEquiv.mkOfComponents_fst _ _ _ _ _ _ _ _ _ _ _ _) x

private theorem nonlinearLowerKRRealSign_snd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (nonlinearLowerKRRealSign a b ha hb).snd x y = Real.sign x + b * y :=
  congrFun (congrFun (LowerTriangularEquiv.mkOfComponents_snd _ _ _ _ _ _ _ _ _ _ _ _) x) y

/-- Pushing $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ forward through `nonlinearLowerKRRealSign`
yields the exact same joint target measure `nonlinearTargetMeasure a b ha hb` (since
$\mathcal{N}(0, 1)(\{0\}) = 0$). -/
theorem nonlinearTargetMeasure_eq_map_realSign (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (stdNormal.prod stdNormal).map (nonlinearLowerKRRealSign a b ha hb).toEquiv =
      nonlinearTargetMeasure a b ha hb := by
  refine Measure.map_congr ?_
  have h0 : stdNormal {0} = 0 :=
    (stdNormal.continuousAt_cdf_iff 0).mp continuous_stdNormalCDF.continuousAt
  have hprod0 : (stdNormal.prod stdNormal) ({(0 : ℝ)} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, h0, zero_mul]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ⟨x, y⟩ hp ↦ ?_) hprod0
  simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true] at hp ⊢
  by_contra hx0
  apply hp
  have hs : Real.sign x = nonlinSign x := by
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · rw [Real.sign_of_neg hx, nonlinSign_of_neg hx]
    · rw [Real.sign_of_pos hx, nonlinSign_of_nonneg hx.le]
  rw [(nonlinearLowerKRRealSign a b ha hb).toEquiv_apply (x, y),
    (nonlinearLowerKR a b ha hb).toEquiv_apply (x, y),
    nonlinearLowerKRRealSign_fst, nonlinearLowerKRRealSign_snd,
    nonlinearLowerKR_fst, nonlinearLowerKR_snd, hs]

/-- Using `Real.sign` (`Real.sign 0 = 0`) in the lower-triangular factor still yields a valid
Reversible Simulator for `stdNormal`, `stdNormal`, and `nonlinearTargetMeasure a b ha hb`. -/
theorem isReversibleSimulator_nonlinearRS_realSign (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsReversibleSimulator
      (reversibleSimulatorOfTriangular (nonlinearLowerKRRealSign a b ha hb)
        (nonlinearUpperKR a b ha hb))
      stdNormal stdNormal (nonlinearTargetMeasure a b ha hb) :=
  isReversibleSimulator_of_triangular
    (nonlinearLowerKRRealSign a b ha hb) (nonlinearUpperKR a b ha hb)
    (nonlinearTargetMeasure_eq_map_realSign a b ha hb) (map_nonlinearUpperKR a b ha hb)

end ReversibleSimulatorInstance

end Papers.arxiv_2509_03910
