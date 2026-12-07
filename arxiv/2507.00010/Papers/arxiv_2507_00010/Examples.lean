module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The 2p order
   Heisenberg-Pauli-Weyl uncertainty principles related to the offset linear canonical
   transform", arXiv:2507.00010 (v2), https://arxiv.org/abs/2507.00010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00010.HwShwUncertainty

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Example 1, Comparison Function $G(r)$, and Sharpness Analysis (`arXiv:2507.00010v2`)

This module formalizes Example 1, Table 1, `\eqref{84}`, and Figures 1–2 from Section 4 of
Jia-Yin Peng and Bing-Zhao Li, *"The $2p$ order Heisenberg–Pauli–Weyl
uncertainty principles related to the offset linear canonical transform"*, `arXiv:2507.00010v2`
(with Section 3 → 4 specialization bridges in `Papers.arxiv_2507_00010.ExampleBridges` and
Examples 2–3 in `Papers.arxiv_2507_00010.Benchmarks`):

1. **Shifted Gaussian integrability**: integrability helpers for centered and exponentially
   shifted real Gaussians on $\mathbb{R}$.
2. **Comparison function $G(r)$ and universal bound dominance**: defines `shwComparisonDiff`,
   `tableBoundSHW`, and `tableBoundHPW`, proves $\frac{3}{4}(1 + r/2) < G(r)$ for all $r > 0$,
   $\lim_{r \to 0^+} G(r) = 3/4$, strict monotonicity of $G$ on $(0, \infty)$, scalar shift
   equality for Figure 1(a), the $A = 0$ strict gap for Figure 1(b), the $A = 1$ strict gap for
   Figures 1(c)/1.1, and `\eqref{84}`.
3. **Chirped Gaussian benchmark signal and strict sharpness**: evaluates exact moments and bounds of
   `exampleSignal`, and proves the strict unit-norm $L^2(\mathbb{R})$ inequality $Q_2(h) < Q_1$.

## Main declarations

* `Papers.arxiv_2507_00010.integrable_exp_neg_mul_sq_sub`,
  `Papers.arxiv_2507_00010.integrable_mul_exp_neg_mul_sq_sub`,
  `Papers.arxiv_2507_00010.integrable_sq_mul_exp_neg_mul_sq_sub`: integrability of exponentially
  shifted Gaussian moments.
* `Papers.arxiv_2507_00010.shwComparisonDiff`, `Papers.arxiv_2507_00010.shwComparisonDiff_def`,
  `Papers.arxiv_2507_00010.tableBoundSHW`, `Papers.arxiv_2507_00010.tableBoundSHW_def`,
  `Papers.arxiv_2507_00010.tableBoundHPW`, `Papers.arxiv_2507_00010.tableBoundHPW_def`,
  `Papers.arxiv_2507_00010.lt_shwComparisonDiff`,
  `Papers.arxiv_2507_00010.shwComparisonDiff_pos`,
  `Papers.arxiv_2507_00010.tendsto_shwComparisonDiff_zero_right`,
  `Papers.arxiv_2507_00010.strictMonoOn_shwComparisonDiff`,
  `Papers.arxiv_2507_00010.tableBoundSHW_sub_tableBoundHPW`,
  `Papers.arxiv_2507_00010.tableBoundHPW_lt_tableBoundSHW`,
  `Papers.arxiv_2507_00010.sqrt_tableBoundHPW_lt_sqrt_tableBoundSHW`,
  `Papers.arxiv_2507_00010.tableBoundSHW_eq_of_scalar_shift`,
  `Papers.arxiv_2507_00010.exists_scalar_shift_tableBoundSHW_eq`,
  `Papers.arxiv_2507_00010.sqrt_tableBoundHPW_add_one_lt_sqrt_tableBoundSHW`: comparison function
  $G(r)$, limit and monotonicity, scalar shift equality, and strict dominance of SHW over HPW.
* `Papers.arxiv_2507_00010.exampleSignal`, `Papers.arxiv_2507_00010.exampleSignal_apply`,
  `Papers.arxiv_2507_00010.norm_exampleSignal`,
  `Papers.arxiv_2507_00010.norm_sq_exampleSignal`, `Papers.arxiv_2507_00010.exampleWeight`,
  `Papers.arxiv_2507_00010.exampleWeight_apply`,
  `Papers.arxiv_2507_00010.exampleSignal_spatial_second_moment`,
  `Papers.arxiv_2507_00010.exampleSignal_olct_second_moment`,
  `Papers.arxiv_2507_00010.exampleSignal_moment_prod`,
  `Papers.arxiv_2507_00010.exampleSignal_hpw_integral`,
  `Papers.arxiv_2507_00010.exampleSignal_hpw_bound_sq`: exact moment and HPW bound evaluations.
* `Papers.arxiv_2507_00010.exampleSpatialMod`,
  `Papers.arxiv_2507_00010.exampleSpatialMod_apply`,
  `Papers.arxiv_2507_00010.exampleFreqMod`, `Papers.arxiv_2507_00010.exampleFreqMod_apply`,
  `Papers.arxiv_2507_00010.exampleShwShift`, `Papers.arxiv_2507_00010.exampleShwShift_def`,
  `Papers.arxiv_2507_00010.exampleShwBoundSq`,
  `Papers.arxiv_2507_00010.exampleShwBoundSq_def`,
  `Papers.arxiv_2507_00010.exampleShwBound`, `Papers.arxiv_2507_00010.exampleShwBound_def`,
  `Papers.arxiv_2507_00010.tableBoundHPW_le_exampleShwBoundSq`,
  `Papers.arxiv_2507_00010.tableBoundHPW_lt_exampleShwBoundSq`,
  `Papers.arxiv_2507_00010.exampleShwBoundSq_lt_tableBoundSHW`,
  `Papers.arxiv_2507_00010.exampleShwBound_lt_sqrt_tableBoundSHW`,
  `Papers.arxiv_2507_00010.exists_unit_lp_exampleShwShift_pos`,
  `Papers.arxiv_2507_00010.exists_unit_lp_strict_chain`,
  `Papers.arxiv_2507_00010.exampleSignal_hpw_lt_moment_prod`,
  `Papers.arxiv_2507_00010.exampleSignal_shw_lt_moment_prod`,
  `Papers.arxiv_2507_00010.exists_unit_lp_exampleSignal_shw_strict`: unit-norm $L^2(\mathbb{R})$
  SHW shift functional and strict inequality chain $Q_{\mathrm{HPW}} < Q_2(h) < Q_1$.

## Source correspondence

* Section 4, Example 1, Table 1,
  Equation `\eqref{84}`, and Figures 1–2:
  `shwComparisonDiff`, `tendsto_shwComparisonDiff_zero_right`, `strictMonoOn_shwComparisonDiff`,
  `tableBoundHPW_lt_tableBoundSHW`, `tableBoundSHW_eq_of_scalar_shift`,
  `sqrt_tableBoundHPW_lt_sqrt_tableBoundSHW`, `sqrt_tableBoundHPW_add_one_lt_sqrt_tableBoundSHW`,
  `exampleSignal`, `exampleShwBoundSq_lt_tableBoundSHW`.

## Formalization Notes

* In Example 1, Figure 1(a), and Example 2, the text states that choosing
  $A = \|u\| x_0 - \|v\| y_0$ for a unit-norm function $h \in L^2(\mathbb{R})$ achieves equality
  $Q_1 = Q_2$ in the SHW uncertainty inequality for the signal `exampleSignal`. As proved in
  `exampleShwBound_lt_sqrt_tableBoundSHW`, for every unit-norm $h \in L^2(\mathbb{R})$ the strict
  Cauchy–Schwarz inequality $\langle |u|, |v| \rangle < \|u\| \|v\|$ and strict positivity
  $x_0(h), y_0(h) > 0$ force $Q_2(h) < Q_1$ strictly, whereas $Q_1 = Q_2$ occurs only when $A$ is
  treated as an unconstrained real scalar parameter $A = \pm \frac{1}{2}\sqrt{2\pi \mathrm{e}^{r/2}
  G(r)}$ rather than evaluated via a unit-norm $h \in L^2(\mathbb{R})$.
* Examples 2–3 determinant and scaling-factor errata are formalized in
  `Papers.arxiv_2507_00010.Benchmarks` (`example2_printed_quadruple_det`,
  `example3_printed_quadruple_det`, `example2_numerical_sqrt_bound`) and logged in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ENNReal InnerProductSpace MatrixGroups RealInnerProductSpace Real Topology

namespace Papers.arxiv_2507_00010

section GaussianIntegrabilityHelpers

private lemma integrable_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-c * t ^ 2)) volume := by
  refine (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.rpow_two]

private lemma exp_neg_mul_sq_sub_eq {c : ℝ} (hc : 0 < c) (α t : ℝ) :
    Real.exp (-c * t ^ 2 - 2 * α * t) =
      Real.exp (α ^ 2 / c) * Real.exp (-c * (t + α / c) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp [hc.ne']
  ring

/-- Integrability of the exponentially shifted Gaussian `t ↦ Real.exp (-c * t ^ 2 - 2 * α * t)`.
-/
theorem integrable_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * t ^ 2 - 2 * α * t)) volume := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (α ^ 2 / c) * Real.exp (-c * (t + α / c) ^ 2))
      volume :=
    ((integrable_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul
      (Real.exp (α ^ 2 / c))
  exact h1.congr (Eventually.of_forall fun t ↦ (exp_neg_mul_sq_sub_eq hc α t).symm)

/-- Integrability of the first moment `t ↦ t * Real.exp (-c * t ^ 2 - 2 * α * t)`. -/
theorem integrable_mul_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Integrable (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2 - 2 * α * t)) volume := by
  have h1 := ((integrable_mul_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul
    (Real.exp (α ^ 2 / c))
  have h2 := ((integrable_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul
    (Real.exp (α ^ 2 / c) * (α / c))
  refine (h1.sub h2).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.sub_apply, Function.comp_apply]
  rw [exp_neg_mul_sq_sub_eq hc α t]
  ring

/-- Integrability of the second moment `t ↦ t ^ 2 * Real.exp (-c * t ^ 2 - 2 * α * t)`. -/
theorem integrable_sq_mul_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-c * t ^ 2 - 2 * α * t)) volume := by
  have h1 := ((integrable_sq_mul_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul
    (Real.exp (α ^ 2 / c))
  have h2 := ((integrable_mul_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul
    (2 * (α / c) * Real.exp (α ^ 2 / c))
  have h3 := ((integrable_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul
    ((α / c) ^ 2 * Real.exp (α ^ 2 / c))
  refine ((h1.sub h2).add h3).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  rw [exp_neg_mul_sq_sub_eq hc α t]
  ring

end GaussianIntegrabilityHelpers

/-! ### Part 2: Comparison Function $G(r)$ and Universal Strict Inequality -/

section ComparisonFunction

/-- Comparison function `G(r) = exp(r / 2) * (1 / (2 * r) + 1) - 1 / (2 * r) * (1 + r / 2)^2`
measuring the excess of the SHW lower bound over the HPW lower bound on the exponential-weight
chirped Gaussian benchmark family. -/
@[expose]
def shwComparisonDiff (r : ℝ) : ℝ :=
  Real.exp (r / 2) * (1 / (2 * r) + 1) - 1 / (2 * r) * (1 + r / 2) ^ 2

/-- Definitional unfolding of `shwComparisonDiff`. -/
@[simp, grind =]
theorem shwComparisonDiff_def (r : ℝ) :
    shwComparisonDiff r =
      Real.exp (r / 2) * (1 / (2 * r) + 1) - 1 / (2 * r) * (1 + r / 2) ^ 2 :=
  rfl

/-- Squared SHW uncertainty bound `(b^2 / 2) * π * exp(r) * (1 / (2 * r) + 1)` on the
exponential-weight chirped Gaussian benchmark family. -/
@[expose]
def tableBoundSHW (b r : ℝ) : ℝ :=
  b ^ 2 / 2 * Real.pi * Real.exp r * (1 / (2 * r) + 1)

/-- Definitional unfolding of `tableBoundSHW`. -/
@[simp, grind =]
theorem tableBoundSHW_def (b r : ℝ) :
    tableBoundSHW b r = b ^ 2 / 2 * Real.pi * Real.exp r * (1 / (2 * r) + 1) :=
  rfl

/-- Squared HPW uncertainty bound `(b^2 / 4) * (π / r) * exp(r / 2) * (1 + r / 2)^2` on the
exponential-weight chirped Gaussian benchmark family. -/
@[expose]
def tableBoundHPW (b r : ℝ) : ℝ :=
  b ^ 2 / 4 * (Real.pi / r) * Real.exp (r / 2) * (1 + r / 2) ^ 2

/-- Definitional unfolding of `tableBoundHPW`. -/
@[simp, grind =]
theorem tableBoundHPW_def (b r : ℝ) :
    tableBoundHPW b r = b ^ 2 / 4 * (Real.pi / r) * Real.exp (r / 2) * (1 + r / 2) ^ 2 :=
  rfl

/-- Explicit linear lower bound `3 / 4 * (1 + r / 2) < shwComparisonDiff r` for all `r > 0`,
derived from `Real.add_one_lt_exp`. -/
theorem lt_shwComparisonDiff {r : ℝ} (hr : 0 < r) :
    3 / 4 * (1 + r / 2) < shwComparisonDiff r := by
  rw [shwComparisonDiff_def]
  have hexp : 1 + r / 2 < Real.exp (r / 2) := by
    linarith [Real.add_one_lt_exp (by positivity : r / 2 ≠ 0)]
  have hpos : 0 < 1 / (2 * r) + 1 := by positivity
  have hmul : (1 + r / 2) * (1 / (2 * r) + 1) < Real.exp (r / 2) * (1 / (2 * r) + 1) :=
    mul_lt_mul_of_pos_right hexp hpos
  have hid : (1 + r / 2) * (1 / (2 * r) + 1) - 1 / (2 * r) * (1 + r / 2) ^ 2 =
      3 / 4 * (1 + r / 2) := by
    field_simp
    ring
  linarith

/-- Strict positivity `0 < shwComparisonDiff r` for every `r > 0`. -/
theorem shwComparisonDiff_pos {r : ℝ} (hr : 0 < r) : 0 < shwComparisonDiff r := by
  linarith [lt_shwComparisonDiff hr]

/-- Exact difference identity between `tableBoundSHW b r` and `tableBoundHPW b r` for `r > 0`. -/
theorem tableBoundSHW_sub_tableBoundHPW (b r : ℝ) (hr : 0 < r) :
    tableBoundSHW b r - tableBoundHPW b r =
      b ^ 2 / 2 * Real.pi * Real.exp (r / 2) * shwComparisonDiff r := by
  rw [tableBoundSHW_def, tableBoundHPW_def, shwComparisonDiff_def,
    show r = r / 2 + r / 2 by ring, Real.exp_add]
  field_simp
  ring_nf

/-- Universal strict inequality `tableBoundHPW b r < tableBoundSHW b r` for all `b ≠ 0` and
`r > 0`. -/
theorem tableBoundHPW_lt_tableBoundSHW {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    tableBoundHPW b r < tableBoundSHW b r := by
  have hdiff := tableBoundSHW_sub_tableBoundHPW b r hr
  have hpos : 0 < b ^ 2 / 2 * Real.pi * Real.exp (r / 2) * shwComparisonDiff r :=
    mul_pos (by positivity) (shwComparisonDiff_pos hr)
  linarith

/-- Square-root comparison `Real.sqrt (tableBoundHPW b r) < Real.sqrt (tableBoundSHW b r)` for all
`b ≠ 0` and `r > 0`. -/
theorem sqrt_tableBoundHPW_lt_sqrt_tableBoundSHW {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    Real.sqrt (tableBoundHPW b r) < Real.sqrt (tableBoundSHW b r) := by
  refine Real.sqrt_lt_sqrt ?_ (tableBoundHPW_lt_tableBoundSHW hb hr)
  rw [tableBoundHPW_def]
  positivity

/-- Figure 1(a) unconstrained scalar shift equality: treating $A \in \mathbb{R}$ as a free
real scalar with $A^2 = \frac{1}{2}\pi e^{r/2} G(r)$ achieves exact equality
$\sqrt{\mathrm{tableBoundHPW}(b, r) + b^2 A^2} = \sqrt{\mathrm{tableBoundSHW}(b, r)}$. -/
theorem tableBoundSHW_eq_of_scalar_shift {b r A : ℝ} (hr : 0 < r)
    (hA : A ^ 2 = (1 / 2) * Real.pi * Real.exp (r / 2) * shwComparisonDiff r) :
    Real.sqrt (tableBoundHPW b r + b ^ 2 * A ^ 2) = Real.sqrt (tableBoundSHW b r) := by
  have hdiff := tableBoundSHW_sub_tableBoundHPW b r hr
  have heq : tableBoundHPW b r + b ^ 2 * A ^ 2 = tableBoundSHW b r := by
    rw [hA]
    linarith
  rw [heq]

/-- Existence of an unconstrained scalar shift $A \in \mathbb{R}$ achieving exact equality in
Figure 1(a) for all $b \in \mathbb{R}$ and $r > 0$. -/
theorem exists_scalar_shift_tableBoundSHW_eq (b r : ℝ) (hr : 0 < r) :
    ∃ A : ℝ, Real.sqrt (tableBoundHPW b r + b ^ 2 * A ^ 2) = Real.sqrt (tableBoundSHW b r) := by
  have hG := shwComparisonDiff_pos hr
  refine ⟨Real.sqrt ((1 / 2) * Real.pi * Real.exp (r / 2) * shwComparisonDiff r),
    tableBoundSHW_eq_of_scalar_shift hr ?_⟩
  rw [Real.sq_sqrt (by positivity)]

/-- Figures 1(c) and 1.1: for all $b \neq 0$ and $r > 0$ at
scalar shift $A = 1$,
$\sqrt{\mathrm{tableBoundHPW}(b, r) + b^2} < \sqrt{\mathrm{tableBoundSHW}(b, r)}$. -/
theorem sqrt_tableBoundHPW_add_one_lt_sqrt_tableBoundSHW {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    Real.sqrt (tableBoundHPW b r + b ^ 2 * (1 : ℝ) ^ 2) < Real.sqrt (tableBoundSHW b r) := by
  have hdiff := tableBoundSHW_sub_tableBoundHPW b r hr
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp : (1 : ℝ) < Real.exp (r / 2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hG : (3 / 4 : ℝ) < shwComparisonDiff r := by
    have h1 := lt_shwComparisonDiff hr
    linarith
  have hprod : (1 : ℝ) < (1 / 2) * Real.pi * Real.exp (r / 2) * shwComparisonDiff r := by
    have h1 : (9 / 8 : ℝ) < (1 / 2) * Real.pi * Real.exp (r / 2) * shwComparisonDiff r := by
      have hp1 : (3 / 2 : ℝ) < (1 / 2) * Real.pi := by linarith
      have hp2 : (3 / 2 : ℝ) < (1 / 2) * Real.pi * Real.exp (r / 2) := by
        simpa only [mul_one] using mul_lt_mul' hp1.le hexp (by norm_num) (by positivity)
      have hp3 : (3 / 2 : ℝ) * (3 / 4) <
          ((1 / 2) * Real.pi * Real.exp (r / 2)) * shwComparisonDiff r :=
        mul_lt_mul' hp2.le hG (by norm_num) (by positivity)
      linarith
    linarith
  have hlt : tableBoundHPW b r + b ^ 2 * (1 : ℝ) ^ 2 < tableBoundSHW b r := by
    have hsq_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    nlinarith
  refine Real.sqrt_lt_sqrt ?_ hlt
  rw [tableBoundHPW_def]
  positivity

/-- Figure 2: right-hand limit $\lim_{r \to 0^+} G(r) = 3/4$. -/
theorem tendsto_shwComparisonDiff_zero_right :
    Tendsto shwComparisonDiff (𝓝[>] (0 : ℝ)) (𝓝 (3 / 4 : ℝ)) := by
  have hexp_slope :
      Tendsto (fun r : ℝ ↦ (Real.exp (r / 2) - 1) / (r / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have hhalf_tend : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hc : Continuous (fun r : ℝ ↦ r / 2) := by fun_prop
      simpa only [zero_div] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hhalf : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhalf_tend
        (eventually_mem_nhdsWithin.mono fun r hr ↦ div_ne_zero (Set.mem_Ioi.mp hr).ne' two_ne_zero)
    have hd' : Tendsto (fun r : ℝ ↦ (r / 2)⁻¹ * (Real.exp (0 + r / 2) - Real.exp 0))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp 0)) :=
      (hd.comp hhalf).congr fun _ ↦ rfl
    refine hd'.congr' (Eventually.of_forall fun r ↦ ?_) |>.trans_eq (by simp)
    rw [zero_add, Real.exp_zero, inv_mul_eq_div]
  have hexp0 : Tendsto (fun r : ℝ ↦ Real.exp (r / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ Real.exp (r / 2)) := by fun_prop
    simpa only [zero_div, Real.exp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlin0 : Tendsto (fun r : ℝ ↦ r / 8) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r / 8) := by fun_prop
    simpa only [zero_div] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb :
      Tendsto (fun r : ℝ ↦
        (1 / 4 : ℝ) * ((Real.exp (r / 2) - 1) / (r / 2)) + Real.exp (r / 2) - 1 / 2 - r / 8)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 4 : ℝ) * 1 + 1 - 1 / 2 - 0)) :=
    (((hexp_slope.const_mul (1 / 4)).add hexp0).sub tendsto_const_nhds).sub hlin0
  have heq : (fun r : ℝ ↦
      (1 / 4 : ℝ) * ((Real.exp (r / 2) - 1) / (r / 2)) + Real.exp (r / 2) - 1 / 2 - r / 8) =ᶠ[
        𝓝[>] (0 : ℝ)] shwComparisonDiff := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hr_ne : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    rw [shwComparisonDiff_def]
    field_simp [hr_ne]
    ring
  refine (hcomb.congr' heq).trans_eq ?_
  congr 1
  norm_num

/-- Figure 2: `shwComparisonDiff` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_shwComparisonDiff : StrictMonoOn shwComparisonDiff (Set.Ioi (0 : ℝ)) := by
  let h : ℝ → ℝ := fun r ↦ Real.exp (r / 2) * (r ^ 2 + r / 2 - 1) + (1 - r ^ 2 / 4)
  have hh_cont : ContinuousOn h (Set.Ici (0 : ℝ)) := by
    dsimp only [h]
    fun_prop
  have hdh : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h ((r / 2) * (Real.exp (r / 2) * (r + 9 / 2) - 1)) r := by
    intro r _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2)) (Real.exp (r / 2) * (1 / 2)) r :=
      ((hasDerivAt_id r).div_const 2).exp
    have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x / 2 - 1) (2 * r + 1 / 2) r :=
      (((hasDerivAt_pow 2 r).add ((hasDerivAt_id r).div_const 2)).sub_const 1).congr_deriv
        (by norm_num)
    have htail : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 4) (-(2 * r / 4)) r :=
      ((hasDerivAt_const r 1).sub ((hasDerivAt_pow 2 r).div_const 4)).congr_deriv
        (by norm_num)
    refine ((hexp.mul hpoly).add htail).congr_deriv ?_
    ring
  have hh_mono : StrictMonoOn h (Set.Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hh_cont fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    rw [(hdh r hr).deriv]
    have h1 : (1 : ℝ) < Real.exp (r / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    have hmul : (1 : ℝ) * (9 / 2) < Real.exp (r / 2) * (r + 9 / 2) :=
      mul_lt_mul' h1.le (by linarith) (by positivity) (by positivity)
    exact mul_pos (by linarith) (by linarith)
  have hh_pos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < h r := fun r hr ↦ by
    have h0 : h 0 = 0 := by dsimp only [h]; norm_num
    simpa only [h0] using hh_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hr) hr
  have hg_cont : ContinuousOn shwComparisonDiff (Set.Ioi (0 : ℝ)) := by
    have heq : shwComparisonDiff = fun r : ℝ ↦
        Real.exp (r / 2) * (1 / (2 * r) + 1) - 1 / (2 * r) * (1 + r / 2) ^ 2 := rfl
    rw [heq]
    refine ((Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
        fun r hr ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.mp hr).ne').add
        continuousOn_const)).sub
      ((continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
        fun r hr ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.mp hr).ne').mul
        (Continuous.continuousOn (by fun_prop)))
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hg_cont fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  have hr_pos : 0 < r := Set.mem_Ioi.mp hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2)) (Real.exp (r / 2) * (1 / 2)) r :=
    ((hasDerivAt_id r).div_const 2).exp
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / (2 * x)) (-(2 / (2 * r) ^ 2)) r := by
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul 2
    simpa only [one_div] using (hmul.fun_inv (mul_ne_zero two_ne_zero hr_ne)).congr_deriv (by ring)
  have hpoly2 : HasDerivAt (fun x : ℝ ↦ (1 + x / 2) ^ 2) (1 + r / 2) r :=
    ((((hasDerivAt_id r).div_const 2).const_add 1).pow 2).congr_deriv (by norm_num; ring)
  have hdg : HasDerivAt shwComparisonDiff (h r / (2 * r ^ 2)) r := by
    change HasDerivAt
      (fun x : ℝ ↦ Real.exp (x / 2) * (1 / (2 * x) + 1) - 1 / (2 * x) * (1 + x / 2) ^ 2) _ r
    refine ((hexp.mul (hinv.add_const 1)).sub (hinv.mul hpoly2)).congr_deriv ?_
    dsimp only [h]
    field_simp [hr_ne]
    ring
  rw [hdg.deriv]
  exact div_pos (hh_pos r hr) (by positivity)

end ComparisonFunction

/-! ### Part 3: Benchmark Signal, Exact Moments, and Unit-Norm $L^2(\mathbb{R})$ Sharpness -/

section ExampleOne

private lemma exampleSignal_param_re_pos (r κ : ℝ) (hr : 0 < r) :
    0 < (((r / 2 : ℝ) : ℂ) + ((κ / 2 : ℝ) : ℂ) * Complex.I).re := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  linarith

/-- Complex chirped Gaussian signal `f(t) = exp(-(r/2) t^2) * exp(-i (κ/2) t^2)` in `𝓢(ℝ, ℂ)`
for `r > 0` and chirp parameter `κ : ℝ`. -/
def exampleSignal (r κ : ℝ) (hr : 0 < r) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ)
    (b := ((r / 2 : ℝ) : ℂ) + ((κ / 2 : ℝ) : ℂ) * Complex.I)
    (exampleSignal_param_re_pos r κ hr)

/-- Pointwise evaluation formula for `exampleSignal`. -/
@[simp, grind =]
theorem exampleSignal_apply (r κ : ℝ) (hr : 0 < r) (t : ℝ) :
    exampleSignal r κ hr t =
      Complex.exp (((-r / 2 * t ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-((κ / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
  rw [exampleSignal, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Pointwise Euclidean modulus of `exampleSignal`. -/
@[grind =]
theorem norm_exampleSignal (r κ : ℝ) (hr : 0 < r) (t : ℝ) :
    ‖exampleSignal r κ hr t‖ = Real.exp (-r / 2 * t ^ 2) := by
  rw [exampleSignal_apply, norm_mul, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pointwise squared modulus of `exampleSignal`. -/
@[grind =]
theorem norm_sq_exampleSignal (r κ : ℝ) (hr : 0 < r) (t : ℝ) :
    ‖exampleSignal r κ hr t‖ ^ 2 = Real.exp (-r * t ^ 2) := by
  rw [norm_exampleSignal, ← Real.exp_nat_mul]
  ring_nf

/-- Exponential spatial weight `ω(t) = exp(-r * t)` for the second-order uncertainty functional. -/
@[expose]
def exampleWeight (r t : ℝ) : ℝ :=
  Real.exp (-r * t)

/-- Definitional unfolding of `exampleWeight`. -/
@[simp, grind =]
theorem exampleWeight_apply (r t : ℝ) : exampleWeight r t = Real.exp (-r * t) :=
  rfl

/-- Exact weighted spatial second moment of `exampleSignal` at `p = 1` and `tₘ = 0`:
`∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖exampleSignal r κ hr t‖ ^ 2` equals
`Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1)`. -/
theorem exampleSignal_spatial_second_moment (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖exampleSignal r κ hr t‖ ^ 2 =
      Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1) := by
  have hint :
      (fun t : ℝ ↦ (exampleWeight r t) ^ 2 * t ^ 2 * ‖exampleSignal r κ hr t‖ ^ 2) =
        fun t : ℝ ↦ t ^ 2 * Real.exp (-r * t ^ 2 - 2 * r * t) := by
    ext t
    rw [exampleWeight_apply, norm_sq_exampleSignal, ← Real.exp_nat_mul]
    calc Real.exp (↑2 * (-r * t)) * t ^ 2 * Real.exp (-r * t ^ 2)
        = t ^ 2 * (Real.exp (↑2 * (-r * t)) * Real.exp (-r * t ^ 2)) := by ring
      _ = t ^ 2 * Real.exp (↑2 * (-r * t) + -r * t ^ 2) := by rw [← Real.exp_add]
      _ = t ^ 2 * Real.exp (-r * t ^ 2 - 2 * r * t) := by
          congr 2
          ring
  rw [hint, integral_sq_mul_exp_neg_mul_sq_sub hr r]
  have hr2 : r ^ 2 / r = r := by field_simp
  have hrr : r ^ 2 / r ^ 2 = 1 := by field_simp
  rw [hr2, hrr, mul_comm (Real.sqrt (Real.pi / r)) (Real.exp r)]

/-- Exact OLCT frequency second moment of `exampleSignal r (M 0 0 / M 0 1) hr` at `p = 1`, `ξₘ = 0`,
and `τ = 0`, computed via `MeasureTheory.olct1DSchwartz_ppr_identity`. -/
theorem exampleSignal_olct_second_moment {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (η : ℝ)
    {r : ℝ} (hr : 0 < r) :
    let f := exampleSignal r (M 0 0 / M 0 1) hr
    ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2 =
      (M 0 1) ^ 2 / 2 * Real.sqrt (Real.pi * r) := by
  intro f
  have hlhs :
      (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2) =
        ∫ ξ : ℝ, (ξ - 0) ^ (2 * 1) * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp
  rw [hlhs, olct1DSchwartz_ppr_identity hb 0 η f 0 1]
  have hmod :
      (fun s : ℝ ↦
        Complex.exp (-((0 - 0) / M 0 1 * s : ℝ) * Complex.I) *
          Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s) =
        fun s : ℝ ↦ ((Real.exp (-r / 2 * s ^ 2) : ℝ) : ℂ) := by
    ext s
    dsimp only [f]
    rw [exampleSignal_apply]
    simp only [sub_zero, zero_div, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    have hexp0 :
        (((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) : ℂ) * Complex.I) +
          (-((M 0 0 / M 0 1 / 2 * s ^ 2 : ℝ) : ℂ) * Complex.I) = 0 := by
      push_cast
      ring
    rw [hexp0, Complex.exp_zero, mul_one, ← Complex.ofReal_exp]
  rw [hmod]
  have hderiv : ∀ t : ℝ,
      iteratedDeriv 1 (fun s : ℝ ↦ ((Real.exp (-r / 2 * s ^ 2) : ℝ) : ℂ)) t =
        ((-r * t * Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ) := by
    intro t
    rw [iteratedDeriv_one]
    have h1 : HasDerivAt (fun s : ℝ ↦ -r / 2 * s ^ 2) (-r / 2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-r / 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-r / 2 * s ^ 2) : ℝ) : ℂ))
        (((-r * t * Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ)) t := by
      refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1.exp).congr_deriv ?_
      rw [Complex.ofRealCLM_apply]
      push_cast
      ring
    exact h2.deriv
  have hint_norm :
      (∫ t : ℝ, ‖iteratedDeriv 1 (fun s : ℝ ↦ ((Real.exp (-r / 2 * s ^ 2) : ℝ) : ℂ)) t‖ ^ 2) =
        ∫ t : ℝ, r ^ 2 * (t ^ 2 * Real.exp (-r * t ^ 2)) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hderiv t, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      ← Real.exp_nat_mul]
    ring_nf
  rw [hint_norm, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hr]
  have hsqrt_r : r * Real.sqrt (Real.pi / r) = Real.sqrt (Real.pi * r) := by
    calc r * Real.sqrt (Real.pi / r)
        = Real.sqrt (r ^ 2) * Real.sqrt (Real.pi / r) := by rw [Real.sqrt_sq hr.le]
      _ = Real.sqrt (r ^ 2 * (Real.pi / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt (Real.pi * r) := by
          congr 1
          field_simp
  calc (M 0 1) ^ (2 * 1) * (r ^ 2 * (Real.sqrt (Real.pi / r) / (2 * r)))
      = (M 0 1) ^ 2 / 2 * (r * Real.sqrt (Real.pi / r)) := by
          have hr_ne : r ≠ 0 := hr.ne'
          field_simp
    _ = (M 0 1) ^ 2 / 2 * Real.sqrt (Real.pi * r) := by rw [hsqrt_r]

/-- Exact variance product of `exampleSignal r (M 0 0 / M 0 1) hr` at `p = 1`, `tₘ = 0`,
`ξₘ = 0`, and `τ = 0`, matching `tableBoundSHW (M 0 1) r`. -/
theorem exampleSignal_moment_prod {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (η : ℝ)
    {r : ℝ} (hr : 0 < r) :
    let f := exampleSignal r (M 0 0 / M 0 1) hr
    (∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2) *
        (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2) =
      tableBoundSHW (M 0 1) r := by
  intro f
  dsimp only [f]
  rw [exampleSignal_spatial_second_moment (M 0 0 / M 0 1) hr,
    exampleSignal_olct_second_moment hb η hr, tableBoundSHW_def]
  have hpi : Real.sqrt (Real.pi / r) * Real.sqrt (Real.pi * r) = Real.pi := by
    calc Real.sqrt (Real.pi / r) * Real.sqrt (Real.pi * r)
        = Real.sqrt ((Real.pi / r) * (Real.pi * r)) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (Real.pi ^ 2) := by
          congr 1
          field_simp
      _ = Real.pi := Real.sqrt_sq Real.pi_pos.le
  calc Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1) *
        ((M 0 1) ^ 2 / 2 * Real.sqrt (Real.pi * r))
      = (M 0 1) ^ 2 / 2 * (Real.sqrt (Real.pi / r) * Real.sqrt (Real.pi * r)) *
          Real.exp r * (1 / (2 * r) + 1) := by ring
    _ = (M 0 1) ^ 2 / 2 * Real.pi * Real.exp r * (1 / (2 * r) + 1) := by rw [hpi]

/-- Exact HPW derivative integral of `exampleSignal` at `p = 1`, `tₘ = 0`, `τ = 0`, and `ξₘ = 0`.
-/
theorem exampleSignal_hpw_integral (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    let f := exampleSignal r κ hr
    ∫ t : ℝ, (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) * ‖f t‖ ^ 2 =
      Real.sqrt (Real.pi / r) * Real.exp (r / 4) * (1 + r / 2) := by
  intro f
  dsimp only [f]
  have hderiv : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ s * exampleWeight r s) t = (1 - r * t) * Real.exp (-r * t) := by
    intro t
    have h0 : (fun s : ℝ ↦ s * exampleWeight r s) = fun s : ℝ ↦ s * Real.exp (-r * s) := rfl
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-r * s))
        (1 * Real.exp (-r * t) + t * (Real.exp (-r * t) * (-r * 1))) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).const_mul (-r)).exp
    rw [h0, h1.deriv]
    ring
  let f1 : ℝ → ℝ := fun t ↦ Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)
  let f2 : ℝ → ℝ := fun t ↦ r * (t * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t))
  have hint_eq : ∀ t : ℝ,
      (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) * ‖exampleSignal r κ hr t‖ ^ 2 =
        f1 t - f2 t := by
    intro t
    dsimp only [f1, f2]
    rw [hderiv t, norm_sq_exampleSignal]
    have hexp : Real.exp (-r * t) * Real.exp (-r * t ^ 2) =
        Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (1 - r * t) * Real.exp (-r * t) * Real.exp (-r * t ^ 2)
        = (1 - r * t) * (Real.exp (-r * t) * Real.exp (-r * t ^ 2)) := by ring
      _ = (1 - r * t) * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) := by rw [hexp]
      _ = Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) -
            r * (t * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)) := by ring
  simp_rw [hint_eq]
  rw [integral_sub (integrable_exp_neg_mul_sq_sub hr (r / 2))
    ((integrable_mul_exp_neg_mul_sq_sub hr (r / 2)).const_mul r), integral_const_mul,
    integral_exp_neg_mul_sq_sub hr (r / 2), integral_mul_exp_neg_mul_sq_sub hr (r / 2)]
  have hexp_q : (r / 2) ^ 2 / r = r / 4 := by field_simp; ring
  have hdiv_q : r / 2 / r = 1 / 2 := by field_simp
  rw [hexp_q, hdiv_q]
  ring

/-- Squared HPW lower bound identity `(b^2 / 4) * E_{1, f}^2 = tableBoundHPW b r` for
`exampleSignal` at `p = 1`, `tₘ = 0`, `τ = 0`, and `ξₘ = 0`. -/
theorem exampleSignal_hpw_bound_sq (b κ : ℝ) {r : ℝ} (hr : 0 < r) :
    let f := exampleSignal r κ hr
    (b ^ 2 / 4) * (∫ t : ℝ, (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) * ‖f t‖ ^ 2) ^ 2 =
      tableBoundHPW b r := by
  intro f
  rw [exampleSignal_hpw_integral κ hr, tableBoundHPW_def, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  ring_nf

/-- Spatial envelope `|t| * exp(-(r/2) t^2 - r t)` appearing in the SHW functional for
`exampleSignal`. -/
@[expose]
def exampleSpatialMod (r t : ℝ) : ℝ :=
  |t| * Real.exp (-r / 2 * t ^ 2 - r * t)

/-- Definitional unfolding of `exampleSpatialMod`. -/
@[simp, grind =]
theorem exampleSpatialMod_apply (r t : ℝ) :
    exampleSpatialMod r t = |t| * Real.exp (-r / 2 * t ^ 2 - r * t) :=
  rfl

/-- Frequency derivative envelope `r * |t| * exp(-(r/2) t^2)` appearing in the SHW functional
for `exampleSignal`. -/
@[expose]
def exampleFreqMod (r t : ℝ) : ℝ :=
  r * |t| * Real.exp (-r / 2 * t ^ 2)

/-- Definitional unfolding of `exampleFreqMod`. -/
@[simp, grind =]
theorem exampleFreqMod_apply (r t : ℝ) :
    exampleFreqMod r t = r * |t| * Real.exp (-r / 2 * t ^ 2) :=
  rfl

/-- SHW shift functional `A(h) = ‖u‖ * x₀(h) - ‖v‖ * y₀(h)` for `h : Lp ℂ 2 (volume : Measure ℝ)`
on the `exampleSignal` benchmark at `p = 1`, `tₘ = 0`, `τ = 0`, and `ξₘ = 0`. -/
@[expose]
def exampleShwShift (r : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1)) *
      (∫ t : ℝ, exampleFreqMod r t * ‖h t‖) -
    Real.sqrt (1 / 2 * Real.sqrt (Real.pi * r)) *
      (∫ t : ℝ, exampleSpatialMod r t * ‖h t‖)

/-- Definitional unfolding of `exampleShwShift`. -/
theorem exampleShwShift_def (r : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    exampleShwShift r h =
      Real.sqrt (Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1)) *
          (∫ t : ℝ, exampleFreqMod r t * ‖h t‖) -
        Real.sqrt (1 / 2 * Real.sqrt (Real.pi * r)) *
          (∫ t : ℝ, exampleSpatialMod r t * ‖h t‖) :=
  rfl

/-- Squared SHW lower bound `tableBoundHPW b r + b^2 * (exampleShwShift r h)^2` associated with
`h : Lp ℂ 2 (volume : Measure ℝ)`. -/
@[expose]
def exampleShwBoundSq (b r : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  tableBoundHPW b r + b ^ 2 * (exampleShwShift r h) ^ 2

/-- Definitional unfolding of `exampleShwBoundSq`. -/
theorem exampleShwBoundSq_def (b r : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    exampleShwBoundSq b r h = tableBoundHPW b r + b ^ 2 * (exampleShwShift r h) ^ 2 :=
  rfl

/-- Square-root SHW lower bound `Q₂(h) = Real.sqrt (exampleShwBoundSq b r h)`. -/
@[expose]
def exampleShwBound (b r : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (exampleShwBoundSq b r h)

/-- Definitional unfolding of `exampleShwBound`. -/
theorem exampleShwBound_def (b r : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    exampleShwBound b r h = Real.sqrt (exampleShwBoundSq b r h) :=
  rfl

/-- The squared SHW bound always dominates the squared HPW bound:
`tableBoundHPW b r ≤ exampleShwBoundSq b r h`. -/
theorem tableBoundHPW_le_exampleShwBoundSq (b r : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    tableBoundHPW b r ≤ exampleShwBoundSq b r h := by
  rw [exampleShwBoundSq_def]
  linarith [mul_nonneg (sq_nonneg b) (sq_nonneg (exampleShwShift r h))]

/-- Whenever `b ≠ 0` and `exampleShwShift r h ≠ 0`, the squared SHW bound strictly dominates the
squared HPW bound: `tableBoundHPW b r < exampleShwBoundSq b r h`. -/
theorem tableBoundHPW_lt_exampleShwBoundSq {b r : ℝ} (hb : b ≠ 0)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hA : exampleShwShift r h ≠ 0) :
    tableBoundHPW b r < exampleShwBoundSq b r h := by
  rw [exampleShwBoundSq_def]
  have hpos : 0 < b ^ 2 * (exampleShwShift r h) ^ 2 := by positivity
  linarith

private lemma continuous_exampleSpatialMod (r : ℝ) : Continuous (exampleSpatialMod r) := by
  change Continuous fun t : ℝ ↦ |t| * Real.exp (-r / 2 * t ^ 2 - r * t)
  fun_prop

private lemma continuous_exampleFreqMod (r : ℝ) : Continuous (exampleFreqMod r) := by
  change Continuous fun t : ℝ ↦ r * |t| * Real.exp (-r / 2 * t ^ 2)
  fun_prop

private lemma memLp_exampleSpatialMod {r : ℝ} (hr : 0 < r) :
    MemLp (exampleSpatialMod r) 2 volume := by
  refine (memLp_two_iff_integrable_sq (continuous_exampleSpatialMod r).aestronglyMeasurable).2 ?_
  refine (integrable_sq_mul_exp_neg_mul_sq_sub hr r).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [exampleSpatialMod_apply, mul_pow, sq_abs, ← Real.exp_nat_mul]
  ring_nf

private lemma memLp_exampleFreqMod {r : ℝ} (hr : 0 < r) :
    MemLp (exampleFreqMod r) 2 volume := by
  refine (memLp_two_iff_integrable_sq (continuous_exampleFreqMod r).aestronglyMeasurable).2 ?_
  refine ((integrable_sq_mul_exp_neg_mul_sq hr).const_mul (r ^ 2)).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [exampleFreqMod_apply, mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]
  ring_nf

private lemma lp_norm_sq_real_eq_integral (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, (g t) ^ 2 := by
  have hre : ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
  rw [hre, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma lp_norm_sq_complex_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖g t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (g t)

private lemma real_inner_three_vec_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U V H : E) (hH : ‖H‖ = 1)
    (hUV : |⟪U, V⟫_ℝ| < ‖U‖ * ‖V‖) (hVH : 0 < ⟪V, H⟫_ℝ) (hUH : 0 < ⟪U, H⟫_ℝ) :
    (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 < ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫_ℝ ^ 2 := by
  set Δ : ℝ := ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫_ℝ ^ 2
  have hUV_lt : ⟪U, V⟫_ℝ < ‖U‖ * ‖V‖ := lt_of_le_of_lt (le_abs_self _) hUV
  have hΔ_pos : 0 < Δ := by
    have hA : 0 < ‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ := sub_pos.mpr hUV_lt
    have hB : 0 < ‖U‖ * ‖V‖ + ⟪U, V⟫_ℝ := by linarith [neg_le_abs ⟪U, V⟫_ℝ]
    have hEq : Δ = (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * (‖U‖ * ‖V‖ + ⟪U, V⟫_ℝ) := by
      dsimp only [Δ]
      ring
    rw [hEq]
    exact mul_pos hA hB
  set α : ℝ := (‖V‖ ^ 2 * ⟪U, H⟫_ℝ - ⟪U, V⟫_ℝ * ⟪V, H⟫_ℝ) / Δ
  set β : ℝ := (‖U‖ ^ 2 * ⟪V, H⟫_ℝ - ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ) / Δ
  have hnorm_sq : 0 ≤ ‖H - α • U - β • V‖ ^ 2 := sq_nonneg _
  have hexpand : ‖H - α • U - β • V‖ ^ 2 =
      ‖H‖ ^ 2 - 2 * α * ⟪U, H⟫_ℝ - 2 * β * ⟪V, H⟫_ℝ +
        α ^ 2 * ‖U‖ ^ 2 + 2 * α * β * ⟪U, V⟫_ℝ + β ^ 2 * ‖V‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, real_inner_comm H U, real_inner_comm H V, real_inner_comm V U,
      conj_trivial]
    ring
  have hgram : 0 ≤ Δ - (‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
      2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2) := by
    have hmul_nonneg : 0 ≤ Δ * ‖H - α • U - β • V‖ ^ 2 := mul_nonneg hΔ_pos.le hnorm_sq
    rw [hexpand, hH, one_pow] at hmul_nonneg
    have hid : Δ * (1 - 2 * α * ⟪U, H⟫_ℝ - 2 * β * ⟪V, H⟫_ℝ +
        α ^ 2 * ‖U‖ ^ 2 + 2 * α * β * ⟪U, V⟫_ℝ + β ^ 2 * ‖V‖ ^ 2) =
        Δ - (‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
          2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2) := by
      dsimp only [α, β]
      field_simp [hΔ_pos.ne']
      ring
    linarith
  have hstrict : 0 < 2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ := by
    have h1 : 0 < ‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ := sub_pos.mpr hUV_lt
    positivity
  have hsplit : ‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
      2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2 =
      (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 +
        2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ := by
    ring
  linarith

private lemma integral_pos_of_pos_ae_mul_norm {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t : ℝ ∂volume, 0 < w t)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : ‖h‖ = 1)
    (hint : Integrable (fun t : ℝ ↦ w t * ‖h t‖) volume) :
    0 < ∫ t : ℝ, w t * ‖h t‖ := by
  by_contra! hle
  have hnonneg : 0 ≤ᵐ[volume] fun t : ℝ ↦ w t * ‖h t‖ :=
    hw_pos.mono fun t ht ↦ mul_nonneg ht.le (norm_nonneg _)
  have heq0 : ∫ t : ℝ, w t * ‖h t‖ = 0 := le_antisymm hle (integral_nonneg_of_ae hnonneg)
  have hae0 : (fun t : ℝ ↦ w t * ‖h t‖) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq0
  have hh0 : (fun t : ℝ ↦ ‖h t‖ ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hw_pos, hae0] with t hwt hmul
    dsimp only [Pi.zero_apply] at hmul ⊢
    rcases mul_eq_zero.mp hmul with hw0 | hnt
    · exact absurd hw0 hwt.ne'
    · rw [hnt, sq_eq_zero_iff]
  have hint_sq : ∫ t : ℝ, ‖h t‖ ^ 2 = 0 := by
    simp [integral_congr_ae hh0]
  have hnorm_sq : ∫ t : ℝ, ‖h t‖ ^ 2 = 1 := by
    rw [← lp_norm_sq_complex_eq_integral h, hh, one_pow]
  linarith

/-- For every unit-norm `h : Lp ℂ 2 (volume : Measure ℝ)` (`‖h‖ = 1`), `b ≠ 0`, and `r > 0`, the
squared SHW bound remains strictly below the variance product:
`exampleShwBoundSq b r h < tableBoundSHW b r`. -/
theorem exampleShwBoundSq_lt_tableBoundSHW {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : ‖h‖ = 1) :
    exampleShwBoundSq b r h < tableBoundSHW b r := by
  have huMem := memLp_exampleSpatialMod hr
  have hvMem := memLp_exampleFreqMod hr
  have hhMem : MemLp (fun t : ℝ ↦ ‖h t‖) 2 volume := (Lp.memLp h).norm
  let U : Lp ℝ 2 (volume : Measure ℝ) := huMem.toLp (exampleSpatialMod r)
  let V : Lp ℝ 2 (volume : Measure ℝ) := hvMem.toLp (exampleFreqMod r)
  let H : Lp ℝ 2 (volume : Measure ℝ) := hhMem.toLp (fun t : ℝ ↦ ‖h t‖)
  have hU_sq : ‖U‖ ^ 2 = Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1) := by
    rw [lp_norm_sq_real_eq_integral]
    have hint : (fun t : ℝ ↦ (U t) ^ 2) =ᵐ[volume]
        fun t : ℝ ↦ t ^ 2 * Real.exp (-r * t ^ 2 - 2 * r * t) := by
      filter_upwards [huMem.coeFn_toLp] with t ht
      rw [ht, exampleSpatialMod_apply, mul_pow, sq_abs, ← Real.exp_nat_mul]
      ring_nf
    rw [integral_congr_ae hint, integral_sq_mul_exp_neg_mul_sq_sub hr r]
    have hr2 : r ^ 2 / r = r := by field_simp
    have hrr : r ^ 2 / r ^ 2 = 1 := by field_simp
    rw [hr2, hrr, mul_comm (Real.sqrt (Real.pi / r)) (Real.exp r)]
  have hV_sq : ‖V‖ ^ 2 = 1 / 2 * Real.sqrt (Real.pi * r) := by
    rw [lp_norm_sq_real_eq_integral]
    have hint : (fun t : ℝ ↦ (V t) ^ 2) =ᵐ[volume]
        fun t : ℝ ↦ r ^ 2 * (t ^ 2 * Real.exp (-r * t ^ 2)) := by
      filter_upwards [hvMem.coeFn_toLp] with t ht
      rw [ht, exampleFreqMod_apply, mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]
      ring_nf
    rw [integral_congr_ae hint, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hr]
    have hsqrt_r : r * Real.sqrt (Real.pi / r) = Real.sqrt (Real.pi * r) := by
      calc r * Real.sqrt (Real.pi / r)
          = Real.sqrt (r ^ 2) * Real.sqrt (Real.pi / r) := by rw [Real.sqrt_sq hr.le]
        _ = Real.sqrt (r ^ 2 * (Real.pi / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
        _ = Real.sqrt (Real.pi * r) := by
            congr 1
            field_simp
    calc r ^ 2 * (Real.sqrt (Real.pi / r) / (2 * r))
        = 1 / 2 * (r * Real.sqrt (Real.pi / r)) := by field_simp
      _ = 1 / 2 * Real.sqrt (Real.pi * r) := by rw [hsqrt_r]
  have hH_norm : ‖H‖ = 1 := by
    have hH_sq : ‖H‖ ^ 2 = 1 := by
      rw [lp_norm_sq_real_eq_integral]
      have hint : (fun t : ℝ ↦ (H t) ^ 2) =ᵐ[volume] fun t : ℝ ↦ ‖h t‖ ^ 2 :=
        hhMem.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht]
      rw [integral_congr_ae hint, ← lp_norm_sq_complex_eq_integral h, hh, one_pow]
    nlinarith [norm_nonneg H]
  have hVH_eq : ⟪V, H⟫_ℝ = ∫ t : ℝ, exampleFreqMod r t * ‖h t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvMem.coeFn_toLp, hhMem.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hUH_eq : ⟪U, H⟫_ℝ = ∫ t : ℝ, exampleSpatialMod r t * ‖h t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [huMem.coeFn_toLp, hhMem.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hUV_eq : ⟪U, V⟫_ℝ = 1 / 2 * Real.sqrt (Real.pi / r) * Real.exp (r / 4) * (1 + r / 2) := by
    rw [L2.inner_def]
    have hint : (fun t : ℝ ↦ ⟪U t, V t⟫_ℝ) =ᵐ[volume]
        fun t : ℝ ↦ r * (t ^ 2 * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)) := by
      filter_upwards [huMem.coeFn_toLp, hvMem.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply, conj_trivial, exampleSpatialMod_apply, exampleFreqMod_apply]
      have habs : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
      have hexp : Real.exp (-r / 2 * t ^ 2) * Real.exp (-r / 2 * t ^ 2 - r * t) =
          Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc r * |t| * Real.exp (-r / 2 * t ^ 2) * (|t| * Real.exp (-r / 2 * t ^ 2 - r * t))
          = r * ((|t| * |t|) * (Real.exp (-r / 2 * t ^ 2) *
              Real.exp (-r / 2 * t ^ 2 - r * t))) := by ring
        _ = r * (t ^ 2 * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)) := by rw [habs, hexp]
    rw [integral_congr_ae hint, integral_const_mul, integral_sq_mul_exp_neg_mul_sq_sub hr (r / 2)]
    have hexp_q : (r / 2) ^ 2 / r = r / 4 := by field_simp; ring
    have hdiv_q : (r / 2) ^ 2 / r ^ 2 = 1 / 4 := by field_simp; ring
    rw [hexp_q, hdiv_q]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring
  have hUV_sq : ⟪U, V⟫_ℝ ^ 2 = tableBoundHPW 1 r := by
    rw [hUV_eq, tableBoundHPW_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul]
    ring_nf
  have hUV_prod_sq : ‖U‖ ^ 2 * ‖V‖ ^ 2 = tableBoundSHW 1 r := by
    rw [hU_sq, hV_sq, tableBoundSHW_def]
    have hpi : Real.sqrt (Real.pi / r) * Real.sqrt (Real.pi * r) = Real.pi := by
      calc Real.sqrt (Real.pi / r) * Real.sqrt (Real.pi * r)
          = Real.sqrt ((Real.pi / r) * (Real.pi * r)) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (Real.pi ^ 2) := by
            congr 1
            field_simp
        _ = Real.pi := Real.sqrt_sq Real.pi_pos.le
    calc Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1) *
          (1 / 2 * Real.sqrt (Real.pi * r))
        = 1 ^ 2 / 2 * (Real.sqrt (Real.pi / r) * Real.sqrt (Real.pi * r)) *
            Real.exp r * (1 / (2 * r) + 1) := by ring
      _ = 1 ^ 2 / 2 * Real.pi * Real.exp r * (1 / (2 * r) + 1) := by rw [hpi]
  have hUV_lt : |⟪U, V⟫_ℝ| < ‖U‖ * ‖V‖ := by
    have hlt_sq : ⟪U, V⟫_ℝ ^ 2 < (‖U‖ * ‖V‖) ^ 2 := by
      rw [mul_pow, hUV_sq, hUV_prod_sq]
      exact tableBoundHPW_lt_tableBoundSHW one_ne_zero hr
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hlt_sq (mul_nonneg (norm_nonneg U) (norm_nonneg V)))
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have hVH_pos : 0 < ⟪V, H⟫_ℝ := by
    rw [hVH_eq]
    refine integral_pos_of_pos_ae_mul_norm ?_ hh ?_
    · filter_upwards [hne0] with t ht
      rw [exampleFreqMod_apply]
      positivity
    · exact (hvMem.integrable_mul hhMem).congr (Eventually.of_forall fun t ↦ rfl)
  have hUH_pos : 0 < ⟪U, H⟫_ℝ := by
    rw [hUH_eq]
    refine integral_pos_of_pos_ae_mul_norm ?_ hh ?_
    · filter_upwards [hne0] with t ht
      rw [exampleSpatialMod_apply]
      positivity
    · exact (huMem.integrable_mul hhMem).congr (Eventually.of_forall fun t ↦ rfl)
  have hbound := real_inner_three_vec_bound U V H hH_norm hUV_lt hVH_pos hUH_pos
  have hU_norm : ‖U‖ = Real.sqrt (Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1)) := by
    rw [← hU_sq, Real.sqrt_sq (norm_nonneg U)]
  have hV_norm : ‖V‖ = Real.sqrt (1 / 2 * Real.sqrt (Real.pi * r)) := by
    rw [← hV_sq, Real.sqrt_sq (norm_nonneg V)]
  have hshift_eq : exampleShwShift r h = ‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ := by
    rw [exampleShwShift_def, hU_norm, hV_norm, hVH_eq, hUH_eq]
  rw [← hshift_eq, hUV_prod_sq, hUV_sq] at hbound
  have hmul_b : b ^ 2 * (exampleShwShift r h) ^ 2 <
      b ^ 2 * (tableBoundSHW 1 r - tableBoundHPW 1 r) :=
    mul_lt_mul_of_pos_left hbound (sq_pos_of_ne_zero hb)
  have hscale_diff : b ^ 2 * (tableBoundSHW 1 r - tableBoundHPW 1 r) =
      tableBoundSHW b r - tableBoundHPW b r := by
    rw [tableBoundSHW_def, tableBoundHPW_def, tableBoundSHW_def, tableBoundHPW_def]
    ring
  rw [hscale_diff] at hmul_b
  rw [exampleShwBoundSq_def]
  linarith

/-- Square-root form of `exampleShwBoundSq_lt_tableBoundSHW`: for every unit-norm
`h : Lp ℂ 2 (volume : Measure ℝ)`, `b ≠ 0`, and `r > 0`,
`exampleShwBound b r h < Real.sqrt (tableBoundSHW b r)`. -/
theorem exampleShwBound_lt_sqrt_tableBoundSHW {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : ‖h‖ = 1) :
    exampleShwBound b r h < Real.sqrt (tableBoundSHW b r) := by
  rw [exampleShwBound_def]
  refine Real.sqrt_lt_sqrt ?_ (exampleShwBoundSq_lt_tableBoundSHW hb hr hh)
  rw [exampleShwBoundSq_def, tableBoundHPW_def]
  positivity

/-- Existence of a unit-norm function `h : Lp ℂ 2 (volume : Measure ℝ)` with strictly positive
SHW shift `0 < exampleShwShift r h` for every `r > 0`. -/
theorem exists_unit_lp_exampleShwShift_pos {r : ℝ} (hr : 0 < r) :
    ∃ h : Lp ℂ 2 (volume : Measure ℝ), ‖h‖ = 1 ∧ 0 < exampleShwShift r h := by
  let uNorm : ℝ := Real.sqrt (Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1))
  let vNorm : ℝ := Real.sqrt (1 / 2 * Real.sqrt (Real.pi * r))
  have huNorm_pos : 0 < uNorm := by positivity
  have hvNorm_pos : 0 < vNorm := by positivity
  let M : ℝ := max 1 ((Real.log (vNorm / (r * uNorm)) + 1) / r)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hrM : Real.log (vNorm / (r * uNorm)) < r * M := by
    have h1 : (Real.log (vNorm / (r * uNorm)) + 1) / r ≤ M := le_max_right _ _
    have h2 : Real.log (vNorm / (r * uNorm)) + 1 ≤ M * r := (div_le_iff₀ hr).mp h1
    linarith
  have hexpM : vNorm / (r * uNorm) < Real.exp (r * M) := by
    rw [← Real.exp_log (by positivity : 0 < vNorm / (r * uNorm))]
    exact Real.exp_lt_exp.mpr hrM
  let s : Set ℝ := Set.Ioc M (M + 1)
  have hs_meas : MeasurableSet s := measurableSet_Ioc
  have hs_vol : volume s = 1 := by
    dsimp only [s]
    rw [Real.volume_Ioc]
    norm_num
  have hs_ne_top : volume s ≠ ⊤ := by
    rw [hs_vol]
    exact ENNReal.one_ne_top
  have hhMem : MemLp (s.indicator fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 hs_meas.nullMeasurableSet (1 : ℂ) (Or.inr hs_ne_top)
  let h : Lp ℂ 2 (volume : Measure ℝ) := hhMem.toLp (s.indicator fun _ : ℝ ↦ (1 : ℂ))
  have hh_norm_sq : ∫ t : ℝ, ‖h t‖ ^ 2 = 1 := by
    have hint : (fun t : ℝ ↦ ‖h t‖ ^ 2) =ᵐ[volume] s.indicator fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [hhMem.coeFn_toLp] with t ht
      rw [ht]
      by_cases hts : t ∈ s
      · simp [hts]
      · simp [hts]
    rw [integral_congr_ae hint, integral_indicator hs_meas, setIntegral_const]
    simp [Measure.real, hs_vol]
  have hh_norm : ‖h‖ = 1 := by
    have hsq : ‖h‖ ^ 2 = 1 := by
      rw [lp_norm_sq_complex_eq_integral h, hh_norm_sq]
    nlinarith [norm_nonneg h]
  have hfreq_int : (∫ t : ℝ, exampleFreqMod r t * ‖h t‖) =
      ∫ t in s, exampleFreqMod r t := by
    have hint : (fun t : ℝ ↦ exampleFreqMod r t * ‖h t‖) =ᵐ[volume]
        s.indicator (exampleFreqMod r) := by
      filter_upwards [hhMem.coeFn_toLp] with t ht
      rw [ht]
      by_cases hts : t ∈ s
      · simp [hts]
      · simp [hts]
    rw [integral_congr_ae hint, integral_indicator hs_meas]
  have hspat_int : (∫ t : ℝ, exampleSpatialMod r t * ‖h t‖) =
      ∫ t in s, exampleSpatialMod r t := by
    have hint : (fun t : ℝ ↦ exampleSpatialMod r t * ‖h t‖) =ᵐ[volume]
        s.indicator (exampleSpatialMod r) := by
      filter_upwards [hhMem.coeFn_toLp] with t ht
      rw [ht]
      by_cases hts : t ∈ s
      · simp [hts]
      · simp [hts]
    rw [integral_congr_ae hint, integral_indicator hs_meas]
  have hf_on : IntegrableOn (exampleFreqMod r) s volume :=
    (continuous_exampleFreqMod r).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs_on : IntegrableOn (exampleSpatialMod r) s volume :=
    (continuous_exampleSpatialMod r).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hshift_eq : exampleShwShift r h =
      ∫ t in s, (uNorm * exampleFreqMod r t - vNorm * exampleSpatialMod r t) := by
    rw [exampleShwShift_def]
    change uNorm * (∫ t : ℝ, exampleFreqMod r t * ‖h t‖) -
        vNorm * (∫ t : ℝ, exampleSpatialMod r t * ‖h t‖) = _
    rw [hfreq_int, hspat_int, integral_sub (hf_on.const_mul uNorm) (hs_on.const_mul vNorm),
      integral_const_mul, integral_const_mul]
  have hpt_pos : ∀ t ∈ s, 0 < uNorm * exampleFreqMod r t - vNorm * exampleSpatialMod r t := by
    intro t ht
    have hMt : M < t := ht.1
    have ht_pos : 0 < t := lt_trans hM_pos hMt
    have hrt : Real.exp (r * M) < Real.exp (r * t) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hMt hr)
    have hlt1 : vNorm / (r * uNorm) < Real.exp (r * t) := lt_trans hexpM hrt
    have hlt2 : vNorm < uNorm * r * Real.exp (r * t) := by
      rw [div_lt_iff₀ (by positivity)] at hlt1
      linarith
    have hlt3 : vNorm * Real.exp (-r * t) < uNorm * r := by
      have hmul := mul_lt_mul_of_pos_right hlt2 (Real.exp_pos (-r * t))
      have hexp_cancel : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
        rw [← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero]
      calc vNorm * Real.exp (-r * t)
          < uNorm * r * Real.exp (r * t) * Real.exp (-r * t) := hmul
        _ = uNorm * r * (Real.exp (r * t) * Real.exp (-r * t)) := by ring
        _ = uNorm * r := by rw [hexp_cancel, mul_one]
    have hfactor : 0 < t * Real.exp (-r / 2 * t ^ 2) := by positivity
    have hmul_f := mul_lt_mul_of_pos_right hlt3 hfactor
    rw [exampleFreqMod_apply, exampleSpatialMod_apply, abs_of_pos ht_pos]
    have hL : vNorm * (t * Real.exp (-r / 2 * t ^ 2 - r * t)) =
        vNorm * Real.exp (-r * t) * (t * Real.exp (-r / 2 * t ^ 2)) := by
      rw [show -r / 2 * t ^ 2 - r * t = -r * t + -r / 2 * t ^ 2 by ring, Real.exp_add]
      ring
    have hR : uNorm * (r * t * Real.exp (-r / 2 * t ^ 2)) =
        uNorm * r * (t * Real.exp (-r / 2 * t ^ 2)) := by ring
    linarith
  have hshift_pos : 0 < exampleShwShift r h := by
    rw [hshift_eq, setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : s ⊆ Function.support
          (fun t : ℝ ↦ uNorm * exampleFreqMod r t - vNorm * exampleSpatialMod r t) ∩ s :=
        fun t ht ↦ ⟨Function.mem_support.mpr (ne_of_gt (hpt_pos t ht)), ht⟩
      have hvol_pos : (0 : ℝ≥0∞) < volume s := by
        rw [hs_vol]
        exact zero_lt_one
      exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
    · rw [EventuallyLE, ae_restrict_iff' hs_meas]
      exact Eventually.of_forall fun t ht ↦ (hpt_pos t ht).le
    · exact (hf_on.const_mul uNorm).sub (hs_on.const_mul vNorm)
  exact ⟨h, hh_norm, hshift_pos⟩

/-- Simultaneous strict inequality chain
`Real.sqrt (tableBoundHPW b r) < exampleShwBound b r h < Real.sqrt (tableBoundSHW b r)`
for an explicit unit-norm `h : Lp ℂ 2 (volume : Measure ℝ)`, for every `b ≠ 0` and `r > 0`. -/
theorem exists_unit_lp_strict_chain {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    ∃ h : Lp ℂ 2 (volume : Measure ℝ),
      ‖h‖ = 1 ∧
      Real.sqrt (tableBoundHPW b r) < exampleShwBound b r h ∧
      exampleShwBound b r h < Real.sqrt (tableBoundSHW b r) := by
  obtain ⟨h, hh, hshift⟩ := exists_unit_lp_exampleShwShift_pos hr
  refine ⟨h, hh, ?_, exampleShwBound_lt_sqrt_tableBoundSHW hb hr hh⟩
  rw [exampleShwBound_def]
  refine Real.sqrt_lt_sqrt ?_ (tableBoundHPW_lt_exampleShwBoundSq hb hshift.ne')
  rw [tableBoundHPW_def]
  positivity

/-- Signal-level strict inequality between the squared HPW bound and the OLCT variance product
for `exampleSignal r (M 0 0 / M 0 1) hr` whenever `M 0 1 ≠ 0`, `τ = 0`, and `r > 0`. -/
theorem exampleSignal_hpw_lt_moment_prod {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (η : ℝ)
    {r : ℝ} (hr : 0 < r) :
    let f := exampleSignal r (M 0 0 / M 0 1) hr
    (M 0 1 ^ 2 / 4) *
        (∫ t : ℝ, (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) * ‖f t‖ ^ 2) ^ 2 <
      (∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2) *
        (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2) := by
  intro f
  dsimp only [f]
  rw [exampleSignal_hpw_bound_sq (M 0 1) (M 0 0 / M 0 1) hr,
    exampleSignal_moment_prod hb η hr]
  exact tableBoundHPW_lt_tableBoundSHW hb hr

/-- Signal-level strict inequality `Q₂(h) < Q₁` for every unit-norm
`h : Lp ℂ 2 (volume : Measure ℝ)` (`‖h‖ = 1`), `M 0 1 ≠ 0`, `τ = 0`, and `r > 0`. -/
theorem exampleSignal_shw_lt_moment_prod {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (η : ℝ)
    {r : ℝ} (hr : 0 < r)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : ‖h‖ = 1) :
    let f := exampleSignal r (M 0 0 / M 0 1) hr
    exampleShwBound (M 0 1) r h <
      Real.sqrt ((∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2) *
        (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2)) := by
  intro f
  dsimp only [f]
  rw [exampleSignal_moment_prod hb η hr]
  exact exampleShwBound_lt_sqrt_tableBoundSHW hb hr hh

/-- Signal-level simultaneous strict inequality `HPW < Q₂(h) < Q₁` for an explicit unit-norm
`h : Lp ℂ 2 (volume : Measure ℝ)` whenever `M 0 1 ≠ 0`, `τ = 0`, and `r > 0`. -/
theorem exists_unit_lp_exampleSignal_shw_strict {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (η : ℝ)
    {r : ℝ} (hr : 0 < r) :
    let f := exampleSignal r (M 0 0 / M 0 1) hr
    ∃ h : Lp ℂ 2 (volume : Measure ℝ),
      ‖h‖ = 1 ∧
      (|M 0 1| / 2) *
          |∫ t : ℝ, (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) * ‖f t‖ ^ 2| <
        exampleShwBound (M 0 1) r h ∧
      exampleShwBound (M 0 1) r h <
        Real.sqrt ((∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2) *
          (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2)) := by
  intro f
  dsimp only [f]
  obtain ⟨h, hh, hlt1, hlt2⟩ := exists_unit_lp_strict_chain hb hr
  refine ⟨h, hh, ?_, ?_⟩
  · have hhpw_eq :
        (|M 0 1| / 2) *
            |∫ t : ℝ, (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) *
              ‖exampleSignal r (M 0 0 / M 0 1) hr t‖ ^ 2| =
          Real.sqrt (tableBoundHPW (M 0 1) r) := by
      rw [← exampleSignal_hpw_bound_sq (M 0 1) (M 0 0 / M 0 1) hr]
      have hsq_eq :
          (M 0 1 ^ 2 / 4) *
              (∫ t : ℝ, (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) *
                ‖exampleSignal r (M 0 0 / M 0 1) hr t‖ ^ 2) ^ 2 =
            ((|M 0 1| / 2) *
              |∫ t : ℝ, (deriv (fun s : ℝ ↦ s * exampleWeight r s) t) *
                ‖exampleSignal r (M 0 0 / M 0 1) hr t‖ ^ 2|) ^ 2 := by
        rw [mul_pow, div_pow, sq_abs, sq_abs]
        ring
      rw [hsq_eq, Real.sqrt_sq (by positivity)]
    rwa [hhpw_eq]
  · rwa [exampleSignal_moment_prod hb η hr]

end ExampleOne

end Papers.arxiv_2507_00010

end
