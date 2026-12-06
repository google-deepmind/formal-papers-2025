module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_12568.PowerSeriesKorovkin
public import Papers.arxiv_2510_12568.SzaszOperators

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Exponential Korovkin-Type Theorems via Integral Summability of Power Series Methods

This module formalizes the integral summability exponential Korovkin framework from Section 4 of
Dilek Söylemez and Mehmet Ünver, *"On Korovkin-type theorems including exponential test functions on
infinite intervals through power series convergence"* (`arXiv:2510.12568`), together with the full
conclusion of Example 1 from Section 3 and the general Abel–Borel theorem for Example 2 from
Section 4, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12568.tendsto_borel_example1Op`: full convergence conclusion of Example 1
  for all `φ ∈ C_*[0, ∞)`, deduced from `tendsto_borel_korovkin`.
* `Papers.arxiv_2510_12568.IntegralSummabilityMethod`: nonnegative regular integral summability
  kernels `K s y` on `(0, ∞)` satisfying Connor–Swardson regularity.
* `Papers.arxiv_2510_12568.abelIntegralMethod`: Abel integral summability kernel
  `(1 / s) e^{-y / s}` for `s > 0`, with verification of Connor–Swardson regularity.
* `Papers.arxiv_2510_12568.UniformPowerSeriesBound`, `Papers.arxiv_2510_12568.powerSeriesAvgV`,
  and `Papers.arxiv_2510_12568.integralPowerSeriesOp`: the averaged operators `V_{P, R}^y` and
  `ℱ_{P, R}^s` as positive linear operators `CConv →ₚ[ℝ] BConv` (Proposition 2).
* `Papers.arxiv_2510_12568.tendsto_integral_powerSeries_korovkin`: the exponential Korovkin
  theorem via integral summability of Borel-type power series methods.
* `Papers.arxiv_2510_12568.example2Op`,
  `Papers.arxiv_2510_12568.uniformPowerSeriesBound_example2Op`,
  `Papers.arxiv_2510_12568.example2Op_not_tendsto_zero`,
  `Papers.arxiv_2510_12568.example2Op_not_borel_zero`, and
  `Papers.arxiv_2510_12568.tendsto_example2_abelBorel`: Example 2, proving
  Abel–Borel convergence of `α_m S_{m+1} φ` for nonnegative Abel-to-1 sequences `α` satisfying
  Eq. (4.1).

## Source correspondence

* Section 3, Example 1 (`main.tex:398-478`): `tendsto_borel_example1Op`.
* Section 4, Eqs. (4.1)–(4.4) (`main.tex:489-520`) and Proposition 2 (`main.tex:526-539`):
  `UniformPowerSeriesBound`, `IntegralSummabilityMethod`, `powerSeriesAvgV`,
  `integralPowerSeriesOp`.
* Section 4, Theorem 4 (`main.tex:664-687`), Eqs. (4.9)–(4.10):
  `tendsto_integral_powerSeries_korovkin`.
* Section 4, Example 2 (`main.tex:782-911`), Eqs. (4.14)–(4.18):
  `abelIntegralMethod`, `integralPowerSeriesOp_abel_borel_apply`, `example2Op`,
  `tendsto_example2_abelBorel`.

## Formalization Notes

* In Example 2 (`main.tex:782-911`), the source writes `(1 - y) ∑_{m=0}^∞ y^m |α_m - 1| → 0`,
  which holds under strong Abel convergence rather than ordinary Abel convergence
  (`α_m = 1 + (-1)^m` is a counterexample); also positivity of `R_m = α_m S_{m+1}` requires
  `α_m ≥ 0` and Proposition 2 / Theorem 4 require Eq. (4.1) (`UniformPowerSeriesBound`). Here
  `tendsto_example2_abelBorel` is proved directly from ordinary Abel convergence `α_m → 1 (A)`
  for any nonnegative sequence `α` satisfying Eq. (4.1) (and `uniformPowerSeriesBound_example2Op`
  verifies Eq. (4.1) whenever `α` is bounded).
* In Proposition 2 (`main.tex:526-539`) and Theorem 4 (`main.tex:664-687`), minor typographical
  `φ(y)`/`(y)` argument misprints in Eq. (4.2) (`main.tex:497`) and the proof of Theorem 4
  (`main.tex:730-762`) are resolved by evaluating at `φ` and `ξ`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology

open scoped ENNReal

namespace Papers.arxiv_2510_12568

/-! ### 1. Completion of Example 1 via Borel Exponential Korovkin Theorem -/

/-- Complete conclusion of Example 1: `example1Op m φ` converges uniformly to `φ` in the Borel
sense for every `φ ∈ C_*[0, ∞)`. -/
theorem tendsto_borel_example1Op (φ : CConv) :
    Tendsto (fun y : ℝ ↦
        Real.exp (-y) *
          ‖∑' m : ℕ, (y ^ m / (Nat.factorial m : ℝ)) • (example1Op m φ - cConvToBConv φ)‖)
      atTop (𝓝 0) :=
  tendsto_borel_korovkin example1Op
    (fun _ hy ↦ by
      simpa only [borelMethod_coeff, mul_assoc] using
        summable_norm_example1Op_expTestFun_zero_borel hy.le)
    tendsto_borel_example1Op_expTestFun φ

/-! ### 2. Integral Summability Methods and the Abel Integral Kernel -/

/-- A nonnegative regular integral summability method on `[0, ∞) × (0, ∞)` in the sense of
Connor–Swardson. -/
structure IntegralSummabilityMethod where
  /-- Integral kernel `K(s, y)` for `s ≥ 0` and `y > 0`. -/
  kernel : ℝ → ℝ → ℝ
  /-- Nonnegativity of `K(s, y)` for `s ≥ 0` and `y > 0`. -/
  nonneg : ∀ s y : ℝ, 0 ≤ s → 0 < y → 0 ≤ kernel s y
  /-- Integrability of `y ↦ K(s, y)` on `(0, ∞)` for every `s ≥ 0`. -/
  integrableOn : ∀ s : ℝ, 0 ≤ s → IntegrableOn (kernel s) (Set.Ioi 0) volume
  /-- Uniform `L¹`-boundedness `sup_{s ≥ 0} ∫_{(0, ∞)} K(s, y) dy < ∞`. -/
  exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∫ y in Set.Ioi (0 : ℝ), kernel s y ≤ C
  /-- Normalization condition `∫_{(0, ∞)} K(s, y) dy → 1` as `s → ∞`. -/
  tendsto_integral_one :
    Tendsto (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), kernel s y) atTop (𝓝 1)
  /-- Connor–Swardson regularity: vanishing mass on `(0, Y]` for every `Y > 0`. -/
  tendsto_integral_Ioc_zero :
    ∀ Y : ℝ, 0 < Y → Tendsto (fun s : ℝ ↦ ∫ y in Set.Ioc 0 Y, kernel s y) atTop (𝓝 0)

attribute [nolint defsWithUnderscore] IntegralSummabilityMethod.kernel

/-- The kernel `K(s, y) = (1 / s) e^{-y / s}` for `s > 0` defining the Abel integral summability
method. -/
@[nolint defsWithUnderscore]
def abelIntegralKernel (s y : ℝ) : ℝ :=
  if 0 < s then (1 / s) * Real.exp (-y / s) else 0

/-- Evaluation of `abelIntegralKernel s y` for `s > 0`. -/
@[simp]
theorem abelIntegralKernel_of_pos {s : ℝ} (hs : 0 < s) (y : ℝ) :
    abelIntegralKernel s y = (1 / s) * Real.exp (-y / s) := by
  simp only [abelIntegralKernel, hs, ↓reduceIte]

private lemma integrableOn_abelIntegralKernel (s : ℝ) :
    IntegrableOn (abelIntegralKernel s) (Set.Ioi 0) volume := by
  by_cases hs0 : 0 < s
  · have hgam := (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 : ℝ) - 1)) 0 (inv_pos.2 hs0)).2
        (by simpa only [mul_zero] using Real.GammaIntegral_convergent (s := (1 : ℝ)) zero_lt_one)
    have hint : IntegrableOn (fun y : ℝ ↦ (1 / s) * (Real.exp (-(s⁻¹ * y)) *
        (s⁻¹ * y) ^ ((1 : ℝ) - 1))) (Set.Ioi 0) volume := hgam.const_mul (1 / s)
    refine hint.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abelIntegralKernel_of_pos hs0, sub_self, Real.rpow_zero, mul_one, one_div]
    ring_nf
  · have hzero : Set.EqOn (abelIntegralKernel s) (fun _ ↦ (0 : ℝ)) (Set.Ioi 0) := by
      intro y _
      simp [abelIntegralKernel, hs0]
    exact (integrableOn_zero (s := Set.Ioi (0 : ℝ)) (μ := volume)).congr_fun
      (fun y hy ↦ (hzero hy).symm) measurableSet_Ioi

private lemma integral_abelIntegralKernel_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ y in Set.Ioi (0 : ℝ), abelIntegralKernel s y = 1 := by
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ)) (r := 1 / s) zero_lt_one
    (one_div_pos.2 hs)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at hint
  have hcongr : ∫ y in Set.Ioi (0 : ℝ), abelIntegralKernel s y =
      ∫ y in Set.Ioi (0 : ℝ), (1 / s) * Real.exp (-(1 / s * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [abelIntegralKernel_of_pos hs]
    congr 2
    ring
  rw [hcongr, integral_const_mul, hint, one_div_one_div, one_div_mul_cancel hs.ne']

private lemma integral_abelIntegralKernel_Ioc {s Y : ℝ} (hs : 0 < s) (hY : 0 < Y) :
    ∫ y in Set.Ioc 0 Y, abelIntegralKernel s y = 1 - Real.exp (-Y / s) := by
  have hdiff : ∀ y ∈ Set.uIcc 0 Y,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t / s)) (abelIntegralKernel s y) y := by
    intro y _
    rw [abelIntegralKernel_of_pos hs]
    have hd : HasDerivAt (fun t : ℝ ↦ -t / s) (-(1 / s)) y := by
      have hd0 : HasDerivAt (fun t : ℝ ↦ (-t) / s) (-1 / s) y := (hasDerivAt_id y).neg.div_const s
      refine hd0.congr_deriv ?_
      ring
    have hexp := (hd.exp).neg
    refine hexp.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (abelIntegralKernel s) volume 0 Y := by
    have hcont : Continuous (abelIntegralKernel s) := by
      have : abelIntegralKernel s = fun y ↦ (1 / s) * Real.exp (-y / s) :=
        funext fun y ↦ abelIntegralKernel_of_pos hs y
      rw [this]
      fun_prop
    exact hcont.intervalIntegrable 0 Y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
  rw [intervalIntegral.integral_of_le hY.le] at hftc
  rw [hftc]
  simp only [neg_zero, zero_div, Real.exp_zero]
  ring

/-- The Abel integral summability method `K(s, y) = (1 / s) e^{-y / s}` (`s > 0`). -/
@[nolint defsWithUnderscore]
def abelIntegralMethod : IntegralSummabilityMethod where
  kernel := abelIntegralKernel
  nonneg s y _ _ := by
    dsimp only [abelIntegralKernel]
    split_ifs
    · positivity
    · exact le_rfl
  integrableOn s _ := integrableOn_abelIntegralKernel s
  exists_bound := ⟨1, zero_le_one, fun s _ ↦ by
    by_cases hs : 0 < s
    · rw [integral_abelIntegralKernel_Ioi hs]
    · have hcongr : ∫ y in Set.Ioi (0 : ℝ), abelIntegralKernel s y =
          ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp [abelIntegralKernel, hs]
      rw [hcongr, integral_zero]
      exact zero_le_one⟩
  tendsto_integral_one := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (integral_abelIntegralKernel_Ioi hs).symm
  tendsto_integral_Ioc_zero Y hY := by
    have hlim : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-Y / s)) atTop (𝓝 (1 - Real.exp 0)) := by
      have hdiv : Tendsto (fun s : ℝ ↦ -Y / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
    simp only [Real.exp_zero, sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (integral_abelIntegralKernel_Ioc hs hY).symm

/-- Kernel formula for `abelIntegralMethod`. -/
theorem abelIntegralMethod_kernel (s y : ℝ) :
    abelIntegralMethod.kernel s y = abelIntegralKernel s y := by rfl

/-- Kernel evaluation for `abelIntegralMethod` at `s > 0`. -/
@[simp]
theorem abelIntegralMethod_kernel_of_pos {s : ℝ} (hs : 0 < s) (y : ℝ) :
    abelIntegralMethod.kernel s y = (1 / s) * Real.exp (-y / s) :=
  abelIntegralKernel_of_pos hs y

/-! ### 3. Section 4 Averaged Operators `V_{P, R}^y` and `ℱ_{P, R}^s` -/

/-- Uniform power series growth bound (Eq. (4.1), `main.tex:489-492`):
`M = sup_{0 < y < R} (p(y))⁻¹ ∑' m, ‖R_m φ_0‖ p_m y^m < ∞`
for a power series method `P` and operators `R_m : CConv →ₚ[ℝ] BConv`. -/
@[nolint defsWithUnderscore]
def UniformPowerSeriesBound (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv) (M : ℝ) : Prop :=
  (∀ y : ℝ, 0 < y → ENNReal.ofReal y < P.radius →
    Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) ∧
  ∀ y : ℝ, 0 < y → ENNReal.ofReal y < P.radius →
    (P.eval y)⁻¹ * ∑' m : ℕ, ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m ≤ M

/-- Definitional characterization of `UniformPowerSeriesBound`. -/
theorem uniformPowerSeriesBound_def (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv) (M : ℝ) :
    UniformPowerSeriesBound P R M ↔
      (∀ y : ℝ, 0 < y → ENNReal.ofReal y < P.radius →
        Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) ∧
      ∀ y : ℝ, 0 < y → ENNReal.ofReal y < P.radius →
        (P.eval y)⁻¹ * ∑' m : ℕ, ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m ≤ M := by rfl

/-- Summability projection for `UniformPowerSeriesBound`. -/
theorem UniformPowerSeriesBound.summable {P : PowerSeriesMethod} {R : ℕ → CConv →ₚ[ℝ] BConv}
    {M : ℝ} (hM : UniformPowerSeriesBound P R M) {y : ℝ} (hy : 0 < y)
    (hyR : ENNReal.ofReal y < P.radius) :
    Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) :=
  hM.1 y hy hyR

/-- Uniform weighted bound projection for `UniformPowerSeriesBound`. -/
theorem UniformPowerSeriesBound.le {P : PowerSeriesMethod} {R : ℕ → CConv →ₚ[ℝ] BConv}
    {M : ℝ} (hM : UniformPowerSeriesBound P R M) {y : ℝ} (hy : 0 < y)
    (hyR : ENNReal.ofReal y < P.radius) :
    (P.eval y)⁻¹ * ∑' m : ℕ, ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m ≤ M :=
  hM.2 y hy hyR

/-- Nonnegativity `0 ≤ M` under `UniformPowerSeriesBound P R M`. -/
theorem uniformPowerSeriesBound_nonneg {P : PowerSeriesMethod} (hR : P.radius = ⊤)
    {R : ℕ → CConv →ₚ[ℝ] BConv} {M : ℝ} (hM : UniformPowerSeriesBound P R M) : 0 ≤ M := by
  have hyR : ENNReal.ofReal 1 < P.radius := hR ▸ ENNReal.ofReal_lt_top
  have h1 := hM.le zero_lt_one hyR
  have hpos : 0 ≤ (P.eval 1)⁻¹ * ∑' m : ℕ, ‖R m (expTestFun 0)‖ * P.coeff m * (1 : ℝ) ^ m :=
    mul_nonneg (inv_nonneg.2 (P.eval_pos zero_le_one hyR).le)
      (tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (P.coeff_nonneg m))
        (pow_nonneg zero_le_one m))
  exact hpos.trans h1

/-- The power-series averaged positive linear operator `V_{P, R}^y : CConv →ₚ[ℝ] BConv` for `y > 0`
when `P.radius = ⊤` and `UniformPowerSeriesBound P R M`. -/
@[nolint defsWithUnderscore]
def powerSeriesAvgV (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (y : ℝ) (hy : 0 < y) : CConv →ₚ[ℝ] BConv :=
  powerSeriesOpAvg P R y hy.le (hR ▸ ENNReal.ofReal_lt_top)
    (hM.summable hy (hR ▸ ENNReal.ofReal_lt_top))

/-- Pointwise evaluation formula for `V_{P, R}^y`. -/
@[simp, grind =]
theorem powerSeriesAvgV_apply (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (y : ℝ) (hy : 0 < y) (φ : CConv) (ξ : HalfLine) :
    (powerSeriesAvgV P hR R hM y hy φ).1 ξ =
      (P.eval y)⁻¹ * ∑' m : ℕ, (P.coeff m * y ^ m) * (R m φ).1 ξ :=
  powerSeriesOpAvg_eval_apply P R y hy.le (hR ▸ ENNReal.ofReal_lt_top)
    (hM.summable hy (hR ▸ ENNReal.ofReal_lt_top)) φ ξ

/-- Uniform operator bound `‖V_{P, R}^y φ‖ ≤ M * ‖φ‖` (Eq. (4.6), `main.tex:572-578`). -/
theorem norm_powerSeriesAvgV_le (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (y : ℝ) (hy : 0 < y) (φ : CConv) :
    ‖powerSeriesAvgV P hR R hM y hy φ‖ ≤ M * ‖φ‖ := by
  have hyR : ENNReal.ofReal y < P.radius := hR ▸ ENNReal.ofReal_lt_top
  have h1 := norm_powerSeriesOpAvg_le P R y hy.le hyR (hM.1 y hy hyR) φ
  exact h1.trans (mul_le_mul_of_nonneg_right (hM.2 y hy hyR) (norm_nonneg φ))

/-- Pointwise uniform bound `|(V_{P, R}^y φ)(ξ)| ≤ M * ‖φ‖` for all `y > 0` and `ξ ≥ 0`. -/
theorem abs_powerSeriesAvgV_apply_le (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (y : ℝ) (hy : 0 < y) (φ : CConv) (ξ : HalfLine) :
    |(powerSeriesAvgV P hR R hM y hy φ).1 ξ| ≤ M * ‖φ‖ :=
  (bConv_abs_apply_le_norm _ ξ).trans (norm_powerSeriesAvgV_le P hR R hM y hy φ)

private lemma continuousOn_powerSeriesMethod_eval_Ioi (P : PowerSeriesMethod) (hR : P.radius = ⊤) :
    ContinuousOn P.eval (Set.Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  set r : ℝ := (y₀ : ℝ) + 1
  have hr0 : 0 < r := by linarith [show 0 < (y₀ : ℝ) from y₀.2]
  have hrR : ENNReal.ofReal r < P.radius := hR ▸ ENNReal.ofReal_lt_top
  let s : Set (Set.Ioi (0 : ℝ)) := {y : Set.Ioi (0 : ℝ) | (y : ℝ) ≤ r}
  have hs_nhds : s ∈ 𝓝 y₀ := by
    have hopen : IsOpen {y : Set.Ioi (0 : ℝ) | (y : ℝ) < r} :=
      isOpen_Iio.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun y hy ↦ (le_of_lt hy : (y : ℝ) ≤ r)
    change (y₀ : ℝ) < (y₀ : ℝ) + 1
    linarith
  have hcont : ContinuousOn (fun y : Set.Ioi (0 : ℝ) ↦ P.eval (y : ℝ)) s := by
    refine continuousOn_tsum (u := fun m : ℕ ↦ P.coeff m * r ^ m)
      (fun m ↦ Continuous.continuousOn (continuous_const.mul (continuous_subtype_val.pow m)))
      (P.summable_on hr0.le hrR) fun m y hy ↦ ?_
    have hy0 : 0 ≤ (y : ℝ) := (show (0 : ℝ) < y from y.2).le
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (P.coeff_nonneg m), abs_of_nonneg hy0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy m) (P.coeff_nonneg m)
  exact (hcont y₀ (by change (y₀ : ℝ) ≤ (y₀ : ℝ) + 1; linarith)).continuousAt hs_nhds

private lemma measurable_powerSeriesAvgV_apply (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (φ : CConv) (ξ : HalfLine) :
    Measurable (fun y : ℝ ↦ if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0) := by
  have hpeval : Measurable (fun y : ℝ ↦ if (0 : ℝ) < y then (P.eval y)⁻¹ else 0) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (P.eval y)⁻¹) (Set.Ioi 0) :=
      (continuousOn_powerSeriesMethod_eval_Ioi P hR).inv₀ fun y hy ↦
        P.eval_ne_zero (le_of_lt hy) (hR ▸ ENNReal.ofReal_lt_top)
    have hmeas := ContinuousOn.measurable_piecewise (f := fun y : ℝ ↦ (P.eval y)⁻¹)
      (g := fun _ : ℝ ↦ (0 : ℝ)) hcont continuous_zero.continuousOn measurableSet_Ioi
    have heq_pw : (Set.Ioi (0 : ℝ)).piecewise (fun y : ℝ ↦ (P.eval y)⁻¹) (fun _ : ℝ ↦ (0 : ℝ)) =
        fun y : ℝ ↦ if (0 : ℝ) < y then (P.eval y)⁻¹ else 0 := by
      ext y
      simp only [Set.piecewise, Set.mem_Ioi]
    rwa [heq_pw] at hmeas
  have hseries : Measurable (fun y : ℝ ↦
      ∑' m : ℕ, if (0 : ℝ) < y then (P.coeff m * y ^ m) * (R m φ).1 ξ else 0) := by
    refine Measurable.tsum fun m ↦ ?_
    refine Measurable.ite measurableSet_Ioi ?_ measurable_zero
    exact ((measurable_const.mul (measurable_id.pow_const m)).mul measurable_const)
  have heq : (fun y : ℝ ↦ if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0) =
      fun y : ℝ ↦ (if (0 : ℝ) < y then (P.eval y)⁻¹ else 0) *
        ∑' m : ℕ, if (0 : ℝ) < y then (P.coeff m * y ^ m) * (R m φ).1 ξ else 0 := by
    ext y
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceDIte, ↓reduceIte, powerSeriesAvgV_apply]
    · simp only [hy, ↓reduceDIte, ↓reduceIte, zero_mul]
  rw [heq]
  exact hpeval.mul hseries

private lemma measurable_powerSeriesAvgV_lim (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M) (φ : CConv) :
    Measurable (fun y : ℝ ↦
      if hy : 0 < y then bConvLim (powerSeriesAvgV P hR R hM y hy φ) else 0) := by
  have hseq : ∀ n : ℕ, Measurable (fun y : ℝ ↦
      if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ⟨(n : ℝ), Nat.cast_nonneg n⟩
        else 0) :=
    fun n ↦ measurable_powerSeriesAvgV_apply P hR R hM φ ⟨(n : ℝ), Nat.cast_nonneg n⟩
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ ↦ fun y : ℝ ↦
      if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ⟨(n : ℝ), Nat.cast_nonneg n⟩
        else 0) hseq ?_
  rw [tendsto_pi_nhds]
  intro y
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceDIte]
    have hnat : Tendsto (fun n : ℕ ↦ (⟨(n : ℝ), Nat.cast_nonneg n⟩ : HalfLine)) atTop atTop :=
      tendsto_Ici_atTop.mpr tendsto_natCast_atTop_atTop
    exact (tendsto_bConvLim_atTop (powerSeriesAvgV P hR R hM y hy φ)).comp hnat
  · simp only [hy, ↓reduceDIte, tendsto_const_nhds]

private lemma norm_kernel_mul_powerSeriesAvgV_apply_le
    (K : IntegralSummabilityMethod) (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    {s : ℝ} (hs : 0 ≤ s) (φ : CConv) (ξ : HalfLine) {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) :
    ‖K.kernel s y * if hy0 : 0 < y then (powerSeriesAvgV P hR R hM y hy0 φ).1 ξ else 0‖ ≤
      (M * ‖φ‖) * K.kernel s y := by
  have hy_pos : 0 < y := hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nonneg s y hs hy_pos), mul_comm]
  simp only [hy_pos, ↓reduceDIte]
  exact mul_le_mul_of_nonneg_right (abs_powerSeriesAvgV_apply_le P hR R hM y hy_pos φ ξ)
    (K.nonneg s y hs hy_pos)

private lemma integrableOn_kernel_mul_powerSeriesAvgV_apply
    (K : IntegralSummabilityMethod) (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    {s : ℝ} (hs : 0 ≤ s) (φ : CConv) (ξ : HalfLine) :
    IntegrableOn (fun y : ℝ ↦
        K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0)
      (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun y : ℝ ↦ (M * ‖φ‖) * K.kernel s y) (Set.Ioi 0) volume :=
    (K.integrableOn s hs).const_mul (M * ‖φ‖)
  refine hdom.mono' ?_ ?_
  · exact ((K.integrableOn s hs).aestronglyMeasurable).mul
      (measurable_powerSeriesAvgV_apply P hR R hM φ ξ).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact norm_kernel_mul_powerSeriesAvgV_apply_le K P hR R hM hs φ ξ hy

private lemma integrableOn_kernel_mul_powerSeriesAvgV_lim
    (K : IntegralSummabilityMethod) (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    {s : ℝ} (hs : 0 ≤ s) (φ : CConv) :
    IntegrableOn (fun y : ℝ ↦
        K.kernel s y * if hy : 0 < y then bConvLim (powerSeriesAvgV P hR R hM y hy φ) else 0)
      (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun y : ℝ ↦ (M * ‖φ‖) * K.kernel s y) (Set.Ioi 0) volume :=
    (K.integrableOn s hs).const_mul (M * ‖φ‖)
  refine hdom.mono' ?_ ?_
  · exact ((K.integrableOn s hs).aestronglyMeasurable).mul
      (measurable_powerSeriesAvgV_lim P hR R hM φ).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nonneg s y hs hy_pos), mul_comm]
    simp only [hy_pos, ↓reduceDIte]
    exact mul_le_mul_of_nonneg_right
      ((abs_bConvLim_le_norm _).trans (norm_powerSeriesAvgV_le P hR R hM y hy_pos φ))
      (K.nonneg s y hs hy_pos)

private lemma integralPowerSeriesOp_convAtInfty
    (K : IntegralSummabilityMethod) (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    {s : ℝ} (hs : 0 ≤ s) (φ : CConv) :
    ConvAtInftyFun fun ξ : HalfLine ↦
      ∫ y in Set.Ioi (0 : ℝ),
        K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0 := by
  refine ⟨∫ y in Set.Ioi (0 : ℝ),
      K.kernel s y * if hy : 0 < y then bConvLim (powerSeriesAvgV P hR R hM y hy φ) else 0, ?_⟩
  rw [tendsto_comap_halfLine_iff_atTop]
  have hdom : IntegrableOn (fun y : ℝ ↦ (M * ‖φ‖) * K.kernel s y) (Set.Ioi 0) volume :=
    (K.integrableOn s hs).const_mul (M * ‖φ‖)
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun y ↦ (M * ‖φ‖) * K.kernel s y)
    (Eventually.of_forall fun ξ ↦ ((K.integrableOn s hs).aestronglyMeasurable).mul
      (measurable_powerSeriesAvgV_apply P hR R hM φ ξ).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_) hdom ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact norm_kernel_mul_powerSeriesAvgV_apply_le K P hR R hM hs φ ξ hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := hy
    simp only [hy_pos, ↓reduceDIte]
    exact tendsto_const_nhds.mul (tendsto_bConvLim_atTop (powerSeriesAvgV P hR R hM y hy_pos φ))

private lemma integralPowerSeriesOp_abs_le
    (K : IntegralSummabilityMethod) (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    {s : ℝ} (hs : 0 ≤ s) (φ : CConv) (ξ : HalfLine) :
    |∫ y in Set.Ioi (0 : ℝ),
        K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0| ≤
      (M * ‖φ‖) * ∫ y in Set.Ioi (0 : ℝ), K.kernel s y := by
  have hint := integrableOn_kernel_mul_powerSeriesAvgV_apply K P hR R hM hs φ ξ
  have hdom : IntegrableOn (fun y : ℝ ↦ (M * ‖φ‖) * K.kernel s y) (Set.Ioi 0) volume :=
    (K.integrableOn s hs).const_mul (M * ‖φ‖)
  calc
    |∫ y in Set.Ioi (0 : ℝ),
        K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0|
      ≤ ∫ y in Set.Ioi (0 : ℝ),
          ‖K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0‖ :=
        norm_integral_le_integral_norm (f := fun y : ℝ ↦ K.kernel s y *
          if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0)
    _ ≤ ∫ y in Set.Ioi (0 : ℝ), (M * ‖φ‖) * K.kernel s y :=
        setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun y hy ↦
          norm_kernel_mul_powerSeriesAvgV_apply_le K P hR R hM hs φ ξ hy
    _ = (M * ‖φ‖) * ∫ y in Set.Ioi (0 : ℝ), K.kernel s y := integral_const_mul _ _

/-- **Proposition 2** (Section 4, `main.tex:526-539`, Eq. (4.3) `main.tex:510-514`): for a regular
integral summability method `K`, non-polynomial Borel-type power series method `P`, operator
sequence `R` satisfying Eq. (4.1), and `s ≥ 0`, `ℱ_{P, R}^s` maps `C_*[0, ∞)` positively and
linearly into `B_*[0, ∞)`. -/
@[nolint defsWithUnderscore]
def integralPowerSeriesOp (K : IntegralSummabilityMethod) (P : PowerSeriesMethod)
    (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (s : ℝ) (hs : 0 ≤ s) : CConv →ₚ[ℝ] BConv where
  toFun φ :=
    bConvOfAbsLe
      (fun ξ : HalfLine ↦
        ∫ y in Set.Ioi (0 : ℝ),
          K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0)
      ((M * ‖φ‖) * ∫ y in Set.Ioi (0 : ℝ), K.kernel s y)
      (by exact integralPowerSeriesOp_abs_le K P hR R hM hs φ)
      (by exact integralPowerSeriesOp_convAtInfty K P hR R hM hs φ)
  map_add' φ ψ := by
    ext ξ
    change (∫ y in Set.Ioi (0 : ℝ), K.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy (φ + ψ)).1 ξ else 0) =
      (∫ y in Set.Ioi (0 : ℝ), K.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0) +
      (∫ y in Set.Ioi (0 : ℝ), K.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy ψ).1 ξ else 0)
    have hcongr : (fun y : ℝ ↦ K.kernel s y *
          if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy (φ + ψ)).1 ξ else 0) =
        fun y : ℝ ↦
          (K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0) +
          (K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy ψ).1 ξ else 0) := by
      ext y
      by_cases hy : 0 < y
      · simp only [hy, ↓reduceDIte, map_add, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
        ring
      · simp only [hy, ↓reduceDIte, mul_zero, add_zero]
    rw [hcongr, integral_add (integrableOn_kernel_mul_powerSeriesAvgV_apply K P hR R hM hs φ ξ)
      (integrableOn_kernel_mul_powerSeriesAvgV_apply K P hR R hM hs ψ ξ)]
  map_smul' c φ := by
    ext ξ
    change (∫ y in Set.Ioi (0 : ℝ), K.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy (c • φ)).1 ξ else 0) =
      c * ∫ y in Set.Ioi (0 : ℝ), K.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0
    have hcongr : (fun y : ℝ ↦ K.kernel s y *
          if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy (c • φ)).1 ξ else 0) =
        fun y : ℝ ↦ c * (K.kernel s y *
          if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0) := by
      ext y
      by_cases hy : 0 < y
      · simp only [hy, ↓reduceDIte, map_smul, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
        ring
      · simp only [hy, ↓reduceDIte, mul_zero]
    rw [hcongr, integral_const_mul]
  monotone' φ ψ hφψ := by
    intro ξ
    change (∫ y in Set.Ioi (0 : ℝ), K.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0) ≤
      ∫ y in Set.Ioi (0 : ℝ), K.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy ψ).1 ξ else 0
    refine setIntegral_mono_on (integrableOn_kernel_mul_powerSeriesAvgV_apply K P hR R hM hs φ ξ)
      (integrableOn_kernel_mul_powerSeriesAvgV_apply K P hR R hM hs ψ ξ) measurableSet_Ioi
      fun y hy ↦ ?_
    have hy_pos : 0 < y := hy
    simp only [hy_pos, ↓reduceDIte]
    exact mul_le_mul_of_nonneg_left
      (OrderHomClass.mono (powerSeriesAvgV P hR R hM y hy_pos) hφψ ξ) (K.nonneg s y hs hy_pos)

/-- Pointwise evaluation formula for `integralPowerSeriesOp`. -/
@[simp, grind =]
theorem integralPowerSeriesOp_apply (K : IntegralSummabilityMethod) (P : PowerSeriesMethod)
    (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (s : ℝ) (hs : 0 ≤ s) (φ : CConv) (ξ : HalfLine) :
    (integralPowerSeriesOp K P hR R hM s hs φ).1 ξ =
      ∫ y in Set.Ioi (0 : ℝ),
        K.kernel s y * if hy : 0 < y then (powerSeriesAvgV P hR R hM y hy φ).1 ξ else 0 :=
  by rfl

/-- Limit at infinity of `integralPowerSeriesOp K P hR R hM s hs φ` (Eq. (4.8), `main.tex:590`).
-/
theorem integralPowerSeriesOp_bConvLim (K : IntegralSummabilityMethod) (P : PowerSeriesMethod)
    (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ} (hM : UniformPowerSeriesBound P R M)
    (s : ℝ) (hs : 0 ≤ s) (φ : CConv) :
    bConvLim (integralPowerSeriesOp K P hR R hM s hs φ) =
      ∫ y in Set.Ioi (0 : ℝ),
        K.kernel s y * if hy : 0 < y then bConvLim (powerSeriesAvgV P hR R hM y hy φ) else 0 := by
  refine bConvLim_eq_of_tendsto ?_
  rw [tendsto_comap_halfLine_iff_atTop]
  have hdom : IntegrableOn (fun y : ℝ ↦ (M * ‖φ‖) * K.kernel s y) (Set.Ioi 0) volume :=
    (K.integrableOn s hs).const_mul (M * ‖φ‖)
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun y ↦ (M * ‖φ‖) * K.kernel s y)
    (Eventually.of_forall fun ξ ↦ ((K.integrableOn s hs).aestronglyMeasurable).mul
      (measurable_powerSeriesAvgV_apply P hR R hM φ ξ).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_) hdom ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact norm_kernel_mul_powerSeriesAvgV_apply_le K P hR R hM hs φ ξ hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := hy
    simp only [hy_pos, ↓reduceDIte]
    exact tendsto_const_nhds.mul (tendsto_bConvLim_atTop (powerSeriesAvgV P hR R hM y hy_pos φ))

/-! ### 4. Theorem 4 (`main.tex:664-687`): Integral Summability Exponential Korovkin Theorem -/

/-- **Theorem 4** (`main.tex:664-687`): for a nonnegative regular integral summability method `K`,
non-polynomial Borel-type power series method `P`, and positive linear operators
`R_m : CConv →ₚ[ℝ] BConv` satisfying Eq. (4.1), uniform convergence of `ℱ_{P, R}^s φ_ν` to `φ_ν`
for `ν = 0, 1, 2` implies uniform convergence `‖ℱ_{P, R}^s φ - φ‖ → 0` as `s → ∞` for every
`φ ∈ C_*[0, ∞)`. -/
theorem tendsto_integral_powerSeries_korovkin (K : IntegralSummabilityMethod)
    (P : PowerSeriesMethod) (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ}
    (hM : UniformPowerSeriesBound P R M)
    (htest : ∀ ν : ℕ, ν ≤ 2 →
      Tendsto (fun s : ℝ ↦
          ‖integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s) (expTestFun ν) -
              expTestFunB ν‖)
        atTop (𝓝 0))
    (φ : CConv) :
    Tendsto (fun s : ℝ ↦
        ‖integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s) φ - cConvToBConv φ‖)
      atTop (𝓝 0) :=
  tendsto_korovkin_exp_of_posLinearMap
    (fun s : ℝ ↦ integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s)) atTop htest φ

/-- Clean variant of `tendsto_integral_powerSeries_korovkin` using `∀ᶠ s in atTop` over `s ≥ 0`. -/
theorem tendsto_integral_powerSeries_korovkin' (K : IntegralSummabilityMethod)
    (P : PowerSeriesMethod) (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ}
    (hM : UniformPowerSeriesBound P R M) (F : ℝ → CConv →ₚ[ℝ] BConv)
    (hF : ∀ (s : ℝ) (hs : 0 ≤ s), F s = integralPowerSeriesOp K P hR R hM s hs)
    (htest : ∀ ν : ℕ, ν ≤ 2 →
      Tendsto (fun s : ℝ ↦ ‖F s (expTestFun ν) - expTestFunB ν‖) atTop (𝓝 0))
    (φ : CConv) :
    Tendsto (fun s : ℝ ↦ ‖F s φ - cConvToBConv φ‖) atTop (𝓝 0) := by
  have hmain := tendsto_integral_powerSeries_korovkin K P hR R hM (fun ν hν ↦ ?_) φ
  · refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [max_eq_right hs, hF s hs]
  · refine (htest ν hν).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [max_eq_right hs, hF s hs]

/-! ### 5. Series Reduction for Abel–Borel Summability (Eqs. (4.14)–(4.15)) -/

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {m : ℕ} {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ y ^ ((m : ℝ) + 1 - 1) * Real.exp (-(r * y)))
      (Set.Ioi 0) volume := by
  have hgam0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((m : ℝ) + 1 - 1))
      (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ ((m : ℝ) + 1 - 1))
      (Set.Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((m : ℝ) + 1 - 1)) 0 hr).2
      (by simpa only [mul_zero] using hgam0)
  have hint : IntegrableOn
      (fun y : ℝ ↦ (r⁻¹) ^ ((m : ℝ) + 1 - 1) *
        (Real.exp (-(r * y)) * (r * y) ^ ((m : ℝ) + 1 - 1))) (Set.Ioi 0) volume :=
    hgam.const_mul _
  refine hint.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : 0 ≤ y := hy.le
  dsimp only
  rw [Real.mul_rpow hr.le hy0]
  have heq : (r⁻¹) ^ ((m : ℝ) + 1 - 1) * (r ^ ((m : ℝ) + 1 - 1)) = 1 := by
    rw [← Real.mul_rpow (inv_pos.2 hr).le hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow]
  calc
    (r⁻¹) ^ ((m : ℝ) + 1 - 1) * (Real.exp (-(r * y)) * (r ^ ((m : ℝ) + 1 - 1) *
        y ^ ((m : ℝ) + 1 - 1)))
      = ((r⁻¹) ^ ((m : ℝ) + 1 - 1) * r ^ ((m : ℝ) + 1 - 1)) *
          (y ^ ((m : ℝ) + 1 - 1) * Real.exp (-(r * y))) := by ring
    _ = y ^ ((m : ℝ) + 1 - 1) * Real.exp (-(r * y)) := by rw [heq, one_mul]

/-- Exact series identity (Eq. (4.14), `main.tex:811-814`) for `abelIntegralMethod` combined with
`borelMethod`, evaluating `(ℱ_{B, R}^s φ)(ξ)` as
`(s + 1)⁻¹ * ∑' m, (s / (s + 1))^m * (R_m φ)(ξ)`. -/
theorem integralPowerSeriesOp_abel_borel_apply (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ}
    (hM : UniformPowerSeriesBound borelMethod R M) {s : ℝ} (hs : 0 < s) (φ : CConv)
    (ξ : HalfLine) :
    (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius R hM s hs.le φ).1 ξ =
      (s + 1)⁻¹ * ∑' m : ℕ, (s / (s + 1)) ^ m * (R m φ).1 ξ := by
  rw [integralPowerSeriesOp_apply]
  have hr_eq : 1 / s + 1 = (s + 1) / s := by field_simp [hs.ne']; ring
  have hq_eq : 1 / (1 / s + 1) = s / (s + 1) := by rw [hr_eq, one_div_div]
  have hM0 : 0 ≤ M := uniformPowerSeriesBound_nonneg borelMethod_radius hM
  have hfun_eq : Set.EqOn
      (fun y : ℝ ↦ abelIntegralMethod.kernel s y *
        if hy : 0 < y then (powerSeriesAvgV borelMethod borelMethod_radius R hM y hy φ).1 ξ else 0)
      (fun y : ℝ ↦ ∑' m : ℕ,
        ((1 / s) * Real.exp (-((1 / s + 1) * y)) * (y ^ m / (Nat.factorial m : ℝ))) *
          (R m φ).1 ξ)
      (Set.Ioi 0) := by
    intro y hy
    have hy_pos : 0 < y := hy
    simp only [hy_pos, ↓reduceDIte, abelIntegralMethod_kernel_of_pos hs, powerSeriesAvgV_apply,
      borelMethod_eval, borelMethod_coeff, ← Real.exp_neg]
    have hexp_split : Real.exp (-y / s) * Real.exp (-y) = Real.exp (-((1 / s + 1) * y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      1 / s * Real.exp (-y / s) *
          (Real.exp (-y) * ∑' m : ℕ, (Nat.factorial m : ℝ)⁻¹ * y ^ m * (R m φ).1 ξ)
        = (1 / s * Real.exp (-((1 / s + 1) * y))) *
            ∑' m : ℕ, (Nat.factorial m : ℝ)⁻¹ * y ^ m * (R m φ).1 ξ := by
          rw [← hexp_split]
          ring
      _ = ∑' m : ℕ, (1 / s * Real.exp (-((1 / s + 1) * y))) *
            ((Nat.factorial m : ℝ)⁻¹ * y ^ m * (R m φ).1 ξ) := by
          rw [tsum_mul_left]
      _ = ∑' m : ℕ,
            (1 / s * Real.exp (-((1 / s + 1) * y)) * (y ^ m / (Nat.factorial m : ℝ))) *
              (R m φ).1 ξ := by
          refine tsum_congr fun m ↦ ?_
          rw [div_eq_mul_inv]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq]
  let F : ℕ → ℝ → ℝ := fun m y ↦
    ((1 / s) * Real.exp (-((1 / s + 1) * y)) * (y ^ m / (Nat.factorial m : ℝ))) * (R m φ).1 ξ
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioi 0)) := by
    intro m
    have hpow_int : IntegrableOn
        (fun y : ℝ ↦ y ^ ((m : ℝ) + 1 - 1) * Real.exp (-((1 / s + 1) * y)))
        (Set.Ioi 0) volume :=
      integrableOn_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < 1 / s + 1 by positivity)
    have hpow_int' : IntegrableOn (fun y : ℝ ↦
        ((1 / s) * (R m φ).1 ξ / (Nat.factorial m : ℝ)) *
          (y ^ ((m : ℝ) + 1 - 1) * Real.exp (-((1 / s + 1) * y))))
        (Set.Ioi 0) volume := hpow_int.const_mul _
    refine hpow_int'.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]
    rw [add_sub_cancel_right, Real.rpow_natCast]
    ring
  have hF_sum : Summable fun m : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), ‖F m y‖ := by
    have hnorm_eval : ∀ m : ℕ,
        ∫ y in Set.Ioi (0 : ℝ), ‖F m y‖ =
          ((s + 1)⁻¹ * (s / (s + 1)) ^ m) * |(R m φ).1 ξ| := by
      intro m
      have heq_pos : Set.EqOn (fun y : ℝ ↦ ‖F m y‖)
          (fun y : ℝ ↦ ((|(R m φ).1 ξ| / (s * (Nat.factorial m : ℝ))) *
            (y ^ ((m : ℝ) + 1 - 1) * Real.exp (-((1 / s + 1) * y))))) (Set.Ioi 0) := by
        intro y hy
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.exp_pos _).le) (div_nonneg (pow_nonneg hy.le m) (Nat.cast_nonneg _))),
          add_sub_cancel_right, Real.rpow_natCast]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq_pos, integral_const_mul]
      have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1 / s + 1)
        (by positivity) (by positivity)
      rw [hint, hq_eq, Real.Gamma_nat_eq_factorial, Real.rpow_add (by positivity),
        Real.rpow_natCast, Real.rpow_one]
      have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hs1_ne : s + 1 ≠ 0 := by positivity
      field_simp [hs.ne', hs1_ne, hfac_ne]
    have hM_summ : ∀ (c : ℝ) (hc : 0 ≤ c) (u : ℕ → ℝ) (hu : ∀ m, 0 ≤ u m)
        (hsu : ∀ y : ℝ, 0 < y → Summable (fun m ↦ u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m))
        (hbnd : ∀ y : ℝ, 0 < y →
          Real.exp (-y) * ∑' m, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m ≤ c),
        Summable (fun m : ℕ ↦ (s + 1)⁻¹ * (s / (s + 1)) ^ m * u m) := by
      intro c hc u hu hsu hbnd
      refine summable_of_sum_le (fun m ↦ mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (by positivity) m)) (hu m)) (c := c) fun N ↦ ?_
      have hint_sum :
          ∑ m ∈ N, (s + 1)⁻¹ * (s / (s + 1)) ^ m * u m =
            ∫ y in Set.Ioi (0 : ℝ),
              (1 / s) * Real.exp (-y / s) * Real.exp (-y) *
                ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m := by
        have hfin_eq : (fun y : ℝ ↦ (1 / s) * Real.exp (-y / s) * Real.exp (-y) *
              ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m) =
            fun y : ℝ ↦ ∑ m ∈ N, ((u m / (s * (Nat.factorial m : ℝ))) *
              (y ^ ((m : ℝ) + 1 - 1) * Real.exp (-((1 / s + 1) * y)))) := by
          ext y
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [add_sub_cancel_right, Real.rpow_natCast]
          have hexp : Real.exp (-y / s) * Real.exp (-y) = Real.exp (-((1 / s + 1) * y)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc (1 / s), hexp]
          ring
        rw [hfin_eq, integral_finsetSum N]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_const_mul]
          have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1 / s + 1)
            (by positivity) (by positivity)
          rw [hint, hq_eq, Real.Gamma_nat_eq_factorial, Real.rpow_add (by positivity),
            Real.rpow_natCast, Real.rpow_one]
          have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
          have hs1_ne : s + 1 ≠ 0 := by positivity
          field_simp [hs.ne', hs1_ne, hfac_ne]
        · intro m _
          exact (integrableOn_rpow_mul_exp_neg_mul_Ioi
            (show (0 : ℝ) < 1 / s + 1 by positivity)).const_mul _
      rw [hint_sum]
      have hleft_int : IntegrableOn (fun y : ℝ ↦
          (1 / s) * Real.exp (-y / s) * Real.exp (-y) *
            ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m) (Set.Ioi 0) volume := by
        have hfin_eq : (fun y : ℝ ↦ (1 / s) * Real.exp (-y / s) * Real.exp (-y) *
              ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m) =
            fun y : ℝ ↦ ∑ m ∈ N, ((u m / (s * (Nat.factorial m : ℝ))) *
              (y ^ ((m : ℝ) + 1 - 1) * Real.exp (-((1 / s + 1) * y)))) := by
          ext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [add_sub_cancel_right, Real.rpow_natCast]
          have hexp : Real.exp (-y / s) * Real.exp (-y) = Real.exp (-((1 / s + 1) * y)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc (1 / s), hexp]; ring
        rw [hfin_eq]
        refine integrable_finsetSum N fun m _ ↦ ?_
        exact (integrableOn_rpow_mul_exp_neg_mul_Ioi
          (show (0 : ℝ) < 1 / s + 1 by positivity)).const_mul _
      have hdom_int : IntegrableOn (fun y : ℝ ↦ c * abelIntegralMethod.kernel s y)
          (Set.Ioi 0) volume := (abelIntegralMethod.integrableOn s hs.le).const_mul c
      calc
        ∫ y in Set.Ioi (0 : ℝ),
            (1 / s) * Real.exp (-y / s) * Real.exp (-y) *
              ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m
          ≤ ∫ y in Set.Ioi (0 : ℝ), c * abelIntegralMethod.kernel s y := by
            refine setIntegral_mono_on hleft_int hdom_int measurableSet_Ioi fun y hy ↦ ?_
            have hy_pos : 0 < y := hy
            have hsum_le : ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m ≤
                ∑' m : ℕ, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m :=
              (hsu y hy_pos).sum_le_tsum N fun m _ ↦
                mul_nonneg (mul_nonneg (hu m) (by positivity)) (pow_nonneg hy_pos.le m)
            have h1 := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-y)).le
            have h2 := h1.trans (hbnd y hy_pos)
            rw [abelIntegralMethod_kernel_of_pos hs]
            calc
              (1 / s) * Real.exp (-y / s) * Real.exp (-y) *
                  ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m
                = (1 / s) * Real.exp (-y / s) *
                    (Real.exp (-y) * ∑ m ∈ N, u m * (Nat.factorial m : ℝ)⁻¹ * y ^ m) := by ring
              _ ≤ (1 / s) * Real.exp (-y / s) * c :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = c * ((1 / s) * Real.exp (-y / s)) := by ring
        _ = c * ∫ y in Set.Ioi (0 : ℝ), abelIntegralMethod.kernel s y := integral_const_mul _ _
        _ = c := by simp_rw [abelIntegralMethod_kernel, integral_abelIntegralKernel_Ioi hs,
            mul_one]
    have hsumm_0 : Summable (fun m : ℕ ↦
        (s + 1)⁻¹ * (s / (s + 1)) ^ m * ‖R m (expTestFun 0)‖) := by
      refine hM_summ M hM0 (fun m ↦ ‖R m (expTestFun 0)‖) (fun _ ↦ norm_nonneg _) ?_ ?_
      · intro y hy
        simpa only [borelMethod_coeff] using
          hM.summable hy (borelMethod_radius ▸ ENNReal.ofReal_lt_top)
      · intro y hy
        have hb := hM.le hy (borelMethod_radius ▸ ENNReal.ofReal_lt_top)
        simpa only [borelMethod_eval, ← Real.exp_neg, borelMethod_coeff] using hb
    have hsumm_abs : Summable (fun m : ℕ ↦
        (s + 1)⁻¹ * (s / (s + 1)) ^ m * |(R m φ).1 ξ|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (hsumm_0.mul_left ‖φ‖)
      have hRm : |(R m φ).1 ξ| ≤ ‖R m (expTestFun 0)‖ * ‖φ‖ :=
        (bConv_abs_apply_le_norm (R m φ) ξ).trans
          (by simpa only [expTestFun_zero] using positiveLinearMap_norm_apply_le (R m) φ)
      calc
        (s + 1)⁻¹ * (s / (s + 1)) ^ m * |(R m φ).1 ξ|
          ≤ (s + 1)⁻¹ * (s / (s + 1)) ^ m * (‖R m (expTestFun 0)‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left hRm (by positivity)
        _ = ‖φ‖ * ((s + 1)⁻¹ * (s / (s + 1)) ^ m * ‖R m (expTestFun 0)‖) := by ring
    exact hsumm_abs.congr fun m ↦ (hnorm_eval m).symm
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [← hswap, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hconst_int : ∫ y in Set.Ioi (0 : ℝ), F m y =
      ((1 / s * (R m φ).1 ξ / (Nat.factorial m : ℝ))) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ ((m : ℝ) + 1 - 1) * Real.exp (-((1 / s + 1) * y)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [F]
    rw [add_sub_cancel_right, Real.rpow_natCast]
    ring
  rw [hconst_int]
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1 / s + 1)
    (by positivity) (by positivity)
  rw [hint, hq_eq, Real.Gamma_nat_eq_factorial, Real.rpow_add (by positivity), Real.rpow_natCast,
    Real.rpow_one]
  have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hs1_ne : s + 1 ≠ 0 := by positivity
  field_simp [hs.ne', hs1_ne, hfac_ne]

/-! ### 6. Example 2: Abel-to-1 Sequences and Abel–Borel Convergence -/

/-- The positive linear operator sequence `R_m = α_m • (cConvToBConv ∘ S_{m+1})` from Example 2
for any nonnegative sequence `α : ℕ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def example2Op (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m) (m : ℕ) : CConv →ₚ[ℝ] BConv :=
  nonnegSMulPLM (α m) (hα m) (cConvToBConv.comp (szaszOp m.succPNat))

/-- Formula for `example2Op α hα m φ` as a scalar multiple in `BConv`. -/
theorem example2Op_eq_smul (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m) (m : ℕ) (φ : CConv) :
    example2Op α hα m φ = α m • cConvToBConv (szaszOp m.succPNat φ) := rfl

/-- Evaluation of `example2Op α hα m φ` at `ξ : HalfLine`. -/
@[simp, grind =]
theorem example2Op_apply (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m) (m : ℕ) (φ : CConv) (ξ : HalfLine) :
    (example2Op α hα m φ).1 ξ = α m * (szaszOp m.succPNat φ).1 ξ := by
  rw [example2Op_eq_smul]
  simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, cConvToBConv_apply]

/-- Evaluation of `example2Op` on `expTestFun 0`. -/
theorem example2Op_expTestFun_zero (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m) (m : ℕ) :
    example2Op α hα m (expTestFun 0) = α m • (1 : BConv) := by
  rw [example2Op_eq_smul, szaszOp_expTestFun_zero, expTestFun_zero, cConvToBConv_one]

/-- Uniform norm of `example2Op α hα m φ_0`. -/
theorem norm_example2Op_expTestFun_zero (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m) (m : ℕ) :
    ‖example2Op α hα m (expTestFun 0)‖ = α m := by
  rw [example2Op_expTestFun_zero, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (hα m)]

/-- When `0 ≤ α m ≤ C`, `example2Op α hα` satisfies `UniformPowerSeriesBound borelMethod _ C`
(Eq. (4.1), `main.tex:489-492`). -/
theorem uniformPowerSeriesBound_example2Op (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m) {C : ℝ}
    (hC : ∀ m : ℕ, α m ≤ C) :
    UniformPowerSeriesBound borelMethod (example2Op α hα) C := by
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < borelMethod.radius →
      Summable (fun m : ℕ ↦ ‖example2Op α hα m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m) := by
    intro y hy _
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (borelMethod.coeff_nonneg m))
        (pow_nonneg hy.le m))
      (fun m ↦ ?_)
      ((borelMethod.summable_on hy.le (borelMethod_radius ▸ ENNReal.ofReal_lt_top)).mul_left C)
    rw [norm_example2Op_expTestFun_zero]
    calc
      α m * borelMethod.coeff m * y ^ m
        = α m * (borelMethod.coeff m * y ^ m) := by ring
      _ ≤ C * (borelMethod.coeff m * y ^ m) :=
          mul_le_mul_of_nonneg_right (hC m)
            (mul_nonneg (borelMethod.coeff_nonneg m) (pow_nonneg hy.le m))
  refine ⟨hsum, fun y hy hyR ↦ ?_⟩
  have htsum_le :
      (∑' m : ℕ, ‖example2Op α hα m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m) ≤
        C * borelMethod.eval y := by
    rw [PowerSeriesMethod.eval_def, ← tsum_mul_left]
    have hdom : Summable (fun m : ℕ ↦ C * (borelMethod.coeff m * y ^ m)) :=
      (borelMethod.summable_on hy.le (borelMethod_radius ▸ ENNReal.ofReal_lt_top)).mul_left C
    refine (hsum y hy hyR).tsum_le_tsum (fun m ↦ ?_) hdom
    rw [norm_example2Op_expTestFun_zero]
    calc
      α m * borelMethod.coeff m * y ^ m
        = α m * (borelMethod.coeff m * y ^ m) := by ring
      _ ≤ C * (borelMethod.coeff m * y ^ m) :=
          mul_le_mul_of_nonneg_right (hC m)
            (mul_nonneg (borelMethod.coeff_nonneg m) (pow_nonneg hy.le m))
  rw [borelMethod_eval, ← Real.exp_neg]
  calc
    Real.exp (-y) * ∑' m : ℕ, ‖example2Op α hα m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m
      ≤ Real.exp (-y) * (C * Real.exp y) :=
          mul_le_mul_of_nonneg_left (by simpa only [borelMethod_eval] using htsum_le)
            (Real.exp_pos _).le
    _ = C := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Classical failure at `φ_0`: whenever `α` does not tend to `1`, `example2Op α hα m φ_0`
does not converge uniformly to `φ_0`. -/
theorem example2Op_not_tendsto_zero {α : ℕ → ℝ} (hα : ∀ m : ℕ, 0 ≤ α m)
    (hnot : ¬ Tendsto α atTop (𝓝 1)) :
    ¬ Tendsto (fun m : ℕ ↦ ‖example2Op α hα m (expTestFun 0) - expTestFunB 0‖) atTop (𝓝 0) := by
  intro hlim
  apply hnot
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hnorm : ‖example2Op α hα m (expTestFun 0) - expTestFunB 0‖ = |α m - 1| := by
    have hsub : example2Op α hα m (expTestFun 0) - expTestFunB 0 = (α m - 1) • (1 : BConv) := by
      rw [example2Op_expTestFun_zero, expTestFunB_zero, sub_smul, one_smul]
    rw [hsub, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  have hNm := hN m hm
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hnorm] at hNm

/-- Borel failure at `φ_0`: whenever `α` is not Borel convergent to `1`, `example2Op α hα m φ_0`
is not Borel convergent to `φ_0`. -/
theorem example2Op_not_borel_zero {α : ℕ → ℝ} (hα : ∀ m : ℕ, 0 ≤ α m)
    (hnot : ¬ borelMethod.IsConvergentTo α 1) :
    ¬ ((∀ y : ℝ, 0 < y →
          Summable (fun m : ℕ ↦ (borelMethod.coeff m * y ^ m) • example2Op α hα m (expTestFun 0))) ∧
        Tendsto (fun y : ℝ ↦ Real.exp (-y) *
          ‖∑' m : ℕ, (y ^ m / (Nat.factorial m : ℝ)) •
            (example2Op α hα m (expTestFun 0) - expTestFunB 0)‖) atTop (𝓝 0)) := by
  rintro ⟨hsum, hlim⟩
  apply hnot
  rw [borelMethod_isConvergentTo_iff]
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · have hsum_b := hsum y hy
    have heval : ∀ m : ℕ,
        ((borelMethod.coeff m * y ^ m) • example2Op α hα m (expTestFun 0)).1 halfLineZero =
          α m / (Nat.factorial m : ℝ) * y ^ m := by
      intro m
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        example2Op_expTestFun_zero, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, bConv_one_apply, mul_one, borelMethod_coeff, div_eq_mul_inv]
      ring
    have hmap := ((bConvEvalCLM halfLineZero).hasSum hsum_b.hasSum).summable
    exact hmap.congr fun m ↦ by simpa only [bConvEvalCLM_apply] using heval m
  · have hlim_eval : Tendsto (fun y : ℝ ↦ Real.exp (-y) *
        ∑' m : ℕ, α m / (Nat.factorial m : ℝ) * y ^ m - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hterm : Summable (fun m : ℕ ↦
          ((y ^ m / (Nat.factorial m : ℝ)) •
            (example2Op α hα m (expTestFun 0) - expTestFunB 0))) := by
        have hs1 := ((hsum y hy).congr fun m ↦ by
          rw [borelMethod_coeff, inv_mul_eq_div])
        have hs2 : Summable (fun m : ℕ ↦ (y ^ m / (Nat.factorial m : ℝ)) • expTestFunB 0) :=
          (borelMethod.summable_smul_of_norm_le hy.le (borelMethod_radius ▸ ENNReal.ofReal_lt_top)
            (f := fun _ ↦ expTestFunB 0) (fun _ ↦ le_rfl)).congr fun m ↦ by
              rw [borelMethod_coeff, inv_mul_eq_div]
        simpa only [smul_sub] using hs1.sub hs2
      have heval_pt :
          Real.exp (-y) * ∑' m : ℕ, α m / (Nat.factorial m : ℝ) * y ^ m - 1 =
            Real.exp (-y) * (∑' m : ℕ, (y ^ m / (Nat.factorial m : ℝ)) •
              (example2Op α hα m (expTestFun 0) - expTestFunB 0)).1 halfLineZero := by
        rw [bConv_tsum_apply hterm halfLineZero]
        have hsum_α : Summable (fun m : ℕ ↦ α m / (Nat.factorial m : ℝ) * y ^ m) := by
          have hmap := ((bConvEvalCLM halfLineZero).hasSum (hsum y hy).hasSum).summable
          refine hmap.congr fun m ↦ ?_
          rw [bConvEvalCLM_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            example2Op_expTestFun_zero, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul, bConv_one_apply, mul_one, borelMethod_coeff, div_eq_mul_inv]
          ring
        have hsum_1 : Summable (fun m : ℕ ↦ y ^ m / (Nat.factorial m : ℝ)) :=
          Real.summable_pow_div_factorial y
        have hdiff : (∑' m : ℕ, (y ^ m / (Nat.factorial m : ℝ)) * (α m - 1)) =
            (∑' m : ℕ, α m / (Nat.factorial m : ℝ) * y ^ m) - Real.exp y := by
          have h1 : (fun m : ℕ ↦ (y ^ m / (Nat.factorial m : ℝ)) * (α m - 1)) =
              fun m : ℕ ↦ α m / (Nat.factorial m : ℝ) * y ^ m - y ^ m / (Nat.factorial m : ℝ) := by
            ext m; ring
          rw [h1, hsum_α.tsum_sub hsum_1, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        have hpt : ∀ m : ℕ,
            ((y ^ m / (Nat.factorial m : ℝ)) •
              (example2Op α hα m (expTestFun 0) - expTestFunB 0)).1 halfLineZero =
              (y ^ m / (Nat.factorial m : ℝ)) * (α m - 1) := by
          intro m
          rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply,
            example2Op_expTestFun_zero, expTestFunB_zero, Submodule.coe_smul, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, bConv_one_apply, mul_one]
        simp_rw [hpt]
        rw [hdiff, mul_sub, mul_comm (Real.exp (-y)) (Real.exp y), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero]
      rw [heval_pt, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (bConv_abs_apply_le_norm _ halfLineZero) (Real.exp_pos _).le
    simpa only [sub_add_cancel, zero_add] using hlim_eval.add (tendsto_const_nhds (x := (1 : ℝ)))

private lemma tendsto_abel_example2_testFun (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m)
    (habel : abelMethod.IsConvergentTo α 1) (ν : ℕ) (hν : ν ≤ 2) :
    Tendsto (fun y : ℝ ↦
        ‖(1 - y) • ∑' m : ℕ, y ^ m • (example2Op α hα m (expTestFun ν) - expTestFunB ν)‖)
      (𝓝[<] 1) (𝓝 0) := by
  let e : ℕ → ℝ := fun m ↦ ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖
  have he_lim : Tendsto e atTop (𝓝 0) := by
    simpa only [e, show ∀ m : ℕ, m.succPNat = ⟨m + 1, Nat.succ_pos m⟩ from fun _ ↦ rfl] using
      tendsto_norm_szaszOp_expTestFun_sub ν hν
  have he_nonneg : ∀ m : ℕ, 0 ≤ e m := fun _ ↦ norm_nonneg _
  have he_le_two : ∀ m : ℕ, e m ≤ 2 := fun m ↦ by
    dsimp [e]
    calc
      ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖
        ≤ ‖szaszOp m.succPNat (expTestFun ν)‖ + ‖expTestFun ν‖ := norm_sub_le _ _
      _ ≤ ‖expTestFun ν‖ + ‖expTestFun ν‖ := add_le_add (szaszOp_norm_apply_le _ _) le_rfl
      _ = 2 := by rw [norm_expTestFun]; norm_num
  have hα_abel := (abelMethod_isConvergentTo_iff α 1).1 habel
  have hfirst_lim : Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, α m * e m * y ^ m)
      (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 he_lim) (ε / 4) (by linarith)
    have heN : ∀ m : ℕ, N ≤ m → e m ≤ ε / 4 := fun m hm ↦ by
      have hNm := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (he_nonneg m)] at hNm
      exact hNm.le
    let S : ℝ := ∑ m ∈ Finset.range N, α m * e m
    have hfin_lim : Tendsto (fun y : ℝ ↦ (1 - y) * S) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ (1 - y) * S) (𝓝[<] 1) (𝓝 ((1 - 1) * S)) :=
        (((tendsto_const_nhds.sub tendsto_id).mul_const S).mono_left nhdsWithin_le_nhds)
      simpa only [sub_self, zero_mul] using h1
    have hfin_ev : ∀ᶠ y : ℝ in 𝓝[<] 1, (1 - y) * S < ε / 2 :=
      hfin_lim.eventually (gt_mem_nhds (by linarith))
    have hα_ev : ∀ᶠ y : ℝ in 𝓝[<] 1, (1 - y) * ∑' m : ℕ, α m * y ^ m < 2 :=
      hα_abel.2.eventually (gt_mem_nhds one_lt_two)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hfin_ev, hα_ev] with y ⟨hy0, hy1⟩ hfin hαy
    have hsum_α := hα_abel.1 y hy0 hy1
    have hsum_ae : Summable (fun m : ℕ ↦ α m * e m * y ^ m) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (mul_nonneg (hα m) (he_nonneg m)) (pow_nonneg hy0.le m))
        (fun m ↦ ?_) (hsum_α.mul_left 2)
      calc
        α m * e m * y ^ m
          = e m * (α m * y ^ m) := by ring
        _ ≤ 2 * (α m * y ^ m) := mul_le_mul_of_nonneg_right (he_le_two m)
            (mul_nonneg (hα m) (pow_nonneg hy0.le m))
    have hsplit := hsum_ae.sum_add_tsum_nat_add N
    have hhead_le : (∑ m ∈ Finset.range N, α m * e m * y ^ m) ≤ S := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      exact mul_le_of_le_one_right (mul_nonneg (hα m) (he_nonneg m)) (pow_le_one₀ hy0.le hy1.le)
    have htail_le : (∑' j : ℕ, α (j + N) * e (j + N) * y ^ (j + N)) ≤
        (ε / 4) * ∑' m : ℕ, α m * y ^ m := by
      have hsum_shift : Summable (fun j : ℕ ↦ α (j + N) * e (j + N) * y ^ (j + N)) :=
        (summable_nat_add_iff N).2 hsum_ae
      have hsum_α_shift : Summable (fun j : ℕ ↦ (ε / 4) * (α (j + N) * y ^ (j + N))) :=
        ((summable_nat_add_iff N).2 hsum_α).mul_left (ε / 4)
      have h1 : (∑' j : ℕ, α (j + N) * e (j + N) * y ^ (j + N)) ≤
          (ε / 4) * ∑' j : ℕ, α (j + N) * y ^ (j + N) := by
        rw [← tsum_mul_left]
        refine hsum_shift.tsum_le_tsum (fun j ↦ ?_) hsum_α_shift
        calc
          α (j + N) * e (j + N) * y ^ (j + N)
            = e (j + N) * (α (j + N) * y ^ (j + N)) := by ring
          _ ≤ (ε / 4) * (α (j + N) * y ^ (j + N)) :=
              mul_le_mul_of_nonneg_right (heN (j + N) (Nat.le_add_left N j))
                (mul_nonneg (hα (j + N)) (pow_nonneg hy0.le (j + N)))
      have h2 : (∑' j : ℕ, α (j + N) * y ^ (j + N)) ≤ ∑' m : ℕ, α m * y ^ m := by
        have hsp := hsum_α.sum_add_tsum_nat_add N
        linarith [Finset.sum_nonneg (s := Finset.range N)
          fun m _ ↦ mul_nonneg (hα m) (pow_nonneg hy0.le m)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have htot_lt : (1 - y) * ∑' m : ℕ, α m * e m * y ^ m < ε := by
      have hts : (∑' m : ℕ, α m * e m * y ^ m) ≤ S + (ε / 4) * ∑' m : ℕ, α m * y ^ m :=
        hsplit.symm.trans_le (add_le_add hhead_le htail_le)
      have hmul : (1 - y) * ∑' m : ℕ, α m * e m * y ^ m ≤
          (1 - y) * S + (ε / 4) * ((1 - y) * ∑' m : ℕ, α m * y ^ m) := by
        calc
          (1 - y) * ∑' m : ℕ, α m * e m * y ^ m
            ≤ (1 - y) * (S + (ε / 4) * ∑' m : ℕ, α m * y ^ m) :=
                mul_le_mul_of_nonneg_left hts (sub_pos.2 hy1).le
          _ = (1 - y) * S + (ε / 4) * ((1 - y) * ∑' m : ℕ, α m * y ^ m) := by ring
      nlinarith
    have hnn : 0 ≤ (1 - y) * ∑' m : ℕ, α m * e m * y ^ m :=
      mul_nonneg (sub_pos.2 hy1).le (tsum_nonneg fun m ↦
        mul_nonneg (mul_nonneg (hα m) (he_nonneg m)) (pow_nonneg hy0.le m))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact htot_lt
  have hdiff_abel : Tendsto (fun y : ℝ ↦ |(1 - y) * ∑' m : ℕ, (α m - 1) * y ^ m|)
      (𝓝[<] 1) (𝓝 0) := by
    have hsub : abelMethod.IsConvergentTo (fun m ↦ α m - 1) 0 := by
      simpa only [sub_self] using
        abelMethod.isConvergentTo_sub habel (abelMethod.isConvergentTo_const 1)
    have h1 := ((abelMethod_isConvergentTo_iff (fun m ↦ α m - 1) 0).1 hsub).2
    simpa only [abs_zero] using h1.abs
  have hupper : Tendsto (fun y : ℝ ↦
      (1 - y) * ∑' m : ℕ, α m * e m * y ^ m + |(1 - y) * ∑' m : ℕ, (α m - 1) * y ^ m|)
      (𝓝[<] 1) (𝓝 (0 + 0)) := hfirst_lim.add hdiff_abel
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
    have hsum_α := hα_abel.1 y hy0 hy1
    have hsum_1 : Summable (fun m : ℕ ↦ y ^ m) := summable_geometric_of_lt_one hy0.le hy1
    have hsum_ae : Summable (fun m : ℕ ↦ α m * e m * y ^ m) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (mul_nonneg (hα m) (he_nonneg m)) (pow_nonneg hy0.le m))
        (fun m ↦ ?_) (hsum_α.mul_left 2)
      calc
        α m * e m * y ^ m = e m * (α m * y ^ m) := by ring
        _ ≤ 2 * (α m * y ^ m) := mul_le_mul_of_nonneg_right (he_le_two m)
            (mul_nonneg (hα m) (pow_nonneg hy0.le m))
    have hsum_diff : Summable (fun m : ℕ ↦ (α m - 1) * y ^ m) := by
      simpa only [sub_mul, one_mul] using hsum_α.sub hsum_1
    have hsum_op : Summable (fun m : ℕ ↦
        y ^ m • (example2Op α hα m (expTestFun ν) - expTestFunB ν)) := by
      refine Summable.of_norm_bounded ((hsum_α.add hsum_1).mul_left 1) fun m ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0.le m)]
      have hdiff_le : ‖example2Op α hα m (expTestFun ν) - expTestFunB ν‖ ≤ α m + 1 := by
        have h1 : ‖example2Op α hα m (expTestFun ν)‖ ≤ α m := by
          rw [example2Op_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα m),
            norm_cConvToBConv]
          calc
            α m * ‖szaszOp m.succPNat (expTestFun ν)‖
              ≤ α m * ‖expTestFun ν‖ := mul_le_mul_of_nonneg_left
                  (szaszOp_norm_apply_le _ _) (hα m)
            _ = α m := by rw [norm_expTestFun, mul_one]
        calc
          ‖example2Op α hα m (expTestFun ν) - expTestFunB ν‖
            ≤ ‖example2Op α hα m (expTestFun ν)‖ + ‖expTestFunB ν‖ := norm_sub_le _ _
          _ ≤ α m + 1 := by rw [norm_expTestFunB]; exact add_le_add h1 le_rfl
      calc
        y ^ m * ‖example2Op α hα m (expTestFun ν) - expTestFunB ν‖
          ≤ y ^ m * (α m + 1) := mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hy0.le m)
        _ = 1 * (α m * y ^ m + y ^ m) := by ring
    rw [bConv_norm_le_iff]
    intro ξ
    have hterm_pt : ∀ m : ℕ,
        (y ^ m • (example2Op α hα m (expTestFun ν) - expTestFunB ν)).1 ξ =
          (y ^ m * (α m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ))) +
          ((α m - 1) * y ^ m) * (expTestFun ν).1 ξ := by
      intro m
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply,
        example2Op_apply, expTestFunB_apply, ← expTestFun_apply]
      ring
    have hs_first : Summable (fun m : ℕ ↦
        y ^ m * (α m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ))) := by
      refine Summable.of_norm_bounded hsum_ae fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0.le m), abs_mul,
        abs_of_nonneg (hα m)]
      have hsz : |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ| ≤ e m :=
        cConv_abs_apply_le_norm (szaszOp m.succPNat (expTestFun ν) - expTestFun ν) ξ
      calc
        y ^ m * (α m * |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ|)
          ≤ y ^ m * (α m * e m) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsz (hα m)) (pow_nonneg hy0.le m)
        _ = α m * e m * y ^ m := by ring
    have hs_second : Summable (fun m : ℕ ↦ ((α m - 1) * y ^ m) * (expTestFun ν).1 ξ) :=
      hsum_diff.mul_right _
    have heval :
        ((1 - y) • ∑' m : ℕ, y ^ m • (example2Op α hα m (expTestFun ν) - expTestFunB ν)).1 ξ =
          (1 - y) * ∑' m : ℕ,
              y ^ m * (α m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)) +
          ((1 - y) * ∑' m : ℕ, (α m - 1) * y ^ m) * (expTestFun ν).1 ξ := by
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bConv_tsum_apply hsum_op ξ]
      simp_rw [hterm_pt]
      rw [hs_first.tsum_add hs_second, tsum_mul_right, mul_add]
      ring
    have hfirst_abs :
        |(1 - y) * ∑' m : ℕ,
            y ^ m * (α m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ))| ≤
          (1 - y) * ∑' m : ℕ, α m * e m * y ^ m := by
      rw [abs_mul, abs_of_nonneg (sub_pos.2 hy1).le]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.2 hy1).le
      refine (norm_tsum_le_tsum_norm hs_first.norm).trans ?_
      refine hs_first.norm.tsum_le_tsum (fun m ↦ ?_) hsum_ae
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0.le m), abs_mul,
        abs_of_nonneg (hα m)]
      have hsz : |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ| ≤ e m :=
        cConv_abs_apply_le_norm (szaszOp m.succPNat (expTestFun ν) - expTestFun ν) ξ
      calc
        y ^ m * (α m * |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ|)
          ≤ y ^ m * (α m * e m) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsz (hα m)) (pow_nonneg hy0.le m)
        _ = α m * e m * y ^ m := by ring
    have hsecond_abs :
        |((1 - y) * ∑' m : ℕ, (α m - 1) * y ^ m) * (expTestFun ν).1 ξ| ≤
          |(1 - y) * ∑' m : ℕ, (α m - 1) * y ^ m| := by
      rw [abs_mul, abs_of_pos (expTestFun_pos ν ξ)]
      have hle1 : (expTestFun ν).1 ξ ≤ 1 := by
        simpa only [cConv_one_apply] using (cConv_le_iff.mp (expTestFun_le_one ν)) ξ
      exact mul_le_of_le_one_right (abs_nonneg _) hle1
    rw [heval]
    exact (abs_add_le _ _).trans (add_le_add hfirst_abs hsecond_abs)

private lemma integralPowerSeriesOp_eq_of_eq (K : IntegralSummabilityMethod)
    (P : PowerSeriesMethod) (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ}
    (hM : UniformPowerSeriesBound P R M) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (heq : s₁ = s₂) :
    integralPowerSeriesOp K P hR R hM s₁ hs₁ = integralPowerSeriesOp K P hR R hM s₂ hs₂ := by
  ext φ ξ
  rw [integralPowerSeriesOp_apply, integralPowerSeriesOp_apply, heq]

/-- Complete Abel–Borel Korovkin conclusion of **Example 2** (`main.tex:782-911`): for any
nonnegative sequence `α` satisfying Eq. (4.1) (`UniformPowerSeriesBound`) and Abel-convergent to
`1`, `(ℱ_{B, R}^s φ)` converges uniformly to `φ` on `[0, ∞)` as `s → ∞` for every
`φ ∈ C_*[0, ∞)`. -/
theorem tendsto_example2_abelBorel (α : ℕ → ℝ) (hα : ∀ m : ℕ, 0 ≤ α m) {M : ℝ}
    (hM : UniformPowerSeriesBound borelMethod (example2Op α hα) M)
    (habel : abelMethod.IsConvergentTo α 1) (φ : CConv) :
    Tendsto (fun s : ℝ ↦
        ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius (example2Op α hα)
            hM (max 0 s) (le_max_left 0 s) φ -
          cConvToBConv φ‖)
      atTop (𝓝 0) := by
  refine tendsto_integral_powerSeries_korovkin abelIntegralMethod borelMethod borelMethod_radius
    (example2Op α hα) hM (fun ν hν ↦ ?_) φ
  have htest_y := tendsto_abel_example2_testFun α hα habel ν hν
  have hy_lim : Tendsto (fun s : ℝ ↦ s / (s + 1)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have heq : (fun s : ℝ ↦ s / (s + 1)) =ᶠ[atTop] fun s : ℝ ↦ 1 - (s + 1)⁻¹ :=
        eventually_atTop.2 ⟨1, fun s hs ↦ by field_simp [(by linarith : s + 1 ≠ 0)]; ring⟩
      refine Tendsto.congr' heq.symm ?_
      have hinv : Tendsto (fun s : ℝ ↦ (s + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact div_lt_one (by linarith) |>.mpr (by linarith)
  refine (htest_y.comp hy_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs0 : 0 ≤ s := hs.le
  rw [integralPowerSeriesOp_eq_of_eq abelIntegralMethod borelMethod borelMethod_radius
    (example2Op α hα) hM (le_max_left 0 s) hs0 (max_eq_right hs0)]
  have hy0 : 0 ≤ s / (s + 1) := by positivity
  have hy1 : s / (s + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hsum_α := ((abelMethod_isConvergentTo_iff α 1).1 habel).1 (s / (s + 1)) (by positivity) hy1
  have hsum_1 : Summable (fun m : ℕ ↦ (s / (s + 1)) ^ m) := summable_geometric_of_lt_one hy0 hy1
  have hsum_sub : Summable (fun m : ℕ ↦
      (s / (s + 1)) ^ m • (example2Op α hα m (expTestFun ν) - expTestFunB ν)) := by
    refine Summable.of_norm_bounded ((hsum_α.add hsum_1).mul_left 1) fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0 m)]
    have hdiff_le : ‖example2Op α hα m (expTestFun ν) - expTestFunB ν‖ ≤ α m + 1 := by
      have h1 : ‖example2Op α hα m (expTestFun ν)‖ ≤ α m := by
        rw [example2Op_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα m),
          norm_cConvToBConv]
        calc
          α m * ‖szaszOp m.succPNat (expTestFun ν)‖
            ≤ α m * ‖expTestFun ν‖ := mul_le_mul_of_nonneg_left
                (szaszOp_norm_apply_le _ _) (hα m)
          _ = α m := by rw [norm_expTestFun, mul_one]
      calc
        ‖example2Op α hα m (expTestFun ν) - expTestFunB ν‖
          ≤ ‖example2Op α hα m (expTestFun ν)‖ + ‖expTestFunB ν‖ := norm_sub_le _ _
        _ ≤ α m + 1 := by rw [norm_expTestFunB]; exact add_le_add h1 le_rfl
    calc
      (s / (s + 1)) ^ m * ‖example2Op α hα m (expTestFun ν) - expTestFunB ν‖
        ≤ (s / (s + 1)) ^ m * (α m + 1) := mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hy0 m)
      _ = 1 * (α m * (s / (s + 1)) ^ m + (s / (s + 1)) ^ m) := by ring
  have hsum_op : Summable (fun m : ℕ ↦ (s / (s + 1)) ^ m • example2Op α hα m (expTestFun ν)) := by
    have hdom : Summable (fun m : ℕ ↦ α m * (s / (s + 1)) ^ m) := hsum_α
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0 m), example2Op_eq_smul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα m), norm_cConvToBConv]
    calc
      (s / (s + 1)) ^ m * (α m * ‖szaszOp m.succPNat (expTestFun ν)‖)
        ≤ (s / (s + 1)) ^ m * (α m * ‖expTestFun ν‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (szaszOp_norm_apply_le _ _) (hα m)) (pow_nonneg hy0 m)
      _ = α m * (s / (s + 1)) ^ m := by rw [norm_expTestFun, mul_one, mul_comm]
  have hpt : integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        (example2Op α hα) hM s hs0 (expTestFun ν) - expTestFunB ν =
      (1 - s / (s + 1)) •
        ∑' m : ℕ, (s / (s + 1)) ^ m • (example2Op α hα m (expTestFun ν) - expTestFunB ν) := by
    ext ξ
    have hs1_inv : 1 - s / (s + 1) = (s + 1)⁻¹ := by
      field_simp [(by linarith : s + 1 ≠ 0)]
      ring
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply,
      integralPowerSeriesOp_abel_borel_apply (example2Op α hα) hM hs,
      Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bConv_tsum_apply hsum_sub ξ,
      hs1_inv]
    have hs_eval1 : Summable (fun m : ℕ ↦
        (s / (s + 1)) ^ m * (example2Op α hα m (expTestFun ν)).1 ξ) :=
      (((bConvEvalCLM ξ).hasSum hsum_op.hasSum).summable).congr fun _ ↦ by
        rw [bConvEvalCLM_apply]; rfl
    have hs_eval2 : Summable (fun m : ℕ ↦ (s / (s + 1)) ^ m * (expTestFunB ν).1 ξ) :=
      hsum_1.mul_right _
    have hsplit : (∑' m : ℕ, (s / (s + 1)) ^ m *
          ((example2Op α hα m (expTestFun ν)).1 ξ - (expTestFunB ν).1 ξ)) =
        (∑' m : ℕ, (s / (s + 1)) ^ m * (example2Op α hα m (expTestFun ν)).1 ξ) -
          (s + 1) * (expTestFunB ν).1 ξ := by
      have hterm : (fun m : ℕ ↦ (s / (s + 1)) ^ m *
            ((example2Op α hα m (expTestFun ν)).1 ξ - (expTestFunB ν).1 ξ)) =
          fun m : ℕ ↦ (s / (s + 1)) ^ m * (example2Op α hα m (expTestFun ν)).1 ξ -
            (s / (s + 1)) ^ m * (expTestFunB ν).1 ξ := by
        ext m; ring
      rw [hterm, hs_eval1.tsum_sub hs_eval2, tsum_mul_right, tsum_geometric_of_lt_one hy0 hy1]
      congr 1
      have hgeom : (1 - s / (s + 1))⁻¹ = s + 1 := by
        field_simp [(by linarith : s + 1 ≠ 0)]
        ring
      rw [hgeom]
    have hterm_b : ∀ m : ℕ, ((s / (s + 1)) ^ m •
          (example2Op α hα m (expTestFun ν) - expTestFunB ν)).1 ξ =
        (s / (s + 1)) ^ m * ((example2Op α hα m (expTestFun ν)).1 ξ - (expTestFunB ν).1 ξ) :=
      fun _ ↦ rfl
    simp_rw [hterm_b]
    rw [hsplit, mul_sub]
    congr 1
    field_simp [(by linarith : s + 1 ≠ 0)]
  change ‖(1 - s / (s + 1)) • ∑' m : ℕ, (s / (s + 1)) ^ m •
      (example2Op α hα m (expTestFun ν) - expTestFunB ν)‖ =
    ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        (example2Op α hα) hM s hs0 (expTestFun ν) - expTestFunB ν‖
  rw [hpt]

end Papers.arxiv_2510_12568

end


