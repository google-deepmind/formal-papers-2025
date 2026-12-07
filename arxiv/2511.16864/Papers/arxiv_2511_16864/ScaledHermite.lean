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
public import Papers.arxiv_2511_16864.GaussianMoments

/-!
# Scaled Hermite Orthonormal Basis and Parseval Identity in $L^2(\mathbb{R})$

This module completes Section 2.3 (Scaled Hermite Functions, Eqs. (14)–(16)) of Barnes and Dytso,
*Functional uniqueness and stability of Gaussian priors in optimal $L^1$ estimation*
(`arXiv:2511.16864v2`), establishing orthonormality, $L^2(\mathbb{R})$ packaging, Parseval's
identity, the $L^2(\mathbb{R})$ Hilbert-basis expansion for `{scaledHermite a n}`, and the
square-integrability criterion for bounded prior densities, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_16864.integral_scaledHermite_mul_scaledHermite`,
  `Papers.arxiv_2511_16864.integral_scaledHermite_mul_scaledHermite_of_ne`,
  `Papers.arxiv_2511_16864.integral_scaledHermite_sq`:
  pointwise $L^2(\mathbb{R})$ orthonormality and unit normalization of `scaledHermite a n`
  (Eq. (16)).
* `Papers.arxiv_2511_16864.memLp_scaledHermite`,
  `Papers.arxiv_2511_16864.scaledHermiteLp`,
  `Papers.arxiv_2511_16864.coeFn_scaledHermiteLp`,
  `Papers.arxiv_2511_16864.inner_scaledHermiteLp`,
  `Papers.arxiv_2511_16864.orthonormal_scaledHermiteLp`,
  `Papers.arxiv_2511_16864.norm_scaledHermiteLp`:
  $L^2(\mathbb{R})$ packaging and orthonormal system structure of `{scaledHermiteLp a n}`.
* `Papers.arxiv_2511_16864.integrable_mul_scaledHermite`,
  `Papers.arxiv_2511_16864.integral_mul_scaledHermite_eq_inner_hermiteFunctionLp`,
  `Papers.arxiv_2511_16864.summable_sq_integral_mul_scaledHermite`,
  `Papers.arxiv_2511_16864.tsum_sq_integral_mul_scaledHermite`,
  `Papers.arxiv_2511_16864.hasSum_scaledHermiteLp_expansion`,
  `Papers.arxiv_2511_16864.integral_sub_scaledHermite_zero_sq_eq_tsum`:
  Parseval's identity, completeness in $L^2(\mathbb{R})$, and the zeroth-mode tail identity.
* `Papers.arxiv_2511_16864.memLp_two_of_isPriorDensity_le`:
  every bounded prior density belongs to $L^2(\mathbb{R})$.

## Source correspondence

* Section 2.3 (Scaled Hermite Functions, Eqs. (14)–(16), lines 335–349):
  `integral_scaledHermite_mul_scaledHermite`, `orthonormal_scaledHermiteLp`,
  `tsum_sq_integral_mul_scaledHermite`, `hasSum_scaledHermiteLp_expansion`,
  `integral_sub_scaledHermite_zero_sq_eq_tsum`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_16864

/-! ### 1. Pointwise Orthonormality and $L^2(\mathbb{R})$ Packaging -/

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [sq, neg_one_pow_mul_self]

/-- Pointwise $L^2(\mathbb{R})$ orthonormality of the scaled Hermite functions (Eq. (16)):
for `a ∈ (0, 1)`, `∫ x, scaledHermite a k x * scaledHermite a n x = if k = n then 1 else 0`. -/
theorem integral_scaledHermite_mul_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (k n : ℕ) :
    (∫ x : ℝ, scaledHermite a k x * scaledHermite a n x) = if k = n then 1 else 0 := by
  have hstd_pos : 0 < hermiteStd a := hermiteStd_pos ha0 ha1
  have hsqrt_sq : Real.sqrt (hermiteStd a) * Real.sqrt (hermiteStd a) = hermiteStd a :=
    Real.mul_self_sqrt hstd_pos.le
  have hpt : ∀ x : ℝ, scaledHermite a k x * scaledHermite a n x =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n / hermiteStd a) *
        (TauCeti.hermiteFunction k (x / hermiteStd a) *
          TauCeti.hermiteFunction n (x / hermiteStd a)) := by
    intro x
    rw [scaledHermite_eq_hermiteFunction ha0 ha1 k x,
      scaledHermite_eq_hermiteFunction ha0 ha1 n x]
    calc
      ((-1 : ℝ) ^ k / Real.sqrt (hermiteStd a) *
          TauCeti.hermiteFunction k (x / hermiteStd a)) *
        ((-1 : ℝ) ^ n / Real.sqrt (hermiteStd a) *
          TauCeti.hermiteFunction n (x / hermiteStd a))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n /
            (Real.sqrt (hermiteStd a) * Real.sqrt (hermiteStd a))) *
          (TauCeti.hermiteFunction k (x / hermiteStd a) *
            TauCeti.hermiteFunction n (x / hermiteStd a)) := by ring
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n / hermiteStd a) *
          (TauCeti.hermiteFunction k (x / hermiteStd a) *
            TauCeti.hermiteFunction n (x / hermiteStd a)) := by rw [hsqrt_sq]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hcov :
      (∫ x : ℝ, TauCeti.hermiteFunction k (x / hermiteStd a) *
          TauCeti.hermiteFunction n (x / hermiteStd a)) =
        hermiteStd a *
          ∫ u : ℝ, TauCeti.hermiteFunction k u * TauCeti.hermiteFunction n u := by
    rw [Measure.integral_comp_div
      (fun u : ℝ ↦ TauCeti.hermiteFunction k u * TauCeti.hermiteFunction n u) (hermiteStd a),
      smul_eq_mul, abs_of_pos hstd_pos]
  rw [hcov, TauCeti.integral_hermiteFunction_mul_hermiteFunction k n]
  split_ifs with hkn
  · subst hkn
    rw [mul_one, div_mul_cancel₀ _ hstd_pos.ne', neg_one_pow_mul_self]
  · rw [mul_zero, mul_zero]

/-- Orthogonality of distinct scaled Hermite functions `k ≠ n` for `a ∈ (0, 1)`. -/
theorem integral_scaledHermite_mul_scaledHermite_of_ne {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {k n : ℕ} (hkn : k ≠ n) :
    (∫ x : ℝ, scaledHermite a k x * scaledHermite a n x) = 0 := by
  rw [integral_scaledHermite_mul_scaledHermite ha0 ha1 k n,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]

/-- Unit $L^2(\mathbb{R})$ normalization `∫ x, (scaledHermite a n x)^2 = 1` for `a ∈ (0, 1)`. -/
theorem integral_scaledHermite_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (∫ x : ℝ, (scaledHermite a n x) ^ 2) = 1 := by
  simp_rw [sq]
  rw [integral_scaledHermite_mul_scaledHermite ha0 ha1 n n,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- For `a ∈ (0, 1)`, `scaledHermite a n` lies in `L²(ℝ)`. -/
theorem memLp_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    MemLp (scaledHermite a n) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_scaledHermite ha0 ha1 n).aestronglyMeasurable]
  have hfun : (fun x : ℝ ↦ (scaledHermite a n x) ^ 2) =
      fun x : ℝ ↦ (1 / hermiteStd a) * (TauCeti.hermiteFunction n (x / hermiteStd a)) ^ 2 := by
    ext x
    rw [scaledHermite_eq_hermiteFunction ha0 ha1 n x, mul_pow, div_pow,
      Real.sq_sqrt (hermiteStd_pos ha0 ha1).le, neg_one_pow_sq, one_div]
  rw [hfun]
  exact ((TauCeti.memLp_two_hermiteFunction n).integrable_sq.comp_div
    (hermiteStd_ne_zero ha0 ha1)).const_mul _

/-- The `n`-th scaled Hermite function packaged as an element of `Lp ℝ 2 (volume : Measure ℝ)`
for `a ∈ (0, 1)` (and `0` outside the valid range). -/
noncomputable def scaledHermiteLp (a : ℝ) (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  if h : 0 < a ∧ a < 1 then (memLp_scaledHermite h.1 h.2 n).toLp (scaledHermite a n) else 0

/-- Function-level unfolding of `scaledHermiteLp`. -/
theorem scaledHermiteLp_def (a : ℝ) (n : ℕ) :
    scaledHermiteLp a n =
      if h : 0 < a ∧ a < 1 then (memLp_scaledHermite h.1 h.2 n).toLp (scaledHermite a n)
      else 0 := by
  rfl

/-- Almost-everywhere representative of `scaledHermiteLp a n` for `a ∈ (0, 1)`. -/
theorem coeFn_scaledHermiteLp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    ⇑(scaledHermiteLp a n) =ᵐ[volume] scaledHermite a n := by
  rw [scaledHermiteLp_def, dite_eq_left_of_eq_true (eq_true ⟨ha0, ha1⟩)]
  exact MemLp.coeFn_toLp (memLp_scaledHermite ha0 ha1 n)

/-- Inner product of `scaledHermiteLp a k` and `scaledHermiteLp a n` in `Lp ℝ 2 volume`. -/
theorem inner_scaledHermiteLp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k n : ℕ) :
    inner ℝ (scaledHermiteLp a k) (scaledHermiteLp a n) = if k = n then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr :
      (∫ x : ℝ, inner ℝ ((scaledHermiteLp a k) x) ((scaledHermiteLp a n) x)) =
        ∫ x : ℝ, scaledHermite a k x * scaledHermite a n x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_scaledHermiteLp ha0 ha1 k, coeFn_scaledHermiteLp ha0 ha1 n] with
      x hk hn
    rw [hk, hn, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [hcongr, integral_scaledHermite_mul_scaledHermite ha0 ha1 k n]

/-- For `a ∈ (0, 1)`, `{scaledHermiteLp a n}_{n : ℕ}` is an orthonormal family in `L²(ℝ)`. -/
theorem orthonormal_scaledHermiteLp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Orthonormal ℝ (scaledHermiteLp a) :=
  orthonormal_iff_ite.mpr (inner_scaledHermiteLp ha0 ha1)

/-- Each `scaledHermiteLp a n` has unit `L²(ℝ)` norm for `a ∈ (0, 1)`. -/
@[simp, grind =]
theorem norm_scaledHermiteLp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    ‖scaledHermiteLp a n‖ = 1 :=
  (orthonormal_scaledHermiteLp ha0 ha1).norm_eq_one n

/-! ### 2. Parseval Identity, Completeness, and Bounded Prior Membership -/

/-- For `a ∈ (0, 1)` and `f ∈ L²(ℝ)`, `x ↦ f x * scaledHermite a n x` is integrable on `ℝ`. -/
theorem integrable_mul_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    Integrable (fun x : ℝ ↦ f x * scaledHermite a n x) volume :=
  hf.integrable_mul (memLp_scaledHermite ha0 ha1 n)

/-- Dilation by `hermiteStd a` preserves `L²(ℝ)` membership for `a ∈ (0, 1)`. -/
theorem memLp_rescale_hermiteStd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun u : ℝ ↦ Real.sqrt (hermiteStd a) * f (hermiteStd a * u)) 2 volume := by
  have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ hermiteStd a * u) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (hermiteStd_ne_zero ha0 ha1)
  have haes : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.sqrt (hermiteStd a) * f (hermiteStd a * u)) volume :=
    aestronglyMeasurable_const.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  rw [memLp_two_iff_integrable_sq haes]
  have hsq : (fun u : ℝ ↦ (Real.sqrt (hermiteStd a) * f (hermiteStd a * u)) ^ 2) =
      fun u : ℝ ↦ hermiteStd a * (f (hermiteStd a * u)) ^ 2 := by
    ext u
    rw [mul_pow, Real.sq_sqrt (hermiteStd_pos ha0 ha1).le]
  rw [hsq]
  exact (hf.integrable_sq.comp_mul_left' (hermiteStd_ne_zero ha0 ha1)).const_mul _

/-- Correspondence between the `n`-th scaled Hermite coefficient of `f ∈ L²(ℝ)` and the
`L²(ℝ)` inner product against `TauCeti.hermiteFunctionLp ℝ n`. -/
theorem integral_mul_scaledHermite_eq_inner_hermiteFunctionLp
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {f : ℝ → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    (∫ x : ℝ, f x * scaledHermite a n x) =
      (-1 : ℝ) ^ n *
        inner ℝ (TauCeti.hermiteFunctionLp ℝ n)
          ((memLp_rescale_hermiteStd ha0 ha1 hf).toLp
            (fun u : ℝ ↦ Real.sqrt (hermiteStd a) * f (hermiteStd a * u))) := by
  have hstd_pos : 0 < hermiteStd a := hermiteStd_pos ha0 ha1
  have hsqrt_sq : Real.sqrt (hermiteStd a) * Real.sqrt (hermiteStd a) = hermiteStd a :=
    Real.mul_self_sqrt hstd_pos.le
  have hcov :
      (∫ x : ℝ, f x * scaledHermite a n x) =
        hermiteStd a * ∫ u : ℝ, f (hermiteStd a * u) * scaledHermite a n (hermiteStd a * u) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ f x * scaledHermite a n x) (hermiteStd a)
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hstd_pos)] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hstd_pos.ne', one_mul]
  have hint_eq :
      (∫ u : ℝ, f (hermiteStd a * u) * scaledHermite a n (hermiteStd a * u)) =
        ((-1 : ℝ) ^ n / hermiteStd a) *
          ∫ u : ℝ, (Real.sqrt (hermiteStd a) * f (hermiteStd a * u)) *
            TauCeti.hermiteFunction n u := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [scaledHermite_eq_hermiteFunction ha0 ha1 n (hermiteStd a * u),
      mul_div_cancel_left₀ u hstd_pos.ne']
    have hne : Real.sqrt (hermiteStd a) ≠ 0 := (Real.sqrt_pos.mpr hstd_pos).ne'
    symm
    calc
      ((-1 : ℝ) ^ n / hermiteStd a) *
          (Real.sqrt (hermiteStd a) * f (hermiteStd a * u) * TauCeti.hermiteFunction n u)
        = f (hermiteStd a * u) *
            ((-1 : ℝ) ^ n * Real.sqrt (hermiteStd a) / hermiteStd a *
              TauCeti.hermiteFunction n u) := by ring
      _ = f (hermiteStd a * u) *
            ((-1 : ℝ) ^ n * Real.sqrt (hermiteStd a) /
              (Real.sqrt (hermiteStd a) * Real.sqrt (hermiteStd a)) *
              TauCeti.hermiteFunction n u) := by rw [hsqrt_sq]
      _ = f (hermiteStd a * u) *
            ((-1 : ℝ) ^ n / Real.sqrt (hermiteStd a) * TauCeti.hermiteFunction n u) := by
          congr 2
          field_simp [hne]
  have hinner :
      inner ℝ (TauCeti.hermiteFunctionLp ℝ n)
        ((memLp_rescale_hermiteStd ha0 ha1 hf).toLp
          (fun u : ℝ ↦ Real.sqrt (hermiteStd a) * f (hermiteStd a * u))) =
        ∫ u : ℝ, (Real.sqrt (hermiteStd a) * f (hermiteStd a * u)) *
          TauCeti.hermiteFunction n u := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real n,
      (memLp_rescale_hermiteStd ha0 ha1 hf).coeFn_toLp] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [hcov, hint_eq, hinner, ← mul_assoc, mul_div_cancel₀ _ hstd_pos.ne']

/-- Square-summability of the scaled Hermite coefficients of `f ∈ L²(ℝ)`. -/
theorem summable_sq_integral_mul_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Summable (fun n : ℕ ↦ (∫ x : ℝ, f x * scaledHermite a n x) ^ 2) := by
  let gLp := (memLp_rescale_hermiteStd ha0 ha1 hf).toLp
    (fun u : ℝ ↦ Real.sqrt (hermiteStd a) * f (hermiteStd a * u))
  have hfun : (fun n : ℕ ↦ (∫ x : ℝ, f x * scaledHermite a n x) ^ 2) =
      fun n : ℕ ↦ ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ n) gLp‖ ^ 2 := by
    ext n
    rw [integral_mul_scaledHermite_eq_inner_hermiteFunctionLp ha0 ha1 hf n, mul_pow,
      neg_one_pow_sq, one_mul, Real.norm_eq_abs, sq_abs]
  rw [hfun]
  exact TauCeti.summable_norm_sq_inner_hermiteFunctionLp gLp

private lemma norm_toLp_sq_eq_integral_sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Parseval's identity for the scaled Hermite basis on `L²(ℝ)`: for `a ∈ (0, 1)` and
`f ∈ L²(ℝ)`, `∑' n, (∫ x, f x * scaledHermite a n x)^2 = ∫ x, (f x)^2`. -/
theorem tsum_sq_integral_mul_scaledHermite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∑' n : ℕ, (∫ x : ℝ, f x * scaledHermite a n x) ^ 2) = ∫ x : ℝ, (f x) ^ 2 := by
  have hstd_pos : 0 < hermiteStd a := hermiteStd_pos ha0 ha1
  let hg := memLp_rescale_hermiteStd ha0 ha1 hf
  let gLp := hg.toLp (fun u : ℝ ↦ Real.sqrt (hermiteStd a) * f (hermiteStd a * u))
  have hfun : (fun n : ℕ ↦ (∫ x : ℝ, f x * scaledHermite a n x) ^ 2) =
      fun n : ℕ ↦ ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ n) gLp‖ ^ 2 := by
    ext n
    rw [integral_mul_scaledHermite_eq_inner_hermiteFunctionLp ha0 ha1 hf n, mul_pow,
      neg_one_pow_sq, one_mul, Real.norm_eq_abs, sq_abs]
  rw [hfun, TauCeti.tsum_norm_sq_inner_hermiteFunctionLp gLp, norm_toLp_sq_eq_integral_sq hg]
  have hsq : (fun u : ℝ ↦ (Real.sqrt (hermiteStd a) * f (hermiteStd a * u)) ^ 2) =
      fun u : ℝ ↦ hermiteStd a * (f (hermiteStd a * u)) ^ 2 := by
    ext u
    rw [mul_pow, Real.sq_sqrt hstd_pos.le]
  rw [hsq, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ ↦ (f x) ^ 2) (hermiteStd a),
    smul_eq_mul, abs_of_pos (inv_pos.mpr hstd_pos), ← mul_assoc, mul_inv_cancel₀ hstd_pos.ne',
    one_mul]

private lemma inner_scaledHermiteLp_left {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (n : ℕ) :
    inner ℝ (scaledHermiteLp a n) f = ∫ x : ℝ, f x * scaledHermite a n x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledHermiteLp ha0 ha1 n] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]

private lemma norm_lp_sq_eq_integral_sq (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma norm_sub_finset_sum_scaledHermiteLp_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (s : Finset ℕ) :
    ‖f - ∑ n ∈ s, inner ℝ (scaledHermiteLp a n) f • scaledHermiteLp a n‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ n ∈ s, (inner ℝ (scaledHermiteLp a n) f) ^ 2 := by
  let S : Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ n ∈ s, inner ℝ (scaledHermiteLp a n) f • scaledHermiteLp a n
  change ‖f - S‖ ^ 2 = ‖f‖ ^ 2 - ∑ n ∈ s, (inner ℝ (scaledHermiteLp a n) f) ^ 2
  have hSf : inner ℝ S f = ∑ n ∈ s, (inner ℝ (scaledHermiteLp a n) f) ^ 2 := by
    dsimp [S]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [real_inner_smul_left, sq]
  have hSS : inner ℝ S S = ∑ n ∈ s, (inner ℝ (scaledHermiteLp a n) f) ^ 2 := by
    have hleft : inner ℝ S S =
        ∑ n ∈ s, inner ℝ (scaledHermiteLp a n) f * inner ℝ (scaledHermiteLp a n) S := by
      dsimp [S]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [real_inner_smul_left]
    rw [hleft]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnS : inner ℝ (scaledHermiteLp a n) S = inner ℝ (scaledHermiteLp a n) f := by
      dsimp [S]
      rw [inner_sum]
      have hterm :
          (∑ m ∈ s, inner ℝ (scaledHermiteLp a n)
              (inner ℝ (scaledHermiteLp a m) f • scaledHermiteLp a m)) =
            ∑ m ∈ s, if m = n then inner ℝ (scaledHermiteLp a m) f else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [real_inner_smul_right, inner_scaledHermiteLp ha0 ha1 n m]
        by_cases hmn : m = n
        · subst hmn
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hmn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), mul_zero]
      rw [hterm, Finset.sum_ite_eq' s n (fun m ↦ inner ℝ (scaledHermiteLp a m) f),
        ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    rw [hnS, sq]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm S f, hSf, hSS]
  ring

/-- Completeness of `{scaledHermiteLp a n}_{n : ℕ}` in `L²(ℝ)`: every `f ∈ L²(ℝ)` is the
unconditional `L²(ℝ)` sum of its scaled Hermite expansion. -/
theorem hasSum_scaledHermiteLp_expansion {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ ↦ inner ℝ (scaledHermiteLp a n) f • scaledHermiteLp a n) f := by
  have hf_mem : MemLp (⇑f) 2 volume := Lp.memLp f
  have hsum : HasSum (fun n : ℕ ↦ (inner ℝ (scaledHermiteLp a n) f) ^ 2) (‖f‖ ^ 2) := by
    simp_rw [inner_scaledHermiteLp_left ha0 ha1 f]
    rw [norm_lp_sq_eq_integral_sq f, ← tsum_sq_integral_mul_scaledHermite ha0 ha1 hf_mem]
    exact (summable_sq_integral_mul_scaledHermite ha0 ha1 hf_mem).hasSum
  have hnorm_sq : Tendsto
      (fun s : Finset ℕ ↦
        ‖f - ∑ n ∈ s, inner ℝ (scaledHermiteLp a n) f • scaledHermiteLp a n‖ ^ 2)
      (SummationFilter.unconditional ℕ).filter (𝓝 0) := by
    simp_rw [norm_sub_finset_sum_scaledHermiteLp_sq ha0 ha1 f]
    rw [← sub_self (‖f‖ ^ 2)]
    exact tendsto_const_nhds.sub hsum
  have hnorm : Tendsto
      (fun s : Finset ℕ ↦
        ‖(∑ n ∈ s, inner ℝ (scaledHermiteLp a n) f • scaledHermiteLp a n) - f‖)
      (SummationFilter.unconditional ℕ).filter (𝓝 0) := by
    have hsqrt := hnorm_sq.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun s ↦ ?_
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Parseval tail identity for the zeroth scaled Hermite projection:
`∫ x, (f x - c_0 H_0 x)^2 = ∑' n, c_{n+1}^2` for `f ∈ L²(ℝ)` and `a ∈ (0, 1)`. -/
theorem integral_sub_scaledHermite_zero_sq_eq_tsum {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∫ x : ℝ, (f x - (∫ u : ℝ, f u * scaledHermite a 0 u) * scaledHermite a 0 x) ^ 2) =
      ∑' n : ℕ, (∫ x : ℝ, f x * scaledHermite a (n + 1) x) ^ 2 := by
  let c₀ : ℝ := ∫ u : ℝ, f u * scaledHermite a 0 u
  have hint_sq : Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := hf.integrable_sq
  have hint_cross : Integrable (fun x : ℝ ↦ 2 * c₀ * (f x * scaledHermite a 0 x)) volume :=
    (integrable_mul_scaledHermite ha0 ha1 hf 0).const_mul (2 * c₀)
  have hint_sub :
      Integrable (fun x : ℝ ↦ (f x) ^ 2 - 2 * c₀ * (f x * scaledHermite a 0 x)) volume :=
    hint_sq.sub hint_cross
  have hint_h0 : Integrable (fun x : ℝ ↦ c₀ ^ 2 * (scaledHermite a 0 x) ^ 2) volume :=
    (memLp_scaledHermite ha0 ha1 0).integrable_sq.const_mul (c₀ ^ 2)
  have hfun : (fun x : ℝ ↦ (f x - c₀ * scaledHermite a 0 x) ^ 2) =
      fun x : ℝ ↦
        (f x) ^ 2 - 2 * c₀ * (f x * scaledHermite a 0 x) + c₀ ^ 2 * (scaledHermite a 0 x) ^ 2 := by
    ext x
    ring
  have hlhs : (∫ x : ℝ, (f x - c₀ * scaledHermite a 0 x) ^ 2) =
      (∫ x : ℝ, (f x) ^ 2) - c₀ ^ 2 := by
    rw [hfun, integral_add hint_sub hint_h0, integral_sub hint_sq hint_cross,
      integral_const_mul, integral_const_mul, integral_scaledHermite_sq ha0 ha1 0]
    dsimp only [c₀]
    ring
  have hparseval := tsum_sq_integral_mul_scaledHermite ha0 ha1 hf
  have hsplit := (summable_sq_integral_mul_scaledHermite ha0 ha1 hf).tsum_eq_zero_add
  rw [hlhs, ← hparseval, hsplit]
  dsimp only [c₀]
  ring

/-- Every bounded prior probability density belongs to `L²(ℝ)`. -/
theorem memLp_two_of_isPriorDensity_le {f : ℝ → ℝ} [IsPriorDensity f] {M : ℝ}
    (hfM : ∀ x : ℝ, f x ≤ M) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq IsPriorDensity.measurable.aestronglyMeasurable]
  refine (IsPriorDensity.integrable (f := f)).const_mul M |>.mono'
    (IsPriorDensity.measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hfM x) (IsPriorDensity.nonneg x)

end Papers.arxiv_2511_16864
