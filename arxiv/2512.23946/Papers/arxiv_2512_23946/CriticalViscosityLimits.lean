module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.CriticalViscosity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Monotonicity and Asymptotic Limits of $\mu_c(k, \Xi)$

Strict antitonicity of $k \mapsto \mu_c(k, \Xi)$ on $(0, \infty)$, high-wavenumber decay
$\lim_{k \to +\infty} \mu_c(k, \Xi) = 0$, long-wave limit
$\lim_{k \to 0^+} \mu_c(k, \Xi) = \mu_c(\Xi)$, and the supremum identity
$\sup_{k > 0} \mu_c(k, \Xi) = \mu_c(\Xi)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_23946.strictAntiOn_muCritK`: strict decrease of $\mu_c(k, \Xi)$ on
  $(0, \infty)$.
* `Papers.arxiv_2512_23946.tendsto_muCritK_atTop`: $\lim_{k \to +\infty} \mu_c(k, \Xi) = 0$.
* `Papers.arxiv_2512_23946.tendsto_muCritK_nhdsGT`:
  $\lim_{k \to 0^+} \mu_c(k, \Xi) = \mu_c(\Xi)$.
* `Papers.arxiv_2512_23946.sSup_muCritK_eq_muCrit`:
  $\sup_{k > 0} \mu_c(k, \Xi) = \mu_c(\Xi)$.

## Source correspondence

- Proposition 2.1(2) (`Navier-revision.tex`, `arXiv:2512.23946v2`,
  `\label{PropMuC}`, lines 254–257, Eq. `\eqref{Mu_Climit}`): `strictAntiOn_muCritK`,
  `tendsto_muCritK_atTop`, `tendsto_muCritK_nhdsGT`, `sSup_muCritK_eq_muCrit`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open MeasureTheory Set Filter
open scoped Topology Interval

private lemma sinh_gt_of_pos_lim {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  have hmono : StrictMonoOn (fun s ↦ Real.sinh s - s) (Icc 0 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t) (Real.continuous_sinh.sub continuous_id).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx
        have hd := (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
        rw [show (fun s ↦ Real.sinh s - s) = Real.sinh - id from rfl, hd.deriv]
        linarith [Real.one_lt_cosh.mpr hx.1.ne']
  simpa using hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht

private lemma energy_pos_of_ne_zero (k : ℝ) {u : H2ZeroSlab} (hu : u ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1,
      ((u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2) := by
  have hsq : Integrable (fun t ↦ ((u.deriv2Lp : ℝ → ℝ) t) ^ 2) slabMeasure1D := by
    simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp u.deriv2Lp).integrable_norm_rpow (by norm_num) (by norm_num)
  have h1 : IntervalIntegrable (fun t ↦ ((u.deriv2Lp : ℝ → ℝ) t) ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hsq
  have h2 : IntervalIntegrable (fun x ↦ 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2)
      volume (-1) 1 :=
    (((u.continuousOn_deriv.pow 2).intervalIntegrable_of_Icc (by norm_num)).const_mul
      (2 * k ^ 2)).add
      (((u.continuousOn_val.pow 2).intervalIntegrable_of_Icc (by norm_num)).const_mul (k ^ 4))
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hd2_pos : 0 < ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x) ^ 2 := by
    refine lt_of_le_of_ne hnn fun h0 ↦ (H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hu) ?_
    rw [intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at h0
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq).mp h0.symm
    exact Lp.ext (by
      filter_upwards [hae, Lp.coeFn_zero ℝ 2 slabMeasure1D] with x hx hz
      rw [hz, Pi.zero_apply]; exact sq_eq_zero_iff.mp hx)
  have hrem : 0 ≤ ∫ x in (-1 : ℝ)..1, (2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  have hsplit : (∫ x in (-1 : ℝ)..1,
      ((u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2)) =
      (∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x) ^ 2) +
        ∫ x in (-1 : ℝ)..1, (2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2) := by
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- Strict antitonicity of $k \mapsto \mu_c(k, \Xi)$ on $(0, \infty)$ when
$\xi_- > 0 \lor \xi_+ > 0$. -/
theorem strictAntiOn_muCritK {Ξ : ℝ × ℝ} (hΞ : 0 < Ξ.1 ∨ 0 < Ξ.2) :
    StrictAntiOn (fun k ↦ muCritK k Ξ) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rcases exists_extremal_muCritK hk₂ Ξ with ⟨u₂, hu₂_ne, hu₂_eq⟩
  have hmu₁_pos : 0 < muCritK k₁ Ξ := muCritK_pos hk₁ hΞ
  have hmu₂_pos : 0 < muCritK k₂ Ξ := muCritK_pos hk₂ hΞ
  have he₂_pos := energy_pos_of_ne_zero k₂ hu₂_ne
  have he₁_pos := energy_pos_of_ne_zero k₁ hu₂_ne
  have hnum_pos : 0 < Ξ.1 * (u₂.deriv (-1)) ^ 2 + Ξ.2 * (u₂.deriv 1) ^ 2 := by
    rw [hu₂_eq]; exact mul_pos hmu₂_pos he₂_pos
  have hd_int_pos : 0 < ∫ x in (-1 : ℝ)..1, u₂.deriv x ^ 2 := by
    have hcont := u₂.continuousOn_deriv.pow 2
    by_cases h1 : u₂.deriv 1 = 0
    · have hm1 : u₂.deriv (-1) ≠ 0 := fun hm1 ↦ by rw [h1, hm1] at hnum_pos; simp at hnum_pos
      exact intervalIntegral.integral_pos (by norm_num) hcont (fun _ _ ↦ sq_nonneg _)
        ⟨-1, by norm_num, sq_pos_of_ne_zero hm1⟩
    · exact intervalIntegral.integral_pos (by norm_num) hcont (fun _ _ ↦ sq_nonneg _)
        ⟨1, by norm_num, sq_pos_of_ne_zero h1⟩
  have he_lt : (∫ x in (-1 : ℝ)..1,
      ((u₂.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k₁ ^ 2 * u₂.deriv x ^ 2 + k₁ ^ 4 * u₂.val x ^ 2)) <
      ∫ x in (-1 : ℝ)..1,
        ((u₂.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k₂ ^ 2 * u₂.deriv x ^ 2 + k₂ ^ 4 * u₂.val x ^ 2) := by
    have hsq : Integrable (fun t ↦ ((u₂.deriv2Lp : ℝ → ℝ) t) ^ 2) slabMeasure1D := by
      simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using
        (Lp.memLp u₂.deriv2Lp).integrable_norm_rpow (by norm_num) (by norm_num)
    have h1 : IntervalIntegrable (fun t ↦ ((u₂.deriv2Lp : ℝ → ℝ) t) ^ 2) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hsq
    have h2 : IntervalIntegrable (fun x ↦ u₂.deriv x ^ 2) volume (-1) 1 :=
      (u₂.continuousOn_deriv.pow 2).intervalIntegrable_of_Icc (by norm_num)
    have h3 : IntervalIntegrable (fun x ↦ u₂.val x ^ 2) volume (-1) 1 :=
      (u₂.continuousOn_val.pow 2).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
      intervalIntegral.integral_add h1 (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _),
      intervalIntegral.integral_add h1 (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hk_sq : k₁ ^ 2 < k₂ ^ 2 := by nlinarith [hk₁.out, hk₂.out]
    have hk_4 : k₁ ^ 4 ≤ k₂ ^ 4 := by nlinarith [sq_nonneg k₁, sq_nonneg k₂]
    have hv_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, u₂.val x ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    nlinarith
  have hle₁ := boundary_quadratic_le_muCritK_mul_energy hk₁
    (hΞ.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)) u₂
  nlinarith

/-- High-wavenumber limit $\lim_{k \to +\infty} \mu_c(k, \Xi) = 0$. -/
theorem tendsto_muCritK_atTop (Ξ : ℝ × ℝ) :
    Filter.Tendsto (fun k ↦ muCritK k Ξ) Filter.atTop (nhds 0) := by
  let C := (5 * |Ξ.2 + Ξ.1| + |Ξ.2 - Ξ.1|) / 4
  refine squeeze_zero_norm' (a := fun k ↦ C / k) ?_
    (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk1
  rw [Real.norm_eq_abs, muCritK_def]
  have hk : 0 < k := by linarith
  have hs : 2 * k ≤ Real.sinh (2 * k) := (sinh_gt_of_pos_lim (by linarith)).le
  have hc_pos : 0 < Real.cosh (2 * k) := Real.cosh_pos (2 * k)
  have hc_ge_1 : 1 ≤ Real.cosh (2 * k) := Real.one_le_cosh (2 * k)
  have hs_pos : 0 < Real.sinh (2 * k) := by linarith
  have hc_le_2s : Real.cosh (2 * k) ≤ 2 * Real.sinh (2 * k) := by
    have := Real.cosh_sq_sub_sinh_sq (2 * k); nlinarith
  have hsqrt_le : Real.sqrt ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 *
      (Ξ.2 + Ξ.1) ^ 2 + Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) *
      (Ξ.2 - Ξ.1) ^ 2) ≤
      (1 + 2 * k) * Real.cosh (2 * k) * |Ξ.2 + Ξ.1| + Real.sinh (2 * k) ^ 2 * |Ξ.2 - Ξ.1| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have habs : |Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)| ≤
        (1 + 2 * k) * Real.cosh (2 * k) := by
      rw [abs_le]; have := (Real.sinh_lt_cosh (2 * k)).le; constructor <;> nlinarith
    have h1 : (Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 ≤
        ((1 + 2 * k) * Real.cosh (2 * k) * |Ξ.2 + Ξ.1|) ^ 2 := by
      calc _ = (|Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)| * |Ξ.2 + Ξ.1|) ^ 2 := by
            rw [mul_pow, sq_abs, sq_abs]
        _ ≤ _ := by gcongr
    have h2 : Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) *
        (Ξ.2 - Ξ.1) ^ 2 ≤ (Real.sinh (2 * k) ^ 2 * |Ξ.2 - Ξ.1|) ^ 2 := by
      have : Real.sinh (2 * k) ^ 2 - 4 * k ^ 2 ≤ Real.sinh (2 * k) ^ 2 := by
        linarith [sq_nonneg (2 * k)]
      calc _ ≤ Real.sinh (2 * k) ^ 2 * Real.sinh (2 * k) ^ 2 * (Ξ.2 - Ξ.1) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, sq_abs]; ring
    rw [add_sq]; nlinarith [show 0 ≤ (1 + 2 * k) * Real.cosh (2 * k) * |Ξ.2 + Ξ.1| by positivity,
      show 0 ≤ Real.sinh (2 * k) ^ 2 * |Ξ.2 - Ξ.1| by positivity]
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * k * Real.sinh (2 * k) ^ 2),
    div_le_div_iff₀ (by positivity : 0 < 4 * k * Real.sinh (2 * k) ^ 2) hk]
  have hsc_pos : 0 < Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k :=
    sub_pos.mpr (hs.trans_lt (lt_mul_of_one_lt_right hs_pos (Real.one_lt_cosh.mpr (by linarith))))
  have habs1 : |(Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1)| ≤
      2 * Real.sinh (2 * k) ^ 2 * |Ξ.2 + Ξ.1| := by
    rw [abs_mul, abs_of_pos hsc_pos]; exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have habs2 : (1 + 2 * k) * Real.cosh (2 * k) * |Ξ.2 + Ξ.1| ≤
      3 * Real.sinh (2 * k) ^ 2 * |Ξ.2 + Ξ.1| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have hnum : |(Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1) +
      Real.sqrt ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
        Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2)| ≤
      (5 * |Ξ.2 + Ξ.1| + |Ξ.2 - Ξ.1|) * Real.sinh (2 * k) ^ 2 := by
    have htri : |(Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1) +
        Real.sqrt ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
          Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2)| ≤
        |(Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1)| +
        ((1 + 2 * k) * Real.cosh (2 * k) * |Ξ.2 + Ξ.1| + Real.sinh (2 * k) ^ 2 * |Ξ.2 - Ξ.1|) :=
      (abs_add_le _ _).trans (add_le_add_right
        ((abs_of_nonneg (Real.sqrt_nonneg _)).le.trans hsqrt_le) _)
    linarith
  calc _ ≤ ((5 * |Ξ.2 + Ξ.1| + |Ξ.2 - Ξ.1|) * Real.sinh (2 * k) ^ 2) * k :=
        mul_le_mul_of_nonneg_right hnum hk.le
    _ = C * (4 * k * Real.sinh (2 * k) ^ 2) := by dsimp [C]; ring

private lemma nonneg_of_deriv_nonneg_on_Icc {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn f (Icc 0 b)) (hd : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0) (hnn : ∀ x ∈ Ioo 0 b, 0 ≤ f' x) : ∀ x ∈ Icc 0 b, 0 ≤ f x := fun x hx ↦
  h0.trans (monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hc
    (fun y hy ↦ by
      rw [interior_Icc] at hy
      exact (hd y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by
      rw [interior_Icc] at hy; rw [(hd y (Ioo_subset_Icc_self hy)).deriv]; exact hnn y hy)
    ⟨le_rfl, hb⟩ hx hx.1)

private lemma hasDerivAt_poly4 (a b c d e x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4)
      (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) x := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  convert ((((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
    (h2.const_mul c)).add (h3.const_mul d)).add (h4.const_mul e) using 1
  · ext t; dsimp
  · ring

private lemma hyp_taylor_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.sinh t - t - t ^ 3 / 6 ∧ Real.sinh t - t - t ^ 3 / 6 ≤ Real.sinh 1 / 24 * t ^ 4 ∧
    0 ≤ Real.cosh t - 1 - t ^ 2 / 2 ∧ Real.cosh t - 1 - t ^ 2 / 2 ≤ Real.sinh 1 / 6 * t ^ 3 := by
  have hlow_step {a b c d e : ℝ} {f f' : ℝ → ℝ} (hc : Continuous f)
      (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0 - a)
      (hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f' x - (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3)) :
      ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x - (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) :=
    nonneg_of_deriv_nonneg_on_Icc zero_le_one (hc.sub (by fun_prop)).continuousOn
      (fun x _ ↦ (hd x).sub (hasDerivAt_poly4 a b c d e x)) (by simpa using h0) hnn
  have hup_step {a b c d e : ℝ} {f f' : ℝ → ℝ} (hc : Continuous f)
      (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ a - f 0)
      (hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) - f' x) :
      ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) - f x :=
    nonneg_of_deriv_nonneg_on_Icc zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4).sub
        hc).continuousOn
      (fun x _ ↦ (hasDerivAt_poly4 a b c d e x).sub (hd x)) (by simpa using h0) hnn
  have h2 := hlow_step (a := 0) (b := 1) (c := 0) (d := 0) (e := 0)
    Real.continuous_sinh Real.hasDerivAt_sinh (by simp) (fun x _ ↦ by linarith [Real.one_le_cosh x])
  have h3 := hlow_step (a := 1) (b := 0) (c := 1 / 2) (d := 0) (e := 0)
    Real.continuous_cosh Real.hasDerivAt_cosh (by simp)
    (fun x hx ↦ by linarith [h2 x (Ioo_subset_Icc_self hx)])
  have hlow := hlow_step (a := 0) (b := 1) (c := 0) (d := 1 / 6) (e := 0)
    Real.continuous_sinh Real.hasDerivAt_sinh (by simp)
    (fun x hx ↦ by linarith [h3 x (Ioo_subset_Icc_self hx)]) t ht
  have hu1 := hup_step (a := 1) (b := Real.sinh 1) (c := 0) (d := 0) (e := 0)
    Real.continuous_cosh Real.hasDerivAt_cosh (by simp)
    (fun x hx ↦ by linarith [Real.sinh_le_sinh.mpr (Ioo_subset_Icc_self hx).2])
  have hu2 := hup_step (a := 0) (b := 1) (c := Real.sinh 1 / 2) (d := 0) (e := 0)
    Real.continuous_sinh Real.hasDerivAt_sinh (by simp)
    (fun x hx ↦ by linarith [hu1 x (Ioo_subset_Icc_self hx)])
  have hu3 := hup_step (a := 1) (b := 0) (c := 1 / 2) (d := Real.sinh 1 / 6) (e := 0)
    Real.continuous_cosh Real.hasDerivAt_cosh (by simp)
    (fun x hx ↦ by linarith [hu2 x (Ioo_subset_Icc_self hx)])
  have hup := hup_step (a := 0) (b := 1) (c := 0) (d := 1 / 6) (e := Real.sinh 1 / 24)
    Real.continuous_sinh Real.hasDerivAt_sinh (by simp)
    (fun x hx ↦ by linarith [hu3 x (Ioo_subset_Icc_self hx)]) t ht
  exact ⟨by linarith, by linarith, by linarith [h3 t ht], by linarith [hu3 t ht]⟩

private lemma tendsto_squeeze_lin {g : ℝ → ℝ} {a b₁ b₂ : ℝ}
    (hlow : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), a + b₁ * t ≤ g t)
    (hup : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), g t ≤ a + b₂ * t) :
    Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hlin (b : ℝ) :
      Filter.Tendsto (fun t : ℝ ↦ a + b * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ a + b * t) (nhds 0) (nhds a) := by
      convert (by fun_prop : Continuous fun t : ℝ ↦ a + b * t).tendsto 0 using 2; ring
    exact h0.mono_left nhdsWithin_le_nhds
  have hIoc := Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlin b₁) (hlin b₂)
    (by filter_upwards [hIoc] with t ht; exact hlow t ht)
    (by filter_upwards [hIoc] with t ht; exact hup t ht)

/-- Small-wavenumber limit $\lim_{k \to 0^+} \mu_c(k, \Xi) = \mu_c(\Xi)$. -/
theorem tendsto_muCritK_nhdsGT (Ξ : ℝ × ℝ) :
    Filter.Tendsto (fun k ↦ muCritK k Ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (muCrit Ξ)) := by
  have h2k : Filter.Tendsto (fun k : ℝ ↦ 2 * k) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    have h0 : Filter.Tendsto (fun k : ℝ ↦ 2 * k) (nhds 0) (nhds 0) := by
      simpa using (tendsto_id (x := nhds (0 : ℝ))).const_mul (2 : ℝ)
    exact ⟨h0.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with k hk; exact mul_pos two_pos hk⟩
  suffices h : Filter.Tendsto (fun t : ℝ ↦
      ((Real.sinh t * Real.cosh t - t) * (Ξ.2 + Ξ.1) +
        Real.sqrt ((Real.sinh t - t * Real.cosh t) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
          Real.sinh t ^ 2 * (Real.sinh t ^ 2 - t ^ 2) * (Ξ.2 - Ξ.1) ^ 2)) /
        (2 * t * Real.sinh t ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (muCrit Ξ)) by
    refine (h.comp h2k).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k _
    simp only [muCritK_def, Function.comp_apply, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; ring
  have h_sh_div : Filter.Tendsto (fun t ↦ Real.sinh t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_squeeze_lin (b₁ := 0) (b₂ := 1 / 6 + Real.sinh 1 / 24)
      (fun t ht ↦ by
        have := (hyp_taylor_bounds ⟨ht.1.le, by linarith [ht.2]⟩).1
        rw [le_div_iff₀ ht.1]; nlinarith [pow_pos ht.1 3])
      (fun t ht ↦ by
        have htb := (hyp_taylor_bounds ⟨ht.1.le, by linarith [ht.2]⟩).2.1
        have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [ht.1, ht.2]
        have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
        have hs1 : 0 ≤ Real.sinh 1 := by positivity
        rw [div_le_iff₀ ht.1]; nlinarith [htb, ht3, ht4, hs1])
  have h_q1 : Filter.Tendsto (fun t ↦ (Real.sinh t * Real.cosh t - t) / t ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) :=
    tendsto_squeeze_lin (b₁ := 0) (b₂ := Real.sinh 1 / 3)
      (fun t ht ↦ by
        have := (hyp_taylor_bounds (t := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
        have hs2 : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := Real.sinh_two_mul t
        rw [le_div_iff₀ (pow_pos ht.1 3)]; linarith)
      (fun t ht ↦ by
        have := (hyp_taylor_bounds (t := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1
        have hs2 : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := Real.sinh_two_mul t
        have : (2 * t) ^ 4 = 16 * t ^ 4 := by ring
        rw [div_le_iff₀ (pow_pos ht.1 3)]; nlinarith)
  have h_q2 : Filter.Tendsto (fun t ↦ (Real.sinh t - t * Real.cosh t) / t ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 3)) :=
    tendsto_squeeze_lin (b₁ := -Real.sinh 1 / 6) (b₂ := Real.sinh 1 / 24)
      (fun t ht ↦ by
        rcases hyp_taylor_bounds ⟨ht.1.le, by linarith [ht.2]⟩ with ⟨h1, _, _, h4⟩
        have hm := mul_le_mul_of_nonneg_left h4 ht.1.le
        rw [le_div_iff₀ (pow_pos ht.1 3)]; linarith)
      (fun t ht ↦ by
        rcases hyp_taylor_bounds ⟨ht.1.le, by linarith [ht.2]⟩ with ⟨_, h2, h3, _⟩
        have hm := mul_le_mul_of_nonneg_left h3 ht.1.le
        rw [div_le_iff₀ (pow_pos ht.1 3)]; linarith)
  have h_q3 : Filter.Tendsto (fun t ↦ (Real.sinh t ^ 2 - t ^ 2) / t ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 3)) := by
    have h_sh_sub : Filter.Tendsto (fun t ↦ (Real.sinh t - t) / t ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 6)) :=
      tendsto_squeeze_lin (b₁ := 0) (b₂ := Real.sinh 1 / 24)
        (fun t ht ↦ by
          have := (hyp_taylor_bounds ⟨ht.1.le, by linarith [ht.2]⟩).1
          rw [le_div_iff₀ (pow_pos ht.1 3)]; linarith)
        (fun t ht ↦ by
          have := (hyp_taylor_bounds ⟨ht.1.le, by linarith [ht.2]⟩).2.1
          rw [div_le_iff₀ (pow_pos ht.1 3)]; linarith)
    have h_sh_add : Filter.Tendsto (fun t ↦ (Real.sinh t + t) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have h1 := h_sh_div.add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1
      exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact div_add_one ht.ne')
    have hmul := h_sh_sub.mul h_sh_add
    rw [show (1 / 6 : ℝ) * 2 = 1 / 3 by norm_num] at hmul
    exact hmul.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _; rw [div_mul_div_comm, ← pow_succ]; ring)
  have hlim := ((h_q1.mul_const (Ξ.2 + Ξ.1)).add
    (((h_q2.pow 2).mul_const ((Ξ.2 + Ξ.1) ^ 2)).add
      (((h_sh_div.pow 2).mul h_q3).mul_const ((Ξ.2 - Ξ.1) ^ 2))).sqrt).div
    ((h_sh_div.pow 2).const_mul 2) (by norm_num)
  have hval : ((2 / 3 : ℝ) * (Ξ.2 + Ξ.1) +
      Real.sqrt ((-1 / 3 : ℝ) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 + 1 ^ 2 * (1 / 3) * (Ξ.2 - Ξ.1) ^ 2)) /
      (2 * 1 ^ 2) = muCrit Ξ := by
    rw [muCrit_def, show (-1 / 3 : ℝ) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 + 1 ^ 2 * (1 / 3) * (Ξ.2 - Ξ.1) ^ 2 =
        (2 / 3 : ℝ) ^ 2 * (Ξ.2 ^ 2 - Ξ.2 * Ξ.1 + Ξ.1 ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht; have ht0 : t ≠ 0 := ht.ne'
  have hrad_nn : 0 ≤ (Real.sinh t - t * Real.cosh t) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
      Real.sinh t ^ 2 * (Real.sinh t ^ 2 - t ^ 2) * (Ξ.2 - Ξ.1) ^ 2 := by
    have : 0 ≤ Real.sinh t ^ 2 - t ^ 2 := by nlinarith [sinh_gt_of_pos_lim ht_pos]
    positivity
  have hnum : ((Real.sinh t * Real.cosh t - t) / t ^ 3) * (Ξ.2 + Ξ.1) +
      Real.sqrt (((Real.sinh t - t * Real.cosh t) / t ^ 3) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
        (Real.sinh t / t) ^ 2 * ((Real.sinh t ^ 2 - t ^ 2) / t ^ 4) * (Ξ.2 - Ξ.1) ^ 2) =
      ((Real.sinh t * Real.cosh t - t) * (Ξ.2 + Ξ.1) +
        Real.sqrt ((Real.sinh t - t * Real.cosh t) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
          Real.sinh t ^ 2 * (Real.sinh t ^ 2 - t ^ 2) * (Ξ.2 - Ξ.1) ^ 2)) / t ^ 3 := by
    have hrad_eq : ((Real.sinh t - t * Real.cosh t) / t ^ 3) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
          (Real.sinh t / t) ^ 2 * ((Real.sinh t ^ 2 - t ^ 2) / t ^ 4) * (Ξ.2 - Ξ.1) ^ 2 =
        ((Real.sinh t - t * Real.cosh t) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
          Real.sinh t ^ 2 * (Real.sinh t ^ 2 - t ^ 2) * (Ξ.2 - Ξ.1) ^ 2) / (t ^ 3) ^ 2 := by
      field_simp [ht0]
    rw [hrad_eq, Real.sqrt_div hrad_nn, Real.sqrt_sq (pow_pos ht_pos 3).le]; ring
  change (((Real.sinh t * Real.cosh t - t) / t ^ 3) * (Ξ.2 + Ξ.1) +
      Real.sqrt (((Real.sinh t - t * Real.cosh t) / t ^ 3) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
        (Real.sinh t / t) ^ 2 * ((Real.sinh t ^ 2 - t ^ 2) / t ^ 4) * (Ξ.2 - Ξ.1) ^ 2)) /
      (2 * (Real.sinh t / t) ^ 2) = _
  rw [hnum]; field_simp [ht0]

/-- Supremum characterization $\sup_{k > 0} \mu_c(k, \Xi) = \mu_c(\Xi)$ for
$\xi_- \ge 0 \lor \xi_+ \ge 0$. -/
theorem sSup_muCritK_eq_muCrit {Ξ : ℝ × ℝ} (hΞ : 0 ≤ Ξ.1 ∨ 0 ≤ Ξ.2) :
    sSup ((fun k ↦ muCritK k Ξ) '' Set.Ioi 0) = muCrit Ξ := by
  by_cases hpos : 0 < Ξ.1 ∨ 0 < Ξ.2
  · have hanti := strictAntiOn_muCritK hpos
    have htend := tendsto_muCritK_nhdsGT Ξ
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨muCritK 1 Ξ, 1, zero_lt_one, rfl⟩ ?_ ?_
    · rintro _ ⟨k₀, hk₀, rfl⟩
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hk₀] with k' hk'; exact (hanti hk'.1 hk₀ hk'.2).le
    · intro w hw
      rcases ((tendsto_order.mp htend).1 w hw |>.and self_mem_nhdsWithin).exists with
        ⟨k₀, hwk₀, hk₀⟩
      exact ⟨muCritK k₀ Ξ, ⟨k₀, hk₀, rfl⟩, hwk₀⟩
  · push Not at hpos
    have hzero_k : ∀ {k : ℝ}, 0 < k → muCritK k Ξ = 0 := fun {k} hk ↦ by
      obtain ⟨u, hu_ne, hu_eq⟩ := exists_extremal_muCritK hk Ξ
      have he_pos := energy_pos_of_ne_zero k hu_ne
      have hle0 : Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (u.deriv (-1)), sq_nonneg (u.deriv 1)]
      have hle : muCritK k Ξ ≤ 0 := by nlinarith
      exact le_antisymm hle (muCritK_nonneg hk hΞ)
    have htend0 : Filter.Tendsto (fun k ↦ muCritK k Ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with k hk; exact (hzero_k hk).symm)
    have hmu0 : muCrit Ξ = 0 := tendsto_nhds_unique (tendsto_muCritK_nhdsGT Ξ) htend0
    have himg : (fun k ↦ muCritK k Ξ) '' Set.Ioi 0 = {0} := by
      ext y; simp only [mem_image, mem_Ioi, mem_singleton_iff]
      exact ⟨fun ⟨k, hk, hy⟩ ↦ hy ▸ hzero_k hk,
        fun hy ↦ ⟨1, zero_lt_one, by rw [hzero_k zero_lt_one, hy]⟩⟩
    rw [himg, csSup_singleton, hmu0]

/-- Strict gap $\mu_c(k, \Xi) < \mu_c(\Xi)$ for every $k > 0$ when $\xi_- > 0 \lor \xi_+ > 0$. -/
theorem muCritK_lt_muCrit {k : ℝ} {Ξ : ℝ × ℝ} (hk : 0 < k) (hΞ : 0 < Ξ.1 ∨ 0 < Ξ.2) :
    muCritK k Ξ < muCrit Ξ := by
  have h1 : muCritK k Ξ < muCritK (k / 2) Ξ :=
    strictAntiOn_muCritK hΞ (half_pos hk) hk (by linarith)
  have h2 : muCritK (k / 2) Ξ ≤ muCrit Ξ := by
    rw [← sSup_muCritK_eq_muCrit (hΞ.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))]
    refine le_csSup ⟨muCrit Ξ, ?_⟩ ⟨k / 2, half_pos hk, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    refine ge_of_tendsto (tendsto_muCritK_nhdsGT Ξ) ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
    exact (strictAntiOn_muCritK hΞ hr'.1 hr hr'.2).le
  exact h1.trans_le h2

end Papers.arxiv_2512_23946
