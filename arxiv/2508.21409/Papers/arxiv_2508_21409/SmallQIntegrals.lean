module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.ParetoRoots

/-!
# Small-$(q - 2)$ Integral Decomposition and Tail Asymptotics

Formalization of the limiting constant $C(\tau)$ (`\ref{e118}`), the decomposition
$\Phi(t) = T_1 - T_2$ (`\ref{e114}`), Taylor approximation of $a(x)$ (`\ref{e115}`), and the
small-$(q - 2)$ asymptotics of the tail integral $T_2$ (`\ref{e117}`, `\ref{e126}`, `\ref{e132}`) in
Section 7 of A. J. E. M. Janssen, *Analysis of quantities determining the critical inverse
temperature in the annealed Potts model with Pareto vertex weights* (`arXiv:2508.21409v3`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Limiting Constant $C(\tau)$ (`\ref{e118}`) -/

/-- Limiting integral $C(\tau) = \int_0^\infty \frac{v (\ln(1 + v))^{-\tau + 3}}{(v + 2)^3}\,dv$
governing the small-$(q - 2)$ asymptotics of $t_c''$ for $4 \le \tau < 5$ (`\ref{e118}`). -/
noncomputable def smallQConst (τ : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3

private lemma integrableOn_smallQConst_tail {τ : ℝ} (hτ : 4 ≤ τ) :
    IntegrableOn (fun v : ℝ ↦ v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul
    ((Real.log 2) ^ (-τ + 3))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with v hv
  have hv1 : 1 < v := mem_Ioi.mp hv; have hv0 : 0 < v := by linarith
  have hlog_pos : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity [Real.rpow_pos_of_pos hlog_pos (-τ + 3)])]
  have hpow_le : (Real.log (1 + v)) ^ (-τ + 3) ≤ (Real.log 2) ^ (-τ + 3) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
  have hden_ge : v ^ 3 ≤ (v + 2) ^ 3 := by gcongr; linarith
  calc
    v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3 ≤ v * (Real.log 2) ^ (-τ + 3) / v ^ 3 := by
      gcongr
    _ = (Real.log 2) ^ (-τ + 3) * v ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hv0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        have hv_ne : v ≠ 0 := hv0.ne'; field_simp

private lemma T2_le_smallQConst_integrand {τ q v : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (hv : 0 < v) :
    v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3) ≤
      v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3 := by
  have hlog0 : 0 < Real.log (v + q - 1) := Real.log_pos (by linarith)
  have hpow0 : 0 ≤ (Real.log (v + q - 1)) ^ (-τ + 3) := (Real.rpow_pos_of_pos hlog0 _).le
  have hpow : (Real.log (v + q - 1)) ^ (-τ + 3) ≤ (Real.log (1 + v)) ^ (-τ + 3) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have hden : (v + 2) ^ 3 ≤ (v + 2 * (q - 1)) ^ 3 := by gcongr; linarith
  calc
    v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)
      ≤ v / (v + 2) ^ 3 * (Real.log (1 + v)) ^ (-τ + 3) := by gcongr
    _ = v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3 := by ring

/-- Integrability of the $C(\tau)$ integrand on $(0, \infty)$ for $4 \le \tau < 5$
(`\ref{e118}`). -/
theorem integrableOn_smallQConst {τ : ℝ} (hτ1 : 4 ≤ τ) (hτ2 : τ < 5) :
    IntegrableOn (fun v : ℝ ↦ v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3) (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨?_, integrableOn_smallQConst_tail hτ1⟩
  have hdom0 : IntegrableOn (fun v : ℝ ↦ (2 ^ (τ - 3) / 8) * v ^ (-τ + 4)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -τ + 4)).const_mul _
  refine hdom0.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with v hv
  have hv0 : 0 < v := hv.1; have hv1 : v ≤ 1 := hv.2
  have hlog_pos : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
  have hlog_ge : v / 2 ≤ Real.log (1 + v) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + v)
    have hpos : 0 < 1 + v := by linarith
    have h2 : v / 2 ≤ 1 - (1 + v)⁻¹ := by
      rw [inv_eq_one_div, one_sub_div hpos.ne', div_le_div_iff₀ (by norm_num) hpos]; nlinarith
    linarith
  have hpow_pos := Real.rpow_pos_of_pos hlog_pos (-τ + 3)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow_le : (Real.log (1 + v)) ^ (-τ + 3) ≤ 2 ^ (τ - 3) * v ^ (-τ + 3) := by
    calc
      (Real.log (1 + v)) ^ (-τ + 3) ≤ (v / 2) ^ (-τ + 3) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hv0) hlog_ge (by linarith)
      _ = v ^ (-τ + 3) * (2 : ℝ)⁻¹ ^ (-τ + 3) := Real.mul_rpow hv0.le (by norm_num)
      _ = 2 ^ (τ - 3) * v ^ (-τ + 3) := by
          rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -(-τ + 3) = τ - 3 by ring, mul_comm]
  have hden_ge : (8 : ℝ) ≤ (v + 2) ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ (v + 2) ^ 3 := by gcongr; linarith
    linarith
  calc
    v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3 ≤ v * (2 ^ (τ - 3) * v ^ (-τ + 3)) / 8 := by
      gcongr
    _ = (2 ^ (τ - 3) / 8) * v ^ (-τ + 4) := by
        rw [show (-τ + 4 : ℝ) = (-τ + 3) + 1 by ring, Real.rpow_add_one hv0.ne']; ring

/-- Positivity $0 < C(\tau)$ for $4 \le \tau < 5$ (`\ref{e118}`). -/
theorem smallQConst_pos {τ : ℝ} (hτ1 : 4 ≤ τ) (hτ2 : τ < 5) : 0 < smallQConst τ := by
  rw [smallQConst, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun v : ℝ ↦ v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3) := by
      intro v hv; have hv0 : 0 < v := mem_Ioi.mp hv
      have hlog : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
      have hpow_pos := Real.rpow_pos_of_pos hlog (-τ + 3)
      exact (by positivity : 0 < v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono (subset_inter hsub Subset.rfl))
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]; filter_upwards with v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hlog : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
    have hpow_pos := Real.rpow_pos_of_pos hlog (-τ + 3)
    dsimp only [Pi.zero_apply]; positivity
  · exact integrableOn_smallQConst hτ1 hτ2

/-! ### Splitting $\Phi(t) = T_1 - T_2$, Taylor Approximation of $a(x)$, and Substitution for $T_2$
(`\ref{e114}`–`\ref{e117}`) -/

/-- Splitting $\Phi(t) = T_1 - T_2$ for $0 < t \le b = \ln(q - 1)$ (`\ref{e114}`). -/
theorem paretoPhi_eq_sub {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q)
    (ht0 : 0 < t) (htb : t ≤ Real.log (q - 1)) :
    paretoPhi τ q t =
      (∫ x in Ioc t (Real.log (q - 1)), x ^ (-τ + 3) * phiIntegrand q x) -
        (∫ x in Ioi (Real.log (q - 1)), x ^ (-τ + 3) * (-phiIntegrand q x)) := by
  have hsplit : Ioi t = Ioc t (Real.log (q - 1)) ∪ Ioi (Real.log (q - 1)) :=
    (Ioc_union_Ioi_eq_Ioi htb).symm
  have hint := integrableOn_paretoPhi hτ hq ht0
  rw [hsplit] at hint
  have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)
  rw [← hsplit] at hunion
  have hneg : ∫ x in Ioi (Real.log (q - 1)), x ^ (-τ + 3) * (-phiIntegrand q x) =
      -(∫ x in Ioi (Real.log (q - 1)), x ^ (-τ + 3) * phiIntegrand q x) := by
    have hcongr : EqOn (fun x ↦ x ^ (-τ + 3) * (-phiIntegrand q x))
        (fun x ↦ -(x ^ (-τ + 3) * phiIntegrand q x)) (Ioi (Real.log (q - 1))) := fun x _ ↦ by
      dsimp only; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_neg]
  rw [paretoPhi_def]; linarith

private lemma exp_cubic_taylor_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3 - (1 / 8) * u| ≤ 2 * u ^ 2 := by
  have hexp_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_le : Real.exp u ≤ 1 + u + u ^ 2 := by
    have hb := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_succ, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hb
    norm_num at hb; rw [abs_le] at hb; nlinarith [sq_nonneg u]
  have hden_ge : (8 : ℝ) ≤ (Real.exp u + 1) ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ (Real.exp u + 1) ^ 3 := by gcongr; linarith
    linarith
  have hden8 : 0 < 8 * (Real.exp u + 1) ^ 3 := by positivity
  have hnum_upper : 8 * (Real.exp u * (Real.exp u - 1)) - u * (Real.exp u + 1) ^ 3 ≤
      128 * u ^ 2 := by
    have h1 : Real.exp u * (Real.exp u - 1) ≤ (1 + u + u ^ 2) * (u + u ^ 2) := by
      have : 0 ≤ Real.exp u - 1 := by linarith
      nlinarith [show 0 ≤ u + u ^ 2 by positivity, show 0 ≤ 1 + u + u ^ 2 by positivity]
    have h2 : (1 + u) ^ 3 ≤ (Real.exp u + 1) ^ 3 := by gcongr; linarith
    nlinarith [show 0 ≤ u ^ 3 by positivity, show 0 ≤ u ^ 4 by positivity]
  have hnum_lower : -(128 * u ^ 2) ≤
      8 * (Real.exp u * (Real.exp u - 1)) - u * (Real.exp u + 1) ^ 3 := by
    have h1 : (1 + u) * u ≤ Real.exp u * (Real.exp u - 1) := by
      nlinarith [show 0 ≤ 1 + u by linarith]
    have h2 : (Real.exp u + 1) ^ 3 ≤ (2 + u + u ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    nlinarith [sq_nonneg u, show 0 ≤ u ^ 3 by positivity, show 0 ≤ u ^ 4 by positivity,
      show 0 ≤ u ^ 5 by positivity, show 0 ≤ u ^ 6 by positivity, show 0 ≤ u ^ 7 by positivity]
  have hdiff : Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3 - (1 / 8) * u =
      (8 * (Real.exp u * (Real.exp u - 1)) - u * (Real.exp u + 1) ^ 3) /
        (8 * (Real.exp u + 1) ^ 3) := by field_simp
  rw [hdiff, abs_div, abs_of_pos hden8, div_le_iff₀ hden8]
  rw [abs_le] at *; constructor <;> nlinarith

/-- Sharp linear Taylor bound $|a(x) - \frac{1}{8}(b - x)| \le 3 b (b - x)$ for $0 \le x \le b$
when $0 < b \le 1$ (`\ref{e115}`). -/
theorem phiIntegrand_linear_bound {q x : ℝ} (hq : 2 < q) (hb1 : Real.log (q - 1) ≤ 1)
    (hx0 : 0 ≤ x) (hxb : x ≤ Real.log (q - 1)) :
    |phiIntegrand q x - (1 / 8) * (Real.log (q - 1) - x)| ≤
      3 * Real.log (q - 1) * (Real.log (q - 1) - x) := by
  set b : ℝ := Real.log (q - 1); set u : ℝ := b - x
  have hb_pos : 0 < b := Real.log_pos (by linarith)
  have hu0 : 0 ≤ u := sub_nonneg.mpr hxb; have hu1 : u ≤ 1 := by linarith
  have heb : Real.exp b = q - 1 := Real.exp_log (by linarith)
  have ha_eq : phiIntegrand q x =
      Real.exp (-b) * (Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3) := by
    rw [phiIntegrand_def, show x = b - u by simp [u], show 2 * (b - u) = (b - u) + (b - u) by ring,
      Real.exp_add, show b - u = b + -u by ring, Real.exp_add, Real.exp_neg u, Real.exp_neg b, heb]
    have heu_pos : 0 < Real.exp u := Real.exp_pos u; have hq1 : 0 < q - 1 := by linarith
    have heu_ne : Real.exp u ≠ 0 := heu_pos.ne'
    have hden2 : Real.exp u + 1 ≠ 0 := by linarith
    have hden_eq :
        (q - 1) * (Real.exp u)⁻¹ + q - 1 = (q - 1) * (Real.exp u + 1) * (Real.exp u)⁻¹ := by
      field_simp; ring
    rw [hden_eq]; field_simp
  have hsplit : phiIntegrand q x - (1 / 8) * u =
      Real.exp (-b) * (Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3 - (1 / 8) * u) -
        (1 / 8) * (1 - Real.exp (-b)) * u := by rw [ha_eq]; ring
  have heb_le1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1_sub_eb : 0 ≤ 1 - Real.exp (-b) := sub_nonneg.mpr heb_le1
  have h1_sub_eb_le : 1 - Real.exp (-b) ≤ b := by have := Real.add_one_le_exp (-b); linarith
  calc
    |phiIntegrand q x - (1 / 8) * u|
      ≤ |Real.exp (-b) * (Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3 - (1 / 8) * u)| +
          |(1 / 8) * (1 - Real.exp (-b)) * u| := by rw [hsplit]; exact abs_sub _ _
    _ = Real.exp (-b) * |Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3 - (1 / 8) * u| +
          (1 / 8) * (1 - Real.exp (-b)) * u := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_nonneg h1_sub_eb, abs_of_nonneg hu0]
    _ ≤ 1 * (2 * u ^ 2) + (1 / 8) * b * u := by gcongr; exact exp_cubic_taylor_bound hu0 hu1
    _ ≤ 3 * b * u := by
        have hub : u ≤ b := by simp [u]; linarith
        nlinarith

/-- Uniform Taylor approximation $|a(x) - \frac{1}{8}(b - x)| \le 3 b^2$ on $[0, b]$
(`\ref{e115}`). -/
theorem phiIntegrand_taylor_bound {q x : ℝ} (hq : 2 < q) (hb1 : Real.log (q - 1) ≤ 1)
    (hx0 : 0 ≤ x) (hxb : x ≤ Real.log (q - 1)) :
    |phiIntegrand q x - (1 / 8) * (Real.log (q - 1) - x)| ≤ 3 * (Real.log (q - 1)) ^ 2 := by
  have hb_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have hub : Real.log (q - 1) - x ≤ Real.log (q - 1) := by linarith
  calc
    |phiIntegrand q x - (1 / 8) * (Real.log (q - 1) - x)|
      ≤ 3 * Real.log (q - 1) * (Real.log (q - 1) - x) := phiIntegrand_linear_bound hq hb1 hx0 hxb
    _ ≤ 3 * Real.log (q - 1) * Real.log (q - 1) := by gcongr
    _ = 3 * (Real.log (q - 1)) ^ 2 := by ring

/-- Substitution $s = e^x$, $v = s - (q - 1)$ for $T_2 = \int_b^\infty x^{-\tau+3}(-a(x))\,dx$
(`\ref{e117}`). -/
theorem paretoPhi_tail_eq {τ q : ℝ} (hq : 2 < q) :
    (∫ x in Ioi (Real.log (q - 1)), x ^ (-τ + 3) * (-phiIntegrand q x)) =
      ∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3) := by
  have hq1 : 0 < q - 1 := by linarith
  have himg1 : Real.exp '' Ioi (Real.log (q - 1)) = Ioi (q - 1) := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [Real.exp_log hq1] using Real.exp_lt_exp.mpr hx,
      fun hs ↦ ⟨Real.log s, Real.log_lt_log hq1 hs, Real.exp_log (lt_trans hq1 hs)⟩⟩
  have hstep1 : (∫ x in Ioi (Real.log (q - 1)), x ^ (-τ + 3) * (-phiIntegrand q x)) =
      ∫ s in Ioi (q - 1), (Real.log s) ^ (-τ + 3) * ((s - (q - 1)) / (s + q - 1) ^ 3) := by
    rw [← himg1, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [smul_eq_mul]; rw [phiIntegrand_def, abs_of_pos (Real.exp_pos x), Real.log_exp]
    have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
    have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hden_ne : Real.exp x + q - 1 ≠ 0 := by have := Real.exp_pos x; linarith
    rw [h2x]; field_simp; ring
  have himg2 : (fun s : ℝ ↦ s - (q - 1)) '' Ioi (q - 1) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi]
    exact ⟨by rintro ⟨s, hs, rfl⟩; linarith, fun hv ↦ ⟨v + (q - 1), by linarith, by ring⟩⟩
  have hderiv2 : ∀ s ∈ Ioi (q - 1),
      HasDerivWithinAt (fun s : ℝ ↦ s - (q - 1)) 1 (Ioi (q - 1)) s :=
    fun s _ ↦ ((hasDerivAt_id s).sub_const (q - 1)).hasDerivWithinAt
  rw [hstep1, ← himg2, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv2 (fun _ _ _ _ h ↦ sub_left_injective h)
    (g := fun v ↦ v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3))]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  dsimp only [smul_eq_mul]; rw [abs_one, one_mul]
  rw [show s - (q - 1) + 2 * (q - 1) = s + q - 1 by ring, show s - (q - 1) + q - 1 = s by ring]
  ring

/-! ### Sandwiching $t_c''$ via $T_1$ and $\tilde{T}_1$ -/

/-- Leading linear-Taylor approximation
$\tilde{T}_1(t) = \frac{1}{8} \int_t^b x^{-\tau+3}(b - x)\,dx$ to $T_1(t)$
(`\ref{e114}`–`\ref{e115}`). -/
noncomputable def tildeT1 (τ q t : ℝ) : ℝ :=
  (1 / 8) * ∫ x in (t : ℝ)..(Real.log (q - 1)), x ^ (-τ + 3) * (Real.log (q - 1) - x)

/-- Unfolding lemma for `tildeT1`. -/
theorem tildeT1_def (τ q t : ℝ) :
    tildeT1 τ q t =
      (1 / 8) * ∫ x in (t : ℝ)..(Real.log (q - 1)), x ^ (-τ + 3) * (Real.log (q - 1) - x) :=
  rfl

private lemma T1_sandwich {τ q t : ℝ} (hq : 2 < q) (hb1 : Real.log (q - 1) ≤ 1)
    (ht0 : 0 < t) (htb : t < Real.log (q - 1)) :
    (1 - 24 * Real.log (q - 1)) * tildeT1 τ q t ≤
      (∫ x in Ioc t (Real.log (q - 1)), x ^ (-τ + 3) * phiIntegrand q x) ∧
    (∫ x in Ioc t (Real.log (q - 1)), x ^ (-τ + 3) * phiIntegrand q x) ≤
      (1 + 24 * Real.log (q - 1)) * tildeT1 τ q t := by
  set b : ℝ := Real.log (q - 1)
  have hint_a : IntegrableOn (fun x : ℝ ↦ x ^ (-τ + 3) * phiIntegrand q x) (Ioc t b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le htb.le]
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le htb.le]; intro x hx; have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    refine ((Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')).mul ?_).continuousWithinAt
    rw [funext (phiIntegrand_def q)]; refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have := Real.exp_pos x; exact pow_ne_zero 3 (by linarith)
  have hint_t : IntegrableOn (fun x : ℝ ↦ x ^ (-τ + 3) * (b - x)) (Ioc t b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le htb.le]
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le htb.le]; intro x hx
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le ht0 hx.1).ne')).mul
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hlow : (1 - 24 * b) * tildeT1 τ q t =
      ∫ x in Ioc t b, ((1 - 24 * b) * (1 / 8)) * (x ^ (-τ + 3) * (b - x)) := by
    dsimp [tildeT1]; rw [intervalIntegral.integral_of_le htb.le, integral_const_mul]; ring
  have hhigh : (1 + 24 * b) * tildeT1 τ q t =
      ∫ x in Ioc t b, ((1 + 24 * b) * (1 / 8)) * (x ^ (-τ + 3) * (b - x)) := by
    dsimp [tildeT1]; rw [intervalIntegral.integral_of_le htb.le, integral_const_mul]; ring
  rw [hlow, hhigh]; refine ⟨?_, ?_⟩
  · refine setIntegral_mono_on (hint_t.const_mul _) hint_a measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans ht0 hx.1
    have hbound := abs_le.mp (phiIntegrand_linear_bound hq hb1 hx0.le hx.2)
    nlinarith [Real.rpow_nonneg hx0.le (-τ + 3)]
  · refine setIntegral_mono_on hint_a (hint_t.const_mul _) measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans ht0 hx.1
    have hbound := abs_le.mp (phiIntegrand_linear_bound hq hb1 hx0.le hx.2)
    nlinarith [Real.rpow_nonneg hx0.le (-τ + 3)]

private lemma paretoTcDoublePrime_sandwich {τ q t_lo t_hi : ℝ}
    (hτ : 4 ≤ τ) (hq : 2 < q) (hb_small : 24 * Real.log (q - 1) < 1)
    (ht_lo_pos : 0 < t_lo) (ht_lo_lt : t_lo < t_hi) (ht_hi_b : t_hi < Real.log (q - 1))
    (hT2_lt : (∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) <
      (1 - 24 * Real.log (q - 1)) * tildeT1 τ q t_lo)
    (hT2_gt : (1 + 24 * Real.log (q - 1)) * tildeT1 τ q t_hi <
      ∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) :
    t_lo < paretoTcDoublePrime τ q ∧ paretoTcDoublePrime τ q < t_hi := by
  have hb1 : Real.log (q - 1) ≤ 1 := by linarith
  have h1 := T1_sandwich (τ := τ) hq hb1 ht_lo_pos (lt_trans ht_lo_lt ht_hi_b)
  have h2 := T1_sandwich (τ := τ) hq hb1 (lt_trans ht_lo_pos ht_lo_lt) ht_hi_b
  have hphi_lo : 0 < paretoPhi τ q t_lo := by
    rw [paretoPhi_eq_sub hτ hq ht_lo_pos (lt_trans ht_lo_lt ht_hi_b).le, paretoPhi_tail_eq hq]
    linarith
  have hphi_hi : paretoPhi τ q t_hi < 0 := by
    rw [paretoPhi_eq_sub hτ hq (lt_trans ht_lo_pos ht_lo_lt) ht_hi_b.le, paretoPhi_tail_eq hq]
    linarith
  exact ⟨(paretoPhi_pos_iff hτ hq ht_lo_pos).mp hphi_lo,
    (paretoPhi_neg_iff hτ hq (lt_trans ht_lo_pos ht_lo_lt)).mp hphi_hi⟩

/-- Right-hand limit $\ln(q - 1) \to 0^+$ as $q \downarrow 2$. -/
theorem tendsto_log_sub_one_nhdsGT_two :
    Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 2) (𝓝 1) := by
      have h := ((tendsto_id : Tendsto id (𝓝 (2 : ℝ)) (𝓝 2)).sub_const (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (2 : ℝ)))
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at h; exact h
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  · filter_upwards [self_mem_nhdsWithin] with q hq; exact Real.log_pos (by linarith [mem_Ioi.mp hq])

/-- Asymptotic sandwich criterion bounding $t_c''$ between $t_{\mathrm{lo}}(q)$ and
$t_{\mathrm{hi}}(q)$ as $q \downarrow 2$ (`\ref{e114}`–`\ref{e117}`). -/
theorem eventually_paretoTcDoublePrime_sandwich {τ A A_lo A_hi : ℝ} {W t_lo t_hi : ℝ → ℝ}
    (hτ : 4 ≤ τ) (hA_lo : A < A_lo) (hA_hi : A_hi < A)
    (hW_pos : ∀ᶠ q in 𝓝[>] (2 : ℝ), 0 < W q)
    (ht_lo_pos : ∀ᶠ q in 𝓝[>] (2 : ℝ), 0 < t_lo q)
    (ht_lo_lt : ∀ᶠ q in 𝓝[>] (2 : ℝ), t_lo q < t_hi q)
    (ht_hi_b : ∀ᶠ q in 𝓝[>] (2 : ℝ), t_hi q < Real.log (q - 1))
    (hlim_lo : Tendsto (fun q : ℝ ↦ (1 - 24 * Real.log (q - 1)) * tildeT1 τ q (t_lo q) / W q)
      (𝓝[>] 2) (𝓝 A_lo))
    (hlim_T2 : Tendsto (fun q : ℝ ↦
      (∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) / W q)
      (𝓝[>] 2) (𝓝 A))
    (hlim_hi : Tendsto (fun q : ℝ ↦ (1 + 24 * Real.log (q - 1)) * tildeT1 τ q (t_hi q) / W q)
      (𝓝[>] 2) (𝓝 A_hi)) :
    ∀ᶠ q in 𝓝[>] (2 : ℝ), t_lo q < paretoTcDoublePrime τ q ∧ paretoTcDoublePrime τ q < t_hi q := by
  have hb0 : Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝 0) :=
    tendsto_log_sub_one_nhdsGT_two.mono_right nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hW_pos, ht_lo_pos, ht_lo_lt, ht_hi_b,
    hlim_lo.eventually (Ioi_mem_nhds (by linarith : (A + A_lo) / 2 < A_lo)),
    hlim_T2.eventually (Ioo_mem_nhds (by linarith : (A_hi + A) / 2 < A)
      (by linarith : A < (A + A_lo) / 2)),
    hlim_hi.eventually (Iio_mem_nhds (by linarith : A_hi < (A_hi + A) / 2)),
    hb0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24))] with
    q hq hW hlo hlt hhi h1 h2 h3 hb_sm
  have hT2_lt :
      (∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) <
      (1 - 24 * Real.log (q - 1)) * tildeT1 τ q (t_lo q) := by
    have hmul := mul_lt_mul_of_pos_right (lt_trans h2.2 h1) hW
    rwa [div_mul_cancel₀ _ hW.ne', div_mul_cancel₀ _ hW.ne'] at hmul
  have hT2_gt : (1 + 24 * Real.log (q - 1)) * tildeT1 τ q (t_hi q) <
      ∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3) := by
    have hmul := mul_lt_mul_of_pos_right (lt_trans h3 h2.1) hW
    rwa [div_mul_cancel₀ _ hW.ne', div_mul_cancel₀ _ hW.ne'] at hmul
  exact paretoTcDoublePrime_sandwich hτ (mem_Ioi.mp hq) (by linarith) hlo hlt hhi hT2_lt hT2_gt

/-! ### Asymptotics of $T_2$ as $q \downarrow 2$ -/

private lemma integrableOn_T2_integrand {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    IntegrableOn
      (fun v : ℝ ↦ v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]; refine ⟨?_, ?_⟩
  · refine (ContinuousOn.integrableOn_Icc fun v hv ↦ ContinuousAt.continuousWithinAt ?_).mono_set
      Ioc_subset_Icc_self
    have hv0 : 0 ≤ v := hv.1; have hq1 : 0 < q - 1 := by linarith
    have hlog : 0 < Real.log (v + q - 1) := Real.log_pos (by linarith [hv0, hq1])
    have hcont_log : ContinuousAt (fun x : ℝ ↦ Real.log (x + q - 1)) v := by
      have h1 : ContinuousAt (fun x : ℝ ↦ x + q - 1) v := by fun_prop
      exact (Real.continuousAt_log (by linarith [hv0, hq1] : v + q - 1 ≠ 0)).comp
        (f := fun x : ℝ ↦ x + q - 1) h1
    exact ContinuousAt.mul (ContinuousAt.div continuousAt_id
      ((continuousAt_id.add continuousAt_const).pow 3) (by positivity))
      ((Real.continuousAt_rpow_const (Real.log (v + q - 1)) (-τ + 3) (Or.inl hlog.ne')).comp
        (f := fun x : ℝ ↦ Real.log (x + q - 1)) hcont_log)
  · refine (integrableOn_smallQConst_tail hτ).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with v hv
    have hv0 : 0 < v := lt_trans zero_lt_one (mem_Ioi.mp hv); have hq1 : 0 < q - 1 := by linarith
    have hpow_pos := Real.rpow_pos_of_pos
      (Real.log_pos (by linarith [hv0, hq1]) : 0 < Real.log (v + q - 1)) (-τ + 3)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hv0.le (by positivity)) hpow_pos.le)]
    exact T2_le_smallQConst_integrand hτ hq hv0

/-- Convergence $T_2 \to C(\tau)$ as $q \downarrow 2$ for $4 \le \tau < 5$
(`\ref{e117}`–`\ref{e118}`). -/
theorem tendsto_T2_smallQConst {τ : ℝ} (hτ1 : 4 ≤ τ) (hτ2 : τ < 5) :
    Tendsto (fun q : ℝ ↦
      ∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3))
      (𝓝[>] 2) (𝓝 (smallQConst τ)) := by
  rw [smallQConst]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrableOn_smallQConst hτ1 hτ2) ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with q _
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with q hq
    have hq2 : 2 < q := (mem_Ioo.mp hq).1; have hq1 : 0 < q - 1 := by linarith
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hpow_pos := Real.rpow_pos_of_pos
      (Real.log_pos (by linarith [hv0, hq2]) : 0 < Real.log (v + q - 1)) (-τ + 3)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hv0.le (by positivity)) hpow_pos.le)]
    exact T2_le_smallQConst_integrand hτ1 hq2 hv0
  · rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hlog1 : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
    have h1 : Tendsto (fun q : ℝ ↦ v / (v + 2 * (q - 1)) ^ 3) (𝓝[>] 2) (𝓝 (v / (v + 2) ^ 3)) := by
      have hden : Tendsto (fun q : ℝ ↦ (v + 2 * (q - 1)) ^ 3) (𝓝[>] 2) (𝓝 ((v + 2) ^ 3)) := by
        have :=
          (((tendsto_id : Tendsto id (𝓝 (2 : ℝ)) (𝓝 2)).sub_const (1 : ℝ)).const_mul 2).const_add v
        dsimp only [id_eq] at this
        have h' : Tendsto (fun q : ℝ ↦ v + 2 * (q - 1)) (𝓝[>] 2) (𝓝 (v + 2)) := by
          convert this.mono_left nhdsWithin_le_nhds using 2; ring
        exact h'.pow 3
      exact tendsto_const_nhds.div hden (by positivity)
    have h2 : Tendsto (fun q : ℝ ↦ (Real.log (v + q - 1)) ^ (-τ + 3)) (𝓝[>] 2)
        (𝓝 ((Real.log (1 + v)) ^ (-τ + 3))) := by
      have hin : Tendsto (fun q : ℝ ↦ v + q - 1) (𝓝[>] 2) (𝓝 (1 + v)) := by
        have := ((tendsto_id : Tendsto id (𝓝 (2 : ℝ)) (𝓝 2)).const_add v).sub_const (1 : ℝ)
        dsimp only [id_eq] at this
        convert this.mono_left nhdsWithin_le_nhds using 2; ring
      exact (Real.continuousAt_rpow_const _ _ (Or.inl hlog1.ne')).tendsto.comp
        ((Real.continuousAt_log (by linarith : 1 + v ≠ 0)).tendsto.comp hin)
    convert h1.mul h2 using 2; ring

/-- Logarithmic bound $|T_2 - \frac{1}{8} \ln(1 / \ln(q - 1))| \le 106$ at $\tau = 5$ for small
$q - 2$ (`\ref{e126}`). -/
theorem T2_tau_five_bound {q : ℝ} (hq : 2 < q) (hb : Real.log (q - 1) ≤ 1 / 4) :
    |(∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) -
      (1 / 8) * Real.log (1 / Real.log (q - 1))| ≤ 106 := by
  set b : ℝ := Real.log (q - 1); have hb_pos : 0 < b := Real.log_pos (by linarith)
  have heb : Real.exp b = q - 1 := Real.exp_log (by linarith)
  have hq_exp : q - 1 ≤ 1 + 2 * b := by
    rw [← heb]
    have h1 := Real.exp_bound (x := b) (n := 1) (by rw [abs_of_nonneg hb_pos.le]; linarith)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, pow_zero,
      Nat.cast_one, div_one, zero_add] at h1
    norm_num at h1; rw [abs_le, abs_of_nonneg hb_pos.le] at h1; linarith
  have hq_le : q - 1 ≤ 3 / 2 := by linarith
  have hint_all := integrableOn_T2_integrand (by norm_num : (4 : ℝ) ≤ 5) hq
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (1 / 4) ∪ Ioi (1 / 4) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit] at hint_all
  have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_all.mono_set subset_union_left) (hint_all.mono_set subset_union_right)
  rw [← hsplit] at hunion
  have htail : 0 ≤ (∫ v in Ioi (1 / 4 : ℝ),
      v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) ∧
      (∫ v in Ioi (1 / 4 : ℝ),
        v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) ≤ 100 := by
    refine ⟨?_, ?_⟩
    · refine setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_
      have hv0 : 0 < v := lt_trans (by norm_num) (mem_Ioi.mp hv)
      have hq1 : 0 < q - 1 := by linarith
      have hlog : 0 < Real.log (v + q - 1) := Real.log_pos (by linarith)
      have hpow_pos := Real.rpow_pos_of_pos hlog (-(5 : ℝ) + 3)
      exact mul_nonneg (div_nonneg hv0.le (by positivity)) hpow_pos.le
    · have hlog54_ge : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4); linarith
      have hdom : IntegrableOn (fun v : ℝ ↦ (25 : ℝ) * v ^ (-2 : ℝ)) (Ioi (1 / 4)) :=
        (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (by norm_num)).const_mul 25
      calc
        (∫ v in Ioi (1 / 4 : ℝ),
            v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3))
          ≤ ∫ v in Ioi (1 / 4 : ℝ), (25 : ℝ) * v ^ (-2 : ℝ) := by
            refine setIntegral_mono_on (hint_all.mono_set subset_union_right) hdom
              measurableSet_Ioi fun v hv ↦ ?_
            have hv14 : 1 / 4 < v := mem_Ioi.mp hv; have hv0 : 0 < v := by linarith
            have hlog : 0 < Real.log (v + q - 1) := Real.log_pos (by linarith)
            have hpow : (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3) ≤ 25 := by
              rw [show -(5 : ℝ) + 3 = -2 by norm_num, Real.rpow_neg hlog.le,
                show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
                inv_le_comm₀ (pow_pos hlog 2) (by norm_num)]
              nlinarith [Real.log_le_log (by norm_num : (0 : ℝ) < 5 / 4)
                (by linarith : 5 / 4 ≤ v + q - 1)]
            have hden : v ^ 3 ≤ (v + 2 * (q - 1)) ^ 3 := by gcongr; linarith
            calc
              v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)
                ≤ v / v ^ 3 * 25 := by gcongr
              _ = 25 * v ^ (-2 : ℝ) := by
                  rw [Real.rpow_neg hv0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
                  have hv_ne : v ≠ 0 := hv0.ne'; field_simp
        _ = 100 := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -2) (by norm_num) (by norm_num)]
            norm_num
  have hmain_int : IntegrableOn (fun v : ℝ ↦ (1 / 8) * (v / (v + b) ^ 2)) (Ioc 0 (1 / 4)) := by
    refine (ContinuousOn.integrableOn_Icc fun v hv ↦ ContinuousAt.continuousWithinAt ?_).mono_set
      Ioc_subset_Icc_self
    have hv0 : 0 ≤ v := hv.1
    exact continuousAt_const.mul (ContinuousAt.div continuousAt_id
      ((continuousAt_id.add continuousAt_const).pow 2) (by positivity))
  have hpointwise : ∀ v ∈ Ioc (0 : ℝ) (1 / 4),
      |v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3) -
        (1 / 8) * (v / (v + b) ^ 2)| ≤ 2 := by
    intro v hv; have hv0 : 0 < v := hv.1; have hv14 : v ≤ 1 / 4 := hv.2
    have hlog_pos : 0 < Real.log (v + q - 1) := Real.log_pos (by linarith)
    have hlog_upper : Real.log (v + q - 1) ≤ v + b := by
      have h1 : v + q - 1 ≤ Real.exp b * (1 + v) := by rw [heb]; nlinarith
      calc
        Real.log (v + q - 1) ≤ Real.log (Real.exp b * (1 + v)) := Real.log_le_log (by linarith) h1
        _ = b + Real.log (1 + v) := by
          rw [Real.log_mul (Real.exp_pos b).ne' (by linarith), Real.log_exp]
        _ ≤ v + b := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + v)]
    have hlog_lower : (v + b) * (1 - (v + b)) ≤ Real.log (v + q - 1) := by
      have h1 : 1 + (v + b) ≤ v + q - 1 := by have := Real.add_one_le_exp b; linarith
      have h2 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + (v + b))
      have hpos : 0 < 1 + (v + b) := by linarith
      have h3 : (v + b) * (1 - (v + b)) ≤ 1 - (1 + (v + b))⁻¹ := by
        rw [inv_eq_one_div, one_sub_div hpos.ne', le_div_iff₀ hpos]; nlinarith [sq_nonneg (v + b)]
      linarith [Real.log_le_log (by linarith : 0 < 1 + (v + b)) h1]
    have hpow_eq : (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3) = (Real.log (v + q - 1))⁻¹ ^ 2 := by
      rw [show -(5 : ℝ) + 3 = -2 by norm_num, Real.rpow_neg hlog_pos.le,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
    rw [hpow_eq, abs_le]; refine ⟨?_, ?_⟩
    · have hpow_ge : 1 / (v + b) ^ 2 ≤ (Real.log (v + q - 1))⁻¹ ^ 2 := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (pow_pos hlog_pos 2) (pow_le_pow_left₀ hlog_pos.le hlog_upper 2)
      have hvb_pos : 0 < v + b := by linarith
      have hq1 : 0 < q - 1 := by linarith
      have hden_le : (v + 2 * (q - 1)) ^ 3 ≤ (2 + 4 * (v + b)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hden_diff : (2 + 4 * (v + b)) ^ 3 - 8 ≤ 112 * (v + b) := by
        have hexp3 : (2 + 4 * (v + b)) ^ 3 - 8 =
            48 * (v + b) + 96 * (v + b) ^ 2 + 64 * (v + b) ^ 3 := by ring
        nlinarith [sq_nonneg (v + b)]
      have h1 : (1 / 8) * (v / (v + b) ^ 2) -
          v / (v + 2 * (q - 1)) ^ 3 * (1 / (v + b) ^ 2) ≤ 2 := by
        have hvb2_pos : 0 < (v + b) ^ 2 := by positivity
        have hden_pos : 0 < (v + 2 * (q - 1)) ^ 3 := by positivity
        calc
          (1 / 8) * (v / (v + b) ^ 2) - v / (v + 2 * (q - 1)) ^ 3 * (1 / (v + b) ^ 2)
            ≤ (1 / 8) * (v / (v + b) ^ 2) - v / (2 + 4 * (v + b)) ^ 3 * (1 / (v + b) ^ 2) :=
              sub_le_sub_left (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hv0.le (by positivity) hden_le) (by positivity)) _
          _ = v * ((2 + 4 * (v + b)) ^ 3 - 8) / (8 * (2 + 4 * (v + b)) ^ 3 * (v + b) ^ 2) := by
              field_simp
          _ ≤ v * (112 * (v + b)) / (8 * 8 * (v + b) ^ 2) := by
              have hnum_nonneg : 0 ≤ v * ((2 + 4 * (v + b)) ^ 3 - 8) := by
                have : 8 ≤ (2 + 4 * (v + b)) ^ 3 := by nlinarith
                positivity
              gcongr; nlinarith
          _ = (7 / 4) * (v / (v + b)) := by
              have hvb_ne : v + b ≠ 0 := hvb_pos.ne'; field_simp; norm_num
          _ ≤ (7 / 4) * 1 := by gcongr; rw [div_le_one hvb_pos]; linarith
          _ ≤ 2 := by norm_num
      have h2 : v / (v + 2 * (q - 1)) ^ 3 * (1 / (v + b) ^ 2) ≤
          v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1))⁻¹ ^ 2 := by
        have : 0 ≤ v / (v + 2 * (q - 1)) ^ 3 := by positivity
        gcongr
      linarith
    · have hhalf : 1 / 2 ≤ 1 - (v + b) := by linarith
      have hvb_pos : 0 < v + b := by linarith
      have hvb_ne : v + b ≠ 0 := hvb_pos.ne'
      have h1vb_pos : 0 < 1 - (v + b) := by linarith
      have hpow_diff : (Real.log (v + q - 1))⁻¹ ^ 2 - 1 / (v + b) ^ 2 ≤ 16 / (v + b) := by
        have h1 : (Real.log (v + q - 1))⁻¹ ^ 2 ≤ 1 / ((v + b) * (1 - (v + b))) ^ 2 := by
          rw [inv_pow, one_div]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlog_lower 2)
        have h2 : 1 / ((v + b) * (1 - (v + b))) ^ 2 - 1 / (v + b) ^ 2 =
            (2 - (v + b)) / ((v + b) * (1 - (v + b)) ^ 2) := by field_simp; ring
        calc
          (Real.log (v + q - 1))⁻¹ ^ 2 - 1 / (v + b) ^ 2
            ≤ (2 - (v + b)) / ((v + b) * (1 - (v + b)) ^ 2) := by linarith
          _ ≤ 2 / ((v + b) * (1 / 2) ^ 2) := by gcongr; linarith
          _ = 8 / (v + b) := by field_simp; ring
          _ ≤ 16 / (v + b) := by gcongr; norm_num
      have hden_ge : (8 : ℝ) ≤ (v + 2 * (q - 1)) ^ 3 := by
        have h2 : (2 : ℝ) ^ 3 ≤ (v + 2 * (q - 1)) ^ 3 := by gcongr; linarith
        norm_num at h2; exact h2
      calc
        v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1))⁻¹ ^ 2 - (1 / 8) * (v / (v + b) ^ 2)
          ≤ (v / 8) * (Real.log (v + q - 1))⁻¹ ^ 2 - (v / 8) * (1 / (v + b) ^ 2) := by
            have : v / (v + 2 * (q - 1)) ^ 3 ≤ v / 8 := by gcongr
            have : 0 ≤ (Real.log (v + q - 1))⁻¹ ^ 2 := by positivity
            have : (v / 8) * (1 / (v + b) ^ 2) = (1 / 8) * (v / (v + b) ^ 2) := by ring
            nlinarith
        _ = (v / 8) * ((Real.log (v + q - 1))⁻¹ ^ 2 - 1 / (v + b) ^ 2) := by ring
        _ ≤ (v / 8) * (16 / (v + b)) := by gcongr
        _ = 2 * (v / (v + b)) := by ring
        _ ≤ 2 * 1 := by gcongr; rw [div_le_one hvb_pos]; linarith
        _ = 2 := by ring
  have hmain_diff : |((∫ v in Ioc (0 : ℝ) (1 / 4),
      v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) -
      ∫ v in Ioc (0 : ℝ) (1 / 4), (1 / 8) * (v / (v + b) ^ 2))| ≤ 1 := by
    rw [← integral_sub (hint_all.mono_set subset_union_left) hmain_int, (Real.norm_eq_abs _).symm]
    calc
      ‖∫ v in Ioc (0 : ℝ) (1 / 4),
          (v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3) -
            (1 / 8) * (v / (v + b) ^ 2))‖
        ≤ (2 : ℝ) * Measure.real volume (Ioc (0 : ℝ) (1 / 4)) := by
          refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun v hv ↦ ?_
          rw [Real.norm_eq_abs]; exact hpointwise v hv
      _ ≤ 1 := by simp [Measure.real]; norm_num
  have hexact_int : ∫ v in Ioc (0 : ℝ) (1 / 4), (1 / 8) * (v / (v + b) ^ 2) =
      (1 / 8) * (Real.log (1 / 4 + b) + b / (1 / 4 + b) - (Real.log b + 1)) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
      intervalIntegral.integral_const_mul]
    congr 1
    let F : ℝ → ℝ := fun v ↦ Real.log (v + b) + b / (v + b)
    have hF : ∀ v ∈ uIcc (0 : ℝ) (1 / 4), HasDerivAt F (v / (v + b) ^ 2) v := by
      intro v hv; rw [uIcc_of_le (by norm_num)] at hv; have hvb : 0 < v + b := by linarith [hv.1]
      have hd1 : HasDerivAt (fun x ↦ Real.log (x + b)) (1 / (v + b)) v := by
        simpa using ((hasDerivAt_id v).add_const b).log hvb.ne'
      have hd2 : HasDerivAt (fun x ↦ b / (x + b)) (-(b / (v + b) ^ 2)) v := by
        have := (((hasDerivAt_id v).add_const b).inv hvb.ne').const_mul b
        convert this using 1
        · ext x; simp [div_eq_mul_inv]
        · dsimp; field_simp
      convert hd1.add hd2 using 1; have hvb_ne : v + b ≠ 0 := hvb.ne'; field_simp; ring
    have hint_iv : IntervalIntegrable (fun v : ℝ ↦ v / (v + b) ^ 2) volume 0 (1 / 4) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact IntegrableOn.congr_fun (hmain_int.const_mul 8) (fun v _ ↦ by ring) measurableSet_Ioc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_iv]
    dsimp [F]; simp only [zero_add]; have hb_ne : b ≠ 0 := hb_pos.ne'; field_simp
  have hlog_inv : Real.log (1 / b) = -Real.log b := by rw [one_div, Real.log_inv]
  have hrest : |(1 / 8) * (Real.log (1 / 4 + b) + b / (1 / 4 + b) - (Real.log b + 1)) -
      (1 / 8) * Real.log (1 / b)| ≤ 5 := by
    rw [hlog_inv]
    have h1 : |Real.log (1 / 4 + b)| ≤ 3 := by
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 / 4 + b)
        have hinv : (1 / 4 + b)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        linarith
      · have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 / 4 + b); linarith
    have h2 : 0 ≤ b / (1 / 4 + b) ∧ b / (1 / 4 + b) ≤ 1 :=
      ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  change (∫ v in Ioi (0 : ℝ),
    v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) =
    (∫ v in Ioc (0 : ℝ) (1 / 4),
      v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) +
    (∫ v in Ioi (1 / 4 : ℝ),
      v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-(5 : ℝ) + 3)) at hunion
  rw [hunion]; rw [abs_le] at hmain_diff hrest ⊢; constructor <;> linarith

/-- Rescaled limit $T_2 / \ln(q - 1)^{-\tau+5} \to \frac{1}{8(\tau - 4)(\tau - 5)}$ as
$q \downarrow 2$ for $\tau > 5$ (`\ref{e132}`). -/
theorem tendsto_T2_tau_gt_five {τ : ℝ} (hτ : 5 < τ) :
    Tendsto (fun q : ℝ ↦
      (∫ v in Ioi (0 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) /
        (Real.log (q - 1)) ^ (-τ + 5))
      (𝓝[>] 2) (𝓝 (1 / (8 * (τ - 4) * (τ - 5)))) := by
  have hlog_tendsto := tendsto_log_sub_one_nhdsGT_two
  have hpow_atTop : Tendsto (fun q : ℝ ↦ (Real.log (q - 1)) ^ (-τ + 5)) (𝓝[>] 2) atTop := by
    have h1 : ∀ᶠ q in 𝓝[>] (2 : ℝ),
        (Real.log (q - 1)) ^ (-τ + 5) = ((Real.log (q - 1))⁻¹) ^ (τ - 5) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [mem_Ioi.mp hq])
      rw [Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]; congr 1; ring
    rw [tendsto_congr' h1]
    exact ((tendsto_rpow_atTop (by linarith : 0 < τ - 5)).comp tendsto_inv_nhdsGT_zero).comp
      hlog_tendsto
  have htail_dom := integrableOn_smallQConst_tail (by linarith : 4 ≤ τ)
  have htail_lim : Tendsto (fun q : ℝ ↦
      (∫ v in Ioi (1 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) /
        (Real.log (q - 1)) ^ (-τ + 5))
      (𝓝[>] 2) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := ∫ v in Ioi (1 : ℝ),
        v * (Real.log (1 + v)) ^ (-τ + 3) / (v + 2) ^ 3)).div_atTop hpow_atTop) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [mem_Ioi.mp hq])
      refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_)
        (Real.rpow_nonneg hb.le _)
      have hv0 : 0 < v := lt_trans zero_lt_one (mem_Ioi.mp hv)
      have hq2 : 2 < q := mem_Ioi.mp hq; have hq1 : 0 < q - 1 := by linarith
      have hlog : 0 < Real.log (v + q - 1) := Real.log_pos (by linarith [hv0, hq2])
      have hpow_pos := Real.rpow_pos_of_pos hlog (-τ + 3)
      exact mul_nonneg (div_nonneg hv0.le (by positivity)) hpow_pos.le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with q hq
      have hb : 0 < Real.log (q - 1) := Real.log_pos (by linarith [hq.1])
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hb.le _)
      have hint_q := (integrableOn_T2_integrand (by linarith : 4 ≤ τ) hq.1).mono_set
        (Ioi_subset_Ioi zero_le_one)
      exact setIntegral_mono_on hint_q htail_dom measurableSet_Ioi fun v hv ↦
        T2_le_smallQConst_integrand (by linarith : 4 ≤ τ) hq.1
          (lt_trans zero_lt_one (mem_Ioi.mp hv))
  let F : ℝ → ℝ → ℝ := fun q u ↦
    (Ioc 0 (1 / Real.log (q - 1))).indicator
      (fun u ↦ u / (Real.log (q - 1) * u + 2 * (q - 1)) ^ 3 *
        (Real.log (Real.log (q - 1) * u + q - 1) / Real.log (q - 1)) ^ (-τ + 3)) u
  have h_rescaled : ∀ᶠ q in 𝓝[>] (2 : ℝ),
      (∫ v in Ioc (0 : ℝ) 1,
        v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) /
        (Real.log (q - 1)) ^ (-τ + 5) =
      ∫ u in Ioi (0 : ℝ), F q u := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with q hq
    set b : ℝ := Real.log (q - 1); have hb : 0 < b := Real.log_pos (by linarith [hq.1])
    have himg : (fun u : ℝ ↦ b * u) '' Ioc 0 (1 / b) = Ioc 0 1 := by
      ext v; simp only [mem_image, mem_Ioc]
      refine ⟨?_, fun hv ↦ ⟨v / b, ⟨div_pos hv.1 hb, div_le_div_of_nonneg_right hv.2 hb.le⟩,
        mul_div_cancel₀ v hb.ne'⟩⟩
      rintro ⟨u, ⟨hu0, hub⟩, rfl⟩; exact ⟨mul_pos hb hu0, by rwa [le_div_iff₀' hb] at hub⟩
    have h_chg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioc (0 : ℝ) (1 / b)) measurableSet_Ioc
      (fun u _ ↦ ((hasDerivAt_id u).const_mul b).hasDerivWithinAt)
      (fun u1 _ u2 _ h ↦ mul_left_cancel₀ hb.ne' h)
      (g := fun v ↦ v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3))
    dsimp only [id_eq] at h_chg; rw [himg] at h_chg; rw [h_chg]
    have hind : ∫ u in Ioi (0 : ℝ), F q u = ∫ u in Ioc 0 (1 / b),
        u / (b * u + 2 * (q - 1)) ^ 3 * (Real.log (b * u + q - 1) / b) ^ (-τ + 3) := by
      dsimp only [F]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      congr 1; ext u
      change (Ioi (0 : ℝ)).indicator ((Ioc 0 (1 / b)).indicator _) u =
        (Ioc 0 (1 / b)).indicator _ u
      by_cases hu : u ∈ Ioc 0 (1 / b)
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hu.1)]
      · rw [Set.indicator_of_notMem hu, Set.indicator_apply_eq_zero]
        intro _; exact Set.indicator_of_notMem hu _
    rw [hind, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / b),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / b),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by positivity)] at hu; dsimp only [smul_eq_mul]; rw [mul_one, abs_of_pos hb]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hlog_pos : 0 < Real.log (b * u + q - 1) :=
        Real.log_pos (by linarith [hq.1, mul_pos hb hu_pos])
      have hb_pow : b ^ (-τ + 5) = b ^ 2 * b ^ (-τ + 3) := by
        rw [show (-τ + 5 : ℝ) = (2 : ℝ) + (-τ + 3) by ring, Real.rpow_add hb]; norm_cast
      have hb_ne : b ≠ 0 := hb.ne'
      have hpow_ne : b ^ (-τ + 3) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      rw [Real.div_rpow hlog_pos.le hb.le, hb_pow]; field_simp
  have himg_sub1 : (fun w : ℝ ↦ w - 1) '' Ioi 1 = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨by rintro ⟨w, hw, rfl⟩; linarith, fun hu ↦ ⟨u + 1, by linarith, by ring⟩⟩
  have hdom_u : IntegrableOn (fun u : ℝ ↦ (3 ^ (τ - 3) / 8) * (1 + u) ^ (-τ + 4)) (Ioi 0) := by
    have h_chg := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (1 : ℝ))
      measurableSet_Ioi (fun w _ ↦ ((hasDerivAt_id w).sub_const 1).hasDerivWithinAt)
      (fun w1 _ w2 _ h ↦ by dsimp at h; linarith)
      (g := fun u : ℝ ↦ (3 ^ (τ - 3) / 8) * (1 + u) ^ (-τ + 4))
    dsimp only [id_eq] at h_chg; rw [himg_sub1] at h_chg; rw [h_chg]
    have hcongr : EqOn (fun w : ℝ ↦ |(1 : ℝ)| • ((3 ^ (τ - 3) / 8) * (1 + (w - 1)) ^ (-τ + 4)))
        (fun w : ℝ ↦ (3 ^ (τ - 3) / 8) * w ^ (-τ + 4)) (Ioi 1) := fun w _ ↦ by
      dsimp only [smul_eq_mul]; rw [abs_one, one_mul]; ring_nf
    exact IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (a := -τ + 4) (by linarith) zero_lt_one).const_mul _)
      hcongr.symm measurableSet_Ioi
  have hF_lim : Tendsto (fun q : ℝ ↦ ∫ u in Ioi (0 : ℝ), F q u) (𝓝[>] 2)
      (𝓝 (∫ u in Ioi (0 : ℝ), (1 / 8) * (u * (1 + u) ^ (-τ + 3)))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom_u ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with q _
      dsimp [F]
      exact Measurable.aestronglyMeasurable (Measurable.indicator (by fun_prop) measurableSet_Ioc)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with q hq
      rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu; have hq2 : 2 < q := hq.1; set b : ℝ := Real.log (q - 1)
      have hb : 0 < b := Real.log_pos (by linarith)
      have hq1 : 0 < q - 1 := by linarith
      have hb1 : b ≤ 1 := le_trans (Real.log_le_sub_one_of_pos hq1) (by linarith [hq.2])
      simp only [F]
      by_cases hmem : u ∈ Ioc 0 (1 / b)
      · rw [indicator_of_mem hmem]; have hbu1 : b * u ≤ 1 := (le_div_iff₀' hb).mp hmem.2
        have hlog_pos : 0 < Real.log (b * u + q - 1) := Real.log_pos (by linarith [mul_pos hb hu0])
        have hpow_pos := Real.rpow_pos_of_pos (div_pos hlog_pos hb) (-τ + 3)
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hu0.le (by positivity)) hpow_pos.le)]
        have hlog_ge : (1 + u) / 3 ≤ Real.log (b * u + q - 1) / b := by
          have h1 : 1 + b * (1 + u) ≤ b * u + q - 1 := by
            have := Real.add_one_le_exp b; have := Real.exp_log hq1; linarith
          have h2 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + b * (1 + u))
          have h3 := Real.log_le_log (by positivity : 0 < 1 + b * (1 + u)) h1
          rw [le_div_iff₀ hb]; have hpos : 0 < 1 + b * (1 + u) := by positivity
          have h4 : (1 + u) / 3 * b ≤ 1 - (1 + b * (1 + u))⁻¹ := by
            rw [inv_eq_one_div, one_sub_div hpos.ne', le_div_iff₀ hpos]; nlinarith [mul_pos hb hu0]
          linarith
        have hpow_le : (Real.log (b * u + q - 1) / b) ^ (-τ + 3) ≤
            3 ^ (τ - 3) * (1 + u) ^ (-τ + 3) := by
          calc
            (Real.log (b * u + q - 1) / b) ^ (-τ + 3)
              ≤ ((1 + u) / 3) ^ (-τ + 3) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hlog_ge (by linarith)
            _ = (1 + u) ^ (-τ + 3) * (3 : ℝ)⁻¹ ^ (-τ + 3) :=
                Real.mul_rpow (by positivity) (by norm_num)
            _ = 3 ^ (τ - 3) * (1 + u) ^ (-τ + 3) := by
                rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                have hexp : -(-τ + 3) = τ - 3 := by ring
                rw [hexp, mul_comm]
        have hden_ge : (8 : ℝ) ≤ (b * u + 2 * (q - 1)) ^ 3 := by
          have h2 : (2 : ℝ) ^ 3 ≤ (b * u + 2 * (q - 1)) ^ 3 := by gcongr; linarith [mul_pos hb hu0]
          norm_num at h2; exact h2
        calc
          u / (b * u + 2 * (q - 1)) ^ 3 * (Real.log (b * u + q - 1) / b) ^ (-τ + 3)
            ≤ u / 8 * (3 ^ (τ - 3) * (1 + u) ^ (-τ + 3)) := by gcongr
          _ ≤ (1 + u) / 8 * (3 ^ (τ - 3) * (1 + u) ^ (-τ + 3)) := by
              have : 0 ≤ 3 ^ (τ - 3) * (1 + u) ^ (-τ + 3) := by positivity
              gcongr; linarith
          _ = (3 ^ (τ - 3) / 8) * ((1 + u) ^ (-τ + 3) * (1 + u)) := by ring
          _ = (3 ^ (τ - 3) / 8) * (1 + u) ^ (-τ + 4) := by
              congr 1; rw [show (-τ + 4 : ℝ) = (-τ + 3) + 1 by ring,
                Real.rpow_add_one (by positivity)]
      · rw [indicator_of_notMem hmem, norm_zero]; positivity
    · rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hev_mem : ∀ᶠ q in 𝓝[>] (2 : ℝ), u ∈ Ioc 0 (1 / Real.log (q - 1)) := by
        filter_upwards [(tendsto_inv_nhdsGT_zero.comp hlog_tendsto).eventually_gt_atTop u] with q hq
        exact ⟨mem_Ioi.mp hu, by simpa [one_div] using hq.le⟩
      have h_inner : Tendsto (fun q : ℝ ↦
          u / (Real.log (q - 1) * u + 2 * (q - 1)) ^ 3 *
            (Real.log (Real.log (q - 1) * u + q - 1) / Real.log (q - 1)) ^ (-τ + 3))
          (𝓝[>] 2) (𝓝 ((1 / 8) * (u * (1 + u) ^ (-τ + 3)))) := by
        have hb0 : Tendsto (fun q : ℝ ↦ Real.log (q - 1)) (𝓝[>] 2) (𝓝 0) :=
          hlog_tendsto.mono_right nhdsWithin_le_nhds
        have hden : Tendsto (fun q : ℝ ↦ (Real.log (q - 1) * u + 2 * (q - 1)) ^ 3)
            (𝓝[>] 2) (𝓝 8) := by
          have hq0 : Tendsto (fun q : ℝ ↦ 2 * (q - 1)) (𝓝[>] 2) (𝓝 2) := by
            convert ((by fun_prop : ContinuousAt (fun q : ℝ ↦ 2 * (q - 1)) 2).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Ioi (2 : ℝ)))) using 2; norm_num
          convert ((hb0.mul_const u).add hq0).pow 3 using 2; norm_num
        have hquot_log : Tendsto (fun q : ℝ ↦
            Real.log (Real.log (q - 1) * u + q - 1) / Real.log (q - 1)) (𝓝[>] 2) (𝓝 (1 + u)) := by
          have hsplit_all : ∀ {q : ℝ}, 2 < q →
              Real.log (Real.log (q - 1) * u + q - 1) =
                Real.log (q - 1) + Real.log (1 + Real.log (q - 1) * u * (q - 1)⁻¹) := by
            intro q hq2; set b : ℝ := Real.log (q - 1)
            have hb : 0 < b := Real.log_pos (by linarith); have hq1 : 0 < q - 1 := by linarith
            have hpos : 0 < 1 + b * u * (q - 1)⁻¹ :=
              add_pos_of_pos_of_nonneg zero_lt_one (by positivity [mem_Ioi.mp hu])
            have hprod : b * u + q - 1 = (q - 1) * (1 + b * u * (q - 1)⁻¹) := by
              have hq1_ne : q - 1 ≠ 0 := hq1.ne'; field_simp; ring
            rw [hprod, Real.log_mul hq1.ne' hpos.ne', ← Real.exp_log hq1, Real.log_exp]
          have h_lo : ∀ᶠ q in 𝓝[>] (2 : ℝ),
              1 + u * (q - 1)⁻¹ / (1 + Real.log (q - 1) * u * (q - 1)⁻¹) ≤
                Real.log (Real.log (q - 1) * u + q - 1) / Real.log (q - 1) := by
            filter_upwards [self_mem_nhdsWithin] with q hq
            have hq2 : 2 < q := mem_Ioi.mp hq; set b : ℝ := Real.log (q - 1)
            have hb : 0 < b := Real.log_pos (by linarith); have hq1 : 0 < q - 1 := by linarith
            have hpos : 0 < 1 + b * u * (q - 1)⁻¹ :=
              add_pos_of_pos_of_nonneg zero_lt_one (by positivity [mem_Ioi.mp hu])
            rw [hsplit_all hq2, add_div, div_self hb.ne', add_le_add_iff_left, le_div_iff₀ hb]
            have h1 := Real.one_sub_inv_le_log_of_pos hpos
            have h2 : u * (q - 1)⁻¹ / (1 + b * u * (q - 1)⁻¹) * b =
                1 - (1 + b * u * (q - 1)⁻¹)⁻¹ := by
              have hpos_ne : 1 + b * u * (q - 1)⁻¹ ≠ 0 := hpos.ne'
              have hq1_ne : q - 1 ≠ 0 := hq1.ne'; field_simp; ring
            linarith
          have h_hi : ∀ᶠ q in 𝓝[>] (2 : ℝ),
              Real.log (Real.log (q - 1) * u + q - 1) / Real.log (q - 1) ≤
                1 + u * (q - 1)⁻¹ := by
            filter_upwards [self_mem_nhdsWithin] with q hq
            have hq2 : 2 < q := mem_Ioi.mp hq; set b : ℝ := Real.log (q - 1)
            have hb : 0 < b := Real.log_pos (by linarith); have hq1 : 0 < q - 1 := by linarith
            have hpos : 0 < 1 + b * u * (q - 1)⁻¹ :=
              add_pos_of_pos_of_nonneg zero_lt_one (by positivity [mem_Ioi.mp hu])
            rw [hsplit_all hq2, add_div, div_self hb.ne', add_le_add_iff_left, div_le_iff₀ hb]
            linarith [Real.log_le_sub_one_of_pos hpos]
          have hq1_lim : Tendsto (fun q : ℝ ↦ (q - 1)⁻¹) (𝓝[>] 2) (𝓝 1) := by
            have h1 : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 2) (𝓝 1) := by
              convert ((by fun_prop : ContinuousAt (fun q : ℝ ↦ q - 1) 2).tendsto.mono_left
                (nhdsWithin_le_nhds (s := Ioi (2 : ℝ)))) using 2; norm_num
            simpa using h1.inv₀ one_ne_zero
          have h_lo_lim : Tendsto (fun q : ℝ ↦
              1 + u * (q - 1)⁻¹ / (1 + Real.log (q - 1) * u * (q - 1)⁻¹)) (𝓝[>] 2) (𝓝 (1 + u)) := by
            have hden' : Tendsto (fun q : ℝ ↦ 1 + Real.log (q - 1) * u * (q - 1)⁻¹)
                (𝓝[>] 2) (𝓝 1) := by
              simpa using tendsto_const_nhds.add ((hb0.mul_const u).mul hq1_lim)
            simpa using tendsto_const_nhds.add ((hq1_lim.const_mul u).div hden' one_ne_zero)
          have h_hi_lim : Tendsto (fun q : ℝ ↦ 1 + u * (q - 1)⁻¹) (𝓝[>] 2) (𝓝 (1 + u)) := by
            simpa using tendsto_const_nhds.add (hq1_lim.const_mul u)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim h_lo h_hi
        have hpow_lim := (Real.continuousAt_rpow_const (1 + u) (-τ + 3)
          (Or.inl (by positivity [mem_Ioi.mp hu] : 1 + u ≠ 0))).tendsto.comp hquot_log
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          ((tendsto_const_nhds (x := u)).div hden (by norm_num)).mul hpow_lim
      refine h_inner.congr' ?_
      filter_upwards [hev_mem] with q hq; dsimp [F]; rw [indicator_of_mem hq]
  have heval_u : ∫ u in Ioi (0 : ℝ), (1 / 8) * (u * (1 + u) ^ (-τ + 3)) =
      1 / (8 * (τ - 4) * (τ - 5)) := by
    rw [integral_const_mul]
    have h_chg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioi (1 : ℝ))
      measurableSet_Ioi (fun w _ ↦ ((hasDerivAt_id w).sub_const 1).hasDerivWithinAt)
      (fun w1 _ w2 _ h ↦ by dsimp at h; linarith)
      (g := fun u : ℝ ↦ u * (1 + u) ^ (-τ + 3))
    dsimp only [id_eq] at h_chg; rw [himg_sub1] at h_chg; rw [h_chg]
    have hcongr : EqOn (fun w : ℝ ↦ |(1 : ℝ)| • ((w - 1) * (1 + (w - 1)) ^ (-τ + 3)))
        (fun w : ℝ ↦ w ^ (-τ + 4) - w ^ (-τ + 3)) (Ioi 1) := by
      intro w hw; dsimp only [smul_eq_mul]; have hw0 : 0 < w := lt_trans zero_lt_one (mem_Ioi.mp hw)
      rw [abs_one, one_mul, show 1 + (w - 1) = w by ring,
        show (-τ + 4 : ℝ) = (-τ + 3) + 1 by ring, Real.rpow_add_one hw0.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (integrableOn_Ioi_rpow_of_lt (a := -τ + 4) (by linarith) zero_lt_one)
        (integrableOn_Ioi_rpow_of_lt (a := -τ + 3) (by linarith) zero_lt_one),
      integral_Ioi_rpow_of_lt (a := -τ + 4) (by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (a := -τ + 3) (by linarith) zero_lt_one, one_rpow, one_rpow]
    have h4 : τ - 4 ≠ 0 := (by linarith); have h5 : τ - 5 ≠ 0 := (by linarith)
    have h4' : -τ + 4 + 1 ≠ 0 := (by linarith); have h5' : -τ + 3 + 1 ≠ 0 := (by linarith)
    field_simp; ring
  rw [heval_u] at hF_lim
  have hsplit_lim : Tendsto (fun q : ℝ ↦
      (∫ v in Ioc (0 : ℝ) 1, v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) /
        (Real.log (q - 1)) ^ (-τ + 5) +
      (∫ v in Ioi (1 : ℝ), v / (v + 2 * (q - 1)) ^ 3 * (Real.log (v + q - 1)) ^ (-τ + 3)) /
        (Real.log (q - 1)) ^ (-τ + 5))
      (𝓝[>] 2) (𝓝 (1 / (8 * (τ - 4) * (τ - 5)))) := by
    simpa using (hF_lim.congr' (h_rescaled.mono fun _ h ↦ h.symm)).add htail_lim
  refine hsplit_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hint_all := integrableOn_T2_integrand (by linarith : 4 ≤ τ) (mem_Ioi.mp hq)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit] at hint_all
  have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_all.mono_set subset_union_left) (hint_all.mono_set subset_union_right)
  rw [← hsplit] at hunion; rw [← add_div, ← hunion]

end Papers.arxiv_2508_21409
