module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v1), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.OptionPricingCoeffs
public import Papers.arxiv_2510_01211.PricingFramework

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2510_01211.DoubleSidedSeries
import Papers.arxiv_2510_01211.DoubleSidedTripleSeries
import Papers.arxiv_2510_01211.OptionPricingFiberAC
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Double-Sided Tempered Stable Option Pricing: Iterated Series Expansions

Formalization of Section 4.2.2 (`sections/4_option_pricing_ts.tex`, lines 299–650), Section 4.3
(lines 656–728), and Appendix B.4 (`sections/10_appendix.tex`, lines 277–313) of Agazzotti and
Aguilar (`arXiv:2510.01211v1`) under standard Lean axioms:

- **Definitions**: `tsOptionSeriesTerm` and `tsOptionEURCoeff` (`Eqs. 4.14–4.19`).
- **Master fiber integration**: `hasSum_tsOptionSeries_n2_n3_fiber` and
  `hasSum_tsOptionSeries_fiber` for general $0 < x_2 < \underline{\lambda}$ and $y > 0$.
- **Proposition 4.3 & Remark 6** (`CN`): `hasSum_tsCNPrice_series`,
  `tsCNPrice_eq_tsum_iterated` ($k < 0$), and `hasSum_tsCNPrice_pos_moneyness_series`,
  `tsCNPrice_pos_moneyness_eq_tsum_iterated` ($k > 0$), plus Remark 6 discrepancy witnesses.
- **Appendix B.4, Proposition 4.4 & Remark 7** (`AN`): `hasSum_tsOption_AN_S4_triple`,
  `hasSum_tsOption_AN_S4_iterated`, `tsOption_AN_S4_ne_source_plus_zeta`,
  `hasSum_tsANPrice_series`, `tsANPrice_eq_tsum_iterated` ($k < 0$), and
  `hasSum_tsANPrice_pos_moneyness_series`, `tsANPrice_pos_moneyness_eq_tsum_iterated_sub`,
  `tsANPrice_pos_moneyness_eq_tsum_iterated` ($k > 0$).
- **Proposition 4.5** (`EUR`): `hasSum_tsEURPrice_series`, `tsEURPrice_eq_tsum_iterated` ($k < 0$),
  `tsEURPrice_pos_moneyness_eq_tsum_iterated` ($k > 0$), and sign-error disproof
  `tsEURPrice_eq_tsum_iterated_ne_source_plus_sign`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Option-pricing series terms and master fiber integration -/

/-- Double-sided tempered stable option-pricing series summand
$\frac{(-1)^{n_2+n_3}}{n_2!\,n_3!}(a_+ T)^{n_2}(a_- T)^{n_3}\,c_{\bm{n}}(x_1; x_2)$
appearing in Propositions 4.3–4.4 and Remarks 6–7 (`Eqs. 4.14–4.17`). -/
def tsOptionSeriesTerm (αPos βPos αNeg βNeg ubarLam T : ℝ)
    (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
    (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
    tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂

theorem tsOptionSeriesTerm_def (αPos βPos αNeg βNeg ubarLam T : ℝ)
    (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) :
    tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ x₁ x₂ =
      ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
        (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
        tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂ := by
  delta tsOptionSeriesTerm; rfl

/-- European call series coefficient
$c_{\mathrm{EUR}, \bm{n}}(k; \lambda_+) = e^k c_{\bm{n}}(k; \lambda_+ - 1) -
c_{\bm{n}}(k; \lambda_+)$ (`Eq. 4.19`). -/
def tsOptionEURCoeff (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (k lamPos : ℝ) : ℝ :=
  Real.exp k * tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ k (lamPos - 1) -
    tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ k lamPos

theorem tsOptionEURCoeff_def (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (k lamPos : ℝ) :
    tsOptionEURCoeff βPos βNeg ubarLam n₁ n₂ n₃ k lamPos =
      Real.exp k * tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ k (lamPos - 1) -
        tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ k lamPos := by
  delta tsOptionEURCoeff; rfl

private lemma hasSum_pow_div_factorial_exp (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r

private lemma integrableOn_exp_neg_mul_one_add_pow {y : ℝ} (hy : 0 < y) (P : ℕ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-y * u) * (1 + u) ^ P) (Set.Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn
      (fun u : ℝ ↦ ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2)) *
        Real.exp (-(y / 2) * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(y / 2)) (by linarith) 0).const_mul _
  refine hdom.mono' (by fun_prop : Measurable fun u : ℝ ↦
      Real.exp (-y * u) * (1 + u) ^ P).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (by linarith) P))]
  have hpow_le : (1 + u) ^ P ≤ (P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2 * (1 + u)) := by
    have hexp := Real.pow_div_factorial_le_exp (y / 2 * (1 + u)) (by positivity) P
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr P.factorial_pos)] at hexp
    have h1 : (1 + u) ^ P = (2 / y) ^ P * ((y / 2) ^ P * (1 + u) ^ P) := by
      rw [← mul_pow, ← mul_pow]; field_simp [hy.ne']
    rw [h1]; nlinarith [pow_nonneg (by positivity : 0 ≤ 2 / y) P]
  calc Real.exp (-y * u) * (1 + u) ^ P
      ≤ Real.exp (-y * u) * ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2 * (1 + u))) := by
        gcongr
    _ = ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2)) * Real.exp (-(y / 2) * u) := by
        rw [show y / 2 * (1 + u) = y / 2 + y / 2 * u by ring, Real.exp_add]
        have he : Real.exp (-y * u) * Real.exp (y / 2 * u) = Real.exp (-(y / 2) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-y * u) * ((P.factorial : ℝ) * (2 / y) ^ P *
              (Real.exp (y / 2) * Real.exp (y / 2 * u)))
            = ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2)) *
                (Real.exp (-y * u) * Real.exp (y / 2 * u)) := by ring
          _ = _ := by rw [he]

private lemma integrableOn_exp_neg_mul_rpow_add {a b ubarLam t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hubar : 0 < ubarLam) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b)
      (Set.Ioi (0 : ℝ)) := by
  let M : ℕ := Nat.ceil b
  let P : ℕ := Nat.ceil a + M
  let C : ℝ := (max 1 ubarLam) ^ M
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    exact (((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
      (Real.continuousAt_rpow_const _ a (Or.inl hu.ne'))).mul
      ((Real.continuousAt_rpow_const _ b (Or.inl (show ubarLam + u ≠ 0 by linarith))).comp
        (f := fun s : ℝ ↦ ubarLam + s)
        (continuous_const.add continuous_id).continuousAt)).continuousWithinAt
  refine ((integrableOn_exp_neg_mul_one_add_pow ht P).const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (by positivity)]
  have hua : u ^ a ≤ (1 + u) ^ Nat.ceil a := by
    calc u ^ a ≤ (1 + u) ^ a := Real.rpow_le_rpow hu.le (by linarith) ha
      _ ≤ (1 + u) ^ (Nat.ceil a : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil a)
      _ = (1 + u) ^ Nat.ceil a := Real.rpow_natCast _ _
  have hub : (ubarLam + u) ^ b ≤ C * (1 + u) ^ M := by
    calc (ubarLam + u) ^ b
        ≤ (max 1 ubarLam * (1 + u)) ^ b := Real.rpow_le_rpow (by linarith)
            (by nlinarith [le_max_left (1 : ℝ) ubarLam, le_max_right (1 : ℝ) ubarLam]) hb
      _ ≤ (max 1 ubarLam * (1 + u)) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le
            (by nlinarith [le_max_left (1 : ℝ) ubarLam]) (Nat.le_ceil b)
      _ = C * (1 + u) ^ M := by rw [Real.rpow_natCast, mul_pow]
  calc Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b
      ≤ Real.exp (-t * u) * (1 + u) ^ Nat.ceil a * (C * (1 + u) ^ M) := by gcongr
    _ = C * (Real.exp (-t * u) * (1 + u) ^ P) := by dsimp [P]; rw [pow_add]; ring

/-- Double-sum convergence over `(n₂, n₃) ∈ ℕ × ℕ` of the $n_1$-resummed option-pricing series
for arbitrary $0 < x_2 < \underline{\lambda}$ and $y > 0$ under `IsNonResonantBetaPair`. -/
theorem hasSum_tsOptionSeries_n2_n3_fiber {αPos βPos lamPos αNeg βNeg lamNeg T y x₂ : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hnr : IsNonResonantBetaPair βPos βNeg)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < tsLamSum lamPos lamNeg) (hy : 0 < y) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let S : ℕ × ℕ → ℝ := fun p ↦
      ∑' n₁ : ℕ, tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ p.1 p.2 (-y) x₂
    Summable S ∧
      HasSum S (Real.exp (-γ * T) *
        (Real.exp (T * (γ - tsScalePos αPos βPos * x₂ ^ βPos -
            tsScaleNeg αNeg βNeg * (ubarLam - x₂) ^ βNeg)) -
          ∫ t in Set.Ioi y, Real.exp ((lamPos - x₂) * t) *
            tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t)) := by
  intro ubarLam γ S
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  let aPos := tsScalePos αPos βPos
  let aNeg := tsScaleNeg αNeg βNeg
  have hubar : 0 < ubarLam := tsLamSum_pos hlamPos hlamNeg
  have hyNeg : 0 < ubarLam - x₂ := sub_pos.mpr hx₂_lt
  let u₀ : ℝ := -aPos * T * x₂ ^ βPos
  let v₀ : ℝ := -aNeg * T * (ubarLam - x₂) ^ βNeg
  let A : ℕ × ℕ → ℝ := fun p ↦ (u₀ ^ p.1 / (p.1.factorial : ℝ)) * (v₀ ^ p.2 / (p.2.factorial : ℝ))
  have hA : HasSum A (Real.exp (-γ * T) *
      Real.exp (T * (γ - aPos * x₂ ^ βPos - aNeg * (ubarLam - x₂) ^ βNeg))) := by
    have h1 := hasSum_pow_div_factorial_exp u₀
    have h2 := hasSum_pow_div_factorial_exp v₀
    have hprod : Summable A := by
      refine Summable.of_norm ?_
      have h1n := (hasSum_pow_div_factorial_exp |u₀|).summable
      have h2n := (hasSum_pow_div_factorial_exp |v₀|).summable
      exact (h1n.mul_of_nonneg h2n (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr
        fun p ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_pow,
            abs_of_pos (show (0 : ℝ) < p.1.factorial by positivity),
            abs_of_pos (show (0 : ℝ) < p.2.factorial by positivity)]
    have hmul := h1.mul h2 hprod
    rwa [← Real.exp_add,
      show u₀ + v₀ = -γ * T + T * (γ - aPos * x₂ ^ βPos - aNeg * (ubarLam - x₂) ^ βNeg) by
        dsimp [u₀, v₀]; ring,
      Real.exp_add] at hmul
  let c : ℕ × ℕ → ℝ := fun p ↦
    ((-1 : ℝ) ^ (p.1 + p.2) * (aPos * T) ^ p.1 * (aNeg * T) ^ p.2 /
        ((p.1.factorial : ℝ) * p.2.factorial)) *
      (1 / (Real.Gamma (-βPos * p.1) * Real.Gamma (1 + βPos * p.1)))
  let h : ℕ × ℕ → ℝ → ℝ := fun p t ↦
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2)
  let B : ℕ × ℕ → ℝ := fun p ↦ c p * ∫ t in Set.Ioi y, Real.exp (-x₂ * t) * h p t
  let μ : Measure ℝ := volume.restrict (Set.Ioi y)
  let F : ℕ × ℕ → ℝ → ℝ := fun p t ↦ Real.exp (-x₂ * t) * (c p * h p t)
  let bound : ℕ × ℕ → ℝ → ℝ := fun p t ↦ |c p * h p y| * Real.exp (-x₂ * t)
  have hIy := hasSum_tsDensity_n2_n3_integral_term (mul_pos hαPos hT) hβPos0 hβPos1 hlamPos
    (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg hy
  have hc_h_eq : ∀ (x : ℝ) (p : ℕ × ℕ), c p * h p x =
      ((-1 : ℝ) ^ (p.1 + p.2) * tsScalePos (αPos * T) βPos ^ p.1 *
          tsScaleNeg (αNeg * T) βNeg ^ p.2 / ((p.1.factorial : ℝ) * p.2.factorial)) *
        (1 / (Real.Gamma (-βPos * p.1) * Real.Gamma (1 + βPos * p.1))) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-x * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2) := fun x p ↦ by
    dsimp only [c, h, aPos, aNeg]
    rw [tsScalePos_mul_left, tsScaleNeg_mul_left, mul_comm T (tsScalePos αPos βPos),
      mul_comm T (tsScaleNeg αNeg βNeg)]
  have hsum_abs_cy : Summable fun p : ℕ × ℕ ↦ |c p * h p y| := by
    refine hIy.1.abs.congr fun p ↦ ?_
    rw [hc_h_eq y p]
  have hF_meas : ∀ p : ℕ × ℕ, AEStronglyMeasurable (F p) μ := fun p ↦ by
    have hh_cont : ContinuousOn (h p) (Set.Ioi y) := fun t₀ (ht₀ : y < t₀) ↦ by
      refine (MeasureTheory.continuousAt_of_dominated
        (F := fun t u ↦ Real.exp (-t * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2))
        (bound := fun u ↦ Real.exp (-y * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2))
        (x₀ := t₀) ?_ ?_ (integrableOn_exp_neg_mul_rpow_add (by positivity) (by positivity)
          hubar hy) ?_).continuousWithinAt
      · refine Eventually.of_forall fun t ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro u (hu : 0 < u)
        exact (((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
          (Real.continuousAt_rpow_const _ _ (Or.inl hu.ne'))).mul
          ((Real.continuousAt_rpow_const _ _ (Or.inl (show ubarLam + u ≠ 0 by linarith))).comp
            (f := fun s : ℝ ↦ ubarLam + s)
            (continuous_const.add continuous_id).continuousAt)).continuousWithinAt
      · filter_upwards [Ioi_mem_nhds ht₀] with t (ht : y < t)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_of_nonneg (by positivity)]
        have hexp : Real.exp (-t * u) ≤ Real.exp (-y * u) := Real.exp_le_exp.mpr (by nlinarith)
        gcongr
      · exact ae_of_all _ fun u ↦ (by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-t * u) * u ^ (βPos * p.1) * (ubarLam + u) ^ (βNeg * p.2)).continuousAt
    exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
      (continuousOn_const.mul hh_cont)).aestronglyMeasurable measurableSet_Ioi
  have hF_bd : ∀ p : ℕ × ℕ, ∀ᵐ t ∂μ, ‖F p t‖ ≤ bound p t := fun p ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : y < t)
    have hpy_nn : 0 ≤ h p y := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      positivity
    have hpt_nn : 0 ≤ h p t := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      positivity
    have hpt_le : h p t ≤ h p y := by
      refine setIntegral_mono_on
        (integrableOn_exp_neg_mul_rpow_add (by positivity) (by positivity) hubar (hy.trans ht))
        (integrableOn_exp_neg_mul_rpow_add (by positivity) (by positivity) hubar hy)
        measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hexp : Real.exp (-t * u) ≤ Real.exp (-y * u) := Real.exp_le_exp.mpr (by nlinarith)
      gcongr
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul (c p),
      abs_of_nonneg hpt_nn, abs_mul (c p), abs_of_nonneg hpy_nn]
    calc Real.exp (-x₂ * t) * (|c p| * h p t)
        ≤ Real.exp (-x₂ * t) * (|c p| * h p y) := by gcongr
      _ = |c p| * h p y * Real.exp (-x₂ * t) := by ring
  have hbound_int : Integrable (fun t ↦ ∑' p : ℕ × ℕ, bound p t) μ := by
    simp_rw [show ∀ t, (∑' p : ℕ × ℕ, bound p t) =
        (∑' p : ℕ × ℕ, |c p * h p y|) * Real.exp (-x₂ * t) from fun _ ↦ tsum_mul_right]
    exact (integrableOn_exp_mul_Ioi (a := -x₂) (neg_lt_zero.mpr hx₂) y).const_mul _
  have hF_lim : ∀ᵐ t ∂μ, HasSum (fun p : ℕ × ℕ ↦ F p t)
      (Real.exp (-x₂ * t) * (Real.exp (-γ * T + lamPos * t) *
        tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : y < t)
    have ht_pos : 0 < t := hy.trans ht
    have hIt := (hasSum_tsDensity_n2_n3_integral_term (mul_pos hαPos hT) hβPos0 hβPos1 hlamPos
      (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg ht_pos).2.mul_left (Real.exp (-x₂ * t))
    rw [tsGammaParam_mul_time, show -(T * γ) = -γ * T by ring] at hIt
    refine hIt.congr_fun fun p ↦ ?_
    dsimp only [F]; rw [hc_h_eq t p]
  have hB_raw := hasSum_integral_of_dominated_convergence bound hF_meas hF_bd
    (ae_of_all _ fun t ↦ hsum_abs_cy.mul_right (Real.exp (-x₂ * t))) hbound_int hF_lim
  have hB : HasSum B (Real.exp (-γ * T) * ∫ t in Set.Ioi y, Real.exp ((lamPos - x₂) * t) *
      tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t) := by
    have hcongr_B : ∀ p : ℕ × ℕ, B p = ∫ t, F p t ∂μ := fun p ↦ by
      dsimp only [F, B, μ]
      rw [show (fun t : ℝ ↦ Real.exp (-x₂ * t) * (c p * h p t)) =
          fun t ↦ c p * (Real.exp (-x₂ * t) * h p t) from funext fun _ ↦ by ring,
        integral_const_mul]
    have hcongr_int : (∫ t, Real.exp (-x₂ * t) * (Real.exp (-γ * T + lamPos * t) *
          tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t) ∂μ) =
        Real.exp (-γ * T) * ∫ t in Set.Ioi y, Real.exp ((lamPos - x₂) * t) *
          tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t := by
      dsimp only [μ]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [hcongr_int] at hB_raw
    exact hB_raw.congr_fun hcongr_B
  have hAB := hA.sub hB
  have hS_eq : ∀ p : ℕ × ℕ, S p = A p - B p := fun ⟨n₂, n₃⟩ ↦ by
    have hs := (hasSum_tsOptionCoeff_n1 hnr hubar hx₂ hx₂_lt hy n₂ n₃).mul_left
      (((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
        (aPos * T) ^ n₂ * (aNeg * T) ^ n₃)
    have hA_eq : (((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (aPos * T) ^ n₂ * (aNeg * T) ^ n₃) *
          (x₂ ^ (βPos * n₂) * (ubarLam - x₂) ^ (βNeg * n₃)) = A (n₂, n₃) := by
      dsimp only [A, u₀, v₀]
      rw [show x₂ ^ (βPos * n₂) = (x₂ ^ βPos) ^ n₂ by
          rw [← Real.rpow_natCast (x₂ ^ βPos) n₂, ← Real.rpow_mul hx₂.le, mul_comm βPos],
        show (ubarLam - x₂) ^ (βNeg * n₃) = ((ubarLam - x₂) ^ βNeg) ^ n₃ by
          rw [← Real.rpow_natCast ((ubarLam - x₂) ^ βNeg) n₃, ← Real.rpow_mul hyNeg.le,
            mul_comm βNeg],
        show (-aPos * T * x₂ ^ βPos) ^ n₂ =
          (-1 : ℝ) ^ n₂ * (aPos * T) ^ n₂ * (x₂ ^ βPos) ^ n₂ from by
          rw [show -aPos * T * x₂ ^ βPos = (-1 : ℝ) * (aPos * T) * x₂ ^ βPos by ring,
            mul_pow, mul_pow],
        show (-aNeg * T * (ubarLam - x₂) ^ βNeg) ^ n₃ =
          (-1 : ℝ) ^ n₃ * (aNeg * T) ^ n₃ * ((ubarLam - x₂) ^ βNeg) ^ n₃ from by
          rw [show -aNeg * T * (ubarLam - x₂) ^ βNeg =
            (-1 : ℝ) * (aNeg * T) * (ubarLam - x₂) ^ βNeg by ring, mul_pow, mul_pow],
        pow_add]
      ring
    have hB_eq : (((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (aPos * T) ^ n₂ * (aNeg * T) ^ n₃) *
          ((1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
            ∫ t in Set.Ioi y, Real.exp (-x₂ * t) * h (n₂, n₃) t) = B (n₂, n₃) := by
      dsimp only [B, c, h]; ring
    have hS_term :
        (fun n₁ : ℕ ↦ tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ (-y) x₂) =
        fun n₁ : ℕ ↦ (((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (aPos * T) ^ n₂ * (aNeg * T) ^ n₃) *
          tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ (-y) x₂ := by
      ext n₁; rfl
    dsimp only [S]
    rw [hS_term, hs.tsum_eq, mul_sub, hA_eq, hB_eq]
  have hS : HasSum S (Real.exp (-γ * T) *
      (Real.exp (T * (γ - aPos * x₂ ^ βPos - aNeg * (ubarLam - x₂) ^ βNeg)) -
        ∫ t in Set.Ioi y, Real.exp ((lamPos - x₂) * t) *
          tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t)) := by
    rw [mul_sub]
    exact hAB.congr_fun hS_eq
  exact ⟨hS.summable, hS⟩

/-- Iterated `HasSum` form of the master $x_2$-fiber integration identity over
$\sum_{n_2}\sum_{n_3}\sum_{n_1}$. -/
theorem hasSum_tsOptionSeries_fiber {αPos βPos lamPos αNeg βNeg lamNeg T y x₂ : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hnr : IsNonResonantBetaPair βPos βNeg)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < tsLamSum lamPos lamNeg) (hy : 0 < y) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    HasSum (fun n₂ : ℕ ↦ ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ (-y) x₂)
      (Real.exp (-γ * T) *
        (Real.exp (T * (γ - tsScalePos αPos βPos * x₂ ^ βPos -
            tsScaleNeg αNeg βNeg * (ubarLam - x₂) ^ βNeg)) -
          ∫ t in Set.Ioi y, Real.exp ((lamPos - x₂) * t) *
            tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t)) := by
  obtain ⟨hsum, hhas⟩ := hasSum_tsOptionSeries_n2_n3_fiber hαPos hlamPos hαNeg hlamNeg hT hnr
    hx₂ hx₂_lt hy
  exact hhas.prod_fiberwise fun n₂ ↦ (hsum.prod_factor n₂).hasSum

private lemma integral_Ioi_neg_add_integral_Ioi {g : ℝ → ℝ} (hg : Integrable g) (k : ℝ) :
    (∫ y in Set.Ioi k, g (-y)) + (∫ x in Set.Ioi (-k), g x) = ∫ x, g x := by
  have hneg : ∫ y in Set.Ioi k, g (-y) = ∫ x in Set.Iio (-k), g x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self (Set.indicator (Set.Iio (-k)) g)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio]
    by_cases hy : k < y
    · have hny : -y < -k := neg_lt_neg hy
      simp [hy, hny]
    · have hny : ¬(-y < -k) := fun h ↦ hy (by simpa using neg_lt.mp h)
      simp [hy, hny]
  rw [hneg, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_add (hg.indicator measurableSet_Iio) (hg.indicator measurableSet_Ioi)]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -k := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx
  simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi]
  rcases lt_trichotomy x (-k) with hlt | rfl | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · exact absurd rfl hx
  · simp [not_lt.mpr hgt.le, hgt]

private lemma strike_mul_exp_logForwardMoneyness_sub {S₀ K r q ζ T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) :
    K * Real.exp (logForwardMoneyness S₀ K r q ζ T - (ζ + r) * T) = S₀ * Real.exp (-q * T) := by
  rw [logForwardMoneyness_def,
    show Real.log (S₀ / K) + (r - q + ζ) * T - (ζ + r) * T = Real.log (S₀ / K) + (-q * T)
      by ring,
    Real.exp_add, Real.exp_log (div_pos hS₀ hK)]
  field_simp [hK.ne']

/-! ### Part 2: Proposition 4.3 (CN, $k < 0$), Remark 6 (CN, $k > 0$), and discrepancy witnesses -/

/-- **Proposition 4.3**, `HasSum` form for $k < 0$:
$e^{-r T} - C_{\mathrm{CN}} = e^{(\gamma - r) T} \sum_{n_2, n_3, n_1}
\frac{(-1)^{n_2+n_3}}{n_2!\,n_3!}(a_+ T)^{n_2}(a_- T)^{n_3}\,c_{\bm{n}}(k; \lambda_+)$. -/
theorem hasSum_tsCNPrice_series {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n₂ : ℕ ↦ Real.exp ((γ - r) * T) * ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ k lamPos)
      (Real.exp (-r * T) - tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hf := (hasSum_tsOptionSeries_fiber hαPos hlamPos hαNeg hlamNeg hT hnr hlamPos
    (by rw [tsLamSum_def]; linarith : lamPos < tsLamSum lamPos lamNeg)
    (neg_pos.mpr hk)).mul_left (Real.exp ((γ - r) * T))
  have hsub_zero : γ - tsScalePos αPos βPos * lamPos ^ βPos -
      tsScaleNeg αNeg βNeg * (ubarLam - lamPos) ^ βNeg = 0 := by
    dsimp [γ, ubarLam]
    rw [tsGammaParam_def, tsLamSum_def, add_sub_cancel_left, add_sub_cancel_left, sub_self]
  have hcn := tsCNPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) hS₀ hK hαPos hβPos0.le hβPos1
    hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg hT
  dsimp only [γ, ubarLam, k] at hsub_zero hcn hf ⊢
  have hlim : Real.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) *
        (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg * T) *
          (Real.exp (T * (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg -
              tsScalePos αPos βPos * lamPos ^ βPos -
              tsScaleNeg αNeg βNeg * (tsLamSum lamPos lamNeg - lamPos) ^ βNeg)) -
            ∫ t in Set.Ioi (-logForwardMoneyness S₀ K r q ζ T), Real.exp ((lamPos - lamPos) * t) *
              tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t)) =
      Real.exp (-r * T) - tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
    rw [hsub_zero, mul_zero, Real.exp_zero, sub_self]
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [← mul_assoc, ← Real.exp_add,
      show (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T +
        -tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg * T = -r * T by ring,
      mul_sub, mul_one, ← hcn]
  rw [hlim] at hf
  simpa only [neg_neg] using hf

/-- **Proposition 4.3** (`\label{prop:cn-series-gts}`, `\eqref{eq:cn-series-gts}`),
iterated `tsum` form for $k < 0$. -/
theorem tsCNPrice_eq_tsum_iterated {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) - Real.exp ((γ - r) * T) *
        ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ k lamPos := by
  intro ubarLam γ k
  have htsum := (hasSum_tsCNPrice_series (S₀ := S₀) (K := K) (r := r) (q := q) (ζ := ζ)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk).tsum_eq
  rw [tsum_mul_left] at htsum; linarith

/-- **Remark 6**, `HasSum` form for $k > 0$ with
flipped scale powers `(a_- T)^{n₂} (a_+ T)^{n₃}` alongside flipped coefficients
$c_{\bm{n}}^{\mathrm{flip}}(-k; \lambda_-)$. -/
theorem hasSum_tsCNPrice_pos_moneyness_series
    {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q ζ T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n₂ : ℕ ↦ Real.exp ((γ - r) * T) * ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n₁ n₂ n₃ (-k) lamNeg)
      (tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hflip := (hasSum_tsOptionSeries_fiber hαNeg hlamNeg hαPos hlamPos hT hnr.symm hlamNeg
    (by rw [tsLamSum_def]; linarith : lamNeg < tsLamSum lamNeg lamPos) hk).mul_left
    (Real.exp ((γ - r) * T))
  have hγ_flip : tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos = γ := by
    dsimp [γ]; simp only [tsGammaParam_def, tsScalePos_def, tsScaleNeg_def]; ring
  have hubar_flip : tsLamSum lamNeg lamPos = ubarLam := by
    dsimp [ubarLam]; rw [tsLamSum_def, tsLamSum_def]; ring
  have hsub_zero : tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos -
      tsScalePos αNeg βNeg * lamNeg ^ βNeg -
      tsScaleNeg αPos βPos * (tsLamSum lamNeg lamPos - lamNeg) ^ βPos = 0 := by
    rw [tsGammaParam_def, tsLamSum_def, add_sub_cancel_left, add_sub_cancel_left, sub_self]
  have hf_int := integrable_tsDensity (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos
    (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg
  have hf_tot : ∫ x : ℝ, tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x = 1 := by
    have : IsProbabilityMeasure (tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg) :=
      isProbabilityMeasure_tsMeasure (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos
        (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg
    simpa using (integral_withDensity_tsDensity (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos
      (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg (fun _ : ℝ ↦ (1 : ℝ))).symm
  have hsplit := integral_Ioi_neg_add_integral_Ioi hf_int k
  rw [hf_tot] at hsplit
  have hneg_dens : ∀ t : ℝ,
      tsDensity (αNeg * T) βNeg lamNeg (αPos * T) βPos lamPos t =
        tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg (-t) := fun t ↦
    (tsDensity_neg (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos
      (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg t).symm
  have hcn := tsCNPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) hS₀ hK hαPos hβPos0.le hβPos1
    hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg hT
  have hlim : Real.exp ((γ - r) * T) *
      (Real.exp (-tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos * T) *
        (Real.exp (T * (tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos -
            tsScalePos αNeg βNeg * lamNeg ^ βNeg -
            tsScaleNeg αPos βPos * (tsLamSum lamNeg lamPos - lamNeg) ^ βPos)) -
          ∫ t in Set.Ioi k, Real.exp ((lamNeg - lamNeg) * t) *
            tsDensity (αNeg * T) βNeg lamNeg (αPos * T) βPos lamPos t)) =
      tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
    rw [hsub_zero, mul_zero, Real.exp_zero, hγ_flip]
    simp only [sub_self, zero_mul, Real.exp_zero, one_mul]
    rw [show (∫ t in Set.Ioi k, tsDensity (αNeg * T) βNeg lamNeg (αPos * T) βPos lamPos t) =
        ∫ t in Set.Ioi k, tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg (-t) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hneg_dens t,
      show 1 - ∫ t in Set.Ioi k, tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg (-t) =
        ∫ x in Set.Ioi (-k), tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x by
        linarith,
      ← mul_assoc, ← Real.exp_add,
      show (γ - r) * T + -γ * T = -r * T by ring, ← hcn]
  rw [hlim, hubar_flip] at hflip
  exact hflip

/-- **Remark 6**, iterated `tsum` form for $k > 0$. -/
theorem tsCNPrice_pos_moneyness_eq_tsum_iterated
    {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q ζ T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp ((γ - r) * T) * ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n₁ n₂ n₃ (-k) lamNeg := by
  intro ubarLam γ k
  have htsum := (hasSum_tsCNPrice_pos_moneyness_series (S₀ := S₀) (K := K) (r := r) (q := q)
    (ζ := ζ) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk).tsum_eq
  dsimp only [ubarLam, γ, k] at htsum ⊢
  rw [tsum_mul_left] at htsum
  exact htsum.symm

/-- **Remark 6 discrepancy 1** (`sections/4_option_pricing_ts.tex`, line 528): $k > 0$ holds if and
only if $S_0 \exp((r - q + \zeta) T) > K$, refuting the prose inequality `< K`. -/
theorem logForwardMoneyness_pos_iff {S₀ K r q ζ T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) :
    0 < logForwardMoneyness S₀ K r q ζ T ↔ K < S₀ * Real.exp ((r - q + ζ) * T) := by
  rw [logForwardMoneyness_def, ← div_lt_iff₀' hS₀,
    ← Real.log_lt_log_iff (div_pos hK hS₀) (Real.exp_pos _), Real.log_exp,
    Real.log_div hK.ne' hS₀.ne', Real.log_div hS₀.ne' hK.ne']
  constructor <;> intro h <;> linarith

theorem exists_logForwardMoneyness_pos_spot_gt :
    let S₀ : ℝ := 2; let K : ℝ := 1; let r : ℝ := 0; let q : ℝ := 0; let ζ : ℝ := 0
    let T : ℝ := 1
    0 < logForwardMoneyness S₀ K r q ζ T ∧ ¬ (S₀ * Real.exp ((r - q + ζ) * T) < K) := by
  norm_num [logForwardMoneyness_def, spotLogMoneyness_def]; exact Real.log_pos one_lt_two

/-- **Remark 6 discrepancy 2** (`sections/4_option_pricing_ts.tex`, line 545): keeping unflipped
scale powers `(a_+ T)^{n₂} (a_- T)^{n₃}` alongside flipped coefficients
`tsOptionCoeff βNeg βPos ubarLam n₁ n₂ n₃ (-k) lamNeg` gives a false price when $a_+ \neq a_-$. -/
theorem tsCNPrice_pos_moneyness_ne_source_unflipped :
    let βPos : ℝ := Real.sqrt 2 - 1
    let βNeg : ℝ := Real.sqrt 3 - 1
    let αPos : ℝ := 10 / tsScalePos 1 βPos
    let αNeg : ℝ := 1 / tsScaleNeg 1 βNeg
    let lamPos : ℝ := 2
    let lamNeg : ℝ := 1
    let ζ : ℝ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let K : ℝ := 1
    let r : ℝ := 0
    let q : ℝ := 0
    let T : ℝ := 1
    let S₀ : ℝ := Real.exp (22 - ζ)
    let k : ℝ := logForwardMoneyness S₀ K r q ζ T
    let ubarLam : ℝ := tsLamSum lamPos lamNeg
    let γ : ℝ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let aPos : ℝ := tsScalePos αPos βPos
    let aNeg : ℝ := tsScaleNeg αNeg βNeg
    0 < S₀ ∧ 0 < K ∧ 0 < αPos ∧ 0 < βPos ∧ βPos < 1 ∧ 1 < lamPos ∧
      0 < αNeg ∧ 0 < βNeg ∧ βNeg < 1 ∧ 0 < lamNeg ∧ 0 < T ∧
      IsNonResonantBetaPair βPos βNeg ∧ 0 < k ∧
      tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T ≠
        Real.exp ((γ - r) * T) * ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
            (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ *
            tsOptionCoeff βNeg βPos ubarLam n₁ n₂ n₃ (-k) lamNeg := by
  intro βPos βNeg αPos αNeg lamPos lamNeg ζ K r q T S₀ k ubarLam γ aPos aNeg
  have hdio : IsDiophantineBetaPair βPos βNeg := isDiophantineBetaPair_sqrt_two_sqrt_three
  have hnr : IsNonResonantBetaPair βPos βNeg := hdio.isNonResonant
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hS1 : 0 < tsScalePos 1 βPos := tsScalePos_pos one_pos hβPos0 hβPos1
  have hS2 : 0 < tsScaleNeg 1 βNeg := tsScaleNeg_pos one_pos hβNeg0 hβNeg1
  have hS1' : 0 < tsScaleNeg 1 βPos := tsScaleNeg_pos one_pos hβPos0 hβPos1
  have hS2' : 0 < tsScalePos 1 βNeg := tsScalePos_pos one_pos hβNeg0 hβNeg1
  have hαPos : 0 < αPos := div_pos (by norm_num) hS1
  have hαNeg : 0 < αNeg := div_pos one_pos hS2
  have hk_eq : k = 22 := by
    dsimp [k, S₀, K, r, q, T]; rw [logForwardMoneyness_def, div_one, Real.log_exp]; ring
  refine ⟨Real.exp_pos _, one_pos, hαPos, hβPos0, hβPos1, by norm_num, hαNeg, hβNeg0, hβNeg1,
    one_pos, one_pos, hnr, hk_eq ▸ by norm_num, ?_⟩
  let α'Pos : ℝ := 1 / tsScaleNeg 1 βPos
  let α'Neg : ℝ := 10 / tsScalePos 1 βNeg
  have hα'Pos : 0 < α'Pos := div_pos one_pos hS1'
  have hα'Neg : 0 < α'Neg := div_pos (by norm_num) hS2'
  have hsc_pos : ∀ c b : ℝ, tsScalePos c b = c * tsScalePos 1 b := fun c b ↦ by
    rw [tsScalePos_def, tsScalePos_def]; ring
  have hsc_neg : ∀ c b : ℝ, tsScaleNeg c b = c * tsScaleNeg 1 b := fun c b ↦ by
    rw [tsScaleNeg_def, tsScaleNeg_def]; ring
  have hsn_eq : ∀ c b : ℝ, tsScalePos c b = tsScaleNeg c b := fun c b ↦ by
    rw [tsScalePos_def, tsScaleNeg_def]
  have ha1 : tsScalePos αPos βPos = 10 := by
    dsimp [αPos]; rw [hsc_pos, div_mul_cancel₀ _ hS1.ne']
  have ha2 : tsScaleNeg αNeg βNeg = 1 := by
    dsimp [αNeg]; rw [hsc_neg, div_mul_cancel₀ _ hS2.ne']
  have ha1' : tsScalePos α'Pos βPos = 1 := by
    dsimp [α'Pos]; rw [hsc_pos, hsn_eq 1 βPos, div_mul_cancel₀ _ hS1'.ne']
  have ha2' : tsScaleNeg α'Neg βNeg = 10 := by
    dsimp [α'Neg]; rw [hsc_neg, ← hsn_eq 1 βNeg, div_mul_cancel₀ _ hS2'.ne']
  have haPos_eq : aPos = tsScalePos α'Neg βNeg := by
    dsimp [aPos]; rw [ha1, hsn_eq, ha2']
  have haNeg_eq : aNeg = tsScaleNeg α'Pos βPos := by
    dsimp [aNeg]; rw [ha2, ← hsn_eq, ha1']
  have hterm_eq : ∀ n₁ n₂ n₃ : ℕ,
      ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ *
          tsOptionCoeff βNeg βPos ubarLam n₁ n₂ n₃ (-k) lamNeg =
        tsOptionSeriesTerm α'Neg βNeg α'Pos βPos (tsLamSum lamNeg lamPos) T n₁ n₂ n₃ (-k)
          lamNeg := fun n₁ n₂ n₃ ↦ by
    rw [tsOptionSeriesTerm_def, haPos_eq, haNeg_eq, show tsLamSum lamNeg lamPos = ubarLam by
      dsimp [ubarLam]; rw [tsLamSum_def, tsLamSum_def]; ring]
  simp_rw [hterm_eq]
  have hf' := (hasSum_tsOptionSeries_fiber hα'Neg one_pos hα'Pos (lamNeg := lamPos)
    (by norm_num) one_pos hnr.symm one_pos (by rw [tsLamSum_def]; dsimp [lamNeg, lamPos]; norm_num)
    (show 0 < k by linarith)).tsum_eq
  let γ' := tsGammaParam α'Neg βNeg lamNeg α'Pos βPos lamPos
  let μ' := tsMeasure α'Pos βPos lamPos α'Neg βNeg lamNeg
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_tsMeasure hα'Pos hβPos0.le hβPos1
    (by norm_num) hα'Neg hβNeg0.le hβNeg1 one_pos
  have hf'_eq : (∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
      tsOptionSeriesTerm α'Neg βNeg α'Pos βPos (tsLamSum lamNeg lamPos) T n₁ n₂ n₃ (-k) lamNeg) =
      Real.exp (-γ') * μ'.real (Set.Ioi (-k)) := by
    have hsub0 : tsGammaParam α'Neg βNeg 1 α'Pos βPos lamPos -
        tsScalePos α'Neg βNeg * 1 ^ βNeg -
        tsScaleNeg α'Pos βPos * (tsLamSum 1 lamPos - 1) ^ βPos = 0 := by
      rw [tsGammaParam_def, tsLamSum_def, add_sub_cancel_left, add_sub_cancel_left, sub_self]
    rw [hf', hsub0]
    simp only [mul_one, one_mul, sub_self, mul_zero, zero_mul, Real.exp_zero]
    have hsplit := integral_Ioi_neg_add_integral_Ioi
      (integrable_tsDensity hα'Pos hβPos0.le hβPos1 (by dsimp [lamPos]; norm_num : (0 : ℝ) < lamPos)
        hα'Neg hβNeg0.le hβNeg1 one_pos) k
    have htot : ∫ x : ℝ, tsDensity α'Pos βPos lamPos α'Neg βNeg lamNeg x = 1 := by
      simpa using (integral_withDensity_tsDensity hα'Pos hβPos0.le hβPos1
        (by dsimp [lamPos]; norm_num : (0 : ℝ) < lamPos)
        hα'Neg hβNeg0.le hβNeg1 one_pos (fun _ : ℝ ↦ (1 : ℝ))).symm
    have hneg_d : ∀ t : ℝ,
        tsDensity α'Neg βNeg lamNeg α'Pos βPos lamPos t =
          tsDensity α'Pos βPos lamPos α'Neg βNeg lamNeg (-t) := fun t ↦
      (tsDensity_neg hα'Pos hβPos0.le hβPos1 (by dsimp [lamPos]; norm_num : (0 : ℝ) < lamPos)
        hα'Neg hβNeg0.le hβNeg1 one_pos t).symm
    have hreal : μ'.real (Set.Ioi (-k)) =
        ∫ x in Set.Ioi (-k), tsDensity α'Pos βPos lamPos α'Neg βNeg lamNeg x := by
      rw [← integral_indicator_one measurableSet_Ioi,
        integral_withDensity_tsDensity hα'Pos hβPos0.le hβPos1
          (by dsimp [lamPos]; norm_num : (0 : ℝ) < lamPos) hα'Neg hβNeg0.le hβNeg1 one_pos,
        ← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [Set.indicator_apply, Pi.one_apply, smul_eq_mul]; split_ifs <;> ring)
    rw [show (∫ t in Set.Ioi k, tsDensity α'Neg βNeg 1 α'Pos βPos lamPos t) =
        ∫ t in Set.Ioi k, tsDensity α'Pos βPos lamPos α'Neg βNeg 1 (-t) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simpa [lamNeg] using hneg_d t]
    dsimp only [γ', lamNeg] at htot hreal ⊢
    rw [hreal]
    have hsplit' : 1 - ∫ t in Set.Ioi k, tsDensity α'Pos βPos lamPos α'Neg βNeg 1 (-t) =
        ∫ x in Set.Ioi (-k), tsDensity α'Pos βPos lamPos α'Neg βNeg 1 x := by linarith
    rw [hsplit']
  have hMarkov : μ'.real (Set.Iic (-k)) ≤ Real.exp (-1) := by
    have hexp_int : Integrable (fun x : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * id x)) μ' :=
      integrable_exp_mul_tsMeasure hα'Pos hβPos0.le hβPos1 (by norm_num)
        hα'Neg hβNeg0.le hβNeg1 one_pos (by norm_num) (by norm_num)
    have hmgf : ∫ x, Real.exp ((-1 / 2 : ℝ) * x) ∂μ' ≤ Real.exp 10 := by
      have hm := mgf_tsMeasure hα'Pos hβPos0 hβPos1 (by norm_num : (0 : ℝ) < 2)
        hα'Neg hβNeg0 hβNeg1 one_pos (θ := -1 / 2) (by norm_num) (by norm_num)
      rw [ProbabilityTheory.mgf] at hm
      rw [show (fun x : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * x)) = fun x ↦ Real.exp ((-1 / 2 : ℝ) * id x)
        from rfl, hm, Real.exp_le_exp]
      rw [ha1', ha2']
      have h2_ge : (2 : ℝ) ^ βPos ≤ (2 - (-1 / 2 : ℝ)) ^ βPos :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hβPos0.le
      have hhalf_nn : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ)) ^ βNeg := Real.rpow_nonneg (by norm_num) _
      rw [Real.one_rpow]
      linarith
    have hle_int : Real.exp 11 * μ'.real (Set.Iic (-k)) ≤ ∫ x, Real.exp ((-1 / 2 : ℝ) * x) ∂μ' := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_Iic]
      refine integral_mono ((integrableOn_const (C := Real.exp 11)
        (hs := measure_ne_top μ' (Set.Iic (-k)))).integrable_indicator measurableSet_Iic)
        hexp_int fun x ↦ ?_
      simp only [Set.indicator_apply, Set.mem_Iic]
      split_ifs with hx
      · rw [Real.exp_le_exp, hk_eq] at *; linarith
      · exact (Real.exp_pos _).le
    have hcomb : Real.exp 11 * μ'.real (Set.Iic (-k)) ≤ Real.exp 10 := hle_int.trans hmgf
    calc μ'.real (Set.Iic (-k))
        ≤ Real.exp (-11) * Real.exp 10 := by
          have := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-11)).le
          rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have he1_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hμ'_ge : 1 / 2 < μ'.real (Set.Ioi (-k)) := by
    have hunion : μ' (Set.Iic (-k)) + μ' (Set.Ioi (-k)) = μ' Set.univ := by
      rw [← compl_Iic]; exact measure_add_measure_compl measurableSet_Iic
    have hreal_sum : μ'.real (Set.Iic (-k)) + μ'.real (Set.Ioi (-k)) = 1 := by
      rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top μ' _)
        (measure_ne_top μ' _), hunion, measure_univ, ENNReal.toReal_one]
    linarith
  have h2_pow : (5 / 4 : ℝ) < (2 : ℝ) ^ βPos := by
    have hsq : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h25 : (2 / 5 : ℝ) < βPos := by dsimp [βPos]; linarith
    have hlt5 : (5 / 4 : ℝ) < (2 : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 5),
        ← Real.rpow_mul (by norm_num), show (2 / 5 : ℝ) * 5 = (2 : ℕ) by norm_num,
        Real.rpow_natCast, ← Real.rpow_natCast]
      norm_num
    exact hlt5.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) h25.le)
  have hγ_diff : 2 < γ - γ' := by
    have hγ1 : γ = 10 * (2 : ℝ) ^ βPos + 1 := by
      dsimp [γ, lamPos, lamNeg]; rw [tsGammaParam_def, ha1, ha2, Real.one_rpow, mul_one]
    have hγ2 : γ' = 1 * (2 : ℝ) ^ βPos + 10 := by
      dsimp [γ', lamPos, lamNeg]
      rw [tsGammaParam_def, hsn_eq α'Neg βNeg, ha2', ← hsn_eq α'Pos βPos, ha1',
        Real.one_rpow, mul_one]
      ring
    linarith
  have hexp_diff : 2 < Real.exp (γ - γ') := by
    have := Real.add_one_lt_exp (show γ - γ' ≠ 0 by linarith)
    linarith
  have hcn_le : tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T ≤ 1 := by
    have : IsProbabilityMeasure (tsMeasure (αPos * 1) βPos lamPos (αNeg * 1) βNeg lamNeg) :=
      isProbabilityMeasure_tsMeasure (mul_pos hαPos one_pos) hβPos0.le hβPos1
        (by dsimp [lamPos]; norm_num) (mul_pos hαNeg one_pos) hβNeg0.le hβNeg1 one_pos
    have hm_cn : Measurable fun x : ℝ ↦
        cnCallPayoff K (S₀ * Real.exp ((0 - q + ζ) * 1 + x)) := by
      simp only [cnCallPayoff_def]
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
        measurable_const
    rw [tsCNPrice_def]
    simp only [r, T, neg_zero, zero_mul, Real.exp_zero, one_mul]
    calc ∫ x, cnCallPayoff K (S₀ * Real.exp ((0 - q + ζ) * 1 + x))
          ∂tsMeasure (αPos * 1) βPos lamPos (αNeg * 1) βNeg lamNeg
        ≤ ∫ _, (1 : ℝ) ∂tsMeasure (αPos * 1) βPos lamPos (αNeg * 1) βNeg lamNeg := by
          refine integral_mono (Integrable.of_bound hm_cn.aestronglyMeasurable 1
              (ae_of_all _ fun x ↦ by simp [cnCallPayoff_def]; split_ifs <;> norm_num))
            (integrable_const 1) fun x ↦ by simp [cnCallPayoff_def]; split_ifs <;> norm_num
      _ = 1 := by
        rw [integral_const, smul_eq_mul, mul_one, probReal_univ]
  rw [hf'_eq]
  simp only [r, T, sub_zero, mul_one]
  rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  intro heq
  have hbig : 1 < Real.exp (γ - γ') * μ'.real (Set.Ioi (-k)) := by nlinarith
  linarith

/-! ### Part 3: Appendix B.4, Proposition 4.4 (AN, $k < 0$), and Remark 7 (AN, $k > 0$) -/

/-- **Appendix B.4**, triple-series form: under Assumption 2
($\lambda_+ > 1$), the `(P4)` AN residue series sums unconditionally over $\mathbb{N}^3$ to
$K e^{k - (\zeta + r) T}$ (disproving `K e^{k + (\zeta - r) T}` in line 310). -/
theorem hasSum_tsOption_AN_S4_triple {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hlamPos : 1 < lamPos) (hβNeg0 : 0 < βNeg) (hlamNeg : 0 < lamNeg)
    (ζ : ℝ) (hζ : ζ = tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) :
    let k := logForwardMoneyness S₀ K r q ζ T
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    HasSum (fun n : ℕ × ℕ × ℕ ↦ K * Real.exp k *
        tsOptionS4Term αPos βPos αNeg βNeg (lamPos - 1) (tsLamSum lamPos lamNeg) γ r T
          n.1 n.2.1 n.2.2)
      (K * Real.exp (k - (ζ + r) * T)) := by
  intro k γ
  have hdiff : tsLamSum lamPos lamNeg - (lamPos - 1) = lamNeg + 1 := by
    rw [tsLamSum_def]; ring
  have hs := (hasSum_tsOptionS4Term_triple (αPos := αPos) (βPos := βPos) (αNeg := αNeg)
    (γ := γ) (r := r) (T := T) hβNeg0.le (sub_pos.mpr hlamPos) (by linarith) hdiff).mul_left
    (K * Real.exp k)
  have hlim : (K * Real.exp k) * Real.exp ((γ - r - tsScalePos αPos βPos * (lamPos - 1) ^ βPos -
        tsScaleNeg αNeg βNeg * (lamNeg + 1) ^ βNeg) * T) =
      K * Real.exp (k - (ζ + r) * T) := by
    have hγζ : γ - r - tsScalePos αPos βPos * (lamPos - 1) ^ βPos -
        tsScaleNeg αNeg βNeg * (lamNeg + 1) ^ βNeg = -(ζ + r) := by
      rw [hζ, tsCompensator_def]; dsimp [γ]; rw [tsGammaParam_def]; ring
    rw [hγζ, mul_assoc, ← Real.exp_add]; congr 2; ring
  rwa [hlim] at hs

/-- **Appendix B.4**, iterated `HasSum` form. -/
theorem hasSum_tsOption_AN_S4_iterated {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hlamPos : 1 < lamPos) (hβNeg0 : 0 < βNeg) (hlamNeg : 0 < lamNeg)
    (ζ : ℝ) (hζ : ζ = tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) :
    let k := logForwardMoneyness S₀ K r q ζ T
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    HasSum (fun n₂ : ℕ ↦ ∑' n₃ : ℕ, ∑' n₁ : ℕ, K * Real.exp k *
        tsOptionS4Term αPos βPos αNeg βNeg (lamPos - 1) (tsLamSum lamPos lamNeg) γ r T
          n₁ n₂ n₃)
      (K * Real.exp (k - (ζ + r) * T)) := by
  intro k γ
  have h3 := hasSum_tsOption_AN_S4_triple (S₀ := S₀) (K := K) (r := r) (q := q) (T := T)
    hlamPos hβNeg0 hlamNeg ζ hζ
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × ℕ × ℕ :=
    ⟨fun p ↦ (p.2.2, p.1, p.2.1), fun n ↦ (n.2.1, (n.2.2, n.1)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have h3e : HasSum (fun p : ℕ × (ℕ × ℕ) ↦ K * Real.exp k *
      tsOptionS4Term αPos βPos αNeg βNeg (lamPos - 1) (tsLamSum lamPos lamNeg) γ r T
        p.2.2 p.1 p.2.1) (K * Real.exp (k - (ζ + r) * T)) := e.hasSum_iff.mpr h3
  refine (h3e.prod_fiberwise fun n₂ ↦ (h3e.summable.prod_factor n₂).hasSum).congr_fun fun n₂ ↦ ?_
  exact ((h3e.summable.prod_factor n₂).tsum_prod' fun n₃ ↦
    (h3e.summable.prod_factor n₂).prod_factor n₃).symm

/-- **Appendix B.4 discrepancy** (`sections/10_appendix.tex`, line 310, `arXiv:2510.01211v1`):
the residue series $S_4^{\mathrm{AN}}$ evaluates to $K e^{k - (\zeta + r) T}$ rather than
$K e^{k + (\zeta - r) T}$ whenever $K > 0$, $T > 0$, and $\zeta \neq 0$. -/
theorem tsOption_AN_S4_ne_source_plus_zeta :
    let αPos : ℝ := 10; let βPos : ℝ := 1 / 2; let lamPos : ℝ := 2
    let αNeg : ℝ := 1; let βNeg : ℝ := 1 / 2; let lamNeg : ℝ := 1
    let ζ : ℝ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let K : ℝ := 1; let S₀ : ℝ := 1; let r : ℝ := 0; let q : ℝ := 0; let T : ℝ := 1
    let k : ℝ := logForwardMoneyness S₀ K r q ζ T
    K * Real.exp (k - (ζ + r) * T) ≠ K * Real.exp (k + (ζ - r) * T) := by
  intro αPos βPos lamPos αNeg βNeg lamNeg ζ K S₀ r q T k heq
  have haPos : 0 < tsScalePos αPos βPos :=
    tsScalePos_pos (by norm_num) (by norm_num) (by norm_num)
  have haNeg : 0 < tsScaleNeg αNeg βNeg :=
    tsScaleNeg_pos (by norm_num) (by norm_num) (by norm_num)
  have ha10 : tsScalePos αPos βPos = 10 * tsScaleNeg αNeg βNeg := by
    simp only [tsScalePos_def, tsScaleNeg_def, αPos, αNeg, βPos, βNeg]; ring
  have h1_lt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
  have hζ_neg : ζ < 0 := by
    dsimp [ζ]; rw [tsCompensator_def, ha10]
    simp only [lamPos, lamNeg, βPos, βNeg, show (2 : ℝ) - 1 = 1 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.one_rpow]
    nlinarith
  have h2 := congrArg Real.log (mul_left_cancel₀ (one_ne_zero : K ≠ 0) heq)
  rw [Real.log_exp, Real.log_exp] at h2
  dsimp [r, T] at h2
  linarith

/-- **Proposition 4.4**, `HasSum` form for $k < 0$ and
$\lambda_+ > 1$:
$K e^{k - (\zeta + r) T} - C_{\mathrm{AN}} = K e^{k + (\gamma - r) T} \sum_{n_2, n_3, n_1}
\frac{(-1)^{n_2+n_3}}{n_2!\,n_3!}(a_+ T)^{n_2}(a_- T)^{n_3}\,c_{\bm{n}}(k; \lambda_+ - 1)$. -/
theorem hasSum_tsANPrice_series {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n₂ : ℕ ↦ K * Real.exp (k + (γ - r) * T) * ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ k (lamPos - 1))
      (K * Real.exp (k - (ζ + r) * T) -
        tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hf := (hasSum_tsOptionSeries_fiber hαPos (zero_lt_one.trans hlamPos) hαNeg hlamNeg hT hnr
    (sub_pos.mpr hlamPos) (by rw [tsLamSum_def]; linarith)
    (neg_pos.mpr hk)).mul_left (K * Real.exp (k + (γ - r) * T))
  have hsub_ζ : γ - tsScalePos αPos βPos * (lamPos - 1) ^ βPos -
      tsScaleNeg αNeg βNeg * (ubarLam - (lamPos - 1)) ^ βNeg = -ζ := by
    dsimp [γ, ζ, ubarLam]
    rw [tsGammaParam_def, tsCompensator_def, tsLamSum_def,
      show lamPos + lamNeg - (lamPos - 1) = lamNeg + 1 by ring]
    ring
  have han := tsANPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) hS₀ hK hαPos hβPos0.le hβPos1
    hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg hT
  have hlim : K * Real.exp (k + (γ - r) * T) * (Real.exp (-γ * T) *
        (Real.exp (T * (γ - tsScalePos αPos βPos * (lamPos - 1) ^ βPos -
            tsScaleNeg αNeg βNeg * (ubarLam - (lamPos - 1)) ^ βNeg)) -
          ∫ t in Set.Ioi (-k), Real.exp ((lamPos - (lamPos - 1)) * t) *
            tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t)) =
      K * Real.exp (k - (ζ + r) * T) -
        tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
    rw [hsub_ζ, show (lamPos - (lamPos - 1) : ℝ) = 1 by ring, ← mul_assoc,
      show K * Real.exp (k + (γ - r) * T) * Real.exp (-γ * T) = K * Real.exp (k - r * T) by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
      mul_sub, mul_assoc K (Real.exp (k - r * T)) (Real.exp (T * (-ζ))), ← Real.exp_add,
      show k - r * T + T * (-ζ) = k - (ζ + r) * T by ring]
    simp only [one_mul]
    dsimp only [k]
    rw [← han]
  rw [hlim] at hf
  simpa only [neg_neg] using hf

/-- **Proposition 4.4**, iterated `tsum` form for $k < 0$ and
$\lambda_+ > 1$. -/
theorem tsANPrice_eq_tsum_iterated {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (k - (ζ + r) * T) - K * Real.exp (k + (γ - r) * T) *
        ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ k (lamPos - 1) := by
  intro ubarLam γ ζ k
  have htsum := (hasSum_tsANPrice_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk).tsum_eq
  rw [tsum_mul_left] at htsum; linarith

/-- **Remark 7**, `HasSum` form for $k > 0$ and
$\lambda_+ > 1$, with flipped scale powers `(a_- T)^{n₂} (a_+ T)^{n₃}` alongside flipped
coefficients $c_{\bm{n}}^{\mathrm{flip}}(-k; \lambda_- + 1)$. -/
theorem hasSum_tsANPrice_pos_moneyness_series
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n₂ : ℕ ↦ K * Real.exp (k + (γ - r) * T) * ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n₁ n₂ n₃ (-k) (lamNeg + 1))
      (tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hlamPos0 : 0 < lamPos := zero_lt_one.trans hlamPos
  have hflip := (hasSum_tsOptionSeries_fiber hαNeg hlamNeg hαPos hlamPos0 hT hnr.symm
    (by linarith : 0 < lamNeg + 1) (by rw [tsLamSum_def]; linarith) hk).mul_left
    (K * Real.exp (k + (γ - r) * T))
  have hγ_flip : tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos = γ := by
    dsimp [γ]; simp only [tsGammaParam_def, tsScalePos_def, tsScaleNeg_def]; ring
  have hubar_flip : tsLamSum lamNeg lamPos = ubarLam := by
    dsimp [ubarLam]; rw [tsLamSum_def, tsLamSum_def]; ring
  have hsub_ζ : tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos -
      tsScalePos αNeg βNeg * (lamNeg + 1) ^ βNeg -
      tsScaleNeg αPos βPos * (tsLamSum lamNeg lamPos - (lamNeg + 1)) ^ βPos = -ζ := by
    rw [tsGammaParam_def, tsLamSum_def, tsScalePos_def, tsScaleNeg_def]
    dsimp [ζ]
    rw [tsCompensator_def, tsScalePos_def, tsScaleNeg_def,
      show lamNeg + lamPos - (lamNeg + 1) = lamPos - 1 by ring]
    ring
  obtain ⟨hexp_int, hexp_val⟩ := integrable_and_integral_exp_tsMeasure (mul_pos hαPos hT)
    hβPos0 hβPos1 hlamPos.le (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg
  have hg_int : Integrable (fun x : ℝ ↦
      Real.exp x * tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x) := by
    rw [tsMeasure_eq_withDensity (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos0
        (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg,
      integrable_withDensity_iff (measurable_tsDensity _ _ _ _ _ _).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hexp_int
    refine hexp_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (tsDensity_nonneg (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos0
      (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg x), mul_comm]
  have hg_tot : ∫ x : ℝ, Real.exp x *
      tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x = Real.exp (-ζ * T) := by
    rw [integral_withDensity_tsDensity (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos0
        (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg] at hexp_val
    rw [tsCompensator_mul_time,
      show -(T * tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) = -ζ * T by
        dsimp [ζ]; ring] at hexp_val
    refine (integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [smul_eq_mul, mul_comm])).symm.trans hexp_val
  have hsplit := integral_Ioi_neg_add_integral_Ioi hg_int k
  rw [hg_tot] at hsplit
  have hneg_d : ∀ t : ℝ,
      Real.exp ((lamNeg - (lamNeg + 1)) * t) *
          tsDensity (αNeg * T) βNeg lamNeg (αPos * T) βPos lamPos t =
        Real.exp (-t) * tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg (-t) := fun t ↦ by
    rw [show lamNeg - (lamNeg + 1) = (-1 : ℝ) by ring, neg_one_mul,
      tsDensity_neg (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos0
        (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg t]
  have han := tsANPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) hS₀ hK hαPos hβPos0.le hβPos1
    hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg hT
  have hlim : K * Real.exp (k + (γ - r) * T) *
      (Real.exp (-tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos * T) *
        (Real.exp (T * (tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos -
            tsScalePos αNeg βNeg * (lamNeg + 1) ^ βNeg -
            tsScaleNeg αPos βPos * (tsLamSum lamNeg lamPos - (lamNeg + 1)) ^ βPos)) -
          ∫ t in Set.Ioi k, Real.exp ((lamNeg - (lamNeg + 1)) * t) *
            tsDensity (αNeg * T) βNeg lamNeg (αPos * T) βPos lamPos t)) =
      tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
    rw [hsub_ζ, hγ_flip, ← mul_assoc,
      show K * Real.exp (k + (γ - r) * T) * Real.exp (-γ * T) = K * Real.exp (k - r * T) by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
      show T * (-ζ) = -ζ * T by ring,
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hneg_d t,
      show Real.exp (-ζ * T) -
          ∫ t in Set.Ioi k, Real.exp (-t) *
            tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg (-t) =
        ∫ x in Set.Ioi (-k), Real.exp x *
          tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x by linarith]
    dsimp only [k]
    rw [← han]
  rw [hlim, hubar_flip] at hflip
  exact hflip

/-- **Remark 7**, source cancellation form for $k > 0$:
$\widetilde{C}_{\mathrm{AN}} = S_0 e^{-q T} - K e^{k - (\zeta + r) T} +
K e^{k + (\gamma - r) T} \sum_{n_2, n_3, n_1} \cdots$. -/
theorem tsANPrice_pos_moneyness_eq_tsum_iterated_sub
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg; let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      S₀ * Real.exp (-q * T) - K * Real.exp (k - (ζ + r) * T) +
        K * Real.exp (k + (γ - r) * T) * ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n₁ n₂ n₃ (-k) (lamNeg + 1) := by
  intro ubarLam γ ζ k
  have htsum := (hasSum_tsANPrice_pos_moneyness_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk).tsum_eq
  dsimp only [ubarLam, γ, ζ, k] at htsum ⊢
  rw [tsum_mul_left] at htsum
  rw [strike_mul_exp_logForwardMoneyness_sub hS₀ hK, sub_self, zero_add]
  exact htsum.symm

/-- **Remark 7**, simplified `tsum` form for $k > 0$
(since $S_0 e^{-q T} = K e^{k - (\zeta + r) T}$). -/
theorem tsANPrice_pos_moneyness_eq_tsum_iterated
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (k + (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) *
        ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          tsOptionSeriesTerm αNeg βNeg αPos βPos (tsLamSum lamPos lamNeg) T n₁ n₂ n₃ (-k)
            (lamNeg + 1) := by
  intro ζ k
  have h := tsANPrice_pos_moneyness_eq_tsum_iterated_sub hS₀ hK hαPos hlamPos hαNeg hlamNeg
    hT hnr hk
  dsimp only [ζ, k] at h ⊢
  rw [strike_mul_exp_logForwardMoneyness_sub hS₀ hK, sub_self, zero_add] at h
  exact h

/-! ### Part 4: Proposition 4.5 (EUR, $k < 0$ and $k > 0$) and sign discrepancy -/

private lemma sub_tsum_tsOptionSeries_eq {αPos βPos lamPos αNeg βNeg lamNeg T y x₁ x₂ : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hnr : IsNonResonantBetaPair βPos βNeg)
    (hx₁ : 0 < x₁) (hx₁_lt : x₁ < tsLamSum lamPos lamNeg)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < tsLamSum lamPos lamNeg) (hy : 0 < y) (k_exp : ℝ) (n₂ : ℕ) :
    let ubarLam := tsLamSum lamPos lamNeg
    k_exp * (∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ (-y) x₁) -
      (∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ (-y) x₂) =
      ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
          (k_exp * tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ (-y) x₁ -
            tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ (-y) x₂) := by
  intro ubarLam
  have hubar : 0 < ubarLam := tsLamSum_pos hlamPos hlamNeg
  have hsum1 : Summable fun n₃ : ℕ ↦ k_exp * ∑' n₁ : ℕ,
      tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ (-y) x₁ :=
    ((hasSum_tsOptionSeries_n2_n3_fiber hαPos hlamPos hαNeg hlamNeg hT hnr
      hx₁ hx₁_lt hy).1.prod_factor n₂).mul_left k_exp
  have hsum2 : Summable fun n₃ : ℕ ↦ ∑' n₁ : ℕ,
      tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n₁ n₂ n₃ (-y) x₂ :=
    (hasSum_tsOptionSeries_n2_n3_fiber hαPos hlamPos hαNeg hlamNeg hT hnr
      hx₂ hx₂_lt hy).1.prod_factor n₂
  rw [← tsum_mul_left]
  refine (hsum1.tsum_sub hsum2).symm.trans (tsum_congr fun n₃ ↦ ?_)
  have hn1 := ((hasSum_tsOptionCoeff_n1 hnr hubar hx₁ hx₁_lt hy n₂ n₃).summable.mul_left
    (k_exp * (((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
      (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃)))
  have hn2 := ((hasSum_tsOptionCoeff_n1 hnr hubar hx₂ hx₂_lt hy n₂ n₃).summable.mul_left
    (((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
      (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃))
  rw [← tsum_mul_left]
  refine ((hn1.congr fun n₁ ↦ by rw [tsOptionSeriesTerm_def]; ring).tsum_sub
    (hn2.congr fun n₁ ↦ by rw [tsOptionSeriesTerm_def])).symm.trans (tsum_congr fun n₁ ↦ ?_)
  rw [tsOptionSeriesTerm_def, tsOptionSeriesTerm_def]; ring

/-- **Proposition 4.5**, `HasSum` form for $k < 0$ and
$\lambda_+ > 1$ (with the corrected `- e^{\gamma T}` sign):
$K e^{-r T}(e^{k - \zeta T} - 1) - C_{\mathrm{EUR}} = K e^{(\gamma - r) T} \sum_{n_2, n_3, n_1}
\frac{(-1)^{n_2+n_3}}{n_2!\,n_3!}(a_+ T)^{n_2}(a_- T)^{n_3}\,c_{\mathrm{EUR},\bm{n}}(k;\lambda_+)$.
-/
theorem hasSum_tsEURPrice_series {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n₂ : ℕ ↦ K * Real.exp ((γ - r) * T) * ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
          tsOptionEURCoeff βPos βNeg ubarLam n₁ n₂ n₃ k lamPos)
      (K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1) -
        tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have han := hasSum_tsANPrice_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk
  have hcn := (hasSum_tsCNPrice_series (S₀ := S₀) (K := K) (r := r) (q := q) (ζ := ζ)
    hS₀ hK hαPos (zero_lt_one.trans hlamPos) hαNeg hlamNeg hT hnr hk).mul_left K
  have hdiff := han.sub hcn
  have heq_lim : (K * Real.exp (k - (ζ + r) * T) -
        tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) -
      K * (Real.exp (-r * T) - tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1) -
        tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
    rw [tsEURPrice_eq_tsANPrice_sub hαPos hβPos0 hβPos1 hlamPos.le hαNeg hβNeg0 hβNeg1 hlamNeg hT,
      show Real.exp (k - (ζ + r) * T) = Real.exp (-r * T) * Real.exp (k - ζ * T) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [heq_lim] at hdiff
  dsimp only [ubarLam, γ, ζ, k] at hdiff ⊢
  refine hdiff.congr_fun fun n₂ ↦ ?_
  have hs := sub_tsum_tsOptionSeries_eq hαPos (zero_lt_one.trans hlamPos) hαNeg hlamNeg hT hnr
    (sub_pos.mpr hlamPos) (by rw [tsLamSum_def]; linarith)
    (zero_lt_one.trans hlamPos) (by rw [tsLamSum_def]; linarith) (neg_pos.mpr hk)
    (Real.exp (logForwardMoneyness S₀ K r q
      (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T)) n₂
  simp only [neg_neg, ← tsOptionEURCoeff_def] at hs
  have hexp_split : Real.exp (logForwardMoneyness S₀ K r q
        (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T +
        (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) =
      Real.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) *
        Real.exp (logForwardMoneyness S₀ K r q
          (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hs, hexp_split]
  ring

/-- **Proposition 4.5** (`\label{prop:eur-series-gts}`, `\eqref{eur-series-gts}`), corrected
iterated `tsum` form for $k < 0$ and $\lambda_+ > 1$:
$C_{\mathrm{EUR}} = K e^{-r T}\bigl(e^{k - \zeta T} - 1 - e^{\gamma T} \sum_{n_2, n_3, n_1}
\frac{(-1)^{n_2+n_3}}{n_2!\,n_3!}(a_+ T)^{n_2}(a_- T)^{n_3}\,
c_{\mathrm{EUR},\bm{n}}(k;\lambda_+)\bigr)$. -/
theorem tsEURPrice_eq_tsum_iterated {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 - Real.exp (γ * T) *
        ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
            (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
            tsOptionEURCoeff βPos βNeg ubarLam n₁ n₂ n₃ k lamPos) := by
  intro ubarLam γ ζ k
  have htsum := (hasSum_tsEURPrice_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk).tsum_eq
  rw [tsum_mul_left] at htsum
  have hexp_eq : K * Real.exp ((γ - r) * T) = K * Real.exp (-r * T) * Real.exp (γ * T) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hexp_eq] at htsum
  linarith

/-- Positive-moneyness ($k > 0$) European call series expansion (`HasSum` form), obtained by
combining Remarks 6 and 7. -/
theorem hasSum_tsEURPrice_pos_moneyness_series
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n₂ : ℕ ↦ K * Real.exp ((γ - r) * T) * ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (tsScaleNeg αNeg βNeg * T) ^ n₂ * (tsScalePos αPos βPos * T) ^ n₃ *
          (Real.exp k * tsOptionCoeff βNeg βPos ubarLam n₁ n₂ n₃ (-k) (lamNeg + 1) -
            tsOptionCoeff βNeg βPos ubarLam n₁ n₂ n₃ (-k) lamNeg))
      (tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hlamPos0 : 0 < lamPos := zero_lt_one.trans hlamPos
  have han := hasSum_tsANPrice_pos_moneyness_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk
  have hcn := (hasSum_tsCNPrice_pos_moneyness_series (S₀ := S₀) (K := K) (r := r) (q := q)
    (ζ := ζ) hS₀ hK hαPos hlamPos0 hαNeg hlamNeg hT hnr hk).mul_left K
  have hdiff := han.sub hcn
  rw [← tsEURPrice_eq_tsANPrice_sub hαPos hβPos0 hβPos1 hlamPos.le hαNeg hβNeg0 hβNeg1
    hlamNeg hT] at hdiff
  dsimp only [ubarLam, γ, ζ, k] at hdiff ⊢
  refine hdiff.congr_fun fun n₂ ↦ ?_
  have hs := sub_tsum_tsOptionSeries_eq hαNeg hlamNeg hαPos hlamPos0 hT hnr.symm
    (by linarith : 0 < lamNeg + 1) (by rw [tsLamSum_def]; linarith)
    hlamNeg (by rw [tsLamSum_def]; linarith) hk
    (Real.exp (logForwardMoneyness S₀ K r q
      (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T)) n₂
  rw [show tsLamSum lamNeg lamPos = tsLamSum lamPos lamNeg by
    rw [tsLamSum_def, tsLamSum_def]; ring] at hs
  rw [show tsScalePos αNeg βNeg = tsScaleNeg αNeg βNeg by
        rw [tsScalePos_def, tsScaleNeg_def],
      show tsScaleNeg αPos βPos = tsScalePos αPos βPos by
        rw [tsScaleNeg_def, tsScalePos_def]] at hs
  have hexp_split : Real.exp (logForwardMoneyness S₀ K r q
        (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T +
        (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) =
      Real.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) *
        Real.exp (logForwardMoneyness S₀ K r q
          (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hs, hexp_split]
  ring

/-- Positive-moneyness ($k > 0$) European call series expansion (`tsum` form). -/
theorem tsEURPrice_pos_moneyness_eq_tsum_iterated
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hnr : IsNonResonantBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp ((γ - r) * T) * ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (tsScaleNeg αNeg βNeg * T) ^ n₂ * (tsScalePos αPos βPos * T) ^ n₃ *
          (Real.exp k * tsOptionCoeff βNeg βPos ubarLam n₁ n₂ n₃ (-k) (lamNeg + 1) -
            tsOptionCoeff βNeg βPos ubarLam n₁ n₂ n₃ (-k) lamNeg) := by
  intro ubarLam γ ζ k
  have htsum := (hasSum_tsEURPrice_pos_moneyness_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk).tsum_eq
  dsimp only [ubarLam, γ, ζ, k] at htsum ⊢
  rw [tsum_mul_left] at htsum
  exact htsum.symm

/-- **Proposition 4.5 sign discrepancy** (`sections/4_option_pricing_ts.tex`,
`\eqref{eur-series-gts}`, line 708, `arXiv:2510.01211v1`): replacing `- e^{\gamma T}` by
`+ e^{\gamma T}` fails even with the true `tsOptionEURCoeff` coefficients, because
$C_{\mathrm{EUR}} \ge 0$ while $K e^{-r T}(e^{k - \zeta T} - 1) < 0$ for $k < 0$ and
$S_0 e^{-q T} < K e^{-r T}$. -/
theorem tsEURPrice_eq_tsum_iterated_ne_source_plus_sign :
    let αPos : ℝ := 1; let βPos : ℝ := Real.sqrt 2 - 1; let lamPos : ℝ := 2
    let αNeg : ℝ := 1; let βNeg : ℝ := Real.sqrt 3 - 1; let lamNeg : ℝ := 1
    let ζ : ℝ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let K : ℝ := 1; let r : ℝ := 0; let q : ℝ := 0; let T : ℝ := 1
    let S₀ : ℝ := Real.exp (-1 - |ζ|)
    let k : ℝ := logForwardMoneyness S₀ K r q ζ T
    let ubarLam : ℝ := tsLamSum lamPos lamNeg
    let γ : ℝ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    0 < S₀ ∧ 0 < K ∧ 0 < αPos ∧ 0 < βPos ∧ βPos < 1 ∧ 1 < lamPos ∧
      0 < αNeg ∧ 0 < βNeg ∧ βNeg < 1 ∧ 0 < lamNeg ∧ 0 < T ∧
      IsNonResonantBetaPair βPos βNeg ∧ k < 0 ∧
      tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T ≠
        K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 + Real.exp (γ * T) *
          ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
            ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
              (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
              tsOptionEURCoeff βPos βNeg ubarLam n₁ n₂ n₃ k lamPos) := by
  intro αPos βPos lamPos αNeg βNeg lamNeg ζ K r q T S₀ k ubarLam γ
  have hnr : IsNonResonantBetaPair βPos βNeg :=
    isDiophantineBetaPair_sqrt_two_sqrt_three.isNonResonant
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have hk_eq : k = -1 - |ζ| + ζ := by
    dsimp [k, S₀, K, r, q, T]; rw [logForwardMoneyness_def, div_one, Real.log_exp]; ring
  have hk_neg : k < 0 := by linarith [le_abs_self ζ]
  refine ⟨Real.exp_pos _, one_pos, one_pos, hβPos0, hβPos1, by norm_num, one_pos, hβNeg0,
    hβNeg1, one_pos, one_pos, hnr, hk_neg, ?_⟩
  have htrue := tsEURPrice_eq_tsum_iterated (S₀ := S₀) (K := K) (r := r) (q := q)
    (Real.exp_pos _) one_pos one_pos (by norm_num) one_pos one_pos one_pos hnr hk_neg
  have heur_nn : 0 ≤ tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
    rw [tsEURPrice_def]
    refine mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x ↦ ?_)
    rw [eurCallPayoff_eq_max]; exact le_max_right _ _
  have hlhs_neg : K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1) < 0 := by
    dsimp only [K, r, T]
    simp only [neg_zero, Real.exp_zero, one_mul, mul_one]
    have hlt1 : Real.exp (k - ζ) < 1 := Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg ζ])
    linarith
  intro hfalse
  dsimp only [ζ, k, ubarLam, γ] at htrue hfalse hlhs_neg heur_nn
  dsimp only [αPos, αNeg, lamPos, lamNeg, K, r, q, T] at htrue hfalse hlhs_neg heur_nn
  simp only [neg_zero, Real.exp_zero, one_mul, mul_one] at htrue hfalse hlhs_neg
  linarith

end Papers.arxiv_2510_01211
