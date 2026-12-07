module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.PricingFramework

import PaperLib.Analysis.Bochner.LevyInversion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Appendix D: Change of Numéraire and Gil–Peláez Inversion Formula

Formalization of Appendix D (`sections/10_appendix.tex`, lines 401–432) of Agazzotti and
Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms:

- `tiltedMeasure`, `isProbabilityMeasure_tiltedMeasure`, `tiltedMeasure_tsMeasure_eq`: Esscher /
  stock-numéraire tilted probability measure $\widetilde{\mathbb{P}}$.
- `tsEURPrice_eq_numeraire_decomp`: Eq. `(D.1)` numéraire decomposition
  $C_{\mathrm{Eur}} = S_0 e^{-q T}\,\widetilde{\mathbb{P}}(S_T > K) -
  K e^{-r T}\,\mathbb{P}(S_T > K)$.
- `charFun_tiltedMeasure`: Eq. `(D.4)` $\widetilde{\varphi}(u) = M(1 + \mathrm{i} u) / M(1)$.
- `measureReal_Ioi_eq_gilPelaez`, `tsMeasure_real_Ioi_eq_gilPelaez`,
  `tilted_tsMeasure_real_Ioi_eq_gilPelaez`, `tsEURPrice_eq_gilPelaez`: general Gil–Peláez
  survival formula and risk-neutral / stock-numéraire European call pricing formula `(D.3)`.

## Formalization Notes

- In `sections/10_appendix.tex` (`(D.3)`, lines 419–424, `arXiv:2510.01211v2`), the displayed
  Gil–Peláez integrands omit $\mathrm{Re}(\cdot)$ and print $\log(K / S_T)$ rather than
  $\log(K / S_0)$ (plus the missing $e^{-q T}$ factor when $q \ne 0$ in `(D.1)`–`(D.2)`).
  Without $\mathrm{Re}$, the complex integrand is never Lebesgue integrable on $(0, \infty)$
  (`not_integrableOn_gilPelaez_complex`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-- Esscher / stock-numéraire tilted measure $\mathrm{d}\widetilde{\mu}(x) =
(e^x / c)\,\mathrm{d}\mu(x)$. -/
def tiltedMeasure (μ : Measure ℝ) (c : ℝ) : Measure ℝ :=
  μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp x / c)
theorem tiltedMeasure_def (μ : Measure ℝ) (c : ℝ) :
    tiltedMeasure μ c = μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp x / c) := by
  delta tiltedMeasure; rfl

/-- The Esscher-tilted measure `tiltedMeasure μ c` is a probability measure when
$\int e^x\,\mathrm{d}\mu(x) = c > 0$. -/
theorem isProbabilityMeasure_tiltedMeasure {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (hint : Integrable Real.exp μ) (hval : ∫ x, Real.exp x ∂μ = c) :
    IsProbabilityMeasure (tiltedMeasure μ c) := by
  refine ⟨?_⟩
  rw [tiltedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const c)
      (ae_of_all _ fun _ ↦ div_nonneg (Real.exp_nonneg _) hc.le),
    integral_div, hval, div_self hc.ne', ENNReal.ofReal_one]

/-- Survival measure `(tiltedMeasure μ c).real (Set.Ioi b)` equals
$c^{-1} \int_{(b, \infty)} e^x\,\mathrm{d}\mu(x)$. -/
theorem tiltedMeasure_real_Ioi {μ : Measure ℝ} {c b : ℝ} (hc : 0 < c)
    (hint : Integrable Real.exp μ) :
    (tiltedMeasure μ c).real (Set.Ioi b) = c⁻¹ * ∫ x in Set.Ioi b, Real.exp x ∂μ := by
  rw [tiltedMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const c).integrableOn
      (ae_of_all _ fun _ ↦ div_nonneg (Real.exp_nonneg _) hc.le),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      div_nonneg (Real.exp_nonneg _) hc.le), integral_div, div_eq_inv_mul]

/-- Esscher invariance of `tsMeasure` under `tiltedMeasure`: tilting `tsMeasure` by
$e^x / e^{-\zeta}$ shifts $(\lambda_+, \lambda_-)$ to $(\lambda_+ - 1, \lambda_- + 1)$. -/
theorem tiltedMeasure_tsMeasure_eq {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    tiltedMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg)
        (Real.exp (-tsCompensator αPos βPos lamPos αNeg βNeg lamNeg)) =
      tsMeasure αPos βPos (lamPos - 1) αNeg βNeg (lamNeg + 1) := by
  have hlamPos0 : 0 < lamPos := zero_lt_one.trans hlamPos
  rw [tiltedMeasure_def,
    tsMeasure_eq_withDensity hαPos hβPos0.le hβPos1 hlamPos0 hαNeg hβNeg0.le hβNeg1 hlamNeg,
    tsMeasure_eq_withDensity hαPos hβPos0.le hβPos1 (sub_pos.mpr hlamPos) hαNeg hβNeg0.le hβNeg1
      (by linarith),
    ← withDensity_mul _ (measurable_tsDensity _ _ _ _ _ _).ennreal_ofReal (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (tsDensity_nonneg hαPos hβPos0.le hβPos1 hlamPos0
    hαNeg hβNeg0.le hβNeg1 hlamNeg x)]
  congr 1; rw [mul_div_assoc', mul_comm (tsDensity _ _ _ _ _ _ x),
    exp_mul_tsDensity_eq hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg x,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- Appendix D (`(D.1)`): numéraire decomposition
$C_{\mathrm{Eur}} = S_0 e^{-q T}\,\widetilde{\mathbb{P}}(S_T > K) -
K e^{-r T}\,\mathbb{P}(S_T > K)$. -/
theorem tsEURPrice_eq_numeraire_decomp {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hlamPos1 : 1 ≤ lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let μT := tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      S₀ * Real.exp (-q * T) * (tiltedMeasure μT (Real.exp (-ζ * T))).real (Set.Ioi (-k)) -
        K * Real.exp (-r * T) * μT.real (Set.Ioi (-k)) := by
  intro ζ μT k
  have hlamPos : 0 < lamPos := zero_lt_one.trans_le hlamPos1
  have hexp := integrable_and_integral_exp_tsMeasure (mul_pos hαPos hT) hβPos0 hβPos1 hlamPos1
    (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg
  have hset (g : ℝ → ℝ) : ∫ x in Set.Ioi (-k), g x ∂μT =
      ∫ x in Set.Ioi (-k), tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x * g x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      integral_withDensity_tsDensity (mul_pos hαPos hT) hβPos0.le hβPos1 hlamPos
        (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Set.Ioi (-k) <;> simp [hx, smul_eq_mul])
  have han : tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      S₀ * Real.exp (-q * T) * (tiltedMeasure μT (Real.exp (-ζ * T))).real (Set.Ioi (-k)) := by
    rw [tsANPrice_eq_spot_integral_Ioi_of_pos_beta hS₀ hK hαPos hβPos0 hβPos1 hlamPos1
        hαNeg hβNeg0.le hβNeg1 hlamNeg hT,
      tiltedMeasure_real_Ioi (μ := μT) (c := Real.exp (-ζ * T)) (b := -k) (Real.exp_pos _) hexp.1,
      hset Real.exp, show (Real.exp (-ζ * T))⁻¹ = Real.exp (ζ * T) by
        rw [← Real.exp_neg]; congr 1; ring,
      show S₀ * Real.exp ((ζ - q) * T) = S₀ * Real.exp (-q * T) * Real.exp (ζ * T) by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring, mul_assoc]
    simp_rw [mul_comm (Real.exp _)]; rfl
  have hcn : tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) * μT.real (Set.Ioi (-k)) := by
    have : IsProbabilityMeasure μT := isProbabilityMeasure_tsMeasure (mul_pos hαPos hT) hβPos0.le
      hβPos1 hlamPos (mul_pos hαNeg hT) hβNeg0.le hβNeg1 hlamNeg
    rw [tsCNPrice_eq_integral_Ioi hS₀ hK hαPos hβPos0.le hβPos1 hlamPos
        hαNeg hβNeg0.le hβNeg1 hlamNeg hT,
      ← setIntegral_one_eq_measureReal (s := Set.Ioi (-k))]
    congr 1; simpa [k] using (hset (fun _ ↦ 1)).symm
  rw [tsEURPrice_eq_tsANPrice_sub hαPos hβPos0 hβPos1 hlamPos1 hαNeg hβNeg0 hβNeg1 hlamNeg hT,
    han, hcn]; ring

/-- Appendix D (`(D.4)`): $\widetilde{\varphi}(u) = M(1 + \mathrm{i} u) / M(1)$. -/
theorem charFun_tiltedMeasure {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (hint : Integrable Real.exp μ) (hval : ∫ x, Real.exp x ∂μ = c) (u : ℝ) :
    charFun (tiltedMeasure μ c) u =
      complexMGF id μ (1 + Complex.I * (u : ℂ)) / complexMGF id μ 1 := by
  have hmgf1 : complexMGF id μ 1 = (c : ℂ) := by
    rw [complexMGF, show (fun x : ℝ ↦ Complex.exp (1 * ((id x : ℝ) : ℂ))) =
        fun x ↦ Complex.ofRealCLM (Real.exp x) by ext x; simp [Complex.ofReal_exp],
      Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, hval]
  rw [hmgf1, tiltedMeasure_def, charFun_apply_real, complexMGF,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg x) hc.le), Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_exp]
  simp only [id_eq, mul_comm ((u : ℂ) * (x : ℂ)) Complex.I]
  rw [show (1 + Complex.I * (u : ℂ)) * (x : ℂ) = (x : ℂ) + (u : ℂ) * (x : ℂ) * Complex.I by ring,
    Complex.exp_add]; ring_nf

/-- Exact real-part identity inside the Gil–Peláez integrand:
$\mathrm{Re}\!\left(\frac{e^{-\mathrm{i} u b} \varphi_\mu(u)}{\mathrm{i} u}\right) =
\int_{\mathbb{R}} \frac{\sin(u (x - b))}{u}\,\mathrm{d}\mu(x)$ for $u \ne 0$. -/
theorem re_gilPelaezIntegrand (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re =
      ∫ x, Real.sin (u * (x - b)) / u ∂μ := by
  have hmul : Complex.exp (-Complex.I * u * b) * charFun μ u =
      ∫ x, Complex.exp (((u * (x - b) : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (((u * (x - b) : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hdiv : ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re =
      (Complex.exp (-Complex.I * u * b) * charFun μ u).im / u := by
    rw [Complex.div_re]; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]; field_simp [hu]; ring
  rw [hdiv, hmul, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (Complex.exp (((u * (x - b) : ℝ) : ℂ) * Complex.I)).im / u = _
  rw [Complex.exp_ofReal_mul_I_im]

private lemma gilPelaez_eps_cutoff_eq_integral_sinc {μ : Measure ℝ} [IsFiniteMeasure μ] (b : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in ε..R, ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re =
      ∫ x, (∫ v in (ε * (x - b))..(R * (x - b)), Real.sinc v) ∂μ := by
  have : IsFiniteMeasure (volume.restrict (Set.uIoc ε R)) := by
    rw [Set.uIoc_of_le hR]; infer_instance
  have hint_sin : Integrable (uncurry fun u x : ℝ ↦ Real.sin (u * (x - b)) / u)
      ((volume.restrict (Set.uIoc ε R)).prod μ) := by
    refine Integrable.mono' (g := fun _ ↦ ε⁻¹) (integrable_const ε⁻¹)
      (by fun_prop : Measurable (uncurry fun u x : ℝ ↦
        Real.sin (u * (x - b)) / u)).aestronglyMeasurable ?_
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.uIoc ε R)).prod μ, p.1 ∈ Set.Ioc ε R := by
      rw [Set.uIoc_of_le hR]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    refine hp1.mono fun ⟨u, x⟩ hu ↦ ?_
    have hu0 : 0 < u := hε.trans hu.1
    rw [uncurry, Real.norm_eq_abs, abs_div, abs_of_pos hu0]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hu0.le).trans
      (by rw [one_div]; exact inv_anti₀ hε hu.1.le)
  have hcongr : ∫ u in ε..R,
        ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re =
      ∫ u in ε..R, ∫ x, Real.sin (u * (x - b)) / u ∂μ :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
      rw [Set.uIoc_of_le hR] at hu; exact re_gilPelaezIntegrand μ b (hε.trans hu.1).ne')
  rw [hcongr, MeasureTheory.intervalIntegral_integral_swap hint_sin]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rcases eq_or_ne x b with rfl | hxb
  · simp
  · have hxb' : x - b ≠ 0 := sub_ne_zero.mpr hxb
    have heq : Set.EqOn (fun u : ℝ ↦ Real.sin (u * (x - b)) / u)
        (fun u : ℝ ↦ (x - b) * Real.sinc (u * (x - b))) (Set.uIcc ε R) := fun u hu ↦ by
      rw [Set.uIcc_of_le hR] at hu; have hu0 : u ≠ 0 := (hε.trans_le hu.1).ne'
      dsimp only; rw [Real.sinc_of_ne_zero (mul_ne_zero hu0 hxb')]; field_simp [hu0, hxb']
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_right Real.sinc hxb', smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hxb', one_mul]

private lemma gilPelaez_cutoff_limit_window {μ : Measure ℝ} [IsFiniteMeasure μ] (b : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ x, (∫ v in (0 : ℝ)..(R * (x - b)), Real.sinc v) ∂μ) atTop
      (𝓝 (Real.pi * (μ.real (Set.Ioi b) - 2⁻¹ * μ.real Set.univ + 2⁻¹ * μ.real {b}))) := by
  let g (x : ℝ) : ℝ := (Real.pi / 2) * ((Set.Ioi b).indicator 1 x - (Set.Iio b).indicator 1 x)
  have h1 : Integrable ((Set.Ioi b).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const 1).indicator measurableSet_Ioi
  have h3 : Integrable (({b} : Set ℝ).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const 1).indicator (measurableSet_singleton b)
  have hg_int : ∫ x, g x ∂μ =
      Real.pi * (μ.real (Set.Ioi b) - 2⁻¹ * μ.real Set.univ + 2⁻¹ * μ.real {b}) := by
    have hfun : g = fun x ↦ (Real.pi / 2) *
        ((2 * (Set.Ioi b).indicator (1 : ℝ → ℝ) x - 1) + ({b} : Set ℝ).indicator 1 x) := by
      ext x; dsimp [g]; rcases lt_trichotomy x b with hxb | rfl | hbx
      · simp [not_lt.mpr hxb.le, hxb, hxb.ne]
      · simp
      · simp [hbx, not_lt.mpr hbx.le, hbx.ne']; ring
    rw [hfun, integral_const_mul,
      integral_add (f := fun x ↦ 2 * (Set.Ioi b).indicator (1 : ℝ → ℝ) x - 1)
        ((h1.const_mul 2).sub (integrable_const 1)) h3,
      integral_sub (f := fun x ↦ 2 * (Set.Ioi b).indicator (1 : ℝ → ℝ) x)
        (h1.const_mul 2) (integrable_const 1), integral_const_mul, integral_const,
      smul_eq_mul, mul_one, integral_indicator_one measurableSet_Ioi,
      integral_indicator_one (measurableSet_singleton b)]; ring
  rw [← hg_int]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (4 : ℝ))
    (Eventually.of_forall fun R ↦ ((intervalIntegral.continuous_primitive (fun p q ↦
      Real.continuous_sinc.intervalIntegrable p q) 0).comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_integral_sinc_zero_le_four _)
    (integrable_const 4) (ae_of_all _ fun x ↦ ?_)
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · rw [show g x = -(Real.pi / 2) by simp [g, not_lt.mpr hxb.le, hxb]]
    exact tendsto_integral_sinc_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hxb))
  · simp [g]
  · rw [show g x = Real.pi / 2 by simp [g, hbx, not_lt.mpr hbx.le]]
    exact TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hbx))

/-- **General Gil–Peláez survival probability theorem (cutoff form)**: for any Borel probability
measure $\mu$ on $\mathbb{R}$ and continuity point $b \in \mathbb{R}$ with $\mu(\{b\}) = 0$,
the $\varepsilon \to 0^+$, $R \to \infty$ sinc-window limit recovers $\mu((b, \infty))$. -/
theorem tendsto_gilPelaez_eps_cutoff (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : μ {b} = 0) :
    Tendsto (fun R : ℝ ↦ 1 / 2 + Real.pi⁻¹ *
        ∫ x, (∫ v in (0 : ℝ)..(R * (x - b)), Real.sinc v) ∂μ) atTop (𝓝 (μ.real (Set.Ioi b))) := by
  have hlim := ((gilPelaez_cutoff_limit_window (μ := μ) b).const_mul Real.pi⁻¹).const_add (1 / 2)
  rwa [show 1 / 2 + Real.pi⁻¹ *
      (Real.pi * (μ.real (Set.Ioi b) - 2⁻¹ * μ.real Set.univ + 2⁻¹ * μ.real {b})) =
      μ.real (Set.Ioi b) by
    simp only [measureReal_def, hb, measure_univ, ENNReal.toReal_zero, ENNReal.toReal_one]
    field_simp [Real.pi_ne_zero]; ring] at hlim

/-- Integrability of $u \mapsto \mathrm{Re}(e^{-\mathrm{i} u b} \varphi_\mu(u) / (\mathrm{i} u))$
on $(0, \infty)$ when `Integrable id μ` and `Integrable (charFun μ)`. -/
theorem integrableOn_re_gilPelaezIntegrand (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hid : Integrable id μ) (hcf : Integrable (charFun μ)) (b : ℝ) :
    IntegrableOn (fun u : ℝ ↦
      ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re) (Set.Ioi 0) := by
  let g (u : ℝ) : ℝ := ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re
  have hg_meas : Measurable g := Complex.continuous_re.measurable.comp
    (((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-Complex.I * u * b)).mul
      MeasureTheory.continuous_charFun).measurable.div (by fun_prop))
  have hIoc : IntegrableOn g (Set.Ioc 0 1) := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := ∫ x, |x - b| ∂μ)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]; dsimp only [g]; rw [re_gilPelaezIntegrand μ b hu.1.ne']
    have hint_sin : Integrable (fun x : ℝ ↦ Real.sin (u * (x - b)) / u) μ :=
      Integrable.of_bound (by fun_prop) u⁻¹ (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, ← one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hu.1.le)
    refine abs_integral_le_integral_abs.trans (integral_mono hint_sin.abs
      (hid.sub (integrable_const b)).abs fun x ↦ ?_)
    rw [abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
    exact (Real.abs_sin_le_abs (x := u * (x - b))).trans_eq (by
      rw [abs_mul, abs_of_pos hu.1, mul_comm])
  have hIoi : IntegrableOn g (Set.Ioi 1) := by
    refine hcf.norm.integrableOn.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : (1 : ℝ) < u)
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((le_of_eq ?_).trans
      (div_le_self (norm_nonneg _) hu.le))
    rw [norm_div, norm_mul, show -Complex.I * (u : ℂ) * (b : ℂ) =
        (((-(u * b) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg (zero_lt_one.trans hu).le]
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact hIoc.union hIoi

/-- **Exact Gil–Peláez survival probability formula**: whenever `Integrable id μ` and
`Integrable (charFun μ)` for a probability measure $\mu$ on $\mathbb{R}$,
$\mu((b, \infty)) = \frac{1}{2} + \frac{1}{\pi} \int_0^\infty
\mathrm{Re}\!\left(\frac{e^{-\mathrm{i} u b} \varphi_\mu(u)}{\mathrm{i} u}\right)\,\mathrm{d}u$.
-/
theorem measureReal_Ioi_eq_gilPelaez (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hid : Integrable id μ) (hcf : Integrable (charFun μ)) (b : ℝ) :
    μ.real (Set.Ioi b) = 1 / 2 + Real.pi⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
      ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re := by
  have : NullSingletonClass μ := nullSingletonClass_of_integrable_charFun μ hcf
  have hint_Ioi := integrableOn_re_gilPelaezIntegrand μ hid hcf b
  let g (u : ℝ) : ℝ := ((Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)).re
  have hg_meas : Measurable g := Complex.continuous_re.measurable.comp
    (((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-Complex.I * u * b)).mul
      MeasureTheory.continuous_charFun).measurable.div (by fun_prop))
  have hcutoff (R : ℝ) (hR : 0 < R) :
      ∫ u in (0 : ℝ)..R, g u = ∫ x, (∫ v in (0 : ℝ)..(R * (x - b)), Real.sinc v) ∂μ := by
    have hlhs : Tendsto (fun ε : ℝ ↦ ∫ u in ε..R, g u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..R, g u)) := by
      have hlim : Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioc 0 R, (Set.Ioc ε R).indicator g u)
          (𝓝[>] 0) (𝓝 (∫ u in Set.Ioc 0 R, g u)) :=
        tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
          (Eventually.of_forall fun _ ↦ (hg_meas.indicator measurableSet_Ioc).aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ ae_of_all _ fun u ↦ norm_indicator_le_norm_self g u)
          (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self).norm
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ tendsto_const_nhds.congr' (by
            filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu.1)] with ε hε
            exact (indicator_of_mem (Set.mem_Ioc.mpr ⟨hε, hu.2⟩) g).symm))
      rw [intervalIntegral.integral_of_le hR.le]
      refine hlim.congr' (by filter_upwards [Ioo_mem_nhdsGT hR] with ε hε; rw [
        intervalIntegral.integral_of_le hε.2.le, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hε.1.le)])
    have hsinc_meas (c : ℝ) : AEStronglyMeasurable
        (fun x : ℝ ↦ ∫ v in (0 : ℝ)..(c * (x - b)), Real.sinc v) μ :=
      ((intervalIntegral.continuous_primitive (fun p q ↦
        Real.continuous_sinc.intervalIntegrable p q) 0).comp (by fun_prop)).aestronglyMeasurable
    have hsplit (a c : ℝ) : ∫ v in a..c, Real.sinc v =
        (∫ v in (0 : ℝ)..c, Real.sinc v) - ∫ v in (0 : ℝ)..a, Real.sinc v := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable a 0)
          (Real.continuous_sinc.intervalIntegrable 0 c),
        intervalIntegral.integral_symm 0 a, sub_eq_add_neg, add_comm]
    have hrhs : Tendsto (fun ε : ℝ ↦ ∫ x, (∫ v in (ε * (x - b))..(R * (x - b)), Real.sinc v) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ x, (∫ v in (0 : ℝ)..(R * (x - b)), Real.sinc v) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (8 : ℝ))
        (Eventually.of_forall fun ε ↦ ((hsinc_meas R).sub (hsinc_meas ε)).congr
          (ae_of_all _ fun x ↦ (hsplit (ε * (x - b)) (R * (x - b))).symm))
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_integral_sinc_le _ _)
        (integrable_const 8) (ae_of_all _ fun x ↦ ?_)
      have hcont : Continuous fun ε ↦ ∫ v in (ε * (x - b))..(R * (x - b)), Real.sinc v :=
        (continuous_const.sub ((intervalIntegral.continuous_primitive
          (fun p q ↦ Real.continuous_sinc.intervalIntegrable p q) 0).comp (by fun_prop))).congr
          fun ε ↦ (hsplit (ε * (x - b)) (R * (x - b))).symm
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hlhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      exact gilPelaez_eps_cutoff_eq_integral_sinc b hε.1 hε.2.le)) hrhs
  exact tendsto_nhds_unique ((tendsto_gilPelaez_eps_cutoff μ (measure_singleton b)).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simpa [g] using congrArg (fun t ↦ 1 / 2 + Real.pi⁻¹ * t) (hcutoff R hR).symm))
    (((intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id).const_mul
      Real.pi⁻¹).const_add (1 / 2))

/-- Appendix D (`(D.3)` with `.re`): Gil–Peláez risk-neutral survival probability under
`tsMeasure` for $0 < \beta_\pm < 1$. -/
theorem tsMeasure_real_Ioi_eq_gilPelaez {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (b : ℝ) :
    (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).real (Set.Ioi b) =
      1 / 2 + Real.pi⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * u * b) *
          charFun (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) u) / (Complex.I * u)).re := by
  have : IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMeasure hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg
  exact measureReal_Ioi_eq_gilPelaez _
    (integrable_id_tsMeasure hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg)
    (integrable_charFun_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg) b

/-- Gil–Peláez survival probability under the share-numéraire Esscher-tilted measure
$\widetilde{P}$ (`(D.3)` + `(D.4)`). -/
theorem tilted_tsMeasure_real_Ioi_eq_gilPelaez
    {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (b : ℝ) :
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let μ := tsMeasure αPos βPos lamPos αNeg βNeg lamNeg
    (tiltedMeasure μ (Real.exp (-ζ))).real (Set.Ioi b) =
      1 / 2 + Real.pi⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * u * b) *
          (complexMGF id μ (1 + Complex.I * (u : ℂ)) / complexMGF id μ 1)) /
          (Complex.I * u)).re := by
  intro ζ μ
  have hexp := integrable_and_integral_exp_tsMeasure hαPos hβPos0 hβPos1 hlamPos.le
    hαNeg hβNeg0 hβNeg1 hlamNeg
  simp_rw [← charFun_tiltedMeasure (μ := μ) (c := Real.exp (-ζ)) (Real.exp_pos _) hexp.1 hexp.2]
  dsimp only [μ, ζ]
  rw [tiltedMeasure_tsMeasure_eq hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg]
  exact tsMeasure_real_Ioi_eq_gilPelaez hαPos hβPos0 hβPos1 (sub_pos.mpr hlamPos) hαNeg hβNeg0
    hβNeg1 (by linarith) b

/-- Combined Appendix D (`(D.1)` + `(D.3)` + `(D.4)`) Gil–Peláez European call pricing formula. -/
theorem tsEURPrice_eq_gilPelaez {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let μT := tsMeasure (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg
    let b := -logForwardMoneyness S₀ K r q ζ T
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      S₀ * Real.exp (-q * T) * (1 / 2 + Real.pi⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * u * b) *
          (complexMGF id μT (1 + Complex.I * (u : ℂ)) / complexMGF id μT 1)) /
          (Complex.I * u)).re) -
      K * Real.exp (-r * T) * (1 / 2 + Real.pi⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * u * b) * charFun μT u) / (Complex.I * u)).re) := by
  intro ζ μT b
  rw [tsEURPrice_eq_numeraire_decomp hS₀ hK hαPos hβPos0 hβPos1 hlamPos.le hαNeg hβNeg0 hβNeg1
      hlamNeg hT,
    show -ζ * T = -tsCompensator (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg by
      rw [tsCompensator_mul_time]; ring,
    tilted_tsMeasure_real_Ioi_eq_gilPelaez (mul_pos hαPos hT) hβPos0 hβPos1 hlamPos
      (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg b,
    tsMeasure_real_Ioi_eq_gilPelaez (mul_pos hαPos hT) hβPos0 hβPos1 (zero_lt_one.trans hlamPos)
      (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg b]

/-- **Source erratum witness (`(D.3)` in `sections/10_appendix.tex`, lines 419–424)**:
without taking $\mathrm{Re}$, $\frac{e^{-\mathrm{i} u b} \varphi_\mu(u)}{\mathrm{i} u}$ is not
Lebesgue integrable on $(0, \infty)$ for any probability measure $\mu$ on $\mathbb{R}$. -/
theorem not_integrableOn_gilPelaez_complex (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    ¬ IntegrableOn (fun u : ℝ ↦
      (Complex.exp (-Complex.I * u * b) * charFun μ u) / (Complex.I * u)) (Set.Ioi 0) := by
  intro hint
  let F (u : ℝ) : ℂ := Complex.exp (-Complex.I * u * b) * charFun μ u
  have hFcont : Continuous fun u : ℝ ↦ (F u).re := Complex.continuous_re.comp
    ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-Complex.I * u * b)).mul
      MeasureTheory.continuous_charFun)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp ((hFcont.tendsto 0).eventually
    (show Set.Ici (1 / 2 : ℝ) ∈ 𝓝 (F 0).re by
      rw [show (F 0).re = 1 by simp [F]]; exact Ici_mem_nhds (by norm_num)))
  let r : ℝ := min (δ / 2) 1
  have hr0 : 0 < r := lt_min (half_pos hδ0) one_pos
  have hneg_int : IntegrableOn (fun u : ℝ ↦ (2 * u)⁻¹) (Set.Ioc 0 r) := by
    refine (Complex.imCLM.integrable_comp (hint.mono_set Set.Ioc_subset_Ioi_self)).neg.mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hre : (1 / 2 : ℝ) ≤ (F u).re := hδ (by
      simpa [Real.dist_eq, abs_of_pos hu.1] using
        hu.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ0)))
    have him_eq : (F u / (Complex.I * (u : ℂ))).im = -(F u).re / u := by
      rw [Complex.div_im]; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]; field_simp [hu.1.ne']; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [hu.1])), Pi.neg_apply,
      Complex.imCLM_apply]
    change (2 * u)⁻¹ ≤ -(F u / (Complex.I * (u : ℂ))).im
    rw [him_eq, show -(-(F u).re / u) = (F u).re / u by ring, show (2 * u)⁻¹ = (1 / 2 : ℝ) / u by
      ring]
    exact div_le_div_of_nonneg_right hre hu.1.le
  have hinv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioc 0 r) :=
    IntegrableOn.congr_fun (hneg_int.const_mul 2) (fun u _ ↦ by ring) measurableSet_Ioc
  have hlog (n : ℕ) : Real.log (n + 2 : ℝ) ≤ ∫ u in Set.Ioc (0 : ℝ) r, u⁻¹ := by
    have ha : 0 < r / (n + 2 : ℝ) := by positivity
    rw [← show r / (r / (n + 2 : ℝ)) = (n + 2 : ℝ) by field_simp [hr0.ne'],
      ← integral_inv_of_pos ha hr0,
      intervalIntegral.integral_of_le (div_le_self hr0.le (by linarith))]
    exact setIntegral_mono_set hinv
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ inv_nonneg.mpr hu.1.le))
      (Eventually.of_forall fun u hu ↦ ⟨ha.trans hu.1, hu.2⟩)
  obtain ⟨n, hn⟩ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (2 : ℝ))))).eventually_gt_atTop
      (∫ u in Set.Ioc (0 : ℝ) r, u⁻¹) |>.exists
  exact (lt_of_lt_of_le hn (hlog n)).false

end Papers.arxiv_2510_01211
