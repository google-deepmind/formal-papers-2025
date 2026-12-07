module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Sotiris A. Tegos, Yue
   Xiao, Panagiotis D. Diamantoulakis, Sotiris Ioannidis, Christos Liaskos, George K.
   Karagiannidis, Stylianos D. Asimonis, "Ergodic Rate Analysis of Two-State Pinching-Antenna
   Systems", arXiv:2511.01798 (v2), https://arxiv.org/abs/2511.01798. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_01798.AppendixIntegrals
public import Papers.arxiv_2511_01798.SystemModel

/-!
# Sections III & IV: Ergodic Rate Analysis and Pinching Discretization Efficiency

This module formalizes Section III ("Rate Analysis") and the analytical and numerical properties
of Section IV ("Numerical Results") of *Ergodic Rate Analysis of Two-State Pinching-Antenna
Systems* (`arXiv:2511.01798v2`).

We define the normalized signal-to-noise ratio (SNR) scale factor $C = \eta P_t / \sigma^2$, the
two-state pinching-antenna system (PAS) ergodic data rate $\overline{R}$ (Eq. (9)), the
first-quadrant integral reduction by even symmetry in $\varepsilon$ and $y_m$ (Eq. (10)), the
decomposition into the auxiliary integrals $I_i$ and $I_j$ evaluated at $C + h^2$ and $h^2$
(Eq. (11)), and the exact closed-form ergodic data rate of **Proposition 1** (Eq. (6)). We then
formalize the ideal continuous PAS ergodic rate benchmark $R_{\mathrm{c}}$ and the pinching
discretization efficiency (PDE) $\overline{\eta}_r = \overline{R} / R_{\mathrm{c}}$ (Eq. (14)),
proving strict positivity, the sharp upper bound $\overline{\eta}_r \le 1$
($\overline{R} \le R_{\mathrm{c}}$), monotonicity with respect to inter-antenna spacing $\delta$
and number of pinching antennas $M$, and concrete specialization to the Section IV deployment
parameters ($D_x = 10\text{ m}$, $D_y = 10\text{ m}$, $h = 3\text{ m}$, $M \in \{1, 2, 10\}$).

## Main declarations

* `Papers.arxiv_2511_01798.snrConstant`: normalized SNR constant $C = \eta P_t / \sigma^2$.
* `Papers.arxiv_2511_01798.ergodicRate`: ergodic data rate $\overline{R}$ defined as the spatial
  expectation over $(\varepsilon, y_m) \in [-\delta/2, \delta/2] \times [-D_y/2, D_y/2]$ (Eq. (9)).
* `Papers.arxiv_2511_01798.ergodicRate_eq_cell_partition_integral`: reduction of the full
  deployment-area average over $[0, D_x] \times [-D_y/2, D_y/2]$ across the $M$ Voronoi cells to
  `ergodicRate`.
* `Papers.arxiv_2511_01798.ergodicRate_eq_quadrant_integral`: even-symmetry reduction to the
  first-quadrant double integral (Eq. (10)).
* `Papers.arxiv_2511_01798.integral_eps_log_one_add_snr`: exact inner $\varepsilon$-integral
  evaluation on $[0, \delta/2]$.
* `Papers.arxiv_2511_01798.ergodicRate_eq_integralIi_add_integralIj`: decomposition of
  $\overline{R}$ in terms of $I_i(C + h^2)$, $I_j(C + h^2)$, $I_i(h^2)$, and $I_j(h^2)$ (Eq. (11)).
* `Papers.arxiv_2511_01798.closedFormErgodicRate`: closed-form ergodic data rate expression
  (Proposition 1, Eq. (6)).
* `Papers.arxiv_2511_01798.ergodicRate_eq_closedFormErgodicRate`: **Proposition 1**, proving
  $\overline{R} = \text{closedFormErgodicRate}(\delta, D_y, C, h)$.
* `Papers.arxiv_2511_01798.continuousErgodicRate` /
  `Papers.arxiv_2511_01798.closedFormContinuousErgodicRate`: continuous PAS benchmark rate
  $R_{\mathrm{c}}$ and its closed-form evaluation.
* `Papers.arxiv_2511_01798.pinchingDiscretizationEfficiency`: pinching discretization efficiency
  $\overline{\eta}_r = \overline{R} / R_{\mathrm{c}}$ (Eq. (14)).
* `Papers.arxiv_2511_01798.ergodicRate_le_continuousErgodicRate`,
  `Papers.arxiv_2511_01798.pinchingDiscretizationEfficiency_pos`,
  `Papers.arxiv_2511_01798.pinchingDiscretizationEfficiency_le_one`: proof that
  $0 < \overline{R} \le R_{\mathrm{c}}$ and $0 < \overline{\eta}_r \le 1$.
* `Papers.arxiv_2511_01798.ergodicRate_antitone_delta`,
  `Papers.arxiv_2511_01798.ergodicRate_mono_numAntennas`,
  `Papers.arxiv_2511_01798.pinchingDiscretizationEfficiency_mono_numAntennas`: monotonicity of
  $\overline{R}$ and $\overline{\eta}_r$ as $\delta$ decreases or $M$ increases.

## Source correspondence

* `main.tex`, Section III ("Rate Analysis"), lines 291–398,
  Proposition 1 and Eqs. (6), (9)–(11), (14), and Section IV ("Numerical Results"), lines 399–700
  (`arXiv:2511.01798v2`).
-/

@[expose] public section

namespace Papers.arxiv_2511_01798

open Real MeasureTheory intervalIntegral
open scoped BigOperators

/-! ### 1. SNR Constant $C = \eta P_t / \sigma^2$ and Ergodic Rate Definition (Eq. (9)) -/

/-- The composite SNR scale constant $C = \frac{\eta P_t}{\sigma^2}$ in Proposition 1
(`main.tex`, Section III, line 299). -/
noncomputable def snrConstant (P_t sigma_sq lam : ℝ) : ℝ :=
  refPathLoss lam * P_t / sigma_sq

theorem snrConstant_def (P_t sigma_sq lam : ℝ) :
    snrConstant P_t sigma_sq lam = refPathLoss lam * P_t / sigma_sq := rfl

/-- Nonnegativity of `snrConstant` for nonnegative transmit power and noise variance. -/
theorem snrConstant_nonneg {P_t sigma_sq : ℝ} (lam : ℝ)
    (hPt : 0 ≤ P_t) (hsigma : 0 ≤ sigma_sq) :
    0 ≤ snrConstant P_t sigma_sq lam :=
  div_nonneg (mul_nonneg (refPathLoss_nonneg lam) hPt) hsigma

/-- Positivity of `snrConstant` for positive transmit power, positive noise variance, and nonzero
wavelength. -/
theorem snrConstant_pos {P_t sigma_sq lam : ℝ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) :
    0 < snrConstant P_t sigma_sq lam :=
  div_pos (mul_pos (refPathLoss_pos hlam) hPt) hsigma

/-- The offset SNR $\gamma_r$ in Eq. (5) rewritten in terms of $C = \eta P_t / \sigma^2$ as
$\gamma_r = \frac{C}{\varepsilon^2 + y_m^2 + h^2}$ (`main.tex`, Section III, Eq. (9)). -/
theorem offsetSnr_eq_snrConstant_div (P_t sigma_sq lam eps y_m h : ℝ) :
    offsetSnr P_t sigma_sq lam eps y_m h =
      snrConstant P_t sigma_sq lam / (eps ^ 2 + y_m ^ 2 + h ^ 2) := by
  rw [offsetSnr_def, snrConstant_def, div_div]

/-- Eq. (9) (`\label{c1}`): The ergodic data rate
$\overline{R} = \mathbb{E}[\log_2(1 + C / (h^2 + \varepsilon^2 + y_m^2))]$
of the two-state PAS under independent uniform distributions
$\varepsilon \sim \mathcal{U}[-\delta/2, \delta/2]$ and
$y_m \sim \mathcal{U}[-D_y/2, D_y/2]$ (`main.tex`, Section III, lines 294, 370–372). -/
noncomputable def ergodicRate (δ D_y C h : ℝ) : ℝ :=
  (1 / (δ * D_y)) *
    ∫ y_m in (-D_y / 2)..(D_y / 2),
      ∫ eps in (-δ / 2)..(δ / 2),
        Real.logb 2 (1 + C / (h ^ 2 + eps ^ 2 + y_m ^ 2))

theorem ergodicRate_def (δ D_y C h : ℝ) :
    ergodicRate δ D_y C h =
      (1 / (δ * D_y)) *
        ∫ y_m in (-D_y / 2)..(D_y / 2),
          ∫ eps in (-δ / 2)..(δ / 2),
            Real.logb 2 (1 + C / (h ^ 2 + eps ^ 2 + y_m ^ 2)) := rfl

/-- Full cell-partition bridge from Section II to Section III Eq. (9): averaging the instantaneous
Shannon spectral efficiency $\log_2(1 + \gamma^{(k)}(x_m, y_m))$ of the optimal pinching antenna
$k$ across the $M$ Voronoi cells $[(k - 1)\delta, k\delta] \times [-D_y/2, D_y/2]$ over the
uniform user distribution on $[0, D_x] \times [-D_y/2, D_y/2]$ yields `ergodicRate`. -/
theorem ergodicRate_eq_cell_partition_integral
    (P_t sigma_sq lam D_x D_y h : ℝ) (M : ℕ) :
    (1 / (D_x * D_y)) *
        (∫ y_m in (-D_y / 2)..(D_y / 2),
          ∑ k ∈ Finset.Icc 1 M,
            ∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M),
              Real.logb 2
                (1 + receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k)) =
      ergodicRate (paSpacing D_x M) D_y (snrConstant P_t sigma_sq lam) h := by
  unfold ergodicRate
  have hcell : ∀ y_m : ℝ,
      (1 / D_x) *
          ∑ k ∈ Finset.Icc 1 M,
            (∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M),
              Real.logb 2
                (1 + receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k)) =
        (1 / paSpacing D_x M) *
          ∫ eps in (-paSpacing D_x M / 2)..(paSpacing D_x M / 2),
            Real.logb 2
              (1 + snrConstant P_t sigma_sq lam / (h ^ 2 + eps ^ 2 + y_m ^ 2)) := by
    intro y_m
    rw [sum_integral_comp_receivedSnr_eq (fun γ => Real.logb 2 (1 + γ))]
    congr 1
    refine intervalIntegral.integral_congr fun eps _ => ?_
    rw [offsetSnr_eq_snrConstant_div,
      show eps ^ 2 + y_m ^ 2 + h ^ 2 = h ^ 2 + eps ^ 2 + y_m ^ 2 by ring]
  calc
    (1 / (D_x * D_y)) *
        (∫ y_m in (-D_y / 2)..(D_y / 2),
          ∑ k ∈ Finset.Icc 1 M,
            ∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M),
              Real.logb 2
                (1 + receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k))
      = (1 / D_y) *
          ∫ y_m in (-D_y / 2)..(D_y / 2),
            (1 / D_x) *
              ∑ k ∈ Finset.Icc 1 M,
                ∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M),
                  Real.logb 2
                    (1 + receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k) := by
        rw [intervalIntegral.integral_const_mul, ← mul_assoc]
        ring
    _ = (1 / D_y) *
          ∫ y_m in (-D_y / 2)..(D_y / 2),
            (1 / paSpacing D_x M) *
              ∫ eps in (-paSpacing D_x M / 2)..(paSpacing D_x M / 2),
                Real.logb 2
                  (1 + snrConstant P_t sigma_sq lam / (h ^ 2 + eps ^ 2 + y_m ^ 2)) := by
        simp_rw [hcell]
    _ = (1 / (paSpacing D_x M * D_y)) *
          ∫ y_m in (-D_y / 2)..(D_y / 2),
            ∫ eps in (-paSpacing D_x M / 2)..(paSpacing D_x M / 2),
              Real.logb 2
                (1 + snrConstant P_t sigma_sq lam / (h ^ 2 + eps ^ 2 + y_m ^ 2)) := by
        rw [intervalIntegral.integral_const_mul, ← mul_assoc]
        ring

/-! ### 2. Proof of Proposition 1: Eqs. (10), (11), and Closed-Form Ergodic Rate Eq. (6) -/

/-- Even-function symmetry on symmetric intervals `(-a)..a`: for any $f : \mathbb{R} \to \mathbb{R}$
satisfying $f(-x) = f(x)$ for all $x$, $\int_{-a}^a f(x)\,dx = 2\int_0^a f(x)\,dx$. -/
private lemma integral_even_symm {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (a : ℝ) :
    (∫ x in (-a)..a, f x) = 2 * ∫ x in (0 : ℝ)..a, f x := by
  have h0 : (0 : ℝ) ∈ Set.uIcc (-a) a := by
    rw [Set.mem_uIcc]
    rcases le_total 0 a with ha | ha <;> [left; right] <;> constructor <;> linarith
  by_cases hint : IntervalIntegrable f volume 0 a
  · have hint_neg : IntervalIntegrable f volume (-a) 0 := by
      have h1 : IntervalIntegrable (fun x => f (-x)) volume (-a) 0 := by
        simpa using (IntervalIntegrable.iff_comp_neg (a := a) (b := 0)).mp hint.symm
      simpa only [hf] using h1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint]
    have heq : (∫ x in (-a)..(0 : ℝ), f x) = ∫ x in (0 : ℝ)..a, f x := by
      calc (∫ x in (-a)..(0 : ℝ), f x)
          = ∫ x in (-a)..(0 : ℝ), f (-x) := by simp_rw [hf]
        _ = ∫ x in (0 : ℝ)..a, f x := by
          simp [intervalIntegral.integral_comp_neg (f := f) (a := -a) (b := 0)]
    rw [heq, two_mul]
  · have hnot : ¬ IntervalIntegrable f volume (-a) a := by
      intro hall
      exact hint ((IntervalIntegrable.trans_iff h0).mp hall).2
    rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_undef hnot, mul_zero]

/-- Eq. (10): By even symmetry of the integrand with respect to $\varepsilon$ and $y_m$, the
ergodic data rate in Eq. (9) reduces to four times the first-quadrant integral over
$[0, \delta/2] \times [0, D_y/2]$ (`main.tex`, Section III, lines 373–376). -/
theorem ergodicRate_eq_quadrant_integral (δ D_y C h : ℝ) :
    ergodicRate δ D_y C h =
      (4 / (δ * D_y * Real.log 2)) *
        ∫ y_m in (0 : ℝ)..(D_y / 2),
          ∫ eps in (0 : ℝ)..(δ / 2),
            Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)) := by
  unfold ergodicRate
  have hinner : ∀ y_m : ℝ,
      (∫ eps in (-δ / 2)..(δ / 2), Real.logb 2 (1 + C / (h ^ 2 + eps ^ 2 + y_m ^ 2))) =
        (2 / Real.log 2) *
          ∫ eps in (0 : ℝ)..(δ / 2), Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)) := by
    intro y_m
    rw [show (-δ / 2 : ℝ) = -(δ / 2) by ring,
      integral_even_symm (fun eps => by rw [neg_sq]) (δ / 2)]
    simp_rw [Real.logb, div_eq_inv_mul (Real.log _), intervalIntegral.integral_const_mul,
      show ∀ eps : ℝ, h ^ 2 + eps ^ 2 + y_m ^ 2 = eps ^ 2 + y_m ^ 2 + h ^ 2 by intro; ring]
    ring
  simp_rw [hinner]
  rw [show (-D_y / 2 : ℝ) = -(D_y / 2) by ring,
    integral_even_symm (fun y_m => by simp_rw [neg_sq]) (D_y / 2),
    intervalIntegral.integral_const_mul]
  ring

/-- Inner $\varepsilon$-integral evaluation on $[0, \delta/2]$ in the proof of Proposition 1:
writing $1 + \frac{C}{\varepsilon^2 + y_m^2 + h^2} =
\frac{(C + h^2 + y_m^2) + \varepsilon^2}{(h^2 + y_m^2) + \varepsilon^2}$ and integrating
$\ln(q + \varepsilon^2)$ via `integral_log_add_sq` yields the difference of the integrands of
$I_i + I_j$ at $C + h^2$ and $h^2$ (`main.tex`, Section III, lines 375–389). -/
theorem integral_eps_log_one_add_snr {δ C h : ℝ} (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) (y_m : ℝ) :
    (∫ eps in (0 : ℝ)..(δ / 2), Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2))) =
      ((δ / 2) * Real.log (δ ^ 2 / 4 + (C + h ^ 2) + y_m ^ 2) +
        2 * Real.sqrt ((C + h ^ 2) + y_m ^ 2) *
          Real.arctan (δ / (2 * Real.sqrt ((C + h ^ 2) + y_m ^ 2)))) -
      ((δ / 2) * Real.log (δ ^ 2 / 4 + h ^ 2 + y_m ^ 2) +
        2 * Real.sqrt (h ^ 2 + y_m ^ 2) *
          Real.arctan (δ / (2 * Real.sqrt (h ^ 2 + y_m ^ 2)))) := by
  have hq₁ : 0 < (C + h ^ 2 + y_m ^ 2) := add_pos_of_pos_of_nonneg hCh (sq_nonneg y_m)
  have hq₂ : 0 < (h ^ 2 + y_m ^ 2) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (sq_nonneg y_m)
  have hlog : ∀ eps : ℝ,
      Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)) =
        Real.log ((C + h ^ 2 + y_m ^ 2) + eps ^ 2) -
          Real.log ((h ^ 2 + y_m ^ 2) + eps ^ 2) := by
    intro eps
    have hnum : 0 < (C + h ^ 2 + y_m ^ 2) + eps ^ 2 :=
      add_pos_of_pos_of_nonneg hq₁ (sq_nonneg eps)
    have hden : 0 < (h ^ 2 + y_m ^ 2) + eps ^ 2 :=
      add_pos_of_pos_of_nonneg hq₂ (sq_nonneg eps)
    have hden' : eps ^ 2 + y_m ^ 2 + h ^ 2 ≠ 0 := by linarith
    have hrat : 1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2) =
        ((C + h ^ 2 + y_m ^ 2) + eps ^ 2) / ((h ^ 2 + y_m ^ 2) + eps ^ 2) := by
      field_simp [hden', hden.ne']
      ring
    rw [hrat, Real.log_div hnum.ne' hden.ne']
  simp_rw [hlog]
  have hc₁ : Continuous (fun eps : ℝ => Real.log ((C + h ^ 2 + y_m ^ 2) + eps ^ 2)) :=
    Continuous.log (by fun_prop)
      (fun eps => ne_of_gt (add_pos_of_pos_of_nonneg hq₁ (sq_nonneg eps)))
  have hc₂ : Continuous (fun eps : ℝ => Real.log ((h ^ 2 + y_m ^ 2) + eps ^ 2)) :=
    Continuous.log (by fun_prop)
      (fun eps => ne_of_gt (add_pos_of_pos_of_nonneg hq₂ (sq_nonneg eps)))
  rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    integral_log_add_sq hq₁, integral_log_add_sq hq₂,
    show (C + h ^ 2 + y_m ^ 2) + (δ / 2) ^ 2 = δ ^ 2 / 4 + (C + h ^ 2) + y_m ^ 2 by ring,
    show (h ^ 2 + y_m ^ 2) + (δ / 2) ^ 2 = δ ^ 2 / 4 + h ^ 2 + y_m ^ 2 by ring,
    show (δ / 2) / Real.sqrt (C + h ^ 2 + y_m ^ 2) =
      δ / (2 * Real.sqrt ((C + h ^ 2) + y_m ^ 2)) by ring,
    show (δ / 2) / Real.sqrt (h ^ 2 + y_m ^ 2) =
      δ / (2 * Real.sqrt (h ^ 2 + y_m ^ 2)) by ring]
  ring

private lemma continuous_integrand_Ii {δ x : ℝ} (hx : 0 < x) :
    Continuous (fun y_m : ℝ => (δ / 2) * Real.log (δ ^ 2 / 4 + x + y_m ^ 2)) := by
  refine continuous_const.mul (Continuous.log (by fun_prop) fun y_m => ne_of_gt ?_)
  have : 0 ≤ δ ^ 2 / 4 := by positivity
  have : 0 ≤ y_m ^ 2 := sq_nonneg y_m
  linarith

private lemma continuous_integrand_Ij (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun y_m : ℝ =>
      2 * Real.sqrt (x + y_m ^ 2) * Real.arctan (δ / (2 * Real.sqrt (x + y_m ^ 2)))) := by
  refine Continuous.mul (by fun_prop)
    (Real.continuous_arctan.comp (continuous_const.div (by fun_prop) ?_))
  intro y_m
  positivity

/-- Eq. (11) (`\label{R_avg}`): Decomposition of the ergodic data rate $\overline{R}$ into the
auxiliary integrals $I_i$ and $I_j$ evaluated at $C + h^2$ and $h^2$:
$$\overline{R} = \frac{4}{\delta D_y \ln 2}
  \big(I_i(C + h^2) + I_j(C + h^2) - I_i(h^2) - I_j(h^2)\big)$$
(`main.tex`, Section III, Eqs. (11)–(13)). -/
theorem ergodicRate_eq_integralIi_add_integralIj {δ D_y C h : ℝ}
    (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) :
    ergodicRate δ D_y C h =
      (4 / (δ * D_y * Real.log 2)) *
        (integralIi δ D_y (C + h ^ 2) + integralIj δ D_y (C + h ^ 2) -
          integralIi δ D_y (h ^ 2) - integralIj δ D_y (h ^ 2)) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [ergodicRate_eq_quadrant_integral]
  congr 1
  simp_rw [integral_eps_log_one_add_snr hCh hh]
  have hi₁ : IntervalIntegrable _ volume 0 (D_y / 2) :=
    (continuous_integrand_Ii (δ := δ) hCh).intervalIntegrable 0 (D_y / 2)
  have hj₁ : IntervalIntegrable _ volume 0 (D_y / 2) :=
    (continuous_integrand_Ij δ hCh).intervalIntegrable 0 (D_y / 2)
  have hi₂ : IntervalIntegrable _ volume 0 (D_y / 2) :=
    (continuous_integrand_Ii (δ := δ) hh2).intervalIntegrable 0 (D_y / 2)
  have hj₂ : IntervalIntegrable _ volume 0 (D_y / 2) :=
    (continuous_integrand_Ij δ hh2).intervalIntegrable 0 (D_y / 2)
  rw [intervalIntegral.integral_sub (hi₁.add hj₁) (hi₂.add hj₂),
    intervalIntegral.integral_add hi₁ hj₁,
    intervalIntegral.integral_add hi₂ hj₂,
    ← integralIi_def, ← integralIj_def, ← integralIi_def, ← integralIj_def]
  ring

/-- Eq. (6) (`\label{R_avg_f}`): Closed-form analytical expression for the ergodic data rate
$$\overline{R} = \frac{4}{\delta D_y \ln 2}
  \big(I_i(C + h^2) + I_j(C + h^2) - I_i(h^2) - I_j(h^2)\big)$$
where $I_i$ and $I_j$ are given by the closed-form expressions in Eqs. (7) and (8)
(`main.tex`, Section III, Proposition 1, Eq. (6)). -/
noncomputable def closedFormErgodicRate (δ D_y C h : ℝ) : ℝ :=
  (4 / (δ * D_y * Real.log 2)) *
    (closedFormIi δ D_y (C + h ^ 2) + closedFormIj δ D_y (C + h ^ 2) -
      closedFormIi δ D_y (h ^ 2) - closedFormIj δ D_y (h ^ 2))

theorem closedFormErgodicRate_def (δ D_y C h : ℝ) :
    closedFormErgodicRate δ D_y C h =
      (4 / (δ * D_y * Real.log 2)) *
        (closedFormIi δ D_y (C + h ^ 2) + closedFormIj δ D_y (C + h ^ 2) -
          closedFormIi δ D_y (h ^ 2) - closedFormIj δ D_y (h ^ 2)) := rfl

/-- **Proposition 1** (`main.tex`, Section III, Eq. (6), `\label{R_avg_f}`):
For inter-antenna spacing $\delta > 0$, waveguide height $h \ne 0$, and $C + h^2 > 0$, the
ergodic data rate $\overline{R}$ of the two-state pinching-antenna system equals the exact
closed-form expression `closedFormErgodicRate δ D_y C h`. -/
theorem ergodicRate_eq_closedFormErgodicRate {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) :
    ergodicRate δ D_y C h = closedFormErgodicRate δ D_y C h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hq₁ : 0 < (C + h ^ 2) + δ ^ 2 / 4 := by positivity
  have hq₂ : 0 < h ^ 2 + δ ^ 2 / 4 := by positivity
  rw [ergodicRate_eq_integralIi_add_integralIj hCh hh, closedFormErgodicRate,
    integralIi_eq_closedFormIi hq₁, integralIj_eq_closedFormIj hδ hCh,
    integralIi_eq_closedFormIi hq₂, integralIj_eq_closedFormIj hδ hh2]

/-- Specialization of **Proposition 1** to nonnegative SNR constant $C \ge 0$ and nonzero height
$h \ne 0$. -/
theorem ergodicRate_eq_closedFormErgodicRate_of_nonneg {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hh : h ≠ 0) :
    ergodicRate δ D_y C h = closedFormErgodicRate δ D_y C h :=
  ergodicRate_eq_closedFormErgodicRate hδ
    (add_pos_of_nonneg_of_pos hC (sq_pos_of_ne_zero hh)) hh

/-- End-to-end **Proposition 1** for a two-state PAS with physical parameters
$(P_t, \sigma^2, \lambda, D_x, D_y, h, M)$: the cell-partition spatial average over the deployment
rectangle $[0, D_x] \times [-D_y/2, D_y/2]$ equals the closed-form formula of Eq. (6) with
$\delta = D_x / M$ and $C = \eta P_t / \sigma^2$. -/
theorem cell_partition_integral_eq_closedFormErgodicRate
    {P_t sigma_sq lam D_x D_y h : ℝ} {M : ℕ}
    (hPt : 0 ≤ P_t) (hsigma : 0 ≤ sigma_sq) (hDx : 0 < D_x) (hM : 0 < M) (hh : h ≠ 0) :
    (1 / (D_x * D_y)) *
        (∫ y_m in (-D_y / 2)..(D_y / 2),
          ∑ k ∈ Finset.Icc 1 M,
            ∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M),
              Real.logb 2
                (1 + receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k)) =
      closedFormErgodicRate (paSpacing D_x M) D_y (snrConstant P_t sigma_sq lam) h := by
  rw [ergodicRate_eq_cell_partition_integral,
    ergodicRate_eq_closedFormErgodicRate_of_nonneg (paSpacing_pos hDx hM)
      (snrConstant_nonneg lam hPt hsigma) hh]

/-! ### 3. Continuous PAS Benchmark $R_{\mathrm{c}}$ and Pinching Discretization Efficiency (PDE) -/

/-- The ergodic data rate $R_{\mathrm{c}}$ achieved by an ideal continuous pinching-antenna system
in which a pinching antenna can be formed at the user's exact $x$-coordinate $x_m$
($\varepsilon = 0$), averaged over $y_m \sim \mathcal{U}[-D_y/2, D_y/2]$
(`main.tex`, Section III, lines 394–398). -/
noncomputable def continuousErgodicRate (D_y C h : ℝ) : ℝ :=
  (1 / D_y) *
    ∫ y_m in (-D_y / 2)..(D_y / 2),
      Real.logb 2 (1 + C / (h ^ 2 + y_m ^ 2))

theorem continuousErgodicRate_def (D_y C h : ℝ) :
    continuousErgodicRate D_y C h =
      (1 / D_y) *
        ∫ y_m in (-D_y / 2)..(D_y / 2),
          Real.logb 2 (1 + C / (h ^ 2 + y_m ^ 2)) := rfl

/-- Even-symmetry reduction of the continuous PAS ergodic data rate $R_{\mathrm{c}}$ to the
half-interval $[0, D_y/2]$. -/
theorem continuousErgodicRate_eq_half_integral (D_y C h : ℝ) :
    continuousErgodicRate D_y C h =
      (2 / (D_y * Real.log 2)) *
        ∫ y_m in (0 : ℝ)..(D_y / 2), Real.log (1 + C / (h ^ 2 + y_m ^ 2)) := by
  unfold continuousErgodicRate
  rw [show (-D_y / 2 : ℝ) = -(D_y / 2) by ring,
    integral_even_symm (fun y_m => by rw [neg_sq]) (D_y / 2)]
  simp_rw [Real.logb, div_eq_inv_mul (Real.log _), intervalIntegral.integral_const_mul]
  ring

/-- Closed-form analytical expression for the ideal continuous PAS ergodic data rate
$R_{\mathrm{c}}$. -/
noncomputable def closedFormContinuousErgodicRate (D_y C h : ℝ) : ℝ :=
  (1 / (D_y * Real.log 2)) *
    (D_y * Real.log ((C + h ^ 2 + D_y ^ 2 / 4) / (h ^ 2 + D_y ^ 2 / 4)) +
      4 * Real.sqrt (C + h ^ 2) * Real.arctan (D_y / (2 * Real.sqrt (C + h ^ 2))) -
      4 * Real.sqrt (h ^ 2) * Real.arctan (D_y / (2 * Real.sqrt (h ^ 2))))

/-- Closed-form evaluation of the continuous PAS benchmark rate $R_{\mathrm{c}}$. -/
theorem continuousErgodicRate_eq_closedFormContinuousErgodicRate {D_y C h : ℝ}
    (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) :
    continuousErgodicRate D_y C h = closedFormContinuousErgodicRate D_y C h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [continuousErgodicRate_eq_half_integral, closedFormContinuousErgodicRate]
  have hlog : ∀ y_m : ℝ,
      Real.log (1 + C / (h ^ 2 + y_m ^ 2)) =
        Real.log ((C + h ^ 2) + y_m ^ 2) - Real.log (h ^ 2 + y_m ^ 2) := by
    intro y_m
    have hnum : 0 < (C + h ^ 2) + y_m ^ 2 := add_pos_of_pos_of_nonneg hCh (sq_nonneg y_m)
    have hden : 0 < h ^ 2 + y_m ^ 2 := add_pos_of_pos_of_nonneg hh2 (sq_nonneg y_m)
    have hrat : 1 + C / (h ^ 2 + y_m ^ 2) = ((C + h ^ 2) + y_m ^ 2) / (h ^ 2 + y_m ^ 2) := by
      field_simp [hden.ne']
      ring
    rw [hrat, Real.log_div hnum.ne' hden.ne']
  simp_rw [hlog]
  have hc₁ : Continuous (fun y_m : ℝ => Real.log ((C + h ^ 2) + y_m ^ 2)) :=
    Continuous.log (by fun_prop)
      (fun y_m => ne_of_gt (add_pos_of_pos_of_nonneg hCh (sq_nonneg y_m)))
  have hc₂ : Continuous (fun y_m : ℝ => Real.log (h ^ 2 + y_m ^ 2)) :=
    Continuous.log (by fun_prop)
      (fun y_m => ne_of_gt (add_pos_of_pos_of_nonneg hh2 (sq_nonneg y_m)))
  have hnum_end : 0 < C + h ^ 2 + D_y ^ 2 / 4 := by
    have : 0 ≤ D_y ^ 2 / 4 := by positivity
    linarith
  have hden_end : 0 < h ^ 2 + D_y ^ 2 / 4 := by
    have : 0 ≤ D_y ^ 2 / 4 := by positivity
    linarith
  rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    integral_log_add_sq hCh, integral_log_add_sq hh2,
    Real.log_div hnum_end.ne' hden_end.ne',
    show (C + h ^ 2) + (D_y / 2) ^ 2 = C + h ^ 2 + D_y ^ 2 / 4 by ring,
    show h ^ 2 + (D_y / 2) ^ 2 = h ^ 2 + D_y ^ 2 / 4 by ring,
    show (D_y / 2) / Real.sqrt (C + h ^ 2) = D_y / (2 * Real.sqrt (C + h ^ 2)) by ring,
    show (D_y / 2) / Real.sqrt (h ^ 2) = D_y / (2 * Real.sqrt (h ^ 2)) by ring]
  ring

/-- Eq. (14) (`\label{eq:ratio}`): Pinching Discretization Efficiency (PDE)
$$\overline{\eta}_r = \frac{\overline{R}}{R_{\mathrm{c}}}$$
quantifying the ratio of the discrete two-state PAS ergodic rate $\overline{R}$ to the ideal
continuous PAS ergodic rate $R_{\mathrm{c}}$ (`main.tex`, Section III, Eq. (14)). -/
noncomputable def pinchingDiscretizationEfficiency (δ D_y C h : ℝ) : ℝ :=
  ergodicRate δ D_y C h / continuousErgodicRate D_y C h

theorem pinchingDiscretizationEfficiency_def (δ D_y C h : ℝ) :
    pinchingDiscretizationEfficiency δ D_y C h =
      ergodicRate δ D_y C h / continuousErgodicRate D_y C h := rfl

/-- Closed-form representation of the pinching discretization efficiency $\overline{\eta}_r$ via
Proposition 1. -/
theorem pinchingDiscretizationEfficiency_eq_closedForm {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) :
    pinchingDiscretizationEfficiency δ D_y C h =
      closedFormErgodicRate δ D_y C h / closedFormContinuousErgodicRate D_y C h := by
  unfold pinchingDiscretizationEfficiency
  rw [ergodicRate_eq_closedFormErgodicRate hδ hCh hh,
    continuousErgodicRate_eq_closedFormContinuousErgodicRate hCh hh]

/-- Rescaled unit-interval representation of the ergodic data rate $\overline{R}$ via the change
of variables $\varepsilon = (\delta / 2) u$ on $u \in [0, 1]$, isolating the dependence on the
inter-antenna spacing $\delta$ inside the integrand. -/
theorem ergodicRate_eq_unit_integral {δ D_y C h : ℝ} (hδ : δ ≠ 0) :
    ergodicRate δ D_y C h =
      (2 / (D_y * Real.log 2)) *
        ∫ y_m in (0 : ℝ)..(D_y / 2),
          ∫ u in (0 : ℝ)..1,
            Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2)) := by
  have hδ2 : δ / 2 ≠ 0 := div_ne_zero hδ two_ne_zero
  rw [ergodicRate_eq_quadrant_integral]
  have hsub : ∀ y_m : ℝ,
      (∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) =
        (δ / 2)⁻¹ *
          ∫ eps in (0 : ℝ)..(δ / 2), Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)) := by
    intro y_m
    have hcomp :=
      intervalIntegral.integral_comp_mul_left
        (f := fun eps : ℝ => Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)))
        (a := (0 : ℝ)) (b := 1) hδ2
    simpa [mul_zero, mul_one, smul_eq_mul] using hcomp
  simp_rw [hsub, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [hδ]
  ring

private lemma continuous_unit_inner_integral {δ C h : ℝ} (hCh : 0 < C + h ^ 2) (hh : h ≠ 0) :
    Continuous (fun y_m : ℝ =>
      ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) := by
  by_cases hδ : δ = 0
  · subst hδ
    have hsimp : (fun y_m : ℝ =>
        ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((0 / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) =
        fun y_m : ℝ => Real.log (1 + C / (y_m ^ 2 + h ^ 2)) := by
      ext y_m
      simp
    rw [hsimp]
    have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    have hlog : (fun y_m : ℝ => Real.log (1 + C / (y_m ^ 2 + h ^ 2))) =
        fun y_m : ℝ => Real.log ((C + h ^ 2) + y_m ^ 2) - Real.log (h ^ 2 + y_m ^ 2) := by
      ext y_m
      have hnum : 0 < (C + h ^ 2) + y_m ^ 2 := add_pos_of_pos_of_nonneg hCh (sq_nonneg y_m)
      have hden : 0 < y_m ^ 2 + h ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg y_m) hh2
      have hden' : 0 < h ^ 2 + y_m ^ 2 := by linarith
      have hrat : 1 + C / (y_m ^ 2 + h ^ 2) =
          ((C + h ^ 2) + y_m ^ 2) / (h ^ 2 + y_m ^ 2) := by
        field_simp [hden.ne', hden'.ne']
        ring
      rw [hrat, Real.log_div hnum.ne' hden'.ne']
    rw [hlog]
    refine Continuous.sub
      (Continuous.log (by fun_prop)
        (fun y_m => ne_of_gt (add_pos_of_pos_of_nonneg hCh (sq_nonneg y_m))))
      (Continuous.log (by fun_prop)
        (fun y_m => ne_of_gt (add_pos_of_pos_of_nonneg hh2 (sq_nonneg y_m))))
  · have hδ2 : δ / 2 ≠ 0 := div_ne_zero hδ two_ne_zero
    have heq : (fun y_m : ℝ =>
        ∫ u in (0 : ℝ)..1, Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) =
        fun y_m : ℝ => (δ / 2)⁻¹ *
          ∫ eps in (0 : ℝ)..(δ / 2), Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)) := by
      ext y_m
      have hcomp :=
        intervalIntegral.integral_comp_mul_left
          (f := fun eps : ℝ => Real.log (1 + C / (eps ^ 2 + y_m ^ 2 + h ^ 2)))
          (a := (0 : ℝ)) (b := 1) hδ2
      simpa [mul_zero, mul_one, smul_eq_mul] using hcomp
    rw [heq]
    simp_rw [integral_eps_log_one_add_snr hCh hh]
    have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    exact continuous_const.mul
      (((continuous_integrand_Ii hCh).add (continuous_integrand_Ij δ hCh)).sub
        ((continuous_integrand_Ii hh2).add (continuous_integrand_Ij δ hh2)))

/-- Strict positivity of the discrete two-state PAS ergodic data rate $\overline{R} > 0$ for
positive parameters $\delta > 0$, $D_y > 0$, $C > 0$, and $h \ne 0$. -/
theorem ergodicRate_pos {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0) :
    0 < ergodicRate δ D_y C h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hCh : 0 < C + h ^ 2 := add_pos hC hh2
  rw [ergodicRate_eq_unit_integral hδ.ne']
  apply mul_pos (div_pos two_pos (mul_pos hDy (Real.log_pos one_lt_two)))
  apply intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_unit_inner_integral hCh hh).intervalIntegrable 0 (D_y / 2))
  · intro y_m
    have hcont_u : Continuous (fun u : ℝ =>
        Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) := by
      refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
      · intro u; positivity
      · intro u; positivity
    apply intervalIntegral.intervalIntegral_pos_of_pos
      (hcont_u.intervalIntegrable 0 1) _ zero_lt_one
    intro u
    apply Real.log_pos
    have : 0 < C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2) := by positivity
    linarith
  · linarith

/-- Strict positivity of the ideal continuous PAS ergodic data rate $R_{\mathrm{c}} > 0$ for
$D_y > 0$, $C > 0$, and $h \ne 0$. -/
theorem continuousErgodicRate_pos {D_y C h : ℝ}
    (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0) :
    0 < continuousErgodicRate D_y C h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [continuousErgodicRate_eq_half_integral]
  apply mul_pos (div_pos two_pos (mul_pos hDy (Real.log_pos one_lt_two)))
  have hcont : Continuous (fun y_m : ℝ => Real.log (1 + C / (h ^ 2 + y_m ^ 2))) := by
    refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
    · intro y_m; positivity
    · intro y_m; positivity
  apply intervalIntegral.intervalIntegral_pos_of_pos
    (hcont.intervalIntegrable 0 (D_y / 2)) _ (by linarith)
  intro y_m
  apply Real.log_pos
  have : 0 < C / (h ^ 2 + y_m ^ 2) := by positivity
  linarith

/-- Antotonicity of the ergodic data rate $\overline{R}$ with respect to the inter-antenna spacing
$\delta$: smaller pinching-antenna spacing yields a higher ergodic data rate
(`main.tex`, Section IV, lines 604, 699). -/
theorem ergodicRate_antitone_delta {δ₁ δ₂ D_y C h : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (hDy : 0 < D_y) (hC : 0 ≤ C) (hh : h ≠ 0) :
    ergodicRate δ₂ D_y C h ≤ ergodicRate δ₁ D_y C h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hCh : 0 < C + h ^ 2 := add_pos_of_nonneg_of_pos hC hh2
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ
  rw [ergodicRate_eq_unit_integral hδ₂.ne', ergodicRate_eq_unit_integral hδ₁.ne']
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg zero_le_two (mul_nonneg hDy.le (Real.log_nonneg one_le_two)))
  refine intervalIntegral.integral_mono (by linarith)
    ((continuous_unit_inner_integral hCh hh).intervalIntegrable 0 (D_y / 2))
    ((continuous_unit_inner_integral hCh hh).intervalIntegrable 0 (D_y / 2)) fun y_m => ?_
  have hcont : ∀ δ : ℝ, Continuous (fun u : ℝ =>
      Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) := by
    intro δ
    refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
    · intro u; positivity
    · intro u; positivity
  refine intervalIntegral.integral_mono zero_le_one
    ((hcont δ₂).intervalIntegrable 0 1) ((hcont δ₁).intervalIntegrable 0 1) fun u => ?_
  apply Real.log_le_log (by positivity)
  have hsq : (δ₁ / 2 * u) ^ 2 ≤ (δ₂ / 2 * u) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg u)
  have hdiv : C / ((δ₂ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2) ≤
      C / ((δ₁ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2) :=
    div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  linarith

/-- Monotonicity of the ergodic data rate $\overline{R}$ with respect to the number of pinching
antennas $M$: increasing $M$ for a fixed waveguide length $D_x > 0$ decreases $\delta = D_x / M$
and therefore increases the ergodic data rate (`main.tex`, Section IV, Figs. 2–3). -/
theorem ergodicRate_mono_numAntennas {D_x D_y C h : ℝ} {M₁ M₂ : ℕ}
    (hDx : 0 < D_x) (hDy : 0 < D_y) (hC : 0 ≤ C) (hh : h ≠ 0)
    (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) :
    ergodicRate (paSpacing D_x M₁) D_y C h ≤ ergodicRate (paSpacing D_x M₂) D_y C h := by
  have hM₂ : 0 < M₂ := hM₁.trans_le hM
  apply ergodicRate_antitone_delta (paSpacing_pos hDx hM₂) _ hDy hC hh
  rw [paSpacing_def, paSpacing_def]
  exact div_le_div_of_nonneg_left hDx.le (Nat.cast_pos.mpr hM₁) (Nat.cast_le.mpr hM)

/-- The discrete two-state PAS ergodic data rate $\overline{R}$ is bounded above by the ideal
continuous PAS ergodic data rate $R_{\mathrm{c}}$ (`main.tex`, Section III, Eq. (14) and
Section IV, Fig. 3). -/
theorem ergodicRate_le_continuousErgodicRate {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hC : 0 ≤ C) (hh : h ≠ 0) :
    ergodicRate δ D_y C h ≤ continuousErgodicRate D_y C h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hCh : 0 < C + h ^ 2 := add_pos_of_nonneg_of_pos hC hh2
  rw [ergodicRate_eq_unit_integral hδ.ne', continuousErgodicRate_eq_half_integral]
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg zero_le_two (mul_nonneg hDy.le (Real.log_nonneg one_le_two)))
  have hcont_c : Continuous (fun y_m : ℝ => Real.log (1 + C / (h ^ 2 + y_m ^ 2))) := by
    refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
    · intro y_m; positivity
    · intro y_m; positivity
  refine intervalIntegral.integral_mono (by linarith)
    ((continuous_unit_inner_integral hCh hh).intervalIntegrable 0 (D_y / 2))
    (hcont_c.intervalIntegrable 0 (D_y / 2)) fun y_m => ?_
  have hconst : Real.log (1 + C / (h ^ 2 + y_m ^ 2)) =
      ∫ _ : ℝ in (0 : ℝ)..1, Real.log (1 + C / (h ^ 2 + y_m ^ 2)) := by
    simp
  rw [hconst]
  have hcont_u : Continuous (fun u : ℝ =>
      Real.log (1 + C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2))) := by
    refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) ?_)) ?_
    · intro u; positivity
    · intro u; positivity
  refine intervalIntegral.integral_mono zero_le_one
    (hcont_u.intervalIntegrable 0 1) intervalIntegrable_const fun u => ?_
  apply Real.log_le_log (by positivity)
  have hsq : 0 ≤ (δ / 2 * u) ^ 2 := sq_nonneg _
  have hdiv : C / ((δ / 2 * u) ^ 2 + y_m ^ 2 + h ^ 2) ≤ C / (h ^ 2 + y_m ^ 2) :=
    div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  linarith

/-- Strict positivity of the pinching discretization efficiency $\overline{\eta}_r > 0$. -/
theorem pinchingDiscretizationEfficiency_pos {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0) :
    0 < pinchingDiscretizationEfficiency δ D_y C h :=
  div_pos (ergodicRate_pos hδ hDy hC hh) (continuousErgodicRate_pos hDy hC hh)

/-- The pinching discretization efficiency satisfies $\overline{\eta}_r \le 1$, reflecting that the
discrete two-state PAS rate cannot exceed the ideal continuous PAS benchmark rate
(`main.tex`, Section III, Eq. (14) and Section IV, Fig. 3). -/
theorem pinchingDiscretizationEfficiency_le_one {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0) :
    pinchingDiscretizationEfficiency δ D_y C h ≤ 1 :=
  (div_le_one (continuousErgodicRate_pos hDy hC hh)).mpr
    (ergodicRate_le_continuousErgodicRate hδ hDy hC.le hh)

/-- Combined efficiency bounds $0 < \overline{\eta}_r \le 1$. -/
theorem pinchingDiscretizationEfficiency_mem_Ioc {δ D_y C h : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0) :
    pinchingDiscretizationEfficiency δ D_y C h ∈ Set.Ioc 0 1 :=
  ⟨pinchingDiscretizationEfficiency_pos hδ hDy hC hh,
    pinchingDiscretizationEfficiency_le_one hδ hDy hC hh⟩

/-- Monotonicity of the pinching discretization efficiency $\overline{\eta}_r$ with respect to the
number of pinching antennas $M$: adding pinching antennas increases $\overline{\eta}_r$ toward $1$
(`main.tex`, Section IV, Fig. 3, line 699). -/
theorem pinchingDiscretizationEfficiency_mono_numAntennas {D_x D_y C h : ℝ} {M₁ M₂ : ℕ}
    (hDx : 0 < D_x) (hDy : 0 < D_y) (hC : 0 < C) (hh : h ≠ 0)
    (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) :
    pinchingDiscretizationEfficiency (paSpacing D_x M₁) D_y C h ≤
      pinchingDiscretizationEfficiency (paSpacing D_x M₂) D_y C h :=
  div_le_div_of_nonneg_right
    (ergodicRate_mono_numAntennas hDx hDy hC.le hh hM₁ hM)
    (continuousErgodicRate_pos hDy hC hh).le

/-! ### 4. Section IV Concrete Deployment Specialization (Non-Vacuity Verification) -/

/-- Concrete instantiation of **Proposition 1**, PDE bounds $0 < \overline{\eta}_r \le 1$, and
antenna-count monotonicity ($M = 1 \le 2 \le 10$) on the Section IV deployment geometry
$D_x = 10\text{ m}$, $D_y = 10\text{ m}$, $h = 3\text{ m}$ (`main.tex`, Section IV, line 400 and
Figs. 2a, 3). -/
theorem sectionIV_deployment_verification {C : ℝ} (hC : 0 < C) :
    ergodicRate (paSpacing 10 1) 10 C 3 = closedFormErgodicRate (paSpacing 10 1) 10 C 3 ∧
    ergodicRate (paSpacing 10 2) 10 C 3 = closedFormErgodicRate (paSpacing 10 2) 10 C 3 ∧
    ergodicRate (paSpacing 10 10) 10 C 3 = closedFormErgodicRate (paSpacing 10 10) 10 C 3 ∧
    ergodicRate (paSpacing 10 1) 10 C 3 ≤ ergodicRate (paSpacing 10 2) 10 C 3 ∧
    ergodicRate (paSpacing 10 2) 10 C 3 ≤ ergodicRate (paSpacing 10 10) 10 C 3 ∧
    pinchingDiscretizationEfficiency (paSpacing 10 2) 10 C 3 ∈ Set.Ioc 0 1 ∧
    pinchingDiscretizationEfficiency (paSpacing 10 1) 10 C 3 ≤
      pinchingDiscretizationEfficiency (paSpacing 10 2) 10 C 3 ∧
    pinchingDiscretizationEfficiency (paSpacing 10 2) 10 C 3 ≤
      pinchingDiscretizationEfficiency (paSpacing 10 10) 10 C 3 := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ergodicRate_eq_closedFormErgodicRate_of_nonneg
      (paSpacing_pos h10 (by decide)) hC.le h3
  · exact ergodicRate_eq_closedFormErgodicRate_of_nonneg
      (paSpacing_pos h10 (by decide)) hC.le h3
  · exact ergodicRate_eq_closedFormErgodicRate_of_nonneg
      (paSpacing_pos h10 (by decide)) hC.le h3
  · exact ergodicRate_mono_numAntennas h10 h10 hC.le h3 (by decide) (by decide)
  · exact ergodicRate_mono_numAntennas h10 h10 hC.le h3 (by decide) (by decide)
  · exact pinchingDiscretizationEfficiency_mem_Ioc
      (paSpacing_pos h10 (by decide)) h10 hC h3
  · exact pinchingDiscretizationEfficiency_mono_numAntennas
      h10 h10 hC h3 (by decide) (by decide)
  · exact pinchingDiscretizationEfficiency_mono_numAntennas
      h10 h10 hC h3 (by decide) (by decide)

end Papers.arxiv_2511_01798
