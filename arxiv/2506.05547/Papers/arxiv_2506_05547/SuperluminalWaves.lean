module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05547.Errata
public import Papers.arxiv_2506_05547.PeriodicWaves
public import Papers.arxiv_2506_05547.WeakSolutionsBase

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Superluminal Traveling Waves (`\eqref{KF4}`, Remark 4.3) for `arXiv:2506.05547`

This module formalizes the valid mathematical statements of Remark 4.3 (`\label{KF4}`, lines
868–872) of `klein-gordon-cubic4.tex` concerning the superluminal
regime $|c| > 1$ ($\tau := c^2 - 1 = -\omega > 0$):

1. Equivalence of the traveling-wave ODE `\eqref{KF3}` with `-\tau h'' + h - h^3 = 0`
   (`\eqref{KF4}`, `superluminal_ode_equiv`).
2. The periodic cnoidal wave family
   $$h_{\mathrm{cn}, k}(x) = \sqrt{\frac{2k^2}{2k^2 - 1}}\,\mathrm{cn}\!\left(\frac{4K(k)}{L}x;
   k\right), \qquad \tau_{\mathrm{cn}}(L, k) = \frac{L^2}{16 K(k)^2 (2k^2 - 1)} > 0$$
   for $1/2 < k^2 < 1$, proving $L$-periodicity, $C^\infty$ smoothness, exact solution of
   `\eqref{KF4}`, and the zero spatial mean property placing $h_{\mathrm{cn}, k} \in
   H^m_{\mathrm{per}, m}([0, L])$ (`cnoidalWaveHPer`).
3. Contrast with the positive superluminal dnoidal family (`dnoidalWaveFun` from
   `Papers.«arxiv-2506.05547».Errata`), whose strict positivity gives strictly positive spatial mean
   so it does not lie in $H^1_{\mathrm{per}, m}([0, L])$.
4. The general $C^1$ traveling-wave derivative formulas $d'(c) = -\mathcal{F}(h_c, c h_c')$ and
   $d''(c) = -\frac{d}{dc}(c \int_0^L (h_c')^2\,dx)$ (`general_travelingWaveAction_deriv`),
   valid along any differentiable branch $c \mapsto h_c \in H^1_{\mathrm{per}}([0, L])$ solving
   the traveling-wave weak ODE (covering both subluminal and superluminal regimes).

## Main declarations

* `Papers.«arxiv-2506.05547».superluminal_ode_equiv`: equivalence of `\eqref{KF3}` and
  `\eqref{KF4}` for $|c| > 1$.
* `Papers.«arxiv-2506.05547».cnoidalWaveSpeedSq`, `cnoidalWaveSpeed`, `cnoidalWaveFun`,
  `cnoidalWaveFun_periodic`, `integral_cnoidalWaveFun_eq_zero`, `contDiff_cnoidalWaveFun`,
  `cnoidalWave_solves_ode`, `cnoidalWaveHPer`: superluminal periodic cnoidal waves solving
  `\eqref{KF4}` with zero spatial mean.
* `Papers.«arxiv-2506.05547».integral_dnoidalWaveFun_pos`,
  `dnoidalWave_not_zeroMean`: positive mean of the superluminal dnoidal wave.
* `Papers.«arxiv-2506.05547».general_travelingWaveAction_deriv`: general $C^1$ traveling-wave
  identities $d'(c) = -\mathcal{F}(h_c, c h_c')$ and
  $d''(c) = -\frac{d}{dc}(c \int_0^L (h_c')^2\,dx)$.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 4, Remark 4.3 (`\label{KF4}`, lines 868–872): `superluminal_ode_equiv`,
    `cnoidalWave_solves_ode`, `cnoidalWaveHPer`, `integral_dnoidalWaveFun_pos`,
    `general_travelingWaveAction_deriv`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Real Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2506_05547

/-! ### 1. Superluminal ODE `\eqref{KF4}` and Periodic Cnoidal Waves -/

section SuperluminalCnoidal

/-- Equivalence between `\eqref{KF3}` and `\eqref{KF4}` in the superluminal regime $|c| > 1$:
setting $\tau := c^2 - 1 > 0$, $-(1 - c^2) h'' - h + h^3 = 0 \iff -\tau h'' + h - h^3 = 0$. -/
theorem superluminal_ode_equiv {c : ℝ} (hc : 1 < |c|) (h'' h : ℝ) :
    let τ : ℝ := c ^ 2 - 1
    0 < τ ∧ (-(1 - c ^ 2) * h'' - h + h ^ 3 = 0 ↔ -τ * h'' + h - h ^ 3 = 0) := by
  have h1c : 1 < c ^ 2 := by nlinarith [sq_abs c]
  refine ⟨by linarith, ?_⟩
  constructor <;> intro heq <;> linarith

/-- Dispersion parameter $\tau_{\mathrm{cn}}(L, k) = c^2 - 1 > 0$ for the periodic cnoidal wave:
$$\tau_{\mathrm{cn}}(L, k) = \frac{L^2}{16 K(k)^2 (2 k^2 - 1)}.$$ -/
def cnoidalWaveSpeedSq (L k : ℝ) : ℝ :=
  L ^ 2 / (16 * legendreK k ^ 2 * (2 * k ^ 2 - 1))

/-- Definitional unfolding of `cnoidalWaveSpeedSq`. -/
theorem cnoidalWaveSpeedSq_def (L k : ℝ) :
    cnoidalWaveSpeedSq L k = L ^ 2 / (16 * legendreK k ^ 2 * (2 * k ^ 2 - 1)) := by rfl

/-- Superluminal wave speed $c_{\mathrm{cn}}(L, k) = \sqrt{1 + \tau_{\mathrm{cn}}(L, k)} > 1$
associated with `cnoidalWaveFun L k`. -/
def cnoidalWaveSpeed (L k : ℝ) : ℝ :=
  Real.sqrt (1 + cnoidalWaveSpeedSq L k)

/-- Positivity of `cnoidalWaveSpeedSq` and $1 < \mathrm{cnoidalWaveSpeed}\ L\ k$ for
$1/2 < k^2 < 1$. -/
theorem cnoidalWaveSpeed_gt_one {L k : ℝ} (hL : 0 < L) (hk_lo : 1 / 2 < k ^ 2)
    (hk_hi : k ^ 2 < 1) :
    0 < cnoidalWaveSpeedSq L k ∧ 1 < cnoidalWaveSpeed L k := by
  have hK := legendreK_pos hk_hi
  have h2k : 0 < 2 * k ^ 2 - 1 := by linarith
  have hτ : 0 < cnoidalWaveSpeedSq L k := by
    rw [cnoidalWaveSpeedSq_def]; positivity
  refine ⟨hτ, ?_⟩
  rw [cnoidalWaveSpeed, Real.lt_sqrt (by positivity)]
  linarith

/-- Periodic cnoidal traveling wave solution to `\eqref{KF4}` (`-\tau h'' + h - h^3 = 0`) for
$1/2 < k^2 < 1$:
$$h_{\mathrm{cn}, k}(x) = \sqrt{\frac{2 k^2}{2 k^2 - 1}}\,
\mathrm{cn}\!\left(\frac{4 K(k)}{L} x; k\right).$$ -/
def cnoidalWaveFun (L k x : ℝ) : ℝ :=
  Real.sqrt (2 * k ^ 2 / (2 * k ^ 2 - 1)) * jacobiCn k ((4 * legendreK k / L) * x)

/-- Definitional unfolding of `cnoidalWaveFun`. -/
theorem cnoidalWaveFun_def (L k x : ℝ) :
    cnoidalWaveFun L k x =
      Real.sqrt (2 * k ^ 2 / (2 * k ^ 2 - 1)) * jacobiCn k ((4 * legendreK k / L) * x) := by
  rfl

/-- Periodicity of `cnoidalWaveFun L k` with period $L$ for $L > 0$ and $k^2 < 1$. -/
theorem cnoidalWaveFun_periodic {L k : ℝ} (hL : 0 < L) (hk_hi : k ^ 2 < 1) :
    Function.Periodic (cnoidalWaveFun L k) L := fun x ↦ by
  simp only [cnoidalWaveFun]
  rw [show (4 * legendreK k / L) * (x + L) = (4 * legendreK k / L) * x + 4 * legendreK k by
    field_simp [hL.ne'], jacobiCn_periodic hk_hi]

/-- Half-period antiperiodicity $h_{\mathrm{cn}, k}(x + L / 2) = -h_{\mathrm{cn}, k}(x)$. -/
theorem cnoidalWaveFun_antiperiodic_half {L k : ℝ} (hL : 0 < L) (hk_hi : k ^ 2 < 1) (x : ℝ) :
    cnoidalWaveFun L k (x + L / 2) = -cnoidalWaveFun L k x := by
  simp only [cnoidalWaveFun]
  rw [show (4 * legendreK k / L) * (x + L / 2) = (4 * legendreK k / L) * x + 2 * legendreK k by
    field_simp [hL.ne']; ring, jacobiCn_antiperiodic hk_hi, mul_neg]

private theorem contDiff_jacobiCn_of_sq_lt_one {k : ℝ} (hk_hi : k ^ 2 < 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jacobiCn k) := by
  have hnat : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (jacobiSn k) ∧
      ContDiff ℝ (n : WithTop ℕ∞) (jacobiCn k) ∧ ContDiff ℝ (n : WithTop ℕ∞) (jacobiDn k) := by
    intro n; induction n with
    | zero =>
      simpa only [Nat.cast_zero, contDiff_zero] using
        ⟨continuous_jacobiSn k, continuous_jacobiCn k, continuous_jacobiDn k⟩
    | succ n ih =>
      simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨⟨fun u ↦ (hasDerivAt_jacobiSn hk_hi u).differentiableAt, fun h ↦ by simp at h, ?_⟩,
        ⟨fun u ↦ (hasDerivAt_jacobiCn hk_hi u).differentiableAt, fun h ↦ by simp at h, ?_⟩,
        ⟨fun u ↦ (hasDerivAt_jacobiDn hk_hi u).differentiableAt, fun h ↦ by simp at h, ?_⟩⟩
      · rw [show deriv (jacobiSn k) = fun u ↦ jacobiCn k u * jacobiDn k u from
          funext fun u ↦ (hasDerivAt_jacobiSn hk_hi u).deriv]
        exact ih.2.1.mul ih.2.2
      · rw [show deriv (jacobiCn k) = fun u ↦ -jacobiSn k u * jacobiDn k u from
          funext fun u ↦ (hasDerivAt_jacobiCn hk_hi u).deriv]
        exact ih.1.neg.mul ih.2.2
      · rw [show deriv (jacobiDn k) = fun u ↦ -k ^ 2 * jacobiSn k u * jacobiCn k u from
          funext fun u ↦ (hasDerivAt_jacobiDn hk_hi u).deriv]
        exact (contDiff_const.mul ih.1).mul ih.2.1
  rw [contDiff_infty]; exact fun n ↦ (hnat n).2.1

/-- Smoothness ($C^\infty$) of `cnoidalWaveFun L k` on $\mathbb{R}$ for $k^2 < 1$. -/
theorem contDiff_cnoidalWaveFun (L : ℝ) {k : ℝ} (hk_hi : k ^ 2 < 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cnoidalWaveFun L k) :=
  contDiff_const.mul ((contDiff_jacobiCn_of_sq_lt_one hk_hi).comp (contDiff_const.mul contDiff_id))

/-- Zero spatial mean $\int_0^L h_{\mathrm{cn}, k}(x)\,dx = 0$ (Remark 4.3, `\label{KF4}`). -/
theorem integral_cnoidalWaveFun_eq_zero {L k : ℝ} (hL : 0 < L) (hk_hi : k ^ 2 < 1) :
    ∫ x in (0 : ℝ)..L, cnoidalWaveFun L k x = 0 := by
  have hcont := (contDiff_cnoidalWaveFun L hk_hi).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (L / 2))
    (hcont.intervalIntegrable (μ := volume) (L / 2) L)
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x ↦ cnoidalWaveFun L k x) (L / 2) (a := 0) (b := L / 2)
  rw [zero_add, show L / 2 + L / 2 = L by ring] at hshift
  have hneg : ∫ x in (0 : ℝ)..(L / 2), cnoidalWaveFun L k (x + L / 2) =
      -(∫ x in (0 : ℝ)..(L / 2), cnoidalWaveFun L k x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ cnoidalWaveFun_antiperiodic_half hL hk_hi x
  linarith

private theorem hasDerivAt_deriv_jacobiCn {k : ℝ} (hk_hi : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiCn k))
      ((2 * k ^ 2 - 1) * jacobiCn k u - 2 * k ^ 2 * jacobiCn k u ^ 3) u := by
  rw [show deriv (jacobiCn k) = fun t ↦ -jacobiSn k t * jacobiDn k t from
    funext fun t ↦ (hasDerivAt_jacobiCn hk_hi t).deriv]
  convert ((hasDerivAt_jacobiSn hk_hi u).neg).fun_mul (hasDerivAt_jacobiDn hk_hi u) using 1
  have h1 : jacobiSn k u ^ 2 = 1 - jacobiCn k u ^ 2 := by linarith [jacobiSn_sq_add_jacobiCn_sq k u]
  have h2 := jacobiDn_sq hk_hi.le u
  simp only [Pi.neg_apply]
  refine (Eq.symm ?_)
  calc -(jacobiCn k u * jacobiDn k u) * jacobiDn k u +
        (-jacobiSn k u) * (-k ^ 2 * jacobiSn k u * jacobiCn k u)
      = -(jacobiCn k u) * jacobiDn k u ^ 2 + k ^ 2 * jacobiSn k u ^ 2 * jacobiCn k u := by ring
    _ = (2 * k ^ 2 - 1) * jacobiCn k u - 2 * k ^ 2 * jacobiCn k u ^ 3 := by rw [h2, h1]; ring

/-- Exact superluminal traveling-wave ODE `\eqref{KF4}`: for $L > 0$, $1/2 < k^2 < 1$, and
$\tau = \mathrm{cnoidalWaveSpeedSq}\ L\ k = \mathrm{cnoidalWaveSpeed}\ L\ k^2 - 1 > 0$, the
cnoidal wave $h = h_{\mathrm{cn}, k}$ satisfies $-\tau h''(x) + h(x) - h(x)^3 = 0$ for all
$x \in \mathbb{R}$. -/
theorem cnoidalWave_solves_ode {L k : ℝ} (hL : 0 < L) (hk_lo : 1 / 2 < k ^ 2)
    (hk_hi : k ^ 2 < 1) (x : ℝ) :
    -(cnoidalWaveSpeedSq L k) * deriv (deriv (cnoidalWaveFun L k)) x +
      cnoidalWaveFun L k x - cnoidalWaveFun L k x ^ 3 = 0 := by
  have hK := legendreK_pos hk_hi
  have h2k : 0 < 2 * k ^ 2 - 1 := by linarith
  let A : ℝ := Real.sqrt (2 * k ^ 2 / (2 * k ^ 2 - 1))
  let b : ℝ := 4 * legendreK k / L
  have hA_sq : A ^ 2 = 2 * k ^ 2 / (2 * k ^ 2 - 1) := Real.sq_sqrt (by positivity)
  have hlin (t : ℝ) : HasDerivAt (fun s : ℝ ↦ b * s) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  have hd1 (t : ℝ) : HasDerivAt (cnoidalWaveFun L k)
      (A * b * (deriv (jacobiCn k) ∘ fun u ↦ b * u) t) t := by
    have hdc := ((hasDerivAt_jacobiCn hk_hi (b * t)).congr_deriv
      (hasDerivAt_jacobiCn hk_hi (b * t)).deriv.symm).comp t (hlin t)
    change HasDerivAt (fun s ↦ A * (jacobiCn k ∘ fun u ↦ b * u) s) _ t
    convert hdc.const_mul A using 1
    dsimp only [Function.comp_apply]; ring
  have hderiv1 : deriv (cnoidalWaveFun L k) =
      fun t ↦ A * b * (deriv (jacobiCn k) ∘ fun u ↦ b * u) t :=
    funext fun t ↦ (hd1 t).deriv
  rw [hderiv1, (((hasDerivAt_deriv_jacobiCn hk_hi (b * x)).comp x (hlin x)).const_mul
    (A * b)).deriv, cnoidalWaveSpeedSq_def]
  change -(L ^ 2 / (16 * legendreK k ^ 2 * (2 * k ^ 2 - 1))) *
      (A * b * (((2 * k ^ 2 - 1) * jacobiCn k (b * x) - 2 * k ^ 2 * jacobiCn k (b * x) ^ 3) *
        b)) +
    A * jacobiCn k (b * x) - (A * jacobiCn k (b * x)) ^ 3 = 0
  rw [mul_pow, show A ^ 3 = A * A ^ 2 by ring, hA_sq]
  dsimp only [b]; field_simp [hL.ne', hK.ne', h2k.ne']; ring

/-- Zero-mean periodic Sobolev element `cnoidalWaveHPer : HPerM L m` of the superluminal cnoidal
traveling wave (Remark 4.3, `\label{KF4}`). -/
def cnoidalWaveHPer (L k : ℝ) [hL : Fact (0 < L)] (hk_hi : k ^ 2 < 1) (m : ℕ) : HPerM L m :=
  have hper := cnoidalWaveFun_periodic hL.out hk_hi
  let hdiff := contDiff_cnoidalWaveFun L hk_hi
  let u := smoothPeriodicToHPer L (cnoidalWaveFun L k) hdiff hper m
  ⟨u, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have hae := (ae_periodicBoxMeasure_iff hL.out).1
      (smoothPeriodicToHPer_val_ae_eq (cnoidalWaveFun L k) hdiff hper m)
    rw [torusCosCoeff_congr_ae hae 0, torusCosCoeff_zero]
    have hint_eq := integral_periodicLiftTorus_eq hL.out hdiff.continuous
    rw [integral_periodicBoxMeasure_real hL.out.le, integral_cnoidalWaveFun_eq_zero hL.out hk_hi,
      pow_one] at hint_eq
    exact (mul_eq_zero.1 hint_eq).resolve_left hL.out.ne'⟩

/-- Underlying `HPer L m` element of `cnoidalWaveHPer`. -/
theorem cnoidalWaveHPer_coe {L k : ℝ} [hL : Fact (0 < L)] (hk_hi : k ^ 2 < 1) (m : ℕ) :
    (cnoidalWaveHPer L k hk_hi m).1 =
      smoothPeriodicToHPer L (cnoidalWaveFun L k) (contDiff_cnoidalWaveFun L hk_hi)
        (cnoidalWaveFun_periodic hL.out hk_hi) m := by
  rfl

/-- Positive spatial mean of the superluminal dnoidal wave `dnoidalWaveFun L k`, contrasting with
the zero-mean property of `cnoidalWaveHPer` (Remark 4.3, `\label{KF4}`). -/
theorem integral_dnoidalWaveFun_pos {L k : ℝ} (hL : 0 < L) (hk_hi : k ^ 2 < 1) :
    0 < ∫ x in (0 : ℝ)..L, dnoidalWaveFun L k x :=
  intervalIntegral.integral_pos hL (contDiff_dnoidalWaveFun L hk_hi).continuous.continuousOn
    (fun x _ ↦ (dnoidalWaveFun_pos hk_hi x).le) ⟨0, ⟨le_rfl, hL.le⟩, dnoidalWaveFun_pos hk_hi 0⟩

/-- Consequently, `dnoidalWaveFun L k` does not belong to `HPerM L m` (it has strictly positive
spatial mean). -/
theorem dnoidalWave_not_zeroMean {L k : ℝ} [hL : Fact (0 < L)] (hk_hi : k ^ 2 < 1) (m : ℕ) :
    ¬ IsPeriodicZeroMean (PeriodicSobolev.toL2
      (smoothPeriodicToHPer L (dnoidalWaveFun L k) (contDiff_dnoidalWaveFun L hk_hi)
        (dnoidalWaveFun_periodic hL.out hk_hi) m)) := by
  intro hzm
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hzm
  have hae := (ae_periodicBoxMeasure_iff hL.out).1
    (smoothPeriodicToHPer_val_ae_eq (dnoidalWaveFun L k) (contDiff_dnoidalWaveFun L hk_hi)
      (dnoidalWaveFun_periodic hL.out hk_hi) m)
  rw [torusCosCoeff_congr_ae hae 0, torusCosCoeff_zero] at hzm
  have hint_eq := integral_periodicLiftTorus_eq hL.out (contDiff_dnoidalWaveFun L hk_hi).continuous
  rw [integral_periodicBoxMeasure_real hL.out.le, pow_one, hzm, mul_zero] at hint_eq
  linarith [integral_dnoidalWaveFun_pos hL.out hk_hi]

end SuperluminalCnoidal

/-! ### 2. General $C^1$ Traveling-Wave Action Derivative $d'(c)$ and $d''(c)$ (Remark 4.3) -/

section GeneralActionDeriv

/-- General traveling-wave action/momentum derivative formulas (Remark 4.3, `\label{KF4}`,
lines 869–870): along any open speed interval $U \subseteq \mathbb{R}$ and any differentiable
curve $c \mapsto h_c \in H^1_{\mathrm{per}}([0, L])$ solving the traveling-wave weak ODE
$$(1 - c^2)\langle \partial_x h_c, \partial_x v\rangle_{L^2} - \langle h_c, v\rangle_{L^2} +
\int_0^L h_c^3 v\,dx = 0 \qquad \forall v \in H^1_{\mathrm{per}}([0, L])$$
(covering both $-\omega h'' - h + h^3 = 0$ for $\omega = 1 - c^2 > 0$ and $-\tau h'' + h - h^3 = 0$
for $\tau = c^2 - 1 > 0$), the action $d(c) = \mathcal{G}_c(h_c, c h'_c)$ satisfies
$$d'(c) = -\mathcal{F}(h_c, c h'_c) = -c \int_0^L (h'_c)^2\,dx, \qquad
d''(c) = -\frac{d}{dc}\left(c \int_0^L (h'_c)^2\,dx\right).$$ -/
theorem general_travelingWaveAction_deriv {L : ℝ} [Fact (0 < L)] {U : Set ℝ} (hU : IsOpen U)
    (h_curve : ℝ → HPer L 1) (hd : ∀ c ∈ U, HasDerivAt h_curve (deriv h_curve c) c)
    (hweak : ∀ c ∈ U, ∀ v : HPer L 1,
      (1 - c ^ 2) * l2Inner L (dxCLM L 0 (h_curve c)) (dxCLM L 0 v) -
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (h_curve c))
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) +
        ∫ z, ((h_curve c).val : UnitAddTorus (Fin 1) → ℝ) z ^ 3 *
          (v.val : UnitAddTorus (Fin 1) → ℝ) z ∂(periodicBoxMeasure 1 L) = 0) :
    let d : ℝ → ℝ := fun c ↦ actionFunctional L c (h_curve c, c • dxCLM L 0 (h_curve c))
    let F : ℝ → ℝ := fun c ↦ momentumFunctional L (h_curve c, c • dxCLM L 0 (h_curve c))
    (∀ c : ℝ, F c = c * ‖PeriodicSobolev.toL2 (dxCLM L 0 (h_curve c))‖ ^ 2) ∧
    (∀ c ∈ U, HasDerivAt d (-F c) c) ∧
    (∀ c ∈ U, deriv (deriv d) c =
      -deriv (fun t ↦ t * ‖PeriodicSobolev.toL2 (dxCLM L 0 (h_curve t))‖ ^ 2) c) := by
  intro d F
  have hF_eq (c : ℝ) : F c = c * ‖PeriodicSobolev.toL2 (dxCLM L 0 (h_curve c))‖ ^ 2 := by
    dsimp only [F]
    rw [momentumFunctional_def, l2Inner_def, PeriodicSobolev.toL2.map_smul, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hd_first : ∀ c ∈ U, HasDerivAt d (-F c) c := fun c hc ↦ by
    let η := deriv h_curve c
    let ψ_fn : ℝ → L2Per L := fun s ↦ s • dxCLM L 0 (h_curve s)
    let ζ₀ : L2Per L := dxCLM L 0 (h_curve c) + c • dxCLM L 0 η
    have hd_h := hd c hc
    have hd_dxh : HasDerivAt (fun s ↦ dxCLM L 0 (h_curve s)) (dxCLM L 0 η) c :=
      (dxCLM L 0).hasFDerivAt.comp_hasDerivAt c hd_h
    have hd_ψ : HasDerivAt ψ_fn ζ₀ c :=
      ((hasDerivAt_id c).smul hd_dxh).congr_deriv (by simp [ζ₀]; module)
    have hd_h0 : HasDerivAt (fun s ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1) (h_curve s))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) η) c :=
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1)).hasFDerivAt.comp_hasDerivAt c hd_h
    have hd_n1 := (norm_toL2_sq_derivWithin hd_dxh.hasDerivWithinAt).hasDerivAt
      (isOpen_univ.mem_nhds trivial)
    have hd_n2 := (norm_toL2_sq_derivWithin hd_ψ.hasDerivWithinAt).hasDerivAt
      (isOpen_univ.mem_nhds trivial)
    have hd_n0 := (norm_toL2_sq_derivWithin hd_h0.hasDerivWithinAt).hasDerivAt
      (isOpen_univ.mem_nhds trivial)
    let i01 : HPer L 1 →L[ℝ] L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1)
    have hd_sq_h : HasDerivAt (fun s ↦ mulH1L2CLM L (h_curve s) (i01 (h_curve s)))
        ((2 : ℝ) • mulH1L2CLM L (h_curve c) (i01 η)) c := by
      have h1 := ((mulH1L2CLM L).isBoundedBilinearMap.hasFDerivAt
        (h_curve c, i01 (h_curve c))).comp_hasDerivAt c (hd_h.prodMk hd_h0)
      have h2 : ((mulH1L2CLM L).isBoundedBilinearMap.deriv (h_curve c, i01 (h_curve c)))
            (η, i01 η) = (2 : ℝ) • mulH1L2CLM L (h_curve c) (i01 η) := by
        rw [IsBoundedBilinearMap.deriv_apply]; dsimp only
        rw [mulH1L2CLM_comm_H1 η (h_curve c), two_smul]
      exact h2 ▸ h1
    have hd_l4 : HasDerivAt (fun s ↦ l4Integral L (h_curve s))
        (4 * ∫ z, ((h_curve c).val : UnitAddTorus (Fin 1) → ℝ) z ^ 3 *
          (η.val : UnitAddTorus (Fin 1) → ℝ) z ∂(periodicBoxMeasure 1 L)) c := by
      have h_inner := ((l2Inner_derivWithin (s := Set.univ) hd_sq_h.hasDerivWithinAt
          hd_sq_h.hasDerivWithinAt).hasDerivAt
          (isOpen_univ.mem_nhds trivial)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ l4Integral_eq_l2Inner_sq (h_curve s))
      refine h_inner.congr_deriv ?_
      have hsym : l2Inner L ((2 : ℝ) • mulH1L2CLM L (h_curve c) (i01 η))
            (mulH1L2CLM L (h_curve c) (i01 (h_curve c))) +
          l2Inner L (mulH1L2CLM L (h_curve c) (i01 (h_curve c)))
            ((2 : ℝ) • mulH1L2CLM L (h_curve c) (i01 η)) =
          4 * l2Inner L (mulH1L2CLM L (h_curve c) (i01 (h_curve c)))
            (mulH1L2CLM L (h_curve c) (i01 η)) := by
        simp only [l2Inner_def, PeriodicSobolev.toL2.map_smul, real_inner_smul_left,
          real_inner_smul_right]
        rw [real_inner_comm (PeriodicSobolev.toL2 (mulH1L2CLM L (h_curve c) (i01 (h_curve c))))]
        ring
      rw [hsym, l2Inner_def, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [mulH1L2_ae_eq_val (h_curve c) (i01 (h_curve c)),
        mulH1L2_ae_eq_val (h_curve c) (i01 η)] with z h1 h2
      simp only [PeriodicSobolev.toL2_apply, RCLike.inner_apply, conj_trivial, mulH1L2CLM_apply]
      rw [h1, h2]; simp only [i01, PeriodicSobolev.val_toLower]; ring
    have hd_E := (((hd_n1.add hd_n2).sub hd_n0).add (hd_l4.const_mul (1 / 2 : ℝ))).const_mul
      (1 / 2 : ℝ)
    have hd_F : HasDerivAt (fun s ↦ momentumFunctional L (h_curve s, ψ_fn s))
        (l2Inner L (dxCLM L 0 η) (ψ_fn c) + l2Inner L (dxCLM L 0 (h_curve c)) ζ₀) c :=
      ((l2Inner_derivWithin (s := Set.univ) hd_dxh.hasDerivWithinAt
          hd_ψ.hasDerivWithinAt).hasDerivAt
        (isOpen_univ.mem_nhds trivial)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ momentumFunctional_def (h_curve s, ψ_fn s))
    have hd_G := hd_E.sub ((hasDerivAt_id c).mul hd_F)
    refine (hd_G.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [d, ψ_fn, Pi.sub_apply, Pi.mul_apply, id_eq]
      rw [actionFunctional_def, energyFunctional_def]; rfl
    have hw := hweak c hc η
    rw [l2Inner_def, l2Inner_def] at hw
    have hq_inner : ⟪PeriodicSobolev.toL2 (ψ_fn c), PeriodicSobolev.toL2 ζ₀⟫_ℝ =
        c * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (h_curve c)), PeriodicSobolev.toL2 ζ₀⟫_ℝ := by
      dsimp only [ψ_fn]; rw [PeriodicSobolev.toL2.map_smul, real_inner_smul_left]
    have hF_inner : l2Inner L (dxCLM L 0 η) (ψ_fn c) =
        c * l2Inner L (dxCLM L 0 (h_curve c)) (dxCLM L 0 η) := by
      dsimp only [ψ_fn]
      rw [l2Inner_def, l2Inner_def, PeriodicSobolev.toL2.map_smul, real_inner_smul_right,
        real_inner_comm]
    rw [hq_inner, hF_inner, show id c = c from rfl, one_mul,
      show F c = momentumFunctional L (h_curve c, ψ_fn c) from rfl]
    simp only [l2Inner_def]
    linear_combination hw
  refine ⟨hF_eq, hd_first, fun c hc ↦ ?_⟩
  have hev : deriv d =ᶠ[𝓝 c] fun t ↦ -(t * ‖PeriodicSobolev.toL2 (dxCLM L 0 (h_curve t))‖ ^ 2) := by
    filter_upwards [hU.mem_nhds hc] with t ht
    rw [(hd_first t ht).deriv, hF_eq t]
  have hneg_eq : (fun t ↦ -(t * ‖PeriodicSobolev.toL2 (dxCLM L 0 (h_curve t))‖ ^ 2)) =
      -(fun t ↦ t * ‖PeriodicSobolev.toL2 (dxCLM L 0 (h_curve t))‖ ^ 2) := rfl
  rw [hev.deriv_eq, hneg_eq, deriv.neg]

end GeneralActionDeriv

end Papers.arxiv_2506_05547
