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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Section II: System Model for Two-State Pinching-Antenna Systems

This module formalizes Section II ("System model") of *Ergodic Rate Analysis of Two-State
Pinching-Antenna Systems* (`arXiv:2511.01798v2`).

We model the three-dimensional deployment geometry in `EuclideanSpace ℝ (Fin 3)` for a downlink
access point (AP) equipped with a dielectric waveguide of length $D_x$ at height $h$ parallel to
the $x$-axis and $M$ pinching antennas (PAs) spaced by $\delta = D_x / M$ at coordinates
$\boldsymbol{\psi}_p^{(k)} = (x_k, 0, h)$ with $x_k = \frac{2k - 1}{2}\delta$, serving a
single-antenna user at $\boldsymbol{\psi}_m = (x_m, y_m, 0)$ fed from
$\boldsymbol{\psi}_0 = (0, 0, h)$. We formalize the free-space wireless channel Eq. (1), the
in-waveguide phase shift, the received baseband signal Eq. (2), the second-moment SNR derivation
and simplified discrete received SNR Eqs. (3)–(4), optimal nearest-PA selection across the $M$
Voronoi cells via `maxReceivedSnr` and `nearestPaOffset`, the horizontal-offset SNR Eq. (5), and
the cell-partition integral reduction from $x_m \sim \mathcal{U}[0, D_x]$ to
$\varepsilon \sim \mathcal{U}[-\delta/2, \delta/2]$.

## Main declarations

* `Papers.arxiv_2511_01798.userPos`: user 3D position $\boldsymbol{\psi}_m = (x_m, y_m, 0)$.
* `Papers.arxiv_2511_01798.feedPos`: waveguide feed point $\boldsymbol{\psi}_0 = (0, 0, h)$.
* `Papers.arxiv_2511_01798.paSpacing`: inter-PA spacing $\delta = D_x / M$.
* `Papers.arxiv_2511_01798.paCoordX`: $k$-th PA $x$-coordinate $x_k = \frac{2k - 1}{2}\delta$.
* `Papers.arxiv_2511_01798.paPos`: $k$-th PA 3D position
  $\boldsymbol{\psi}_p^{(k)} = (x_k, 0, h)$.
* `Papers.arxiv_2511_01798.norm_userPos_sub_paPos_sq` / `norm_userPos_sub_paPos`: Euclidean
  distance $|\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}| = \sqrt{(x_m - x_k)^2 + y_m^2 + h^2}$.
* `Papers.arxiv_2511_01798.norm_paPos_sub_feedPos_sq` / `norm_paPos_sub_feedPos`: feed-to-PA
  propagation distance $|\boldsymbol{\psi}_p^{(k)} - \boldsymbol{\psi}_0| = |x_k|$.
* `Papers.arxiv_2511_01798.refPathLoss`: reference path loss $\eta = \lambda^2 / (16\pi^2)$.
* `Papers.arxiv_2511_01798.guidedWavelength`: guided wavelength
  $\lambda_g = \lambda / n_{\mathrm{eff}}$.
* `Papers.arxiv_2511_01798.wirelessChannel`: free-space channel $h_1^{(k)}$ (Eq. (1)).
* `Papers.arxiv_2511_01798.waveguidePhaseShift`: waveguide phase factor $h_2^{(k)}$.
* `Papers.arxiv_2511_01798.receivedSignal`: received signal $y_r$ (Eq. (2)).
* `Papers.arxiv_2511_01798.receivedSnrRaw` / `receivedSnr` /
  `expected_signal_power_div_noise_eq_receivedSnrRaw`: discrete PA SNR $\gamma^{(k)}$ from Eq. (2)
  second moments and unit-modulus phase cancellation (Eqs. (3)–(4)).
* `Papers.arxiv_2511_01798.offsetSnr`: offset-parametrized active-PA SNR $\gamma_r$ (Eq. (5)).
* `Papers.arxiv_2511_01798.receivedSnr_le_receivedSnr_iff`: SNR monotonicity with respect to
  horizontal distance $|x_m - x_k|$.
* `Papers.arxiv_2511_01798.receivedSnr_le_of_mem_Icc`: optimality of the $k$-th PA on the
  $k$-th cell $[(k - 1)\delta, k\delta]$.
* `Papers.arxiv_2511_01798.sum_integral_sub_paCoordX_eq`: cell-partition integral reduction
  from $[0, D_x]$ to $[-\delta/2, \delta/2]$.
* `Papers.arxiv_2511_01798.maxReceivedSnr` / `continuous_maxReceivedSnr` /
  `integral_comp_maxReceivedSnr_eq`: active-PA max SNR and integral reduction over $[0, D_x]$.
* `Papers.arxiv_2511_01798.nearestPaIndex` / `nearestPaOffset` / `measurable_nearestPaOffset` /
  `maxReceivedSnr_eq_offsetSnr_nearestPaOffset`: offset $\varepsilon = x_m - x_p$ and Eq. (5) map.

## Source correspondence

* `main.tex`, Section II ("System model"), lines 159–290,
  Eqs. (1)–(5) (`arXiv:2511.01798v2`).
-/

@[expose] public section

namespace Papers.arxiv_2511_01798

open Real Complex MeasureTheory intervalIntegral
open scoped BigOperators

/-! ### 1. 3D Deployment Positions and Euclidean Distances -/

/-- The 3D position $\boldsymbol{\psi}_m = (x_m, y_m, 0) \in \mathbb{R}^3$ of the user in the
horizontal $x$-$y$ plane (`main.tex`, Section II, line 261). -/
noncomputable def userPos (x_m y_m : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_m, y_m, 0]

theorem userPos_def (x_m y_m : ℝ) :
    userPos x_m y_m = WithLp.toLp 2 ![x_m, y_m, 0] := rfl

@[simp]
theorem userPos_zero (x_m y_m : ℝ) : userPos x_m y_m 0 = x_m := rfl

@[simp]
theorem userPos_one (x_m y_m : ℝ) : userPos x_m y_m 1 = y_m := rfl

@[simp]
theorem userPos_two (x_m y_m : ℝ) : userPos x_m y_m 2 = 0 := rfl

/-- The 3D position $\boldsymbol{\psi}_0 = (0, 0, h) \in \mathbb{R}^3$ of the dielectric waveguide
feeding point at height $h$ (`main.tex`, Section II, line 266). -/
noncomputable def feedPos (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, h]

theorem feedPos_def (h : ℝ) :
    feedPos h = WithLp.toLp 2 ![0, 0, h] := rfl

@[simp]
theorem feedPos_zero (h : ℝ) : feedPos h 0 = 0 := rfl

@[simp]
theorem feedPos_one (h : ℝ) : feedPos h 1 = 0 := rfl

@[simp]
theorem feedPos_two (h : ℝ) : feedPos h 2 = h := rfl

/-- The inter-antenna spacing $\delta = D_x / M$ between consecutive pinching antennas along a
waveguide of length $D_x$ equipped with $M$ pinching antennas (`main.tex`, Section II, line 261). -/
noncomputable def paSpacing (D_x : ℝ) (M : ℕ) : ℝ :=
  D_x / (M : ℝ)

theorem paSpacing_def (D_x : ℝ) (M : ℕ) :
    paSpacing D_x M = D_x / (M : ℝ) := rfl

/-- Positivity of inter-antenna spacing $\delta = D_x / M$ for $D_x > 0$ and $M > 0$. -/
theorem paSpacing_pos {D_x : ℝ} {M : ℕ} (hDx : 0 < D_x) (hM : 0 < M) :
    0 < paSpacing D_x M :=
  div_pos hDx (Nat.cast_pos.mpr hM)

/-- Nonnegativity of inter-antenna spacing $\delta = D_x / M$ for $D_x \ge 0$. -/
theorem paSpacing_nonneg {D_x : ℝ} (hDx : 0 ≤ D_x) (M : ℕ) :
    0 ≤ paSpacing D_x M :=
  div_nonneg hDx (Nat.cast_nonneg M)

/-- Product identity $\delta M = D_x$ for $M \ne 0$. -/
theorem paSpacing_mul_natCast (D_x : ℝ) {M : ℕ} (hM : M ≠ 0) :
    paSpacing D_x M * (M : ℝ) = D_x :=
  div_mul_cancel₀ D_x (Nat.cast_ne_zero.mpr hM)

/-- Product identity $M \delta = D_x$ for $M \ne 0$. -/
theorem natCast_mul_paSpacing (D_x : ℝ) {M : ℕ} (hM : M ≠ 0) :
    (M : ℝ) * paSpacing D_x M = D_x := by
  rw [mul_comm, paSpacing_mul_natCast D_x hM]

/-- Reciprocal inter-antenna spacing $1 / \delta = M / D_x$. -/
theorem one_div_paSpacing (D_x : ℝ) (M : ℕ) :
    1 / paSpacing D_x M = (M : ℝ) / D_x :=
  one_div_div D_x (M : ℝ)

/-- The $x$-coordinate $x_k = \frac{2k - 1}{2}\delta$ of the $k$-th pinching antenna ($1$-indexed,
$k = 1, \ldots, M$), placed at the midpoint of the $k$-th segment $[(k - 1)\delta, k\delta]$
(`main.tex`, Section II, line 261). -/
noncomputable def paCoordX (δ : ℝ) (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) - 1) / 2) * δ

theorem paCoordX_def (δ : ℝ) (k : ℕ) :
    paCoordX δ k = ((2 * (k : ℝ) - 1) / 2) * δ := rfl

@[simp]
theorem paCoordX_one (δ : ℝ) : paCoordX δ 1 = δ / 2 := by
  unfold paCoordX
  ring

theorem paCoordX_succ (δ : ℝ) (k : ℕ) :
    paCoordX δ (k + 1) = paCoordX δ k + δ := by
  unfold paCoordX
  push_cast
  ring

theorem paCoordX_sub_paCoordX (δ : ℝ) (k j : ℕ) :
    paCoordX δ k - paCoordX δ j = ((k : ℝ) - (j : ℝ)) * δ := by
  unfold paCoordX
  ring

theorem paCoordX_eq_midpoint (δ : ℝ) (k : ℕ) :
    paCoordX δ k = (((k : ℝ) - 1) * δ + (k : ℝ) * δ) / 2 := by
  unfold paCoordX
  ring

theorem paCoordX_nonneg {δ : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hk : 1 ≤ k) :
    0 ≤ paCoordX δ k := by
  unfold paCoordX
  apply mul_nonneg _ hδ
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  linarith

/-- Positivity of the $k$-th antenna coordinate $x_k > 0$ for $\delta > 0$ and $k \ge 1$. -/
theorem paCoordX_pos {δ : ℝ} {k : ℕ} (hδ : 0 < δ) (hk : 1 ≤ k) :
    0 < paCoordX δ k := by
  unfold paCoordX
  apply mul_pos _ hδ
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  linarith

/-- The 3D position $\boldsymbol{\psi}_p^{(k)} = (x_k, 0, h) \in \mathbb{R}^3$ of the $k$-th
pinching antenna along the waveguide (`main.tex`, Section II, line 261). -/
noncomputable def paPos (δ h : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![paCoordX δ k, 0, h]

theorem paPos_def (δ h : ℝ) (k : ℕ) :
    paPos δ h k = WithLp.toLp 2 ![paCoordX δ k, 0, h] := rfl

@[simp]
theorem paPos_zero (δ h : ℝ) (k : ℕ) : paPos δ h k 0 = paCoordX δ k := rfl

@[simp]
theorem paPos_one (δ h : ℝ) (k : ℕ) : paPos δ h k 1 = 0 := rfl

@[simp]
theorem paPos_two (δ h : ℝ) (k : ℕ) : paPos δ h k 2 = h := rfl

/-- Exact squared Euclidean distance $|\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|^2 =
(x_m - x_k)^2 + y_m^2 + h^2$ between the user and the $k$-th pinching antenna
(`main.tex`, Section II, Eq. (4)). -/
theorem norm_userPos_sub_paPos_sq (x_m y_m δ h : ℝ) (k : ℕ) :
    ‖userPos x_m y_m - paPos δ h k‖ ^ 2 = (x_m - paCoordX δ k) ^ 2 + y_m ^ 2 + h ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, userPos_zero, userPos_one, userPos_two,
    paPos_zero, paPos_one, paPos_two]
  ring

/-- Exact Euclidean distance $|\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}| =
\sqrt{(x_m - x_k)^2 + y_m^2 + h^2}$ between the user and the $k$-th pinching antenna. -/
theorem norm_userPos_sub_paPos (x_m y_m δ h : ℝ) (k : ℕ) :
    ‖userPos x_m y_m - paPos δ h k‖ =
      Real.sqrt ((x_m - paCoordX δ k) ^ 2 + y_m ^ 2 + h ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_userPos_sub_paPos_sq]

/-- When the waveguide height $h$ is nonzero, the squared distance
$|\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|^2$ is strictly positive. -/
theorem norm_userPos_sub_paPos_sq_pos (x_m y_m δ h : ℝ) (k : ℕ) (hh : h ≠ 0) :
    0 < ‖userPos x_m y_m - paPos δ h k‖ ^ 2 := by
  rw [norm_userPos_sub_paPos_sq]
  have h1 : 0 ≤ (x_m - paCoordX δ k) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ y_m ^ 2 := sq_nonneg _
  have h3 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  linarith

/-- When the waveguide height $h$ is nonzero, the Euclidean distance
$|\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|$ is strictly positive. -/
theorem norm_userPos_sub_paPos_pos (x_m y_m δ h : ℝ) (k : ℕ) (hh : h ≠ 0) :
    0 < ‖userPos x_m y_m - paPos δ h k‖ := by
  rw [norm_userPos_sub_paPos]
  apply Real.sqrt_pos.mpr
  have h1 : 0 ≤ (x_m - paCoordX δ k) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ y_m ^ 2 := sq_nonneg _
  have h3 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  linarith

theorem norm_userPos_sub_paPos_ne_zero (x_m y_m δ h : ℝ) (k : ℕ) (hh : h ≠ 0) :
    ‖userPos x_m y_m - paPos δ h k‖ ≠ 0 :=
  ne_of_gt (norm_userPos_sub_paPos_pos x_m y_m δ h k hh)

/-- Exact squared Euclidean distance $|\boldsymbol{\psi}_p^{(k)} - \boldsymbol{\psi}_0|^2 = x_k^2$
between the $k$-th pinching antenna and the waveguide feeding point. -/
theorem norm_paPos_sub_feedPos_sq (δ h : ℝ) (k : ℕ) :
    ‖paPos δ h k - feedPos h‖ ^ 2 = (paCoordX δ k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, paPos_zero, paPos_one, paPos_two,
    feedPos_zero, feedPos_one, feedPos_two]
  ring

/-- Exact Euclidean distance $|\boldsymbol{\psi}_p^{(k)} - \boldsymbol{\psi}_0| = |x_k|$
between the $k$-th pinching antenna and the waveguide feeding point. -/
theorem norm_paPos_sub_feedPos (δ h : ℝ) (k : ℕ) :
    ‖paPos δ h k - feedPos h‖ = |paCoordX δ k| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_paPos_sub_feedPos_sq, Real.sqrt_sq_eq_abs]

/-- For $\delta \ge 0$ and $k \ge 1$, the propagation distance along the waveguide from the
feed point $\boldsymbol{\psi}_0$ to the $k$-th pinching antenna $\boldsymbol{\psi}_p^{(k)}$
equals $x_k = \frac{2k - 1}{2}\delta$. -/
theorem norm_paPos_sub_feedPos_of_nonneg {δ : ℝ} (h : ℝ) {k : ℕ} (hδ : 0 ≤ δ) (hk : 1 ≤ k) :
    ‖paPos δ h k - feedPos h‖ = paCoordX δ k := by
  rw [norm_paPos_sub_feedPos, abs_of_nonneg (paCoordX_nonneg hδ hk)]

/-! ### 2. Wireless Channel, Waveguide Phase Shift, Received Signal, and SNR (Eqs. (1)–(4)) -/

/-- The reference free-space path loss $\eta = \frac{\lambda^2}{16\pi^2}$ at a reference distance
of $1\text{ m}$ (`main.tex`, Section II, line 266). -/
noncomputable def refPathLoss (lam : ℝ) : ℝ :=
  lam ^ 2 / (16 * Real.pi ^ 2)

theorem refPathLoss_def (lam : ℝ) :
    refPathLoss lam = lam ^ 2 / (16 * Real.pi ^ 2) := rfl

/-- Nonnegativity of the reference path loss $\eta = \lambda^2 / (16\pi^2) \ge 0$. -/
theorem refPathLoss_nonneg (lam : ℝ) : 0 ≤ refPathLoss lam :=
  div_nonneg (sq_nonneg lam) (mul_nonneg (by norm_num) (sq_nonneg Real.pi))

/-- Positivity of the reference path loss $\eta > 0$ for $\lambda \ne 0$. -/
theorem refPathLoss_pos {lam : ℝ} (hlam : lam ≠ 0) : 0 < refPathLoss lam :=
  div_pos (sq_pos_of_ne_zero hlam) (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))

/-- Square root of the reference path loss: $\sqrt{\eta} = \lambda / (4\pi)$ for $\lambda \ge 0$. -/
theorem sqrt_refPathLoss {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.sqrt (refPathLoss lam) = lam / (4 * Real.pi) := by
  unfold refPathLoss
  have heq : lam ^ 2 / (16 * Real.pi ^ 2) = (lam / (4 * Real.pi)) ^ 2 := by ring
  rw [heq, Real.sqrt_sq (div_nonneg hlam (mul_nonneg (by norm_num) Real.pi_pos.le))]

/-- The guided wavelength $\lambda_g = \frac{\lambda}{n_{\mathrm{eff}}}$ inside the dielectric
waveguide with effective refractive index $n_{\mathrm{eff}}$ (`main.tex`, Section II, line 266). -/
noncomputable def guidedWavelength (lam n_eff : ℝ) : ℝ :=
  lam / n_eff

theorem guidedWavelength_def (lam n_eff : ℝ) :
    guidedWavelength lam n_eff = lam / n_eff := rfl

/-- Positivity of the guided wavelength $\lambda_g > 0$ for $\lambda > 0$ and
$n_{\mathrm{eff}} > 0$. -/
theorem guidedWavelength_pos {lam n_eff : ℝ} (hlam : 0 < lam) (hneff : 0 < n_eff) :
    0 < guidedWavelength lam n_eff :=
  div_pos hlam hneff

/-- Eq. (1): Free-space wireless channel coefficient
$h_1^{(k)} = \sqrt{\eta} e^{-j(2\pi/\lambda)|\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|}
/ |\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|$
between the $k$-th pinching antenna and the user (`main.tex`, Section II, Eq. (1)). -/
noncomputable def wirelessChannel (lam x_m y_m δ h : ℝ) (k : ℕ) : ℂ :=
  ((Real.sqrt (refPathLoss lam) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lam * ‖userPos x_m y_m - paPos δ h k‖ : ℝ) : ℂ)) /
    ((‖userPos x_m y_m - paPos δ h k‖ : ℝ) : ℂ)

/-- In-waveguide propagation phase-shift factor
$$h_2^{(k)} = e^{-j\frac{2\pi}{\lambda_g}|\boldsymbol{\psi}_p^{(k)} - \boldsymbol{\psi}_0|}$$
from the waveguide feeding point $\boldsymbol{\psi}_0$ to the $k$-th pinching antenna
(`main.tex`, Section II, line 266). -/
noncomputable def waveguidePhaseShift (lam n_eff δ h : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (-Complex.I *
    ((2 * Real.pi / guidedWavelength lam n_eff * ‖paPos δ h k - feedPos h‖ : ℝ) : ℂ))

/-- Eq. (2): Received baseband signal
$$y_r = \sqrt{P_t}\,h_1^{(k)} h_2^{(k)} s + w_n$$
at the user when the $k$-th pinching antenna is activated (`main.tex`, Section II, Eq. (2)). -/
noncomputable def receivedSignal (P_t lam n_eff x_m y_m δ h : ℝ) (k : ℕ) (s w_n : ℂ) : ℂ :=
  ((Real.sqrt P_t : ℝ) : ℂ) * wirelessChannel lam x_m y_m δ h k *
    waveguidePhaseShift lam n_eff δ h k * s + w_n

/-- Eq. (3) (`\label{SNR1_discrete}`): Raw received SNR expression for the $k$-th pinching antenna
retaining the combined free-space and waveguide complex exponential phase term
(`main.tex`, Section II, Eq. (3)). -/
noncomputable def receivedSnrRaw (P_t sigma_sq lam n_eff x_m y_m δ h : ℝ) (k : ℕ) : ℝ :=
  refPathLoss lam * P_t *
    ‖Complex.exp (-Complex.I *
      ((2 * Real.pi / lam * ‖userPos x_m y_m - paPos δ h k‖ +
        2 * Real.pi / guidedWavelength lam n_eff * ‖paPos δ h k - feedPos h‖ : ℝ) : ℂ))‖ ^ 2 /
    (sigma_sq * ‖userPos x_m y_m - paPos δ h k‖ ^ 2)

/-- Eq. (4) (`\label{SNR2_discrete}`): Simplified received SNR
$$\gamma^{(k)} = \frac{\eta P_t}{\sigma^2\big((x_m - x_k)^2 + y_m^2 + h^2\big)}$$
corresponding to the $k$-th pinching antenna (`main.tex`, Section II, Eq. (4)). -/
noncomputable def receivedSnr (P_t sigma_sq lam x_m y_m δ h : ℝ) (k : ℕ) : ℝ :=
  refPathLoss lam * P_t / (sigma_sq * ((x_m - paCoordX δ k) ^ 2 + y_m ^ 2 + h ^ 2))

/-- The complex exponential $e^{-j\theta}$ of any real angle $\theta \in \mathbb{R}$ has unit
modulus $|e^{-j\theta}| = 1$ (`main.tex`, Section II, line 277). -/
theorem norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- The waveguide propagation phase shift $h_2^{(k)}$ has unit modulus $|h_2^{(k)}| = 1$. -/
@[simp]
theorem norm_waveguidePhaseShift (lam n_eff δ h : ℝ) (k : ℕ) :
    ‖waveguidePhaseShift lam n_eff δ h k‖ = 1 :=
  norm_exp_neg_I_mul_ofReal _

/-- The modulus of the wireless channel $h_1^{(k)}$ equals
$\sqrt{\eta} / |\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|$. -/
theorem norm_wirelessChannel (lam x_m y_m δ h : ℝ) (k : ℕ) :
    ‖wirelessChannel lam x_m y_m δ h k‖ =
      Real.sqrt (refPathLoss lam) / ‖userPos x_m y_m - paPos δ h k‖ := by
  unfold wirelessChannel
  rw [norm_div, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]

/-- The squared modulus $|h_1^{(k)}|^2$ of the wireless channel equals
$\eta / |\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|^2$. -/
theorem norm_wirelessChannel_sq (lam x_m y_m δ h : ℝ) (k : ℕ) :
    ‖wirelessChannel lam x_m y_m δ h k‖ ^ 2 =
      refPathLoss lam / ‖userPos x_m y_m - paPos δ h k‖ ^ 2 := by
  rw [norm_wirelessChannel, div_pow, Real.sq_sqrt (refPathLoss_nonneg lam)]

/-- Product of the free-space channel $h_1^{(k)}$ and waveguide phase factor $h_2^{(k)}$, combining
the two phase shifts into a single exponential as in Eq. (3). -/
theorem wirelessChannel_mul_waveguidePhaseShift (lam n_eff x_m y_m δ h : ℝ) (k : ℕ) :
    wirelessChannel lam x_m y_m δ h k * waveguidePhaseShift lam n_eff δ h k =
      ((Real.sqrt (refPathLoss lam) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((2 * Real.pi / lam * ‖userPos x_m y_m - paPos δ h k‖ +
            2 * Real.pi / guidedWavelength lam n_eff * ‖paPos δ h k - feedPos h‖ : ℝ) : ℂ)) /
        ((‖userPos x_m y_m - paPos δ h k‖ : ℝ) : ℂ) := by
  unfold wirelessChannel waveguidePhaseShift
  rw [div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Derivation of Eq. (3) from Eq. (2): for unit-energy symbols ($\mathbb{E}[|s|^2] = 1$) and noise
variance $\sigma^2$, the ratio $|\sqrt{P_t}\,h_1^{(k)} h_2^{(k)}|^2 / \sigma^2$ equals the raw
received SNR expression `receivedSnrRaw` in Eq. (3). -/
theorem norm_signal_coeff_sq_div_eq_receivedSnrRaw
    (P_t sigma_sq lam n_eff x_m y_m δ h : ℝ) (k : ℕ) (hPt : 0 ≤ P_t) :
    ‖((Real.sqrt P_t : ℝ) : ℂ) * wirelessChannel lam x_m y_m δ h k *
        waveguidePhaseShift lam n_eff δ h k‖ ^ 2 / sigma_sq =
      receivedSnrRaw P_t sigma_sq lam n_eff x_m y_m δ h k := by
  rw [mul_assoc, wirelessChannel_mul_waveguidePhaseShift]
  unfold receivedSnrRaw
  rw [ ← mul_div_assoc, norm_div, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P_t),
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg (refPathLoss lam)),
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_pow, mul_pow, mul_pow, Real.sq_sqrt hPt, Real.sq_sqrt (refPathLoss_nonneg lam),
    div_div]
  ring

/-- Second-moment derivation of Eq. (3) from Eq. (2) under $\mathbb{E}[|s|^2] = 1$ and
$\mathbb{E}[|w_n|^2] = \sigma^2$. -/
theorem expected_signal_power_div_noise_eq_receivedSnrRaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P_t sigma_sq lam n_eff x_m y_m δ h : ℝ) (k : ℕ) (s w_n : Ω → ℂ)
    (hs : ∫ ω, ‖s ω‖ ^ 2 ∂μ = 1) (hw : ∫ ω, ‖w_n ω‖ ^ 2 ∂μ = sigma_sq) (hPt : 0 ≤ P_t) :
    (∫ ω, ‖((Real.sqrt P_t : ℝ) : ℂ) * wirelessChannel lam x_m y_m δ h k *
        waveguidePhaseShift lam n_eff δ h k * s ω‖ ^ 2 ∂μ) /
      (∫ ω, ‖w_n ω‖ ^ 2 ∂μ) =
      receivedSnrRaw P_t sigma_sq lam n_eff x_m y_m δ h k := by
  have hmul : ∀ ω, ‖((Real.sqrt P_t : ℝ) : ℂ) * wirelessChannel lam x_m y_m δ h k *
      waveguidePhaseShift lam n_eff δ h k * s ω‖ ^ 2 =
    ‖((Real.sqrt P_t : ℝ) : ℂ) * wirelessChannel lam x_m y_m δ h k *
      waveguidePhaseShift lam n_eff δ h k‖ ^ 2 * ‖s ω‖ ^ 2 := fun ω => by rw [norm_mul, mul_pow]
  simp_rw [hmul, MeasureTheory.integral_const_mul, hs, hw, mul_one]
  exact norm_signal_coeff_sq_div_eq_receivedSnrRaw P_t sigma_sq lam n_eff x_m y_m δ h k hPt

/-- First equality in Eq. (4) (`\label{SNR2_discrete}`): since $|e^{-jx}| = 1$, Eq. (3) simplifies
to $\gamma^{(k)} = \frac{\eta P_t}{\sigma^2 |\boldsymbol{\psi}_m - \boldsymbol{\psi}_p^{(k)}|^2}$
(`main.tex`, Section II, lines 277–280). -/
theorem receivedSnrRaw_eq_norm_div (P_t sigma_sq lam n_eff x_m y_m δ h : ℝ) (k : ℕ) :
    receivedSnrRaw P_t sigma_sq lam n_eff x_m y_m δ h k =
      refPathLoss lam * P_t / (sigma_sq * ‖userPos x_m y_m - paPos δ h k‖ ^ 2) := by
  unfold receivedSnrRaw
  rw [norm_exp_neg_I_mul_ofReal, one_pow, mul_one]

/-- Full equivalence of Eq. (3) and Eq. (4): `receivedSnrRaw` simplifies to `receivedSnr`
$$\gamma^{(k)} = \frac{\eta P_t}{\sigma^2\big((x_m - x_k)^2 + y_m^2 + h^2\big)}$$
(`main.tex`, Section II, Eqs. (3)–(4)). -/
theorem receivedSnrRaw_eq_receivedSnr (P_t sigma_sq lam n_eff x_m y_m δ h : ℝ) (k : ℕ) :
    receivedSnrRaw P_t sigma_sq lam n_eff x_m y_m δ h k =
      receivedSnr P_t sigma_sq lam x_m y_m δ h k := by
  rw [receivedSnrRaw_eq_norm_div, norm_userPos_sub_paPos_sq]
  rfl

/-! ### 3. Optimal PA Selection, Offset SNR Eq. (5), and Cell-Partition Integral Reduction -/

/-- Eq. (5) (`\label{SNR_eps}`): Received SNR
$$\gamma_r = \frac{\eta P_t}{\sigma^2(\varepsilon^2 + y_m^2 + h^2)}$$
expressed in terms of the horizontal offset $\varepsilon = x_m - x_p$ between the user and the
selected pinching antenna (`main.tex`, Section II, Eq. (5)). -/
noncomputable def offsetSnr (P_t sigma_sq lam eps y_m h : ℝ) : ℝ :=
  refPathLoss lam * P_t / (sigma_sq * (eps ^ 2 + y_m ^ 2 + h ^ 2))

theorem offsetSnr_def (P_t sigma_sq lam eps y_m h : ℝ) :
    offsetSnr P_t sigma_sq lam eps y_m h =
      refPathLoss lam * P_t / (sigma_sq * (eps ^ 2 + y_m ^ 2 + h ^ 2)) := rfl

/-- The received SNR $\gamma^{(k)}$ of the $k$-th pinching antenna in Eq. (4) equals the offset SNR
$\gamma_r$ in Eq. (5) evaluated at horizontal offset $\varepsilon = x_m - x_k$. -/
theorem receivedSnr_eq_offsetSnr (P_t sigma_sq lam x_m y_m δ h : ℝ) (k : ℕ) :
    receivedSnr P_t sigma_sq lam x_m y_m δ h k =
      offsetSnr P_t sigma_sq lam (x_m - paCoordX δ k) y_m h := rfl

/-- The offset SNR $\gamma_r$ is an even function of both $\varepsilon$ and $y_m$
(`main.tex`, Section III, line 373). -/
@[simp]
theorem offsetSnr_neg_eps (P_t sigma_sq lam eps y_m h : ℝ) :
    offsetSnr P_t sigma_sq lam (-eps) y_m h = offsetSnr P_t sigma_sq lam eps y_m h := by
  unfold offsetSnr
  rw [neg_sq]

@[simp]
theorem offsetSnr_neg_ym (P_t sigma_sq lam eps y_m h : ℝ) :
    offsetSnr P_t sigma_sq lam eps (-y_m) h = offsetSnr P_t sigma_sq lam eps y_m h := by
  unfold offsetSnr
  rw [neg_sq]

/-- Positivity of the horizontal-offset SNR $\gamma_r > 0$ under positive power/noise and
nonzero wavelength and waveguide height. -/
theorem offsetSnr_pos {P_t sigma_sq lam : ℝ} (eps y_m h : ℝ)
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0) :
    0 < offsetSnr P_t sigma_sq lam eps y_m h := by
  unfold offsetSnr
  apply div_pos (mul_pos (refPathLoss_pos hlam) hPt)
  apply mul_pos hsigma
  have h1 : 0 ≤ eps ^ 2 := sq_nonneg eps
  have h2 : 0 ≤ y_m ^ 2 := sq_nonneg y_m
  have h3 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  linarith

/-- Positivity of the discrete PA received SNR $\gamma^{(k)} > 0$ under positive power/noise and
nonzero wavelength and waveguide height. -/
theorem receivedSnr_pos {P_t sigma_sq lam : ℝ} (x_m y_m δ h : ℝ) (k : ℕ)
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0) :
    0 < receivedSnr P_t sigma_sq lam x_m y_m δ h k :=
  offsetSnr_pos (x_m - paCoordX δ k) y_m h hPt hsigma hlam hh

/-- For positive transmit power, noise variance, and nonzero wavelength and height, the offset SNR
$\gamma_r(\varepsilon)$ is monotonically decreasing in $|\varepsilon|$. -/
theorem offsetSnr_le_offsetSnr_iff {P_t sigma_sq lam eps₁ eps₂ y_m h : ℝ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0) :
    offsetSnr P_t sigma_sq lam eps₁ y_m h ≤ offsetSnr P_t sigma_sq lam eps₂ y_m h ↔
      |eps₂| ≤ |eps₁| := by
  unfold offsetSnr
  have hnum : 0 < refPathLoss lam * P_t := mul_pos (refPathLoss_pos hlam) hPt
  have hden₁ : 0 < sigma_sq * (eps₁ ^ 2 + y_m ^ 2 + h ^ 2) := by
    have : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    positivity
  have hden₂ : 0 < sigma_sq * (eps₂ ^ 2 + y_m ^ 2 + h ^ 2) := by
    have : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    positivity
  rw [div_le_div_iff_of_pos_left hnum hden₁ hden₂, mul_le_mul_iff_right₀ hsigma]
  have hsq : eps₂ ^ 2 + y_m ^ 2 + h ^ 2 ≤ eps₁ ^ 2 + y_m ^ 2 + h ^ 2 ↔ eps₂ ^ 2 ≤ eps₁ ^ 2 := by
    constructor <;> intro hle <;> linarith
  rw [hsq, sq_le_sq]

/-- Strict monotonicity of the offset SNR $\gamma_r(\varepsilon)$ with respect to
$|\varepsilon|$. -/
theorem offsetSnr_lt_offsetSnr_iff {P_t sigma_sq lam eps₁ eps₂ y_m h : ℝ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0) :
    offsetSnr P_t sigma_sq lam eps₁ y_m h < offsetSnr P_t sigma_sq lam eps₂ y_m h ↔
      |eps₂| < |eps₁| := by
  rw [← not_le, offsetSnr_le_offsetSnr_iff hPt hsigma hlam hh, not_le]

/-- Monotonicity of the discrete PA SNR $\gamma^{(k)}$ in Eq. (4): pinching antenna $k_2$ provides
at least as large an SNR as pinching antenna $k_1$ if and only if $k_2$ is at least as close to the
user in the $x$-dimension as $k_1$ (`main.tex`, Section II, line 285). -/
theorem receivedSnr_le_receivedSnr_iff {P_t sigma_sq lam x_m y_m δ h : ℝ} {k₁ k₂ : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0) :
    receivedSnr P_t sigma_sq lam x_m y_m δ h k₁ ≤
      receivedSnr P_t sigma_sq lam x_m y_m δ h k₂ ↔
        |x_m - paCoordX δ k₂| ≤ |x_m - paCoordX δ k₁| :=
  offsetSnr_le_offsetSnr_iff hPt hsigma hlam hh

/-- Strict monotonicity of the discrete PA SNR $\gamma^{(k)}$ with respect to horizontal distance
$|x_m - x_k|$ (`main.tex`, Section II, line 285). -/
theorem receivedSnr_lt_receivedSnr_iff {P_t sigma_sq lam x_m y_m δ h : ℝ} {k₁ k₂ : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0) :
    receivedSnr P_t sigma_sq lam x_m y_m δ h k₁ <
      receivedSnr P_t sigma_sq lam x_m y_m δ h k₂ ↔
        |x_m - paCoordX δ k₂| < |x_m - paCoordX δ k₁| :=
  offsetSnr_lt_offsetSnr_iff hPt hsigma hlam hh

/-- When the user's $x$-coordinate $x_m$ lies in the $k$-th cell $[(k - 1)\delta, k\delta]$, the
horizontal offset $\varepsilon = x_m - x_k$ from the $k$-th pinching antenna lies in
$[-\delta/2, \delta/2]$ (`main.tex`, Section II, line 285). -/
theorem sub_paCoordX_mem_Icc_of_mem_Icc {x_m δ : ℝ} {k : ℕ}
    (hx : x_m ∈ Set.Icc (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) :
    x_m - paCoordX δ k ∈ Set.Icc (-δ / 2) (δ / 2) := by
  rcases hx with ⟨hlo, hhi⟩
  unfold paCoordX
  constructor <;> linarith

/-- When $x_m \in [(k - 1)\delta, k\delta]$, the horizontal distance to the $k$-th pinching antenna
satisfies $|x_m - x_k| \le \delta / 2$. -/
theorem abs_sub_paCoordX_le_half_of_mem_Icc {x_m δ : ℝ} {k : ℕ}
    (hx : x_m ∈ Set.Icc (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) :
    |x_m - paCoordX δ k| ≤ δ / 2 := by
  have hmem := sub_paCoordX_mem_Icc_of_mem_Icc hx
  rw [abs_le]
  exact ⟨by linarith [hmem.1], hmem.2⟩

/-- Nearest-PA optimality of cell $k$: when $x_m \in [(k - 1)\delta, k\delta]$, the $k$-th pinching
antenna minimizes the horizontal distance $|x_m - x_j|$ among all pinching antennas
$j \in \mathbb{N}$ (`main.tex`, Section II, line 285). -/
theorem abs_sub_paCoordX_le_of_mem_Icc {x_m δ : ℝ} {k : ℕ}
    (hx : x_m ∈ Set.Icc (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) (j : ℕ) :
    |x_m - paCoordX δ k| ≤ |x_m - paCoordX δ j| := by
  have hhalf : |x_m - paCoordX δ k| ≤ δ / 2 := abs_sub_paCoordX_le_half_of_mem_Icc hx
  rcases hx with ⟨hlo, hhi⟩
  have hδ : 0 ≤ δ := by linarith
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
    have hdiff : δ / 2 ≤ x_m - paCoordX δ j := by unfold paCoordX; nlinarith
    exact hhalf.trans (hdiff.trans (le_abs_self _))
  · exact le_rfl
  · have hkj' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
    have hdiff : δ / 2 ≤ paCoordX δ j - x_m := by unfold paCoordX; nlinarith
    rw [abs_sub_comm x_m (paCoordX δ j)]
    exact hhalf.trans (hdiff.trans (le_abs_self _))

/-- Maximum-SNR optimality of the $k$-th pinching antenna on the $k$-th cell
$[(k - 1)\delta, k\delta]$: for every pinching antenna index $j$, $\gamma^{(j)} \le \gamma^{(k)}$
(`main.tex`, Section II, lines 285–289). -/
theorem receivedSnr_le_of_mem_Icc {P_t sigma_sq lam x_m y_m δ h : ℝ} {k : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0)
    (hx : x_m ∈ Set.Icc (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) (j : ℕ) :
    receivedSnr P_t sigma_sq lam x_m y_m δ h j ≤
      receivedSnr P_t sigma_sq lam x_m y_m δ h k :=
  (receivedSnr_le_receivedSnr_iff hPt hsigma hlam hh).mpr (abs_sub_paCoordX_le_of_mem_Icc hx j)

/-- On the $k$-th cell $[(k - 1)\delta, k\delta]$, the maximum received SNR achieved by activating
the optimal ($k$-th) pinching antenna is given by the offset SNR formula Eq. (5) at
$\varepsilon = x_m - x_k \in [-\delta/2, \delta/2]$. -/
theorem receivedSnr_le_offsetSnr_of_mem_Icc {P_t sigma_sq lam x_m y_m δ h : ℝ} {k : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0)
    (hx : x_m ∈ Set.Icc (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)) (j : ℕ) :
    receivedSnr P_t sigma_sq lam x_m y_m δ h j ≤
      offsetSnr P_t sigma_sq lam (x_m - paCoordX δ k) y_m h := by
  rw [← receivedSnr_eq_offsetSnr]
  exact receivedSnr_le_of_mem_Icc hPt hsigma hlam hh hx j

/-- Translation invariance of each cell integral: integrating $f(x_m - x_k)$ over the $k$-th cell
$[(k - 1)\delta, k\delta]$ reduces to integrating $f(\varepsilon)$ over $[-\delta/2, \delta/2]$. -/
theorem integral_sub_paCoordX_eq (f : ℝ → ℝ) (δ : ℝ) (k : ℕ) :
    (∫ x_m in (((k : ℝ) - 1) * δ)..((k : ℝ) * δ), f (x_m - paCoordX δ k)) =
      ∫ eps in (-δ / 2)..(δ / 2), f eps := by
  rw [intervalIntegral.integral_comp_sub_right (d := paCoordX δ k)]
  have h1 : ((k : ℝ) - 1) * δ - paCoordX δ k = -δ / 2 := by unfold paCoordX; ring
  have h2 : (k : ℝ) * δ - paCoordX δ k = δ / 2 := by unfold paCoordX; ring
  rw [h1, h2]

/-- Adjacent-cell partition of $[0, D_x]$ into the $M$ pinching-antenna cells
$[(k - 1)\delta, k\delta]$ ($k = 1, \ldots, M$) of width $\delta = D_x / M$: for any continuous
function $g : \mathbb{R} \to \mathbb{R}$ and $M \ge 1$, the integral of $g$ over $[0, D_x]$ equals
the sum of its integrals over the $M$ cells. -/
theorem sum_integral_cells_eq_integral_zero_to_Dx
    {g : ℝ → ℝ} (hg : Continuous g) (D_x : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M,
        (∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M), g x_m) =
      ∫ x_m in (0 : ℝ)..D_x, g x_m := by
  have hbij :
      ∑ k ∈ Finset.Icc 1 M,
          (∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M), g x_m) =
        ∑ j ∈ Finset.range M,
          (∫ x_m in ((j : ℝ) * paSpacing D_x M)..(((j + 1 : ℕ) : ℝ) * paSpacing D_x M),
            g x_m) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Nat.sub_add_cancel hk.1, Nat.cast_sub hk.1, Nat.cast_one]
  rw [hbij, intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) * paSpacing D_x M) (n := M) (μ := volume) (f := g)
    (fun j _ => hg.intervalIntegrable _ _)]
  simp only [Nat.cast_zero, zero_mul, natCast_mul_paSpacing D_x (by omega : M ≠ 0)]

/-- Cell-partition uniform distribution reduction across the $M$ pinching-antenna cells: for
$x_m \sim \mathcal{U}[0, D_x]$ partitioned into $M$ cells $[(k - 1)\delta, k\delta]$ of width
$\delta = D_x / M$, the normalized sum of cell integrals of $f(x_m - x_k)$ equals the uniform
expectation $\frac{1}{\delta}\int_{-\delta/2}^{\delta/2} f(\varepsilon)\,d\varepsilon$ of
$\varepsilon \sim \mathcal{U}[-\delta/2, \delta/2]$ (`main.tex`, Section II, lines 285–289). -/
theorem sum_integral_sub_paCoordX_eq (f : ℝ → ℝ) (D_x : ℝ) (M : ℕ) :
    (1 / D_x) *
        ∑ k ∈ Finset.Icc 1 M,
          (∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M),
            f (x_m - paCoordX (paSpacing D_x M) k)) =
      (1 / paSpacing D_x M) *
        ∫ eps in (-paSpacing D_x M / 2)..(paSpacing D_x M / 2), f eps := by
  simp_rw [integral_sub_paCoordX_eq, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, one_div_paSpacing]
  ring

/-- Specialization of the cell-partition uniform distribution reduction to any function of the
active-PA received SNR $\gamma^{(k)}(x_m, y_m) = \gamma_r(x_m - x_k, y_m)$ (such as the
instantaneous spectral efficiency $\log_2(1 + \gamma^{(k)})$ in Section III). -/
theorem sum_integral_comp_receivedSnr_eq
    (g : ℝ → ℝ) (P_t sigma_sq lam y_m D_x h : ℝ) (M : ℕ) :
    (1 / D_x) *
        ∑ k ∈ Finset.Icc 1 M,
          (∫ x_m in (((k : ℝ) - 1) * paSpacing D_x M)..((k : ℝ) * paSpacing D_x M),
            g (receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k)) =
      (1 / paSpacing D_x M) *
        ∫ eps in (-paSpacing D_x M / 2)..(paSpacing D_x M / 2),
          g (offsetSnr P_t sigma_sq lam eps y_m h) := by
  simp_rw [receivedSnr_eq_offsetSnr]
  exact sum_integral_sub_paCoordX_eq
    (fun eps => g (offsetSnr P_t sigma_sq lam eps y_m h)) D_x M

/-! ### 4. Active-PA Maximum SNR and Nearest-PA Offset Map -/

/-- The active-PA received SNR $\max_{1 \le k \le M} \gamma^{(k)}$ achieved by activating the
pinching antenna maximizing received SNR at user position $(x_m, y_m)$. -/
noncomputable def maxReceivedSnr
    (P_t sigma_sq lam x_m y_m D_x h : ℝ) (M : ℕ) (hM : 1 ≤ M) : ℝ :=
  (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM)
    (fun k => receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k)

/-- On cell $k$ ($[(k - 1)\delta, k\delta]$, $1 \le k \le M$), `maxReceivedSnr` equals
$\gamma^{(k)}$. -/
theorem maxReceivedSnr_eq_of_mem_Icc
    {P_t sigma_sq lam x_m y_m D_x h : ℝ} {M k : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0)
    (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hx : x_m ∈ Set.Icc (((k : ℝ) - 1) * paSpacing D_x M) ((k : ℝ) * paSpacing D_x M)) :
    maxReceivedSnr P_t sigma_sq lam x_m y_m D_x h M (by omega) =
      receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k :=
  le_antisymm
    (Finset.sup'_le _ _ fun j _ => receivedSnr_le_of_mem_Icc hPt hsigma hlam hh hx j)
    (Finset.le_sup' (f := fun j => receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h j)
      (Finset.mem_Icc.mpr ⟨hk1, hkM⟩))

/-- Continuity of `maxReceivedSnr` in $x_m$ whenever $h \ne 0$. -/
theorem continuous_maxReceivedSnr
    (P_t sigma_sq lam y_m D_x h : ℝ) (M : ℕ) (hM : 1 ≤ M) (hh : h ≠ 0) :
    Continuous (fun x_m => maxReceivedSnr P_t sigma_sq lam x_m y_m D_x h M hM) := by
  have hcont : ∀ k ∈ Finset.Icc 1 M,
      Continuous (fun x_m => receivedSnr P_t sigma_sq lam x_m y_m (paSpacing D_x M) h k) := by
    intro k _
    by_cases hσ : sigma_sq = 0
    · simp only [receivedSnr, hσ, zero_mul, div_zero]; exact continuous_const
    · refine continuous_const.div (by fun_prop) fun x_m => mul_ne_zero hσ ?_
      nlinarith [sq_nonneg (x_m - paCoordX (paSpacing D_x M) k), sq_nonneg y_m,
        sq_pos_of_ne_zero hh]
  exact (Continuous.finset_sup' (Finset.nonempty_Icc.mpr hM) hcont).congr fun x_m =>
    Finset.sup'_apply (Finset.nonempty_Icc.mpr hM) _ x_m

/-- Full integral reduction for `maxReceivedSnr` over $[0, D_x]$ to `offsetSnr` over
$[-\delta/2, \delta/2]$. -/
theorem integral_comp_maxReceivedSnr_eq
    {g : ℝ → ℝ} (hg : Continuous g) {P_t sigma_sq lam y_m D_x h : ℝ} {M : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0)
    (hDx : 0 ≤ D_x) (hM : 1 ≤ M) :
    (1 / D_x) *
        ∫ x_m in (0 : ℝ)..D_x, g (maxReceivedSnr P_t sigma_sq lam x_m y_m D_x h M hM) =
      (1 / paSpacing D_x M) *
        ∫ eps in (-paSpacing D_x M / 2)..(paSpacing D_x M / 2),
          g (offsetSnr P_t sigma_sq lam eps y_m h) := by
  have hcont : Continuous (fun x_m => g (maxReceivedSnr P_t sigma_sq lam x_m y_m D_x h M hM)) :=
    hg.comp (continuous_maxReceivedSnr P_t sigma_sq lam y_m D_x h M hM hh)
  rw [← sum_integral_cells_eq_integral_zero_to_Dx hcont D_x hM,
    ← sum_integral_comp_receivedSnr_eq g P_t sigma_sq lam y_m D_x h M]
  congr 1
  refine Finset.sum_congr rfl fun k hk => intervalIntegral.integral_congr fun x_m hx => ?_
  rw [Finset.mem_Icc] at hk
  rw [Set.uIcc_of_le (by nlinarith [paSpacing_nonneg hDx M])] at hx
  rw [maxReceivedSnr_eq_of_mem_Icc hPt hsigma hlam hh hk.1 hk.2 hx]

/-- Nearest PA index $k \in \{1, \ldots, M\}$ on $[0, D_x]$ (clamping $D_x$ to $M$). -/
noncomputable def nearestPaIndex (D_x : ℝ) (M : ℕ) (x_m : ℝ) : ℕ :=
  min M (Nat.floor (x_m / paSpacing D_x M) + 1)

/-- Horizontal offset $\varepsilon = x_m - x_p$ between $x_m$ and its nearest pinching antenna. -/
noncomputable def nearestPaOffset (D_x : ℝ) (M : ℕ) (x_m : ℝ) : ℝ :=
  x_m - paCoordX (paSpacing D_x M) (nearestPaIndex D_x M x_m)

/-- On cell $[(k - 1)\delta, k\delta)$ ($1 \le k \le M$), `nearestPaIndex` equals $k$. -/
theorem nearestPaIndex_eq_of_mem_Ico
    {D_x x_m : ℝ} {M k : ℕ} (hDx : 0 < D_x) (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hx : x_m ∈ Set.Ico (((k : ℝ) - 1) * paSpacing D_x M) ((k : ℝ) * paSpacing D_x M)) :
    nearestPaIndex D_x M x_m = k := by
  have hδ : 0 < paSpacing D_x M := paSpacing_pos hDx (by omega)
  have hlo : ((k - 1 : ℕ) : ℝ) ≤ x_m / paSpacing D_x M := by
    rw [Nat.cast_sub hk1, Nat.cast_one, le_div_iff₀ hδ]; exact hx.1
  have hhi : x_m / paSpacing D_x M < ((k - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel, div_lt_iff₀ hδ]; exact hx.2
  have hfl : Nat.floor (x_m / paSpacing D_x M) = k - 1 :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)).mpr ⟨hlo, hhi⟩
  unfold nearestPaIndex; rw [hfl, Nat.sub_add_cancel hk1, Nat.min_eq_right hkM]

/-- On cell $[(k - 1)\delta, k\delta)$ ($1 \le k \le M$), `nearestPaOffset` equals $x_m - x_k$. -/
theorem nearestPaOffset_eq_of_mem_Ico
    {D_x x_m : ℝ} {M k : ℕ} (hDx : 0 < D_x) (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hx : x_m ∈ Set.Ico (((k : ℝ) - 1) * paSpacing D_x M) ((k : ℝ) * paSpacing D_x M)) :
    nearestPaOffset D_x M x_m = x_m - paCoordX (paSpacing D_x M) k := by
  unfold nearestPaOffset; rw [nearestPaIndex_eq_of_mem_Ico hDx hk1 hkM hx]

/-- The nearest-PA horizontal offset map $x_m \mapsto \varepsilon = x_m - x_p$ is measurable. -/
theorem measurable_nearestPaOffset (D_x : ℝ) (M : ℕ) : Measurable (nearestPaOffset D_x M) :=
  measurable_id.sub <| (measurable_of_countable (paCoordX (paSpacing D_x M))).comp <|
    (measurable_of_countable (fun n : ℕ => min M (n + 1))).comp <|
      Nat.measurable_floor.comp (measurable_id.div_const (paSpacing D_x M))

/-- Equivalence between `maxReceivedSnr` and `offsetSnr` at `nearestPaOffset` on $[0, D_x]$. -/
theorem maxReceivedSnr_eq_offsetSnr_nearestPaOffset
    {P_t sigma_sq lam x_m y_m D_x h : ℝ} {M : ℕ}
    (hPt : 0 < P_t) (hsigma : 0 < sigma_sq) (hlam : lam ≠ 0) (hh : h ≠ 0)
    (hDx : 0 < D_x) (hM : 1 ≤ M) (hx : x_m ∈ Set.Icc 0 D_x) :
    maxReceivedSnr P_t sigma_sq lam x_m y_m D_x h M hM =
      offsetSnr P_t sigma_sq lam (nearestPaOffset D_x M x_m) y_m h := by
  have hδ : 0 < paSpacing D_x M := paSpacing_pos hDx (by omega)
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hdiv : x_m / paSpacing x_m M = (M : ℝ) := by unfold paSpacing; field_simp [hDx.ne']
    have hidx : nearestPaIndex x_m M x_m = M := by
      unfold nearestPaIndex; rw [hdiv, Nat.floor_natCast]; omega
    have hmem : x_m ∈ Set.Icc (((M : ℝ) - 1) * paSpacing x_m M) ((M : ℝ) * paSpacing x_m M) := by
      rw [natCast_mul_paSpacing x_m (by omega : M ≠ 0)]
      exact ⟨by nlinarith [natCast_mul_paSpacing x_m (by omega : M ≠ 0)], le_rfl⟩
    rw [maxReceivedSnr_eq_of_mem_Icc hPt hsigma hlam hh hM le_rfl hmem,
      receivedSnr_eq_offsetSnr, nearestPaOffset, hidx]
  · set n := Nat.floor (x_m / paSpacing D_x M)
    have hnonneg : 0 ≤ x_m / paSpacing D_x M := div_nonneg hx.1 hδ.le
    have hn_lt : n < M := (Nat.floor_lt hnonneg).mpr <| by
      rw [div_lt_iff₀ hδ, natCast_mul_paSpacing D_x (by omega : M ≠ 0)]; exact hlt
    have hcell : x_m ∈ Set.Ico ((((n + 1 : ℕ) : ℝ) - 1) * paSpacing D_x M)
        (((n + 1 : ℕ) : ℝ) * paSpacing D_x M) :=
      ⟨by push_cast; rw [add_sub_cancel_right]; exact (le_div_iff₀ hδ).mp (Nat.floor_le hnonneg),
       by push_cast; exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)⟩
    rw [maxReceivedSnr_eq_of_mem_Icc hPt hsigma hlam hh (Nat.succ_le_succ (Nat.zero_le n)) hn_lt
      (Set.Ico_subset_Icc_self hcell), receivedSnr_eq_offsetSnr,
      nearestPaOffset_eq_of_mem_Ico hDx (Nat.succ_le_succ (Nat.zero_le n)) hn_lt hcell]

end Papers.arxiv_2511_01798
