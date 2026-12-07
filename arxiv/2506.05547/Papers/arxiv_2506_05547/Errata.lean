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

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import Papers.arxiv_2506_05547.ConstrainedIndex
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Source Discrepancy Counterexamples for `arXiv:2506.05547`

This module formalizes counterexamples to three misstatements in
`klein-gordon-cubic4.tex` (see
`Papers.«arxiv-2506.05547».ErrataSemigroup` for Lemma 2.1, `\label{lemmaC0}`):

1. **Proposition 3.1 (`\label{prop.WS}`, Equation `\eqref{curveeqSG1}`, line 610)**:
   The dispersion relation `\eqref{speed1}`–`\eqref{speed2}` gives
   $0 < 1 - c^2 = \frac{L^2}{16 K(k)^2 (1 + k^2)} < \frac{L^2}{4\pi^2}$ for $k \in (0, 1)$ and
   $L \in (0, 2\pi)$, i.e. $c \in (-1, -\sqrt{1 - L^2/(4\pi^2)}) \cup
   (\sqrt{1 - L^2/(4\pi^2)}, 1)$, whereas `\eqref{curveeqSG1}` states the complementary interval
   $(-\sqrt{1 - L^2/(4\pi^2)}, \sqrt{1 - L^2/(4\pi^2)})$. At $L = \pi$ and $c = 0$, no modulus
   $k \in (0, 1)$ satisfies the dispersion relation (`no_modulus_at_zero_speed_pi`).
2. **Lemma 3.3 (`\label{2eigenvalues}`, lines 641–644)**:
   Lemma 3.3 claims that outside its non-positive eigenvalues, the rest of the spectrum of
   $\mathcal{L}$ consists of a discrete set of eigenvalues. In fact, $1 - c^2$ always belongs to
   the essential spectrum of $\mathcal{L}$ and $\mathcal{L}_\Pi$ for every $L > 0$, $c \in
   \mathbb{R}$, and $h \in C(\mathbb{T}_1, \mathbb{R})$
   (`lameOpL_weyl_sequence_essential_spectrum`), and when $c = 0$ the eigenvalue $1$ has infinite
   multiplicity (`lameOpL_zero_speed_eigenvalue_one_inf_mult`).
3. **Remark 4.3 (`\label{KF4}`, lines 868–872)**:
   For superluminal waves ($|c| > 1$, $\tau = c^2 - 1 > 0$), Remark 4.3 claims that for dnoidal
   waves $\mathcal{L}$ has only one negative eigenvalue and that $d''(c) < 0$. In fact, whenever
   $1 < c^2$ the quadratic form of $\mathcal{L}$ and $\mathcal{L}_\Pi$ is unbounded below on an
   infinite orthogonal family (`lameOpL_superluminal_unbounded_below`), and for the dnoidal family
   $h_{\mathrm{dn}, k}(x) = \sqrt{\frac{2}{2 - k^2}} \mathrm{dn}\!\left(\frac{2 K(k)}{L} x;
   k\right)$ with speed $c_{\mathrm{dn}}(L, k) = \sqrt{1 + \frac{L^2}{4 K(k)^2 (2 - k^2)}}$, we
   have $d'(c) = -\mathcal{F}(h_c, c h_c')$ and there exist speeds $c_* > 1$ with $d''(c_*) > 0$
   (`dnoidal_momentum_slope_counterexample`).

## Main declarations

* `Papers.«arxiv-2506.05547».no_modulus_at_zero_speed_pi`: concrete disproof of
  `\eqref{curveeqSG1}` at $L = \pi$ and $c = 0$.
* `Papers.«arxiv-2506.05547».lameOpL_zero_speed_eigenvalue_one_inf_mult`: infinite multiplicity of
  eigenvalue $1$ for $\mathcal{L}$ and $\mathcal{L}_\Pi$ at $c = 0$.
* `Papers.«arxiv-2506.05547».lameOpL_weyl_sequence_essential_spectrum`: orthonormalized Fourier
  Weyl sequence proving $1 - c^2 \in \sigma_{\mathrm{ess}}(\mathcal{L}) \cap
  \sigma_{\mathrm{ess}}(\mathcal{L}_\Pi)$.
* `Papers.«arxiv-2506.05547».lameOpL_superluminal_unbounded_below`: unboundedness below of
  $\mathcal{L}$ and $\mathcal{L}_\Pi$ on an infinite orthogonal family when $1 < c^2$.
* `Papers.«arxiv-2506.05547».dnoidalWaveSpeed`, `dnoidalWaveFun`, `dnoidalWave_solves_ode`,
  `momentumFunctional_dnoidalWave`, `actionFunctional_dnoidalWave`, `hasDerivAt_dnoidalAction`,
  `dnoidal_momentum_slope_counterexample`: smooth superluminal dnoidal branch on
  $(1, \sqrt{1 + L^2/(2\pi^2)})$, verification of $-\tau h'' + h - h^3 = 0$, $d'(c) =
  -\mathcal{F}(h_c, c h_c')$, and existence of $c_* > 1$ with $d''(c_*) > 0$.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Proposition 3.1 (`\label{prop.WS}`, line 610): `no_modulus_at_zero_speed_pi`.
  * Lemma 3.3 (`\label{2eigenvalues}`, lines 641–644):
    `lameOpL_zero_speed_eigenvalue_one_inf_mult`, `lameOpL_weyl_sequence_essential_spectrum`.
  * Remark 4.3 (`\label{KF4}`, lines 868–872): `lameOpL_superluminal_unbounded_below`,
    `dnoidalWaveSpeed`, `dnoidalWaveFun`, `dnoidalWave_solves_ode`,
    `momentumFunctional_dnoidalWave`, `dnoidal_momentum_slope_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set TauCeti.Real Topology UnitAddTorus
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Proposition 3.1 (`\label{prop.WS}`, Line 610) Wave-Speed Domain Counterexample -/

/-- Counterexample to the literal wave-speed interval in Proposition 3.1 (`\label{prop.WS}`,
Equation `\eqref{curveeqSG1}`) of `arXiv:2506.05547`: for $L = \pi \in (0, 2\pi)$ and $c = 0$,
we have $0 \in (-\sqrt{1 - L^2/(4\pi^2)}, \sqrt{1 - L^2/(4\pi^2)})$, but no elliptic modulus
$k \in (0, 1)$ satisfies the traveling-wave dispersion relation
`1 / Real.sqrt (1 - c^2) = 4 * legendreK k * Real.sqrt (1 + k^2) / L`. -/
theorem no_modulus_at_zero_speed_pi :
    let L : ℝ := Real.pi
    let c : ℝ := 0
    0 < L ∧ L < 2 * Real.pi ∧
    |c| < Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2)) ∧
    ¬ ∃ k ∈ Set.Ioo (0 : ℝ) 1,
      1 / Real.sqrt (1 - c ^ 2) = 4 * legendreK k * Real.sqrt (1 + k ^ 2) / L := by
  dsimp only
  refine ⟨Real.pi_pos, by linarith [Real.pi_pos], ?_, ?_⟩
  · have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hval : 1 - Real.pi ^ 2 / (4 * Real.pi ^ 2) = 3 / 4 := by
      field_simp [hpi0]
      ring
    rw [abs_zero, hval]
    exact Real.sqrt_pos.2 (by norm_num)
  · rintro ⟨k, ⟨hk0, hk1⟩, hdisp⟩
    have hksq : k ^ 2 < 1 := by nlinarith
    have hK_ge : Real.pi / 2 ≤ legendreK k := by
      rw [legendreK_def, legendreF_def]
      have h1 := Real.pi_div_two_le_completeEllipticK (abs_lt.2 ⟨by linarith, hk1⟩)
      rw [Real.completeEllipticK_def] at h1
      refine h1.trans_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_)
      exact (legendreF_integrand_eq_inv_sqrt k θ).symm
    have hsqrt_gt : 1 < Real.sqrt (1 + k ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    have hK_pos : 0 < legendreK k := lt_of_lt_of_le (by positivity) hK_ge
    have hrhs_gt : 2 < 4 * legendreK k * Real.sqrt (1 + k ^ 2) / Real.pi := by
      have hmul : 2 * Real.pi < 4 * legendreK k * Real.sqrt (1 + k ^ 2) := by
        nlinarith [Real.pi_pos]
      rwa [lt_div_iff₀ Real.pi_pos]
    have hlhs : 1 / Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    linarith

/-! ### 2. Lemma 3.3 (`\label{2eigenvalues}`) Essential Spectrum and Infinite Multiplicity -/

section EssentialSpectrum

private def modeK (n : ℕ) : Fin 1 → ℤ := fun _ ↦ ((n + 1 : ℕ) : ℤ)

private theorem modeK_ne_zero (n : ℕ) : modeK n ≠ 0 := fun h ↦ by
  have := congrFun h 0; dsimp [modeK] at this; omega

private theorem neg_modeK_ne (n : ℕ) : -modeK n ≠ modeK n := fun h ↦ by
  have := congrFun h 0; dsimp [modeK] at this; omega

private theorem modeK_ne_of_ne {m n : ℕ} (hmn : m ≠ n) :
    modeK m ≠ modeK n ∧ modeK m ≠ -modeK n :=
  ⟨fun h ↦ by have := congrFun h 0; dsimp [modeK] at this; omega,
   fun h ↦ by have := congrFun h 0; dsimp [modeK] at this; omega⟩

private def cosModeCoeff (n : ℕ) (k : Fin 1 → ℤ) : ℝ :=
  if k = modeK n ∨ k = -modeK n then 1 else 0

private def sinModeCoeff (n : ℕ) (k : Fin 1 → ℤ) : ℝ :=
  if k = modeK n then 1 else if k = -modeK n then -1 else 0

private theorem cosModeCoeff_neg (n : ℕ) (k : Fin 1 → ℤ) :
    cosModeCoeff n (-k) = cosModeCoeff n k := by
  simp only [cosModeCoeff, show (-k = modeK n ∨ -k = -modeK n) ↔
    (k = modeK n ∨ k = -modeK n) by rw [neg_eq_iff_eq_neg, neg_inj, or_comm]]

private theorem sinModeCoeff_neg (n : ℕ) (k : Fin 1 → ℤ) :
    sinModeCoeff n (-k) = -sinModeCoeff n k := by
  simp only [sinModeCoeff]; have hne := neg_modeK_ne n
  by_cases h1 : k = modeK n
  · subst h1; simp [hne]
  · by_cases h2 : k = -modeK n
    · subst h2; simp [hne]
    · simp [h1, h2, show -k ≠ modeK n from fun h ↦ h2 (by rw [← h, neg_neg]),
        show -k ≠ -modeK n from fun h ↦ h1 (neg_inj.1 h)]

private theorem modeCoeff_summable (L : ℝ) (m n : ℕ) (a b : (Fin 1 → ℤ) → ℝ)
    (ha : ∀ k, k ≠ modeK n → k ≠ -modeK n → a k = 0)
    (hb : ∀ k, k ≠ modeK n → k ≠ -modeK n → b k = 0) :
    Summable fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq L k) ^ m * (a k ^ 2 + b k ^ 2) :=
  summable_of_ne_finset_zero (s := ({modeK n, -modeK n} : Finset (Fin 1 → ℤ))) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [ha k hk.1 hk.2, hb k hk.1 hk.2]

private def cosMode (L : ℝ) [Fact (0 < L)] (m n : ℕ) : HPer L m :=
  PeriodicSobolev.ofRealFourierCoeffs (cosModeCoeff n) (fun _ ↦ 0) (cosModeCoeff_neg n)
    (fun _ ↦ neg_zero.symm) (modeCoeff_summable L m n _ _
      (fun k h1 h2 ↦ by simp [cosModeCoeff, h1, h2]) (fun _ _ _ ↦ rfl))

private def sinMode (L : ℝ) [Fact (0 < L)] (m n : ℕ) : HPer L m :=
  PeriodicSobolev.ofRealFourierCoeffs (fun _ ↦ 0) (sinModeCoeff n) (fun _ ↦ rfl)
    (sinModeCoeff_neg n) (modeCoeff_summable L m n _ _ (fun _ _ _ ↦ rfl)
      (fun k h1 h2 ↦ by simp [sinModeCoeff, h1, h2]))

private theorem isPeriodicZeroMean_cosMode (L : ℝ) [Fact (0 < L)] (m n : ℕ) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (cosMode L m n)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]; dsimp only [cosMode]
  rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
  simp [cosModeCoeff, (modeK_ne_zero n).symm,
    show (0 : Fin 1 → ℤ) ≠ -modeK n from fun h ↦ modeK_ne_zero n (neg_eq_zero.1 h.symm)]

private theorem isPeriodicZeroMean_sinMode (L : ℝ) [Fact (0 < L)] (m n : ℕ) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (sinMode L m n)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]; dsimp only [sinMode]
  rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]

private def cosModeM (L : ℝ) [Fact (0 < L)] (m n : ℕ) : HPerM L m :=
  ⟨cosMode L m n, (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_cosMode L m n)⟩

private def sinModeM (L : ℝ) [Fact (0 < L)] (m n : ℕ) : HPerM L m :=
  ⟨sinMode L m n, (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_sinMode L m n)⟩

private def modeXi (L : ℝ) (n : ℕ) : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / L

private theorem modeXi_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < modeXi L n := by
  dsimp only [modeXi]; positivity

private theorem tendsto_modeXi_atTop {L : ℝ} (hL : 0 < L) : Tendsto (modeXi L) atTop atTop :=
  ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    (div_pos (mul_pos two_pos Real.pi_pos) hL)).congr fun n ↦ by
    dsimp only [Function.comp_apply, modeXi]; push_cast; ring

private theorem toLower_cosMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (n : ℕ) : PeriodicSobolev.toLower h (cosMode L m₂ n) = cosMode L m₁ n :=
  PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic hL.out
    (fun _ ↦ by simp [PeriodicSobolev.val_toLower, cosMode])
    (fun _ ↦ by simp [PeriodicSobolev.val_toLower, cosMode]))

private theorem toLower_sinMode {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (n : ℕ) : PeriodicSobolev.toLower h (sinMode L m₂ n) = sinMode L m₁ n :=
  PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic hL.out
    (fun _ ↦ by simp [PeriodicSobolev.val_toLower, sinMode])
    (fun _ ↦ by simp [PeriodicSobolev.val_toLower, sinMode]))

private theorem dxCLM_cosMode {L : ℝ} [hL : Fact (0 < L)] (m n : ℕ) :
    dxCLM L m (cosMode L (m + 1) n) = modeXi L n • sinMode L m n := by
  apply PeriodicSobolev.ext; refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [torusCosCoeff_dxCLM, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
      cosMode, sinMode]
  · simp only [torusSinCoeff_dxCLM, PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out,
      cosMode, sinMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, cosModeCoeff, sinModeCoeff]
    by_cases h1 : k = modeK n
    · subst h1; simp [modeK, modeXi]
    · by_cases h2 : k = -modeK n
      · subst h2; simp only [neg_modeK_ne n, false_or, ↓reduceIte, mul_one, mul_neg]
        dsimp [modeK, modeXi]; push_cast; ring
      · simp [h1, h2]

private theorem dxCLM_sinMode {L : ℝ} [hL : Fact (0 < L)] (m n : ℕ) :
    dxCLM L m (sinMode L (m + 1) n) = (-modeXi L n) • cosMode L m n := by
  apply PeriodicSobolev.ext; refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_dxCLM, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
      cosMode, sinMode, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, cosModeCoeff, sinModeCoeff]
    by_cases h1 : k = modeK n
    · subst h1; simp [modeK, modeXi]
    · by_cases h2 : k = -modeK n
      · subst h2; simp only [neg_modeK_ne n, false_or, ↓reduceIte, mul_neg, mul_one, neg_neg]
        dsimp [modeK, modeXi]; push_cast; ring
      · simp [h1, h2]
  · rw [torusSinCoeff_dxCLM, PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]
    simp only [cosMode, sinMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, mul_zero]

private theorem cosMode_coeff_zero {L : ℝ} [Fact (0 < L)] (m n : ℕ) {k : Fin 1 → ℤ}
    (h1 : k ≠ modeK n) (h2 : k ≠ -modeK n) :
    torusCosCoeff (cosMode L m n).val k = 0 ∧ torusSinCoeff (cosMode L m n).val k = 0 := by
  simp [cosMode, cosModeCoeff, h1, h2]

private theorem sinMode_coeff_zero {L : ℝ} [Fact (0 < L)] (m n : ℕ) {k : Fin 1 → ℤ}
    (h1 : k ≠ modeK n) (h2 : k ≠ -modeK n) :
    torusCosCoeff (sinMode L m n).val k = 0 ∧ torusSinCoeff (sinMode L m n).val k = 0 := by
  simp [sinMode, sinModeCoeff, h1, h2]

private theorem norm_toL2_pair_sq {L : ℝ} [hL : Fact (0 < L)] (n : ℕ) (u : L2Per L)
    (hsupp : ∀ k, k ≠ modeK n → k ≠ -modeK n →
      torusCosCoeff u.val k = 0 ∧ torusSinCoeff u.val k = 0)
    (h1 : torusCosCoeff u.val (modeK n) ^ 2 + torusSinCoeff u.val (modeK n) ^ 2 = 1)
    (h2 : torusCosCoeff u.val (-modeK n) ^ 2 + torusSinCoeff u.val (-modeK n) ^ 2 = 1) :
    ‖PeriodicSobolev.toL2 u‖ ^ 2 = 2 * L := by
  have hs : (∑ k ∈ ({modeK n, -modeK n} : Finset (Fin 1 → ℤ)),
      L ^ 1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) = 2 * L := by
    rw [Finset.sum_pair (neg_modeK_ne n).symm, h1, h2]; ring
  rw [PeriodicSobolev.toL2_apply, ← hs]
  refine (hasSum_norm_sq_periodicBoxMeasure hL.out u.val).unique
    (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨hc, hs'⟩ := hsupp k hk.1 hk.2; simp [hc, hs']

private theorem norm_toL2_cosMode_sq {L : ℝ} [Fact (0 < L)] (m n : ℕ) :
    ‖PeriodicSobolev.toL2 (cosMode L m n)‖ ^ 2 = 2 * L := by
  rw [← PeriodicSobolev.toL2_toLower (Nat.zero_le m), toLower_cosMode]
  exact norm_toL2_pair_sq n (cosMode L 0 n) (fun _ h1 h2 ↦ cosMode_coeff_zero 0 n h1 h2)
    (by simp [cosMode, cosModeCoeff]) (by simp [cosMode, cosModeCoeff])

private theorem norm_toL2_sinMode_sq {L : ℝ} [Fact (0 < L)] (m n : ℕ) :
    ‖PeriodicSobolev.toL2 (sinMode L m n)‖ ^ 2 = 2 * L := by
  rw [← PeriodicSobolev.toL2_toLower (Nat.zero_le m), toLower_sinMode]
  exact norm_toL2_pair_sq n (sinMode L 0 n) (fun _ h1 h2 ↦ sinMode_coeff_zero 0 n h1 h2)
    (by simp [sinMode, sinModeCoeff]) (by simp [sinMode, sinModeCoeff])

private theorem l2Inner_pair_eq_zero {L : ℝ} [hL : Fact (0 < L)] {m n : ℕ} (hmn : m ≠ n)
    (u v : L2Per L)
    (hu : ∀ k, k ≠ modeK m → k ≠ -modeK m →
      torusCosCoeff u.val k = 0 ∧ torusSinCoeff u.val k = 0)
    (hv : ∀ k, k ≠ modeK n → k ≠ -modeK n →
      torusCosCoeff v.val k = 0 ∧ torusSinCoeff v.val k = 0) :
    l2Inner L u v = 0 := by
  rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
  have hsum := hasSum_inner_periodicBoxMeasure hL.out u.val v.val
  have hzero : (fun k : Fin 1 → ℤ ↦ L ^ 1 * (torusCosCoeff u.val k * torusCosCoeff v.val k +
      torusSinCoeff u.val k * torusSinCoeff v.val k)) = 0 := by
    ext k; obtain ⟨hne1, hne2⟩ := modeK_ne_of_ne hmn
    by_cases hm : k = modeK m ∨ k = -modeK m
    · rcases hm with rfl | rfl
      · obtain ⟨hc, hs⟩ := hv _ hne1 hne2; simp [hc, hs]
      · obtain ⟨hc, hs⟩ := hv _ (fun h ↦ hne2 (by rw [← h, neg_neg]))
          (fun h ↦ hne1 (neg_inj.1 h))
        simp [hc, hs]
    · rw [not_or] at hm; obtain ⟨hc, hs⟩ := hu k hm.1 hm.2; simp [hc, hs]
  rw [hzero] at hsum; exact hsum.unique hasSum_zero

private theorem l2Inner_cosMode_eq_zero {L : ℝ} [Fact (0 < L)] {m n : ℕ} (hmn : m ≠ n) :
    l2Inner L (cosMode L 0 m) (cosMode L 0 n) = 0 :=
  l2Inner_pair_eq_zero hmn _ _
    (fun _ h1 h2 ↦ cosMode_coeff_zero 0 m h1 h2) (fun _ h1 h2 ↦ cosMode_coeff_zero 0 n h1 h2)

private theorem l2Inner_sinMode_eq_zero {L : ℝ} [Fact (0 < L)] {m n : ℕ} (hmn : m ≠ n) :
    l2Inner L (sinMode L 0 m) (sinMode L 0 n) = 0 :=
  l2Inner_pair_eq_zero hmn _ _
    (fun _ h1 h2 ↦ sinMode_coeff_zero 0 m h1 h2) (fun _ h1 h2 ↦ sinMode_coeff_zero 0 n h1 h2)

private theorem norm_potentialMulL2Per_le {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (u : L2Per L) :
    ‖potentialMulL2Per L h u‖ ≤ (3 * ‖h‖ ^ 2) * ‖u‖ := by
  have hnorm_sq (v : L2Per L) :
      ‖v‖ ^ 2 = ∫ z, v.val z * v.val z ∂(periodicBoxMeasure 1 L) := by
    rw [PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  have hsq : ‖potentialMulL2Per L h u‖ ^ 2 ≤ ((3 * ‖h‖ ^ 2) * ‖u‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hnorm_sq, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_self_nonneg _)
      (((Lp.memLp u.val).integrable_sq.congr (ae_of_all _ fun _ ↦ by simp [sq])).const_mul _) ?_
    filter_upwards [coeFn_potentialMulL2Per h u] with z hz
    rw [hz, show (3 * h z ^ 2 * u.val z) * (3 * h z ^ 2 * u.val z) =
      (3 * h z ^ 2) ^ 2 * (u.val z * u.val z) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      ((sq_abs (h z)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (h.norm_coe_le_norm z) 2)
      (by norm_num)) 2) (mul_self_nonneg _)
  nlinarith [norm_nonneg (potentialMulL2Per L h u),
    mul_nonneg (by positivity : 0 ≤ 3 * ‖h‖ ^ 2) (norm_nonneg u)]

/-- Equivalence between `lameOpL1`, `lameOpL`, `lameOpLPi` (in `LameSpectrum.lean`) and
`linearizedOpL1`, `linearizedOpL`, `constrainedOpLPi` (in `Defs.lean`). -/
theorem lameOpL_eq_linearizedOpL {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (h : C(UnitAddTorus (Fin 1), ℝ)) :
    (∀ ω p, lameOpL1 L ω h p = linearizedOpL1 L ω h p) ∧
    (∀ pq, lameOpL L c h pq = linearizedOpL L c h pq) ∧
    (∀ pq, lameOpLPi L c h pq = constrainedOpLPi L c h pq) := by
  have h1 : ∀ ω p, lameOpL1 L ω h p = linearizedOpL1 L ω h p := fun ω p ↦ by
    apply PeriodicSobolev.ext; apply Lp.ext
    rw [lameOpL1_apply, PeriodicSobolev.val_add, PeriodicSobolev.val_sub,
      PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower]
    filter_upwards [linearizedOpL1_val_ae_eq (ω := ω) h p,
      coeFn_potentialMulL2Per h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p),
      Lp.coeFn_add ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val - p.val)
        (potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)).val,
      Lp.coeFn_sub ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val) p.val,
      Lp.coeFn_smul (-ω) (dxCLM L 0 (dxCLM L 1 p)).val] with
      z hlin hpot hadd hsub hsmul
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hpot,
      PeriodicSobolev.val_toLower, hlin]
  have h2 : ∀ pq, lameOpL L c h pq = linearizedOpL L c h pq := fun pq ↦ by
    ext1 <;> simp only [lameOpL_apply, linearizedOpL_apply, h1]
  refine ⟨h1, h2, fun pq ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩ <;>
    simp only [lameOpLPi_apply, constrainedOpLPi_apply, h2]

/-- Counterexample to Lemma 3.3 (`\label{2eigenvalues}`, lines 641–644) at $c = 0$: for every
$L > 0$ and every $h \in C(\mathbb{T}_1, \mathbb{R})$, the eigenvalue $1$ of $\mathcal{L}$ and
$\mathcal{L}_\Pi$ has infinite multiplicity, realized by the pairwise
$L^2_{\mathrm{per}}$-orthogonal zero-mean cosine modes
$V_n = (0, \cos(\frac{2\pi(n+1)}{L}\cdot))$. -/
theorem lameOpL_zero_speed_eigenvalue_one_inf_mult (L : ℝ) [hL : Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) :
    ∃ V : ℕ → HPerM L 2 × HPerM L 1,
      (∀ n : ℕ, (V n).1 = 0 ∧
        ‖PeriodicSobolev.toL2 (V n).2.1‖ ≠ 0 ∧
        ‖PeriodicSobolev.toL2 (V n).2.1‖ ^ 2 = 2 * L ∧
        lameOpL L 0 h ((V n).1.1, (V n).2.1) =
          (0, PeriodicSobolev.toLower (by omega : 0 ≤ 1) (V n).2.1) ∧
        ((lameOpLPi L 0 h (V n)).1 : L2Per L) = 0 ∧
        ((lameOpLPi L 0 h (V n)).2 : L2Per L) =
          PeriodicSobolev.toLower (by omega : 0 ≤ 1) (V n).2.1) ∧
      (∀ m n : ℕ, m ≠ n →
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (V m).1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (V n).1.1) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (V m).2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (V n).2.1) = 0) := by
  let V : ℕ → HPerM L 2 × HPerM L 1 := fun n ↦ (0, cosModeM L 1 n)
  have hpot0 : potentialMulL2Per L h (0 : L2Per L) = 0 := by
    apply PeriodicSobolev.ext; apply Lp.ext
    filter_upwards [coeFn_potentialMulL2Per h (0 : L2Per L),
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := periodicBoxMeasure 1 L)] with z hz1 hz0
    rw [PeriodicSobolev.val_zero] at hz1 ⊢; rw [hz1, hz0, Pi.zero_apply, mul_zero]
  have hL10 : lameOpL1 L 1 h (0 : HPer L 2) = 0 := by
    rw [lameOpL1_apply, map_zero, map_zero, smul_zero, map_zero, sub_zero, hpot0, add_zero]
  refine ⟨V, fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · have hnorm_sq : ‖PeriodicSobolev.toL2 (V n).2.1‖ ^ 2 = 2 * L := norm_toL2_cosMode_sq 1 n
    have hnorm_ne : ‖PeriodicSobolev.toL2 (V n).2.1‖ ≠ 0 := fun hz ↦ by
      rw [hz, zero_pow (by norm_num)] at hnorm_sq; linarith [hL.out]
    have hL_eq : lameOpL L 0 h ((V n).1.1, (V n).2.1) =
        (0, PeriodicSobolev.toLower (by omega : 0 ≤ 1) (V n).2.1) := by
      change lameOpL L 0 h ((0 : HPer L 2), (V n).2.1) = _
      rw [lameOpL_apply, hL10, zero_smul, add_zero, neg_zero, zero_smul, zero_add]
    exact ⟨rfl, hnorm_ne, hnorm_sq, hL_eq,
      by rw [(lameOpLPi_apply 0 h (V n)).1, hL_eq, map_zero],
      by rw [(lameOpLPi_apply 0 h (V n)).2, hL_eq]⟩
  · have h1 : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (V m).1.1 = 0 := map_zero _
    have h2 (k : ℕ) : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (V k).2.1 = cosMode L 0 k :=
      toLower_cosMode (by omega) k
    rw [h1, show l2Inner L (0 : L2Per L) _ = 0 from by simp [l2Inner_def], zero_add,
      h2 m, h2 n, l2Inner_cosMode_eq_zero hmn]

/-- Counterexample to Lemma 3.3 (`\label{2eigenvalues}`, lines 641–644) for arbitrary wave speed
$c \in \mathbb{R}$, $L > 0$, and $h \in C(\mathbb{T}_1, \mathbb{R})$: the Fourier Weyl sequence
$W_n = \bigl(-\frac{c}{\xi_n} \mathrm{sinMode}_{n+1}, \mathrm{cosMode}_{n+1}\bigr)$ with
$\xi_n = \frac{2\pi(n+1)}{L}$ is pairwise $L^2_{\mathrm{per}}$-orthogonal, satisfies
$2L \le \|W_n\|_{L^2}^2 \to 2L$, and has $\|(\mathcal{L} - (1 - c^2) I) W_n\|_{L^2} \to 0$ and
$\|(\mathcal{L}_\Pi - (1 - c^2) I) W_n\|_{L^2} \to 0$, proving
$1 - c^2 \in \sigma_{\mathrm{ess}}(\mathcal{L}) \cap \sigma_{\mathrm{ess}}(\mathcal{L}_\Pi)$. -/
theorem lameOpL_weyl_sequence_essential_spectrum (L c : ℝ) [hL : Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) :
    ∃ W : ℕ → HPerM L 2 × HPerM L 1,
      (∀ n : ℕ, 2 * L ≤ ‖PeriodicSobolev.toL2 (W n).1.1‖ ^ 2 +
        ‖PeriodicSobolev.toL2 (W n).2.1‖ ^ 2) ∧
      Tendsto (fun n : ℕ ↦ ‖PeriodicSobolev.toL2 (W n).1.1‖ ^ 2 +
        ‖PeriodicSobolev.toL2 (W n).2.1‖ ^ 2) atTop (𝓝 (2 * L)) ∧
      (∀ m n : ℕ, m ≠ n →
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W m).1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W m).2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W n).2.1) = 0) ∧
      Tendsto (fun n : ℕ ↦
        ‖(lameOpL L c h ((W n).1.1, (W n).2.1)).1 -
          (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1‖ +
        ‖(lameOpL L c h ((W n).1.1, (W n).2.1)).2 -
          (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W n).2.1‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        ‖((lameOpLPi L c h (W n)).1 : L2Per L) -
          (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1‖ +
        ‖((lameOpLPi L c h (W n)).2 : L2Per L) -
          (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W n).2.1‖)
        atTop (𝓝 0) := by
  let W : ℕ → HPerM L 2 × HPerM L 1 := fun n ↦
    ((-c / modeXi L n) • sinModeM L 2 n, cosModeM L 1 n)
  have hnorm_p (n : ℕ) :
      ‖PeriodicSobolev.toL2 (W n).1.1‖ = (|c| / modeXi L n) * Real.sqrt (2 * L) := by
    change ‖PeriodicSobolev.toL2 ((-c / modeXi L n) • sinMode L 2 n)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (modeXi_pos hL.out n), ← Real.sqrt_sq (norm_nonneg _), norm_toL2_sinMode_sq]
  have hnorm_q (n : ℕ) : ‖PeriodicSobolev.toL2 (W n).2.1‖ ^ 2 = 2 * L := norm_toL2_cosMode_sq 1 n
  have hres1_eq (n : ℕ) :
      (lameOpL L c h ((W n).1.1, (W n).2.1)).1 -
        (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1 =
      (c ^ 2 - 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1 +
        potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1) := by
    have hdx2 : (-1 : ℝ) • dxCLM L 0 (dxCLM L 1 (W n).1.1) + c • dxCLM L 0 (W n).2.1 = 0 := by
      change (-1 : ℝ) • dxCLM L 0 (dxCLM L 1 ((-c / modeXi L n) • sinMode L 2 n)) +
        c • dxCLM L 0 (cosMode L 1 n) = 0
      rw [map_smul, map_smul, dxCLM_sinMode, map_smul, dxCLM_cosMode, smul_smul, smul_smul,
        smul_smul, smul_smul, ← add_smul,
        show (-1 : ℝ) * (-c / modeXi L n) * (-modeXi L n) * modeXi L n + c * modeXi L n = 0 by
          field_simp [(modeXi_pos hL.out n).ne']; ring, zero_smul]
    rw [lameOpL_apply, lameOpL1_apply]
    set p₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1
    rw [show ((-1 : ℝ) • dxCLM L 0 (dxCLM L 1 (W n).1.1) - p₀ + potentialMulL2Per L h p₀ +
          c • dxCLM L 0 (W n).2.1) - (1 - c ^ 2) • p₀ =
        ((-1 : ℝ) • dxCLM L 0 (dxCLM L 1 (W n).1.1) + c • dxCLM L 0 (W n).2.1) +
          ((c ^ 2 - 2) • p₀ + potentialMulL2Per L h p₀) by module, hdx2, zero_add]
  have hres2_eq (n : ℕ) :
      (lameOpL L c h ((W n).1.1, (W n).2.1)).2 -
        (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W n).2.1 = 0 := by
    have hdx_p : dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (W n).1.1) =
        c • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W n).2.1 := by
      change dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
          ((-c / modeXi L n) • sinMode L 2 n)) =
        c • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (cosMode L 1 n)
      rw [map_smul, toLower_sinMode, map_smul, dxCLM_sinMode, toLower_cosMode, smul_smul]
      congr 1; field_simp [(modeXi_pos hL.out n).ne']
    rw [lameOpL_apply, hdx_p, smul_smul]
    set q₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W n).2.1
    rw [show (-c * c) • q₀ + q₀ - (1 - c ^ 2) • q₀ = ((-c * c) + 1 - (1 - c ^ 2)) • q₀ by module,
      show (-c * c) + 1 - (1 - c ^ 2) = 0 by ring, zero_smul]
  have htend_p : Tendsto (fun n : ℕ ↦ ‖PeriodicSobolev.toL2 (W n).1.1‖) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ |c| * Real.sqrt (2 * L) * (modeXi L n)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_inv_atTop_zero.comp (tendsto_modeXi_atTop hL.out)).const_mul
          (|c| * Real.sqrt (2 * L)))
    exact hinv.congr fun n ↦ by rw [hnorm_p n, div_eq_mul_inv]; ring
  have htend_res1 : Tendsto (fun n : ℕ ↦
      ‖(lameOpL L c h ((W n).1.1, (W n).2.1)).1 -
        (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1‖) atTop (𝓝 0) := by
    let C : ℝ := |c ^ 2 - 2| + 3 * ‖h‖ ^ 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using htend_p.const_mul C) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hres1_eq n]
    have hlow : ‖PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1‖ =
        ‖PeriodicSobolev.toL2 (W n).1.1‖ := by
      rw [PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_toLower]
    have h1 := norm_add_le ((c ^ 2 - 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1)
      (potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1))
    have h2 : ‖(c ^ 2 - 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1‖ =
        |c ^ 2 - 2| * ‖PeriodicSobolev.toL2 (W n).1.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, hlow]
    have h3 := (norm_potentialMulL2Per_le h (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (W n).1.1)).trans_eq (by rw [hlow])
    dsimp only [C]; linarith
  refine ⟨W, fun n ↦ by rw [hnorm_q n]; linarith [sq_nonneg ‖PeriodicSobolev.toL2 (W n).1.1‖],
    ?_, fun m n hmn ↦ ?_, by simpa only [hres2_eq, norm_zero, add_zero] using htend_res1, ?_⟩
  · simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add] using
      ((htend_p.pow 2).add_const (2 * L)).congr fun n ↦ by rw [hnorm_q n]
  · have hp_low (k : ℕ) : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W k).1.1 =
        (-c / modeXi L k) • sinMode L 0 k := by
      change PeriodicSobolev.toLower (by omega : 0 ≤ 2) ((-c / modeXi L k) • sinMode L 2 k) = _
      rw [map_smul, toLower_sinMode]
    have hq_low (k : ℕ) : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (W k).2.1 =
        cosMode L 0 k := toLower_cosMode (by omega) k
    rw [hp_low m, hp_low n, hq_low m, hq_low n, l2Inner_def, map_smul, map_smul, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, ← l2Inner_def, l2Inner_sinMode_eq_zero hmn,
      l2Inner_cosMode_eq_zero hmn]; ring
  · have htend_pi1 : Tendsto (fun n : ℕ ↦
        ‖((lameOpLPi L c h (W n)).1 : L2Per L) -
          (1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_res1
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hzm : IsPeriodicZeroMean (PeriodicSobolev.toL2
          ((1 - c ^ 2) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (W n).1.1)) := by
        rw [map_smul, PeriodicSobolev.toL2_toLower]
        exact ((mem_periodicZeroMeanSubspace_iff (W n).1.1).1 (W n).1.2).smul hL.out _
      rw [(lameOpLPi_apply c h (W n)).1]
      conv_lhs => rw [← periodicFluctProj_eq_self_of_zeroMean hzm, ← map_sub]
      exact norm_periodicFluctProj_le _
    exact htend_pi1.congr fun n ↦ by
      rw [(lameOpLPi_apply c h (W n)).2, hres2_eq n, norm_zero, add_zero]

end EssentialSpectrum

/-! ### 3. Remark 4.3 (`\label{KF4}`, Lines 868–872): Superluminal Unboundedness and Dnoidal
Momentum Slope -/

section SuperluminalUnbounded

/-- Disproof of the Morse-index-$1$ claim in Remark 4.3 (`\label{KF4}`, lines 868–872): whenever
$|c| > 1$ ($1 < c^2$), for every $L > 0$ and $h \in C(\mathbb{T}_1, \mathbb{R})$, there is an
infinite pairwise $L^2_{\mathrm{per}}$-orthogonal sequence $U_n = (\mathrm{sinMode}_{n+1},
c\,\partial_x \mathrm{sinMode}_{n+1}) \in H^2_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}$
along which the quadratic forms of both $\mathcal{L}$ and $\mathcal{L}_\Pi$ tend to $-\infty$. -/
theorem lameOpL_superluminal_unbounded_below {L c : ℝ} [hL : Fact (0 < L)]
    (hc : 1 < c ^ 2) (h : C(UnitAddTorus (Fin 1), ℝ)) :
    ∃ U : ℕ → HPerM L 2 × HPerM L 1,
      (∀ n : ℕ, ‖PeriodicSobolev.toL2 (U n).1.1‖ ^ 2 = 2 * L) ∧
      (∀ m n : ℕ, m ≠ n →
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (U m).1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (U n).1.1) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (U m).2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (U n).2.1) = 0) ∧
      Tendsto (fun n : ℕ ↦
        l2Inner L (lameOpL L c h ((U n).1.1, (U n).2.1)).1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (U n).1.1) +
        l2Inner L (lameOpL L c h ((U n).1.1, (U n).2.1)).2
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (U n).2.1))
        atTop atBot ∧
      Tendsto (fun n : ℕ ↦
        l2Inner L ((lameOpLPi L c h (U n)).1 : L2Per L)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (U n).1.1) +
        l2Inner L ((lameOpLPi L c h (U n)).2 : L2Per L)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (U n).2.1))
        atTop atBot := by
  let U : ℕ → HPerM L 2 × HPerM L 1 := fun n ↦
    (sinModeM L 2 n, c • dxZeroMeanCLM L 1 (sinModeM L 2 n))
  have hnorm_p (n : ℕ) : ‖PeriodicSobolev.toL2 (U n).1.1‖ ^ 2 = 2 * L := norm_toL2_sinMode_sq 2 n
  have hquad_eq (n : ℕ) :
      l2Inner L (lameOpL L c h ((U n).1.1, (U n).2.1)).1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (U n).1.1) +
        l2Inner L (lameOpL L c h ((U n).1.1, (U n).2.1)).2
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (U n).2.1) =
        (1 - c ^ 2) * (modeXi L n ^ 2 * (2 * L)) +
          ∫ z, (-1 + 3 * h z ^ 2) * ((U n).1.1.val z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
    rw [l2Inner_lameOpL_eq_lameOpL1_add_norm_sq, l2Inner_lameOpL1_eq_grad_add_potential,
      show (U n).2.1 = c • dxCLM L 1 (U n).1.1 by simp [U, coe_dxZeroMeanCLM],
      map_smul, sub_self, norm_zero, zero_pow (by norm_num), add_zero,
      show ‖PeriodicSobolev.toL2 (dxCLM L 1 (U n).1.1)‖ ^ 2 = modeXi L n ^ 2 * (2 * L) by
        change ‖PeriodicSobolev.toL2 (dxCLM L 1 (sinMode L 2 n))‖ ^ 2 = _
        rw [dxCLM_sinMode, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
          norm_toL2_cosMode_sq 1 n]]
  have hpot_le (n : ℕ) :
      ∫ z, (-1 + 3 * h z ^ 2) * ((U n).1.1.val z) ^ 2 ∂(periodicBoxMeasure 1 L) ≤
        3 * ‖h‖ ^ 2 * (2 * L) := by
    have hsq (z : UnitAddTorus (Fin 1)) : h z ^ 2 ≤ ‖h‖ ^ 2 :=
      (sq_abs (h z)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (h.norm_coe_le_norm z) 2
    have hi_sq := (Lp.memLp (U n).1.1.val).integrable_sq
    have hi_lhs := hi_sq.bdd_mul
      (by fun_prop : Continuous fun z ↦ -1 + 3 * h z ^ 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        calc |-1 + 3 * h z ^ 2| ≤ |-1| + |3 * h z ^ 2| := abs_add_le _ _
          _ = 1 + 3 * h z ^ 2 := by rw [abs_neg, abs_one, abs_of_nonneg (by positivity)]
          _ ≤ 1 + 3 * ‖h‖ ^ 2 := by linarith [hsq z])
    have hmono := integral_mono hi_lhs (hi_sq.const_mul (3 * ‖h‖ ^ 2)) fun z ↦
      mul_le_mul_of_nonneg_right (by linarith [hsq z]) (sq_nonneg _)
    have hnorm_int : ∫ z, ((U n).1.1.val z) ^ 2 ∂(periodicBoxMeasure 1 L) = 2 * L := by
      rw [← hnorm_p n, PeriodicSobolev.toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
    rwa [integral_const_mul, hnorm_int] at hmono
  have htend_quad : Tendsto (fun n : ℕ ↦
      l2Inner L (lameOpL L c h ((U n).1.1, (U n).2.1)).1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (U n).1.1) +
      l2Inner L (lameOpL L c h ((U n).1.1, (U n).2.1)).2
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (U n).2.1)) atTop atBot := by
    have hxi2 : Tendsto (fun n : ℕ ↦ modeXi L n ^ 2 * (2 * L)) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_modeXi_atTop hL.out)).atTop_mul_const (by linarith [hL.out])
    refine tendsto_atBot_mono' atTop
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hquad_eq n]; linarith [hpot_le n])
      ((Tendsto.const_mul_atTop_of_neg (by linarith [hc] : 1 - c ^ 2 < 0) hxi2).atBot_add
        (tendsto_const_nhds (x := 3 * ‖h‖ ^ 2 * (2 * L))))
  refine ⟨U, hnorm_p, fun m n hmn ↦ ?_, htend_quad, ?_⟩
  · have hp_low (k : ℕ) : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (U k).1.1 =
        sinMode L 0 k := toLower_sinMode (by omega) k
    have hq_low (k : ℕ) : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (U k).2.1 =
        (c * (-modeXi L k)) • cosMode L 0 k := by
      simp only [U, Submodule.coe_smul, coe_dxZeroMeanCLM,
        show (sinModeM L 2 k).1 = sinMode L 2 k from rfl, dxCLM_sinMode, smul_smul, map_smul,
        toLower_cosMode]
    rw [hp_low m, hp_low n, hq_low m, hq_low n, l2Inner_sinMode_eq_zero hmn, zero_add,
      l2Inner_def, map_smul, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← l2Inner_def, l2Inner_cosMode_eq_zero hmn, mul_zero, mul_zero]
  · refine htend_quad.congr fun n ↦ congrArg₂ (· + ·) ?_
        (by rw [(lameOpLPi_apply c h (U n)).2])
    symm; rw [(lameOpLPi_apply c h (U n)).1, l2Inner_def, l2Inner_def, toL2_periodicFluctProj]
    refine inner_periodicFluctProjL2_eq_of_zeroMean hL.out _ ?_
    rw [PeriodicSobolev.toL2_toLower]
    exact (mem_periodicZeroMeanSubspace_iff (U n).1.1).1 (U n).1.2

end SuperluminalUnbounded

section DnoidalCounterexample

private theorem hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private def dnoidalFactor (k : ℝ) : ℝ :=
  (2 - k ^ 2) * legendreEc k - 2 * (1 - k ^ 2) * legendreK k

private theorem hasDerivAt_dnoidalFactor {k : ℝ} (hk0 : k ≠ 0) (hk2 : k ^ 2 < 1) :
    HasDerivAt dnoidalFactor (3 * k * (legendreK k - legendreEc k)) k := by
  have h1 := ((hasDerivAt_sq' k).const_sub 2).fun_mul (hasDerivAt_legendreEc hk2)
  have h2 := (((hasDerivAt_sq' k).const_sub 1).const_mul 2).fun_mul (hasDerivAt_legendreK hk2)
  change HasDerivAt (fun t ↦ (2 - t ^ 2) * legendreEc t - 2 * (1 - t ^ 2) * legendreK t) _ k
  convert h1.fun_sub h2 using 1
  field_simp [hk0, (by linarith : 1 - k ^ 2 ≠ 0)]; ring

private theorem dnoidalFactor_pos {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) : 0 < dnoidalFactor k := by
  have hcont : ContinuousOn dnoidalFactor (Ico 0 1) :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).mul continuous_legendreEc.continuousOn).sub
      ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul
        (continuousOn_legendreK.mono fun t ht ↦ by rw [mem_ofPred_eq]; nlinarith [ht.1, ht.2]))
  have hmono : StrictMonoOn dnoidalFactor (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun t ht ↦ ?_
    rw [interior_Ico] at ht; have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    rw [(hasDerivAt_dnoidalFactor ht.1.ne' ht2).deriv]
    have hE := legendreEc_lt_of_sq_lt (by nlinarith [ht.1] : (0 : ℝ) ^ 2 < t ^ 2)
    have hK := legendreK_lt_of_sq_lt (by nlinarith [ht.1] : (0 : ℝ) ^ 2 < t ^ 2) ht2
    rw [legendreEc_zero] at hE; rw [legendreK_zero] at hK
    exact mul_pos (mul_pos (by norm_num) ht.1) (by linarith)
  rw [← show dnoidalFactor 0 = 0 by simp [dnoidalFactor, legendreEc_zero, legendreK_zero]]
  exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨hk.1.le, hk.2⟩ hk.1

/-- Dispersion relation for positive superluminal dnoidal traveling waves (`\eqref{KF4}`):
$$c_{\mathrm{dn}}(L, k) = \sqrt{1 + \frac{L^2}{4 K(k)^2 (2 - k^2)}} > 1.$$ -/
def dnoidalWaveSpeed (L k : ℝ) : ℝ :=
  Real.sqrt (1 + L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2)))

/-- Unfolding lemma for `dnoidalWaveSpeed`. -/
@[simp]
theorem dnoidalWaveSpeed_apply (L k : ℝ) : dnoidalWaveSpeed L k =
    Real.sqrt (1 + L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2))) := by rfl

/-- Limiting maximum dnoidal wave speed $c_{\max}(L) = \sqrt{1 + \frac{L^2}{2\pi^2}}$ as
$k \to 0^+$. -/
def dnoidalMaxSpeed (L : ℝ) : ℝ := Real.sqrt (1 + L ^ 2 / (2 * Real.pi ^ 2))

/-- Unfolding lemma for `dnoidalMaxSpeed`. -/
@[simp]
theorem dnoidalMaxSpeed_apply (L : ℝ) :
    dnoidalMaxSpeed L = Real.sqrt (1 + L ^ 2 / (2 * Real.pi ^ 2)) := by rfl

/-- Superluminal dnoidal wave-speed interval $(1, c_{\max}(L))$. -/
def dnoidalSpeedDomain (L : ℝ) : Set ℝ := Set.Ioo 1 (dnoidalMaxSpeed L)

/-- Membership characterization for `dnoidalSpeedDomain`. -/
@[simp]
theorem mem_dnoidalSpeedDomain_iff (L c : ℝ) :
    c ∈ dnoidalSpeedDomain L ↔ 1 < c ∧ c < dnoidalMaxSpeed L := by rfl

private theorem dnoidalWaveSpeed_zero (L : ℝ) : dnoidalWaveSpeed L 0 = dnoidalMaxSpeed L := by
  simp only [dnoidalWaveSpeed_apply, dnoidalMaxSpeed_apply, legendreK_zero]; congr 2; ring

private theorem dnoidalWaveSpeed_gt_one {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    1 < dnoidalWaveSpeed L k := by
  have hK := legendreK_pos hk2
  rw [dnoidalWaveSpeed_apply, Real.lt_sqrt (by positivity)]
  linarith [div_pos (sq_pos_of_pos hL)
    (by nlinarith [sq_pos_of_pos hK] : 0 < 4 * legendreK k ^ 2 * (2 - k ^ 2))]

private def dnoidalWaveSpeedDeriv (L k : ℝ) : ℝ :=
  -(L ^ 2 * dnoidalFactor k) /
    (4 * dnoidalWaveSpeed L k * k * (1 - k ^ 2) * legendreK k ^ 3 * (2 - k ^ 2) ^ 2)

private theorem hasDerivAt_dnoidalWaveSpeed (L : ℝ) {k : ℝ} (hk0 : k ≠ 0) (hk2 : k ^ 2 < 1) :
    HasDerivAt (dnoidalWaveSpeed L) (dnoidalWaveSpeedDeriv L k) k := by
  have hK := legendreK_pos hk2; have h1k : 1 - k ^ 2 ≠ 0 := by linarith
  have h2k : 0 < 2 - k ^ 2 := by linarith
  have harg := ((hasDerivAt_const k (L ^ 2)).fun_div
    ((((hasDerivAt_legendreK hk2).fun_pow 2).const_mul 4).fun_mul
      ((hasDerivAt_sq' k).const_sub 2)) (by positivity)).const_add 1
  have harg_pos : 0 < 1 + L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2)) := by positivity
  change HasDerivAt (fun t ↦ Real.sqrt (1 + L ^ 2 / (4 * legendreK t ^ 2 * (2 - t ^ 2)))) _ k
  convert harg.sqrt harg_pos.ne' using 1
  have hsq : Real.sqrt (1 + L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2))) ≠ 0 :=
    (Real.sqrt_pos.2 harg_pos).ne'
  dsimp only [dnoidalWaveSpeedDeriv, dnoidalWaveSpeed, dnoidalFactor]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hk0, h1k, h2k.ne', hK.ne', hsq]; ring

private theorem dnoidalWaveSpeedDeriv_neg {L k : ℝ} (hL : 0 < L)
    (hk : k ∈ Ioo (0 : ℝ) 1) : dnoidalWaveSpeedDeriv L k < 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hk0 := hk.1; have hfp := dnoidalFactor_pos hk; have hKp := legendreK_pos hk2
  have hcp := lt_trans zero_lt_one (dnoidalWaveSpeed_gt_one hL hk2)
  have h1k : 0 < 1 - k ^ 2 := by linarith
  have h2k : 0 < 2 - k ^ 2 := by linarith
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos (sq_pos_of_pos hL) hfp)) (by positivity)

private theorem continuousAt_legendreK_of_sq_lt_one {k : ℝ} (hk2 : k ^ 2 < 1) :
    ContinuousAt legendreK k :=
  continuousOn_legendreK.continuousAt
    ((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hk2)

private theorem continuousAt_dnoidalWaveSpeed {L k : ℝ} (hk2 : k ^ 2 < 1) :
    ContinuousAt (dnoidalWaveSpeed L) k := by
  have hK := legendreK_pos hk2; have h2k : 0 < 2 - k ^ 2 := by linarith
  refine ContinuousAt.sqrt (continuousAt_const.add (continuousAt_const.div
    ((continuousAt_const.mul ((continuousAt_legendreK_of_sq_lt_one hk2).pow 2)).mul
      (continuousAt_const.sub (continuousAt_id.pow 2))) (by positivity)))

private theorem continuousOn_dnoidalWaveSpeed (L : ℝ) :
    ContinuousOn (dnoidalWaveSpeed L) (Ico 0 1) :=
  fun _ hk ↦ (continuousAt_dnoidalWaveSpeed (by nlinarith [hk.1, hk.2])).continuousWithinAt

private theorem strictAntiOn_dnoidalWaveSpeed_Ico {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (dnoidalWaveSpeed L) (Ico 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (continuousOn_dnoidalWaveSpeed L)
    fun k hk ↦ ?_
  rw [interior_Ico] at hk
  rw [(hasDerivAt_dnoidalWaveSpeed L hk.1.ne' (by nlinarith [hk.1, hk.2])).deriv]
  exact dnoidalWaveSpeedDeriv_neg hL hk

private theorem dnoidalWaveSpeed_mem_speedDomain {L k : ℝ} (hL : 0 < L)
    (hk : k ∈ Ioo (0 : ℝ) 1) : dnoidalWaveSpeed L k ∈ dnoidalSpeedDomain L := by
  refine ⟨dnoidalWaveSpeed_gt_one hL (by nlinarith [hk.1, hk.2]), ?_⟩
  rw [← dnoidalWaveSpeed_zero L]
  exact strictAntiOn_dnoidalWaveSpeed_Ico hL ⟨le_rfl, zero_lt_one⟩ ⟨hk.1.le, hk.2⟩ hk.1

private theorem tendsto_dnoidalWaveSpeed_nhdsLT_one (L : ℝ) :
    Tendsto (dnoidalWaveSpeed L) (𝓝[<] 1) (𝓝 1) := by
  have h2_ev : ∀ᶠ k in 𝓝[<] (1 : ℝ), 1 ≤ 2 - k ^ 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun k hk ↦ by
      nlinarith [hk.1, hk.2]
  have hden_top : Tendsto (fun k : ℝ ↦ 4 * legendreK k ^ 2 * (2 - k ^ 2)) (𝓝[<] 1) atTop :=
    tendsto_atTop_mono' _ (h2_ev.mono fun k hk ↦ by
        dsimp only [Function.comp_apply]; nlinarith [sq_nonneg (legendreK k)])
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_legendreK_nhdsLT_one))
  have harg1 : Tendsto (fun k : ℝ ↦ 1 + L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2)))
      (𝓝[<] 1) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := L ^ 2)).div_atTop hden_top)
  have hlim : Tendsto (fun k ↦ Real.sqrt (1 + L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2))))
      (𝓝[<] 1) (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp harg1
  rw [Real.sqrt_one] at hlim
  exact hlim.congr fun k ↦ (dnoidalWaveSpeed_apply L k).symm

private theorem surjOn_dnoidalWaveSpeed (L : ℝ) :
    Set.SurjOn (dnoidalWaveSpeed L) (Ioo 0 1) (dnoidalSpeedDomain L) := by
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((tendsto_order.1 (tendsto_dnoidalWaveSpeed_nhdsLT_one L)).2 c hc.1))
  let b : ℝ := max (1 / 2) (1 - δ / 2)
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have hivt := intermediate_value_Ioo' hb0.le
    ((continuousOn_dnoidalWaveSpeed L).mono fun k hk ↦ ⟨hk.1, lt_of_le_of_lt hk.2 hb1⟩)
  rw [dnoidalWaveSpeed_zero] at hivt
  obtain ⟨k, hk_mem, hk_eq⟩ := hivt ⟨hδ (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)])
    hb1, hc.2⟩
  exact ⟨k, ⟨hk_mem.1, lt_trans hk_mem.2 hb1⟩, hk_eq⟩

/-- Unique elliptic modulus $k = k(L, c) \in (0, 1)$ solving $c_{\mathrm{dn}}(L, k) = c$ for
$c \in (1, c_{\max}(L))$. -/
def dnoidalModulusOfSpeed (L c : ℝ) : ℝ := by
  classical
  exact if h : ∃ k ∈ Set.Ioo (0 : ℝ) 1, dnoidalWaveSpeed L k = c then
    Classical.choose h else 1 / 2

private theorem dnoidalModulusOfSpeed_mem_Ioo (L c : ℝ) :
    dnoidalModulusOfSpeed L c ∈ Ioo (0 : ℝ) 1 := by
  classical
  dsimp only [dnoidalModulusOfSpeed]
  split_ifs with h <;> [exact (Classical.choose_spec h).1; exact ⟨by norm_num, by norm_num⟩]

/-- Specification of `dnoidalModulusOfSpeed`. -/
theorem dnoidalModulusOfSpeed_spec {L c : ℝ} (_hL : 0 < L) (hc : c ∈ dnoidalSpeedDomain L) :
    dnoidalModulusOfSpeed L c ∈ Set.Ioo 0 1 ∧
      dnoidalWaveSpeed L (dnoidalModulusOfSpeed L c) = c := by
  classical
  have hex := surjOn_dnoidalWaveSpeed L hc
  have hdef : dnoidalModulusOfSpeed L c = Classical.choose hex := by
    dsimp only [dnoidalModulusOfSpeed]; split_ifs with h <;> [rfl; exact absurd hex h]
  rw [hdef]; exact Classical.choose_spec hex

private theorem dnoidalModulusOfSpeed_waveSpeed {L k : ℝ} (hL : 0 < L)
    (hk : k ∈ Ioo (0 : ℝ) 1) : dnoidalModulusOfSpeed L (dnoidalWaveSpeed L k) = k :=
  have hspec := dnoidalModulusOfSpeed_spec hL (dnoidalWaveSpeed_mem_speedDomain hL hk)
  (strictAntiOn_dnoidalWaveSpeed_Ico hL).injOn ⟨hspec.1.1.le, hspec.1.2⟩ ⟨hk.1.le, hk.2⟩ hspec.2

private theorem strictAntiOn_dnoidalModulusOfSpeed {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (dnoidalModulusOfSpeed L) (dnoidalSpeedDomain L) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h1 := dnoidalModulusOfSpeed_spec hL hc₁; have h2 := dnoidalModulusOfSpeed_spec hL hc₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [← h1.2, ← h2.2, heq] at hlt; exact lt_irrefl _ hlt
  · have := strictAntiOn_dnoidalWaveSpeed_Ico hL ⟨h1.1.1.le, h1.1.2⟩ ⟨h2.1.1.le, h2.1.2⟩ hgt
    rw [h1.2, h2.2] at this; linarith

private theorem continuousOn_dnoidalModulusOfSpeed {L : ℝ} (hL : 0 < L) :
    ContinuousOn (dnoidalModulusOfSpeed L) (dnoidalSpeedDomain L) := by
  rw [Metric.continuousOn_iff]; intro c hc ε hε
  have ⟨⟨hk0, hk1⟩, hcs⟩ := dnoidalModulusOfSpeed_spec hL hc
  let k₀ := dnoidalModulusOfSpeed L c
  let k₁ := max (k₀ / 2) (k₀ - ε / 2); let k₂ := min ((k₀ + 1) / 2) (k₀ + ε / 2)
  have hk₁ : k₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith)⟩
  have hk₂ : k₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hanti := strictAntiOn_dnoidalWaveSpeed_Ico hL
  have hc₁ : dnoidalWaveSpeed L k₂ < c := hcs ▸ hanti ⟨hk0.le, hk1⟩ ⟨hk₂.1.le, hk₂.2⟩
    (lt_min (by linarith) (by linarith))
  have hc₂ : c < dnoidalWaveSpeed L k₁ := hcs ▸ hanti ⟨hk₁.1.le, hk₁.2⟩ ⟨hk0.le, hk1⟩
    (max_lt (by linarith) (by linarith))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_Ioo.mem_nhds ⟨hc₁, hc₂⟩)
  refine ⟨δ, hδ_pos, fun c' hc' hdist ↦ ?_⟩
  have hm := hball (by simpa [Metric.mem_ball] using hdist)
  have hmanti := strictAntiOn_dnoidalModulusOfSpeed hL
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (k₀ / 2) (k₀ - ε / 2),
      dnoidalModulusOfSpeed_waveSpeed hL hk₁ ▸
        hmanti hc' (dnoidalWaveSpeed_mem_speedDomain hL hk₁) hm.2],
    by linarith [min_le_right ((k₀ + 1) / 2) (k₀ + ε / 2),
      dnoidalModulusOfSpeed_waveSpeed hL hk₂ ▸
        hmanti (dnoidalWaveSpeed_mem_speedDomain hL hk₂) hc' hm.1]⟩

private theorem hasDerivAt_dnoidalModulusOfSpeed {L c : ℝ} (hL : 0 < L)
    (hc : c ∈ dnoidalSpeedDomain L) : HasDerivAt (dnoidalModulusOfSpeed L)
      (dnoidalWaveSpeedDeriv L (dnoidalModulusOfSpeed L c))⁻¹ c :=
  let hspec := dnoidalModulusOfSpeed_spec hL hc
  HasDerivAt.of_local_left_inverse
    ((continuousOn_dnoidalModulusOfSpeed hL).continuousAt (isOpen_Ioo.mem_nhds hc))
    (hasDerivAt_dnoidalWaveSpeed L hspec.1.1.ne' (by nlinarith [hspec.1.1, hspec.1.2]))
    (dnoidalWaveSpeedDeriv_neg hL hspec.1).ne
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun _ hy ↦
      (dnoidalModulusOfSpeed_spec hL hy).2)

/-- Positive superluminal dnoidal traveling wave profile (`\eqref{KF4}`):
$$h_{\mathrm{dn}, k}(x) = \sqrt{\frac{2}{2 - k^2}}\,\mathrm{dn}\!\left(\frac{2 K(k)}{L} x;
k\right).$$ -/
def dnoidalWaveFun (L k x : ℝ) : ℝ :=
  Real.sqrt (2 / (2 - k ^ 2)) * jacobiDn k ((2 * legendreK k / L) * x)

/-- Unfolding lemma for `dnoidalWaveFun`. -/
theorem dnoidalWaveFun_def (L k x : ℝ) : dnoidalWaveFun L k x =
    Real.sqrt (2 / (2 - k ^ 2)) * jacobiDn k ((2 * legendreK k / L) * x) := by rfl

/-- Strict positivity of `dnoidalWaveFun L k` for $k^2 < 1$. -/
theorem dnoidalWaveFun_pos {L k : ℝ} (hk2 : k ^ 2 < 1) (x : ℝ) : 0 < dnoidalWaveFun L k x :=
  mul_pos (Real.sqrt_pos.2 (div_pos two_pos (by linarith))) (jacobiDn_pos hk2 _)

/-- Periodicity of `dnoidalWaveFun L k` with period $L$ for $L > 0$ and $k^2 < 1$. -/
theorem dnoidalWaveFun_periodic {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    Function.Periodic (dnoidalWaveFun L k) L := fun x ↦ by
  simp only [dnoidalWaveFun]
  rw [show (2 * legendreK k / L) * (x + L) = (2 * legendreK k / L) * x + 2 * legendreK k by
    field_simp [hL.ne'], jacobiDn_periodic hk2]

private theorem contDiff_jacobiDn {k : ℝ} (hk2 : k ^ 2 < 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jacobiDn k) := by
  have hnat : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (jacobiSn k) ∧
      ContDiff ℝ (n : WithTop ℕ∞) (jacobiCn k) ∧ ContDiff ℝ (n : WithTop ℕ∞) (jacobiDn k) := by
    intro n; induction n with
    | zero =>
      simpa only [Nat.cast_zero, contDiff_zero] using
        ⟨continuous_jacobiSn k, continuous_jacobiCn k, continuous_jacobiDn k⟩
    | succ n ih =>
      simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨⟨fun u ↦ (hasDerivAt_jacobiSn hk2 u).differentiableAt, fun h ↦ by simp at h, ?_⟩,
        ⟨fun u ↦ (hasDerivAt_jacobiCn hk2 u).differentiableAt, fun h ↦ by simp at h, ?_⟩,
        ⟨fun u ↦ (hasDerivAt_jacobiDn hk2 u).differentiableAt, fun h ↦ by simp at h, ?_⟩⟩
      · rw [show deriv (jacobiSn k) = fun u ↦ jacobiCn k u * jacobiDn k u from
          funext fun u ↦ (hasDerivAt_jacobiSn hk2 u).deriv]; exact ih.2.1.mul ih.2.2
      · rw [show deriv (jacobiCn k) = fun u ↦ -jacobiSn k u * jacobiDn k u from
          funext fun u ↦ (hasDerivAt_jacobiCn hk2 u).deriv]; exact ih.1.neg.mul ih.2.2
      · rw [show deriv (jacobiDn k) = fun u ↦ -k ^ 2 * jacobiSn k u * jacobiCn k u from
          funext fun u ↦ (hasDerivAt_jacobiDn hk2 u).deriv]
        exact (contDiff_const.mul ih.1).mul ih.2.1
  rw [contDiff_infty]; exact fun n ↦ (hnat n).2.2

/-- Smoothness ($C^\infty$) of `dnoidalWaveFun L k` on $\mathbb{R}$ for $k^2 < 1$. -/
theorem contDiff_dnoidalWaveFun (L : ℝ) {k : ℝ} (hk2 : k ^ 2 < 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dnoidalWaveFun L k) :=
  contDiff_const.mul ((contDiff_jacobiDn hk2).comp (contDiff_const.mul contDiff_id))

private theorem hasDerivAt_deriv_jacobiDn {k : ℝ} (hk2 : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiDn k)) ((2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3) u := by
  rw [show deriv (jacobiDn k) = fun t ↦ -k ^ 2 * jacobiSn k t * jacobiCn k t from
    funext fun t ↦ (hasDerivAt_jacobiDn hk2 t).deriv]
  convert ((hasDerivAt_jacobiSn hk2 u).const_mul (-k ^ 2)).fun_mul
    (hasDerivAt_jacobiCn hk2 u) using 1
  have h1 := jacobiSn_sq_add_jacobiCn_sq k u; have h2 := jacobiDn_sq hk2.le u
  linear_combination (k ^ 2 * jacobiDn k u) * h1 + (-2 * jacobiDn k u) * h2

private theorem hasDerivAt_dnoidalWaveFun {L k : ℝ} (hk2 : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (dnoidalWaveFun L k)
      (Real.sqrt (2 / (2 - k ^ 2)) * (2 * legendreK k / L) *
        deriv (jacobiDn k) ((2 * legendreK k / L) * x)) x := by
  have hd := (((hasDerivAt_jacobiDn hk2 _).congr_deriv
    (hasDerivAt_jacobiDn hk2 _).deriv.symm).comp x
    (by simpa using (hasDerivAt_id x).const_mul (2 * legendreK k / L))).const_mul
    (Real.sqrt (2 / (2 - k ^ 2)))
  change HasDerivAt (fun t ↦ Real.sqrt (2 / (2 - k ^ 2)) *
    (jacobiDn k ∘ fun u ↦ (2 * legendreK k / L) * u) t) _ x
  convert hd using 1; ring

/-- Traveling-wave ODE `\eqref{KF4}`: for $L > 0$, $k \in (0, 1)$, and
$\tau = c_{\mathrm{dn}}(L, k)^2 - 1 > 0$, the dnoidal wave $h = h_{\mathrm{dn}, k}$ satisfies
$-\tau h''(x) + h(x) - h(x)^3 = 0$ for all $x \in \mathbb{R}$. -/
theorem dnoidalWave_solves_ode {L k : ℝ} (hL : 0 < L) (hk : k ∈ Set.Ioo 0 1) (x : ℝ) :
    -(dnoidalWaveSpeed L k ^ 2 - 1) * deriv (deriv (dnoidalWaveFun L k)) x +
      dnoidalWaveFun L k x - dnoidalWaveFun L k x ^ 3 = 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hK := legendreK_pos hk2; have h2k : 0 < 2 - k ^ 2 := by linarith
  let A : ℝ := Real.sqrt (2 / (2 - k ^ 2)); let b : ℝ := 2 * legendreK k / L
  have hA_sq : A ^ 2 = 2 / (2 - k ^ 2) := Real.sq_sqrt (by positivity)
  have hc_sq : dnoidalWaveSpeed L k ^ 2 - 1 = L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2)) := by
    rw [dnoidalWaveSpeed_apply, Real.sq_sqrt (by positivity)]; ring
  have hderiv1 : deriv (dnoidalWaveFun L k) =
      fun t ↦ A * b * (deriv (jacobiDn k) ∘ fun u ↦ b * u) t :=
    funext fun t ↦ (hasDerivAt_dnoidalWaveFun hk2 t).deriv
  rw [hderiv1, (((hasDerivAt_deriv_jacobiDn hk2 (b * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul b)).const_mul (A * b)).deriv, hc_sq]
  change -(L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2))) *
      (A * b * (((2 - k ^ 2) * jacobiDn k (b * x) - 2 * jacobiDn k (b * x) ^ 3) * b)) +
    A * jacobiDn k (b * x) - (A * jacobiDn k (b * x)) ^ 3 = 0
  rw [mul_pow, show A ^ 3 = A * A ^ 2 by ring, hA_sq]
  dsimp only [b]; field_simp [hL.ne', hK.ne', h2k.ne']; ring

private theorem integral_jacobiDn_sq {k : ℝ} (hk2 : k ^ 2 < 1) :
    ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ 2 = 2 * legendreEc k := by
  have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 2 * legendreK k)
    (f := jacobiAm k) (f' := jacobiDn k) (g := fun θ ↦ (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ))
    (fun u _ ↦ hasDerivAt_jacobiAm hk2 u) (continuous_jacobiDn k).continuousOn
    (continuous_legendreE_integrand k).continuousOn
  have hlhs : ∫ u in (0 : ℝ)..(2 * legendreK k),
      ((fun θ ↦ (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ)) ∘ jacobiAm k) u * jacobiDn k u =
      ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ 2 :=
    intervalIntegral.integral_congr fun u _ ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.sqrt_eq_rpow, ← jacobiSn_def, ← jacobiDn_def, sq]
  have ham2K : jacobiAm k (2 * legendreK k) = Real.pi := by
    simpa [jacobiAm_zero] using jacobiAm_add_two_mul_legendreK hk2 0
  rw [hlhs, jacobiAm_zero, ham2K] at hcomp; rw [hcomp, ← legendreE_def]
  simpa using legendreE_int_mul_pi k 1

private theorem integral_jacobiDn_pow_four {k : ℝ} (hk2 : k ^ 2 < 1) :
    3 * ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ 4 =
      4 * (2 - k ^ 2) * legendreEc k - 2 * (1 - k ^ 2) * legendreK k := by
  let P : ℝ → ℝ := fun u ↦ k ^ 2 * jacobiSn k u * jacobiCn k u * jacobiDn k u
  have hP0 : P 0 = 0 := by simp [P, jacobiSn_zero]
  have hP2K : P (2 * legendreK k) = 0 := by
    have hsn := jacobiSn_antiperiodic hk2 0; rw [zero_add, jacobiSn_zero, neg_zero] at hsn
    simp [P, hsn]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) (2 * legendreK k), HasDerivAt P
      (3 * jacobiDn k u ^ 4 - 2 * (2 - k ^ 2) * jacobiDn k u ^ 2 + (1 - k ^ 2)) u :=
    fun u _ ↦ by
      convert (((hasDerivAt_jacobiSn hk2 u).const_mul (k ^ 2)).fun_mul
        (hasDerivAt_jacobiCn hk2 u)).fun_mul (hasDerivAt_jacobiDn hk2 u) using 1
      have hcn : jacobiCn k u ^ 2 = 1 - jacobiSn k u ^ 2 := by
        linarith [jacobiSn_sq_add_jacobiCn_sq k u]
      have hdn := jacobiDn_sq hk2.le u
      rw [show (k ^ 2 * (jacobiCn k u * jacobiDn k u) * jacobiCn k u +
            k ^ 2 * jacobiSn k u * (-jacobiSn k u * jacobiDn k u)) * jacobiDn k u +
          k ^ 2 * jacobiSn k u * jacobiCn k u * (-k ^ 2 * jacobiSn k u * jacobiCn k u) =
        k ^ 2 * jacobiCn k u ^ 2 * jacobiDn k u ^ 2 -
          k ^ 2 * jacobiSn k u ^ 2 * jacobiDn k u ^ 2 -
          k ^ 4 * jacobiSn k u ^ 2 * jacobiCn k u ^ 2 by ring,
        show jacobiDn k u ^ 4 = (jacobiDn k u ^ 2) ^ 2 by ring, hcn, hdn]; ring
  have hi4 : IntervalIntegrable (fun u ↦ jacobiDn k u ^ 4) volume 0 (2 * legendreK k) :=
    ((continuous_jacobiDn k).pow 4).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u ↦ jacobiDn k u ^ 2) volume 0 (2 * legendreK k) :=
    ((continuous_jacobiDn k).pow 2).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hi4.const_mul 3).sub (hi2.const_mul (2 * (2 - k ^ 2)))).add intervalIntegrable_const)
  rw [hP2K, hP0, sub_zero,
    intervalIntegral.integral_add ((hi4.const_mul 3).sub (hi2.const_mul (2 * (2 - k ^ 2))))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (hi4.const_mul 3) (hi2.const_mul (2 * (2 - k ^ 2))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_jacobiDn_sq hk2] at hftc
  linarith

private theorem integral_deriv_jacobiDn_sq {k : ℝ} (hk2 : k ^ 2 < 1) :
    3 * ∫ u in (0 : ℝ)..(2 * legendreK k), deriv (jacobiDn k) u ^ 2 = 2 * dnoidalFactor k := by
  have hd_eq : ∀ u, deriv (jacobiDn k) u = -k ^ 2 * jacobiSn k u * jacobiCn k u := fun u ↦
    (hasDerivAt_jacobiDn hk2 u).deriv
  have hd0 : deriv (jacobiDn k) 0 = 0 := by rw [hd_eq, jacobiSn_zero]; ring
  have hd2K : deriv (jacobiDn k) (2 * legendreK k) = 0 := by
    rw [hd_eq, show jacobiSn k (2 * legendreK k) = 0 by
      simpa [jacobiSn_zero] using jacobiSn_antiperiodic hk2 0]; ring
  have hcont_dn' : Continuous (deriv (jacobiDn k)) := by
    rw [show deriv (jacobiDn k) = fun u ↦ -k ^ 2 * jacobiSn k u * jacobiCn k u from funext hd_eq]
    exact (continuous_const.mul (continuous_jacobiSn k)).mul (continuous_jacobiCn k)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * legendreK k)
    (fun u _ ↦ (hasDerivAt_jacobiDn hk2 u).congr_deriv (hd_eq u).symm)
    (fun u _ ↦ hasDerivAt_deriv_jacobiDn hk2 u) (hcont_dn'.intervalIntegrable _ _)
    (((continuous_const.mul (continuous_jacobiDn k)).sub
      (continuous_const.mul ((continuous_jacobiDn k).pow 3))).intervalIntegrable _ _)
  rw [hd2K, hd0, mul_zero, mul_zero, sub_zero] at hibp
  have hi2 : IntervalIntegrable (fun u ↦ (2 - k ^ 2) * jacobiDn k u ^ 2)
      volume 0 (2 * legendreK k) :=
    (continuous_const.mul ((continuous_jacobiDn k).pow 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun u ↦ 2 * jacobiDn k u ^ 4) volume 0 (2 * legendreK k) :=
    (continuous_const.mul ((continuous_jacobiDn k).pow 4)).intervalIntegrable _ _
  have hlhs : ∫ u in (0 : ℝ)..(2 * legendreK k),
      jacobiDn k u * ((2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3) =
      (2 - k ^ 2) * (∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ 2) -
        2 * ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ 4 := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ (2 - k ^ 2) * jacobiDn k u ^ 2 -
          2 * jacobiDn k u ^ 4) fun u _ ↦ by ring,
      intervalIntegral.integral_sub hi2 hi4, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hlhs, show (∫ u in (0 : ℝ)..(2 * legendreK k),
        deriv (jacobiDn k) u * deriv (jacobiDn k) u) =
      ∫ u in (0 : ℝ)..(2 * legendreK k), deriv (jacobiDn k) u ^ 2 from
    intervalIntegral.integral_congr fun u _ ↦ (sq _).symm] at hibp
  have h2 := integral_jacobiDn_sq hk2; have h4 := integral_jacobiDn_pow_four hk2
  dsimp only [dnoidalFactor]; linear_combination 3 * hibp + 2 * h4 - 3 * (2 - k ^ 2) * h2

/-- Spatial gradient $L^2$ norm squared $\int_0^L (h_{\mathrm{dn}, k}'(x))^2\,dx$ of the
dnoidal traveling wave:
$$M_{\mathrm{dn}}(L, k) = \frac{8 K(k)}{3 L (2 - k^2)}
\bigl((2 - k^2) E(k) - 2(1 - k^2) K(k)\bigr).$$ -/
def dnoidalGradNormSq (L k : ℝ) : ℝ :=
  (8 * legendreK k / (3 * L * (2 - k ^ 2))) *
    ((2 - k ^ 2) * legendreEc k - 2 * (1 - k ^ 2) * legendreK k)

/-- Unfolding lemma for `dnoidalGradNormSq`. -/
@[simp]
theorem dnoidalGradNormSq_apply (L k : ℝ) : dnoidalGradNormSq L k =
    (8 * legendreK k / (3 * L * (2 - k ^ 2))) *
      ((2 - k ^ 2) * legendreEc k - 2 * (1 - k ^ 2) * legendreK k) := by rfl

private theorem integral_dnoidal_scale {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..L, g ((2 * legendreK k / L) * x) =
      (L / (2 * legendreK k)) * ∫ u in (0 : ℝ)..(2 * legendreK k), g u := by
  have hK := legendreK_pos hk2
  have hbL : (2 * legendreK k / L) * L = 2 * legendreK k := by field_simp [hL.ne']
  have hcomp := intervalIntegral.integral_comp_mul_left g
    (div_pos (mul_pos two_pos hK) hL).ne' (a := 0) (b := L)
  rwa [mul_zero, hbL, smul_eq_mul, inv_div] at hcomp

private theorem integral_deriv_dnoidalWaveFun_sq {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    ∫ x in (0 : ℝ)..L, deriv (dnoidalWaveFun L k) x ^ 2 = dnoidalGradNormSq L k := by
  have hK := legendreK_pos hk2; have h2k : 0 < 2 - k ^ 2 := by linarith
  rw [show (∫ x in (0 : ℝ)..L, deriv (dnoidalWaveFun L k) x ^ 2) =
      (2 / (2 - k ^ 2)) * (2 * legendreK k / L) ^ 2 *
        ∫ x in (0 : ℝ)..L, deriv (jacobiDn k) ((2 * legendreK k / L) * x) ^ 2 by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [(hasDerivAt_dnoidalWaveFun hk2 x).deriv, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity)],
    integral_dnoidal_scale hL hk2 (fun u ↦ deriv (jacobiDn k) u ^ 2),
    show (2 / (2 - k ^ 2)) * (2 * legendreK k / L) ^ 2 * ((L / (2 * legendreK k)) *
        ∫ u in (0 : ℝ)..(2 * legendreK k), deriv (jacobiDn k) u ^ 2) =
      (4 * legendreK k / (3 * L * (2 - k ^ 2))) *
        (3 * ∫ u in (0 : ℝ)..(2 * legendreK k), deriv (jacobiDn k) u ^ 2) by
      field_simp [hL.ne', hK.ne', h2k.ne']; ring, integral_deriv_jacobiDn_sq hk2]
  dsimp only [dnoidalGradNormSq, dnoidalFactor]; ring

private theorem integral_dnoidalWaveFun_pow {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) (m : ℕ) :
    ∫ x in (0 : ℝ)..L, dnoidalWaveFun L k x ^ (2 * m) = (2 / (2 - k ^ 2)) ^ m *
      ((L / (2 * legendreK k)) * ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ (2 * m)) := by
  rw [← integral_dnoidal_scale hL hk2 (fun u ↦ jacobiDn k u ^ (2 * m)),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    dsimp only [dnoidalWaveFun]
    rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt (div_nonneg zero_le_two (by linarith))]

private theorem integral_dnoidalWaveFun_sq {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    ∫ x in (0 : ℝ)..L, dnoidalWaveFun L k x ^ 2 =
      2 * L * legendreEc k / (legendreK k * (2 - k ^ 2)) := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, integral_dnoidalWaveFun_pow hL hk2 1,
    integral_jacobiDn_sq hk2]
  field_simp [hL.ne', (legendreK_pos hk2).ne', (by linarith : 2 - k ^ 2 ≠ 0)]

private theorem integral_dnoidalWaveFun_pow_four {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    ∫ x in (0 : ℝ)..L, dnoidalWaveFun L k x ^ 4 =
      4 * L * (2 * (2 - k ^ 2) * legendreEc k - (1 - k ^ 2) * legendreK k) /
        (3 * legendreK k * (2 - k ^ 2) ^ 2) := by
  have hK := legendreK_pos hk2; have h2k : 0 < 2 - k ^ 2 := by linarith
  rw [show (4 : ℕ) = 2 * 2 from rfl, integral_dnoidalWaveFun_pow hL hk2 2,
    show (2 / (2 - k ^ 2)) ^ 2 * ((L / (2 * legendreK k)) *
        ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ (2 * 2)) =
      (2 / (2 - k ^ 2)) ^ 2 * (L / (6 * legendreK k)) *
        (3 * ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiDn k u ^ 4) by
      field_simp [hL.ne', hK.ne', h2k.ne']; ring, integral_jacobiDn_pow_four hk2]
  field_simp [hL.ne', hK.ne', h2k.ne']; ring

private theorem integral_smoothPeriodicToHPer_comp {L : ℝ} [hL : Fact (0 < L)]
    {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf_per : Function.Periodic f L) (m : ℕ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ z : UnitAddTorus (Fin 1),
        φ ((smoothPeriodicToHPer L f hf_diff hf_per m).val z) ∂(periodicBoxMeasure 1 L) =
      ∫ x in (0 : ℝ)..L, φ (f x) := by
  have hae : (fun z : UnitAddTorus (Fin 1) ↦
      φ ((smoothPeriodicToHPer L f hf_diff hf_per m).val z))
      =ᵐ[periodicBoxMeasure 1 L] periodicLiftTorus L (fun x ↦ φ (f x)) := by
    filter_upwards [smoothPeriodicToHPer_val_ae_eq f hf_diff hf_per m] with z hz
    rw [hz]; obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
    rw [hz_eq, periodicLiftTorus_apply hL.out hf_per,
      periodicLiftTorus_apply hL.out (fun x ↦ by rw [hf_per x])]
  exact (integral_congr_ae hae).trans
    (integral_periodicLiftTorus_eq hL.out (hφ.comp hf_diff.continuous))

private theorem norm_toL2_smoothPeriodicToHPer_sq {L : ℝ} [Fact (0 < L)]
    {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf_per : Function.Periodic f L) (m : ℕ) :
    ‖PeriodicSobolev.toL2 (smoothPeriodicToHPer L f hf_diff hf_per m)‖ ^ 2 =
      ∫ x in (0 : ℝ)..L, f x ^ 2 := by
  rw [PeriodicSobolev.toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
  exact integral_smoothPeriodicToHPer_comp hf_diff hf_per m (fun y ↦ y ^ 2) (continuous_pow 2)

private theorem l4Integral_smoothPeriodicToHPer {L : ℝ} [Fact (0 < L)]
    {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf_per : Function.Periodic f L) :
    l4Integral L (smoothPeriodicToHPer L f hf_diff hf_per 1) = ∫ x in (0 : ℝ)..L, f x ^ 4 := by
  rw [l4Integral_def]
  exact integral_smoothPeriodicToHPer_comp hf_diff hf_per 1 (fun y ↦ y ^ 4) (continuous_pow 4)

/-- Exact momentum formula for the dnoidal wave $(h_{\mathrm{dn}, k}, c \partial_x h_{\mathrm{dn},
k})$ in $H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L])$:
$$\mathcal{F}(h_{\mathrm{dn}, k}, c h_{\mathrm{dn}, k}') = c\, M_{\mathrm{dn}}(L, k).$$ -/
theorem momentumFunctional_dnoidalWave {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1)
    (c : ℝ) :
    let hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
    let h₁ : HPer L 1 := smoothPeriodicToHPer L (dnoidalWaveFun L k)
      (contDiff_dnoidalWaveFun L hk2) (dnoidalWaveFun_periodic hL.out hk2) 1
    momentumFunctional L (h₁, c • dxCLM L 0 h₁) = c * dnoidalGradNormSq L k := by
  intro hk2 h₁
  rw [momentumFunctional_def, l2Inner_def, map_smul, inner_smul_right, real_inner_self_eq_norm_sq]
  dsimp only [h₁]
  rw [dxCLM_smoothPeriodicToHPer, norm_toL2_smoothPeriodicToHPer_sq,
    integral_deriv_dnoidalWaveFun_sq hL.out hk2]

/-- Exact action formula $d = \mathcal{E} - c\mathcal{F}$ for the superluminal dnoidal branch
$c = c_{\mathrm{dn}}(L, k)$:
$$\mathcal{G}_c(h_{\mathrm{dn}, k}, c h_{\mathrm{dn}, k}') =
\frac{L}{3}\left(\frac{1 - k^2}{(2 - k^2)^2} - \frac{2 E(k)}{K(k)(2 - k^2)}\right).$$ -/
theorem actionFunctional_dnoidalWave {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1) :
    let hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
    let h₁ : HPer L 1 := smoothPeriodicToHPer L (dnoidalWaveFun L k)
      (contDiff_dnoidalWaveFun L hk2) (dnoidalWaveFun_periodic hL.out hk2) 1
    let c : ℝ := dnoidalWaveSpeed L k
    actionFunctional L c (h₁, c • dxCLM L 0 h₁) =
      (L / 3) * ((1 - k ^ 2) / (2 - k ^ 2) ^ 2 -
        2 * legendreEc k / (legendreK k * (2 - k ^ 2))) := by
  intro hk2 h₁ c
  have hK := legendreK_pos hk2; have h2k : 0 < 2 - k ^ 2 := by linarith
  have hdx : ‖PeriodicSobolev.toL2 (dxCLM L 0 h₁)‖ ^ 2 = dnoidalGradNormSq L k := by
    dsimp only [h₁]; rw [dxCLM_smoothPeriodicToHPer, norm_toL2_smoothPeriodicToHPer_sq,
      integral_deriv_dnoidalWaveFun_sq hL.out hk2]
  have hnorm_q :
      ‖PeriodicSobolev.toL2 (c • dxCLM L 0 h₁)‖ ^ 2 = c ^ 2 * dnoidalGradNormSq L k := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hdx]
  have hnorm_p : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) h₁)‖ ^ 2 =
      2 * L * legendreEc k / (legendreK k * (2 - k ^ 2)) := by
    rw [PeriodicSobolev.toL2_toLower]
    exact (norm_toL2_smoothPeriodicToHPer_sq _ _ 1).trans (integral_dnoidalWaveFun_sq hL.out hk2)
  have hl4 : l4Integral L h₁ = 4 * L * (2 * (2 - k ^ 2) * legendreEc k -
      (1 - k ^ 2) * legendreK k) / (3 * legendreK k * (2 - k ^ 2) ^ 2) :=
    (l4Integral_smoothPeriodicToHPer _ _).trans (integral_dnoidalWaveFun_pow_four hL.out hk2)
  have hc_sq : c ^ 2 = 1 + L ^ 2 / (4 * legendreK k ^ 2 * (2 - k ^ 2)) := by
    dsimp only [c]; rw [dnoidalWaveSpeed_apply, Real.sq_sqrt (by positivity)]
  rw [actionFunctional_def, energyFunctional_def, momentumFunctional_dnoidalWave hk c, hdx,
    hnorm_q, hnorm_p, hl4,
    show c * (c * dnoidalGradNormSq L k) = c ^ 2 * dnoidalGradNormSq L k by ring,
    hc_sq, dnoidalGradNormSq_apply]
  field_simp [hL.out.ne', hK.ne', h2k.ne']; ring

/-- Dnoidal wave in $H^1_{\mathrm{per}}([0, L])$ parametrized by superluminal wave speed $c$. -/
def dnoidalWaveHPer1 (L : ℝ) [hL : Fact (0 < L)] (c : ℝ) : HPer L 1 :=
  let k := dnoidalModulusOfSpeed L c
  have hk := dnoidalModulusOfSpeed_mem_Ioo L c
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  smoothPeriodicToHPer L (dnoidalWaveFun L k) (contDiff_dnoidalWaveFun L hk2)
    (dnoidalWaveFun_periodic hL.out hk2) 1

/-- Dnoidal traveling-wave phase-space curve $c \mapsto (h_c, c h_c') \in
H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L])$. -/
def dnoidalWavePhase (L : ℝ) [Fact (0 < L)] (c : ℝ) : HPer L 1 × L2Per L :=
  (dnoidalWaveHPer1 L c, c • dxCLM L 0 (dnoidalWaveHPer1 L c))

/-- Momentum $c \mapsto \mathcal{F}(h_c, c h_c')$ along the dnoidal branch. -/
def dnoidalMomentum (L : ℝ) [Fact (0 < L)] (c : ℝ) : ℝ :=
  momentumFunctional L (dnoidalWavePhase L c)

/-- Scalar action $d(c) = \mathcal{G}_c(h_c, c h_c')$ along the dnoidal branch. -/
def dnoidalAction (L : ℝ) [Fact (0 < L)] (c : ℝ) : ℝ :=
  actionFunctional L c (dnoidalWavePhase L c)

private theorem dnoidalMomentum_eq (L c : ℝ) [Fact (0 < L)] :
    dnoidalMomentum L c = c * dnoidalGradNormSq L (dnoidalModulusOfSpeed L c) :=
  momentumFunctional_dnoidalWave (dnoidalModulusOfSpeed_mem_Ioo L c) c

private def dnoidalActionOfMod (L k : ℝ) : ℝ := (L / 3) *
  ((1 - k ^ 2) / (2 - k ^ 2) ^ 2 - 2 * legendreEc k / (legendreK k * (2 - k ^ 2)))

private theorem dnoidalAction_eq {L c : ℝ} [hL : Fact (0 < L)] (hc : c ∈ dnoidalSpeedDomain L) :
    dnoidalAction L c = dnoidalActionOfMod L (dnoidalModulusOfSpeed L c) := by
  have ⟨hk, hcs⟩ := dnoidalModulusOfSpeed_spec hL.out hc
  dsimp only [dnoidalAction, dnoidalWavePhase, dnoidalWaveHPer1, dnoidalActionOfMod]
  have hfn : ∀ (k : ℝ) (hk' : k ∈ Ioo (0 : ℝ) 1) (c' : ℝ), c' = dnoidalWaveSpeed L k →
      let hk2 : k ^ 2 < 1 := by nlinarith [hk'.1, hk'.2]
      let h₁ := smoothPeriodicToHPer L (dnoidalWaveFun L k)
        (contDiff_dnoidalWaveFun L hk2) (dnoidalWaveFun_periodic hL.out hk2) 1
      actionFunctional L c' (h₁, c' • dxCLM L 0 h₁) = dnoidalActionOfMod L k := by
    rintro k' hk' c' rfl; exact actionFunctional_dnoidalWave (L := L) hk'
  exact hfn _ hk c hcs.symm

private theorem hasDerivAt_dnoidalActionOfMod {L k : ℝ} (hL : 0 < L) (hk0 : k ≠ 0)
    (hk2 : k ^ 2 < 1) :
    HasDerivAt (dnoidalActionOfMod L)
      (-(dnoidalWaveSpeed L k * dnoidalGradNormSq L k) * dnoidalWaveSpeedDeriv L k) k := by
  have hK := legendreK_pos hk2; have h2k : 2 - k ^ 2 ≠ 0 := by linarith
  have hsub2 := (hasDerivAt_sq' k).const_sub 2
  have ht1 := ((hasDerivAt_sq' k).const_sub 1).fun_div (hsub2.fun_pow 2) (pow_ne_zero 2 h2k)
  have ht2 := ((hasDerivAt_legendreEc hk2).const_mul 2).fun_div
    ((hasDerivAt_legendreK hk2).fun_mul hsub2) (mul_ne_zero hK.ne' h2k)
  change HasDerivAt (fun t ↦ (L / 3) * ((1 - t ^ 2) / (2 - t ^ 2) ^ 2 -
    2 * legendreEc t / (legendreK t * (2 - t ^ 2)))) _ k
  convert (ht1.fun_sub ht2).const_mul (L / 3) using 1
  have hc_pos := lt_trans zero_lt_one (dnoidalWaveSpeed_gt_one hL hk2)
  dsimp only [dnoidalGradNormSq, dnoidalWaveSpeedDeriv, dnoidalFactor]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hL.ne', hk0, (by linarith : 1 - k ^ 2 ≠ 0), h2k, hK.ne', hc_pos.ne']; ring

/-- First-derivative identity $d'(c) = -\mathcal{F}(h_c, c h_c')$ on $(1, c_{\max}(L))$. -/
theorem hasDerivAt_dnoidalAction {L c : ℝ} [hL : Fact (0 < L)] (hc : c ∈ dnoidalSpeedDomain L) :
    HasDerivAt (dnoidalAction L) (-dnoidalMomentum L c) c := by
  have hspec := dnoidalModulusOfSpeed_spec hL.out hc
  have hcomp := (hasDerivAt_dnoidalActionOfMod hL.out hspec.1.1.ne'
    (by nlinarith [hspec.1.1, hspec.1.2])).comp c (hasDerivAt_dnoidalModulusOfSpeed hL.out hc)
  refine (hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc)
    fun _ hy ↦ dnoidalAction_eq hy)).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ (dnoidalWaveSpeedDeriv_neg hL.out hspec.1).ne, mul_one,
    dnoidalMomentum_eq, hspec.2]

private theorem differentiableAt_deriv_dnoidalAction {L c : ℝ} [hL : Fact (0 < L)]
    (hc : c ∈ dnoidalSpeedDomain L) : DifferentiableAt ℝ (deriv (dnoidalAction L)) c := by
  have hL0 : 0 < L := hL.out; have hspec := dnoidalModulusOfSpeed_spec hL0 hc
  set k : ℝ := dnoidalModulusOfSpeed L c
  have hk2 : k ^ 2 < 1 := by nlinarith [hspec.1.1, hspec.1.2]
  have hK := legendreK_pos hk2; have h2k : 0 < 2 - k ^ 2 := by linarith
  have hK_d := (hasDerivAt_legendreK hk2).differentiableAt
  have hsq_d := (hasDerivAt_sq' k).differentiableAt
  have hgrad_d : DifferentiableAt ℝ (dnoidalGradNormSq L) k := by
    rw [show dnoidalGradNormSq L = fun t ↦ (8 * legendreK t / (3 * L * (2 - t ^ 2))) *
        ((2 - t ^ 2) * legendreEc t - 2 * (1 - t ^ 2) * legendreK t) from
      funext (dnoidalGradNormSq_apply L)]
    exact (((hK_d.const_mul 8).div (((differentiableAt_const (2 : ℝ)).sub hsq_d).const_mul
        (3 * L)) (by change 3 * L * (2 - k ^ 2) ≠ 0; positivity)).mul
      ((((differentiableAt_const (2 : ℝ)).sub hsq_d).mul
          (hasDerivAt_legendreEc hk2).differentiableAt).sub
        ((((differentiableAt_const (1 : ℝ)).sub hsq_d).const_mul 2).mul hK_d)))
  have hcomp_d : DifferentiableAt ℝ (fun y ↦ -(dnoidalWaveSpeed L (dnoidalModulusOfSpeed L y) *
      dnoidalGradNormSq L (dnoidalModulusOfSpeed L y))) c :=
    (((hasDerivAt_dnoidalWaveSpeed L hspec.1.1.ne' hk2).differentiableAt.mul hgrad_d).comp c
      (hasDerivAt_dnoidalModulusOfSpeed hL0 hc).differentiableAt).neg
  refine hcomp_d.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun y hy ↦ ?_)
  dsimp only; rw [(hasDerivAt_dnoidalAction hy).deriv, dnoidalMomentum_eq,
    (dnoidalModulusOfSpeed_spec hL0 hy).2]

/-- **Counterexample to the second claim of Remark 4.3 (`\label{KF4}`, lines 868–872)**: for
every period $L > 0$, along the smooth superluminal dnoidal branch on $(1, c_{\max}(L))$:
1. $d'(c) = -\mathcal{F}(h_c, c h_c')$ for every $c \in (1, c_{\max}(L))$;
2. there exist moduli $k_1 \in (0, 1/2)$ and $k_2 = 1/2$ with
   $1 < c_2 := c_{\mathrm{dn}}(L, 1/2) < c_1 := c_{\mathrm{dn}}(L, k_1) < c_{\max}(L)$ such that
   $d'(c_2) < d'(c_1)$;
3. consequently, there exists $c_* \in (c_2, c_1) \subset (1, \infty)$ at which $d''(c_*) > 0$,
   refuting the claim that $d''(c) < 0$ for all dnoidal waves with $|c| > 1$. -/
theorem dnoidal_momentum_slope_counterexample (L : ℝ) [hL : Fact (0 < L)] :
    (∀ c ∈ dnoidalSpeedDomain L, 1 < c ∧
      HasDerivAt (dnoidalAction L) (-dnoidalMomentum L c) c) ∧
    ∃ k₁ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      let c₁ := dnoidalWaveSpeed L k₁
      let c₂ := dnoidalWaveSpeed L (1 / 2)
      1 < c₂ ∧ c₂ < c₁ ∧ Set.Icc c₂ c₁ ⊆ dnoidalSpeedDomain L ∧
        deriv (dnoidalAction L) c₂ < deriv (dnoidalAction L) c₁ ∧
        ∃ cstar ∈ Set.Ioo c₂ c₁, 0 < deriv (deriv (dnoidalAction L)) cstar := by
  have hL0 : 0 < L := hL.out
  refine ⟨fun c hc ↦ ⟨hc.1, hasDerivAt_dnoidalAction hc⟩, ?_⟩
  have hk2_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hK2 := legendreK_pos (by norm_num : (1 / 2 : ℝ) ^ 2 < 1)
  have hf2 := dnoidalFactor_pos hk2_mem; have h2_half : (0 : ℝ) < 2 - (1 / 2) ^ 2 := by norm_num
  have hgrad2 : 0 < dnoidalGradNormSq L (1 / 2) := by
    change 0 < (8 * legendreK (1 / 2) / (3 * L * (2 - (1 / 2) ^ 2))) * dnoidalFactor (1 / 2)
    positivity
  let c₂ : ℝ := dnoidalWaveSpeed L (1 / 2)
  have hc₂_dom : c₂ ∈ dnoidalSpeedDomain L := dnoidalWaveSpeed_mem_speedDomain hL0 hk2_mem
  have hcont_prod : ContinuousAt (fun k ↦ dnoidalWaveSpeed L k * dnoidalGradNormSq L k) 0 := by
    have hK0 := continuousAt_legendreK_of_sq_lt_one (by norm_num : (0 : ℝ) ^ 2 < 1)
    have hgrad0 : ContinuousAt (dnoidalGradNormSq L) 0 := by
      rw [show dnoidalGradNormSq L = fun t ↦ (8 * legendreK t / (3 * L * (2 - t ^ 2))) *
          ((2 - t ^ 2) * legendreEc t - 2 * (1 - t ^ 2) * legendreK t) from
        funext (dnoidalGradNormSq_apply L)]
      exact ((hK0.const_mul 8).div ((continuousAt_const.sub (continuousAt_id.pow 2)).const_mul
          (3 * L)) (by change 3 * L * (2 - (0 : ℝ) ^ 2) ≠ 0; nlinarith)).mul
        (((continuousAt_const.sub (continuousAt_id.pow 2)).mul
          continuous_legendreEc.continuousAt).sub
          (((continuousAt_const.sub (continuousAt_id.pow 2)).const_mul 2).mul hK0))
    exact (continuousAt_dnoidalWaveSpeed (by norm_num)).mul hgrad0
  have hlim0 : Tendsto (fun k ↦ dnoidalWaveSpeed L k * dnoidalGradNormSq L k) (𝓝 0) (𝓝 0) := by
    convert hcont_prod.tendsto
    simp only [dnoidalGradNormSq_apply, legendreK_zero, legendreEc_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]; ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hlim0
    (c₂ * dnoidalGradNormSq L (1 / 2)) (mul_pos (by linarith [hc₂_dom.1]) hgrad2))
  let k₁ : ℝ := min (1 / 4) (δ / 2)
  have hk₁_pos : 0 < k₁ := lt_min (by norm_num) (half_pos hδ_pos)
  have hk₁_lt_half : k₁ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hk₁_mem : k₁ ∈ Ioo (0 : ℝ) 1 := ⟨hk₁_pos, by linarith⟩
  have hprod_lt : dnoidalWaveSpeed L k₁ * dnoidalGradNormSq L k₁ <
      c₂ * dnoidalGradNormSq L (1 / 2) := by
    have h := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk₁_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    rw [Real.dist_eq, sub_zero] at h; exact lt_of_le_of_lt (le_abs_self _) h
  let c₁ : ℝ := dnoidalWaveSpeed L k₁
  have hc₁_dom : c₁ ∈ dnoidalSpeedDomain L := dnoidalWaveSpeed_mem_speedDomain hL0 hk₁_mem
  have hc₂_lt_c₁ : c₂ < c₁ := strictAntiOn_dnoidalWaveSpeed_Ico hL0
    ⟨hk₁_pos.le, hk₁_mem.2⟩ ⟨by norm_num, by norm_num⟩ hk₁_lt_half
  have hIcc_sub : Set.Icc c₂ c₁ ⊆ dnoidalSpeedDomain L := fun c hc ↦
    ⟨lt_of_lt_of_le hc₂_dom.1 hc.1, lt_of_le_of_lt hc.2 hc₁_dom.2⟩
  have hderiv_at {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) : deriv (dnoidalAction L)
      (dnoidalWaveSpeed L k) = -(dnoidalWaveSpeed L k * dnoidalGradNormSq L k) := by
    rw [(hasDerivAt_dnoidalAction (dnoidalWaveSpeed_mem_speedDomain hL0 hk)).deriv,
      dnoidalMomentum_eq, dnoidalModulusOfSpeed_waveSpeed hL0 hk]
  have hslope_lt : deriv (dnoidalAction L) c₂ < deriv (dnoidalAction L) c₁ := by
    rw [hderiv_at hk₁_mem, hderiv_at hk2_mem]; exact neg_lt_neg hprod_lt
  obtain ⟨cstar, hcstar_mem, hcstar_eq⟩ := exists_hasDerivAt_eq_slope (deriv (dnoidalAction L))
    (deriv (deriv (dnoidalAction L))) hc₂_lt_c₁
    (fun c hc ↦ (differentiableAt_deriv_dnoidalAction
      (hIcc_sub hc)).continuousAt.continuousWithinAt)
    (fun c hc ↦ (differentiableAt_deriv_dnoidalAction (hIcc_sub ⟨hc.1.le, hc.2.le⟩)).hasDerivAt)
  exact ⟨k₁, ⟨hk₁_pos, hk₁_lt_half⟩, hc₂_dom.1, hc₂_lt_c₁, hIcc_sub, hslope_lt, cstar,
    hcstar_mem, hcstar_eq ▸ div_pos (sub_pos.2 hslope_lt) (sub_pos.2 hc₂_lt_c₁)⟩

end DnoidalCounterexample

end Papers.arxiv_2506_05547
