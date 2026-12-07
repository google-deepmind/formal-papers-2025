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

public import Papers.arxiv_2506_05547.PeriodicWaves

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Smooth Curve of Snoidal Waves, Odd Coercivity, and Kinks for `arXiv:2506.05547`

This module formalizes Proposition 3.1 (`\label{prop.WS}`, lines 582–620) on the smooth curve of
periodic snoidal waves parametrized by wave speed $c$, Remark 1.4 (`\label{gwpstab}`,
`\eqref{positiveL123}`, lines 276–282) on strict coercivity of the stationary linearized operator
$\mathcal{L}$ on odd periodic Sobolev spaces, and Remark 3.2 (`\eqref{kink1}`, lines 623–629) on
the solitary kink and anti-kink waves in `klein-gordon-cubic4.tex`.

## Main declarations

* `Papers.«arxiv-2506.05547».snoidalWaveSpeedSq_mem_Ioo`,
  `strictAntiOn_snoidalWaveSpeedSq`, `contDiffOn_snoidalWaveSpeedSq`,
  `snoidalModulusOfSpeedSq`, `contDiffOn_snoidalModulusOfSpeedSq`: strict monotonicity,
  surjectivity onto `(0, L^2/(4\pi^2))`, and $C^\infty$ smoothness of the dispersion relation
  `\eqref{speed1}`–`\eqref{speed2}` and its inverse modulus $k = k(L, \omega)$.
* `Papers.«arxiv-2506.05547».snoidalSpeedDomain`, `snoidalWaveCurve`, `prop_WS`: Proposition 3.1
  (`\label{prop.WS}`, lines 603–616) on the repaired wave-speed domain
  `c \in (-1, -\sqrt{1 - L^2/(4\pi^2)}) \cup (\sqrt{1 - L^2/(4\pi^2)}, 1)`, establishing the
  $C^\infty$ curve `c \mapsto h_c \in H^m_{\mathrm{per}, m}([0, L])`.
* `Papers.«arxiv-2506.05547».gwpstab_odd_coercivity`: Remark 1.4 (`\label{gwpstab}`,
  `\eqref{positiveL123}`, lines 276–282) establishing strict coercivity of `\mathcal{L}` for
  `c = 0` and `L \in (0, 2\pi)` on
  `H^2_{\mathrm{per}, \mathrm{odd}} \times H^1_{\mathrm{per}, \mathrm{odd}}`.
* `Papers.«arxiv-2506.05547».kinkWaveFun`, `antiKinkWaveFun`, `kink_wave_solves_ode`: Remark 3.2
  (`\eqref{kink1}`, lines 623–629) verifying the kink and anti-kink solitary waves
  `h_{\pm}(y) = \pm \tanh(y / \sqrt{2(1 - c^2)})`.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Remark 1.4 (`\label{gwpstab}`, `\eqref{positiveL123}`, lines 276–282):
    `gwpstab_odd_coercivity`.
  * Section 3.1 (`\eqref{speed1}`–`\eqref{speed2}`, Proposition 3.1 `\label{prop.WS}`,
    lines 582–620): `snoidalWaveSpeedSq_mem_Ioo`, `strictAntiOn_snoidalWaveSpeedSq`,
    `contDiffOn_snoidalWaveSpeedSq`, `prop_WS`.
  * Remark 3.2 (`\eqref{kink1}`, lines 623–629): `kinkWaveFun`, `antiKinkWaveFun`,
    `kink_wave_solves_ode`.

## Formalization notes

* Proposition 3.1 (`\label{prop.WS}`, Equation `\eqref{curveeqSG1}`, line 610) states
  `c \in (-\sqrt{1 - L^2/(4\pi^2)}, \sqrt{1 - L^2/(4\pi^2)})` instead of the complementary
  subintervals `(-1, -\sqrt{1 - L^2/(4\pi^2)}) \cup (\sqrt{1 - L^2/(4\pi^2)}, 1)` where
  `0 < 1 - c^2 < L^2/(4\pi^2)`; see `Papers.«arxiv-2506.05547».Errata` and `snoidalSpeedDomain`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Smooth Curve of Periodic Traveling Waves (Proposition 3.1, `\label{prop.WS}`,
lines 582–620) -/

section PropositionWS

/-- Identification between `TauCeti.Real.legendreK` and `Real.completeEllipticK`. -/
private theorem legendreK_eq_completeEllipticK (k : ℝ) :
    TauCeti.Real.legendreK k = Real.completeEllipticK k := by
  rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def, Real.completeEllipticK_def]
  exact intervalIntegral.integral_congr fun θ _ ↦
    TauCeti.Real.legendreF_integrand_eq_inv_sqrt k θ

private theorem snoidalWaveSpeedSq_mem_Ioo_of_pos {L k : ℝ} (hL : 0 < L)
    (hk : k ∈ Set.Ioo 0 1) :
    snoidalWaveSpeedSq L k ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2)) := by
  have hK_gt : Real.pi / 2 < TauCeti.Real.legendreK k := by
    rw [legendreK_eq_completeEllipticK]
    exact Real.pi_div_two_lt_completeEllipticK
      (abs_lt.2 ⟨by linarith [hk.1], hk.2⟩) hk.1.ne'
  have hK_pos : 0 < TauCeti.Real.legendreK k := by linarith [Real.pi_pos]
  have hden_gt : 4 * Real.pi ^ 2 < 16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2) := by
    have hKsq : (Real.pi / 2) ^ 2 < TauCeti.Real.legendreK k ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg Real.pi, hk.1]
  rw [snoidalWaveSpeedSq_apply]
  exact ⟨div_pos (sq_pos_of_pos hL) (by positivity),
    div_lt_div_of_pos_left (sq_pos_of_pos hL) (by positivity) hden_gt⟩

/-- Bounds `\eqref{speed2}`: for $L \in (0, 2\pi)$ and $k \in (0, 1)$,
$$0 < \omega(L, k) < \frac{L^2}{4\pi^2} < 1.$$ -/
theorem snoidalWaveSpeedSq_mem_Ioo {L k : ℝ} (hL : 0 < L) (hL2pi : L < 2 * Real.pi)
    (hk : k ∈ Set.Ioo 0 1) :
    snoidalWaveSpeedSq L k ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2)) ∧
      L ^ 2 / (4 * Real.pi ^ 2) < 1 := by
  refine ⟨snoidalWaveSpeedSq_mem_Ioo_of_pos hL hk, ?_⟩
  rw [div_lt_one (by positivity)]; nlinarith [Real.pi_pos]

/-- `snoidalWaveSpeedSq L` is strictly antitone on $[0, 1)$ for $L > 0$. -/
theorem strictAntiOn_snoidalWaveSpeedSq_Ico {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (snoidalWaveSpeedSq L) (Set.Ico 0 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hK_lt := TauCeti.Real.strictMonoOn_legendreK hk₁ hk₂ hlt
  have hK1_pos : 0 < TauCeti.Real.legendreK k₁ :=
    TauCeti.Real.legendreK_pos (by nlinarith [hk₁.1, hk₁.2])
  have hden_lt : 16 * TauCeti.Real.legendreK k₁ ^ 2 * (1 + k₁ ^ 2) <
      16 * TauCeti.Real.legendreK k₂ ^ 2 * (1 + k₂ ^ 2) := by
    have hksq : k₁ ^ 2 < k₂ ^ 2 := by nlinarith [hk₁.1, hlt]
    have hKsq : TauCeti.Real.legendreK k₁ ^ 2 < TauCeti.Real.legendreK k₂ ^ 2 := by nlinarith
    nlinarith [hk₁.1, hlt, hksq, hKsq]
  simp only [snoidalWaveSpeedSq_apply]
  exact div_lt_div_of_pos_left (sq_pos_of_pos hL) (by positivity) hden_lt

/-- `snoidalWaveSpeedSq L` is strictly antitone on $(0, 1)$ for $L > 0$. -/
theorem strictAntiOn_snoidalWaveSpeedSq {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (snoidalWaveSpeedSq L) (Set.Ioo 0 1) :=
  (strictAntiOn_snoidalWaveSpeedSq_Ico hL).mono Set.Ioo_subset_Ico_self

/-- Smoothness ($C^\infty$) of `TauCeti.Real.legendreK` on $(0, 1)$. -/
theorem contDiffOn_legendreK_Ioo :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) TauCeti.Real.legendreK (Set.Ioo 0 1) := by
  have hnat : ∀ n : ℕ,
      ContDiffOn ℝ (n : WithTop ℕ∞) TauCeti.Real.legendreK (Set.Ioo 0 1) ∧
      ContDiffOn ℝ (n : WithTop ℕ∞) TauCeti.Real.legendreEc (Set.Ioo 0 1) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero, contDiffOn_zero]
      refine ⟨TauCeti.Real.continuousOn_legendreK.mono fun k hk ↦ ?_,
        TauCeti.Real.continuous_legendreEc.continuousOn⟩
      rw [Set.mem_ofPred_eq]; nlinarith [hk.1, hk.2]
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨⟨fun t ht ↦ (TauCeti.Real.hasDerivAt_legendreK
            (by nlinarith [ht.1, ht.2])).differentiableAt.differentiableWithinAt,
          fun h ↦ absurd h (by simp), ?_⟩,
        ⟨fun t ht ↦ (TauCeti.Real.hasDerivAt_legendreEc
            (by nlinarith [ht.1, ht.2])).differentiableAt.differentiableWithinAt,
          fun h ↦ absurd h (by simp), ?_⟩⟩
      · refine ((ih.2.sub ((contDiffOn_const.sub (contDiffOn_id.pow 2)).mul ih.1)).div
          (contDiffOn_id.mul (contDiffOn_const.sub (contDiffOn_id.pow 2)))
          (fun t ht ↦ mul_ne_zero ht.1.ne'
            (by simp only [id_eq]; nlinarith [ht.1, ht.2]))).congr
          fun t ht ↦ TauCeti.Real.deriv_legendreK (by nlinarith [ht.1, ht.2])
      · refine ((ih.2.sub ih.1).div contDiffOn_id (fun t ht ↦ ht.1.ne')).congr
          fun t ht ↦ TauCeti.Real.deriv_legendreEc (by nlinarith [ht.1, ht.2])
  rw [contDiffOn_infty]
  exact fun n ↦ (hnat n).1

/-- Smoothness ($C^\infty$) of `snoidalWaveSpeedSq L` on $(0, 1)$. -/
theorem contDiffOn_snoidalWaveSpeedSq (L : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (snoidalWaveSpeedSq L) (Set.Ioo 0 1) := by
  have hfun : snoidalWaveSpeedSq L =
      fun k ↦ L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2)) :=
    funext (snoidalWaveSpeedSq_apply L)
  rw [hfun]
  refine contDiffOn_const.div
    ((contDiffOn_const.mul (contDiffOn_legendreK_Ioo.pow 2)).mul
      (contDiffOn_const.add (contDiffOn_id.pow 2))) (fun k hk ↦ ?_)
  have hK := TauCeti.Real.legendreK_pos (by nlinarith [hk.1, hk.2])
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hK.ne')) (by positivity)

/-- Strictly negative derivative $\frac{d\omega}{dk} < 0$ on $(0, 1)$ (`\eqref{speed1}`). -/
theorem deriv_snoidalWaveSpeedSq_lt_zero {L k : ℝ} (hL : 0 < L) (hk : k ∈ Set.Ioo 0 1) :
    deriv (snoidalWaveSpeedSq L) k < 0 := by
  have hk0 : 0 < k := hk.1
  have hksq : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hksq
  have hdK := TauCeti.Real.hasDerivAt_legendreK hksq
  have hdK_nn : 0 ≤ (TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) /
      (k * (1 - k ^ 2)) :=
    div_nonneg (sub_nonneg.2 (TauCeti.Real.one_sub_sq_mul_legendreK_le_legendreEc hksq))
      (mul_nonneg hk0.le (by nlinarith))
  let D : ℝ → ℝ := fun t ↦ 16 * TauCeti.Real.legendreK t ^ 2 * (1 + t ^ 2)
  let D' : ℝ := 16 * (2 * TauCeti.Real.legendreK k *
      ((TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) /
        (k * (1 - k ^ 2)))) * (1 + k ^ 2) +
      16 * TauCeti.Real.legendreK k ^ 2 * (2 * k)
  have hD_deriv : HasDerivAt D D' k := by
    have hKsq : HasDerivAt (fun t ↦ TauCeti.Real.legendreK t ^ 2)
        (2 * TauCeti.Real.legendreK k *
          ((TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) /
            (k * (1 - k ^ 2)))) k := by
      have hsq : (fun t ↦ TauCeti.Real.legendreK t ^ 2) =
          TauCeti.Real.legendreK * TauCeti.Real.legendreK := funext fun t ↦ sq _
      rw [hsq]
      convert hdK.mul hdK using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * k) k := by
      have hsq : (fun t : ℝ ↦ 1 + t ^ 2) = fun t ↦ 1 + id t * id t :=
        funext fun t ↦ by simp [sq]
      rw [hsq]
      convert ((hasDerivAt_id k).mul (hasDerivAt_id k)).const_add (1 : ℝ) using 1
      simp; ring
    convert (hKsq.const_mul 16).mul h2 using 1
  have hD_pos : 0 < D k := by dsimp only [D]; positivity
  have hD'_pos : 0 < D' := by dsimp only [D']; positivity
  have hdiv : HasDerivAt (fun t ↦ L ^ 2 / D t) ((0 * D k - L ^ 2 * D') / D k ^ 2) k :=
    (hasDerivAt_const k (L ^ 2)).div hD_deriv hD_pos.ne'
  have hfun : snoidalWaveSpeedSq L = fun t ↦ L ^ 2 / D t :=
    funext (snoidalWaveSpeedSq_apply L)
  rw [hfun, hdiv.deriv, zero_mul, zero_sub]
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos (sq_pos_of_pos hL) hD'_pos))
    (sq_pos_of_pos hD_pos)

/-- Right-hand limit $\lim_{k \to 0^+} \omega(L, k) = \frac{L^2}{4\pi^2}$. -/
theorem tendsto_snoidalWaveSpeedSq_nhdsGT_zero (L : ℝ) :
    Tendsto (snoidalWaveSpeedSq L) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (L ^ 2 / (4 * Real.pi ^ 2))) := by
  have hopen : IsOpen {t : ℝ | t ^ 2 < 1} := isOpen_lt (continuous_id.pow 2) continuous_const
  have hK_cont : ContinuousAt TauCeti.Real.legendreK 0 :=
    TauCeti.Real.continuousOn_legendreK.continuousAt (hopen.mem_nhds (by norm_num))
  have hfun : snoidalWaveSpeedSq L =
      fun t ↦ L ^ 2 / (16 * TauCeti.Real.legendreK t ^ 2 * (1 + t ^ 2)) :=
    funext (snoidalWaveSpeedSq_apply L)
  have hcont : ContinuousAt (snoidalWaveSpeedSq L) 0 := by
    rw [hfun]
    exact continuousAt_const.div
      ((continuousAt_const.mul (hK_cont.pow 2)).mul
        (continuousAt_const.add (continuousAt_id.pow 2)))
      (by simp [TauCeti.Real.legendreK_zero, Real.pi_ne_zero])
  have hval : snoidalWaveSpeedSq L 0 = L ^ 2 / (4 * Real.pi ^ 2) := by
    simp only [snoidalWaveSpeedSq_apply, TauCeti.Real.legendreK_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_one]; ring
  rw [← hval]
  exact hcont.continuousWithinAt

/-- Left-hand limit $\lim_{k \to 1^-} \omega(L, k) = 0$. -/
theorem tendsto_snoidalWaveSpeedSq_nhdsLT_one (L : ℝ) :
    Tendsto (snoidalWaveSpeedSq L) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
  have hlog : Tendsto (fun k : ℝ ↦ Real.log (4 / Real.sqrt (1 - k ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
    have h1 : Tendsto (fun k : ℝ ↦ 1 - k ^ 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      have hcont : Continuous (fun k : ℝ ↦ 1 - k ^ 2) := by fun_prop
      refine ⟨by simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 1))] with k hk1 hkm1
      rw [Set.mem_Ioi]; nlinarith [show k < 1 from hk1, show -1 < k from hkm1]
    have h2 : Tendsto (fun u : ℝ ↦ 4 / Real.sqrt u) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have hsq : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact Real.sqrt_pos.2 hu
      exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) (tendsto_inv_nhdsGT_zero.comp hsq)
    exact Real.tendsto_log_atTop.comp (h2.comp h1)
  have hK_top : Tendsto TauCeti.Real.legendreK (nhdsWithin 1 (Set.Iio 1)) atTop :=
    (TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.add_atTop hlog).congr fun k ↦ by ring
  have hden_top : Tendsto (fun k : ℝ ↦ 16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
    refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 16)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hK_top))
    filter_upwards [self_mem_nhdsWithin] with k _
    dsimp only [Function.comp_apply]
    nlinarith [sq_nonneg k, sq_nonneg (TauCeti.Real.legendreK k)]
  have heq : snoidalWaveSpeedSq L =
      fun k ↦ L ^ 2 * (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2))⁻¹ :=
    funext fun k ↦ by rw [snoidalWaveSpeedSq_apply, div_eq_mul_inv]
  rw [heq]
  simpa using (tendsto_inv_atTop_zero.comp hden_top).const_mul (L ^ 2)

/-- Surjectivity of $k \in (0, 1) \mapsto \omega(L, k)$ onto $(0, L^2/(4\pi^2))$ for $L > 0$. -/
theorem surjOn_snoidalWaveSpeedSq {L : ℝ} (_hL : 0 < L) :
    Set.SurjOn (snoidalWaveSpeedSq L) (Set.Ioo 0 1) (Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))) := by
  intro ω hω
  have hlim := (tendsto_order.1 (tendsto_snoidalWaveSpeedSq_nhdsLT_one L)).2 ω hω.1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim
  let b : ℝ := max (1 / 2) (1 - δ / 2)
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have hb_dist : dist b 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - δ / 2 ≤ b := le_max_right _ _; linarith
  have hfb : snoidalWaveSpeedSq L b < ω := hδ hb_dist hb1
  have hf0 : snoidalWaveSpeedSq L 0 = L ^ 2 / (4 * Real.pi ^ 2) := by
    simp only [snoidalWaveSpeedSq_apply, TauCeti.Real.legendreK_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_one]; ring
  have hcont : ContinuousOn (snoidalWaveSpeedSq L) (Set.Icc 0 b) := by
    have hfun : snoidalWaveSpeedSq L =
        fun k ↦ L ^ 2 / (16 * TauCeti.Real.legendreK k ^ 2 * (1 + k ^ 2)) :=
      funext (snoidalWaveSpeedSq_apply L)
    rw [hfun]
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.mul ((TauCeti.Real.continuousOn_legendreK.mono ?_).pow 2)).mul
        (continuousOn_const.add (continuousOn_id.pow 2))) (fun k hk ↦ ?_)
    · intro t ht; rw [Set.mem_ofPred_eq]; nlinarith [ht.1, show t < 1 by linarith [ht.2, hb1]]
    · have hksq : k ^ 2 < 1 :=
        (sq_lt_one_iff_abs_lt_one k).2 (abs_lt.2 ⟨by linarith [hk.1], lt_of_le_of_lt hk.2 hb1⟩)
      have hK := TauCeti.Real.legendreK_pos hksq
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hK.ne')) (by positivity)
  have hivt := intermediate_value_Ioo' hb0.le hcont
  rw [hf0] at hivt
  obtain ⟨k, hk_mem, hk_eq⟩ := hivt ⟨hfb, hω.2⟩
  exact ⟨k, ⟨hk_mem.1, lt_trans hk_mem.2 hb1⟩, hk_eq⟩

/-- Unique elliptic modulus $k = k(L, \omega) \in (0, 1)$ solving $\omega(L, k) = \omega$ for
$\omega \in (0, L^2 / (4\pi^2))$. -/
def snoidalModulusOfSpeedSq (L ω : ℝ) : ℝ := by
  classical
  exact if h : ∃ k ∈ Set.Ioo (0 : ℝ) 1, snoidalWaveSpeedSq L k = ω then
    Classical.choose h else 1 / 2

/-- Specification of `snoidalModulusOfSpeedSq`. -/
theorem snoidalModulusOfSpeedSq_spec {L ω : ℝ} (hL : 0 < L)
    (hω : ω ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))) :
    snoidalModulusOfSpeedSq L ω ∈ Set.Ioo 0 1 ∧
      snoidalWaveSpeedSq L (snoidalModulusOfSpeedSq L ω) = ω := by
  classical
  have hex := surjOn_snoidalWaveSpeedSq hL hω
  have hdef : snoidalModulusOfSpeedSq L ω = Classical.choose hex := by
    dsimp only [snoidalModulusOfSpeedSq]
    split_ifs with h
    · rfl
    · exact absurd hex h
  rw [hdef]
  exact Classical.choose_spec hex

/-- Strict antitonicity of `snoidalModulusOfSpeedSq L` on $(0, L^2/(4\pi^2))$. -/
theorem strictAntiOn_snoidalModulusOfSpeedSq {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (snoidalModulusOfSpeedSq L) (Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  have h1 := snoidalModulusOfSpeedSq_spec hL hω₁
  have h2 := snoidalModulusOfSpeedSq_spec hL hω₂
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [← h1.2, ← h2.2, heq] at hlt; exact lt_irrefl _ hlt
  · have hanti := strictAntiOn_snoidalWaveSpeedSq hL h1.1 h2.1 hgt
    rw [h1.2, h2.2] at hanti; linarith

/-- Continuity of `snoidalModulusOfSpeedSq L` on $(0, L^2/(4\pi^2))$. -/
theorem continuousOn_snoidalModulusOfSpeedSq {L : ℝ} (hL : 0 < L) :
    ContinuousOn (snoidalModulusOfSpeedSq L) (Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))) := by
  rw [Metric.continuousOn_iff]
  intro ω hω ε hε
  have hspec := snoidalModulusOfSpeedSq_spec hL hω
  let k₀ : ℝ := snoidalModulusOfSpeedSq L ω
  have hk₀ : k₀ ∈ Set.Ioo 0 1 := hspec.1
  let k₁ : ℝ := max (k₀ / 2) (k₀ - ε / 2)
  let k₂ : ℝ := min ((k₀ + 1) / 2) (k₀ + ε / 2)
  have hk₁_mem : k₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by linarith [hk₀.1]) (le_max_left _ _),
      max_lt (by linarith [hk₀.2]) (by linarith [hk₀.2])⟩
  have hk₂_mem : k₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith [hk₀.1]) (by linarith [hk₀.1]),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hk₀.2])⟩
  have hk₁_lt : k₁ < k₀ := max_lt (by linarith [hk₀.1]) (by linarith)
  have hk₀_lt : k₀ < k₂ := lt_min (by linarith [hk₀.2]) (by linarith)
  let ω₁ : ℝ := snoidalWaveSpeedSq L k₂
  let ω₂ : ℝ := snoidalWaveSpeedSq L k₁
  have hω₁_mem := snoidalWaveSpeedSq_mem_Ioo_of_pos hL hk₂_mem
  have hω₂_mem := snoidalWaveSpeedSq_mem_Ioo_of_pos hL hk₁_mem
  have hω₁_lt : ω₁ < ω := by
    rw [← hspec.2]; exact strictAntiOn_snoidalWaveSpeedSq hL hk₀ hk₂_mem hk₀_lt
  have hω_lt : ω < ω₂ := by
    rw [← hspec.2]; exact strictAntiOn_snoidalWaveSpeedSq hL hk₁_mem hk₀ hk₁_lt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_Ioo.mem_nhds ⟨hω₁_lt, hω_lt⟩)
  refine ⟨δ, hδ_pos, fun ω' hω' hdist ↦ ?_⟩
  have hmem' := hball (by simpa [Metric.mem_ball] using hdist)
  have hanti := strictAntiOn_snoidalModulusOfSpeedSq hL
  have hk_ω₁ : snoidalModulusOfSpeedSq L ω₁ = k₂ :=
    (strictAntiOn_snoidalWaveSpeedSq hL).injOn (snoidalModulusOfSpeedSq_spec hL hω₁_mem).1
      hk₂_mem (snoidalModulusOfSpeedSq_spec hL hω₁_mem).2
  have hk_ω₂ : snoidalModulusOfSpeedSq L ω₂ = k₁ :=
    (strictAntiOn_snoidalWaveSpeedSq hL).injOn (snoidalModulusOfSpeedSq_spec hL hω₂_mem).1
      hk₁_mem (snoidalModulusOfSpeedSq_spec hL hω₂_mem).2
  have hlt1 : k₁ < snoidalModulusOfSpeedSq L ω' := by
    rw [← hk_ω₂]; exact hanti hω' hω₂_mem hmem'.2
  have hlt2 : snoidalModulusOfSpeedSq L ω' < k₂ := by
    rw [← hk_ω₁]; exact hanti hω₁_mem hω' hmem'.1
  have hlo : k₀ - ε / 2 ≤ k₁ := le_max_right _ _
  have hhi : k₂ ≤ k₀ + ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Smoothness ($C^\infty$) of `snoidalModulusOfSpeedSq L` on $(0, L^2/(4\pi^2))$. -/
theorem contDiffOn_snoidalModulusOfSpeedSq {L : ℝ} (hL : 0 < L) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (snoidalModulusOfSpeedSq L)
      (Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))) := by
  let I : Set ℝ := Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))
  have hd_mod {y : ℝ} (hy : y ∈ I) : HasDerivAt (snoidalModulusOfSpeedSq L)
      (deriv (snoidalWaveSpeedSq L) (snoidalModulusOfSpeedSq L y))⁻¹ y := by
    have hsy := snoidalModulusOfSpeedSq_spec hL hy
    have hfy_diff : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (snoidalWaveSpeedSq L)
        (snoidalModulusOfSpeedSq L y) :=
      (contDiffOn_snoidalWaveSpeedSq L).contDiffAt (isOpen_Ioo.mem_nhds hsy.1)
    have hinv_y : ∀ᶠ z in 𝓝 y, snoidalWaveSpeedSq L (snoidalModulusOfSpeedSq L z) = z := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact (snoidalModulusOfSpeedSq_spec hL hz).2
    exact HasDerivAt.of_local_left_inverse
      ((continuousOn_snoidalModulusOfSpeedSq hL).continuousAt (isOpen_Ioo.mem_nhds hy))
      (hfy_diff.differentiableAt (by simp)).hasDerivAt
      (deriv_snoidalWaveSpeedSq_lt_zero hL hsy.1).ne hinv_y
  have hdf_Ioo : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (snoidalWaveSpeedSq L))
      (Set.Ioo 0 1) :=
    (contDiffOn_snoidalWaveSpeedSq L).deriv_of_isOpen isOpen_Ioo le_rfl
  have hnat : ∀ n : ℕ, ContDiffOn ℝ (n : WithTop ℕ∞) (snoidalModulusOfSpeedSq L) I := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact continuousOn_snoidalModulusOfSpeedSq hL
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun y hy ↦ (hd_mod hy).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by simp), ?_⟩
      refine (((hdf_Ioo.of_le (WithTop.coe_le_coe.2 le_top)).comp ih
        (fun y hy ↦ (snoidalModulusOfSpeedSq_spec hL hy).1)).inv
        (fun y hy ↦ (deriv_snoidalWaveSpeedSq_lt_zero hL
          (snoidalModulusOfSpeedSq_spec hL hy).1).ne)).congr fun y hy ↦ (hd_mod hy).deriv
  rw [contDiffOn_infty]
  exact hnat

private theorem legendreF_eq_mul_integral {k φ : ℝ} :
    TauCeti.Real.legendreF φ k =
      φ * ∫ s : Set.Icc (0 : ℝ) 1,
        (1 - k ^ 2 * Real.sin (φ * (s : ℝ)) ^ 2) ^ (-1 / 2 : ℝ)
        ∂(Measure.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
  have hint_sub : ∫ s : Set.Icc (0 : ℝ) 1,
        (1 - k ^ 2 * Real.sin (φ * (s : ℝ)) ^ 2) ^ (-1 / 2 : ℝ)
        ∂(Measure.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) volume) =
      ∫ s in (0 : ℝ)..1, (1 - k ^ 2 * Real.sin (φ * s) ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [MeasureTheory.integral_subtype_comap measurableSet_Icc
        (fun s ↦ (1 - k ^ 2 * Real.sin (φ * s) ^ 2) ^ (-1 / 2 : ℝ)),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hint_sub]
  by_cases hφ : φ = 0
  · subst hφ; simp [TauCeti.Real.legendreF_zero]
  · rw [TauCeti.Real.legendreF_def]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) hφ (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hφ, one_mul]

private theorem contDiffOn_jacobiAm :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry TauCeti.Real.jacobiAm)
      {p : ℝ × ℝ | p.1 ^ 2 < 1} := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 < 1}
  let W : Set ((ℝ × ℝ) × ℝ) := {q : (ℝ × ℝ) × ℝ | q.1.1 ^ 2 < 1}
  have hU_open : IsOpen U := isOpen_lt (continuous_fst.pow 2) continuous_const
  have hW_open : IsOpen W := isOpen_lt ((continuous_fst.comp continuous_fst).pow 2) continuous_const
  let μ₀ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) volume
  have hfin : IsFiniteMeasure μ₀ := by
    rw [isFiniteMeasure_iff]
    dsimp only [μ₀]
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun t ht ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 ht)
      volume MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact measure_Icc_lt_top
  let I : ℝ × ℝ → ℝ := fun p ↦
    ∫ s : Set.Icc (0 : ℝ) 1, (1 - p.1 ^ 2 * Real.sin (p.2 * (s : ℝ)) ^ 2) ^ (-1 / 2 : ℝ) ∂μ₀
  have hI_diff : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) I U := by
    have hsmul_eq : (fun p : ℝ × ℝ ↦ ∫ s : Set.Icc (0 : ℝ) 1,
        (1 : ℝ) • ((1 - p.1 ^ 2 * Real.sin (p.2 * (s : ℝ)) ^ 2) ^ (-1 / 2 : ℝ)) ∂μ₀) = I := by
      ext p; simp [I]
    rw [← hsmul_eq]
    have h_int : Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) μ₀ := by
      have : IsFiniteMeasure μ₀ := hfin
      exact integrable_const (1 : ℝ)
    refine TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ₀)
      (g := fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (W := W)
      (F := fun q : (ℝ × ℝ) × ℝ ↦ (1 - q.1.1 ^ 2 * Real.sin (q.1.2 * q.2) ^ 2) ^ (-1 / 2 : ℝ))
      (n := (⊤ : ℕ∞)) h_int continuous_subtype_val hW_open ?_
      (fun (p : ℝ × ℝ) (hp : p ∈ U) (_ : Set.Icc (0 : ℝ) 1) ↦ hp)
    refine ContDiffOn.rpow_const_of_ne ?_ (fun q hq ↦ ?_)
    · exact contDiffOn_const.sub (((contDiff_fst.comp contDiff_fst).contDiffOn.pow 2).mul
        ((Real.contDiff_sin.comp_contDiffOn
          ((contDiff_snd.comp contDiff_fst).contDiffOn.mul contDiffOn_snd)).pow 2))
    · have hsin := Real.sin_sq_le_one (q.1.2 * q.2)
      have hk : q.1.1 ^ 2 < 1 := hq
      nlinarith [sq_nonneg q.1.1]
  have hF_diff : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ TauCeti.Real.legendreF p.2 p.1) U :=
    (contDiffOn_snd.mul hI_diff).congr fun _ _ ↦ legendreF_eq_mul_integral
  rw [hU_open.contDiffOn_iff]
  intro p₀ hp₀
  let φ₀ : ℝ := TauCeti.Real.jacobiAm p₀.1 p₀.2
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ TauCeti.Real.legendreF q.2 q.1.1 - q.1.2
  have hF_q : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ TauCeti.Real.legendreF q.2 q.1.1) (p₀, φ₀) :=
    (hF_diff.contDiffAt (hU_open.mem_nhds (show (p₀.1, φ₀) ∈ U from hp₀))).comp (p₀, φ₀)
      ((contDiffAt_fst.comp (p₀, φ₀) contDiffAt_fst).prodMk contDiffAt_snd)
  have hG_diff : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (p₀, φ₀) :=
    hF_q.sub (contDiffAt_snd.comp (p₀, φ₀) contDiffAt_fst)
  have hG_phi : HasDerivAt (fun φ ↦ G (p₀, φ))
      ((1 - p₀.1 ^ 2 * Real.sin φ₀ ^ 2) ^ (-1 / 2 : ℝ)) φ₀ := by
    simpa [G] using (TauCeti.Real.hasDerivAt_legendreF hp₀ φ₀).sub_const p₀.2
  have hG_phi_ne : (1 - p₀.1 ^ 2 * Real.sin φ₀ ^ 2) ^ (-1 / 2 : ℝ) ≠ 0 := by
    have hsin := Real.sin_sq_le_one φ₀
    have hk : p₀.1 ^ 2 < 1 := hp₀
    have hpos : 0 < 1 - p₀.1 ^ 2 * Real.sin φ₀ ^ 2 := by nlinarith [sq_nonneg p₀.1]
    exact (Real.rpow_pos_of_pos hpos _).ne'
  have hinv_phi : ((fderiv ℝ G (p₀, φ₀)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hderiv_eq : ((fderiv ℝ G (p₀, φ₀)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          ((1 - p₀.1 ^ 2 * Real.sin φ₀ ^ 2) ^ (-1 / 2 : ℝ)) := by
      ext
      have h1 : HasDerivAt (fun φ ↦ G (p₀, φ))
          (((fderiv ℝ G (p₀, φ₀)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1) φ₀ := by
        convert ((hG_diff.differentiableAt (by simp)).hasFDerivAt.comp φ₀
          ((hasFDerivAt_const p₀ φ₀).prodMk (hasFDerivAt_id φ₀))).hasDerivAt using 1
        · rfl
        · simp
      simpa [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
        h1.unique hG_phi
    rw [hderiv_eq]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hG_phi_ne), by ext; simp⟩
  let ψ : ℝ × ℝ → ℝ := hG_diff.implicitFunction (by simp) hinv_phi
  have hψ_diff : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ p₀ :=
    hG_diff.contDiffAt_implicitFunction (by simp) hinv_phi
  refine hψ_diff.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hp₀,
    hG_diff.eventually_apply_implicitFunction (by simp) hinv_phi] with p hp hGp
  have hGpt : G (p₀, φ₀) = 0 := by
    dsimp only [G, φ₀]; rw [TauCeti.Real.legendreF_jacobiAm hp₀, sub_self]
  rw [hGpt] at hGp
  dsimp only [G] at hGp; rw [sub_eq_zero] at hGp
  exact (TauCeti.Real.jacobiAm_eq_iff hp).2 hGp

private theorem contDiffOn_snoidalWaveFun_prod (L : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ snoidalWaveFun L p.1 p.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hden : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + 1))
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (((contDiffOn_fst.pow 2).add (contDiffOn_const (c := (1 : ℝ)))).rpow_const_of_ne
      (p := (1 / 2 : ℝ)) (fun _ _ ↦ by positivity)).congr
      fun _ _ ↦ Real.sqrt_eq_rpow _
  have hA : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ Real.sqrt 2 * p.1 / Real.sqrt (p.1 ^ 2 + 1))
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (contDiffOn_const.mul contDiffOn_fst).div hden (fun _ _ ↦ by positivity)
  have hB : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ (4 * TauCeti.Real.legendreK p.1 / L) * p.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    ((contDiffOn_const.mul (contDiffOn_legendreK_Ioo.comp contDiffOn_fst
      (fun _ hp ↦ (Set.mem_prod.1 hp).1))).div_const L).mul contDiffOn_snd
  have ham : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦
      TauCeti.Real.jacobiAm p.1 ((4 * TauCeti.Real.legendreK p.1 / L) * p.2))
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    contDiffOn_jacobiAm.comp (contDiffOn_fst.prodMk hB) fun _ hp ↦ by
      have hk := (Set.mem_prod.1 hp).1
      rw [Set.mem_ofPred_eq]; nlinarith [hk.1, hk.2]
  exact (hA.mul ((Real.contDiff_sin.comp_contDiffOn ham).congr
    fun _ _ ↦ TauCeti.Real.jacobiSn_def _ _)).congr fun p _ ↦ snoidalWaveFun_def L p.1 p.2

private def snoidalModDerivFun (L : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun p ↦ snoidalWaveFun L p.1 p.2
  | j + 1 => fun p ↦ fderiv ℝ (fun t ↦ snoidalModDerivFun L j (t, p.2)) p.1 1

private theorem contDiffOn_snoidalModDerivFun (L : ℝ) (j : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (snoidalModDerivFun L j)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  induction j with
  | zero => exact contDiffOn_snoidalWaveFun_prod L
  | succ j ih =>
    have ih1 : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (snoidalModDerivFun L j)
        (Set.Ioo 0 1 ×ˢ Set.univ) := ih
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (ih1.fderiv_partial_of_isOpen (isOpen_Ioo.prod isOpen_univ))

private theorem periodic_snoidalModDerivFun {L : ℝ} (hL : 0 < L) (j : ℕ) {k : ℝ}
    (hk : k ∈ Set.Ioo 0 1) :
    Function.Periodic (fun x ↦ snoidalModDerivFun L j (k, x)) L := by
  induction j generalizing k with
  | zero => exact snoidalWaveFun_periodic hL (by nlinarith [hk.1, hk.2])
  | succ j ih =>
    intro x
    have hev : (fun t ↦ snoidalModDerivFun L j (t, x + L)) =ᶠ[𝓝 k]
        fun t ↦ snoidalModDerivFun L j (t, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hk] with t ht; exact ih ht x
    simp only [snoidalModDerivFun, hev.fderiv_eq]

private theorem smoothPeriodicToHPer_congr {L : ℝ} [Fact (0 < L)] {f g : ℝ → ℝ} (hfg : f = g)
    (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L)
    (hg_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hg_per : Function.Periodic g L) (m : ℕ) :
    smoothPeriodicToHPer L f hf_diff hf_per m = smoothPeriodicToHPer L g hg_diff hg_per m := by
  subst hfg; rfl

private theorem smoothPeriodicToHPer_val_eq {L : ℝ} [Fact (0 < L)] (g : ℝ → ℝ)
    (hg_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hg_per : Function.Periodic g L)
    (m₁ m₂ : ℕ) :
    (smoothPeriodicToHPer L g hg_diff hg_per m₁).val =
      (smoothPeriodicToHPer L g hg_diff hg_per m₂).val :=
  Lp.ext ((smoothPeriodicToHPer_val_ae_eq g hg_diff hg_per m₁).trans
    (smoothPeriodicToHPer_val_ae_eq g hg_diff hg_per m₂).symm)

private theorem norm_smoothPeriodicToHPer_sq_le {L : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ}
    (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L) (m : ℕ) :
    ‖smoothPeriodicToHPer L f hf_diff hf_per m‖ ^ 2 ≤
      (2 : ℝ) ^ m * ((∫ x in (0 : ℝ)..L, f x ^ 2) + ∫ x in (0 : ℝ)..L, (deriv^[m] f x) ^ 2) := by
  let u := smoothPeriodicToHPer L f hf_diff hf_per m
  have hm_eq : ∀ r : ℕ, ∃ (hr_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv^[r] f))
      (hr_per : Function.Periodic (deriv^[r] f) L),
      ∀ n : Fin 1 → ℤ,
        torusCosCoeff (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 0).val n ^ 2 +
          torusSinCoeff (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 0).val n ^ 2 =
        periodicFreqSq L n ^ r * (torusCosCoeff u.val n ^ 2 + torusSinCoeff u.val n ^ 2) := by
    intro r; induction r with
    | zero =>
      exact ⟨hf_diff, hf_per, fun _ ↦ by
        dsimp only [Function.iterate_zero, id_eq]
        rw [smoothPeriodicToHPer_val_eq f hf_diff hf_per 0 m, pow_zero, one_mul]⟩
    | succ r ih =>
      obtain ⟨hr_diff, hr_per, hr_eq⟩ := ih
      have hr1_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv^[r + 1] f) := by
        rw [Function.iterate_succ_apply']; exact contDiff_deriv_of_top hr_diff
      have hr1_per : Function.Periodic (deriv^[r + 1] f) L := by
        rw [Function.iterate_succ_apply']; exact periodic_deriv hr_per
      refine ⟨hr1_diff, hr1_per, fun n ↦ ?_⟩
      have hdx := (smoothPeriodicToHPer_congr (Function.iterate_succ_apply' deriv r f)
        hr1_diff hr1_per (contDiff_deriv_of_top hr_diff) (periodic_deriv hr_per) 0).trans
        (dxCLM_smoothPeriodicToHPer hr_diff hr_per 0).symm
      have hc : torusCosCoeff (smoothPeriodicToHPer L (deriv^[r + 1] f) hr1_diff hr1_per 0).val n =
          torusCosCoeff
            (dxCLM L 0 (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 1)).val n := by
        rw [hdx]
      have hs : torusSinCoeff (smoothPeriodicToHPer L (deriv^[r + 1] f) hr1_diff hr1_per 0).val n =
          torusSinCoeff
            (dxCLM L 0 (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 1)).val n := by
        rw [hdx]
      rw [hc, hs, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
        smoothPeriodicToHPer_val_eq (deriv^[r] f) hr_diff hr_per 1 0]
      have hfreq : (2 * Real.pi * (n 0 : ℝ) / L) ^ 2 = periodicFreqSq L n := by
        rw [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      calc (-(2 * Real.pi * (n 0 : ℝ) / L) *
            torusSinCoeff (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 0).val n) ^ 2 +
          ((2 * Real.pi * (n 0 : ℝ) / L) *
            torusCosCoeff (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 0).val n) ^ 2
        _ = (2 * Real.pi * (n 0 : ℝ) / L) ^ 2 *
              (torusCosCoeff (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 0).val n ^ 2 +
                torusSinCoeff (smoothPeriodicToHPer L (deriv^[r] f) hr_diff hr_per 0).val n ^ 2) :=
            by ring
        _ = periodicFreqSq L n ^ (r + 1) *
              (torusCosCoeff u.val n ^ 2 + torusSinCoeff u.val n ^ 2) := by
            rw [hfreq, hr_eq n, pow_succ']; ring
  obtain ⟨hm_diff, hm_per, hm_coeff⟩ := hm_eq m
  let um := smoothPeriodicToHPer L (deriv^[m] f) hm_diff hm_per 0
  let u0 := smoothPeriodicToHPer L f hf_diff hf_per 0
  have hle_sum : ‖u‖ ^ 2 ≤ (2 : ℝ) ^ m * (‖u0.val‖ ^ 2 + ‖um.val‖ ^ 2) := by
    refine hasSum_le (fun n ↦ ?_) (PeriodicSobolev.hasSum_norm_sq u)
      (((hasSum_norm_sq_periodicBoxMeasure hL.out u0.val).add
        (hasSum_norm_sq_periodicBoxMeasure hL.out um.val)).mul_left ((2 : ℝ) ^ m))
    have hpow_le : (1 + periodicFreqSq L n) ^ m ≤ (2 : ℝ) ^ m * (1 + periodicFreqSq L n ^ m) := by
      have hq := periodicFreqSq_nonneg L n
      by_cases hq1 : periodicFreqSq L n ≤ 1
      · have h1 : (1 + periodicFreqSq L n) ^ m ≤ (2 : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith) m
        have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ m * periodicFreqSq L n ^ m := by positivity
        linarith
      · push Not at hq1
        have h1 : (1 + periodicFreqSq L n) ^ m ≤ (2 * periodicFreqSq L n) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith) m
        rw [mul_pow] at h1
        have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
        linarith
    calc L ^ 1 * (1 + periodicFreqSq L n) ^ m *
          (torusCosCoeff u.val n ^ 2 + torusSinCoeff u.val n ^ 2)
      _ ≤ L ^ 1 * ((2 : ℝ) ^ m * (1 + periodicFreqSq L n ^ m)) *
            (torusCosCoeff u.val n ^ 2 + torusSinCoeff u.val n ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hL.out.le 1)) (by positivity)
      _ = (2 : ℝ) ^ m * (L ^ 1 * (torusCosCoeff u0.val n ^ 2 + torusSinCoeff u0.val n ^ 2) +
            L ^ 1 * (torusCosCoeff um.val n ^ 2 + torusSinCoeff um.val n ^ 2)) := by
          have hu0_eq : u0.val = u.val := smoothPeriodicToHPer_val_eq f hf_diff hf_per 0 m
          dsimp only [um]
          rw [hu0_eq, hm_coeff n]
          ring
  have hint_sq {g : ℝ → ℝ} (hg_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
      (hg_per : Function.Periodic g L) :
      ‖(smoothPeriodicToHPer L g hg_diff hg_per 0).val‖ ^ 2 = ∫ x in (0 : ℝ)..L, g x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [RCLike.inner_apply, conj_trivial]
    refine (integral_congr_ae
      ((smoothPeriodicToHPer_val_ae_eq g hg_diff hg_per 0).mono fun z hz ↦ ?_)).trans
      (integral_periodicLiftTorus_eq hL.out (hg_diff.continuous.pow 2))
    rw [hz]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
    have hper2 : Function.Periodic (fun x ↦ g x ^ 2) L := fun x ↦ by dsimp only; rw [hg_per x]
    rw [hz_eq, periodicLiftTorus_apply hL.out hg_per, periodicLiftTorus_apply hL.out hper2]; ring
  rwa [hint_sq hf_diff hf_per, hint_sq hm_diff hm_per] at hle_sum

private theorem hasDerivAt_prod_fst {F : ℝ × ℝ → ℝ} {k x : ℝ}
    (hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (k, x)) :
    HasDerivAt (fun s ↦ F (s, x)) (fderiv ℝ F (k, x) (1, 0)) k := by
  convert ((hF.differentiableAt (by simp)).hasFDerivAt.comp k
    ((hasFDerivAt_id k).prodMk (hasFDerivAt_const x k))).hasDerivAt using 1
  · rfl
  · simp

private theorem hasDerivAt_prod_snd {F : ℝ × ℝ → ℝ} {k x : ℝ}
    (hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (k, x)) :
    HasDerivAt (fun y ↦ F (k, y)) (fderiv ℝ F (k, x) (0, 1)) x := by
  convert ((hF.differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_const k x).prodMk (hasFDerivAt_id x))).hasDerivAt using 1
  · rfl
  · simp

private theorem contDiffOn_iter_snoidalModDeriv (L : ℝ) (j r : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ deriv^[r] (fun y ↦ snoidalModDerivFun L j (p.1, y)) p.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  induction r with
  | zero => exact contDiffOn_snoidalModDerivFun L j
  | succ r ihr =>
    have hswap : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (fun q : ℝ × ℝ ↦
        deriv^[r] (fun y ↦ snoidalModDerivFun L j (q.2, y)) q.1) (Set.univ ×ˢ Set.Ioo 0 1) :=
      ihr.comp (contDiffOn_snd.prodMk contDiffOn_fst)
        (fun _ hq ↦ ⟨(Set.mem_prod.1 hq).2, trivial⟩)
    have hpart := hswap.fderiv_partial_of_isOpen (isOpen_univ.prod isOpen_Ioo)
    refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hpart.comp (contDiffOn_snd.prodMk contDiffOn_fst)
        (fun _ hp ↦ ⟨trivial, (Set.mem_prod.1 hp).1⟩))).congr fun p _ ↦ ?_
    rw [Function.iterate_succ_apply']; simp [fderiv_eq_smul_deriv]

private theorem hasDerivAt_iter_snoidalModDeriv_fst (L : ℝ) (j r : ℕ) {k : ℝ}
    (hk : k ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun s ↦ deriv^[r] (fun y ↦ snoidalModDerivFun L j (s, y)) x)
      (deriv^[r] (fun y ↦ snoidalModDerivFun L (j + 1) (k, y)) x) k := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  induction r generalizing x with
  | zero =>
    have hd := hasDerivAt_prod_fst ((contDiffOn_iter_snoidalModDeriv L j 0).contDiffAt
      (hopen.mem_nhds (x := (k, x)) ⟨hk, trivial⟩))
    dsimp only [Function.iterate_zero, id_eq, snoidalModDerivFun] at hd ⊢
    rw [fderiv_eq_smul_deriv, one_smul, hd.deriv]
    exact hd
  | succ r ihr =>
    have hF_r := contDiffOn_iter_snoidalModDeriv L j r
    have hF_df : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fderiv ℝ fun p : ℝ × ℝ ↦ deriv^[r] (fun y ↦ snoidalModDerivFun L j (p.1, y)) p.2)
        (Set.Ioo 0 1 ×ˢ Set.univ) :=
      hF_r.fderiv_of_isOpen hopen (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
    have h2nd := (hF_r.contDiffAt
      (hopen.mem_nhds (x := (k, x)) ⟨hk, trivial⟩)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    have hf_part (v : ℝ × ℝ) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦
        fderiv ℝ (fun q : ℝ × ℝ ↦ deriv^[r] (fun y ↦ snoidalModDerivFun L j (q.1, y)) q.2) p v)
        (k, x) :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffAt (k, x)
        (hF_df.contDiffAt (hopen.mem_nhds (x := (k, x)) ⟨hk, trivial⟩))
    have h_fderiv_apply (v w : ℝ × ℝ) :
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
            deriv^[r] (fun y ↦ snoidalModDerivFun L j (q.1, y)) q.2) p v) (k, x) w =
          fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦
            deriv^[r] (fun y ↦ snoidalModDerivFun L j (p.1, y)) p.2) (k, x) w v := by
      have hdf_at := ((hF_df.contDiffAt
        (hopen.mem_nhds (x := (k, x)) ⟨hk, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (k, x) hdf_at
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L w) hcomp.fderiv
    have h_dk : ∀ y : ℝ, deriv^[r] (fun z ↦ snoidalModDerivFun L (j + 1) (k, z)) y =
        fderiv ℝ (fun p : ℝ × ℝ ↦ deriv^[r] (fun z ↦ snoidalModDerivFun L j (p.1, z)) p.2)
          (k, y) (1, 0) := fun y ↦ by
      rw [← (ihr y).deriv,
        (hasDerivAt_prod_fst (hF_r.contDiffAt (hopen.mem_nhds (x := (k, y)) ⟨hk, trivial⟩))).deriv]
    have h_eq_val : deriv^[r + 1] (fun y ↦ snoidalModDerivFun L (j + 1) (k, y)) x =
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
          deriv^[r] (fun y ↦ snoidalModDerivFun L j (q.1, y)) q.2) p (0, 1)) (k, x) (1, 0) := by
      rw [Function.iterate_succ_apply',
        ((hasDerivAt_prod_snd (hf_part (1, 0))).congr_of_eventuallyEq
          (Eventually.of_forall h_dk)).deriv,
        h_fderiv_apply (1, 0) (0, 1), h_fderiv_apply (0, 1) (1, 0), h2nd]
    rw [h_eq_val]
    refine (hasDerivAt_prod_fst (hf_part (0, 1))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hk] with s hs
    rw [Function.iterate_succ_apply',
      (hasDerivAt_prod_snd (hF_r.contDiffAt
        (hopen.mem_nhds (x := (s, x)) ⟨hs, trivial⟩))).deriv]

private theorem contDiffOn_snoidalWaveHPer_raw (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun k : ℝ ↦ if hk : k ∈ Set.Ioo (0 : ℝ) 1 then
        smoothPeriodicToHPer L (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k)
          (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) m else 0)
      (Set.Ioo 0 1) := by
  classical
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  let H : ℕ → ℝ → HPer L m := fun j k ↦
    if hk : k ∈ Set.Ioo (0 : ℝ) 1 then
      smoothPeriodicToHPer L (fun x ↦ snoidalModDerivFun L j (k, x))
        ((contDiffOn_snoidalModDerivFun L j).comp_contDiff
          (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨hk, trivial⟩))
        (periodic_snoidalModDerivFun hL.out j hk) m
    else 0
  have hhasd : ∀ j : ℕ, ∀ k₀ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (H j) (H (j + 1) k₀) k₀ := by
    intro j k₀ hk₀
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    let r₀ : ℝ := min (k₀ / 2) ((1 - k₀) / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by linarith [hk₀.1]) (by linarith [hk₀.2])
    let K_box : Set (ℝ × ℝ) := Set.Icc (k₀ - r₀) (k₀ + r₀) ×ˢ Set.Icc 0 L
    have hK_sub : K_box ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ := fun p hp ↦ by
      have h1 : r₀ ≤ k₀ / 2 := min_le_left _ _
      have h2 : r₀ ≤ (1 - k₀) / 2 := min_le_right _ _
      exact ⟨⟨by linarith [hp.1.1, hk₀.1], by linarith [hp.1.2, hk₀.2]⟩, trivial⟩
    have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    let C_rad : ℝ := Real.sqrt ((2 : ℝ) ^ m * (2 * L))
    let C_scale : ℝ := C_rad + 1
    have hC_pos : 0 < C_scale := by
      dsimp only [C_scale]
      linarith [Real.sqrt_nonneg ((2 : ℝ) ^ m * (2 * L))]
    let η : ℝ := ε / C_scale
    have hη_pos : 0 < η := div_pos hε hC_pos
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.1
      (hK_cpt.uniformContinuousOn_of_continuous
        ((contDiffOn_snoidalModDerivFun L (j + 1)).continuousOn.mono hK_sub)) η hη_pos
    obtain ⟨δm, hδm_pos, hδm⟩ := Metric.uniformContinuousOn_iff.1
      (hK_cpt.uniformContinuousOn_of_continuous
        ((contDiffOn_iter_snoidalModDeriv L (j + 1) m).continuousOn.mono hK_sub)) η hη_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min r₀ (min δ₀ δm), lt_min hr₀_pos (lt_min hδ₀_pos hδm_pos), fun t ht ht0 ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
    have ht_r₀ : |t| < r₀ := by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)
    have hkt_box : k₀ + t ∈ Set.Icc (k₀ - r₀) (k₀ + r₀) := by
      rw [abs_lt] at ht_r₀; exact ⟨by linarith, by linarith⟩
    have hk₀_box : k₀ ∈ Set.Icc (k₀ - r₀) (k₀ + r₀) := ⟨by linarith, by linarith⟩
    have hkt_mem : k₀ + t ∈ Set.Ioo (0 : ℝ) 1 :=
      (hK_sub (Set.mk_mem_prod hkt_box ⟨le_rfl, hL.out.le⟩)).1
    let w : HPer L m := H j (k₀ + t) - H j k₀ - t • H (j + 1) k₀
    have hw_eq : t⁻¹ • (H j (k₀ + t) - H j k₀) - H (j + 1) k₀ = t⁻¹ • w := by
      dsimp only [w]
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [dist_eq_norm, hw_eq, norm_smul, Real.norm_eq_abs, abs_inv]
    let φ_err : ℝ → ℝ := fun x ↦
      snoidalModDerivFun L j (k₀ + t, x) - snoidalModDerivFun L j (k₀, x) -
        t * snoidalModDerivFun L (j + 1) (k₀, x)
    have hφ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ_err := by
      have mk_c (i : ℕ) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ snoidalModDerivFun L i (k, x)) :=
        (contDiffOn_snoidalModDerivFun L i).comp_contDiff
          (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨hk, trivial⟩)
      exact ((mk_c j hkt_mem).sub (mk_c j hk₀)).sub (contDiff_const.mul (mk_c (j + 1) hk₀))
    have hφ_per : Function.Periodic φ_err L := fun x ↦ by
      have hp1 := periodic_snoidalModDerivFun hL.out j hkt_mem x
      have hp2 := periodic_snoidalModDerivFun hL.out j hk₀ x
      have hp3 := periodic_snoidalModDerivFun hL.out (j + 1) hk₀ x
      dsimp only [φ_err] at hp1 hp2 hp3 ⊢
      rw [hp1, hp2, hp3]
    have hw_smooth : w = smoothPeriodicToHPer L φ_err hφ_diff hφ_per m := by
      apply PeriodicSobolev.ext; apply Lp.ext
      have hH_apply (i : ℕ) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
          H i k = smoothPeriodicToHPer L (fun x ↦ snoidalModDerivFun L i (k, x))
            ((contDiffOn_snoidalModDerivFun L i).comp_contDiff
              (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨hk, trivial⟩))
            (periodic_snoidalModDerivFun hL.out i hk) m := by
        dsimp only [H]; split_ifs; rfl
      dsimp only [w]
      rw [hH_apply j hkt_mem, hH_apply j hk₀, hH_apply (j + 1) hk₀,
        PeriodicSobolev.val_sub, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul]
      filter_upwards [Lp.coeFn_sub (E := ℝ) (p := 2) _ _, Lp.coeFn_sub (E := ℝ) (p := 2) _ _,
        Lp.coeFn_smul (E := ℝ) (p := 2) t _,
        smoothPeriodicToHPer_val_ae_eq _ _ (periodic_snoidalModDerivFun hL.out j hkt_mem) m,
        smoothPeriodicToHPer_val_ae_eq _ _ (periodic_snoidalModDerivFun hL.out j hk₀) m,
        smoothPeriodicToHPer_val_ae_eq _ _ (periodic_snoidalModDerivFun hL.out (j + 1) hk₀) m,
        smoothPeriodicToHPer_val_ae_eq φ_err hφ_diff hφ_per m] with
        z ls1 ls2 lsm h1 h2 h3 hφ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ls1 ls2 lsm ⊢
      rw [ls1, ls2, lsm, h1, h2, h3, hφ]
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
      have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
      rw [hz_eq, periodicLiftTorus_apply hL.out (periodic_snoidalModDerivFun hL.out j hkt_mem),
        periodicLiftTorus_apply hL.out (periodic_snoidalModDerivFun hL.out j hk₀),
        periodicLiftTorus_apply hL.out (periodic_snoidalModDerivFun hL.out (j + 1) hk₀),
        periodicLiftTorus_apply hL.out hφ_per]
    have hmvt (r : ℕ) (hG_unif : ∀ s ∈ Set.uIcc k₀ (k₀ + t), ∀ x ∈ Set.Icc 0 L,
        |deriv^[r] (fun y ↦ snoidalModDerivFun L (j + 1) (s, y)) x -
          deriv^[r] (fun y ↦ snoidalModDerivFun L (j + 1) (k₀, y)) x| < η)
        (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
        |deriv^[r] (fun y ↦ snoidalModDerivFun L j (k₀ + t, y)) x -
          deriv^[r] (fun y ↦ snoidalModDerivFun L j (k₀, y)) x -
          t * deriv^[r] (fun y ↦ snoidalModDerivFun L (j + 1) (k₀, y)) x| ≤ η * |t| := by
      let c_k₀ : ℝ := deriv^[r] (fun y ↦ snoidalModDerivFun L (j + 1) (k₀, y)) x
      let ψ : ℝ → ℝ := fun s ↦ deriv^[r] (fun y ↦ snoidalModDerivFun L j (s, y)) x - s * c_k₀
      have hm := (convex_uIcc k₀ (k₀ + t)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (fun s hs ↦ by
          have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 :=
            (hK_sub (a := (s, x)) ⟨Set.uIcc_subset_Icc hk₀_box hkt_box hs, hx⟩).1
          have hlin : HasDerivAt (fun y : ℝ ↦ y * c_k₀) c_k₀ s := by
            simpa using (hasDerivAt_id s).mul_const c_k₀
          exact ((hasDerivAt_iter_snoidalModDeriv_fst L j r hs_mem x).sub hlin).hasDerivWithinAt)
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hG_unif s hs x hx).le)
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
      have hsub_eq : ψ (k₀ + t) - ψ k₀ =
          deriv^[r] (fun y ↦ snoidalModDerivFun L j (k₀ + t, y)) x -
            deriv^[r] (fun y ↦ snoidalModDerivFun L j (k₀, y)) x -
            t * deriv^[r] (fun y ↦ snoidalModDerivFun L (j + 1) (k₀, y)) x := by
        dsimp only [ψ]; ring
      rwa [hsub_eq, add_sub_cancel_left] at hm
    have hs_dist {s : ℝ} (hs : s ∈ Set.uIcc k₀ (k₀ + t)) : |s - k₀| ≤ |t| := by
      rw [Set.uIcc] at hs; rw [abs_le]
      rcases le_total k₀ (k₀ + t) with ht_nn | ht_np
      · rw [min_eq_left ht_nn, max_eq_right ht_nn] at hs
        rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [min_eq_right ht_np, max_eq_left ht_np] at hs
        rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hunif_of_delta {G : ℝ × ℝ → ℝ} {δ : ℝ} (hδ_le : min δ₀ δm ≤ δ)
        (hδ : ∀ p ∈ K_box, ∀ q ∈ K_box, dist p q < δ → dist (G p) (G q) < η) :
        ∀ s ∈ Set.uIcc k₀ (k₀ + t), ∀ x ∈ Set.Icc 0 L, |G (s, x) - G (k₀, x)| < η := by
      intro s hs x hx
      refine hδ (s, x) ⟨Set.uIcc_subset_Icc hk₀_box hkt_box hs, hx⟩
        (k₀, x) ⟨hk₀_box, hx⟩ ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      exact lt_of_le_of_lt (hs_dist hs) (by
        have := lt_of_lt_of_le ht (le_trans (min_le_right _ _) hδ_le)
        simpa [Real.dist_eq] using this)
    have h_deriv_φ (r : ℕ) (x : ℝ) :
        deriv^[r] φ_err x =
          deriv^[r] (fun y ↦ snoidalModDerivFun L j (k₀ + t, y)) x -
            deriv^[r] (fun y ↦ snoidalModDerivFun L j (k₀, y)) x -
            t * deriv^[r] (fun y ↦ snoidalModDerivFun L (j + 1) (k₀, y)) x := by
      induction r generalizing x with
      | zero => rfl
      | succ r ihr =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', Function.iterate_succ_apply', funext ihr]
        have mk_d (i : ℕ) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
            DifferentiableAt ℝ (fun y ↦ deriv^[r] (fun z ↦ snoidalModDerivFun L i (k, z)) y) x :=
          (((contDiffOn_iter_snoidalModDeriv L i r).contDiffAt
            (hopen.mem_nhds (x := (k, x)) ⟨hk, trivial⟩)).comp x
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        exact (((mk_d j hkt_mem).hasDerivAt.sub (mk_d j hk₀).hasDerivAt).sub
          ((mk_d (j + 1) hk₀).hasDerivAt.const_mul t)).deriv
    have hint0_le : ∫ x in (0 : ℝ)..L, φ_err x ^ 2 ≤ (η * |t|) ^ 2 * L := by
      have hle : (∫ x in (0 : ℝ)..L, φ_err x ^ 2) ≤ ∫ _ in (0 : ℝ)..L, (η * |t|) ^ 2 :=
        intervalIntegral.integral_mono_on hL.out.le
          ((hφ_diff.continuous.pow 2).intervalIntegrable 0 L) intervalIntegrable_const
          fun x hx ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hmvt 0 (hunif_of_delta (min_le_left _ _) hδ₀) x hx) 2
      simpa [smul_eq_mul, mul_comm] using hle
    have hintm_le : ∫ x in (0 : ℝ)..L, (deriv^[m] φ_err x) ^ 2 ≤ (η * |t|) ^ 2 * L := by
      have hle : (∫ x in (0 : ℝ)..L, (deriv^[m] φ_err x) ^ 2) ≤
          ∫ _ in (0 : ℝ)..L, (η * |t|) ^ 2 :=
        intervalIntegral.integral_mono_on hL.out.le
          (((hφ_diff.iterate_deriv m).continuous.pow 2).intervalIntegrable 0 L)
          intervalIntegrable_const fun x hx ↦ by
            rw [h_deriv_φ m x, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hmvt m (hunif_of_delta (min_le_right _ _) hδm) x hx) 2
      simpa [smul_eq_mul, mul_comm] using hle
    have hw_norm_sq : ‖w‖ ^ 2 ≤ (C_rad * η * |t|) ^ 2 := by
      rw [hw_smooth]
      have h1 := norm_smoothPeriodicToHPer_sq_le hφ_diff hφ_per m
      have hL0 : 0 ≤ L := hL.out.le
      have h2 : (2 : ℝ) ^ m * ((∫ x in (0 : ℝ)..L, φ_err x ^ 2) +
          ∫ x in (0 : ℝ)..L, (deriv^[m] φ_err x) ^ 2) ≤ (2 : ℝ) ^ m * (2 * L) * (η * |t|) ^ 2 := by
        have : 0 ≤ (2 : ℝ) ^ m := by positivity
        nlinarith
      have h3 : (2 : ℝ) ^ m * (2 * L) = C_rad ^ 2 := by
        dsimp only [C_rad]
        exact (Real.sq_sqrt (by positivity)).symm
      rw [h3] at h2
      have h4 : C_rad ^ 2 * (η * |t|) ^ 2 = (C_rad * η * |t|) ^ 2 := by ring
      linarith
    have hw_norm : ‖w‖ ≤ C_rad * η * |t| := by
      have hrad_nn : 0 ≤ C_rad := Real.sqrt_nonneg _
      nlinarith [norm_nonneg w, show 0 ≤ C_rad * η * |t| by positivity]
    have hrad_lt : C_rad < C_scale := by dsimp only [C_scale]; linarith
    calc |t|⁻¹ * ‖w‖ ≤ |t|⁻¹ * (C_rad * η * |t|) :=
          mul_le_mul_of_nonneg_left hw_norm (by positivity)
      _ = C_rad * η := by
          rw [mul_comm (C_rad * η) |t|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 ht0), one_mul]
      _ < C_scale * η := mul_lt_mul_of_pos_right hrad_lt hη_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hnat : ∀ n : ℕ, ContDiffOn ℝ (n : WithTop ℕ∞) (H 0) (Set.Ioo 0 1) := by
    intro n
    have hall : ∀ j : ℕ, ContDiffOn ℝ (n : WithTop ℕ∞) (H j) (Set.Ioo 0 1) := by
      induction n with
      | zero => intro j; rw [Nat.cast_zero, contDiffOn_zero]
                exact fun k hk ↦ (hhasd j k hk).continuousAt.continuousWithinAt
      | succ n ih =>
        intro j; rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        exact ⟨fun k hk ↦ (hhasd j k hk).differentiableAt.differentiableWithinAt,
          fun h ↦ absurd h (by simp), (ih (j + 1)).congr fun k hk ↦ (hhasd j k hk).deriv⟩
    exact hall 0
  rw [contDiffOn_infty]
  exact hnat

/-- Repaired wave-speed domain for Proposition 3.1 (`\label{prop.WS}`, Equation
`\eqref{curveeqSG1}`):
$$\{c \in (-1, 1) \mid 1 - c^2 < \frac{L^2}{4\pi^2}\} =
\left(-1, -\sqrt{1 - \frac{L^2}{4\pi^2}}\right) \cup
\left(\sqrt{1 - \frac{L^2}{4\pi^2}}, 1\right).$$ -/
def snoidalSpeedDomain (L : ℝ) : Set ℝ :=
  {c : ℝ | c ∈ Set.Ioo (-1 : ℝ) 1 ∧ 1 - c ^ 2 < L ^ 2 / (4 * Real.pi ^ 2)}

/-- Equivalence between `snoidalSpeedDomain L` and the union of two symmetric subintervals
$(-1, -\sqrt{1 - L^2/(4\pi^2)}) \cup (\sqrt{1 - L^2/(4\pi^2)}, 1)$. -/
theorem mem_snoidalSpeedDomain_iff {L : ℝ} (hL : 0 < L) (hL2pi : L < 2 * Real.pi) (c : ℝ) :
    c ∈ snoidalSpeedDomain L ↔
      c ∈ Set.Ioo (-1 : ℝ) (-Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2))) ∪
        Set.Ioo (Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2))) 1 := by
  have hL_ratio : 0 < L ^ 2 / (4 * Real.pi ^ 2) ∧ L ^ 2 / (4 * Real.pi ^ 2) < 1 := by
    refine ⟨div_pos (sq_pos_of_pos hL) (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]; nlinarith [Real.pi_pos]
  let r : ℝ := Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2))
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr_sq : r ^ 2 = 1 - L ^ 2 / (4 * Real.pi ^ 2) := Real.sq_sqrt (by linarith)
  have hr_lt1 : r < 1 := by nlinarith
  simp only [snoidalSpeedDomain, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hspeed⟩
    have hcsq : r ^ 2 < c ^ 2 := by linarith
    rcases le_or_gt 0 c with hc0 | hc0
    · right; exact ⟨by nlinarith, hc2⟩
    · left; exact ⟨hc1, by nlinarith⟩
  · rintro (⟨hc1, hcr⟩ | ⟨hcr, hc2⟩)
    · refine ⟨⟨hc1, by linarith⟩, ?_⟩; nlinarith
    · refine ⟨⟨by linarith, hc2⟩, ?_⟩; nlinarith

/-- Smooth curve $c \mapsto h_c \in H^m_{\mathrm{per}, m}([0, L])$ on `snoidalSpeedDomain L`
(`Proposition 3.1`, `\label{prop.WS}`). -/
def snoidalWaveCurve (L : ℝ) [hL : Fact (0 < L)] (_hL2pi : L < 2 * Real.pi) (m : ℕ)
    (c : ℝ) : HPerM L m := by
  classical
  exact if hc : c ∈ snoidalSpeedDomain L then
    have hω : 1 - c ^ 2 ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2)) :=
      ⟨by nlinarith [hc.1.1, hc.1.2], hc.2⟩
    snoidalWaveHPer L (snoidalModulusOfSpeedSq L (1 - c ^ 2))
      (snoidalModulusOfSpeedSq_spec hL.out hω).1 m
  else 0

/-- **Proposition 3.1 (`\label{prop.WS}`, lines 603–616, with repaired wave-speed domain)**:
for fixed $L \in (0, 2\pi)$, the map $c \mapsto h_c \in H^m_{\mathrm{per}, m}([0, L])$ is $C^\infty$
on `snoidalSpeedDomain L` and solves $-\omega(c) h_c'' - h_c + h_c^3 = 0$ with
$\omega(c) = 1 - c^2$. -/
theorem prop_WS {L : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi) (m : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (snoidalWaveCurve L hL2pi m) (snoidalSpeedDomain L) ∧
      ∀ c ∈ snoidalSpeedDomain L,
        ∃ hk : snoidalModulusOfSpeedSq L (1 - c ^ 2) ∈ Set.Ioo 0 1,
          snoidalWaveCurve L hL2pi m c =
            snoidalWaveHPer L (snoidalModulusOfSpeedSq L (1 - c ^ 2)) hk m ∧
          ∀ x : ℝ, -(1 - c ^ 2) *
              deriv (deriv (snoidalWaveFun L (snoidalModulusOfSpeedSq L (1 - c ^ 2)))) x -
              snoidalWaveFun L (snoidalModulusOfSpeedSq L (1 - c ^ 2)) x +
              snoidalWaveFun L (snoidalModulusOfSpeedSq L (1 - c ^ 2)) x ^ 3 = 0 := by
  classical
  refine ⟨?_, fun c hc ↦ ?_⟩
  · let projCLM : HPer L m →L[ℝ] HPerM L m :=
      (periodicFluctProj 1 L m).codRestrict (periodicZeroMeanSubspace 1 L m)
        (fun u ↦ (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_periodicFluctProj u))
    have hspeed_maps : Set.MapsTo (fun c : ℝ ↦ 1 - c ^ 2) (snoidalSpeedDomain L)
        (Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))) := fun _ hc ↦
      ⟨by nlinarith [hc.1.1, hc.1.2], hc.2⟩
    have hmod_maps : Set.MapsTo (snoidalModulusOfSpeedSq L)
        (Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2))) (Set.Ioo 0 1) := fun _ hω ↦
      (snoidalModulusOfSpeedSq_spec hL.out hω).1
    have hcomp := projCLM.contDiff.comp_contDiffOn
      ((contDiffOn_snoidalWaveHPer_raw L m).comp
        ((contDiffOn_snoidalModulusOfSpeedSq hL.out).comp
          (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn hspeed_maps)
        (hmod_maps.comp hspeed_maps))
    refine hcomp.congr fun c hc ↦ ?_
    have hk := (snoidalModulusOfSpeedSq_spec hL.out (hspeed_maps hc)).1
    have hcurve_hc : snoidalWaveCurve L hL2pi m c =
        snoidalWaveHPer L (snoidalModulusOfSpeedSq L (1 - c ^ 2)) hk m := by
      dsimp only [snoidalWaveCurve]; split_ifs; rfl
    dsimp only [Function.comp_apply, id_eq]
    rw [hcurve_hc]
    split_ifs with hk'
    · ext1
      dsimp only [projCLM]
      rw [ContinuousLinearMap.coe_codRestrict_apply, ← snoidalWaveHPer_coe (L := L) hk m]
      exact (periodicFluctProj_eq_self_of_zeroMean
        ((mem_periodicZeroMeanSubspace_iff _).1 (snoidalWaveHPer L _ hk m).2)).symm
    · exact absurd hk hk'
  · have hω : 1 - c ^ 2 ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2)) :=
      ⟨by nlinarith [hc.1.1, hc.1.2], hc.2⟩
    have hspec := snoidalModulusOfSpeedSq_spec hL.out hω
    have hcurve_c : snoidalWaveCurve L hL2pi m c =
        snoidalWaveHPer L (snoidalModulusOfSpeedSq L (1 - c ^ 2)) hspec.1 m := by
      dsimp only [snoidalWaveCurve]; split_ifs; rfl
    refine ⟨hspec.1, hcurve_c, fun x ↦ ?_⟩
    have hode := snoidalWave_solves_ode hL.out hspec.1 x
    rwa [hspec.2] at hode

end PropositionWS

/-! ### 2. Coercivity on Odd Periodic Sobolev Spaces (Remark 1.4, `\label{gwpstab}`,
`\eqref{positiveL123}`, lines 276–282) -/

section OddCoercivity

/-- **Remark 1.4 (`\label{gwpstab}`, `\eqref{positiveL123}`, lines 276–282)**: for stationary
waves ($c = 0$, $\omega = 1$) and $L \in (0, 2\pi)$, the linearized operator $\mathcal{L}$
restricted to odd periodic functions $H^2_{\mathrm{per}, \mathrm{odd}}([0, L]) \times
H^1_{\mathrm{per}, \mathrm{odd}}([0, L])$ is strictly coercive:
$$\langle \mathcal{L}(p, q), (p, q) \rangle_{L^2_{\mathrm{per}}} \ge
C \|(p, q)\|_{L^2_{\mathrm{per}}}^2.$$ -/
theorem gwpstab_odd_coercivity {L k : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (hk : k ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ pq : HPerOdd L 2 × HPerOdd L 1,
      C * (‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        l2Inner L (linearizedOpL L 0 (snoidalWaveCont L k hk) (pq.1.1, pq.2.1)).1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (linearizedOpL L 0 (snoidalWaveCont L k hk) (pq.1.1, pq.2.1)).2
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1) := by
  let c₁ : ℝ := (2 * Real.pi / L) ^ 2 - 1
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have hgt : 1 < 2 * Real.pi / L := (one_lt_div hL.out).2 hL2pi
    nlinarith
  refine ⟨min c₁ 1, lt_min hc₁ zero_lt_one, fun pq ↦ ?_⟩
  let p := pq.1.1
  let q := pq.2.1
  have hp_zm : PeriodicSobolev.toLower (by omega : 1 ≤ 2) p ∈
      periodicZeroMeanSubspace 1 L 1 := by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.val_toLower]
    exact (mem_HPerOdd_iff p).1 pq.1.2 0
  have hpw := poincare_wirtinger_dx ⟨PeriodicSobolev.toLower (by omega : 1 ≤ 2) p, hp_zm⟩
  have hdx_eq : PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p)) =
      PeriodicSobolev.toL2 (dxCLM L 1 p) := by
    simp only [PeriodicSobolev.toL2_apply]
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · simp only [torusCosCoeff_dxCLM, PeriodicSobolev.val_toLower]
    · simp only [torusSinCoeff_dxCLM, PeriodicSobolev.val_toLower]
  rw [hdx_eq, PeriodicSobolev.toL2_toLower] at hpw
  have hgap_p : c₁ * ‖PeriodicSobolev.toL2 p‖ ^ 2 ≤
      ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 - ‖PeriodicSobolev.toL2 p‖ ^ 2 := by
    dsimp only [c₁]
    have hpi : 0 < 2 * Real.pi / L := div_pos (by positivity) hL.out
    have hsq : (2 * Real.pi / L) ^ 2 * (L / (2 * Real.pi)) ^ 2 = 1 := by
      field_simp [hL.out.ne', Real.pi_ne_zero]
    nlinarith [sq_nonneg ‖PeriodicSobolev.toL2 p‖, sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖]
  have hfirst : ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 - ‖PeriodicSobolev.toL2 p‖ ^ 2 ≤
      l2Inner L (linearizedOpL L 0 (snoidalWaveCont L k hk) (p, q)).1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) := by
    rw [linearizedOpL_apply, zero_smul, add_zero, l2Inner_def, real_inner_comm, L2.inner_def]
    conv_rhs => rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
    have hae := linearizedOpL1_val_ae_eq (ω := 1) (snoidalWaveCont L k hk) p
    have h_int : ∫ a, ((linearizedOpL1 L 1 (snoidalWaveCont L k hk) p).val :
          UnitAddTorus (Fin 1) → ℝ) a *
        ((PeriodicSobolev.toLower (by omega : 0 ≤ 2) p).val : UnitAddTorus (Fin 1) → ℝ) a
        ∂(periodicBoxMeasure 1 L) =
        ∫ a, (-(dxCLM L 0 (dxCLM L 1 p)).val a * (p.val : UnitAddTorus (Fin 1) → ℝ) a -
          (p.val : UnitAddTorus (Fin 1) → ℝ) a * (p.val : UnitAddTorus (Fin 1) → ℝ) a +
          3 * (snoidalWaveCont L k hk a) ^ 2 * (p.val : UnitAddTorus (Fin 1) → ℝ) a ^ 2)
          ∂(periodicBoxMeasure 1 L) := by
      refine integral_congr_ae (hae.mono fun a ha ↦ ?_)
      simp only [PeriodicSobolev.val_toLower] at ha ⊢; rw [ha]; ring
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h_int]
    have hi1 : Integrable (fun a : UnitAddTorus (Fin 1) ↦
        -(dxCLM L 0 (dxCLM L 1 p)).val a * (p.val : UnitAddTorus (Fin 1) → ℝ) a)
        (periodicBoxMeasure 1 L) :=
      ((Lp.memLp (dxCLM L 0 (dxCLM L 1 p)).val).neg.mul (Lp.memLp p.val)).integrable le_rfl
    have hi2 : Integrable (fun a : UnitAddTorus (Fin 1) ↦
        (p.val : UnitAddTorus (Fin 1) → ℝ) a * (p.val : UnitAddTorus (Fin 1) → ℝ) a)
        (periodicBoxMeasure 1 L) :=
      ((Lp.memLp p.val).mul (Lp.memLp p.val)).integrable le_rfl
    have hi3 : Integrable (fun a : UnitAddTorus (Fin 1) ↦
        3 * (snoidalWaveCont L k hk a) ^ 2 * (p.val : UnitAddTorus (Fin 1) → ℝ) a ^ 2)
        (periodicBoxMeasure 1 L) := by
      have hsq_mem : MemLp (fun a : UnitAddTorus (Fin 1) ↦
          (p.val : UnitAddTorus (Fin 1) → ℝ) a ^ 2) 1 (periodicBoxMeasure 1 L) := by
        have hmul : MemLp (↑p.val * ↑p.val : UnitAddTorus (Fin 1) → ℝ) 1
            (periodicBoxMeasure 1 L) :=
          (Lp.memLp p.val).mul (Lp.memLp p.val)
        convert hmul using 1
        funext a; exact sq _
      exact (hsq_mem.integrable le_rfl).bdd_mul
        (by fun_prop : Continuous fun a ↦ 3 * (snoidalWaveCont L k hk a) ^ 2).aestronglyMeasurable
        (ae_of_all _ fun a ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs (snoidalWaveCont L k hk a)]
          exact mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2
              (ContinuousMap.norm_coe_le_norm (snoidalWaveCont L k hk) a)) (by norm_num))
    have hsub : Integrable (fun a : UnitAddTorus (Fin 1) ↦
        -(dxCLM L 0 (dxCLM L 1 p)).val a * (p.val : UnitAddTorus (Fin 1) → ℝ) a -
          (p.val : UnitAddTorus (Fin 1) → ℝ) a * (p.val : UnitAddTorus (Fin 1) → ℝ) a)
        (periodicBoxMeasure 1 L) := hi1.sub hi2
    rw [integral_add hsub hi3, integral_sub hi1 hi2]
    have hpot_nonneg : 0 ≤ ∫ a, 3 * (snoidalWaveCont L k hk a) ^ 2 *
        (p.val : UnitAddTorus (Fin 1) → ℝ) a ^ 2 ∂(periodicBoxMeasure 1 L) :=
      integral_nonneg fun a ↦ by positivity
    have h1_eq : ∫ a, -(dxCLM L 0 (dxCLM L 1 p)).val a * (p.val : UnitAddTorus (Fin 1) → ℝ) a
        ∂(periodicBoxMeasure 1 L) = ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 := by
      have hskew := inner_toL2_dxCLM_skew (dxCLM L 1 p)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p)
      rw [hdx_eq, real_inner_self_eq_norm_sq] at hskew
      conv_lhs at hskew =>
        rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
      simp only [RCLike.inner_apply, conj_trivial, PeriodicSobolev.val_toLower] at hskew
      rw [integral_congr_ae (ae_of_all _ fun a ↦ mul_comm _ _)] at hskew
      have hneg_int : ∫ a, -(dxCLM L 0 (dxCLM L 1 p)).val a * (p.val : UnitAddTorus (Fin 1) → ℝ) a
          ∂(periodicBoxMeasure 1 L) =
          -(∫ a, (dxCLM L 0 (dxCLM L 1 p)).val a * (p.val : UnitAddTorus (Fin 1) → ℝ) a
          ∂(periodicBoxMeasure 1 L)) := by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun a ↦ by ring)
      linarith
    have h2_eq : ∫ a, (p.val : UnitAddTorus (Fin 1) → ℝ) a * (p.val : UnitAddTorus (Fin 1) → ℝ) a
        ∂(periodicBoxMeasure 1 L) = ‖PeriodicSobolev.toL2 p‖ ^ 2 := by
      rw [PeriodicSobolev.toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [RCLike.inner_apply, conj_trivial]
    linarith
  have hsecond : l2Inner L (linearizedOpL L 0 (snoidalWaveCont L k hk) (p, q)).2
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) q) = ‖PeriodicSobolev.toL2 q‖ ^ 2 := by
    have h2 := congrArg Prod.snd (linearizedOpL_apply 0 (snoidalWaveCont L k hk) (p, q))
    dsimp only at h2
    rw [h2, neg_zero, zero_smul, zero_add, l2Inner_def,
      PeriodicSobolev.toL2_toLower, real_inner_self_eq_norm_sq]
  have hmin1 : min c₁ 1 ≤ c₁ := min_le_left _ _
  have hmin2 : min c₁ 1 ≤ 1 := min_le_right _ _
  nlinarith [sq_nonneg ‖PeriodicSobolev.toL2 p‖, sq_nonneg ‖PeriodicSobolev.toL2 q‖]

end OddCoercivity

/-! ### 3. Kink and Anti-Kink Solitary Wave Solutions (Remark 3.2, `\label{kink1}`,
lines 623–629) -/

section KinkWave

/-- Kink solitary traveling wave `\eqref{Sol1}` / `\eqref{kink1}`:
$$h_+(y) = \tanh\!\left(\frac{y}{\sqrt{2(1 - c^2)}}\right).$$ -/
def kinkWaveFun (c y : ℝ) : ℝ :=
  Real.tanh (y / Real.sqrt (2 * (1 - c ^ 2)))

/-- Anti-kink solitary traveling wave (Remark 3.2, line 628):
$$h_-(y) = -\tanh\!\left(\frac{y}{\sqrt{2(1 - c^2)}}\right).$$ -/
def antiKinkWaveFun (c y : ℝ) : ℝ :=
  -Real.tanh (y / Real.sqrt (2 * (1 - c ^ 2)))

/-- Smoothness ($C^\infty$) of `kinkWaveFun c` on $\mathbb{R}$. -/
theorem contDiff_kinkWaveFun (c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kinkWaveFun c) :=
  Real.contDiff_tanh.comp (contDiff_id.div_const _)

/-- **Remark 3.2 (`\label{kink1}`, lines 623–629)**: for $0 < |c| < 1$ and $\omega = 1 - c^2$,
both the kink $h_+(y) = \tanh(y / \sqrt{2\omega})$ and anti-kink
$h_-(y) = -\tanh(y / \sqrt{2\omega})$ solve $-\omega h_{\pm}''(y) - h_{\pm}(y) + h_{\pm}(y)^3 = 0$
for all $y \in \mathbb{R}$. -/
theorem kink_wave_solves_ode {c : ℝ} (_hc0 : 0 < |c|) (hc1 : |c| < 1) (y : ℝ) :
    (-(1 - c ^ 2) * deriv (deriv (kinkWaveFun c)) y - kinkWaveFun c y + kinkWaveFun c y ^ 3 = 0) ∧
    (-(1 - c ^ 2) * deriv (deriv (antiKinkWaveFun c)) y -
      antiKinkWaveFun c y + antiKinkWaveFun c y ^ 3 = 0) := by
  have hω_pos : 0 < 1 - c ^ 2 := by nlinarith [sq_abs c]
  let α : ℝ := (Real.sqrt (2 * (1 - c ^ 2)))⁻¹
  have hα_sq : α ^ 2 = (2 * (1 - c ^ 2))⁻¹ := by
    dsimp only [α]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hderiv1 : deriv (kinkWaveFun c) = fun t ↦ α * (1 - Real.tanh (α * t) ^ 2) := by
    ext t
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    have ht := (Real.hasDerivAt_tanh (α * t)).comp t hlin
    have heq : (Real.tanh ∘ HMul.hMul α) = kinkWaveFun c :=
      funext fun s ↦ by simp [kinkWaveFun, α, div_eq_inv_mul]
    rw [← heq, ht.deriv, Real.one_sub_tanh_sq (α * t), one_div]; ring
  have hderiv2 : deriv (deriv (kinkWaveFun c)) y =
      -2 * α ^ 2 * Real.tanh (α * y) * (1 - Real.tanh (α * y) ^ 2) := by
    rw [hderiv1]
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α y := by simpa using (hasDerivAt_id y).const_mul α
    have ht := (Real.hasDerivAt_tanh (α * y)).comp y hlin
    have ht_sq : HasDerivAt (fun t ↦ Real.tanh (α * t) ^ 2)
        (2 * Real.tanh (α * y) * (1 / Real.cosh (α * y) ^ 2 * α)) y := by
      have hsq : (fun t ↦ Real.tanh (α * t) ^ 2) =
          (Real.tanh ∘ HMul.hMul α) * (Real.tanh ∘ HMul.hMul α) :=
        funext fun t ↦ sq _
      rw [hsq]
      convert ht.mul ht using 1
      dsimp only [Function.comp_apply]; ring
    rw [((ht_sq.const_sub 1).const_mul α).deriv, Real.one_sub_tanh_sq (α * y), one_div]; ring
  have hkink_plus : -(1 - c ^ 2) * deriv (deriv (kinkWaveFun c)) y -
      kinkWaveFun c y + kinkWaveFun c y ^ 3 = 0 := by
    rw [hderiv2]
    have hval : kinkWaveFun c y = Real.tanh (α * y) := by simp [kinkWaveFun, α, div_eq_inv_mul]
    rw [hval, hα_sq]; field_simp [hω_pos.ne']; ring
  have hanti_eq : antiKinkWaveFun c = fun t ↦ -kinkWaveFun c t := rfl
  have hkink_minus : -(1 - c ^ 2) * deriv (deriv (antiKinkWaveFun c)) y -
      antiKinkWaveFun c y + antiKinkWaveFun c y ^ 3 = 0 := by
    rw [hanti_eq]
    have hd1 : deriv (fun t ↦ -kinkWaveFun c t) = fun t ↦ -deriv (kinkWaveFun c) t :=
      funext fun t ↦ deriv.neg (f := kinkWaveFun c) (x := t)
    have hd2 : deriv (fun t ↦ -deriv (kinkWaveFun c) t) y = -deriv (deriv (kinkWaveFun c)) y :=
      deriv.neg (f := deriv (kinkWaveFun c)) (x := y)
    rw [hd1, hd2]; linarith
  exact ⟨hkink_plus, hkink_minus⟩

end KinkWave

end Papers.arxiv_2506_05547
