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

public import Papers.arxiv_2506_05547.SnoidalCurve
public import Papers.arxiv_2506_05547.StabilityAction
public import Papers.arxiv_2506_05547.Translation

import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
import PaperLib.Analysis.PDE.StabilityMultiSolitons.OrbitalStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Orbital Stability of Periodic Snoidal Waves for the $\phi^4$-Equation (`arXiv:2506.05547`)

This module completes the formalization of Section 1 and Section 4 of
`klein-gordon-cubic4.tex` under standard Lean axioms:

1. Exact Taylor expansion of the action functional $\mathcal{G}_c = \mathcal{E} - c\mathcal{F}$
   around $(h, c h')$ (`actionFunctional_snoidalWave_sub`) together with quadratic and polynomial
   remainder bounds (`actionFunctional_snoidalWave_taylor_lower`,
   `actionFunctional_snoidalWave_taylor_upper`).
2. Orbit isotropy (`snoidalWave_shift_eq_self_iff`), global $L^2$-minimization phase modulation,
   and tubular coercivity of $\mathcal{G}_c$ on a neighborhood of the translation orbit of
   $(h, c h')$ (`tubular_action_coercive`).
3. Orbital stability of periodic snoidal waves in
   $Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$
   (`stabthm_of_modulus`, Theorem 1.1 `\label{stabthm}`), and Proposition 4.2 (`\label{propstab}`)
   combining `\eqref{positiveL12}`, Theorem `\ref{stabthm}`, and $d''(c) < 0$.

## Main declarations

* `Papers.«arxiv-2506.05547».actionFunctional_snoidalWave_sub`,
  `actionFunctional_snoidalWave_taylor_lower`, `actionFunctional_snoidalWave_taylor_upper`: exact
  Taylor formula around $(h, c h')$ and upper/lower remainder bounds.
* `Papers.«arxiv-2506.05547».snoidalWave_shift_eq_self_iff`, `tubular_action_coercive`: orbit
  isotropy on $[0, L]$ and Weinstein–Lyapunov tubular coercivity of $\mathcal{G}_c$.
* `Papers.«arxiv-2506.05547».stabthm_of_modulus`, `snoidalWaveSpeedSq_mem_iff_snoidalSpeedDomain`,
  `stabthm`, `propstab`: Theorem 1.1 (`\label{stabthm}`) and Proposition 4.2 (`\label{propstab}`).

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 1, Theorem 1.1 (`\label{stabthm}`, lines 217–219): `stabthm_of_modulus`, `stabthm`.
  * Section 4 (`\label{section5}`, lines 791–866), Proposition 4.2 (`\label{propstab}`,
    `\eqref{positiveL12}`, lines 817–866): `propstab`, `tubular_action_coercive`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Exact Action Taylor Expansion around $(h, c h')$ and Remainder Bounds -/

section ActionTaylor

/-- Exact Taylor expansion of the action functional $\mathcal{G}_c$ around a snoidal wave
$(h, c h')$ when $1 - c^2 = \mathrm{snoidalWaveSpeedSq}\ L\ k$:
$$\mathcal{G}_c(h + p, c h' + q) - \mathcal{G}_c(h, c h') =
\frac{1}{2} Q_{\mathcal{L}_\Pi}(p, q) + \int_0^L h\, p^3\,dx + \frac{1}{4}\int_0^L p^4\,dx.$$ -/
theorem actionFunctional_snoidalWave_sub {L k c : ℝ} [Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1)
    (hω : snoidalWaveSpeedSq L k = 1 - c ^ 2) (p : HPer L 1) (q : L2Per L) :
    let h₁ := (snoidalWaveHPer L k hk 1).1
    let hCont := snoidalWaveCont L k hk
    let pCont := contRepOfH1 L p
    actionFunctional L c (h₁ + p, c • dxCLM L 0 h₁ + q) -
        actionFunctional L c (h₁, c • dxCLM L 0 h₁) =
      (1 / 2 : ℝ) * quadFormLPi L c hCont (p, q) +
        ∫ z, hCont z * pCont z ^ 3 ∂(periodicBoxMeasure 1 L) +
        (1 / 4 : ℝ) * ∫ z, pCont z ^ 4 ∂(periodicBoxMeasure 1 L) := by
  intro h₁ hCont pCont
  have hdx : ‖PeriodicSobolev.toL2 (dxCLM L 0 (h₁ + p))‖ ^ 2 -
      ‖PeriodicSobolev.toL2 (dxCLM L 0 h₁)‖ ^ 2 =
      2 * l2Inner L (dxCLM L 0 h₁) (dxCLM L 0 p) + ‖PeriodicSobolev.toL2 (dxCLM L 0 p)‖ ^ 2 := by
    rw [map_add, map_add, norm_add_sq_real, l2Inner_def]; ring
  have hv : ‖PeriodicSobolev.toL2 (c • dxCLM L 0 h₁ + q)‖ ^ 2 -
      ‖PeriodicSobolev.toL2 (c • dxCLM L 0 h₁)‖ ^ 2 =
      2 * c * l2Inner L (dxCLM L 0 h₁) q + ‖PeriodicSobolev.toL2 q‖ ^ 2 := by
    rw [map_add, map_smul, norm_add_sq_real, real_inner_smul_left, l2Inner_def]; ring
  have hlow : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (h₁ + p))‖ ^ 2 -
      ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) h₁)‖ ^ 2 =
      2 * l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) h₁)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p) +
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p)‖ ^ 2 := by
    rw [map_add, map_add, norm_add_sq_real, l2Inner_def]; ring
  have hmom : momentumFunctional L (h₁ + p, c • dxCLM L 0 h₁ + q) -
      momentumFunctional L (h₁, c • dxCLM L 0 h₁) =
      c * l2Inner L (dxCLM L 0 h₁) (dxCLM L 0 p) + l2Inner L (dxCLM L 0 h₁) q +
        l2Inner L (dxCLM L 0 p) q := by
    simp only [momentumFunctional_def, l2Inner_def, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_right]
    rw [real_inner_comm (PeriodicSobolev.toL2 (dxCLM L 0 p)) (PeriodicSobolev.toL2 (dxCLM L 0 h₁))]
    ring
  have hl4_hp : l4Integral L (h₁ + p) =
      ∫ z, (hCont z + pCont z) ^ 4 ∂(periodicBoxMeasure 1 L) := by
    rw [l4Integral_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add h₁.val p.val, snoidalWaveHPer_val_ae_eq (L := L) hk 1,
      (contRepOfH1_ae_eq_and_bound p).1] with z hadd hh hp
    rw [PeriodicSobolev.val_add, hadd, Pi.add_apply]
    have hh' : (h₁.val : UnitAddTorus (Fin 1) → ℝ) z = hCont z := hh
    rw [hh', hp]
  have hl4_h : l4Integral L h₁ = ∫ z, hCont z ^ 4 ∂(periodicBoxMeasure 1 L) := by
    rw [l4Integral_def]
    refine integral_congr_ae ?_
    filter_upwards [snoidalWaveHPer_val_ae_eq (L := L) hk 1] with z hh
    exact congrArg (· ^ 4) hh
  have hic (i j : ℕ) : Integrable (fun z : UnitAddTorus (Fin 1) ↦ hCont z ^ i * pCont z ^ j)
      (periodicBoxMeasure 1 L) :=
    ((hCont.continuous.pow i).mul (pCont.continuous.pow j)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_expand : ∫ z, (hCont z + pCont z) ^ 4 ∂(periodicBoxMeasure 1 L) =
      ∫ z, hCont z ^ 4 ∂(periodicBoxMeasure 1 L) +
      4 * ∫ z, hCont z ^ 3 * pCont z ∂(periodicBoxMeasure 1 L) +
      6 * ∫ z, hCont z ^ 2 * pCont z ^ 2 ∂(periodicBoxMeasure 1 L) +
      4 * ∫ z, hCont z * pCont z ^ 3 ∂(periodicBoxMeasure 1 L) +
      ∫ z, pCont z ^ 4 ∂(periodicBoxMeasure 1 L) := by
    have hfun : (fun z ↦ (hCont z + pCont z) ^ 4) =
        fun z ↦ hCont z ^ 4 * pCont z ^ 0 +
          (4 * (hCont z ^ 3 * pCont z ^ 1) +
            (6 * (hCont z ^ 2 * pCont z ^ 2) +
              (4 * (hCont z ^ 1 * pCont z ^ 3) + hCont z ^ 0 * pCont z ^ 4))) := by
      ext z; ring
    rw [hfun]
    have hi4 : Integrable (fun z ↦ hCont z ^ 0 * pCont z ^ 4) (periodicBoxMeasure 1 L) := hic 0 4
    have hi3 : Integrable (fun z ↦ 4 * (hCont z ^ 1 * pCont z ^ 3)) (periodicBoxMeasure 1 L) :=
      (hic 1 3).const_mul 4
    have hi2 : Integrable (fun z ↦ 6 * (hCont z ^ 2 * pCont z ^ 2)) (periodicBoxMeasure 1 L) :=
      (hic 2 2).const_mul 6
    have hi1 : Integrable (fun z ↦ 4 * (hCont z ^ 3 * pCont z ^ 1)) (periodicBoxMeasure 1 L) :=
      (hic 3 1).const_mul 4
    have hi0 : Integrable (fun z ↦ hCont z ^ 4 * pCont z ^ 0) (periodicBoxMeasure 1 L) := hic 4 0
    have h_34 : Integrable (fun z ↦ 4 * (hCont z ^ 1 * pCont z ^ 3) +
        hCont z ^ 0 * pCont z ^ 4) (periodicBoxMeasure 1 L) := hi3.add hi4
    have h_234 : Integrable (fun z ↦ 6 * (hCont z ^ 2 * pCont z ^ 2) +
        (4 * (hCont z ^ 1 * pCont z ^ 3) + hCont z ^ 0 * pCont z ^ 4))
        (periodicBoxMeasure 1 L) := hi2.add h_34
    have h_1234 : Integrable (fun z ↦ 4 * (hCont z ^ 3 * pCont z ^ 1) +
        (6 * (hCont z ^ 2 * pCont z ^ 2) +
          (4 * (hCont z ^ 1 * pCont z ^ 3) + hCont z ^ 0 * pCont z ^ 4)))
        (periodicBoxMeasure 1 L) := hi1.add h_234
    rw [integral_add hi0 h_1234, integral_add hi1 h_234, integral_add hi2 h_34,
      integral_add hi3 hi4, integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [pow_zero, mul_one, pow_one, one_mul]; ring
  have h1_ae : ∫ z, hCont z ^ 3 * pCont z ∂(periodicBoxMeasure 1 L) =
      ∫ z, hCont z ^ 3 * (p.val : UnitAddTorus (Fin 1) → ℝ) z ∂(periodicBoxMeasure 1 L) := by
    refine integral_congr_ae ?_
    filter_upwards [(contRepOfH1_ae_eq_and_bound p).1] with z hz
    rw [hz]
  have h2_ae : ∫ z, hCont z ^ 2 * pCont z ^ 2 ∂(periodicBoxMeasure 1 L) =
      ∫ z, hCont z ^ 2 * ((p.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
    refine integral_congr_ae ?_
    filter_upwards [(contRepOfH1_ae_eq_and_bound p).1] with z hz
    rw [hz]
  have hweak := snoidalWave_weak_ode hk p
  rw [← show h₁ = (snoidalWaveHPer L k hk 1).1 from rfl] at hweak
  rw [hω, ← h1_ae] at hweak
  have hquad_q : ‖PeriodicSobolev.toL2 q - c • PeriodicSobolev.toL2 (dxCLM L 0 p)‖ ^ 2 =
      ‖PeriodicSobolev.toL2 q‖ ^ 2 - 2 * c * l2Inner L (dxCLM L 0 p) q +
        c ^ 2 * ‖PeriodicSobolev.toL2 (dxCLM L 0 p)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      l2Inner_def, real_inner_comm (PeriodicSobolev.toL2 q) (PeriodicSobolev.toL2 (dxCLM L 0 p))]
    ring
  rw [actionFunctional_def, actionFunctional_def, energyFunctional_def, energyFunctional_def,
    quadFormLPi_def, hquad_q, hl4_hp, hl4_h, hint_expand, h2_ae]
  linear_combination (1 / 2 : ℝ) * hdx + (1 / 2 : ℝ) * hv - (1 / 2 : ℝ) * hlow - c * hmom + hweak

/-- Quadratic-plus-cubic lower bound for `actionFunctional L c` around the snoidal wave. -/
theorem actionFunctional_snoidalWave_taylor_lower {L k c : ℝ} [Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 1) (hω : snoidalWaveSpeedSq L k = 1 - c ^ 2)
    (p : HPer L 1) (q : L2Per L) :
    let h₁ := (snoidalWaveHPer L k hk 1).1
    let hCont := snoidalWaveCont L k hk
    (1 / 2 : ℝ) * quadFormLPi L c hCont (p, q) -
        ‖hCont‖ * sobolevH1LInfConst L * ‖p‖ ^ 3 ≤
      actionFunctional L c (h₁ + p, c • dxCLM L 0 h₁ + q) -
        actionFunctional L c (h₁, c • dxCLM L 0 h₁) := by
  intro h₁ hCont
  rw [actionFunctional_snoidalWave_sub hk hω p q]
  let pCont := contRepOfH1 L p
  have hp4 : 0 ≤ (1 / 4 : ℝ) * ∫ z, pCont z ^ 4 ∂(periodicBoxMeasure 1 L) :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ by positivity)
  have hnorm_p : ∫ z, pCont z ^ 2 ∂(periodicBoxMeasure 1 L) = ‖PeriodicSobolev.toL2 p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, PeriodicSobolev.toL2_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
    refine integral_congr_ae ?_
    filter_upwards [(contRepOfH1_ae_eq_and_bound p).1] with z hz
    rw [hz]
  have hcubic : -(‖hCont‖ * sobolevH1LInfConst L * ‖p‖ ^ 3) ≤
      ∫ z, hCont z * pCont z ^ 3 ∂(periodicBoxMeasure 1 L) := by
    have hint_lhs : Integrable (fun z ↦ hCont z * pCont z ^ 3) (periodicBoxMeasure 1 L) :=
      (hCont.continuous.mul (pCont.continuous.pow 3)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_rhs : Integrable (fun z ↦ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * pCont z ^ 2)
        (periodicBoxMeasure 1 L) :=
      ((pCont.continuous.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
    have habs_int : |∫ z, hCont z * pCont z ^ 3 ∂(periodicBoxMeasure 1 L)| ≤
        ∫ z, ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * pCont z ^ 2 ∂(periodicBoxMeasure 1 L) := by
      have h1 : ‖∫ z, hCont z * pCont z ^ 3 ∂(periodicBoxMeasure 1 L)‖ ≤
          ∫ z, ‖hCont z * pCont z ^ 3‖ ∂(periodicBoxMeasure 1 L) :=
        norm_integral_le_integral_norm _
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (integral_mono hint_lhs.norm hint_rhs fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        show |pCont z| ^ 3 = |pCont z| * pCont z ^ 2 by rw [← sq_abs (pCont z)]; ring]
      have hle1 : |hCont z| ≤ ‖hCont‖ := ContinuousMap.norm_coe_le_norm hCont z
      have hle2 : |pCont z| ≤ sobolevH1LInfConst L * ‖p‖ := (contRepOfH1_ae_eq_and_bound p).2 z
      have hmul : |hCont z| * |pCont z| ≤ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) :=
        mul_le_mul hle1 hle2 (abs_nonneg _) (norm_nonneg _)
      calc |hCont z| * (|pCont z| * pCont z ^ 2)
          = (|hCont z| * |pCont z|) * pCont z ^ 2 := by ring
        _ ≤ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * pCont z ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    rw [integral_const_mul, hnorm_p] at habs_int
    have hL2_le : ‖PeriodicSobolev.toL2 p‖ ^ 2 ≤ ‖p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_toL2_le p) 2
    have hbd3 : ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * ‖PeriodicSobolev.toL2 p‖ ^ 2 ≤
        ‖hCont‖ * sobolevH1LInfConst L * ‖p‖ ^ 3 := by
      have hC0 : 0 ≤ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) :=
        mul_nonneg (norm_nonneg _) (mul_nonneg (sobolevH1LInfConst_pos L).le (norm_nonneg _))
      calc ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * ‖PeriodicSobolev.toL2 p‖ ^ 2
          ≤ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * ‖p‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hL2_le hC0
        _ = ‖hCont‖ * sobolevH1LInfConst L * ‖p‖ ^ 3 := by ring
    linarith [(abs_le.1 habs_int).1]
  linarith

/-- Quadratic upper bound for `actionFunctional L c` near the snoidal wave on unit balls. -/
theorem actionFunctional_snoidalWave_taylor_upper {L k c : ℝ} [Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 1) (hω : snoidalWaveSpeedSq L k = 1 - c ^ 2) :
    let h₁ := (snoidalWaveHPer L k hk 1).1
    ∃ M > 0, ∀ (p : HPer L 1) (q : L2Per L), ‖p‖ ≤ 1 →
      actionFunctional L c (h₁ + p, c • dxCLM L 0 h₁ + q) -
        actionFunctional L c (h₁, c • dxCLM L 0 h₁) ≤
        M * (‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2) := by
  intro h₁
  let hCont := snoidalWaveCont L k hk
  let M_q : ℝ := max (|1 - c ^ 2| + 2 * c ^ 2 + 3 * ‖hCont‖ ^ 2) 2
  have hMq_pos : 0 < M_q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let M : ℝ := (1 / 2 : ℝ) * M_q + ‖hCont‖ * sobolevH1LInfConst L +
    (1 / 4 : ℝ) * sobolevH1LInfConst L ^ 2
  have hK3_nn : 0 ≤ ‖hCont‖ * sobolevH1LInfConst L :=
    mul_nonneg (norm_nonneg _) (sobolevH1LInfConst_pos L).le
  refine ⟨M, by dsimp only [M]; linarith [hMq_pos, hK3_nn, sq_nonneg (sobolevH1LInfConst L)],
    fun p q hp1 ↦ ?_⟩
  rw [actionFunctional_snoidalWave_sub hk hω p q]
  let pCont := contRepOfH1 L p
  have hnorm_p : ∫ z, pCont z ^ 2 ∂(periodicBoxMeasure 1 L) = ‖PeriodicSobolev.toL2 p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, PeriodicSobolev.toL2_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
    refine integral_congr_ae ?_
    filter_upwards [(contRepOfH1_ae_eq_and_bound p).1] with z hz
    rw [hz]
  have hL2_le : ‖PeriodicSobolev.toL2 p‖ ^ 2 ≤ ‖p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_toL2_le p) 2
  have h3_bd : ∫ z, hCont z * pCont z ^ 3 ∂(periodicBoxMeasure 1 L) ≤
      ‖hCont‖ * sobolevH1LInfConst L * ‖p‖ ^ 3 := by
    have hint_rhs : Integrable (fun z ↦ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * pCont z ^ 2)
        (periodicBoxMeasure 1 L) :=
      ((pCont.continuous.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_lhs : Integrable (fun z ↦ hCont z * pCont z ^ 3) (periodicBoxMeasure 1 L) :=
      (hCont.continuous.mul (pCont.continuous.pow 3)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hle := integral_mono hint_lhs hint_rhs fun z ↦ by
      have h1 : hCont z * pCont z ^ 3 ≤ |hCont z| * |pCont z| * pCont z ^ 2 := by
        have := le_abs_self (hCont z * pCont z ^ 3)
        rw [abs_mul, abs_pow,
          show |pCont z| ^ 3 = |pCont z| * pCont z ^ 2 by rw [← sq_abs (pCont z)]; ring] at this
        linarith
      have hmul : |hCont z| * |pCont z| ≤ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) :=
        mul_le_mul (ContinuousMap.norm_coe_le_norm hCont z)
          ((contRepOfH1_ae_eq_and_bound p).2 z) (abs_nonneg _) (norm_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right hmul (sq_nonneg _))
    rw [integral_const_mul, hnorm_p] at hle
    refine hle.trans ?_
    have hC0 : 0 ≤ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (sobolevH1LInfConst_pos L).le (norm_nonneg _))
    calc ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * ‖PeriodicSobolev.toL2 p‖ ^ 2
        ≤ ‖hCont‖ * (sobolevH1LInfConst L * ‖p‖) * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left hL2_le hC0
      _ = ‖hCont‖ * sobolevH1LInfConst L * ‖p‖ ^ 3 := by ring
  have h4_bd : ∫ z, pCont z ^ 4 ∂(periodicBoxMeasure 1 L) ≤ sobolevH1LInfConst L ^ 2 * ‖p‖ ^ 4 := by
    have hint_rhs : Integrable (fun z ↦ (sobolevH1LInfConst L * ‖p‖) ^ 2 * pCont z ^ 2)
        (periodicBoxMeasure 1 L) :=
      ((pCont.continuous.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_lhs : Integrable (fun z ↦ pCont z ^ 4) (periodicBoxMeasure 1 L) :=
      (pCont.continuous.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hle := integral_mono hint_lhs hint_rhs fun z ↦ by
      have hpz := (contRepOfH1_ae_eq_and_bound p).2 z
      have hpz_sq : pCont z ^ 2 ≤ (sobolevH1LInfConst L * ‖p‖) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpz 2
      calc pCont z ^ 4 = pCont z ^ 2 * pCont z ^ 2 := by ring
        _ ≤ (sobolevH1LInfConst L * ‖p‖) ^ 2 * pCont z ^ 2 :=
            mul_le_mul_of_nonneg_right hpz_sq (sq_nonneg _)
    rw [integral_const_mul, hnorm_p] at hle
    refine hle.trans ?_
    calc (sobolevH1LInfConst L * ‖p‖) ^ 2 * ‖PeriodicSobolev.toL2 p‖ ^ 2
        ≤ (sobolevH1LInfConst L * ‖p‖) ^ 2 * ‖p‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hL2_le (sq_nonneg _)
      _ = sobolevH1LInfConst L ^ 2 * ‖p‖ ^ 4 := by ring
  have hq := quadFormLPi_le_const_mul_norm_sq (c := c) hCont (p, q)
  have hp3_le : ‖p‖ ^ 3 ≤ ‖p‖ ^ 2 := by
    calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
      _ ≤ ‖p‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
      _ = ‖p‖ ^ 2 := mul_one _
  have hp4_le : ‖p‖ ^ 4 ≤ ‖p‖ ^ 2 := by
    have hp_sq1 : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    calc ‖p‖ ^ 4 = ‖p‖ ^ 2 * ‖p‖ ^ 2 := by ring
      _ ≤ ‖p‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hp_sq1 (sq_nonneg _)
      _ = ‖p‖ ^ 2 := mul_one _
  have hp_sq_le_sum : ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hq' : (1 / 2 : ℝ) * quadFormLPi L c hCont (p, q) ≤
      (1 / 2 : ℝ) * M_q * (‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2) := by
    have hq_mul := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h3' : ∫ z, hCont z * pCont z ^ 3 ∂(periodicBoxMeasure 1 L) ≤
      (‖hCont‖ * sobolevH1LInfConst L) * (‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2) := by
    have hK3 : 0 ≤ ‖hCont‖ * sobolevH1LInfConst L :=
      mul_nonneg (norm_nonneg _) (sobolevH1LInfConst_pos L).le
    exact h3_bd.trans ((mul_le_mul_of_nonneg_left hp3_le hK3).trans
      (mul_le_mul_of_nonneg_left hp_sq_le_sum hK3))
  have h4' : (1 / 4 : ℝ) * ∫ z, pCont z ^ 4 ∂(periodicBoxMeasure 1 L) ≤
      ((1 / 4 : ℝ) * sobolevH1LInfConst L ^ 2) * (‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2) := by
    have hK4 : 0 ≤ (1 / 4 : ℝ) * sobolevH1LInfConst L ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_left h4_bd (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
    calc (1 / 4 : ℝ) * (sobolevH1LInfConst L ^ 2 * ‖p‖ ^ 4)
        = ((1 / 4 : ℝ) * sobolevH1LInfConst L ^ 2) * ‖p‖ ^ 4 := by ring
      _ ≤ ((1 / 4 : ℝ) * sobolevH1LInfConst L ^ 2) * ‖p‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hp4_le hK4
      _ ≤ ((1 / 4 : ℝ) * sobolevH1LInfConst L ^ 2) *
            (‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hp_sq_le_sum hK4
  dsimp only [M]
  simp only [add_mul]
  linarith

end ActionTaylor

/-! ### 2. Global $L^2$-Minimization Phase Modulation and Tubular Coercivity -/

section TubularCoercivity

/-- Isotropy of the snoidal wave under translation in $[0, L]$: if
`translateHPer L 0 σ h₀ = h₀` for $\sigma \in [0, L]$, then $\sigma = 0$ or $\sigma = L$. -/
theorem snoidalWave_shift_eq_self_iff {L k σ : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1)
    (hσ : σ ∈ Set.Icc 0 L)
    (heq : translateHPer L 0 σ (snoidalWaveHPer L k hk 0).1 = (snoidalWaveHPer L k hk 0).1) :
    σ = 0 ∨ σ = L := by
  let sh : UnitAddTorus (Fin 1) := fun _ ↦ ((σ / L : ℝ) : UnitAddCircle)
  have hae : (fun z : UnitAddTorus (Fin 1) ↦ snoidalWaveCont L k hk (z + sh))
      =ᵐ[volume] snoidalWaveCont L k hk := by
    have h1 := (ae_periodicBoxMeasure_iff hL.out).1 (translateHPer_val_ae_eq σ
      (snoidalWaveHPer L k hk 0).1)
    have h2 := (ae_periodicBoxMeasure_iff hL.out).1 (snoidalWaveHPer_val_ae_eq (L := L) hk 0)
    have hmp := measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin 1))) sh
    have h3 : (fun z : UnitAddTorus (Fin 1) ↦
          ((snoidalWaveHPer L k hk 0).1.val : UnitAddTorus (Fin 1) → ℝ) (z + sh)) =ᵐ[volume]
        fun z ↦ snoidalWaveCont L k hk (z + sh) :=
      hmp.quasiMeasurePreserving.ae h2
    rw [heq] at h1
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    rw [← hz3, ← hz1, hz2]
  have hpt : ∀ z : UnitAddTorus (Fin 1),
      snoidalWaveCont L k hk (z + sh) = snoidalWaveCont L k hk z :=
    fun z ↦ by
      by_contra hne
      let U : Set (UnitAddTorus (Fin 1)) :=
        {y | snoidalWaveCont L k hk (y + sh) ≠ snoidalWaveCont L k hk y}
      have hU_open : IsOpen U :=
        (isClosed_eq ((snoidalWaveCont L k hk).continuous.comp (continuous_id.add continuous_const))
          (snoidalWaveCont L k hk).continuous).isOpen_compl
      have hpos : volume U ≠ 0 := Measure.IsOpenPosMeasure.open_pos U hU_open ⟨z, hne⟩
      have hzero : volume U = 0 := ae_iff.1 hae
      exact hpos hzero
  let z₀ : UnitAddTorus (Fin 1) := fun _ ↦ (((L / 4) / L : ℝ) : UnitAddCircle)
  have hsum_eq : z₀ + sh = fun _ : Fin 1 ↦ (((L / 4 + σ) / L : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0]; dsimp only [z₀, sh]
    rw [Pi.add_apply, ← QuotientAddGroup.mk_add]; congr 1; ring
  have hpt₀ := hpt z₀
  rw [hsum_eq, snoidalWaveCont_apply hk (L / 4 + σ), snoidalWaveCont_apply hk (L / 4),
    snoidalWaveFun_def, snoidalWaveFun_def] at hpt₀
  have hksq : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hamp_ne : Real.sqrt 2 * k / Real.sqrt (k ^ 2 + 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hk.1.ne') (by positivity)
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hksq
  have hsn_val :
      TauCeti.Real.jacobiSn k ((4 * TauCeti.Real.legendreK k / L) * (L / 4 + σ)) = 1 := by
    have hcancel := mul_left_cancel₀ hamp_ne hpt₀
    have h4 : (4 * TauCeti.Real.legendreK k / L) * (L / 4) = TauCeti.Real.legendreK k := by
      field_simp [hL.out.ne']
    rwa [h4, TauCeti.Real.jacobiSn_legendreK hksq] at hcancel
  obtain ⟨n, hn⟩ := (TauCeti.Real.jacobiSn_eq_one_iff hksq).1 hsn_val
  have harg : (4 * TauCeti.Real.legendreK k / L) * (L / 4 + σ) =
      TauCeti.Real.legendreK k + (4 * TauCeti.Real.legendreK k / L) * σ := by
    field_simp [hL.out.ne']
  rw [harg] at hn
  have hn_mul : (n : ℝ) * L = σ := by
    have h1 : (n : ℝ) * (4 * TauCeti.Real.legendreK k) =
        (4 * TauCeti.Real.legendreK k / L) * σ := by linarith
    have hK4 : 4 * TauCeti.Real.legendreK k ≠ 0 := by linarith
    have h2 : (n : ℝ) = σ / L := by
      apply mul_right_cancel₀ hK4
      calc (n : ℝ) * (4 * TauCeti.Real.legendreK k) = (4 * TauCeti.Real.legendreK k / L) * σ := h1
        _ = (σ / L) * (4 * TauCeti.Real.legendreK k) := by ring
    calc (n : ℝ) * L = (σ / L) * L := by rw [h2]
      _ = σ := div_mul_cancel₀ σ hL.out.ne'
  have hn_ge_real : ((0 : ℤ) : ℝ) ≤ (n : ℝ) := by
    simp only [Int.cast_zero]
    nlinarith [hL.out, hσ.1, hn_mul]
  have hn_le_real : (n : ℝ) ≤ ((1 : ℤ) : ℝ) := by
    simp only [Int.cast_one]
    nlinarith [hL.out, hσ.2, hn_mul]
  have hn_ge : (0 : ℤ) ≤ n := Int.cast_le.1 hn_ge_real
  have hn_le : n ≤ 1 := Int.cast_le.1 hn_le_real
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · left; simpa using hn_mul.symm
  · right; simpa using hn_mul.symm

private theorem global_l2_min_orth {L k c : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1)
    (U : EnergySpace L) :
    let h₁ := snoidalWaveHPer L k hk 1
    let wave : EnergySpace L := (h₁, c • dxZeroMeanCLM L 0 h₁)
    let h₀ := (snoidalWaveHPer L k hk 0).1
    let h' := dxCLM L 2 (snoidalWaveHPer L k hk 3).1
    let h'' := dxCLM L 1 h'
    let u₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1
    let v₀ : L2Per L := U.2.1
    let g : ℝ → ℝ := fun s ↦
      ‖PeriodicSobolev.toL2 (translateHPer L 0 s h₀ - u₀)‖ ^ 2 +
        ‖PeriodicSobolev.toL2 (translateHPer L 0 s wave.2.1 - v₀)‖ ^ 2
    ∃ s₀ : ℝ, (∀ s : ℝ, g s₀ ≤ g s) ∧
      let Z : EnergySpace L := translateEnergySpace L (-s₀) U - wave
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) Z.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
        l2Inner L Z.2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h'')) = 0 := by
  intro h₁ wave h₀ h' h'' u₀ v₀ g
  let h₃ := snoidalWaveHPer L k hk 3
  have hh₁₃ : PeriodicSobolev.toLower (by omega : 1 ≤ 3) h₃.1 = h₁.1 :=
    snoidalWaveHPer_toLower hk (by omega : 1 ≤ 3)
  have hh₁₀ : PeriodicSobolev.toLower (by omega : 0 ≤ 1) h₁.1 = h₀ :=
    snoidalWaveHPer_toLower hk (by omega : 0 ≤ 1)
  have hh'₁ : dxCLM L 0 h₁.1 = PeriodicSobolev.toLower (by omega : 0 ≤ 2) h' := by
    rw [← hh₁₃]
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_) <;>
      simp [h', h₃, PeriodicSobolev.val_toLower]
  have hh'₀ : PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h') =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) h' := by
    apply PeriodicSobolev.ext; simp [PeriodicSobolev.val_toLower]
  have hh''₀ : dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h') =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) h'' := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_) <;>
      simp [h'', PeriodicSobolev.val_toLower]
  have hg_cont : Continuous g :=
    (((PeriodicSobolev.toL2.continuous.comp
        ((continuous_translateHPer_apply h₀).sub continuous_const)).norm).pow 2).add
      (((PeriodicSobolev.toL2.continuous.comp
        ((continuous_translateHPer_apply wave.2.1).sub continuous_const)).norm).pow 2)
  have hg_per : Function.Periodic g L := fun s ↦ by
    simp only [g, translateHPer_periodic]
  obtain ⟨s₀, _, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, hL.out.le⟩
    hg_cont.continuousOn
  have hs₀_global : ∀ s : ℝ, g s₀ ≤ g s := fun s ↦ by
    let n : ℤ := ⌊s / L⌋
    let t : ℝ := s - n * L
    have ht_mem : t ∈ Set.Icc 0 L := by
      have hf : Int.fract (s / L) ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have heq : t = L * Int.fract (s / L) := by
        dsimp only [t, n]; rw [Int.fract]; field_simp [hL.out.ne']
      rw [heq]
      exact ⟨mul_nonneg hL.out.le hf.1, by nlinarith [hL.out, hf.2]⟩
    have hgt : g t = g s := by
      have hs_eq : t = s - n • L := by dsimp only [t]; rw [zsmul_eq_mul]
      rw [hs_eq]
      exact hg_per.sub_zsmul_eq n
    rw [← hgt]
    exact hs₀_min ht_mem
  let f₁ : ℝ → Lp ℝ 2 (periodicBoxMeasure 1 L) := fun s ↦
    PeriodicSobolev.toL2 (translateHPer L 0 s h₀) - PeriodicSobolev.toL2 u₀
  let f₂ : ℝ → Lp ℝ 2 (periodicBoxMeasure 1 L) := fun s ↦
    PeriodicSobolev.toL2 (translateHPer L 0 s wave.2.1) - PeriodicSobolev.toL2 v₀
  have hd_f₁ : HasDerivAt f₁
      (PeriodicSobolev.toL2 (translateHPer L 0 s₀ (dxCLM L 0 h₁.1))) s₀ := by
    have h1 := PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivAt s₀
      (hasDerivAt_translateHPer h₁.1 s₀)
    have h2 : (⇑PeriodicSobolev.toL2 ∘ fun t ↦
          translateHPer L 0 t (PeriodicSobolev.toLower (Nat.le_succ 0) h₁.1)) =
        fun s ↦ PeriodicSobolev.toL2 (translateHPer L 0 s h₀) := by
      funext s; simp only [Function.comp_apply, hh₁₀]
    rw [h2] at h1
    exact h1.sub_const _
  let h''₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h'')
  have hd_f₂ : HasDerivAt f₂ (PeriodicSobolev.toL2 (translateHPer L 0 s₀ h''₀)) s₀ := by
    let w₂ : HPer L 1 := c • PeriodicSobolev.toLower (by omega : 1 ≤ 2) h'
    have hw₂_low : PeriodicSobolev.toLower (Nat.le_succ 0) w₂ = wave.2.1 := by
      have hw_eq : wave.2.1 = c • dxCLM L 0 h₁.1 := by
        dsimp only [wave]; rw [Submodule.coe_smul, coe_dxZeroMeanCLM]
      dsimp only [w₂]
      rw [hw_eq, map_smul, hh'₀, hh'₁]
    have hw₂_dx : dxCLM L 0 w₂ = h''₀ := by
      dsimp only [w₂, h''₀]; rw [map_smul, hh''₀, map_smul]
    have h1 := PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivAt s₀
      (hasDerivAt_translateHPer w₂ s₀)
    have h2 : (⇑PeriodicSobolev.toL2 ∘ fun t ↦
          translateHPer L 0 t (PeriodicSobolev.toLower (Nat.le_succ 0) w₂)) =
        fun s ↦ PeriodicSobolev.toL2 (translateHPer L 0 s wave.2.1) := by
      funext s; simp only [Function.comp_apply, hw₂_low]
    rw [h2, hw₂_dx] at h1
    exact h1.sub_const _
  have hd_g : HasDerivAt g
      (2 * ⟪f₁ s₀, PeriodicSobolev.toL2 (translateHPer L 0 s₀ (dxCLM L 0 h₁.1))⟫_ℝ +
        2 * ⟪f₂ s₀, PeriodicSobolev.toL2 (translateHPer L 0 s₀ h''₀)⟫_ℝ) s₀ := by
    have hgn₁ : HasDerivAt (fun s ↦ ‖f₁ s‖ ^ 2)
        (2 * ⟪f₁ s₀, PeriodicSobolev.toL2 (translateHPer L 0 s₀ (dxCLM L 0 h₁.1))⟫_ℝ) s₀ := by
      have hi := (hd_f₁.inner ℝ hd_f₁).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (f₁ s)).symm)
      refine hi.congr_deriv ?_
      rw [real_inner_comm (PeriodicSobolev.toL2 (translateHPer L 0 s₀ (dxCLM L 0 h₁.1)))]; ring
    have hgn₂ : HasDerivAt (fun s ↦ ‖f₂ s‖ ^ 2)
        (2 * ⟪f₂ s₀, PeriodicSobolev.toL2 (translateHPer L 0 s₀ h''₀)⟫_ℝ) s₀ := by
      have hi := (hd_f₂.inner ℝ hd_f₂).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (f₂ s)).symm)
      refine hi.congr_deriv ?_
      rw [real_inner_comm (PeriodicSobolev.toL2 (translateHPer L 0 s₀ h''₀))]; ring
    have hgeq : g = fun s ↦ ‖f₁ s‖ ^ 2 + ‖f₂ s‖ ^ 2 := by
      ext s; dsimp only [g, f₁, f₂]; rw [map_sub, map_sub]
    rw [hgeq]
    exact hgn₁.add hgn₂
  have hcrit : ⟪f₁ s₀, PeriodicSobolev.toL2 (translateHPer L 0 s₀ (dxCLM L 0 h₁.1))⟫_ℝ +
      ⟪f₂ s₀, PeriodicSobolev.toL2 (translateHPer L 0 s₀ h''₀)⟫_ℝ = 0 := by
    have hloc : IsLocalMin g s₀ := Filter.Eventually.of_forall hs₀_global
    have hz := hloc.hasDerivAt_eq_zero hd_g
    linarith
  refine ⟨s₀, hs₀_global, ?_⟩
  intro Z
  have h1_trans : l2Inner L (translateHPer L 0 s₀ h₀ - u₀)
        (translateHPer L 0 s₀ (dxCLM L 0 h₁.1)) =
      l2Inner L (-(PeriodicSobolev.toLower (by omega : 0 ≤ 1) Z.1.1))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') := by
    rw [← l2Inner_translateHPer (-s₀), map_sub, ← translateHPer_add, neg_add_cancel,
      translateHPer_zero, ← translateHPer_add, neg_add_cancel, translateHPer_zero, hh'₁]
    congr 1
    have hZ1 : PeriodicSobolev.toLower (by omega : 0 ≤ 1) Z.1.1 =
        translateHPer L 0 (-s₀) u₀ - h₀ := by
      dsimp only [Z, u₀, wave]
      rw [Prod.fst_sub, Submodule.coe_sub, (translateEnergySpace_apply (-s₀) U).1,
        map_sub, toLower_translateHPer, hh₁₀]
    rw [hZ1]; abel
  have h2_trans : l2Inner L (translateHPer L 0 s₀ wave.2.1 - v₀) (translateHPer L 0 s₀ h''₀) =
      l2Inner L (-Z.2.1) h''₀ := by
    rw [← l2Inner_translateHPer (-s₀), map_sub, ← translateHPer_add, neg_add_cancel,
      translateHPer_zero, ← translateHPer_add, neg_add_cancel, translateHPer_zero]
    congr 1
    have hZ2 : Z.2.1 = translateHPer L 0 (-s₀) v₀ - wave.2.1 := by
      dsimp only [Z, v₀]
      rw [Prod.snd_sub, Submodule.coe_sub, (translateEnergySpace_apply (-s₀) U).2]
    rw [hZ2]; abel
  have hcrit' : l2Inner L (translateHPer L 0 s₀ h₀ - u₀)
        (translateHPer L 0 s₀ (dxCLM L 0 h₁.1)) +
      l2Inner L (translateHPer L 0 s₀ wave.2.1 - v₀) (translateHPer L 0 s₀ h''₀) = 0 := by
    simpa only [l2Inner_def, f₁, f₂, map_sub] using hcrit
  rw [h1_trans, h2_trans] at hcrit'
  simp only [l2Inner_def, map_neg, inner_neg_left] at hcrit' ⊢
  linarith

/-- Global $L^2$-minimization phase modulation and tubular coercivity of $\mathcal{G}_c$ around
the translation orbit of $(h, c h')$: there exist $r_0 > 0$ and $c_0 > 0$ such that every
$U \in Y$ with $\mathrm{dist}(U, \mathrm{Orbit}) \le r_0$ satisfies
$$c_0 \, \mathrm{dist}(U, \mathrm{Orbit})^2 \le
\mathcal{G}_c(U) - \mathcal{G}_c(h, c h').$$ -/
theorem tubular_action_coercive {L k c : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Set.Ioo 0 1)
    (hω : snoidalWaveSpeedSq L k = 1 - c ^ 2) :
    let h₁ := snoidalWaveHPer L k hk 1
    let wave : EnergySpace L := (h₁, c • dxZeroMeanCLM L 0 h₁)
    let Orbit : Set (EnergySpace L) := Set.range fun s : ℝ ↦ translateEnergySpace L s wave
    ∃ r₀ > 0, ∃ c₀ > 0, ∀ U : EnergySpace L,
      Metric.infDist U Orbit ≤ r₀ →
        c₀ * Metric.infDist U Orbit ^ 2 ≤
          actionFunctional L c (U.1.1, U.2.1) - actionFunctional L c (wave.1.1, wave.2.1) := by
  intro h₁ wave Orbit
  let hCont := snoidalWaveCont L k hk
  obtain ⟨C, hC, hcoer⟩ := quadFormLPi_coercive_energySpace hk.1 hk.2 hω
  let C₃ : ℝ := ‖hCont‖ * sobolevH1LInfConst L
  let η : ℝ := min 1 ((C / 4) / (C₃ + 1))
  have hC₃ : 0 ≤ C₃ := mul_nonneg (norm_nonneg _) (sobolevH1LInfConst_pos L).le
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hcont_w := continuous_translateEnergySpace_apply wave
  have hlim0 : Tendsto (fun s ↦ dist (translateEnergySpace L s wave) wave) (𝓝 0) (𝓝 0) := by
    have h0 := (hcont_w.continuousAt (x := 0)).dist (continuousAt_const (y := wave))
    simpa [translateEnergySpace_zero, dist_self] using h0
  have hlimL : Tendsto (fun s ↦ dist (translateEnergySpace L s wave) wave) (𝓝 L) (𝓝 0) := by
    have hL' := (hcont_w.continuousAt (x := L)).dist (continuousAt_const (y := wave))
    simpa [translateEnergySpace_L, dist_self] using hL'
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.eventually_nhds_iff.1
    ((Metric.tendsto_nhds.1 hlim0) (η / 2) (by linarith))
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.eventually_nhds_iff.1
    ((Metric.tendsto_nhds.1 hlimL) (η / 2) (by linarith))
  let δ : ℝ := min (L / 3) (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min (by linarith [hL.out]) (lt_min hδ₁ hδ₂)
  have hδ_le : δ ≤ L / 3 := min_le_left _ _
  let h₀ := (snoidalWaveHPer L k hk 0).1
  have hh₁₀ : PeriodicSobolev.toLower (by omega : 0 ≤ 1) h₁.1 = h₀ :=
    snoidalWaveHPer_toLower hk (by omega : 0 ≤ 1)
  let ψ : ℝ → ℝ := fun τ ↦ ‖PeriodicSobolev.toL2 (translateHPer L 0 τ h₀ - h₀)‖
  have hψ_cont : Continuous ψ :=
    (PeriodicSobolev.toL2.continuous.comp
      ((continuous_translateHPer_apply h₀).sub continuous_const)).norm
  have hK_ne : (Set.Icc δ (L - δ)).Nonempty := ⟨δ, le_rfl, by linarith [hL.out, hδ_le]⟩
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ := isCompact_Icc.exists_isMinOn hK_ne hψ_cont.continuousOn
  let m₀ : ℝ := ψ τ₀
  have hm₀_pos : 0 < m₀ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have heq_L2 : PeriodicSobolev.toL2 (translateHPer L 0 τ₀ h₀ - h₀) = 0 :=
      norm_eq_zero.1 (show ‖PeriodicSobolev.toL2 (translateHPer L 0 τ₀ h₀ - h₀)‖ = 0 from h0)
    have heq_h : translateHPer L 0 τ₀ h₀ = h₀ :=
      sub_eq_zero.1 (PeriodicSobolev.toL2_injective (by simpa only [map_zero] using heq_L2))
    have hτ₀_Icc : τ₀ ∈ Set.Icc 0 L := ⟨by linarith [hδ_pos, hτ₀_mem.1],
      by linarith [hδ_pos, hτ₀_mem.2]⟩
    rcases snoidalWave_shift_eq_self_iff hk hτ₀_Icc heq_h with h0' | hL'
    · linarith [hτ₀_mem.1]
    · linarith [hτ₀_mem.2]
  let r₀ : ℝ := min (η / 5) (m₀ / 7)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  refine ⟨r₀, hr₀_pos, C / 4, by linarith, fun U hU_dist ↦ ?_⟩
  let u₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1
  let v₀ : L2Per L := U.2.1
  let g : ℝ → ℝ := fun s ↦
    ‖PeriodicSobolev.toL2 (translateHPer L 0 s h₀ - u₀)‖ ^ 2 +
      ‖PeriodicSobolev.toL2 (translateHPer L 0 s wave.2.1 - v₀)‖ ^ 2
  obtain ⟨s₀, hs₀_global, hZ_orth⟩ := global_l2_min_orth (c := c) hk U
  let V : EnergySpace L := translateEnergySpace L (-s₀) U
  let Z : EnergySpace L := V - wave
  have hOrbit_ne : Orbit.Nonempty := ⟨wave, 0, translateEnergySpace_zero wave⟩
  have hU_lt : Metric.infDist U Orbit < 2 * r₀ := lt_of_le_of_lt hU_dist (by linarith)
  obtain ⟨_, ⟨σ, rfl⟩, hσ_dist⟩ := (Metric.infDist_lt_iff hOrbit_ne).1 hU_lt
  have hg_σ : g σ ≤ 2 * (2 * r₀) ^ 2 := by
    have h1 : ‖PeriodicSobolev.toL2 (translateHPer L 0 σ h₀ - u₀)‖ ≤
        dist U (translateEnergySpace L σ wave) := by
      have heq : translateHPer L 0 σ h₀ - u₀ =
          PeriodicSobolev.toLower (by omega : 0 ≤ 1)
            ((translateEnergySpace L σ wave).1.1 - U.1.1) := by
        dsimp only [u₀, wave]
        rw [map_sub, (translateEnergySpace_apply σ wave).1, toLower_translateHPer, hh₁₀]
      rw [heq, PeriodicSobolev.toL2_toLower]
      calc ‖PeriodicSobolev.toL2 ((translateEnergySpace L σ wave).1.1 - U.1.1)‖
          ≤ ‖(translateEnergySpace L σ wave).1.1 - U.1.1‖ := PeriodicSobolev.norm_toL2_le _
        _ = dist U.1.1 (translateEnergySpace L σ wave).1.1 := by
            rw [dist_comm, dist_eq_norm]
        _ ≤ dist U (translateEnergySpace L σ wave) := by
            rw [Prod.dist_eq, Subtype.dist_eq]; exact le_max_left _ _
    have h2 : ‖PeriodicSobolev.toL2 (translateHPer L 0 σ wave.2.1 - v₀)‖ ≤
        dist U (translateEnergySpace L σ wave) := by
      rw [← PeriodicSobolev.norm_zero_order]
      calc ‖translateHPer L 0 σ wave.2.1 - v₀‖
          = dist U.2.1 (translateEnergySpace L σ wave).2.1 := by
            dsimp only [v₀]
            rw [dist_comm, dist_eq_norm, (translateEnergySpace_apply σ wave).2]
        _ ≤ dist U (translateEnergySpace L σ wave) := by
            rw [Prod.dist_eq, Subtype.dist_eq]; exact le_max_right _ _
    have hsq1 : ‖PeriodicSobolev.toL2 (translateHPer L 0 σ h₀ - u₀)‖ ^ 2 ≤ (2 * r₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h1.trans hσ_dist.le) 2
    have hsq2 : ‖PeriodicSobolev.toL2 (translateHPer L 0 σ wave.2.1 - v₀)‖ ^ 2 ≤ (2 * r₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h2.trans hσ_dist.le) 2
    dsimp only [g]; linarith
  let n : ℤ := ⌊(σ - s₀) / L⌋
  let τ : ℝ := (σ - s₀) - n * L
  have hτ_mem : τ ∈ Set.Icc 0 L := by
    have hf : Int.fract ((σ - s₀) / L) ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have heq : τ = L * Int.fract ((σ - s₀) / L) := by
      dsimp only [τ, n]; rw [Int.fract]; field_simp [hL.out.ne']
    rw [heq]
    exact ⟨mul_nonneg hL.out.le hf.1, by nlinarith [hL.out, hf.2]⟩
  have hT_τ_wave : translateEnergySpace L τ wave = translateEnergySpace L (σ - s₀) wave := by
    have hper : Function.Periodic (fun s ↦ translateEnergySpace L s wave) L := fun s ↦
      translateEnergySpace_periodic s wave
    have heq : τ = (σ - s₀) - n • L := by dsimp only [τ]; rw [zsmul_eq_mul]
    rw [heq]
    exact hper.sub_zsmul_eq n
  have hψτ_lt : ψ τ < m₀ := by
    have h1 : PeriodicSobolev.toL2 (translateHPer L 0 τ h₀ - h₀) =
        PeriodicSobolev.toL2 (translateHPer L 0 (-s₀)
          ((translateHPer L 0 σ h₀ - u₀) - (translateHPer L 0 s₀ h₀ - u₀))) := by
      congr 1
      have hτh₀ : translateHPer L 0 τ h₀ = translateHPer L 0 (σ - s₀) h₀ := by
        have h1' := congrArg (fun X : EnergySpace L ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          X.1.1) hT_τ_wave
        dsimp only [wave] at h1'
        simpa only [(translateEnergySpace_apply _ _).1, toLower_translateHPer, hh₁₀] using h1'
      rw [hτh₀, map_sub, map_sub, map_sub, ← translateHPer_add, ← translateHPer_add,
        neg_add_cancel, translateHPer_zero]
      have hss : -s₀ + σ = σ - s₀ := by ring
      rw [hss]; abel
    have hψ_sq : ψ τ ^ 2 ≤ 32 * r₀ ^ 2 := by
      have hnorm_iso : ψ τ = ‖PeriodicSobolev.toL2
          ((translateHPer L 0 σ h₀ - u₀) - (translateHPer L 0 s₀ h₀ - u₀))‖ := by
        dsimp only [ψ]
        rw [h1, ← PeriodicSobolev.norm_zero_order, norm_translateHPer,
          PeriodicSobolev.norm_zero_order]
      rw [hnorm_iso, map_sub]
      have htri := norm_sub_le (PeriodicSobolev.toL2 (translateHPer L 0 σ h₀ - u₀))
        (PeriodicSobolev.toL2 (translateHPer L 0 s₀ h₀ - u₀))
      have hsq : ‖PeriodicSobolev.toL2 (translateHPer L 0 σ h₀ - u₀) -
            PeriodicSobolev.toL2 (translateHPer L 0 s₀ h₀ - u₀)‖ ^ 2 ≤
          2 * ‖PeriodicSobolev.toL2 (translateHPer L 0 σ h₀ - u₀)‖ ^ 2 +
            2 * ‖PeriodicSobolev.toL2 (translateHPer L 0 s₀ h₀ - u₀)‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖PeriodicSobolev.toL2 (translateHPer L 0 σ h₀ - u₀)‖ -
          ‖PeriodicSobolev.toL2 (translateHPer L 0 s₀ h₀ - u₀)‖)]
      have hleσ : ‖PeriodicSobolev.toL2 (translateHPer L 0 σ h₀ - u₀)‖ ^ 2 ≤ g σ :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hles₀ : ‖PeriodicSobolev.toL2 (translateHPer L 0 s₀ h₀ - u₀)‖ ^ 2 ≤ g s₀ :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hs0_le : g s₀ ≤ g σ := hs₀_global σ
      linarith
    have hr₀m : r₀ ≤ m₀ / 7 := min_le_right _ _
    have hlt_sq : ψ τ ^ 2 < m₀ ^ 2 := by nlinarith [hm₀_pos, hr₀m]
    nlinarith [norm_nonneg (PeriodicSobolev.toL2 (translateHPer L 0 τ h₀ - h₀)), hm₀_pos]
  have hτ_not_K : τ ∉ Set.Icc δ (L - δ) := fun hmem ↦ by
    dsimp only [m₀] at hψτ_lt
    have hle : ψ τ₀ ≤ ψ τ := hτ₀_min hmem
    exact absurd hψτ_lt (not_lt.2 hle)
  have hdist_τ : dist (translateEnergySpace L τ wave) wave < η / 2 := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ_not_K
    rcases hτ_not_K with hlt | hgt
    · have hd0 : dist τ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ_mem.1]
        exact hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hbd := hδ₁_bd hd0
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hbd
    · have hdL : dist τ L < δ₂ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hτ_mem.2])]
        have hδ₂_ge : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hbd := hδ₂_bd hdL
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hbd
  have hZ_dist : dist V wave < η := by
    have hV_eq : dist V wave = dist U (translateEnergySpace L s₀ wave) := by
      dsimp only [V]
      rw [← dist_translateEnergySpace (-s₀) U (translateEnergySpace L s₀ wave),
        ← translateEnergySpace_add, neg_add_cancel, translateEnergySpace_zero]
    have hstep : dist (translateEnergySpace L σ wave) (translateEnergySpace L s₀ wave) =
        dist (translateEnergySpace L τ wave) wave := by
      rw [hT_τ_wave,
        ← dist_translateEnergySpace (-s₀) (translateEnergySpace L σ wave)
          (translateEnergySpace L s₀ wave),
        ← translateEnergySpace_add, ← translateEnergySpace_add, neg_add_cancel,
        translateEnergySpace_zero, show -s₀ + σ = σ - s₀ by ring]
    have htri := dist_triangle U (translateEnergySpace L σ wave) (translateEnergySpace L s₀ wave)
    rw [hstep] at htri
    have hr₀η : r₀ ≤ η / 5 := min_le_left _ _
    linarith
  have hZ1_le : ‖Z.1.1‖ ≤ η := by
    have h1 : ‖Z.1.1‖ = dist V.1.1 wave.1.1 := by
      dsimp only [Z]; rw [dist_eq_norm, Prod.fst_sub, Submodule.coe_sub]
    have h2 : dist V.1.1 wave.1.1 ≤ dist V wave := by
      rw [Prod.dist_eq, Subtype.dist_eq]; exact le_max_left _ _
    linarith
  have hquad := hcoer Z hZ_orth
  have hV_split : (V.1.1, V.2.1) = (h₁.1 + Z.1.1, c • dxCLM L 0 h₁.1 + Z.2.1) := by
    ext1 <;> dsimp only [Z, wave]
    · simp only [Prod.fst_sub, Submodule.coe_sub, add_sub_cancel]
    · simp only [Prod.snd_sub, Submodule.coe_sub, Submodule.coe_smul, coe_dxZeroMeanCLM,
        add_sub_cancel]
  have hact_eq : actionFunctional L c (U.1.1, U.2.1) - actionFunctional L c (wave.1.1, wave.2.1) =
      actionFunctional L c (V.1.1, V.2.1) - actionFunctional L c (wave.1.1, wave.2.1) := by
    dsimp only [V]; rw [actionFunctional_translateEnergySpace]
  have htay := actionFunctional_snoidalWave_taylor_lower hk hω Z.1.1 Z.2.1
  dsimp only at htay
  rw [← hV_split] at htay
  have hC3_Z : C₃ * ‖Z.1.1‖ ≤ C / 4 := by
    have hη_le : η ≤ (C / 4) / (C₃ + 1) := min_le_right _ _
    have h1 : C₃ * ‖Z.1.1‖ ≤ C₃ * ((C / 4) / (C₃ + 1)) :=
      mul_le_mul_of_nonneg_left (hZ1_le.trans hη_le) hC₃
    have h2 : C₃ * ((C / 4) / (C₃ + 1)) ≤ (C₃ + 1) * ((C / 4) / (C₃ + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [mul_div_cancel₀ _ (by linarith)] at h2
    exact h1.trans h2
  have hZ_norm_sq : ‖Z.1.1‖ ^ 2 ≤ ‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hcub_bd : C₃ * ‖Z.1.1‖ ^ 3 ≤
      (C / 4) * (‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2) := by
    calc C₃ * ‖Z.1.1‖ ^ 3 = (C₃ * ‖Z.1.1‖) * ‖Z.1.1‖ ^ 2 := by ring
      _ ≤ (C / 4) * ‖Z.1.1‖ ^ 2 := mul_le_mul_of_nonneg_right hC3_Z (sq_nonneg _)
      _ ≤ (C / 4) * (‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hZ_norm_sq (by linarith)
  have hinf_le : Metric.infDist U Orbit ^ 2 ≤ ‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2 := by
    have hmem : translateEnergySpace L s₀ wave ∈ Orbit := ⟨s₀, rfl⟩
    have h1 : Metric.infDist U Orbit ≤ dist U (translateEnergySpace L s₀ wave) :=
      Metric.infDist_le_dist_of_mem hmem
    have h2 : dist U (translateEnergySpace L s₀ wave) = dist V wave := by
      dsimp only [V]
      rw [← dist_translateEnergySpace (-s₀) U (translateEnergySpace L s₀ wave),
        ← translateEnergySpace_add, neg_add_cancel, translateEnergySpace_zero]
    have h3 : dist V wave ^ 2 ≤ ‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2 := by
      have hmax : dist V wave = max ‖Z.1.1‖ ‖PeriodicSobolev.toL2 Z.2.1‖ := by
        rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
          ← PeriodicSobolev.norm_zero_order]
        simp only [Z, Prod.fst_sub, Prod.snd_sub, Submodule.coe_sub]
      rw [hmax]
      rcases max_choice ‖Z.1.1‖ ‖PeriodicSobolev.toL2 Z.2.1‖ with hm | hm <;> rw [hm]
      · linarith [sq_nonneg ‖PeriodicSobolev.toL2 Z.2.1‖]
      · linarith [sq_nonneg ‖Z.1.1‖]
    exact (pow_le_pow_left₀ Metric.infDist_nonneg (h1.trans_eq h2) 2).trans h3
  have hcoer_step : (C / 4) * (‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2) ≤
      actionFunctional L c (U.1.1, U.2.1) - actionFunctional L c (wave.1.1, wave.2.1) := by
    have hwave_eq : (wave.1.1, wave.2.1) = (h₁.1, c • dxCLM L 0 h₁.1) :=
      Prod.ext rfl (by dsimp only [wave]; rw [Submodule.coe_smul, coe_dxZeroMeanCLM])
    rw [hact_eq, hwave_eq]
    have hq_quad : (1 / 2 : ℝ) * C * (‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2) ≤
        (1 / 2 : ℝ) * quadFormLPi L c hCont (Z.1.1, Z.2.1) := by
      have := mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have hcub_bd' : ‖hCont‖ * sobolevH1LInfConst L * ‖Z.1.1‖ ^ 3 ≤
        (C / 4) * (‖Z.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 Z.2.1‖ ^ 2) := by
      simpa only [C₃] using hcub_bd
    dsimp only [hCont, h₁] at hq_quad hcub_bd' ⊢
    linarith [htay, hcub_bd', hq_quad]
  exact (mul_le_mul_of_nonneg_left hinf_le (by linarith)).trans hcoer_step

end TubularCoercivity

/-! ### 3. Main Theorems: `stabthm` (Theorem 1.1) and `propstab` (Proposition 4.2) -/

section MainTheorems

private theorem mem_snoidalSpeedDomain_parts {L c : ℝ} (hL : 0 < L) (hL2pi : L < 2 * Real.pi)
    (hc : c ∈ snoidalSpeedDomain L) :
    c ∈ Set.Ioo (-1 : ℝ) 1 ∧ 1 - c ^ 2 < L ^ 2 / (4 * Real.pi ^ 2) := by
  have hmem := (mem_snoidalSpeedDomain_iff hL hL2pi c).1 hc
  have hratio : L ^ 2 / (4 * Real.pi ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [Real.pi_pos]
  let r : ℝ := Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - L ^ 2 / (4 * Real.pi ^ 2) := Real.sq_sqrt (by linarith)
  rcases hmem with ⟨hc1, hcr⟩ | ⟨hcr, hc2⟩
  · exact ⟨⟨hc1, by linarith⟩, by nlinarith [hr_nn, hr_sq]⟩
  · exact ⟨⟨by linarith, hc2⟩, by nlinarith [hr_nn, hr_sq]⟩

private theorem mem_snoidalSpeedDomain_of_parts {L c : ℝ} (hL : 0 < L) (hL2pi : L < 2 * Real.pi)
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) (hsp : 1 - c ^ 2 < L ^ 2 / (4 * Real.pi ^ 2)) :
    c ∈ snoidalSpeedDomain L := by
  have hratio : L ^ 2 / (4 * Real.pi ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [Real.pi_pos]
  let r : ℝ := Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - L ^ 2 / (4 * Real.pi ^ 2) := Real.sq_sqrt (by linarith)
  rw [mem_snoidalSpeedDomain_iff hL hL2pi c]
  rcases le_or_gt 0 c with hc0 | hc0
  · right; exact ⟨by nlinarith, hc.2⟩
  · left; exact ⟨hc.1, by nlinarith⟩

private theorem infDist_range_eq_sInf {X : Type*} [PseudoMetricSpace X] (x : X)
    (f : ℝ → X) :
    Metric.infDist x (Set.range f) = sInf (Set.range fun s : ℝ ↦ dist x (f s)) := by
  rw [Metric.infDist_eq_iInf]
  change sInf (Set.range fun y : Set.range f ↦ dist x (y : X)) =
    sInf (Set.range fun s : ℝ ↦ dist x (f s))
  congr 1
  ext d
  simp only [Set.mem_range, Subtype.exists, exists_prop]
  exact ⟨by rintro ⟨y, ⟨s, rfl⟩, rfl⟩; exact ⟨s, rfl⟩,
    by rintro ⟨s, rfl⟩; exact ⟨f s, ⟨s, rfl⟩, rfl⟩⟩

/-- **Theorem 1.1 (`\label{stabthm}`, modulus parametrization)**: for any $L \in (0, 2\pi)$,
elliptic modulus $k \in (0, 1)$, and wave speed $c$ satisfying
`snoidalWaveSpeedSq L k = 1 - c ^ 2`, the snoidal periodic wave `(h, c • h')` is orbitally
stable in $Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$. -/
theorem stabthm_of_modulus {L k c : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (hk : k ∈ Set.Ioo 0 1) (hω : snoidalWaveSpeedSq L k = 1 - c ^ 2) :
    IsOrbitallyStable L c (snoidalWaveHPer L k hk 1) := by
  let h₁ := snoidalWaveHPer L k hk 1
  let wave : EnergySpace L := (h₁, c • dxZeroMeanCLM L 0 h₁)
  let Orbit : Set (EnergySpace L) := Set.range fun s : ℝ ↦ translateEnergySpace L s wave
  obtain ⟨r₀, hr₀, c₀, hc₀, hcoer⟩ := tubular_action_coercive hk hω
  obtain ⟨M, hM, hupper⟩ := actionFunctional_snoidalWave_taylor_upper hk hω
  refine (IsOrbitallyStable_def c h₁).2 ?_
  dsimp only
  intro ε hε
  let r₁ : ℝ := min (ε / 2) (r₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by linarith)
  have hr₁_lt_ε : r₁ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₁_lt_r₀ : r₁ < r₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let δ : ℝ := min 1 (min r₁ (Real.sqrt (c₀ * r₁ ^ 2 / (2 * M))))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min hr₁_pos (Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))))
  refine ⟨δ, hδ_pos, fun U₀ hU₀_dist ↦ ?_⟩
  obtain ⟨Φ, hΦ_sol, hΦ_uniq⟩ := lwpthm2 L hL2pi U₀
  have hΦ' := (IsGlobalWeakSolutionCPKG_def L U₀ Φ).1 hΦ_sol
  have hΦ_stab : ∀ t : ℝ, 0 ≤ t →
      sInf (Set.range fun s : ℝ ↦ dist (Φ t) (translateEnergySpace L s wave)) < ε := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ Metric.infDist (Φ s) Orbit
    have hf_cont : ContinuousOn f (Set.Ici 0) :=
      (Metric.continuous_infDist_pt Orbit).comp_continuousOn hΦ'.1
    have hf0 : f 0 ≤ r₁ := by
      have h0 : Metric.infDist U₀ Orbit ≤ dist U₀ wave :=
        Metric.infDist_le_dist_of_mem ⟨0, translateEnergySpace_zero wave⟩
      dsimp only [f]
      rw [hΦ'.2.1]
      have hδ_r₁ : δ ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hW_U₀ : actionFunctional L c (U₀.1.1, U₀.2.1) - actionFunctional L c (wave.1.1, wave.2.1) ≤
        c₀ * r₁ ^ 2 := by
      let p := U₀.1.1 - h₁.1
      let q := U₀.2.1 - wave.2.1
      have hp1 : ‖p‖ ≤ 1 := by
        have h1 : ‖p‖ = dist U₀.1.1 wave.1.1 := by
          dsimp only [p]; rw [dist_eq_norm]
        have h2 : dist U₀.1.1 wave.1.1 ≤ dist U₀ wave := by
          rw [Prod.dist_eq, Subtype.dist_eq]; exact le_max_left _ _
        exact (h1.trans_le (h2.trans_lt hU₀_dist).le).trans (min_le_left _ _)
      have hsplit : (U₀.1.1, U₀.2.1) = (h₁.1 + p, c • dxCLM L 0 h₁.1 + q) := by
        ext1 <;> dsimp only [p, q, wave]
        · simp only [add_sub_cancel]
        · simp only [Submodule.coe_smul, coe_dxZeroMeanCLM, add_sub_cancel]
      have hwave_eq : (wave.1.1, wave.2.1) =
          ((snoidalWaveHPer L k hk 1).1, c • dxCLM L 0 (snoidalWaveHPer L k hk 1).1) :=
        Prod.ext rfl (by dsimp only [wave, h₁]; rw [Submodule.coe_smul, coe_dxZeroMeanCLM])
      have hup := hupper p q hp1
      rw [← hsplit, ← hwave_eq] at hup
      have hnorm_sq : ‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2 ≤ 2 * dist U₀ wave ^ 2 := by
        have h1 : ‖p‖ ≤ dist U₀ wave := by
          have hp_d : ‖p‖ = dist U₀.1.1 wave.1.1 := by
            dsimp only [p]; rw [dist_eq_norm]
          rw [Prod.dist_eq, Subtype.dist_eq]; exact hp_d.trans_le (le_max_left _ _)
        have h2 : ‖PeriodicSobolev.toL2 q‖ ≤ dist U₀ wave := by
          rw [← PeriodicSobolev.norm_zero_order]
          have hq_d : ‖q‖ = dist U₀.2.1 wave.2.1 := by
            dsimp only [q]; rw [dist_eq_norm]
          rw [Prod.dist_eq, Subtype.dist_eq]; exact hq_d.trans_le (le_max_right _ _)
        nlinarith [norm_nonneg p, norm_nonneg (PeriodicSobolev.toL2 q),
          dist_nonneg (x := U₀) (y := wave)]
      have hdist_sq : dist U₀ wave ^ 2 ≤ c₀ * r₁ ^ 2 / (2 * M) := by
        have hδ_s : δ ≤ Real.sqrt (c₀ * r₁ ^ 2 / (2 * M)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hlt : dist U₀ wave < Real.sqrt (c₀ * r₁ ^ 2 / (2 * M)) := hU₀_dist.trans_le hδ_s
        have hsq := pow_lt_pow_left₀ hlt dist_nonneg (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))] at hsq
        exact hsq.le
      calc actionFunctional L c (U₀.1.1, U₀.2.1) - actionFunctional L c (wave.1.1, wave.2.1)
          ≤ M * (‖p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2) := hup
        _ ≤ M * (2 * dist U₀ wave ^ 2) := mul_le_mul_of_nonneg_left hnorm_sq hM.le
        _ ≤ M * (2 * (c₀ * r₁ ^ 2 / (2 * M))) := by gcongr
        _ = c₀ * r₁ ^ 2 := by field_simp [hM.ne']
    have hboot : ∀ s ≥ 0, f s ≤ r₀ → f s ≤ r₁ := fun s hs hfs_r₀ ↦ by
      have hco := hcoer (Φ s) hfs_r₀
      have hcons : actionFunctional L c ((Φ s).1.1, (Φ s).2.1) =
          actionFunctional L c (U₀.1.1, U₀.2.1) := by
        rw [actionFunctional_def, actionFunctional_def, hΦ'.2.2.1 s hs, hΦ'.2.2.2.1 s hs]
      rw [hcons] at hco
      have hsq : f s ^ 2 ≤ r₁ ^ 2 := by
        have h1 : c₀ * f s ^ 2 ≤ c₀ * r₁ ^ 2 := hco.trans hW_U₀
        exact le_of_mul_le_mul_left h1 hc₀
      nlinarith [Metric.infDist_nonneg (x := Φ s) (s := Orbit), hr₁_pos]
    have hbound : f t ≤ r₁ := by
      by_contra hlt
      push Not at hlt
      have hgt_r0 : r₀ < f t := by
        by_contra hle
        push Not at hle
        exact absurd (hboot t ht hle) (not_le.2 hlt)
      have hivt := intermediate_value_Icc ht (hf_cont.mono Set.Icc_subset_Ici_self)
      obtain ⟨s, hs_mem, hs_eq⟩ := hivt ⟨hf0.trans hr₁_lt_r₀.le, hgt_r0.le⟩
      have hs_le : f s ≤ r₁ := hboot s hs_mem.1 hs_eq.le
      linarith [hr₁_lt_r₀, hs_eq, hs_le]
    rw [← infDist_range_eq_sInf]
    exact lt_of_le_of_lt hbound hr₁_lt_ε
  refine ⟨⟨Φ, (isGlobalWeakSolutionCPKG_iff_isWeakSolutionPhi4 U₀ Φ).1 hΦ_sol,
      fun Φ' hΦ'_phi4 ↦
        hΦ_uniq Φ' ((isGlobalWeakSolutionCPKG_iff_isWeakSolutionPhi4 U₀ Φ').2 hΦ'_phi4)⟩,
    fun Φ' hΦ'_phi4 t ht ↦ ?_⟩
  rw [← hΦ_uniq Φ' ((isGlobalWeakSolutionCPKG_iff_isWeakSolutionPhi4 U₀ Φ').2 hΦ'_phi4) ht]
  exact hΦ_stab t ht

/-- Equivalence between $(c, k)$ solving `snoidalWaveSpeedSq L k = 1 - c ^ 2` with
$c \in (-1, 1)$, $k \in (0, 1)$, and $c \in \mathrm{snoidalSpeedDomain}\ L$ with
$k = \mathrm{snoidalModulusOfSpeedSq}\ L\ (1 - c^2)$. -/
theorem snoidalWaveSpeedSq_mem_iff_snoidalSpeedDomain {L k c : ℝ} (hL : 0 < L)
    (hL2pi : L < 2 * Real.pi) :
    (c ∈ Set.Ioo (-1 : ℝ) 1 ∧ k ∈ Set.Ioo 0 1 ∧ snoidalWaveSpeedSq L k = 1 - c ^ 2) ↔
      (c ∈ snoidalSpeedDomain L ∧ k = snoidalModulusOfSpeedSq L (1 - c ^ 2)) := by
  constructor
  · rintro ⟨hc, hk, hω⟩
    have hmem := (snoidalWaveSpeedSq_mem_Ioo hL hL2pi hk).1
    rw [hω] at hmem
    have hc_dom : c ∈ snoidalSpeedDomain L :=
      mem_snoidalSpeedDomain_of_parts hL hL2pi hc hmem.2
    have hspec := snoidalModulusOfSpeedSq_spec hL hmem
    have hk_eq : k = snoidalModulusOfSpeedSq L (1 - c ^ 2) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := strictAntiOn_snoidalWaveSpeedSq hL hk hspec.1 hlt
        linarith
      · have := strictAntiOn_snoidalWaveSpeedSq hL hspec.1 hk hgt
        linarith
    exact ⟨hc_dom, hk_eq⟩
  · rintro ⟨hc, rfl⟩
    have hc_parts := mem_snoidalSpeedDomain_parts hL hL2pi hc
    have hω : 1 - c ^ 2 ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2)) :=
      ⟨by nlinarith [hc_parts.1.1, hc_parts.1.2], hc_parts.2⟩
    have hspec := snoidalModulusOfSpeedSq_spec hL hω
    exact ⟨hc_parts.1, hspec.1, hspec.2⟩

/-- **Theorem 1.1 (`\label{stabthm}`, lines 217–219)**: for fixed $L \in (0, 2\pi)$ and wave
speed $c \in \mathrm{snoidalSpeedDomain}\ L \subseteq (-1, 1)$, the snoidal periodic traveling
wave $(h_c, c h_c')$ (`snoidalWaveCurve L hL2pi 1 c`) is orbitally stable in
$Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$. -/
theorem stabthm {L c : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (hc : c ∈ snoidalSpeedDomain L) :
    c ∈ Set.Ioo (-1 : ℝ) 1 ∧ IsOrbitallyStable L c (snoidalWaveCurve L hL2pi 1 c) := by
  have hc_parts := mem_snoidalSpeedDomain_parts hL.out hL2pi hc
  obtain ⟨hk, hcurve, _⟩ := (prop_WS hL2pi 1).2 c hc
  have hω : snoidalWaveSpeedSq L (snoidalModulusOfSpeedSq L (1 - c ^ 2)) = 1 - c ^ 2 :=
    ((snoidalWaveSpeedSq_mem_iff_snoidalSpeedDomain hL.out hL2pi).2 ⟨hc, rfl⟩).2.2
  rw [hcurve]
  exact ⟨hc_parts.1, stabthm_of_modulus hL2pi hk hω⟩

/-- **Proposition 4.2 (`\label{propstab}`, lines 817–823)**: for fixed $L \in (0, 2\pi)$ and
$c \in \mathrm{snoidalSpeedDomain}\ L$:
1. `\eqref{positiveL12}`: there exists $C > 0$ such that
   $$(\mathcal{L}(p, q), (p, q))_{\mathbb{L}^2_{\mathrm{per}}} =
   (\mathcal{L}_\Pi(p, q), (p, q))_{\mathbb{L}^2_{\mathrm{per}}} \ge
   C \|(p, q)\|_{\mathbb{L}^2_{\mathrm{per}}}^2$$
   for all $(p, q) \in H^2_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}$ orthogonal to
   $(h_c', c h_c'')$;
2. Theorem `\ref{stabthm}` holds for $(h_c, c h_c')$;
3. $d'(c) = -\mathcal{F}(h_c, c h_c')$ and $d''(c) < 0$, where
   $d(c) = \mathcal{G}_c(h_c, c h_c')$. -/
theorem propstab {L c : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (hc : c ∈ snoidalSpeedDomain L) :
    let k := snoidalModulusOfSpeedSq L (1 - c ^ 2)
    have hk : k ∈ Set.Ioo 0 1 := ((prop_WS hL2pi 3).2 c hc).choose
    let hCont := snoidalWaveCont L k hk
    let h' := dxCLM L 2 (snoidalWaveHPer L k hk 3).1
    let h'' := dxCLM L 1 h'
    (∃ C > 0, ∀ pq : HPerM L 2 × HPerM L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h'')) = 0 →
      (l2Inner L (linearizedOpL L c hCont (pq.1.1, pq.2.1)).1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
          l2Inner L (linearizedOpL L c hCont (pq.1.1, pq.2.1)).2
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1) =
        l2Inner L (constrainedOpLPi L c hCont pq).1.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
          l2Inner L (constrainedOpLPi L c hCont pq).2.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)) ∧
      C * (‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        l2Inner L (constrainedOpLPi L c hCont pq).1.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
          l2Inner L (constrainedOpLPi L c hCont pq).2.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)) ∧
    IsOrbitallyStable L c (snoidalWaveCurve L hL2pi 1 c) ∧
    (HasDerivAt (snoidalAction L hL2pi) (-snoidalMomentum L hL2pi c) c ∧
      deriv (deriv (snoidalAction L hL2pi)) c < 0) := by
  intro k hk hCont h' h''
  have hω : snoidalOmega L k = 1 - c ^ 2 := by
    rw [snoidalOmega_eq_snoidalWaveSpeedSq]
    exact ((snoidalWaveSpeedSq_mem_iff_snoidalSpeedDomain hL.out hL2pi).2 ⟨hc, rfl⟩).2.2
  obtain ⟨C, hC, hcoer⟩ := (prop_leman1 hk.1 hk.2 hω).2.2.2
  have hact := snoidalAction_deriv_and_second_deriv_neg hL2pi hc
  refine ⟨⟨C, hC, fun pq horth ↦ ⟨?_, hcoer pq horth⟩⟩, (stabthm hL2pi hc).2, hact.1, hact.2.2⟩
  rw [(constrainedOpLPi_apply c hCont pq).1, (constrainedOpLPi_apply c hCont pq).2,
    l2Inner_periodicFluctProj_left]
  rw [PeriodicSobolev.toL2_toLower]
  exact (mem_periodicZeroMeanSubspace_iff pq.1.1).1 pq.1.2

end MainTheorems

end Papers.arxiv_2506_05547
