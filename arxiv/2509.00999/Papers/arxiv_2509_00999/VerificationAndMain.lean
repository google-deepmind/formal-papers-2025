module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.Defs

import Papers.arxiv_2509_00999.HJBVerificationBound
import Papers.arxiv_2509_00999.AbstractHJB
import Papers.arxiv_2509_00999.ScaleHJB
import Papers.arxiv_2509_00999.SmoothPasteMoll
import Papers.arxiv_2509_00999.HJBVerification
import Papers.arxiv_2509_00999.DrawdownExpectation
import Papers.arxiv_2509_00999.FluctuationIdentities
import PaperLib.Probability.BrownianMotion.LevyCiesielski
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Verification Theorem, Optimal Stopping Region, and Comparative Statics (`arXiv:2509.00999v1`)

Main pricing and optimal stopping results for Zbigniew Palmowski and Paweł Stępniak,
*"Pricing American Options Time-Capped by a Drawdown Event"* (`arXiv:2509.00999v1`):

* `hjb_verification_lemma` (Lemma 1): abstract HJB verification upper bound
  $V(x, \overline{x}) \le \hat{V}(x, \overline{x})$ on $\mathcal{D}$ for an arbitrary candidate
  function $\hat{V}$ and stopping boundary $b$ under piecewise-$C^2$ regularity.
* `hjb_verification_bound` (Lemma 1 specialization): HJB upper bound
  $V(x, \overline{x}) \le \hat{V}(x, \overline{x})$ for `candidateValue` on the active
  continuation domain.
* `expectation_optimalStoppingTime_eq_candidateValue` (Eq. (29), Eq. (49)):
  the downward barrier stopping time $\tau^* = \inf\{t \ge 0 : X_t \le a^*\}$ achieves the
  candidate value $\hat{V}(x, \overline{x})$.
* `main_pricing_theorem` (Theorem 1): on the entire continuation domain
  $\mathcal{D} = \{(x, \overline{x}) : x \le \overline{x}\}$,
  $V(x, \overline{x}) = \hat{V}(x, \overline{x})$, attained at $\tau^*$.
* `stoppingRegion_inter_continuationDomain` (Proposition 1): exact characterization
  $D \cap \mathcal{D} = \{(x, \overline{x}) \in \mathcal{D} : x \le a_0(\overline{x})\}$.
* `valueFunction_eq_zero_of_log_add_lt_xbar`, `valueFunction_anti_xbar`,
  `valueFunction_mono_strike`, `valueFunction_lipschitz_strike`, `optimalBarrier_mono_strike`,
  `valueFunction_benchmark_strict_continuation`: upper drawdown vanishing, monotonicity, strike
  Lipschitz regularity, and benchmark continuation verification (Section 3).
* `exists_wiener_space_drawdown_option_witness`: non-vacuous instantiation on canonical Wiener
  space (`ProbabilityTheory.exists_standard_brownian_motion`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

/-! ### 1. HJB Verification Upper Bound (Lemma 1) -/

section VerificationAndMain

private lemma stoppedPutPayoff_eq_zero_of_log_add_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (hB0 : B 0 ω = 0) {r σ K c x xbar : ℝ} (hK : 0 < K)
    (hxx : x ≤ xbar) (hge_sub : xbar - c ≤ x) (hxbar_ge : Real.log K + c ≤ xbar)
    (τ : Ω → WithTop ℝ≥0) :
    stoppedPutPayoff x xbar r σ K c B τ ω = 0 := by
  rw [stoppedPutPayoff_def]
  cases hσ₁ : min (τ ω) (drawdownTime x xbar r σ c B ω) with
  | top =>
    exact stoppedValueReal_top _
      (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hσ₁
  | coe u =>
    rw [stoppedValueReal_coe _
      (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hσ₁,
      discountedPutPayoff_apply, assetPrice_apply]
    have hu_dd : (u : WithTop ℝ≥0) ≤ drawdownTime x xbar r σ c B ω :=
      hσ₁ ▸ min_le_right _ _
    have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c hcont hB0 hxx hge_sub hu_dd
    have hM_ge : xbar ≤ runningMaxLogPrice x xbar r σ B u ω := by
      rw [runningMaxLogPrice_apply]; exact le_max_left _ _
    have hKu : K ≤ Real.exp (logPrice x r σ B u ω) := by
      rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
    rw [max_eq_right (sub_nonpos.mpr hKu), mul_zero]

private lemma integral_stoppedPutPayoff_eq_zero_of_log_add_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hK : 0 < K) (hxx : x ≤ xbar) (hge_sub : xbar - c ≤ x)
    (hxbar_ge : Real.log K + c ≤ xbar) (τ : Ω → WithTop ℝ≥0) :
    ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P = 0 := by
  have hae : stoppedPutPayoff x xbar r σ K c B τ =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    exact stoppedPutPayoff_eq_zero_of_log_add_le (hcont ω) hB0 hK hxx hge_sub hxbar_ge τ
  rw [integral_congr_ae hae, integral_zero]

/-- Abstract HJB verification lemma (Lemma 1 of `mainrevisionarxiv.tex`,
lines 340–357) on $\mathcal{D} = \{(x, \overline{x}) \in \mathbb{R}^2 : x \le \overline{x}\}$:
for any candidate function $\hat{V} : \mathbb{R}^2 \to \mathbb{R}$ and stopping boundary
$b : \mathbb{R} \to \mathbb{R}$ satisfying piecewise-$C^2$ regularity across $x = b(\overline{x})$,
normal reflection $\partial_{\overline{x}}\hat{V}(\overline{x}, \overline{x}) = 0$, the HJB
variational inequality $(\mathcal{L}\hat{V} - r\hat{V}) \le 0$, and payoff dominance
$(K - e^x)^+ \le \hat{V}(x, \overline{x})$, we have
$V(x, \overline{x}) \le \hat{V}(x, \overline{x})$. -/
theorem hjb_verification_lemma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar)
    (Vhat : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Vhat p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc xbar (Real.log K + c) ∧
        p.1 ∈ Icc (p.2 - c) (Real.log K + c + 1)})
    (hV_d1 : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      DifferentiableAt ℝ (fun u ↦ Vhat u m) z)
    (hV_c1 : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ deriv (fun u ↦ Vhat u m) z) (Ioo (m - c) (Real.log K + c + 1)))
    (hV_d2 : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      z ≠ b m → DifferentiableAt ℝ (deriv (fun u ↦ Vhat u m)) z)
    (hV_c2 : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ deriv (deriv (fun u ↦ Vhat u m)) z)
        (Ioo (m - c) (Real.log K + c + 1) \ {b m}))
    (hV_b2 : ∀ m ∈ Icc xbar (Real.log K + c),
      ∃ M₂ : ℝ, ∀ z ∈ Ioo (m - c) (Real.log K + c + 1), z ≠ b m →
        |deriv (deriv (fun u ↦ Vhat u m)) z| ≤ M₂)
    (hV_dm : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      DifferentiableAt ℝ (fun m' ↦ Vhat z m') m)
    (hV_lipm : ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ m ∈ Icc xbar (Real.log K + c),
      ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      |deriv (fun m' ↦ Vhat z m') m| ≤ L₁ * |z - m|)
    (hV_hjb : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      z ≠ b m → bsGenerator r σ (fun u ↦ Vhat u m) z - r * Vhat z m ≤ 0)
    (hV_payoff : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) m,
      max (K - Real.exp z) 0 ≤ Vhat z m)
    (hV_payoff_init : max (K - Real.exp x) 0 ≤ Vhat x xbar) :
    valueFunction ℱ B P r σ K c x xbar ≤ Vhat x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases lt_or_ge x (xbar - c) with hlt_sub | hge_sub
  · refine le_trans ?_ hV_payoff_init
    refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar (max (K - Real.exp x) 0) ?_
    intro τ _
    have hae : stoppedPutPayoff x xbar r σ K c B τ =ᵐ[P] fun _ ↦ max (K - Real.exp x) 0 := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      have hD0 : drawdownTime x xbar r σ c B ω = 0 :=
        drawdownTime_of_le x xbar r σ c hB0 hxx hlt_sub.le
      have hmin0 : min (τ ω) (drawdownTime x xbar r σ c B ω) = 0 := by
        rw [hD0]; exact min_eq_right bot_le
      rw [stoppedPutPayoff_def,
        stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hmin0]
      simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · rcases le_or_gt xbar (Real.log K + c) with hxk | hxk_gt
    · exact abstract_hjb_verification_bound hB hcont hr hσ hK hc hxx hge_sub hxk Vhat b
        hV_cont hV_d1 hV_c1 hV_d2 hV_c2 hV_b2 hV_dm hV_lipm hV_hjb hV_payoff
    · refine le_trans ?_ ((le_max_right _ _).trans hV_payoff_init)
      refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar 0 fun τ _ ↦
        (integral_stoppedPutPayoff_eq_zero_of_log_add_le hB hcont hK hxx hge_sub hxk_gt.le τ).le

/-- HJB verification upper bound (Lemma 1 of `arXiv:2509.00999v1`):
$V(x, \overline{x}) \le \hat{V}(x, \overline{x})$ for all $(x, \overline{x}) \in \mathcal{D}$
with $\overline{x} - c \le x \le \overline{x} \le \log K + c$, obtained by instantiating
`hjb_verification_lemma` at `smoothPasteGlobal r σ K c` and `optimalBoundaryFn r σ K c`. -/
theorem hjb_verification_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxc : xbar - c ≤ x) (hxk : xbar ≤ Real.log K + c) :
    valueFunction ℱ B P r σ K c x xbar ≤ candidateValue r σ K c x xbar := by
  let a : ℝ := optimalBarrier r σ K c
  have haL : a < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  have hm0_ne : a + 1 ≠ a := by linarith
  have hR_eq : ∀ u : ℝ, smoothPasteRight r σ K c u = valueCase1 r σ K c u (a + 1) := fun u ↦ by
    rw [smoothPasteRight_def]; exact (valueCase1_eq_linear_comb hr hσ hK hc hm0_ne).symm
  have hR_eq_ac : ∀ u : ℝ, smoothPasteRight r σ K c u = valueCase1 r σ K c u (a + c) := fun u ↦ by
    rw [smoothPasteRight_def]
    exact (valueCase1_eq_linear_comb hr hσ hK hc (by linarith : a + c ≠ a)).symm
  have hL_eq : smoothPasteLeft K = fun u ↦ K - Real.exp u := funext (smoothPasteLeft_def K)
  have hdL_val : ∀ u : ℝ, deriv (smoothPasteLeft K) u = -Real.exp u := fun u ↦ by
    rw [hL_eq]; simp
  have hL_cd : ContDiff ℝ 2 (smoothPasteLeft K) := by
    rw [hL_eq]; exact contDiff_const.sub Real.contDiff_exp
  have hR_cd : ContDiff ℝ 2 (smoothPasteRight r σ K c) := by
    rw [show smoothPasteRight r σ K c = fun u ↦
        (K - Real.exp a) * scaleZ r σ (u - a) - σ ^ 2 / 2 * Real.exp a * scaleW r σ (u - a) from
      funext (smoothPasteRight_def r σ K c)]
    have hs : ContDiff ℝ 2 (fun u : ℝ ↦ u - a) := contDiff_id.sub contDiff_const
    have hZ : ContDiff ℝ 2 (fun u : ℝ ↦ scaleZ r σ (u - a)) := by
      simp_rw [scaleZ_def]
      exact ((contDiff_const.mul hs).exp.sub (contDiff_const.mul hs.exp)).div_const _
    have hW : ContDiff ℝ 2 (fun u : ℝ ↦ scaleW r σ (u - a)) := by
      simp_rw [scaleW_def]
      exact contDiff_const.mul (hs.exp.sub (contDiff_const.mul hs).exp)
    exact (contDiff_const.mul hZ).sub (contDiff_const.mul hW)
  have hV2_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) :=
    contDiff_two_valueCase2 r σ K c
  have hV2_y_cd : ∀ m : ℝ, ContDiff ℝ 2 (fun u ↦ valueCase2 r σ K c u m) := fun m ↦
    hV2_cd.comp (contDiff_id.prodMk contDiff_const)
  have hLR_at : smoothPasteLeft K a = smoothPasteRight r σ K c a := by
    rw [smoothPasteLeft_def, hR_eq, valueCase1_at_optimalBarrier hr hσ hK hc hm0_ne]
  have hdLR_at : deriv (smoothPasteLeft K) a = deriv (smoothPasteRight r σ K c) a := by
    have hdR : HasDerivAt (smoothPasteRight r σ K c) (-Real.exp a) a := by
      rw [show smoothPasteRight r σ K c = fun u ↦ valueCase1 r σ K c u (a + 1) from
        funext hR_eq]
      exact hasDerivAt_valueCase1_at_optimalBarrier hr hσ hK hc hm0_ne
    rw [hdL_val a, hdR.deriv]
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Icc xbar (Real.log K + c) ∧ p.1 ∈ Icc (p.2 - c) (Real.log K + c + 1)}
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage continuous_snd).inter
      (IsClosed.and (isClosed_le (continuous_snd.sub continuous_const) continuous_fst)
        (isClosed_le continuous_fst continuous_const))
  have hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ smoothPasteGlobal r σ K c p.1 p.2) S := by
    let S₁ : Set (ℝ × ℝ) := S ∩ {p | p.2 ≤ a + c ∧ p.1 ≤ a}
    let S₂ : Set (ℝ × ℝ) := S ∩ {p | p.2 ≤ a + c ∧ a ≤ p.1}
    let S₃ : Set (ℝ × ℝ) := S ∩ {p | a + c ≤ p.2}
    have hS₁_closed : IsClosed S₁ := hS_closed.inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_fst continuous_const))
    have hS₂_closed : IsClosed S₂ := hS_closed.inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_const continuous_fst))
    have hS₃_closed : IsClosed S₃ := hS_closed.inter (isClosed_le continuous_const continuous_snd)
    have hS₁ : ContinuousOn (fun p : ℝ × ℝ ↦ smoothPasteGlobal r σ K c p.1 p.2) S₁ :=
      (hL_cd.continuous.comp continuous_fst : Continuous (fun p : ℝ × ℝ ↦
        smoothPasteLeft K p.1)).continuousOn.congr fun p ⟨_, hm, hz⟩ ↦ by
        rw [smoothPasteGlobal_def, ite_eq_left hm, ite_eq_left hz]; rfl
    have hS₂ : ContinuousOn (fun p : ℝ × ℝ ↦ smoothPasteGlobal r σ K c p.1 p.2) S₂ :=
      (hR_cd.continuous.comp continuous_fst : Continuous (fun p : ℝ × ℝ ↦
        smoothPasteRight r σ K c p.1)).continuousOn.congr fun p ⟨_, hm, hz⟩ ↦ by
        rw [smoothPasteGlobal_def, ite_eq_left hm]
        split_ifs with hle
        · change smoothPasteLeft K p.1 = smoothPasteRight r σ K c p.1
          rw [le_antisymm hle hz]; exact hLR_at
        · rfl
    have hS₃ : ContinuousOn (fun p : ℝ × ℝ ↦ smoothPasteGlobal r σ K c p.1 p.2) S₃ :=
      hV2_cd.continuous.continuousOn.congr fun p ⟨⟨_, hpx⟩, hm⟩ ↦ by
        dsimp only; rw [smoothPasteGlobal_def]
        split_ifs with hle hle2
        · have hm_eq : p.2 = a + c := le_antisymm hle hm
          have hza : a ≤ p.1 := by linarith [hpx.1]
          have hz_eq : p.1 = a := le_antisymm hle2 hza
          rw [hm_eq, hz_eq, hLR_at, valueCase2_at_add hr hσ hc, ← hR_eq_ac]
        · have hm_eq : p.2 = a + c := le_antisymm hle hm
          rw [hm_eq, valueCase2_at_add hr hσ hc, ← hR_eq_ac]
        · rfl
    have hunion : S = S₁ ∪ S₂ ∪ S₃ := by
      ext p; simp only [S₁, S₂, S₃, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hp
        rcases le_or_gt p.2 (a + c) with h1 | h1
        · rcases le_or_gt p.1 a with h2 | h2
          · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
          · exact Or.inl (Or.inr ⟨hp, h1, h2.le⟩)
        · exact Or.inr ⟨hp, h1.le⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hunion]
    exact (hS₁.union_of_isClosed hS₂ hS₁_closed hS₂_closed).union_of_isClosed hS₃
      (hS₁_closed.union hS₂_closed) hS₃_closed
  have h_le_d1 : ∀ m : ℝ, m ≤ a + c → ∀ z : ℝ,
      HasDerivAt (fun u ↦ smoothPasteGlobal r σ K c u m)
        (if z ≤ a then deriv (smoothPasteLeft K) z
          else deriv (smoothPasteRight r σ K c) z) z := by
    intro m hm z
    have hsp_eq : (fun u ↦ smoothPasteGlobal r σ K c u m) =
        fun u ↦ if u ≤ a then smoothPasteLeft K u else smoothPasteRight r σ K c u := by
      ext u; rw [smoothPasteGlobal_def, ite_eq_left hm]
    rw [hsp_eq]
    rcases lt_trichotomy z a with hz | rfl | hz
    · rw [ite_eq_left hz.le]
      refine ((hL_cd.differentiable (OfNat.ofNat_ne_zero 2) z).hasDerivAt).congr_of_eventuallyEq
        ?_
      filter_upwards [Iio_mem_nhds hz] with u hu
      rw [ite_eq_left (mem_Iio.mp hu).le]
    · rw [ite_eq_left le_rfl]
      have hleft : HasDerivWithinAt
          (fun u ↦ if u ≤ a then smoothPasteLeft K u else smoothPasteRight r σ K c u)
          (deriv (smoothPasteLeft K) a) (Iic a) a :=
        ((hL_cd.differentiable (OfNat.ofNat_ne_zero 2) a).hasDerivAt.hasDerivWithinAt).congr
          (fun u hu ↦ by rw [ite_eq_left (mem_Iic.mp hu)]) (by rw [ite_eq_left le_rfl])
      have hright : HasDerivWithinAt
          (fun u ↦ if u ≤ a then smoothPasteLeft K u else smoothPasteRight r σ K c u)
          (deriv (smoothPasteLeft K) a) (Ici a) a := by
        rw [hdLR_at]
        refine ((hR_cd.differentiable
          (OfNat.ofNat_ne_zero 2) a).hasDerivAt.hasDerivWithinAt).congr (fun u hu ↦ ?_)
          (by rw [ite_eq_left le_rfl, hLR_at])
        rcases (mem_Ici.mp hu).eq_or_lt with heq | hgt
        · rw [← heq, ite_eq_left le_rfl, hLR_at]
        · rw [ite_eq_right hgt.not_ge]
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · rw [ite_eq_right hz.not_ge]
      refine ((hR_cd.differentiable (OfNat.ofNat_ne_zero 2) z).hasDerivAt).congr_of_eventuallyEq
        ?_
      filter_upwards [Ioi_mem_nhds hz] with u hu
      rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hu))]
  have hV_d1 : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      DifferentiableAt ℝ (fun u ↦ smoothPasteGlobal r σ K c u m) z := by
    intro m _ z _
    by_cases hm : m ≤ a + c
    · exact (h_le_d1 m hm z).differentiableAt
    · have heq : (fun u ↦ smoothPasteGlobal r σ K c u m) = fun u ↦ valueCase2 r σ K c u m := by
        ext u; rw [smoothPasteGlobal_def, ite_eq_right hm]
      rw [heq]; exact (hV2_y_cd m).differentiable (OfNat.ofNat_ne_zero 2) z
  have hV_c1 : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ deriv (fun u ↦ smoothPasteGlobal r σ K c u m) z)
        (Ioo (m - c) (Real.log K + c + 1)) := by
    intro m _
    by_cases hm : m ≤ a + c
    · have hd_eq : (fun z ↦ deriv (fun u ↦ smoothPasteGlobal r σ K c u m) z) =
          fun z ↦ if z ≤ a then deriv (smoothPasteLeft K) z
            else deriv (smoothPasteRight r σ K c) z :=
        funext fun z ↦ (h_le_d1 m hm z).deriv
      rw [hd_eq]
      have hcL : Continuous (deriv (smoothPasteLeft K)) :=
        (hL_cd.of_le one_le_two).continuous_deriv le_rfl
      have hcR : Continuous (deriv (smoothPasteRight r σ K c)) :=
        (hR_cd.of_le one_le_two).continuous_deriv le_rfl
      have hc_left : ContinuousOn (fun z ↦ if z ≤ a then deriv (smoothPasteLeft K) z
          else deriv (smoothPasteRight r σ K c) z) (Iic a) :=
        hcL.continuousOn.congr fun z hz ↦ by rw [ite_eq_left (mem_Iic.mp hz)]
      have hc_right : ContinuousOn (fun z ↦ if z ≤ a then deriv (smoothPasteLeft K) z
          else deriv (smoothPasteRight r σ K c) z) (Ici a) :=
        hcR.continuousOn.congr fun z hz ↦ by
          rcases (mem_Ici.mp hz).eq_or_lt with heq | hgt
          · rw [← heq, ite_eq_left le_rfl, hdLR_at]
          · rw [ite_eq_right hgt.not_ge]
      have hunion := hc_left.union_of_isClosed hc_right isClosed_Iic isClosed_Ici
      rw [Iic_union_Ici] at hunion
      exact hunion.mono (subset_univ _)
    · have heq : (fun u ↦ smoothPasteGlobal r σ K c u m) = fun u ↦ valueCase2 r σ K c u m := by
        ext u; rw [smoothPasteGlobal_def, ite_eq_right hm]
      rw [heq]; exact ((hV2_y_cd m).of_le one_le_two).continuous_deriv le_rfl |>.continuousOn
  have h_b_eq : ∀ m ∈ Icc xbar (Real.log K + c), m ≤ a + c →
      optimalBoundaryFn r σ K c m = a := by
    intro m _ hm
    rw [optimalBoundaryFn_def, ite_eq_left (by linarith : m < Real.log K + c),
      max_eq_left (by linarith)]
  have hV_d2 : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      z ≠ optimalBoundaryFn r σ K c m →
      DifferentiableAt ℝ (deriv (fun u ↦ smoothPasteGlobal r σ K c u m)) z := by
    intro m hm z _ hzb
    by_cases hmc : m ≤ a + c
    · have hza : z ≠ a := by rwa [h_b_eq m hm hmc] at hzb
      have hd_eq : deriv (fun u ↦ smoothPasteGlobal r σ K c u m) =
          fun u ↦ if u ≤ a then deriv (smoothPasteLeft K) u
            else deriv (smoothPasteRight r σ K c) u :=
        funext fun u ↦ (h_le_d1 m hmc u).deriv
      rw [hd_eq]
      rcases lt_or_gt_of_ne hza with hz | hz
      · refine (((hL_cd.deriv' (n := 1)).differentiable one_ne_zero z)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hz] with u hu
        rw [ite_eq_left (mem_Iio.mp hu).le]
      · refine (((hR_cd.deriv' (n := 1)).differentiable one_ne_zero z)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hz] with u hu
        rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hu))]
    · have heq : (fun u ↦ smoothPasteGlobal r σ K c u m) = fun u ↦ valueCase2 r σ K c u m := by
        ext u; rw [smoothPasteGlobal_def, ite_eq_right hmc]
      rw [heq]; exact ((hV2_y_cd m).deriv' (n := 1)).differentiable one_ne_zero z
  have hV_c2 : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ deriv (deriv (fun u ↦ smoothPasteGlobal r σ K c u m)) z)
        (Ioo (m - c) (Real.log K + c + 1) \ {optimalBoundaryFn r σ K c m}) := by
    intro m hm
    by_cases hmc : m ≤ a + c
    · rw [h_b_eq m hm hmc]
      have hc2L : Continuous (deriv (deriv (smoothPasteLeft K))) :=
        (hL_cd.deriv' (n := 1)).continuous_deriv le_rfl
      have hc2R : Continuous (deriv (deriv (smoothPasteRight r σ K c))) :=
        (hR_cd.deriv' (n := 1)).continuous_deriv le_rfl
      have hd_eq : deriv (fun u ↦ smoothPasteGlobal r σ K c u m) =
          fun u ↦ if u ≤ a then deriv (smoothPasteLeft K) u
            else deriv (smoothPasteRight r σ K c) u :=
        funext fun u ↦ (h_le_d1 m hmc u).deriv
      intro z hz
      have hza : z ≠ a := by simpa using hz.2
      rcases lt_or_gt_of_ne hza with hlt | hgt
      · have hev : deriv (deriv (fun u ↦ smoothPasteGlobal r σ K c u m)) =ᶠ[𝓝 z]
            deriv (deriv (smoothPasteLeft K)) := by
          filter_upwards [Iio_mem_nhds hlt] with u hu
          have hev1 : deriv (fun w ↦ smoothPasteGlobal r σ K c w m) =ᶠ[𝓝 u]
              deriv (smoothPasteLeft K) := by
            filter_upwards [Iio_mem_nhds (mem_Iio.mp hu)] with w hw
            rw [hd_eq]; dsimp only; rw [ite_eq_left (mem_Iio.mp hw).le]
          exact hev1.deriv_eq
        exact (hc2L.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
      · have hev : deriv (deriv (fun u ↦ smoothPasteGlobal r σ K c u m)) =ᶠ[𝓝 z]
            deriv (deriv (smoothPasteRight r σ K c)) := by
          filter_upwards [Ioi_mem_nhds hgt] with u hu
          have hev1 : deriv (fun w ↦ smoothPasteGlobal r σ K c w m) =ᶠ[𝓝 u]
              deriv (smoothPasteRight r σ K c) := by
            filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hu)] with w hw
            rw [hd_eq]; dsimp only; rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hw))]
          exact hev1.deriv_eq
        exact (hc2R.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
    · have heq : (fun u ↦ smoothPasteGlobal r σ K c u m) = fun u ↦ valueCase2 r σ K c u m := by
        ext u; rw [smoothPasteGlobal_def, ite_eq_right hmc]
      rw [heq]
      exact ((hV2_y_cd m).deriv' (n := 1)).continuous_deriv le_rfl |>.continuousOn
  have hV_b2 : ∀ m ∈ Icc xbar (Real.log K + c),
      ∃ M₂ : ℝ, ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
        z ≠ optimalBoundaryFn r σ K c m →
        |deriv (deriv (fun u ↦ smoothPasteGlobal r σ K c u m)) z| ≤ M₂ := by
    intro m hm
    obtain ⟨CL2, hCL2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hL_cd.deriv' (n := 1)).continuous_deriv le_rfl).continuousOn
      (s := Icc (m - c) (Real.log K + c + 1))
    obtain ⟨CR2, hCR2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hR_cd.deriv' (n := 1)).continuous_deriv le_rfl).continuousOn
      (s := Icc (m - c) (Real.log K + c + 1))
    obtain ⟨CV2, hCV2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hV2_y_cd m).deriv' (n := 1)).continuous_deriv le_rfl).continuousOn
      (s := Icc (m - c) (Real.log K + c + 1))
    refine ⟨max (max CL2 CR2) CV2, fun z hz hzb ↦ ?_⟩
    have hz_icc : z ∈ Icc (m - c) (Real.log K + c + 1) := ⟨hz.1.le, hz.2.le⟩
    by_cases hmc : m ≤ a + c
    · have hza : z ≠ a := by rwa [h_b_eq m hm hmc] at hzb
      have hd_eq : deriv (fun u ↦ smoothPasteGlobal r σ K c u m) =
          fun u ↦ if u ≤ a then deriv (smoothPasteLeft K) u
            else deriv (smoothPasteRight r σ K c) u :=
        funext fun u ↦ (h_le_d1 m hmc u).deriv
      rcases lt_or_gt_of_ne hza with hlt | hgt
      · have hev : deriv (fun w ↦ smoothPasteGlobal r σ K c w m) =ᶠ[𝓝 z]
            deriv (smoothPasteLeft K) := by
          filter_upwards [Iio_mem_nhds hlt] with w hw
          rw [hd_eq]; dsimp only; rw [ite_eq_left (mem_Iio.mp hw).le]
        rw [hev.deriv_eq]
        exact le_trans (by simpa [Real.norm_eq_abs] using hCL2 z hz_icc)
          ((le_max_left CL2 CR2).trans (le_max_left _ CV2))
      · have hev : deriv (fun w ↦ smoothPasteGlobal r σ K c w m) =ᶠ[𝓝 z]
            deriv (smoothPasteRight r σ K c) := by
          filter_upwards [Ioi_mem_nhds hgt] with w hw
          rw [hd_eq]; dsimp only; rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hw))]
        rw [hev.deriv_eq]
        exact le_trans (by simpa [Real.norm_eq_abs] using hCR2 z hz_icc)
          ((le_max_right CL2 CR2).trans (le_max_left _ CV2))
    · have heq : (fun u ↦ smoothPasteGlobal r σ K c u m) = fun u ↦ valueCase2 r σ K c u m := by
        ext u; rw [smoothPasteGlobal_def, ite_eq_right hmc]
      rw [heq]
      exact le_trans (by simpa [Real.norm_eq_abs] using hCV2 z hz_icc) (le_max_right _ _)
  have h_m_deriv : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      HasDerivAt (fun m' ↦ smoothPasteGlobal r σ K c z m')
        (if m ≤ a + c then 0 else deriv (fun m' ↦ valueCase2 r σ K c z m') m) m := by
    intro m _ z hz
    rcases lt_trichotomy m (a + c) with hm | rfl | hm
    · rw [ite_eq_left hm.le]
      have hsp_c : ∀ m' ≤ a + c, smoothPasteGlobal r σ K c z m' =
          if z ≤ a then smoothPasteLeft K z else smoothPasteRight r σ K c z := fun m' hm' ↦ by
        rw [smoothPasteGlobal_def, ite_eq_left hm']
      refine (hasDerivAt_const m
        (if z ≤ a then smoothPasteLeft K z else smoothPasteRight r σ K c z)).congr_of_eventuallyEq
        ?_
      filter_upwards [Iio_mem_nhds hm] with m' hm'
      exact hsp_c m' (mem_Iio.mp hm').le
    · rw [ite_eq_left le_rfl]
      have hza : a < z := by linarith [hz.1]
      have hR_val : valueCase2 r σ K c z (a + c) = smoothPasteRight r σ K c z := by
        rw [valueCase2_at_add hr hσ hc, ← hR_eq_ac]
      have hsp_eq : ∀ m' : ℝ, smoothPasteGlobal r σ K c z m' =
          if m' ≤ a + c then smoothPasteRight r σ K c z else valueCase2 r σ K c z m' := by
        intro m'; rw [smoothPasteGlobal_def]; split_ifs with h1 h2
        · exact absurd hza h2.not_gt
        · rfl
        · rfl
      have hleft : HasDerivWithinAt (fun m' ↦ smoothPasteGlobal r σ K c z m')
          0 (Iic (a + c)) (a + c) :=
        ((hasDerivAt_const (a + c) (smoothPasteRight r σ K c z)).hasDerivWithinAt).congr
          (fun m' hm' ↦ by rw [hsp_eq, ite_eq_left (mem_Iic.mp hm')])
          (by rw [hsp_eq, ite_eq_left le_rfl])
      have hright : HasDerivWithinAt (fun m' ↦ smoothPasteGlobal r σ K c z m')
          0 (Ici (a + c)) (a + c) := by
        refine ((hasDerivAt_valueCase2_xbar_at_add hr hσ hK hc z).hasDerivWithinAt).congr
          (fun m' hm' ↦ ?_) (by rw [hsp_eq, ite_eq_left le_rfl, hR_val])
        rcases (mem_Ici.mp hm').eq_or_lt with heq | hgt
        · rw [← heq, hsp_eq, ite_eq_left le_rfl, hR_val]
        · rw [hsp_eq, ite_eq_right hgt.not_ge]
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · rw [ite_eq_right hm.not_ge]
      have hv2_d : DifferentiableAt ℝ (fun m' ↦ valueCase2 r σ K c z m') m :=
        (hV2_cd.differentiable (OfNat.ofNat_ne_zero 2)).differentiableAt.comp
          m (differentiableAt_const z |>.prodMk differentiableAt_id)
      refine hv2_d.hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hm] with m' hm'
      rw [smoothPasteGlobal_def, ite_eq_right (not_le.mpr (mem_Ioi.mp hm'))]
  have hV_dm : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      DifferentiableAt ℝ (fun m' ↦ smoothPasteGlobal r σ K c z m') m :=
    fun m hm z hz ↦ (h_m_deriv m hm z hz).differentiableAt
  have hV_lipm : ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ m ∈ Icc xbar (Real.log K + c),
      ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      |deriv (fun m' ↦ smoothPasteGlobal r σ K c z m') m| ≤ L₁ * |z - m| := by
    let dfm : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ valueCase2 r σ K c q.1 q.2) p (0, 1)
    have hdfm_cd : ContDiff ℝ 1 dfm := (hV2_cd.fderiv_right le_rfl).clm_apply contDiff_const
    let a₀ : ℝ := xbar - c
    let b₀ : ℝ := Real.log K + c + 1
    obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hdfm_cd.continuous_fderiv one_ne_zero).continuousOn (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀)
    let L₁ : ℝ := max M1 0 + 1
    refine ⟨L₁, by positivity, fun m hm z hz ↦ ?_⟩
    rw [(h_m_deriv m hm z hz).deriv]
    split_ifs
    · rw [abs_zero]; exact mul_nonneg (by positivity) (abs_nonneg _)
    · have hm_ab : m ∈ Icc a₀ b₀ := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hz_ab : z ∈ Icc a₀ b₀ := ⟨by linarith [hz.1, hm.1], hz.2.le⟩
      have hderiv_eq : ∀ y' : ℝ, deriv (fun m' ↦ valueCase2 r σ K c y' m') m = dfm (y', m) :=
        fun y' ↦ by
          have ha : HasDerivAt (fun w : ℝ ↦ (y', w)) ((0 : ℝ), (1 : ℝ)) m :=
            (hasDerivAt_const m y').prodMk (hasDerivAt_id m)
          exact ((hV2_cd.differentiable
            (OfNat.ofNat_ne_zero 2)).differentiableAt.hasFDerivAt.comp_hasDerivAt m ha).deriv
      have hdiag0 : dfm (m, m) = 0 := by
        rw [← hderiv_eq m]; exact (hasDerivAt_valueCase2_xbar_diag hr hσ hc K m).deriv
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := dfm) (f' := fderiv ℝ dfm) (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀) (C := L₁)
        (x := (m, m)) (y := (z, m))
        (fun p _ ↦ (hdfm_cd.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt)
        (fun p hp ↦ (hM1 p hp).trans (by change M1 ≤ max M1 0 + 1; linarith [le_max_left M1 0]))
        ((convex_Icc a₀ b₀).prod (convex_Icc a₀ b₀)) ⟨hm_ab, hm_ab⟩ ⟨hz_ab, hm_ab⟩
      rw [hderiv_eq z]
      simpa [hdiag0, Prod.norm_def] using hmvt
  have hV_hjb : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      z ≠ optimalBoundaryFn r σ K c m →
      bsGenerator r σ (fun u ↦ smoothPasteGlobal r σ K c u m) z -
        r * smoothPasteGlobal r σ K c z m ≤ 0 := by
    intro m hm z _ hzb
    by_cases hmc : m ≤ a + c
    · have hza : z ≠ a := by rwa [h_b_eq m hm hmc] at hzb
      rcases lt_or_gt_of_ne hza with hlt | hgt
      · have hev : (fun u ↦ smoothPasteGlobal r σ K c u m) =ᶠ[𝓝 z] smoothPasteLeft K := by
          filter_upwards [Iio_mem_nhds hlt] with u hu
          rw [smoothPasteGlobal_def, ite_eq_left hmc, ite_eq_left (mem_Iio.mp hu).le]
        have hd1 : deriv (fun u ↦ smoothPasteGlobal r σ K c u m) z = -Real.exp z := by
          rw [hev.deriv_eq, hdL_val z]
        have hd2 : deriv (deriv (fun u ↦ smoothPasteGlobal r σ K c u m)) z = -Real.exp z := by
          have hev1 : deriv (fun u ↦ smoothPasteGlobal r σ K c u m) =ᶠ[𝓝 z]
              fun u ↦ -Real.exp u := by
            filter_upwards [Iio_mem_nhds hlt] with u hu
            have hev_u : (fun w ↦ smoothPasteGlobal r σ K c w m) =ᶠ[𝓝 u] smoothPasteLeft K := by
              filter_upwards [Iio_mem_nhds (mem_Iio.mp hu)] with w hw
              rw [smoothPasteGlobal_def, ite_eq_left hmc, ite_eq_left (mem_Iio.mp hw).le]
            rw [hev_u.deriv_eq, hdL_val u]
          rw [hev1.deriv_eq]; exact (Real.hasDerivAt_exp z).neg.deriv
        rw [bsGenerator_def, hd1, hd2, hev.eq_of_nhds, smoothPasteLeft_def]
        nlinarith [mul_pos hr hK]
      · have hev : (fun u ↦ smoothPasteGlobal r σ K c u m) =ᶠ[𝓝 z]
            fun u ↦ valueCase1 r σ K c u (a + 1) := by
          filter_upwards [Ioi_mem_nhds hgt] with u hu
          rw [smoothPasteGlobal_def, ite_eq_left hmc, ite_eq_right (not_le.mpr (mem_Ioi.mp hu)),
            hR_eq u]
        have hd1 : deriv (fun u ↦ smoothPasteGlobal r σ K c u m) z =
            deriv (fun u ↦ valueCase1 r σ K c u (a + 1)) z := hev.deriv_eq
        have hd2 : deriv (deriv (fun u ↦ smoothPasteGlobal r σ K c u m)) z =
            deriv (deriv (fun u ↦ valueCase1 r σ K c u (a + 1))) z := by
          have hev1 : deriv (fun u ↦ smoothPasteGlobal r σ K c u m) =ᶠ[𝓝 z]
              deriv (fun u ↦ valueCase1 r σ K c u (a + 1)) := by
            filter_upwards [Ioi_mem_nhds hgt] with u hu
            have hev_u : (fun w ↦ smoothPasteGlobal r σ K c w m) =ᶠ[𝓝 u]
                fun w ↦ valueCase1 r σ K c w (a + 1) := by
              filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hu)] with w hw
              rw [smoothPasteGlobal_def, ite_eq_left hmc,
                ite_eq_right (not_le.mpr (mem_Ioi.mp hw)), hR_eq w]
            exact hev_u.deriv_eq
          exact hev1.deriv_eq
        rw [bsGenerator_def, hd1, hd2, hev.eq_of_nhds, ← bsGenerator_def,
          bsGenerator_valueCase1_sub hr hσ hK hc hm0_ne]
    · have heq : (fun u ↦ smoothPasteGlobal r σ K c u m) = fun u ↦ valueCase2 r σ K c u m := by
        ext u; rw [smoothPasteGlobal_def, ite_eq_right hmc]
      have heqz : smoothPasteGlobal r σ K c z m = valueCase2 r σ K c z m := congrFun heq z
      rw [heq, heqz, bsGenerator_valueCase2_sub hr hσ]
  have hV_payoff : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) m,
      max (K - Real.exp z) 0 ≤ smoothPasteGlobal r σ K c z m := by
    intro m hm z hz
    rw [smoothPasteGlobal_eq_candidateValue hr hσ hK hc hz.1 hz.2 hm.2]
    exact payoff_le_candidateValue hr hσ hK hc hz.2
  rw [← smoothPasteGlobal_eq_candidateValue hr hσ hK hc hxc hxx hxk]
  exact hjb_verification_lemma hB hcont hr hσ hK hc hxx
    (smoothPasteGlobal r σ K c) (optimalBoundaryFn r σ K c)
    hV_cont hV_d1 hV_c1 hV_d2 hV_c2 hV_b2 hV_dm hV_lipm hV_hjb hV_payoff
    (hV_payoff xbar ⟨le_rfl, hxk⟩ x ⟨hxc, hxx⟩)

/-! ### 2. Optimality of $\tau^*$ and Main Pricing Theorem (Theorem 1) -/

/-- The downward barrier stopping time $\tau^* = \inf\{t \ge 0 : X_t \le a^*\}$ achieves the
candidate value $\hat{V}(x, \overline{x})$ on $\mathcal{D}$
(Section 2.3, Eq. (29), Eq. (49)). -/
theorem expectation_optimalStoppingTime_eq_candidateValue {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) :
    ∫ ω, stoppedPutPayoff x xbar r σ K c B
      (optimalStoppingTime x r σ (optimalBarrier r σ K c) B) ω ∂P =
      candidateValue r σ K c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := optimalBarrier r σ K c
  have haL : a < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  let τStar : Ω → WithTop ℝ≥0 := optimalStoppingTime x r σ a B
  let τD : Ω → WithTop ℝ≥0 := drawdownTime x xbar r σ c B
  by_cases hstop : x ≤ optimalBoundaryFn r σ K c xbar
  · have hcand : candidateValue r σ K c x xbar = max (K - Real.exp x) 0 :=
      (candidateValue_eq_payoff_iff hr hσ hK hc hxx).mpr hstop
    rw [hcand]
    have hae : stoppedPutPayoff x xbar r σ K c B τStar =ᵐ[P]
        fun _ ↦ max (K - Real.exp x) 0 := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
      rcases le_or_gt x a with hxa | hax
      · have hτ0 : τStar ω = 0 := by
          dsimp only [τStar]; rw [optimalStoppingTime_eq_lowerHitTime]
          exact lowerHitTime_of_le hW0 hxa
        have hmin0 : min (τStar ω) (τD ω) = 0 := by rw [hτ0]; exact min_eq_left bot_le
        rw [stoppedPutPayoff_def,
          stoppedValueReal_coe _ (fun ω' ↦ min (τStar ω') (τD ω')) hmin0]
        simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
      · rcases le_or_gt x (xbar - c) with hxc_le | hxc_gt
        · have hD0 : τD ω = 0 := drawdownTime_of_le x xbar r σ c hB0 hxx hxc_le
          have hmin0 : min (τStar ω) (τD ω) = 0 := by rw [hD0]; exact min_eq_right bot_le
          rw [stoppedPutPayoff_def,
            stoppedValueReal_coe _ (fun ω' ↦ min (τStar ω') (τD ω')) hmin0]
          simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
        · have hxbar_ge : Real.log K + c ≤ xbar := by
            by_contra hlt
            push Not at hlt
            rw [optimalBoundaryFn_def] at hstop
            split_ifs at hstop
            · rcases le_max_iff.mp hstop with h1 | h2 <;> linarith
            · linarith
          have hKx : K ≤ Real.exp x := by
            rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
          have hpay0 : max (K - Real.exp x) 0 = 0 := max_eq_right (sub_nonpos.mpr hKx)
          rw [hpay0]
          exact stoppedPutPayoff_eq_zero_of_log_add_le (hcont ω) hB0 hK hxx hxc_gt.le hxbar_ge
            τStar
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · push Not at hstop
    have hxbar_lt : xbar < Real.log K + c := by
      by_contra hge
      push Not at hge
      rw [optimalBoundaryFn_def] at hstop
      split_ifs at hstop <;> linarith
    have hax : a < x := by
      rw [optimalBoundaryFn_def] at hstop
      split_ifs at hstop; linarith [le_max_left a (xbar - c)]
    have hxc_lt : xbar - c < x := by
      rw [optimalBoundaryFn_def] at hstop
      split_ifs at hstop; exact lt_of_le_of_lt (le_max_right a (xbar - c)) hstop
    have hxc : xbar - c ≤ x := hxc_lt.le
    let τU : Ω → WithTop ℝ≥0 := upperHitTime (driftWiener r σ B) x (Real.log K + c)
    let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (min (τStar ω) (τD ω)) (τU ω)
    have hτStar_st : IsStoppingTime ℱ τStar :=
      isStoppingTime_optimalStoppingTime x r σ a hB.adapted hcont
    have hτD_st : IsStoppingTime ℱ τD := isStoppingTime_drawdownTime x xbar r σ c hB.adapted hcont
    have hτU_st : IsStoppingTime ℱ τU :=
      isStoppingTime_upperHitTime (adapted_driftWiener r σ hB.adapted)
        (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x (Real.log K + c)
    have hρ_st : IsStoppingTime ℱ ρ := (hτStar_st.min hτD_st).min hτU_st
    have hρ_le : ∀ ω, ρ ω ≤ min (τD ω) (τU ω) := fun ω ↦ min_le_min_right _ (min_le_right _ _)
    let F0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
      Real.exp (-r * (t : ℝ)) *
        smoothPasteGlobal r σ K c (logPrice x r σ B t ω) (runningMaxLogPrice x xbar r σ B t ω)
    obtain ⟨hup, hlo, hint_F0⟩ :=
      integral_stopped_exp_neg_mul_smoothPasteGlobal_bounds
        hB hcont hr hσ hK hc hxx hxc hxbar_lt.le hρ_st hρ_le
    have hge_a : ∀ {ω : Ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
        a ≤ logPrice x r σ B t ω := by
      intro ω hB0 t ht
      have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
      have ht_star : (t : WithTop ℝ≥0) ≤ lowerHitTime (driftWiener r σ B) x a ω := by
        rw [← optimalStoppingTime_eq_lowerHitTime]
        exact (ht.trans (min_le_left _ _)).trans (min_le_left _ _)
      rw [logPrice_eq_add_driftWiener]
      exact le_add_of_le_lowerHitTime (continuous_driftWiener r σ (hcont ω)) hW0 hax.le ht_star
    have hF0_eq : ∫ ω, stoppedValueReal F0 ρ ω ∂P = candidateValue r σ K c x xbar := by
      rw [← smoothPasteGlobal_eq_candidateValue hr hσ hK hc hxc hxx hxbar_lt.le]
      exact le_antisymm hup (hlo hge_a)
    have hae_fin := ae_min_drawdownTime_upperHitTime_lt_top
      (c := c) (r := r) hB hcont hσ hxx hxbar_lt.le
    have hae_eq : stoppedPutPayoff x xbar r σ K c B τStar =ᵐ[P] stoppedValueReal F0 ρ := by
      filter_upwards [hB.eval_zero_ae_eq_zero, hae_fin] with ω hB0 hfin
      have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
      let σ₁ : WithTop ℝ≥0 := min (τStar ω) (τD ω)
      rcases le_or_gt σ₁ (τU ω) with hle | hgt
      · have hρ_eq : ρ ω = σ₁ := min_eq_left hle
        have hσ₁_fin : σ₁ < ⊤ := by
          rcases min_lt_iff.mp hfin with hD_fin | hU_fin
          · exact lt_of_le_of_lt (min_le_right _ _) hD_fin
          · exact lt_of_le_of_lt hle hU_fin
        cases hσ₁ : σ₁ with
        | top => exact absurd (hσ₁ ▸ hσ₁_fin) (lt_irrefl _)
        | coe u =>
          have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hσ₁
          rw [stoppedPutPayoff_def,
            stoppedValueReal_coe _ (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁,
            stoppedValueReal_coe F0 _ hρ_u]
          dsimp only [F0]
          rw [discountedPutPayoff_apply, assetPrice_apply]
          congr 1
          have hu_dd : (u : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
          have hu_U : (u : WithTop ℝ≥0) ≤ τU ω := hσ₁ ▸ hle
          have h1 : runningMaxLogPrice x xbar r σ B u ω - c ≤ logPrice x r σ B u ω :=
            le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc hu_dd
          have h2 : logPrice x r σ B u ω ≤ runningMaxLogPrice x xbar r σ B u ω := by
            rw [runningMaxLogPrice_apply]
            exact le_max_of_le_right (le_processRunningMax_of_mem_Icc
              (continuous_logPrice x r σ (hcont ω)) ⟨(zero_le : (0 : ℝ≥0) ≤ u), le_rfl⟩)
          have h3 : runningMaxLogPrice x xbar r σ B u ω ≤ Real.log K + c := by
            rw [runningMaxLogPrice_apply, max_le_iff]
            refine ⟨hxbar_lt.le, ?_⟩
            obtain ⟨v, hv, hv_eq⟩ :=
              exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
            rw [← hv_eq, logPrice_eq_add_driftWiener]
            exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
              (hxx.trans hxbar_lt.le) ((WithTop.coe_le_coe.mpr hv.2).trans hu_U)
          have h3_lt : runningMaxLogPrice x xbar r σ B u ω < Real.log K + c :=
            lt_of_le_of_ne h3 fun heq ↦ ?_
          · rw [smoothPasteGlobal_eq_candidateValue hr hσ hK hc h1 h2 h3, eq_comm,
              candidateValue_eq_payoff_iff hr hσ hK hc h2, optimalBoundaryFn_def]
            split_ifs
            have hmin_eq : min (τStar ω) (τD ω) = (u : WithTop ℝ≥0) := hσ₁
            rcases min_cases (τStar ω) (τD ω) with ⟨hstar_u, _⟩ | ⟨hD_u, _⟩
            · have hstar_eq : τStar ω = (u : WithTop ℝ≥0) := hstar_u.symm.trans hmin_eq
              dsimp only [τStar] at hstar_eq
              have hspec := (lowerHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
                hW0 hax.le (by rw [← optimalStoppingTime_eq_lowerHitTime]; exact hstar_eq ▸
                  WithTop.coe_lt_top u)).1
              have huntop : (lowerHitTime (driftWiener r σ B) x a ω).untopD 0 = u := by
                rw [← optimalStoppingTime_eq_lowerHitTime, hstar_eq]; rfl
              rw [huntop] at hspec
              have hXu : logPrice x r σ B u ω = a := by rw [logPrice_eq_add_driftWiener, hspec]
              rw [hXu]; exact le_max_left a _
            · have hD_eq : τD ω = (u : WithTop ℝ≥0) := hD_u.symm.trans hmin_eq
              dsimp only [τD] at hD_eq
              have hspec := (drawdownTime_spec_of_lt_top x xbar r σ c (hcont ω) hB0 hxx
                hxc_lt (hD_eq ▸ WithTop.coe_lt_top u)).1
              have huntop : (drawdownTime x xbar r σ c B ω).untopD 0 = u := by rw [hD_eq]; rfl
              rw [huntop] at hspec
              exact le_max_of_le_right (by linarith)
          · obtain ⟨v, hv, hv_eq⟩ :=
              exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
            have hv_le_U : (v : WithTop ℝ≥0) ≤ τU ω := (WithTop.coe_le_coe.mpr hv.2).trans hu_U
            have hU_le_v : τU ω ≤ (v : WithTop ℝ≥0) := by
              dsimp only [τU]; rw [upperHitTime_def]
              refine hittingAfter_le_of_mem zero_le ?_
              simp only [mem_Ici]
              have hXv_eq : x + driftWiener r σ B v ω = Real.log K + c := by
                rw [← logPrice_eq_add_driftWiener, hv_eq]
                rw [runningMaxLogPrice_apply] at heq
                rcases max_cases xbar (processRunningMax (logPrice x r σ B) u ω) with
                  ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
              exact sub_le_iff_le_add'.mpr hXv_eq.ge
            have hv_eq_U : (v : WithTop ℝ≥0) = τU ω := le_antisymm hv_le_U hU_le_v
            have hu_eq_U : (u : WithTop ℝ≥0) = τU ω :=
              le_antisymm hu_U (hv_eq_U ▸ WithTop.coe_le_coe.mpr hv.2)
            have hU_fin : τU ω < ⊤ := hu_eq_U ▸ WithTop.coe_lt_top u
            have hspecU := (upperHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
              hW0 (hxx.trans hxbar_lt.le) hU_fin).1
            have huntopU : (τU ω).untopD 0 = u := by rw [← hu_eq_U]; rfl
            rw [huntopU] at hspecU
            have hXu_U : logPrice x r σ B u ω = Real.log K + c := by
              rw [logPrice_eq_add_driftWiener, hspecU]
            have hmin_eq : min (τStar ω) (τD ω) = (u : WithTop ℝ≥0) := hσ₁
            rcases min_cases (τStar ω) (τD ω) with ⟨hstar_u, _⟩ | ⟨hD_u, _⟩
            · have hstar_eq : τStar ω = (u : WithTop ℝ≥0) := hstar_u.symm.trans hmin_eq
              dsimp only [τStar] at hstar_eq
              have hspec := (lowerHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
                hW0 hax.le (by rw [← optimalStoppingTime_eq_lowerHitTime]; exact hstar_eq ▸
                  WithTop.coe_lt_top u)).1
              have huntop : (lowerHitTime (driftWiener r σ B) x a ω).untopD 0 = u := by
                rw [← optimalStoppingTime_eq_lowerHitTime, hstar_eq]; rfl
              rw [huntop] at hspec
              linarith [logPrice_eq_add_driftWiener x r σ B u ω]
            · have hD_eq : τD ω = (u : WithTop ℝ≥0) := hD_u.symm.trans hmin_eq
              dsimp only [τD] at hD_eq
              have hspec := (drawdownTime_spec_of_lt_top x xbar r σ c (hcont ω) hB0 hxx
                hxc_lt (hD_eq ▸ WithTop.coe_lt_top u)).1
              have huntop : (drawdownTime x xbar r σ c B ω).untopD 0 = u := by rw [hD_eq]; rfl
              rw [huntop] at hspec
              linarith
      · have hρ_eq : ρ ω = τU ω := min_eq_right hgt.le
        have hU_fin : τU ω < ⊤ := hgt.trans_le le_top
        cases hU : τU ω with
        | top => exact absurd (hU ▸ hU_fin) (lt_irrefl _)
        | coe u =>
          have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hU
          have hspec := (upperHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
            hW0 (hxx.trans hxbar_lt.le) hU_fin).1
          have huntop : (τU ω).untopD 0 = u := by rw [hU]; rfl
          rw [huntop] at hspec
          have hXu : logPrice x r σ B u ω = Real.log K + c := by
            rw [logPrice_eq_add_driftWiener, hspec]
          have hMu : runningMaxLogPrice x xbar r σ B u ω = Real.log K + c := by
            apply le_antisymm
            · rw [runningMaxLogPrice_apply, max_le_iff]
              refine ⟨hxbar_lt.le, ?_⟩
              obtain ⟨v, hv, hv_eq⟩ :=
                exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
              have hv_le_U : (v : WithTop ℝ≥0) ≤ τU ω := by
                rw [hU]; exact WithTop.coe_le_coe.mpr hv.2
              rw [← hv_eq, logPrice_eq_add_driftWiener]
              exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
                (hxx.trans hxbar_lt.le) hv_le_U
            · rw [runningMaxLogPrice_apply]
              exact le_max_of_le_right (hXu ▸ le_processRunningMax_of_mem_Icc
                (continuous_logPrice x r σ (hcont ω)) ⟨(zero_le : (0 : ℝ≥0) ≤ u), le_rfl⟩)
          have hcand_log : candidateValue r σ K c (Real.log K + c) (Real.log K + c) = 0 := by
            rw [candidateValue_def]
            split_ifs with h1 h2 h3 h4 <;>
              first | exact max_eq_right (sub_nonpos.mpr (by
                      rw [Real.exp_add, Real.exp_log hK]; nlinarith [Real.add_one_le_exp c]))
                    | linarith [optimalBarrier_lt_log hr hσ hK hc]
          have hF0_zero : stoppedValueReal F0 ρ ω = 0 := by
            rw [stoppedValueReal_coe F0 _ hρ_u]
            dsimp only [F0]; rw [hXu, hMu,
              smoothPasteGlobal_eq_candidateValue hr hσ hK hc (by linarith) le_rfl le_rfl,
              hcand_log, mul_zero]
          have hpay_zero : stoppedPutPayoff x xbar r σ K c B τStar ω = 0 := by
            rw [stoppedPutPayoff_def]
            cases hσ₁ : σ₁ with
            | top =>
              exact stoppedValueReal_top _
                (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁
            | coe s =>
              rw [stoppedValueReal_coe _
                (fun ω' ↦ min (τStar ω') (τD ω')) hσ₁]
              rw [discountedPutPayoff_apply, assetPrice_apply]
              have hus : u ≤ s := WithTop.coe_le_coe.mp ((hU ▸ hgt.trans_eq hσ₁).le)
              have hs_dd : (s : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
              have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc hs_dd
              have hM_mono : runningMaxLogPrice x xbar r σ B u ω ≤
                  runningMaxLogPrice x xbar r σ B s ω := by
                rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply]
                refine max_le_max_left xbar ?_
                obtain ⟨v, hv, hv_eq⟩ :=
                  exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r σ (hcont ω)) u
                rw [← hv_eq]
                exact le_processRunningMax_of_mem_Icc (continuous_logPrice x r σ (hcont ω))
                  ⟨hv.1, hv.2.trans hus⟩
              have hK_le : K ≤ Real.exp (logPrice x r σ B s ω) := by
                rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
              rw [max_eq_right (sub_nonpos.mpr hK_le), mul_zero]
          rw [hF0_zero, hpay_zero]
    rw [integral_congr_ae hae_eq, hF0_eq]

/-- Main pricing and optimal stopping theorem (Theorem 1 of `arXiv:2509.00999v1`):
for every $(x, \overline{x}) \in \mathcal{D} = \{(x, \overline{x}) : x \le \overline{x}\}$,
the value function equals the closed-form candidate value $\hat{V}(x, \overline{x})$ and is
attained at the downward barrier stopping time $\tau^* = \inf\{t \ge 0 : X_t \le a^*\}$. -/
theorem main_pricing_theorem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) :
    valueFunction ℱ B P r σ K c x xbar = candidateValue r σ K c x xbar ∧
    valueFunction ℱ B P r σ K c x xbar =
      ∫ ω, stoppedPutPayoff x xbar r σ K c B
        (optimalStoppingTime x r σ (optimalBarrier r σ K c) B) ω ∂P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := optimalBarrier r σ K c
  have hτStar_st : IsStoppingTime ℱ (optimalStoppingTime x r σ a B) :=
    isStoppingTime_optimalStoppingTime x r σ a hB.adapted hcont
  have hge : candidateValue r σ K c x xbar ≤ valueFunction ℱ B P r σ K c x xbar := by
    rw [← expectation_optimalStoppingTime_eq_candidateValue hB hcont hr hσ hK hc hxx]
    exact valueFunction_ge_expectation ℱ B P hr hK σ c x xbar hτStar_st
  have hle : valueFunction ℱ B P r σ K c x xbar ≤ candidateValue r σ K c x xbar := by
    rcases lt_or_ge x (xbar - c) with hlt_sub | hge_sub
    · have hcand : candidateValue r σ K c x xbar = max (K - Real.exp x) 0 := by
        rw [candidateValue_def]
        split_ifs with h1 h2 h3 h4 <;>
          first | rfl | linarith [optimalBarrier_lt_log hr hσ hK hc]
      rw [hcand]
      refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar (max (K - Real.exp x) 0) ?_
      intro τ _
      have hae : stoppedPutPayoff x xbar r σ K c B τ =ᵐ[P] fun _ ↦ max (K - Real.exp x) 0 := by
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have hD0 : drawdownTime x xbar r σ c B ω = 0 :=
          drawdownTime_of_le x xbar r σ c hB0 hxx hlt_sub.le
        have hmin0 : min (τ ω) (drawdownTime x xbar r σ c B ω) = 0 := by
          rw [hD0]; exact min_eq_right bot_le
        rw [stoppedPutPayoff_def,
          stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hmin0]
        simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    · rcases le_or_gt xbar (Real.log K + c) with hxk | hxk_gt
      · exact hjb_verification_bound hB hcont hr hσ hK hc hxx hge_sub hxk
      · have hKx : K ≤ Real.exp x := by
          rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
        have hcand : candidateValue r σ K c x xbar = 0 := by
          rw [candidateValue_def]
          split_ifs with h1 h2 h3 h4 <;>
            first | exact max_eq_right (sub_nonpos.mpr hKx)
                  | linarith [optimalBarrier_lt_log hr hσ hK hc]
        rw [hcand]
        refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar 0 fun τ _ ↦
          (integral_stoppedPutPayoff_eq_zero_of_log_add_le hB hcont hK hxx hge_sub hxk_gt.le τ).le
  have heq : valueFunction ℱ B P r σ K c x xbar = candidateValue r σ K c x xbar :=
    le_antisymm hle hge
  exact ⟨heq, heq.trans
    (expectation_optimalStoppingTime_eq_candidateValue hB hcont hr hσ hK hc hxx).symm⟩

/-- Branch-specialized pricing formula in Case 1 ($a^* < x \le \overline{x} < a^* + c$,
Theorem 1 case 1). -/
theorem main_pricing_theorem_case1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hax : optimalBarrier r σ K c < x) (hxx : x ≤ xbar)
    (hxbar : xbar < optimalBarrier r σ K c + c) :
    valueFunction ℱ B P r σ K c x xbar = valueCase1 r σ K c x xbar := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  split_ifs <;> linarith

/-- Branch-specialized pricing formula in Case 2 ($a^* + c \le \overline{x} < \log K + c$ and
$\overline{x} - c < x \le \overline{x}$, Theorem 1 case 2). -/
theorem main_pricing_theorem_case2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (ha : optimalBarrier r σ K c + c ≤ xbar) (hk : xbar < Real.log K + c)
    (hxc : xbar - c < x) (hxx : x ≤ xbar) :
    valueFunction ℱ B P r σ K c x xbar = valueCase2 r σ K c x xbar := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  split_ifs <;> linarith

/-! ### 3. Immediate Stopping Region (Proposition 1) and Comparative Statics -/

/-- Characterization of the immediate stopping region on $\mathcal{D}$ (Proposition 1 of
`arXiv:2509.00999v1`):
$D \cap \mathcal{D} = \{(x, \overline{x}) \in \mathcal{D} : x \le a_0(\overline{x})\}$. -/
theorem stoppingRegion_inter_continuationDomain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    stoppingRegion ℱ B P r σ K c ∩ continuationDomain =
      {p ∈ continuationDomain | p.1 ≤ optimalBoundaryFn r σ K c p.2} := by
  ext ⟨x, xbar⟩
  simp only [mem_inter_iff, mem_stoppingRegion, mem_continuationDomain, mem_ofPred_eq]
  refine ⟨fun ⟨hv, hxx⟩ ↦ ⟨hxx, ?_⟩, fun ⟨hxx, hle⟩ ↦ ⟨?_, hxx⟩⟩
  · rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1] at hv
    exact (candidateValue_eq_payoff_iff hr hσ hK hc hxx).mp hv
  · rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1]
    exact (candidateValue_eq_payoff_iff hr hσ hK hc hxx).mpr hle

/-- Diagonal states $(x, x)$ with $x < \log K + c$ and $a^* < x$ lie strictly outside the
immediate stopping region (Proposition 1 diagonal continuation property). -/
theorem not_mem_stoppingRegion_diag_of_lt_log_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hax : optimalBarrier r σ K c < x) (hxk : x < Real.log K + c) :
    (x, x) ∉ stoppingRegion ℱ B P r σ K c := by
  intro hmem
  have hsub : (x, x) ∈ stoppingRegion ℱ B P r σ K c ∩ continuationDomain :=
    ⟨hmem, mem_continuationDomain.mpr le_rfl⟩
  rw [stoppingRegion_inter_continuationDomain hB hcont hr hσ hK hc] at hsub
  have hle : x ≤ optimalBoundaryFn r σ K c x := hsub.2
  rw [optimalBoundaryFn_def] at hle
  split_ifs at hle
  rcases le_max_iff.mp hle with h1 | h2 <;> linarith

/-- Worthlessness above the upper drawdown threshold (Section 3, p. 17):
when $\overline{x} > \log K + c$ and $\log K \le x \le \overline{x}$, the option value vanishes
($V(x, \overline{x}) = 0$) because the drawdown event triggers before the asset price can
reach the strike $K$. -/
theorem valueFunction_eq_zero_of_log_add_lt_xbar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : Real.log K + c < xbar) (hxk : Real.log K ≤ x) (hxx : x ≤ xbar) :
    valueFunction ℱ B P r σ K c x xbar = 0 := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  have hKx : K ≤ Real.exp x := by
    rw [← Real.exp_log hK, Real.exp_le_exp]; exact hxk
  split_ifs with h1 h2 h3 h4 <;>
    first | exact max_eq_right (sub_nonpos.mpr hKx)
          | linarith [optimalBarrier_lt_log hr hσ hK hc]

/-- Monotonicity of the value function in the running maximum $\overline{x}$ (Section 3):
a higher historical peak tightens the drawdown cap, so
$\overline{x}_1 \le \overline{x}_2 \implies V(x, \overline{x}_2) \le V(x, \overline{x}_1)$. -/
theorem valueFunction_anti_xbar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar₁ xbar₂ : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hxbar : xbar₁ ≤ xbar₂) :
    valueFunction ℱ B P r σ K c x xbar₂ ≤ valueFunction ℱ B P r σ K c x xbar₁ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar₂
    (valueFunction ℱ B P r σ K c x xbar₁) fun τ hτ ↦ ?_
  let τ' : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (drawdownTime x xbar₂ r σ c B ω)
  have hτ' : IsStoppingTime ℱ τ' :=
    hτ.min (isStoppingTime_drawdownTime x xbar₂ r σ c hB.adapted hcont)
  have heq : stoppedPutPayoff x xbar₂ r σ K c B τ = stoppedPutPayoff x xbar₁ r σ K c B τ' := by
    ext ω
    have hD_le : drawdownTime x xbar₂ r σ c B ω ≤ drawdownTime x xbar₁ r σ c B ω := by
      rw [drawdownTime_eq_hittingAfter_sub x xbar₂ r σ c hcont,
        drawdownTime_eq_hittingAfter_sub x xbar₁ r σ c hcont,
        hittingAfter_def, hittingAfter_def]
      dsimp only
      by_cases h1 : ∃ j ≥ 0,
          runningMaxLogPrice x xbar₂ r σ B j ω - logPrice x r σ B j ω ∈ Ici c
      · by_cases h2 : ∃ j ≥ 0,
            runningMaxLogPrice x xbar₁ r σ B j ω - logPrice x r σ B j ω ∈ Ici c
        · simp only [h1, h2, ite_true, WithTop.coe_le_coe]
          refine le_csInf h2 fun j hj ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ?_
          simp only [mem_Ici, mem_ofPred_eq, runningMaxLogPrice_apply] at hj ⊢
          have hmax := max_le_max_right (processRunningMax (logPrice x r σ B) j ω) hxbar
          exact ⟨hj.1, by linarith⟩
        · simp only [h1, h2, ite_true, ite_false]; exact le_top
      · by_cases h2 : ∃ j ≥ 0,
            runningMaxLogPrice x xbar₁ r σ B j ω - logPrice x r σ B j ω ∈ Ici c
        · exfalso
          obtain ⟨j, hj0, hj⟩ := h2
          simp only [mem_Ici, runningMaxLogPrice_apply] at hj
          have hmax := max_le_max_right (processRunningMax (logPrice x r σ B) j ω) hxbar
          exact h1 ⟨j, hj0, by simp only [mem_Ici, runningMaxLogPrice_apply]; linarith⟩
        · simp only [h1, h2, ite_false, le_rfl]
    have hmin_eq : min (τ ω) (drawdownTime x xbar₂ r σ c B ω) =
        min (τ' ω) (drawdownTime x xbar₁ r σ c B ω) := by
      dsimp only [τ']
      rw [min_assoc, min_eq_left hD_le]
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def,
      stoppedValueReal_def, stoppedValueReal_def, hmin_eq]
  rw [heq]
  exact valueFunction_ge_expectation ℱ B P hr hK σ c x xbar₁ hτ'

/-- Monotonicity of the value function in the strike price $K$ (Section 3):
$K_1 \le K_2 \implies V(x, \overline{x}; K_1) \le V(x, \overline{x}; K_2)$. -/
theorem valueFunction_mono_strike {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K₁ K₂ c x xbar : ℝ} (hr : 0 < r) (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    valueFunction ℱ B P r σ K₁ c x xbar ≤ valueFunction ℱ B P r σ K₂ c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine valueFunction_le_of_forall ℱ B P hr hK₁ σ c x xbar
    (valueFunction ℱ B P r σ K₂ c x xbar) fun τ hτ ↦ ?_
  have hle : ∀ ω,
      stoppedPutPayoff x xbar r σ K₁ c B τ ω ≤ stoppedPutPayoff x xbar r σ K₂ c B τ ω := by
    intro ω
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def]
    cases h : min (τ ω) (drawdownTime x xbar r σ c B ω) with
    | top =>
      rw [stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
        stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
    | coe u =>
      rw [stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
        stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
      rw [discountedPutPayoff_apply, discountedPutPayoff_apply]
      exact mul_le_mul_of_nonneg_left
        (max_le_max_right 0 (sub_le_sub_right hK _)) (Real.exp_pos _).le
  have hint₁ := integrable_stoppedPutPayoff (P := P) x xbar hr hK₁ σ c
    (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
  have hint₂ := integrable_stoppedPutPayoff (P := P) x xbar hr (hK₁.trans_le hK) σ c
    (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
  exact (integral_mono hint₁ hint₂ hle).trans
    (valueFunction_ge_expectation ℱ B P hr (hK₁.trans_le hK) σ c x xbar hτ)

/-- Monotonicity of the optimal downward barrier $a^*$ in the strike price $K$:
$K_1 \le K_2 \implies a^*(K_1) \le a^*(K_2)$. -/
theorem optimalBarrier_mono_strike {r σ K₁ K₂ c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK₁ : 0 < K₁) (hc : 0 < c) (hK : K₁ ≤ K₂) :
    optimalBarrier r σ K₁ c ≤ optimalBarrier r σ K₂ c := by
  have h1 : 0 < Real.exp (optimalBarrier r σ K₁ c) := Real.exp_pos _
  have h2 : 0 < Real.exp (optimalBarrier r σ K₂ c) := Real.exp_pos _
  refine Real.exp_le_exp.mp ?_
  rw [exp_optimalBarrier_eq hr hσ hK₁ hc, exp_optimalBarrier_eq hr hσ (hK₁.trans_le hK) hc]
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (by
    have hnum : scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c) > 0 :=
      mul_pos_of_neg_of_neg (scaleGamma_neg hr hσ)
        (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith [scaleGamma_neg hr hσ])))
    have hden : (1 - scaleGamma r σ) * Real.exp c > 0 :=
      mul_pos (one_sub_scaleGamma_pos hr hσ) (Real.exp_pos c)
    exact (div_pos hnum hden).le) _)

/-- Lipschitz continuity of the value function with respect to the strike price $K$:
$|V(x, \overline{x}; K_1) - V(x, \overline{x}; K_2)| \le |K_1 - K_2|$. -/
theorem valueFunction_lipschitz_strike {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K₁ K₂ c x xbar : ℝ} (hr : 0 < r) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    |valueFunction ℱ B P r σ K₁ c x xbar - valueFunction ℱ B P r σ K₂ c x xbar| ≤
      |K₁ - K₂| := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hstep : ∀ {A₁ A₂ : ℝ}, 0 < A₁ → A₁ ≤ A₂ →
      valueFunction ℱ B P r σ A₂ c x xbar ≤
        valueFunction ℱ B P r σ A₁ c x xbar + (A₂ - A₁) := by
    intro A₁ A₂ hA₁ hA
    refine valueFunction_le_of_forall ℱ B P hr (hA₁.trans_le hA) σ c x xbar
      (valueFunction ℱ B P r σ A₁ c x xbar + (A₂ - A₁)) fun τ hτ ↦ ?_
    have hpt : ∀ ω, stoppedPutPayoff x xbar r σ A₂ c B τ ω ≤
        stoppedPutPayoff x xbar r σ A₁ c B τ ω + (A₂ - A₁) := by
      intro ω
      rw [stoppedPutPayoff_def, stoppedPutPayoff_def]
      cases h : min (τ ω) (drawdownTime x xbar r σ c B ω) with
      | top =>
        rw [stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
          stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
        linarith
      | coe u =>
        rw [stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h,
          stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) h]
        rw [discountedPutPayoff_apply, discountedPutPayoff_apply]
        have hexp_le : Real.exp (-r * (u : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
        have hmax : max (A₂ - assetPrice x r σ B u ω) 0 ≤
            max (A₁ - assetPrice x r σ B u ω) 0 + (A₂ - A₁) :=
          max_le (by linarith [le_max_left (A₁ - assetPrice x r σ B u ω) 0])
            (by linarith [le_max_right (A₁ - assetPrice x r σ B u ω) 0])
        calc Real.exp (-r * (u : ℝ)) * max (A₂ - assetPrice x r σ B u ω) 0
            ≤ Real.exp (-r * (u : ℝ)) * (max (A₁ - assetPrice x r σ B u ω) 0 + (A₂ - A₁)) :=
              mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
          _ = Real.exp (-r * (u : ℝ)) * max (A₁ - assetPrice x r σ B u ω) 0 +
                Real.exp (-r * (u : ℝ)) * (A₂ - A₁) := by ring
          _ ≤ Real.exp (-r * (u : ℝ)) * max (A₁ - assetPrice x r σ B u ω) 0 +
                1 * (A₂ - A₁) := by gcongr
          _ = Real.exp (-r * (u : ℝ)) * max (A₁ - assetPrice x r σ B u ω) 0 + (A₂ - A₁) := by ring
    have hint₁ := integrable_stoppedPutPayoff (P := P) x xbar hr hA₁ σ c
      (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
    have hint₂ := integrable_stoppedPutPayoff (P := P) x xbar hr (hA₁.trans_le hA) σ c
      (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hτ.measurable'
    calc ∫ ω, stoppedPutPayoff x xbar r σ A₂ c B τ ω ∂P
        ≤ ∫ ω, (stoppedPutPayoff x xbar r σ A₁ c B τ ω + (A₂ - A₁)) ∂P :=
          integral_mono hint₂ (hint₁.add (integrable_const _)) hpt
      _ = (∫ ω, stoppedPutPayoff x xbar r σ A₁ c B τ ω ∂P) + (A₂ - A₁) := by
          rw [integral_add hint₁ (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ valueFunction ℱ B P r σ A₁ c x xbar + (A₂ - A₁) := by
          linarith [valueFunction_ge_expectation ℱ B P hr hA₁ σ c x xbar hτ]
  rcases le_total K₁ K₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (valueFunction_mono_strike hB hcont hr hK₁ hle)),
      abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [hstep hK₁ hle]
  · rw [abs_of_nonneg (sub_nonneg.mpr (valueFunction_mono_strike hB hcont hr hK₂ hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hstep hK₂ hle]

/-- Strict continuation at the Section 3 benchmark parameters
($r = 0.1, \sigma = 0.2, K = 100, c = \log(6/5), x = \log 95, \overline{x} = \log 100$). -/
theorem valueFunction_benchmark_strict_continuation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω)) :
    (Real.log 95, Real.log 100) ∉
      stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) ∧
    max (100 - Real.exp (Real.log 95)) 0 <
      valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) (Real.log 95) (Real.log 100) := by
  have hnot_mem : (Real.log 95, Real.log 100) ∉
      stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) := by
    intro hmem
    have hsub : (Real.log 95, Real.log 100) ∈
        stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) ∩ continuationDomain :=
      ⟨hmem, mem_continuationDomain.mpr benchmark_log_95_le_log_100⟩
    rw [stoppingRegion_inter_continuationDomain hB hcont (by norm_num) (by norm_num) (by norm_num)
      (Real.log_pos (by norm_num))] at hsub
    have hle : Real.log 95 ≤
        optimalBoundaryFn (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) (Real.log 100) := hsub.2
    rw [optimalBoundaryFn_def] at hle
    split_ifs at hle
    · rcases le_max_iff.mp hle with h1 | h2
      · linarith [benchmark_optimalBarrier_lt_log_95]
      · have : Real.log 95 + Real.log (6 / 5) ≤ Real.log 100 := by linarith
        rw [← Real.log_mul (by norm_num) (by norm_num),
          Real.log_le_log_iff (by norm_num) (by norm_num)] at this
        norm_num at this
    · linarith [Real.log_pos (show (1 : ℝ) < 6 / 5 by norm_num)]
  refine ⟨hnot_mem, lt_of_le_of_ne
    (valueFunction_ge_payoff ℱ hB (by norm_num) (by norm_num) _ _ _ _) ?_⟩
  intro heq
  exact hnot_mem ((mem_stoppingRegion _ _ _ _ _ _ _).mpr heq.symm)

/-! ### 4. Non-Vacuous Canonical Wiener-Space Instantiation -/

/-- Non-vacuous existence of a filtered probability space with continuous standard Brownian motion
on which `main_pricing_theorem` (Theorem 1) and strict benchmark continuation hold. -/
theorem exists_wiener_space_drawdown_option_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω),
      IsFilteredPreBrownianReal ℱ B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      (∀ {r σ K c x xbar : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c → x ≤ xbar →
        valueFunction ℱ B P r σ K c x xbar = candidateValue r σ K c x xbar) ∧
      max (100 - Real.exp (Real.log 95)) 0 <
        valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5))
          (Real.log 95) (Real.log 100) := by
  let hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let hB :=
    isPreBrownianReal_gluedWienerProcess_levyCiesielski.isFilteredPreBrownianReal_natural
      hB_meas
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance,
    Filtration.natural gluedWienerProcess hB_meas,
    gluedWienerProcess, levyCiesielskiStdMeasure, hB, continuous_gluedWienerProcess,
    fun hr hσ hK hc hxx ↦ (main_pricing_theorem hB continuous_gluedWienerProcess hr hσ hK hc hxx).1,
    (valueFunction_benchmark_strict_continuation hB continuous_gluedWienerProcess).2⟩

end VerificationAndMain

end Papers.arxiv_2509_00999
