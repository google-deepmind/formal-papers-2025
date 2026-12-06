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

import Papers.arxiv_2509_00999.VerificationAndMain
import Papers.arxiv_2509_00999.ScaleHJB
import Papers.arxiv_2509_00999.SmoothPasteMoll
import PaperLib.Probability.BrownianMotion.LevyCiesielski
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Source Discrepancy Counterexamples (`arXiv:2509.00999v1`)

Compiling Lean 4 counterexamples on genuine Black–Scholes carriers illustrating the exact boundary,
regularity, diagonal-exclusion, and comparative-statics discrepancies documented in
`Papers/arxiv_2509_00999/README.md` (`## Formalization Notes`) for
`mainrevisionarxiv.tex` (`arXiv:2509.00999v1`):
1. Theorem 1 (lines 225–228): literal case split stating $V(x, \overline{x})$ equals
   `valueCase1` for $\overline{x} < a^* + c$ and `valueCase2` otherwise, omitting the immediate
   stopping region $x \le a^* \vee (\overline{x} - c)$ and the regime $\overline{x} \ge \log K + c$.
2. Lemma 1 (lines 342, 349, 354): simultaneous requirement that
   $\hat{V}(\cdot, \overline{x}) \in C^2_0(\mathbb{R})$ globally while matching $(K - e^x)^+$ for
   all $x \le b(\overline{x})$ (failing differentiability at $\log K$, second differentiability at
   $a^*$, and decay to $0$ as $x \to -\infty$).
3. Proposition 1 (lines 315–324): unrestricted diagonal-exclusion claim asserting no
   threshold $b > \overline{x}$ can satisfy $(x, \overline{x}) \notin D$ and $(b, b) \in D$, whereas
   every $b \ge \log K + c$ satisfies $(b, b) \in D$.
4. Section 3 (`mainrevisionarxiv.tex:664`): verbal sensitivity claim that the option price
   increases with a higher interest rate and lower volatility, contradicting `Sensis_v.png`,
   line 664 (last sentence), and `valueFunction_anti_r` (proved in `ComparativeStatics`).

## Main declarations

* `erratum_thm2_case1_stopping_region_ne_payoff`, `erratum_thm2_case2_large_xbar_pos`,
  `erratum_thm2_case1_ne_valueFunction`, `erratum_thm2_case2_ne_valueFunction`.
* `erratum_hjb_payoff_not_differentiable_at_logK`,
  `erratum_hjb_candidateValue_not_twice_differentiable`,
  `erratum_hjb_payoff_not_tendsto_zero_atBot`,
  `erratum_hjb_no_twice_differentiable_solution`,
  `erratum_hjb_case2_not_smooth_paste`.
* `erratum_sensis_v_benchmark_bounds`.
* `erratum_prop1_diag_mem_stoppingRegion_of_ge_log_add`, `exists_wiener_space_errata_witness`.

## Source correspondence

* `mainrevisionarxiv.tex` (`arXiv:2509.00999v1`):
  * Section 1, Theorem 1 (lines 225–228).
  * Section 2.1, Proposition 1 (lines 315–324).
  * Section 2.2, Lemma 1 (lines 342, 349, 354).
  * Section 3, `Sensis_v.png` comparative statics (lines 664–666).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

/-! ### 1. Discrepancy in Theorem 1 Case Split -/

section Theorem2Counterexamples

/-- Counterexample to applying `valueCase1` throughout $\overline{x} < a^* + c$ without restricting
to the continuation region $x > a^*$: whenever $r, \sigma, K, c > 0$, $\overline{x} \ne a^*$, and
$x < a^*$, `valueCase1` evaluates strictly above the immediate put payoff $(K - e^x)^+$ (and in
particular differs from the true value function $V(x, \overline{x}) = (K - e^x)^+$). -/
theorem erratum_thm2_case1_stopping_region_ne_payoff {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hx_lt : x < optimalBarrier r σ K c) (hxbar_ne : xbar ≠ optimalBarrier r σ K c) :
    max (K - Real.exp x) 0 < valueCase1 r σ K c x xbar := by
  let a : ℝ := optimalBarrier r σ K c
  change x < a at hx_lt
  have haL : a < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  have hpay_eq : max (K - Real.exp x) 0 = K - Real.exp x := by
    refine max_eq_left ?_
    rw [sub_nonneg, ← Real.exp_log hK]
    exact (Real.exp_lt_exp.mpr (hx_lt.trans haL)).le
  rw [hpay_eq, valueCase1_eq_payoff_add hr hσ hK hc hxbar_ne]
  have hu_neg : x - a < 0 := sub_neg.mpr hx_lt
  have hZ_gt : 1 < scaleZ r σ (x - a) := by
    have h1 : scaleZ r σ 0 < scaleZ r σ (x - a) := by
      have hanti : StrictAntiOn (scaleZ r σ) (Iic 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Iic 0) ?_ fun u hu ↦ ?_
        · rw [show scaleZ r σ = fun y ↦
              (Real.exp (scaleGamma r σ * y) - scaleGamma r σ * Real.exp y) /
                (1 - scaleGamma r σ) from funext (scaleZ_def r σ)]
          exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
            (continuous_const.mul Real.continuous_exp)).div_const _).continuousOn
        · rw [interior_Iic, mem_Iio] at hu
          rw [(hasDerivAt_scaleZ hr hσ u).deriv]
          have hW_neg : scaleW r σ u < 0 := by
            rw [scaleW_def]
            refine mul_neg_of_pos_of_neg (scaleConst_pos hr hσ)
              (sub_neg.mpr (Real.exp_lt_exp.mpr ?_))
            nlinarith [scaleGamma_neg hr hσ]
          nlinarith
      exact hanti (mem_Iic.mpr hu_neg.le) (mem_Iic.mpr le_rfl) hu_neg
    rwa [scaleZ_zero hr hσ] at h1
  nlinarith

/-- Counterexample to applying `valueCase2` throughout $\overline{x} \ge a^* + c$ without the upper
cutoff $\overline{x} < \log K + c$: on the diagonal $(x, x) \in \mathcal{D}$ with
$x > \log K + c$, the true value function equals $(K - e^x)^+ = 0$, whereas `valueCase2`
evaluates to $V_8(x) > 0$. -/
theorem erratum_thm2_case2_large_xbar_pos {r σ K c x : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hx : Real.log K + c < x) :
    0 < valueCase2 r σ K c x x ∧ max (K - Real.exp x) 0 = 0 := by
  have hW_ne : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
  have hdiag : valueCase2 r σ K c x x = valueComp8 r σ K c x := by
    rw [valueCase2_def, valueComp6_def, valueComp7_def, show x + c - x = c by ring,
      div_self hW_ne, one_mul]
    field_simp [hW_ne]; ring
  refine ⟨?_, max_eq_right (sub_nonpos.mpr ?_)⟩
  · rw [hdiag]
    let lam : ℝ := scaleLambda r σ c
    let del : ℝ := scaleDelta r σ c
    have hlam_gt : 1 < lam := scaleLambda_gt_one hr hσ hc
    have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam_gt.ne
    have hld_prod : lam * (Real.exp c - del) = Real.exp c := by
      have hdiv := (div_eq_iff h1lam).mp (scaleLambda_mul_scaleDelta_div hr hσ hc)
      dsimp only [lam, del] at hdiv ⊢
      linarith
    have hmono : StrictMonoOn (valueComp8 r σ K c) (Ici (Real.log K + c)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun m hm ↦ ?_
      · refine Continuous.continuousOn ?_
        rw [show valueComp8 r σ K c = fun u ↦ del * K - Real.exp u +
            K * Real.exp (lam * (u - Real.log K - c)) * (Real.exp c - del) from
          funext (valueComp8_def r σ K c)]
        exact (continuous_const.sub Real.continuous_exp).add
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)))).mul
            continuous_const)
      · rw [interior_Ici, mem_Ioi] at hm
        have hd : HasDerivAt (valueComp8 r σ K c)
            (-Real.exp m + K * (lam * (Real.exp c - del)) *
              Real.exp (lam * (m - Real.log K - c))) m := by
          rw [show valueComp8 r σ K c = fun u ↦ del * K - Real.exp u +
              K * Real.exp (lam * (u - Real.log K - c)) * (Real.exp c - del) from
            funext (valueComp8_def r σ K c)]
          have h1 : HasDerivAt (fun u ↦ del * K - Real.exp u) (0 - Real.exp m) m :=
            (hasDerivAt_const m (del * K)).sub (Real.hasDerivAt_exp m)
          have harg : HasDerivAt (fun u ↦ lam * (u - Real.log K - c)) (lam * 1) m :=
            (((hasDerivAt_id m).sub_const (Real.log K)).sub_const c).const_mul lam
          have h2 := h1.add (((harg.exp).const_mul K).mul_const (Real.exp c - del))
          have hval : (0 - Real.exp m) +
              K * (Real.exp (lam * (m - Real.log K - c)) * (lam * 1)) * (Real.exp c - del) =
              -Real.exp m + K * (lam * (Real.exp c - del)) *
                Real.exp (lam * (m - Real.log K - c)) := by ring
          exact hval ▸ h2
        rw [hd.deriv, hld_prod]
        let u : ℝ := m - Real.log K - c
        have hu : 0 < u := by dsimp only [u]; linarith
        have hexp_m : Real.exp m = K * Real.exp c * Real.exp u := by
          rw [show m = Real.log K + c + u by dsimp only [u]; ring,
            Real.exp_add, Real.exp_add, Real.exp_log hK]
        rw [hexp_m]
        have hexp_gt : Real.exp u < Real.exp (lam * u) := Real.exp_lt_exp.mpr (by nlinarith)
        have hpos : 0 < K * Real.exp c := mul_pos hK (Real.exp_pos c)
        have hlt := mul_lt_mul_of_pos_left hexp_gt hpos
        dsimp only [u] at hlt ⊢
        linarith
    rw [← valueComp8_at_log_add hK r σ c]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  · rw [← Real.exp_log hK]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Direct `valueFunction` counterexample for the first case split on a genuine filtered Brownian
motion: whenever $x < a^*$, $x \le \overline{x} < a^* + c$, and $\overline{x} \ne a^*$, the true
value function equals the immediate payoff $(K - e^x)^+$, which is strictly smaller than
`valueCase1`. -/
theorem erratum_thm2_case1_ne_valueFunction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hx_lt : x < optimalBarrier r σ K c) (hxx : x ≤ xbar)
    (hxbar_lt : xbar < optimalBarrier r σ K c + c)
    (hxbar_ne : xbar ≠ optimalBarrier r σ K c) :
    valueFunction ℱ B P r σ K c x xbar < valueCase1 r σ K c x xbar := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  split_ifs
  · exact erratum_thm2_case1_stopping_region_ne_payoff hr hσ hK hc hx_lt hxbar_ne
  · linarith

/-- Direct `valueFunction` counterexample for the second case split on a genuine filtered Brownian
motion: on the diagonal $(x, x)$ with $x > \log K + c$, the true value function vanishes while
`valueCase2` is strictly positive. -/
theorem erratum_thm2_case2_ne_valueFunction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hx : Real.log K + c < x) :
    valueFunction ℱ B P r σ K c x x = 0 ∧ 0 < valueCase2 r σ K c x x :=
  ⟨valueFunction_eq_zero_of_log_add_lt_xbar hB hcont hr hσ hK hc hx (by linarith) le_rfl,
    (erratum_thm2_case2_large_xbar_pos hr hσ hK hc hx).1⟩

end Theorem2Counterexamples

/-! ### 2. Regularity Discrepancy in Lemma 1 -/

section LemmaHJBCounterexamples

/-- Whenever $b > \log K$, no function $f : \mathbb{R} \to \mathbb{R}$ matching the put payoff
$(K - e^x)^+$ on $(-\infty, b]$ can be differentiable at $x = \log K$ (in particular, it cannot
belong to $C^2(\mathbb{R})$). -/
theorem erratum_hjb_payoff_not_differentiable_at_logK {K b : ℝ} (hK : 0 < K) (hb : Real.log K < b)
    {f : ℝ → ℝ} (hf : ∀ x ≤ b, f x = max (K - Real.exp x) 0) :
    ¬ DifferentiableAt ℝ f (Real.log K) := by
  intro hdiff
  have hlog_le : Real.log K ≤ b := hb.le
  have hf_at : f (Real.log K) = 0 := by rw [hf _ hlog_le, Real.exp_log hK]; simp
  have hd_left : HasDerivWithinAt f (-K) (Iio (Real.log K)) (Real.log K) := by
    have hg : HasDerivWithinAt (fun x ↦ K - Real.exp x) (-K) (Iio (Real.log K)) (Real.log K) := by
      have h1 : HasDerivAt (fun x ↦ K - Real.exp x) (0 - Real.exp (Real.log K)) (Real.log K) :=
        (hasDerivAt_const _ K).sub (Real.hasDerivAt_exp (Real.log K))
      rw [zero_sub, Real.exp_log hK] at h1
      exact h1.hasDerivWithinAt
    refine hg.congr (fun x hx ↦ ?_) (by rw [hf_at, Real.exp_log hK, sub_self])
    rw [hf x (hx.le.trans hlog_le), max_eq_left]
    rw [sub_nonneg, ← Real.exp_log hK]
    exact Real.exp_le_exp.mpr hx.le
  have hd_right : HasDerivWithinAt f 0 (Ioi (Real.log K)) (Real.log K) := by
    refine ((hasDerivAt_const (Real.log K) (0 : ℝ)).hasDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb) fun x hx ↦ ?_) hf_at
    rw [hf x hx.2.le, max_eq_right]
    rw [sub_nonpos, ← Real.exp_log hK]
    exact Real.exp_le_exp.mpr hx.1.le
  have h1 : deriv f (Real.log K) = -K :=
    (uniqueDiffWithinAt_Iio _).eq_deriv _ (hdiff.hasDerivAt.hasDerivWithinAt) hd_left
  have h2 : deriv f (Real.log K) = 0 :=
    (uniqueDiffWithinAt_Ioi _).eq_deriv _ (hdiff.hasDerivAt.hasDerivWithinAt) hd_right
  linarith

/-- For $\overline{x} < a^* + c$, the candidate value function $x \mapsto \hat{V}(x, \overline{x})$
is $C^1$ across $x = a^*$ (smooth paste) but is not twice differentiable at $x = a^*$, because its
second derivative jumps from $-e^{a^*}$ on $(-\infty, a^*)$ to $-e^{a^*} + 2 r K / \sigma^2$ on
$(a^*, \infty)$. -/
theorem erratum_hjb_candidateValue_not_twice_differentiable {r σ K c xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar < optimalBarrier r σ K c + c)
    (hxbar_ne : xbar ≠ optimalBarrier r σ K c) :
    ¬ DifferentiableAt ℝ (deriv (fun x ↦ candidateValue r σ K c x xbar))
      (optimalBarrier r σ K c) := by
  intro hdiff2
  let a : ℝ := optimalBarrier r σ K c
  have haL : a < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  have hd_left : ∀ x < a, deriv (fun u ↦ candidateValue r σ K c u xbar) x = -Real.exp x := by
    intro x hxa
    have hev : (fun u ↦ candidateValue r σ K c u xbar) =ᶠ[𝓝 x] fun u ↦ K - Real.exp u := by
      filter_upwards [Iio_mem_nhds hxa] with u hua
      rw [candidateValue_def, ite_eq_left hxbar, ite_eq_left hua.le, max_eq_left]
      rw [sub_nonneg, ← Real.exp_log hK]
      exact Real.exp_le_exp.mpr (hua.le.trans haL.le)
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun u ↦ K - Real.exp u) (0 - Real.exp x) x :=
      (hasDerivAt_const x K).sub (Real.hasDerivAt_exp x)
    rw [zero_sub] at h1
    exact h1.deriv
  let gR : ℝ → ℝ := fun x ↦
    (K - Real.exp a) * (r * scaleW r σ (x - a)) -
      (σ ^ 2 / 2) * Real.exp a * scaleWDeriv r σ (x - a)
  have hd_right : ∀ x > a, deriv (fun u ↦ candidateValue r σ K c u xbar) x = gR x := by
    intro x hax
    have hev : (fun u ↦ candidateValue r σ K c u xbar) =ᶠ[𝓝 x]
        fun u ↦ (K - Real.exp a) * scaleZ r σ (u - a) -
          (σ ^ 2 / 2) * Real.exp a * scaleW r σ (u - a) := by
      filter_upwards [Ioi_mem_nhds hax] with u hua
      rw [candidateValue_def, ite_eq_left hxbar, ite_eq_right (not_le.mpr hua),
        valueCase1_eq_linear_comb hr hσ hK hc hxbar_ne]
    rw [hev.deriv_eq]
    have hshift : HasDerivAt (fun u ↦ u - a) 1 x := (hasDerivAt_id x).sub_const a
    have hd := (((hasDerivAt_scaleZ hr hσ (x - a)).comp x hshift).const_mul (K - Real.exp a)).sub
      (((hasDerivAt_scaleW r σ (x - a)).comp x hshift).const_mul ((σ ^ 2 / 2) * Real.exp a))
    have hval : (K - Real.exp a) * (r * scaleW r σ (x - a) * 1) -
        (σ ^ 2 / 2) * Real.exp a * (scaleWDeriv r σ (x - a) * 1) = gR x := by
      dsimp only [gR]; ring
    exact hval ▸ hd.deriv
  have hdd_left : HasDerivWithinAt (deriv (fun u ↦ candidateValue r σ K c u xbar))
      (-Real.exp a) (Iio a) a := by
    have h1 : HasDerivWithinAt (fun x ↦ -Real.exp x) (-Real.exp a) (Iio a) a :=
      (Real.hasDerivAt_exp a).neg.hasDerivWithinAt
    refine h1.congr (fun x hx ↦ hd_left x hx) ?_
    have hcont_d := hdiff2.continuousAt
    have hlim1 : Tendsto (deriv (fun u ↦ candidateValue r σ K c u xbar)) (𝓝[<] a)
        (𝓝 (deriv (fun u ↦ candidateValue r σ K c u xbar) a)) :=
      hcont_d.continuousWithinAt.tendsto
    have hlim2 : Tendsto (fun x ↦ -Real.exp x) (𝓝[<] a) (𝓝 (-Real.exp a)) :=
      Real.continuous_exp.neg.continuousAt.continuousWithinAt.tendsto
    have hlim1' : Tendsto (fun x ↦ -Real.exp x) (𝓝[<] a)
        (𝓝 (deriv (fun u ↦ candidateValue r σ K c u xbar) a)) :=
      hlim1.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ hd_left x hx)
    exact tendsto_nhds_unique hlim1' hlim2
  have hdd_right : HasDerivWithinAt (deriv (fun u ↦ candidateValue r σ K c u xbar))
      (-Real.exp a + 2 * r * K / σ ^ 2) (Ioi a) a := by
    let g : ℝ → ℝ := fun u ↦ u - a
    have hshift : HasDerivAt g 1 a := (hasDerivAt_id a).sub_const a
    have hW_comp : HasDerivAt (fun u ↦ scaleW r σ (u - a)) (scaleWDeriv r σ (g a) * 1) a :=
      (hasDerivAt_scaleW r σ (g a)).comp a hshift
    have hWd_comp : HasDerivAt (fun u ↦ scaleWDeriv r σ (u - a))
        (scaleWSecondDeriv r σ (g a) * 1) a :=
      (hasDerivAt_scaleWDeriv r σ (g a)).comp a hshift
    have hgR_d : HasDerivAt gR
        ((K - Real.exp a) * (r * (scaleWDeriv r σ (g a) * 1)) -
          (σ ^ 2 / 2) * Real.exp a * (scaleWSecondDeriv r σ (g a) * 1)) a :=
      ((hW_comp.const_mul r).const_mul (K - Real.exp a)).sub
        (hWd_comp.const_mul ((σ ^ 2 / 2) * Real.exp a))
    have hval : (K - Real.exp a) * (r * (scaleWDeriv r σ (g a) * 1)) -
        (σ ^ 2 / 2) * Real.exp a * (scaleWSecondDeriv r σ (g a) * 1) =
        -Real.exp a + 2 * r * K / σ ^ 2 := by
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      dsimp only [g]
      rw [sub_self, scaleWDeriv_zero hr hσ, scaleWSecondDeriv_def, mul_zero, Real.exp_zero,
        scaleConst_def, scaleGamma_def]
      field_simp [hσ2]; ring
    have hgR_d' : HasDerivAt gR (-Real.exp a + 2 * r * K / σ ^ 2) a := hval ▸ hgR_d
    have hgR_at : gR a = -Real.exp a := by
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      dsimp only [gR]
      rw [sub_self, scaleW_zero, scaleWDeriv_zero hr hσ]
      field_simp [hσ2]; ring
    have hderiv_a : deriv (fun u ↦ candidateValue r σ K c u xbar) a = -Real.exp a := by
      have hcont_d := hdiff2.continuousAt
      have hlim1 : Tendsto (deriv (fun u ↦ candidateValue r σ K c u xbar)) (𝓝[>] a)
          (𝓝 (deriv (fun u ↦ candidateValue r σ K c u xbar) a)) :=
        hcont_d.continuousWithinAt.tendsto
      have hlim2 : Tendsto gR (𝓝[>] a) (𝓝 (gR a)) := by
        have hgR_cont : Continuous gR := by
          dsimp only [gR]
          have hW : Continuous (scaleW r σ) := by
            rw [show scaleW r σ = fun y ↦
                scaleConst r σ * (Real.exp y - Real.exp (scaleGamma r σ * y)) from
              funext (scaleW_def r σ)]
            exact continuous_const.mul (Real.continuous_exp.sub
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          have hWd : Continuous (scaleWDeriv r σ) := by
            rw [show scaleWDeriv r σ = fun y ↦
                scaleConst r σ * (Real.exp y - scaleGamma r σ * Real.exp (scaleGamma r σ * y)) from
              funext (scaleWDeriv_def r σ)]
            exact continuous_const.mul (Real.continuous_exp.sub (continuous_const.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
          exact (continuous_const.mul
            (continuous_const.mul (hW.comp (continuous_id.sub continuous_const)))).sub
            (continuous_const.mul (hWd.comp (continuous_id.sub continuous_const)))
        exact hgR_cont.continuousAt.continuousWithinAt.tendsto
      have hlim1' : Tendsto gR (𝓝[>] a)
          (𝓝 (deriv (fun u ↦ candidateValue r σ K c u xbar) a)) :=
        hlim1.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ hd_right x hx)
      rw [← hgR_at]
      exact tendsto_nhds_unique hlim1' hlim2
    refine hgR_d'.hasDerivWithinAt.congr (fun x hx ↦ hd_right x hx) ?_
    rw [hderiv_a, hgR_at]
  have heq1 : deriv (deriv (fun u ↦ candidateValue r σ K c u xbar)) a = -Real.exp a :=
    (uniqueDiffWithinAt_Iio a).eq_deriv _ (hdiff2.hasDerivAt.hasDerivWithinAt) hdd_left
  have heq2 : deriv (deriv (fun u ↦ candidateValue r σ K c u xbar)) a =
      -Real.exp a + 2 * r * K / σ ^ 2 :=
    (uniqueDiffWithinAt_Ioi a).eq_deriv _ (hdiff2.hasDerivAt.hasDerivWithinAt) hdd_right
  have hpos : 0 < 2 * r * K / σ ^ 2 := by positivity
  linarith

/-- Any function $f : \mathbb{R} \to \mathbb{R}$ matching the put payoff $(K - e^x)^+$ on
$(-\infty, b]$ tends to $K > 0$ as $x \to -\infty$, so it cannot vanish at $-\infty$ (and in
particular cannot belong to $C^2_0(\mathbb{R})$). -/
theorem erratum_hjb_payoff_not_tendsto_zero_atBot {K b : ℝ} (hK : 0 < K) {f : ℝ → ℝ}
    (hf : ∀ x ≤ b, f x = max (K - Real.exp x) 0) :
    ¬ Tendsto f atBot (𝓝 0) := by
  intro ht
  have hsub : Tendsto (fun x ↦ K - Real.exp x) atBot (𝓝 K) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub Real.tendsto_exp_atBot
  have hev : (fun x ↦ K - Real.exp x) =ᶠ[atBot] f := by
    refine Filter.eventually_atBot.mpr ⟨min b (Real.log K), fun x hx ↦ ?_⟩
    have hxb : x ≤ b := hx.trans (min_le_left _ _)
    have hxL : x ≤ Real.log K := hx.trans (min_le_right _ _)
    rw [hf x hxb, eq_comm, max_eq_left]
    rw [sub_nonneg, ← Real.exp_log hK]
    exact Real.exp_le_exp.mpr hxL
  have htK : Tendsto f atBot (𝓝 K) := hsub.congr' hev
  exact hK.ne' (tendsto_nhds_unique htK ht)

/-- No $C^2(\mathbb{R})$ function can simultaneously match $(K - e^x)^+$ on $(-\infty, b]$ (with
$b < \log K$) and satisfy the Black–Scholes ODE $\mathcal{L} f(x) - r f(x) = 0$ on $(b, \infty)$,
because the left-hand limit of $\mathcal{L} f - r f$ at $b$ equals $-r K < 0$ whereas the
right-hand limit equals $0$. -/
theorem erratum_hjb_no_twice_differentiable_solution {r σ K b : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hb : b < Real.log K) {f : ℝ → ℝ}
    (hleft : ∀ x ≤ b, f x = max (K - Real.exp x) 0)
    (hright : ∀ x > b, bsGenerator r σ f x - r * f x = 0) :
    ¬ ContDiff ℝ 2 f := by
  intro hf
  have hf1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hcont_f : Continuous f := hf.continuous
  have hcont_d1 : Continuous (deriv f) := hf1.continuous
  have hcont_d2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hcont_lhs : Continuous (fun x ↦ bsGenerator r σ f x - r * f x) := by
    rw [show (fun x ↦ bsGenerator r σ f x - r * f x) = fun x ↦
        (r - σ ^ 2 / 2) * deriv f x + (σ ^ 2 / 2) * deriv (deriv f) x - r * f x by
      ext x; rw [bsGenerator_def]]
    exact ((continuous_const.mul hcont_d1).add (continuous_const.mul hcont_d2)).sub
      (continuous_const.mul hcont_f)
  have hleft_sub : ∀ y ≤ b, f y = K - Real.exp y := by
    intro y hy
    rw [hleft y hy, max_eq_left]
    rw [sub_nonneg, ← Real.exp_log hK]
    exact Real.exp_le_exp.mpr (hy.trans hb.le)
  have hleft_val : ∀ x ∈ Iio b, bsGenerator r σ f x - r * f x = -r * K := by
    intro x hx
    have hd1_ev : deriv f =ᶠ[𝓝 x] fun u ↦ -Real.exp u := by
      filter_upwards [Iio_mem_nhds hx] with u hu
      have hev_u : f =ᶠ[𝓝 u] fun v ↦ K - Real.exp v := by
        filter_upwards [Iio_mem_nhds hu] with v hv
        exact hleft_sub v hv.le
      rw [hev_u.deriv_eq]
      have h1 : HasDerivAt (fun v ↦ K - Real.exp v) (0 - Real.exp u) u :=
        (hasDerivAt_const u K).sub (Real.hasDerivAt_exp u)
      rw [zero_sub] at h1
      exact h1.deriv
    have hd1 : deriv f x = -Real.exp x := hd1_ev.eq_of_nhds
    have hd2 : deriv (deriv f) x = -Real.exp x := by
      rw [hd1_ev.deriv_eq]
      exact (Real.hasDerivAt_exp x).neg.deriv
    rw [bsGenerator_def, hd1, hd2, hleft_sub x hx.le]
    ring
  have hlim_left : Tendsto (fun x ↦ bsGenerator r σ f x - r * f x) (𝓝[<] b) (𝓝 (-r * K)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hleft_val x hx).symm)
  have hlim_right : Tendsto (fun x ↦ bsGenerator r σ f x - r * f x) (𝓝[>] b) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hright x hx).symm)
  have hb_left : bsGenerator r σ f b - r * f b = -r * K :=
    tendsto_nhds_unique hcont_lhs.continuousAt.continuousWithinAt.tendsto hlim_left
  have hb_right : bsGenerator r σ f b - r * f b = 0 :=
    tendsto_nhds_unique hcont_lhs.continuousAt.continuousWithinAt.tendsto hlim_right
  linarith [mul_pos hr hK]

/-- Failure of smooth pasting at the Case-2 drawdown stopping boundary $x = \overline{x} - c$:
for $\overline{x} > a^* + c$, the right-hand derivative of $x \mapsto V_{\mathrm{case2}}(x,
\overline{x})$ at $x = \overline{x} - c$ strictly exceeds $-e^{\overline{x} - c}$ (the left-hand
derivative of $(K - e^x)^+$ when $\overline{x} < \log K + c$). -/
theorem erratum_hjb_case2_not_smooth_paste {r σ K c xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : optimalBarrier r σ K c + c < xbar) :
    -Real.exp (xbar - c) <
      deriv (fun x ↦ valueCase2 r σ K c x xbar) (xbar - c) := by
  let a : ℝ := optimalBarrier r σ K c
  let lam : ℝ := scaleLambda r σ c
  let del : ℝ := scaleDelta r σ c
  have hWc_pos : 0 < scaleW r σ c := scaleW_pos hr hσ hc
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let Φ : ℝ → ℝ := fun m ↦ (σ ^ 2 / 2) * Real.exp (m - c) -
    (K - Real.exp (m - c)) * (scaleZ r σ c / scaleW r σ c) +
    valueComp8 r σ K c m / scaleW r σ c
  have hderiv_sub : ∀ m : ℝ, HasDerivAt (fun x ↦ valueCase2 r σ K c x m)
      (-Real.exp (m - c) + (2 / σ ^ 2) * Φ m) (m - c) := fun m ↦ by
    rw [show (fun x ↦ valueCase2 r σ K c x m) = fun x ↦
        (K - Real.exp (m - c)) * (scaleZ r σ (x + c - m) -
          (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - m)) +
          (scaleW r σ (x + c - m) / scaleW r σ c) * valueComp8 r σ K c m from
      funext fun x ↦ by rw [valueCase2_def, valueComp6_def, valueComp7_def]]
    have hshift : HasDerivAt (fun x ↦ x + c - m) 1 (m - c) :=
      ((hasDerivAt_id (m - c)).add_const c).sub_const m
    have hZ := (hasDerivAt_scaleZ hr hσ (m - c + c - m)).comp (m - c) hshift
    have hW := (hasDerivAt_scaleW r σ (m - c + c - m)).comp (m - c) hshift
    have hd := ((hZ.sub (hW.const_mul (scaleZ r σ c / scaleW r σ c))).const_mul
      (K - Real.exp (m - c))).add ((hW.div_const (scaleW r σ c)).mul_const (valueComp8 r σ K c m))
    have hval : (K - Real.exp (m - c)) *
        (r * scaleW r σ (m - c + c - m) * 1 -
          (scaleZ r σ c / scaleW r σ c) * (scaleWDeriv r σ (m - c + c - m) * 1)) +
        (scaleWDeriv r σ (m - c + c - m) * 1 / scaleW r σ c) * valueComp8 r σ K c m =
        -Real.exp (m - c) + (2 / σ ^ 2) * Φ m := by
      rw [show m - c + c - m = 0 by ring, scaleW_zero, scaleWDeriv_zero hr hσ]
      dsimp only [Φ]
      field_simp [hσ2_pos.ne', hWc_pos.ne']
      ring
    exact hval ▸ hd
  have hΦ_zero : Φ (a + c) = 0 := by
    have hd1 : HasDerivAt (fun x ↦ valueCase2 r σ K c x (a + c)) (-Real.exp a) a := by
      rw [show (fun x ↦ valueCase2 r σ K c x (a + c)) =
          fun x ↦ valueCase1 r σ K c x (a + c) from
        funext fun x ↦ valueCase2_at_add hr hσ hc K x]
      exact hasDerivAt_valueCase1_at_optimalBarrier hr hσ hK hc (by dsimp only [a]; linarith)
    have hd2 := hderiv_sub (a + c)
    rw [show a + c - c = a by ring] at hd2
    have h2σ : (2 / σ ^ 2) ≠ 0 := (div_pos two_pos hσ2_pos).ne'
    have heq : -Real.exp a + (2 / σ ^ 2) * Φ (a + c) = -Real.exp a := hd2.unique hd1
    exact mul_left_cancel₀ h2σ (by linarith)
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr (scaleLambda_gt_one hr hσ hc).ne
  have hld_prod : lam * (Real.exp c - del) = Real.exp c := by
    have hdiv := (div_eq_iff h1lam).mp (scaleLambda_mul_scaleDelta_div hr hσ hc)
    dsimp only [lam, del] at hdiv ⊢
    linarith
  have hΦ_deriv : ∀ m : ℝ, HasDerivAt Φ
      (K * Real.exp c * Real.exp (lam * (m - Real.log K - c)) / scaleW r σ c) m := fun m ↦ by
    have hm_c : HasDerivAt (fun s ↦ Real.exp (s - c)) (Real.exp (m - c) * 1) m :=
      ((hasDerivAt_id m).sub_const c).exp
    have h1 : HasDerivAt (fun u ↦ del * K - Real.exp u) (0 - Real.exp m) m :=
      (hasDerivAt_const m (del * K)).sub (Real.hasDerivAt_exp m)
    have harg : HasDerivAt (fun u ↦ lam * (u - Real.log K - c)) (lam * 1) m :=
      (((hasDerivAt_id m).sub_const (Real.log K)).sub_const c).const_mul lam
    have h8 : HasDerivAt (valueComp8 r σ K c)
        ((0 - Real.exp m) +
          K * (Real.exp (lam * (m - Real.log K - c)) * (lam * 1)) * (Real.exp c - del)) m := by
      rw [show valueComp8 r σ K c = fun u ↦ del * K - Real.exp u +
          K * Real.exp (lam * (u - Real.log K - c)) * (Real.exp c - del) from
        funext fun u ↦ valueComp8_def r σ K c u]
      exact h1.add (((harg.exp).const_mul K).mul_const (Real.exp c - del))
    have hd : HasDerivAt Φ
        ((σ ^ 2 / 2) * (Real.exp (m - c) * 1) -
          (0 - Real.exp (m - c) * 1) * (scaleZ r σ c / scaleW r σ c) +
          ((0 - Real.exp m) +
            K * (Real.exp (lam * (m - Real.log K - c)) * (lam * 1)) * (Real.exp c - del)) /
            scaleW r σ c) m :=
      ((hm_c.const_mul (σ ^ 2 / 2)).sub
        (((hasDerivAt_const m K).sub hm_c).mul_const (scaleZ r σ c / scaleW r σ c))).add
        (h8.div_const (scaleW r σ c))
    have hval : (σ ^ 2 / 2) * (Real.exp (m - c) * 1) -
        (0 - Real.exp (m - c) * 1) * (scaleZ r σ c / scaleW r σ c) +
        ((0 - Real.exp m) +
          K * (Real.exp (lam * (m - Real.log K - c)) * (lam * 1)) * (Real.exp c - del)) /
          scaleW r σ c =
        K * Real.exp c * Real.exp (lam * (m - Real.log K - c)) / scaleW r σ c := by
      have hmul_ld :
          K * (Real.exp (lam * (m - Real.log K - c)) * (lam * 1)) * (Real.exp c - del) =
          K * (lam * (Real.exp c - del)) * Real.exp (lam * (m - Real.log K - c)) := by ring
      rw [hmul_ld, hld_prod,
        show Real.exp m = Real.exp (m - c) * Real.exp c by rw [← Real.exp_add, sub_add_cancel],
        exp_eq_scaleZ_add_mul_scaleW hr hσ c]
      field_simp [hWc_pos.ne']
      ring
    exact hval ▸ hd
  have hΦ_mono : StrictMono Φ := strictMono_of_hasDerivAt_pos hΦ_deriv fun m ↦
    div_pos (mul_pos (mul_pos hK (Real.exp_pos c)) (Real.exp_pos _)) hWc_pos
  have hΦ_pos : 0 < Φ xbar := hΦ_zero ▸ hΦ_mono hxbar
  rw [(hderiv_sub xbar).deriv]
  linarith [mul_pos (div_pos two_pos hσ2_pos) hΦ_pos]

end LemmaHJBCounterexamples

/-! ### 3. Comparative-Statics Discrepancy (`Sensis_v.png`, Section 3) -/

section SensisVCounterexamples

private lemma rpow_anti_of_lt_one {x p q : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hpq : p < q) :
    x ^ q < x ^ p := by
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, Real.exp_lt_exp]
  nlinarith [Real.log_neg hx0 hx1]

private lemma strictAntiOn_pow_add_nat_div (n : ℕ) (hn : 1 ≤ n) :
    StrictAntiOn (fun u : ℝ ↦ u ^ n + (n : ℝ) / u) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ fun u hu ↦ ?_
  · exact (continuousOn_pow n).add
      (continuousOn_const.div continuousOn_id fun u hu ↦ hu.1.ne')
  · rw [interior_Ioc] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ n + (n : ℝ) / t)
        ((n : ℝ) * u ^ (n - 1) - (n : ℝ) / u ^ 2) u := by
      have h1 := hasDerivAt_pow n u
      have h2 := (hasDerivAt_const u (n : ℝ)).div (hasDerivAt_id u) hu0.ne'
      have hval : (n : ℝ) * u ^ (n - 1) + (0 * u - (n : ℝ) * 1) / u ^ 2 =
          (n : ℝ) * u ^ (n - 1) - (n : ℝ) / u ^ 2 := by ring
      exact hval ▸ h1.add h2
    rw [hd.deriv]
    have hsq_pos : 0 < u ^ 2 := sq_pos_of_pos hu0
    have hsq_lt : u ^ 2 < 1 := by
      simpa only [one_pow] using sq_lt_sq' (by linarith) hu1
    have hpow_le : u ^ (n - 1) ≤ 1 := pow_le_one₀ hu0.le hu1.le
    have h1 : u ^ (n - 1) * u ^ 2 < 1 := by
      calc u ^ (n - 1) * u ^ 2 ≤ 1 * u ^ 2 := by gcongr
        _ = u ^ 2 := one_mul _
        _ < 1 := hsq_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h2 : (n : ℝ) * u ^ (n - 1) * u ^ 2 < (n : ℝ) := by
      rw [mul_assoc]
      calc (n : ℝ) * (u ^ (n - 1) * u ^ 2) < (n : ℝ) * 1 := by gcongr
        _ = (n : ℝ) := mul_one _
    have h3 : (n : ℝ) * u ^ (n - 1) < (n : ℝ) / u ^ 2 := (lt_div_iff₀ hsq_pos).mpr h2
    linarith

private lemma valueFunction_at_log_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hK_lt : Real.log K < optimalBarrier r σ K c + c) (n : ℕ)
    (hγ : scaleGamma r σ = -(n : ℝ)) :
    valueFunction ℱ B P r σ K c (Real.log K) (Real.log K) =
      (K / (1 + (n : ℝ))) *
        ((Real.exp (optimalBarrier r σ K c) / K) ^ n +
          (n : ℝ) / (Real.exp (optimalBarrier r σ K c) / K) - (1 + (n : ℝ))) := by
  let a : ℝ := optimalBarrier r σ K c
  let u : ℝ := Real.exp a / K
  have haL : a < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  rw [main_pricing_theorem_case1 hB hcont hr hσ hK hc haL le_rfl hK_lt,
    valueCase1_eq_payoff_add hr hσ hK hc haL.ne', Real.exp_log hK, sub_self, zero_add]
  have hu_pos : 0 < u := div_pos (Real.exp_pos a) hK
  have hexp_sub : Real.exp (Real.log K - a) = 1 / u := by
    rw [Real.exp_sub, Real.exp_log hK]; dsimp only [u]; field_simp
  have hexp_gam : Real.exp (scaleGamma r σ * (Real.log K - a)) = u ^ n := by
    rw [hγ, show -(n : ℝ) * (Real.log K - a) = (n : ℝ) * (a - Real.log K) by ring,
      Real.exp_nat_mul, Real.exp_sub, Real.exp_log hK]
  have h1n : (1 + (n : ℝ)) ≠ 0 := by positivity
  rw [scaleZ_def, hexp_sub, hexp_gam, hγ]
  dsimp only [a, u] at *
  field_simp [hu_pos.ne', h1n]
  ring

private lemma exp_optimalBarrier_div_100_eq {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (n : ℕ) (hγ : scaleGamma r σ = -(n : ℝ)) :
    Real.exp (optimalBarrier r σ 100 (Real.log (6 / 5))) / 100 =
      ((n : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ n) / ((1 + (n : ℝ)) * (6 / 5))) ^
        (((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ n) / ((6 / 5 : ℝ) + (n : ℝ) * (5 / 6 : ℝ) ^ n)) := by
  have hc : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hec : Real.exp (Real.log (6 / 5)) = 6 / 5 := Real.exp_log (by norm_num)
  have hegc : Real.exp (scaleGamma r σ * Real.log (6 / 5)) = (5 / 6 : ℝ) ^ n := by
    rw [hγ, show -(n : ℝ) * Real.log (6 / 5) = -((n : ℝ) * Real.log (6 / 5)) by ring,
      Real.exp_neg, Real.exp_nat_mul, hec, ← inv_pow, show (6 / 5 : ℝ)⁻¹ = 5 / 6 by norm_num]
  rw [exp_optimalBarrier_eq hr hσ (by norm_num) hc, mul_div_cancel_left₀ _ (by norm_num)]
  have hC : scaleConst r σ ≠ 0 := (scaleConst_pos hr hσ).ne'
  congr 1
  · rw [hegc, hγ, hec]; ring
  · rw [scaleW_def, scaleWDeriv_def, mul_div_mul_left _ _ hC, hegc, hγ, hec]; ring

private lemma log_100_lt_optimalBarrier_add_of_div_gt {r σ : ℝ}
    (hgt : (5 / 6 : ℝ) < Real.exp (optimalBarrier r σ 100 (Real.log (6 / 5))) / 100) :
    Real.log 100 < optimalBarrier r σ 100 (Real.log (6 / 5)) + Real.log (6 / 5) := by
  refine Real.exp_lt_exp.mp ?_
  rw [Real.exp_log (by norm_num), Real.exp_add, Real.exp_log (by norm_num)]
  nlinarith

private lemma five_sixths_pow_five_bounds :
    (2 / 5 : ℝ) < (5 / 6 : ℝ) ^ 5 ∧ (5 / 6 : ℝ) ^ 5 < 41 / 100 := by
  have h5 : (5 / 6 : ℝ) ^ 5 = 3125 / 7776 := by norm_num
  rw [h5]
  constructor <;> norm_num

private lemma five_sixths_pow_ten_bounds :
    (4 / 25 : ℝ) < (5 / 6 : ℝ) ^ 10 ∧ (5 / 6 : ℝ) ^ 10 < 17 / 100 := by
  obtain ⟨hlo, hhi⟩ := five_sixths_pow_five_bounds
  rw [show (5 / 6 : ℝ) ^ 10 = ((5 / 6 : ℝ) ^ 5) ^ 2 by ring]
  constructor
  · calc (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 := by norm_num
      _ < ((5 / 6 : ℝ) ^ 5) ^ 2 := by gcongr
  · calc ((5 / 6 : ℝ) ^ 5) ^ 2 < (41 / 100 : ℝ) ^ 2 := by gcongr
      _ < 17 / 100 := by norm_num

private lemma five_sixths_pow_twenty_bounds :
    (16 / 625 : ℝ) < (5 / 6 : ℝ) ^ 20 ∧ (5 / 6 : ℝ) ^ 20 < 3 / 100 := by
  obtain ⟨hlo, hhi⟩ := five_sixths_pow_ten_bounds
  rw [show (5 / 6 : ℝ) ^ 20 = ((5 / 6 : ℝ) ^ 10) ^ 2 by ring]
  constructor
  · calc (16 / 625 : ℝ) = (4 / 25 : ℝ) ^ 2 := by norm_num
      _ < ((5 / 6 : ℝ) ^ 10) ^ 2 := by gcongr
  · calc ((5 / 6 : ℝ) ^ 10) ^ 2 < (17 / 100 : ℝ) ^ 2 := by gcongr
      _ < 3 / 100 := by norm_num

private lemma sensis_v_bound_one_fifth_one_fifth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω)) :
    valueFunction ℱ B P (1 / 5) (1 / 5) 100 (Real.log (6 / 5))
        (Real.log 100) (Real.log 100) < 4 := by
  have hr : (0 : ℝ) < 1 / 5 := by norm_num
  have hσ : (0 : ℝ) < 1 / 5 := by norm_num
  have hK : (0 : ℝ) < 100 := by norm_num
  have hc : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hγ : scaleGamma (1 / 5) (1 / 5) = -((10 : ℕ) : ℝ) := by rw [scaleGamma_def]; norm_num
  let R : ℝ := ((10 : ℕ) : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 10) /
    ((1 + ((10 : ℕ) : ℝ)) * (6 / 5))
  let p : ℝ := ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 10) /
    ((6 / 5 : ℝ) + ((10 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ 10)
  let u : ℝ := Real.exp (optimalBarrier (1 / 5) (1 / 5) 100 (Real.log (6 / 5))) / 100
  have hu_eq : u = R ^ p := exp_optimalBarrier_div_100_eq hr hσ 10 hγ
  obtain ⟨hp10_lo, hp10_hi⟩ := five_sixths_pow_ten_bounds
  have hR_lo : (103 / 132 : ℝ) < R := by
    dsimp only [R]
    calc (103 / 132 : ℝ) = ((10 : ℕ) : ℝ) * ((6 / 5 : ℝ) - 17 / 100) /
          ((1 + ((10 : ℕ) : ℝ)) * (6 / 5)) := by norm_num
      _ < ((10 : ℕ) : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 10) /
            ((1 + ((10 : ℕ) : ℝ)) * (6 / 5)) := by gcongr
  have hR0 : 0 < R := lt_trans (by norm_num) hR_lo
  have hR1 : R < 1 := by
    dsimp only [R]
    have hnum_lt : ((10 : ℕ) : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 10) <
        ((1 + ((10 : ℕ) : ℝ)) * (6 / 5)) := by
      have hp10_pos : (0 : ℝ) < (5 / 6 : ℝ) ^ 10 := by positivity
      push_cast; linarith
    exact (div_lt_one (by norm_num)).mpr hnum_lt
  have hp_lt : p < 3 / 8 := by
    dsimp only [p]
    have hnum_pos : 0 < (6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 10 := by linarith
    calc ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 10) / ((6 / 5 : ℝ) + ((10 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ 10)
        < ((6 / 5 : ℝ) - 4 / 25) / ((6 / 5 : ℝ) + ((10 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ 10) := by
          gcongr
      _ < ((6 / 5 : ℝ) - 4 / 25) / ((6 / 5 : ℝ) + ((10 : ℕ) : ℝ) * (4 / 25)) := by gcongr
      _ < 3 / 8 := by norm_num
  have hrpow1 : (103 / 132 : ℝ) ^ ((3 : ℝ) / 8) < R ^ p := by
    have ha : (103 / 132 : ℝ) ^ ((3 : ℝ) / 8) < R ^ ((3 : ℝ) / 8) :=
      Real.rpow_lt_rpow (by norm_num) hR_lo (by norm_num)
    have hb : R ^ ((3 : ℝ) / 8) < R ^ p := rpow_anti_of_lt_one hR0 hR1 hp_lt
    exact ha.trans hb
  have h91_8 : ((91 : ℝ) / 100) ^ (8 : ℕ) < 19 / 40 := by
    have h2 : ((91 : ℝ) / 100) ^ 2 < 83 / 100 := by norm_num
    have h4 : ((91 : ℝ) / 100) ^ 4 < 689 / 1000 := by
      rw [show ((91 : ℝ) / 100) ^ 4 = (((91 : ℝ) / 100) ^ 2) ^ 2 by ring]
      calc (((91 : ℝ) / 100) ^ 2) ^ 2 < (83 / 100 : ℝ) ^ 2 := by gcongr
        _ < 689 / 1000 := by norm_num
    rw [show ((91 : ℝ) / 100) ^ 8 = (((91 : ℝ) / 100) ^ 4) ^ 2 by ring]
    calc (((91 : ℝ) / 100) ^ 4) ^ 2 < (689 / 1000 : ℝ) ^ 2 := by gcongr
      _ < 19 / 40 := by norm_num
  have hbase : ((91 : ℝ) / 100) ^ (8 : ℝ) < (103 / 132 : ℝ) ^ (3 : ℝ) := by
    rw [show (8 : ℝ) = (8 : ℕ) by norm_num, show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    have h103 : (19 : ℝ) / 40 < (103 / 132 : ℝ) ^ 3 := by norm_num
    exact h91_8.trans h103
  have hpow8 : (((91 : ℝ) / 100) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) = 91 / 100 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hpow3 : ((103 / 132 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 8) = (103 / 132 : ℝ) ^ ((3 : ℝ) / 8) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hrpow2 : (91 : ℝ) / 100 < (103 / 132 : ℝ) ^ ((3 : ℝ) / 8) := by
    rw [← hpow8, ← hpow3]
    exact Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
  have hu_gt : (91 : ℝ) / 100 < u := hu_eq ▸ hrpow2.trans hrpow1
  have hu_lt1 : u < 1 := (div_lt_one hK).mpr (exp_optimalBarrier_lt hr hσ hK hc)
  have hK_lt : Real.log 100 < optimalBarrier (1 / 5) (1 / 5) 100 (Real.log (6 / 5)) +
      Real.log (6 / 5) :=
    log_100_lt_optimalBarrier_add_of_div_gt (lt_trans (by norm_num) hu_gt)
  rw [valueFunction_at_log_eq hB hcont hr hσ hK hc hK_lt 10 hγ]
  have hmono : u ^ 10 + (10 : ℝ) / u < (91 / 100 : ℝ) ^ 10 + 10 / (91 / 100) :=
    strictAntiOn_pow_add_nat_div 10 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨lt_trans (by norm_num) hu_gt, hu_lt1.le⟩ hu_gt
  have h91_10 : (91 / 100 : ℝ) ^ 10 < 2 / 5 := by
    have h2 : (91 / 100 : ℝ) ^ 2 < 83 / 100 := by norm_num
    rw [show (91 / 100 : ℝ) ^ 10 = (91 / 100 : ℝ) ^ 2 * (91 / 100 : ℝ) ^ 8 by ring]
    calc (91 / 100 : ℝ) ^ 2 * (91 / 100 : ℝ) ^ 8 < (83 / 100) * (19 / 40) := by gcongr
      _ < 2 / 5 := by norm_num
  calc (100 / (1 + ((10 : ℕ) : ℝ))) * (u ^ 10 + ((10 : ℕ) : ℝ) / u - (1 + ((10 : ℕ) : ℝ)))
      < (100 / (1 + (10 : ℝ))) * ((91 / 100 : ℝ) ^ 10 + 10 / (91 / 100) - (1 + 10)) := by
        push_cast; gcongr
    _ < (100 / (1 + (10 : ℝ))) * (2 / 5 + 10 / (91 / 100) - (1 + 10)) := by gcongr
    _ < 4 := by norm_num

private lemma sensis_v_bound_one_tenth_one_fifth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω)) :
    4 < valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5))
        (Real.log 100) (Real.log 100) := by
  have hr : (0 : ℝ) < 1 / 10 := by norm_num
  have hσ : (0 : ℝ) < 1 / 5 := by norm_num
  have hK : (0 : ℝ) < 100 := by norm_num
  have hc : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hγ : scaleGamma (1 / 10) (1 / 5) = -((5 : ℕ) : ℝ) := by rw [scaleGamma_def]; norm_num
  let R : ℝ := ((5 : ℕ) : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 5) /
    ((1 + ((5 : ℕ) : ℝ)) * (6 / 5))
  let p : ℝ := ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 5) /
    ((6 / 5 : ℝ) + ((5 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ 5)
  let u : ℝ := Real.exp (optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5))) / 100
  have hu_eq : u = R ^ p := exp_optimalBarrier_div_100_eq hr hσ 5 hγ
  have hR0 : 0 < R := by dsimp only [R]; norm_num
  have hR1 : R < 1 := by dsimp only [R]; norm_num
  have hR_lt : R < 5 / 9 := by dsimp only [R]; norm_num
  have hp_gt : 6 / 25 < p := by dsimp only [p]; norm_num
  have hrpow1 : R ^ p < (5 / 9 : ℝ) ^ ((6 : ℝ) / 25) := by
    have ha : R ^ p < R ^ ((6 : ℝ) / 25) := rpow_anti_of_lt_one hR0 hR1 hp_gt
    have hb : R ^ ((6 : ℝ) / 25) < (5 / 9 : ℝ) ^ ((6 : ℝ) / 25) :=
      Real.rpow_lt_rpow hR0.le hR_lt (by norm_num)
    exact ha.trans hb
  have h87_5 : (497 / 1000 : ℝ) < (87 / 100 : ℝ) ^ 5 := by
    have h2 : (756 / 1000 : ℝ) < (87 / 100 : ℝ) ^ 2 := by norm_num
    have h4 : (5715 / 10000 : ℝ) < (87 / 100 : ℝ) ^ 4 := by
      rw [show (87 / 100 : ℝ) ^ 4 = ((87 / 100 : ℝ) ^ 2) ^ 2 by ring]
      calc (5715 / 10000 : ℝ) < (756 / 1000 : ℝ) ^ 2 := by norm_num
        _ < ((87 / 100 : ℝ) ^ 2) ^ 2 := by gcongr
    rw [show (87 / 100 : ℝ) ^ 5 = (87 / 100 : ℝ) * (87 / 100 : ℝ) ^ 4 by ring]
    calc (497 / 1000 : ℝ) < (87 / 100 : ℝ) * (5715 / 10000) := by norm_num
      _ < (87 / 100 : ℝ) * (87 / 100 : ℝ) ^ 4 := by gcongr
  have h87_25 : (3 / 100 : ℝ) < (87 / 100 : ℝ) ^ 25 := by
    have hbern : (97 / 100 : ℝ) ≤ (1 + (-3 / 500 : ℝ)) ^ 5 := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -3 / 500 by norm_num) 5
      linarith only [hb]
    have hprod : ((1 / 2 : ℝ) * (1 + (-3 / 500 : ℝ))) ^ 5 =
        (1 / 32 : ℝ) * (1 + (-3 / 500 : ℝ)) ^ 5 := by ring
    have h497_5 : (3 / 100 : ℝ) < (497 / 1000 : ℝ) ^ 5 := by
      calc (3 / 100 : ℝ) < (1 / 32 : ℝ) * (97 / 100) := by norm_num
        _ ≤ (1 / 32 : ℝ) * (1 + (-3 / 500 : ℝ)) ^ 5 := by gcongr
        _ = ((1 / 2 : ℝ) * (1 + (-3 / 500 : ℝ))) ^ 5 := hprod.symm
        _ = (497 / 1000 : ℝ) ^ 5 := by norm_num
    rw [show (87 / 100 : ℝ) ^ 25 = ((87 / 100 : ℝ) ^ 5) ^ 5 by ring]
    calc (3 / 100 : ℝ) < (497 / 1000 : ℝ) ^ 5 := h497_5
      _ < ((87 / 100 : ℝ) ^ 5) ^ 5 := by gcongr
  have hbase : (5 / 9 : ℝ) ^ (6 : ℝ) < ((87 : ℝ) / 100) ^ (25 : ℝ) := by
    rw [show (6 : ℝ) = (6 : ℕ) by norm_num, show (25 : ℝ) = (25 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    have h59 : (5 / 9 : ℝ) ^ 6 < 3 / 100 := by norm_num
    exact h59.trans h87_25
  have hpow25 : (((87 : ℝ) / 100) ^ (25 : ℝ)) ^ ((1 : ℝ) / 25) = 87 / 100 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hpow6 : ((5 / 9 : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 25) = (5 / 9 : ℝ) ^ ((6 : ℝ) / 25) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hrpow2 : (5 / 9 : ℝ) ^ ((6 : ℝ) / 25) < 87 / 100 := by
    rw [← hpow25, ← hpow6]
    exact Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
  have hu_lt : u < 87 / 100 := hu_eq ▸ hrpow1.trans hrpow2
  have hu_pos : 0 < u := div_pos (Real.exp_pos _) hK
  rw [valueFunction_at_log_eq hB hcont hr hσ hK hc
    benchmark_log_100_lt_optimalBarrier_add 5 hγ]
  have hmono : (87 / 100 : ℝ) ^ 5 + 5 / (87 / 100) < u ^ 5 + (5 : ℝ) / u :=
    strictAntiOn_pow_add_nat_div 5 (by norm_num)
      ⟨hu_pos, hu_lt.le.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hu_lt
  calc 4 < (100 / (1 + (5 : ℝ))) * (497 / 1000 + 5 / (87 / 100) - (1 + 5)) := by norm_num
    _ < (100 / (1 + (5 : ℝ))) * ((87 / 100 : ℝ) ^ 5 + 5 / (87 / 100) - (1 + 5)) := by gcongr
    _ < (100 / (1 + ((5 : ℕ) : ℝ))) * (u ^ 5 + ((5 : ℕ) : ℝ) / u - (1 + ((5 : ℕ) : ℝ))) := by
        push_cast; gcongr

private lemma sensis_v_bound_one_tenth_one_tenth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω)) :
    valueFunction ℱ B P (1 / 10) (1 / 10) 100 (Real.log (6 / 5))
        (Real.log 100) (Real.log 100) < 4 := by
  have hr : (0 : ℝ) < 1 / 10 := by norm_num
  have hσ : (0 : ℝ) < 1 / 10 := by norm_num
  have hK : (0 : ℝ) < 100 := by norm_num
  have hc : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hγ : scaleGamma (1 / 10) (1 / 10) = -((20 : ℕ) : ℝ) := by rw [scaleGamma_def]; norm_num
  let R : ℝ := ((20 : ℕ) : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 20) /
    ((1 + ((20 : ℕ) : ℝ)) * (6 / 5))
  let p : ℝ := ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 20) /
    ((6 / 5 : ℝ) + ((20 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ 20)
  let u : ℝ := Real.exp (optimalBarrier (1 / 10) (1 / 10) 100 (Real.log (6 / 5))) / 100
  have hu_eq : u = R ^ p := exp_optimalBarrier_div_100_eq hr hσ 20 hγ
  obtain ⟨hp20_lo, hp20_hi⟩ := five_sixths_pow_twenty_bounds
  have hR_lo : (13 / 14 : ℝ) < R := by
    dsimp only [R]
    calc (13 / 14 : ℝ) = ((20 : ℕ) : ℝ) * ((6 / 5 : ℝ) - 3 / 100) /
          ((1 + ((20 : ℕ) : ℝ)) * (6 / 5)) := by norm_num
      _ < ((20 : ℕ) : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 20) /
            ((1 + ((20 : ℕ) : ℝ)) * (6 / 5)) := by gcongr
  have hR0 : 0 < R := lt_trans (by norm_num) hR_lo
  have hR1 : R < 1 := by
    dsimp only [R]
    have hnum_lt : ((20 : ℕ) : ℝ) * ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 20) <
        ((1 + ((20 : ℕ) : ℝ)) * (6 / 5)) := by
      have hp20_pos : (0 : ℝ) < (5 / 6 : ℝ) ^ 20 := by positivity
      push_cast; linarith
    exact (div_lt_one (by norm_num)).mpr hnum_lt
  have hp_lt : p < 3 / 4 := by
    dsimp only [p]
    have hnum_pos : 0 < (6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 20 := by linarith
    calc ((6 / 5 : ℝ) - (5 / 6 : ℝ) ^ 20) / ((6 / 5 : ℝ) + ((20 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ 20)
        < ((6 / 5 : ℝ) - 16 / 625) / ((6 / 5 : ℝ) + ((20 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ 20) := by
          gcongr
      _ < ((6 / 5 : ℝ) - 16 / 625) / ((6 / 5 : ℝ) + ((20 : ℕ) : ℝ) * (16 / 625)) := by gcongr
      _ < 3 / 4 := by norm_num
  have hrpow1 : (13 / 14 : ℝ) ^ ((3 : ℝ) / 4) < R ^ p := by
    have ha : (13 / 14 : ℝ) ^ ((3 : ℝ) / 4) < R ^ ((3 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by norm_num) hR_lo (by norm_num)
    have hb : R ^ ((3 : ℝ) / 4) < R ^ p := rpow_anti_of_lt_one hR0 hR1 hp_lt
    exact ha.trans hb
  have h94_4 : ((94 : ℝ) / 100) ^ (4 : ℕ) < 4 / 5 := by
    have h2 : ((94 : ℝ) / 100) ^ 2 < 89 / 100 := by norm_num
    rw [show ((94 : ℝ) / 100) ^ 4 = (((94 : ℝ) / 100) ^ 2) ^ 2 by ring]
    calc (((94 : ℝ) / 100) ^ 2) ^ 2 < (89 / 100 : ℝ) ^ 2 := by gcongr
      _ < 4 / 5 := by norm_num
  have hbase : ((94 : ℝ) / 100) ^ (4 : ℝ) < (13 / 14 : ℝ) ^ (3 : ℝ) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    have h13 : (4 : ℝ) / 5 < (13 / 14 : ℝ) ^ 3 := by norm_num
    exact h94_4.trans h13
  have hpow4 : (((94 : ℝ) / 100) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = 94 / 100 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hpow3 : ((13 / 14 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 4) = (13 / 14 : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hrpow2 : (94 : ℝ) / 100 < (13 / 14 : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← hpow4, ← hpow3]
    exact Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
  have hu_gt : (94 : ℝ) / 100 < u := hu_eq ▸ hrpow2.trans hrpow1
  have hu_lt1 : u < 1 := (div_lt_one hK).mpr (exp_optimalBarrier_lt hr hσ hK hc)
  have hK_lt : Real.log 100 < optimalBarrier (1 / 10) (1 / 10) 100 (Real.log (6 / 5)) +
      Real.log (6 / 5) :=
    log_100_lt_optimalBarrier_add_of_div_gt (lt_trans (by norm_num) hu_gt)
  rw [valueFunction_at_log_eq hB hcont hr hσ hK hc hK_lt 20 hγ]
  have hmono : u ^ 20 + (20 : ℝ) / u < (94 / 100 : ℝ) ^ 20 + 20 / (94 / 100) :=
    strictAntiOn_pow_add_nat_div 20 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨lt_trans (by norm_num) hu_gt, hu_lt1.le⟩ hu_gt
  have h94_20 : (94 / 100 : ℝ) ^ 20 < 1 / 3 := by
    rw [show (94 / 100 : ℝ) ^ 20 = ((94 / 100 : ℝ) ^ 4) ^ 5 by ring]
    exact (pow_lt_pow_left₀ h94_4 (by positivity) (by decide)).trans (by norm_num)
  have h1 : u ^ 20 + ((20 : ℕ) : ℝ) / u < (94 / 100 : ℝ) ^ 20 + 20 / (94 / 100) := by
    simpa [show ((20 : ℕ) : ℝ) = 20 by norm_num] using hmono
  have hlt1 : u ^ 20 + ((20 : ℕ) : ℝ) / u - (1 + ((20 : ℕ) : ℝ)) <
      1 / 3 + 20 / (94 / 100) - (1 + 20) := by
    have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
    rw [h20] at h1 ⊢
    linarith only [h1, h94_20]
  have hlt2 : (100 / (1 + ((20 : ℕ) : ℝ))) *
      (u ^ 20 + ((20 : ℕ) : ℝ) / u - (1 + ((20 : ℕ) : ℝ))) <
      (100 / (1 + ((20 : ℕ) : ℝ))) * (1 / 3 + 20 / (94 / 100) - (1 + 20)) :=
    mul_lt_mul_of_pos_left hlt1 (by positivity)
  exact hlt2.trans (by norm_num)

/-- Concrete benchmark counterexample to the Section 3 verbal monotonicity claims
(`mainrevisionarxiv.tex`, line 664; see `Sensis_v.png`): at $S_0 = K = 100$ and $c = \log(6/5)$,
the put value at $(r, \sigma) = (0.1, 0.2)$ exceeds $4$, whereas both raising the interest rate to
$(0.2, 0.2)$ and lowering volatility to $(0.1, 0.1)$ push the option value strictly below $4$. -/
theorem erratum_sensis_v_benchmark_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω)) :
    let c := Real.log (6 / 5)
    let x := Real.log 100
    valueFunction ℱ B P (1 / 5) (1 / 5) 100 c x x < 4 ∧
    4 < valueFunction ℱ B P (1 / 10) (1 / 5) 100 c x x ∧
    valueFunction ℱ B P (1 / 10) (1 / 10) 100 c x x < 4 :=
  ⟨sensis_v_bound_one_fifth_one_fifth hB hcont,
   sensis_v_bound_one_tenth_one_fifth hB hcont,
   sensis_v_bound_one_tenth_one_tenth hB hcont⟩

end SensisVCounterexamples

/-! ### 4. Diagonal Stopping-Region Counterexample and Canonical Wiener-Space Witness -/

section Proposition1AndWitness

/-- Counterexample to unrestricted diagonal exclusion from the immediate stopping region: whenever
$(x, \overline{x})$ lies in the strict continuation region ($a^* < x \le \overline{x} < \log K + c$
and $\overline{x} - c < x$), every diagonal state $(b, b)$ with $b \ge \log K + c$ satisfies
$\overline{x} < b$, $(x, \overline{x}) \notin D$, and $(b, b) \in D$. -/
theorem erratum_prop1_diag_mem_stoppingRegion_of_ge_log_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar b : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hax : optimalBarrier r σ K c < x) (hxx : x ≤ xbar) (hxk : xbar < Real.log K + c)
    (hxc : xbar - c < x) (hb : Real.log K + c ≤ b) :
    xbar < b ∧ (x, xbar) ∉ stoppingRegion ℱ B P r σ K c ∧
      (b, b) ∈ stoppingRegion ℱ B P r σ K c := by
  refine ⟨by linarith, ?_, ?_⟩
  · intro hmem
    have hsub : (x, xbar) ∈ stoppingRegion ℱ B P r σ K c ∩ continuationDomain :=
      ⟨hmem, mem_continuationDomain.mpr hxx⟩
    rw [stoppingRegion_inter_continuationDomain hB hcont hr hσ hK hc] at hsub
    have hle : x ≤ optimalBoundaryFn r σ K c xbar := hsub.2
    rw [optimalBoundaryFn_def] at hle
    split_ifs at hle
    rcases le_max_iff.mp hle with h1 | h2 <;> linarith
  · have hsub : (b, b) ∈ stoppingRegion ℱ B P r σ K c ∩ continuationDomain := by
      rw [stoppingRegion_inter_continuationDomain hB hcont hr hσ hK hc]
      refine ⟨mem_continuationDomain.mpr le_rfl, ?_⟩
      rw [optimalBoundaryFn_def]
      split_ifs <;> linarith
    exact hsub.1

/-- Non-vacuous canonical Wiener-space instantiation of all four value-function,
stopping-region, and sensitivity discrepancy counterexamples at concrete benchmark parameters
$K = 100$ and $c = \log(6/5)$. -/
theorem exists_wiener_space_errata_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω),
      IsFilteredPreBrownianReal ℱ B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5))
          (Real.log 80) (Real.log 100) <
        valueCase1 (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) (Real.log 80) (Real.log 100) ∧
      (valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5))
          (Real.log 150) (Real.log 150) = 0 ∧
        0 < valueCase2 (1 / 10) (1 / 5) 100 (Real.log (6 / 5))
          (Real.log 150) (Real.log 150)) ∧
      (Real.log 100 < Real.log 120 ∧
        (Real.log 95, Real.log 100) ∉
          stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) ∧
        (Real.log 120, Real.log 120) ∈
          stoppingRegion ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5))) ∧
      (valueFunction ℱ B P (1 / 5) (1 / 5) 100 (Real.log (6 / 5))
          (Real.log 100) (Real.log 100) < 4 ∧
        4 < valueFunction ℱ B P (1 / 10) (1 / 5) 100 (Real.log (6 / 5))
          (Real.log 100) (Real.log 100) ∧
        valueFunction ℱ B P (1 / 10) (1 / 10) 100 (Real.log (6 / 5))
          (Real.log 100) (Real.log 100) < 4) := by
  let hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let hB :=
    isPreBrownianReal_gluedWienerProcess_levyCiesielski.isFilteredPreBrownianReal_natural
      hB_meas
  have hr : (0 : ℝ) < 1 / 10 := by norm_num
  have hσ : (0 : ℝ) < 1 / 5 := by norm_num
  have hK : (0 : ℝ) < 100 := by norm_num
  have hc : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hlog80_lt_a :
      Real.log 80 < optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) := by
    have h96 : Real.log 80 + Real.log (6 / 5) < Real.log 100 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        Real.log_lt_log_iff (by norm_num) (by norm_num)]
      norm_num
    linarith [benchmark_log_100_lt_optimalBarrier_add]
  have hlog80_le_100 : Real.log 80 ≤ Real.log 100 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h100_ne_a :
      Real.log 100 ≠ optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) := by
    have hlt : optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) < Real.log 100 :=
      lt_of_lt_of_le benchmark_optimalBarrier_lt_log_95 benchmark_log_95_le_log_100
    exact hlt.ne'
  have hlog120_eq : Real.log 100 + Real.log (6 / 5) = Real.log 120 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h120_lt_150 : Real.log 100 + Real.log (6 / 5) < Real.log 150 := by
    rw [hlog120_eq]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h100_sub_lt_95 : Real.log 100 - Real.log (6 / 5) < Real.log 95 := by
    have h114 : Real.log 100 < Real.log 95 + Real.log (6 / 5) := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        Real.log_lt_log_iff (by norm_num) (by norm_num)]
      norm_num
    linarith
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance,
    Filtration.natural gluedWienerProcess hB_meas,
    gluedWienerProcess, levyCiesielskiStdMeasure, hB, continuous_gluedWienerProcess,
    erratum_thm2_case1_ne_valueFunction hB continuous_gluedWienerProcess hr hσ hK hc
      hlog80_lt_a hlog80_le_100 benchmark_log_100_lt_optimalBarrier_add h100_ne_a,
    erratum_thm2_case2_ne_valueFunction hB continuous_gluedWienerProcess hr hσ hK hc
      h120_lt_150,
    erratum_prop1_diag_mem_stoppingRegion_of_ge_log_add hB continuous_gluedWienerProcess
      hr hσ hK hc benchmark_optimalBarrier_lt_log_95 benchmark_log_95_le_log_100
      (by linarith) h100_sub_lt_95 hlog120_eq.le,
    erratum_sensis_v_benchmark_bounds hB continuous_gluedWienerProcess⟩

end Proposition1AndWitness

end Papers.arxiv_2509_00999
