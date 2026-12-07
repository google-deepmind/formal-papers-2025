module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Nakamura, Takuma Yoshizumi,
   "Nonexistence of global weak solutions of Klein-Gordon equations with gauge variant
   semilinear terms in Friedmann-Lemaître-Robertson-Walker spacetimes", arXiv:2505.18633 (v1),
   https://arxiv.org/abs/2505.18633v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18633.Defs
public import Papers.arxiv_2505_18633.TestFunctions
import Papers.arxiv_2505_18633.FlrwScale
import Papers.arxiv_2505_18633.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FLRW Nonexistence Corollary and Parameter-Regime Remarks

This module formalizes Corollary 1.3 and Remarks 1.4, 1.5,
and 3.2 of Nakamura–Yoshizumi (`arXiv:2505.18633v1`).

## Main declarations

* `Papers.arxiv_2505_18633.cor3_nonexistence_case1`,
  `Papers.arxiv_2505_18633.cor3_nonexistence_case2`,
  `Papers.arxiv_2505_18633.cor3_nonexistence_case3`,
  `Papers.arxiv_2505_18633.cor3_nonexistence_flrw`: Corollary 1.3, establishing
  nonexistence of global weak solutions for the explicit FLRW scale factor `(Def-a)` across
  Minkowski ($H = 0$), expanding ($H > 0$, $\sigma > -1$), and contracting
  ($H < 0$, $\sigma < -1 - 2/n$) regimes.
* `Papers.arxiv_2505_18633.cor3_minkowski_nonvacuous`: concrete intended-domain non-vacuity
  witness verifying joint consistency of all hypotheses of Corollary 1.3 on smooth compactly
  supported initial data in Minkowski spacetime.
* `Papers.arxiv_2505_18633.cor3CriticalExp_bounds_and_limits`,
  `Papers.arxiv_2505_18633.cor3CriticalExp_at_subcrit_boundary`,
  `Papers.arxiv_2505_18633.cor3CriticalExp_erratum_counterexample`: Remark 1.4 on the critical
  exponent $p_0$, its asymptotic limits as $\sigma \to -\infty$, its value $p_0 = 1$ at the
  subcritical boundary $\sigma = -1 - 2/n$, and a counterexample to the source text's
  typographical slip $\sigma = -1 + 2/n$.
* `Papers.arxiv_2505_18633.cor3_threshold_weaker_than_jmp2025`: Remark 1.5,
  comparing the initial-data conditions of Corollary 1.3 with those of
  Nakamura–Yoshizumi (*J. Math. Phys.* 66, 2025).
* `Papers.arxiv_2505_18633.deSitter_curvedMass_characterization`,
  `Papers.arxiv_2505_18633.deSitter_expanding_obstruction`,
  `Papers.arxiv_2505_18633.deSitter_contracting_obstruction`: Remark 3.2,
  showing why the test-function decay conditions `(Thm-2-Assume-1)` and `(Thm-2-Assume-2)` fail
  in expanding ($H > 0, \sigma = -1$) and contracting ($H < 0, \sigma = -1$) de Sitter spacetimes.

## Source correspondence

* `arXiv:2505.18633v1`, Section 1 (Corollary 1.3, Remark 1.4, Remark 1.5)
  and Section 3 (proof of Corollary 1.3 and Remark 3.2).

## Formalization Notes

* Remark 1.4 (`arXiv:2505.18633v1`, Section 1, line 524 of `.tex`) states "$p_0 = 1$ if
  $\sigma = -1 + 2/n$"; the proof in Section 3 (line 1314, equation `(B4)`) correctly uses
  $2 + n(1 + \sigma) = 0$, i.e., $\sigma = -1 - 2/n$. Both the counterexample at
  $\sigma = -1 + 2/n$ and the repaired identity at $\sigma = -1 - 2/n$ are formalized below.
* Remark 3.2 (`arXiv:2505.18633v1`, Section 3, lines 1391–1396) prints an equality for
  $\mathrm{II}'_R$ in expanding de Sitter spacetime omitting $\omega_n$ and using $a^n$ in place
  of $a^{n/2}$; `deSitter_expanding_obstruction` proves the exact two-sided estimate and the same
  blow-up limit $\lim_{R \to \infty} R^{-2} (\mathrm{II}'_R)^{1/p'} = +\infty$.
-/

public section

namespace Papers.arxiv_2505_18633

open Filter MeasureTheory Set
open scoped Laplacian Topology

/-! ### Private helpers for Corollary 1.3 and Remark 3.2 -/

private lemma isWeakGlobalNLKGSolution_congr_Msq {n : ℕ} {c lam p : ℝ} {a : ℝ → ℝ}
    {Msq₁ Msq₂ : ℝ → ℂ} {u : ℝ → Space n → ℂ} {u₀ u₁ : Space n → ℂ}
    (hM : ∀ t > 0, Msq₁ t = Msq₂ t)
    (hsol : IsWeakGlobalNLKGSolution c lam p a Msq₁ u u₀ u₁) :
    IsWeakGlobalNLKGSolution c lam p a Msq₂ u u₀ u₁ := by
  refine ⟨hsol.1, hsol.2.1, fun ψ hψ_c hψ_comp ↦ ?_⟩
  have h := hsol.2.2 ψ hψ_c hψ_comp
  have hcongr :
      (∫ t in Ioi (0 : ℝ), ∫ x : Space n,
        u t x * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s x)) t : ℝ) : ℂ) -
          (((a t)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ t) x : ℂ) + Msq₁ t * (ψ t x : ℂ))) =
      ∫ t in Ioi (0 : ℝ), ∫ x : Space n,
        u t x * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s x)) t : ℝ) : ℂ) -
          (((a t)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ t) x : ℂ) + Msq₂ t * (ψ t x : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hM t ht]
  rwa [hcongr] at h

private lemma curvedMassSq_flrwScale_imag_eq {n : ℕ} {c a₀ σ H m₀ t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (hc : c ≠ 0) (hσH : 0 ≤ (1 + σ) * H) (ht : 0 ≤ t) :
    curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H) t =
      (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H t : ℂ) := by
  rw [curvedMassSq_imag_sq,
    curvedMassSqReal_flrwScale hn hc ha₀ (flrwBase_pos_of_nonneg hn hσH ht)]

private lemma full_annulus_volumeReal {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < R} =
      unitBallVol n * (1 - (1 / 2 : ℝ) ^ n) * R ^ n := by
  have hlt : R / 2 < R := by linarith
  have hset : {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < R} =
      Metric.ball (0 : Space n) R \ Metric.closedBall (0 : Space n) (R / 2) := by
    ext x
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
    exact ⟨fun hx ↦ ⟨hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1⟩⟩
  have hsub : Metric.closedBall (0 : Space n) (R / 2) ⊆ Metric.ball (0 : Space n) R :=
    Metric.closedBall_subset_ball hlt
  have hvol_ball : ∀ ρ : ℝ, 0 < ρ → volume.real (Metric.ball (0 : Space n) ρ) =
      unitBallVol n * ρ ^ n := fun ρ hρ ↦ by
    rw [unitBallVol_def, measureReal_def, measureReal_def,
      Measure.addHaar_ball_of_pos volume (0 : Space n) hρ, ENNReal.toReal_mul,
      finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hρ.le n), mul_comm]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnt : Nontrivial (Space n) :=
    ⟨⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ by
      have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hn_pos⟩; simp at this⟩⟩
  have hvol_cball : volume.real (Metric.closedBall (0 : Space n) (R / 2)) =
      unitBallVol n * (R / 2) ^ n := by
    rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
      hvol_ball (R / 2) (by linarith)]
  have hfin : volume (Metric.closedBall (0 : Space n) (R / 2)) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [hset, measureReal_def, measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet hfin,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
    ← measureReal_def, ← measureReal_def,
    hvol_ball R hR, hvol_cball, show R / 2 = (1 / 2 : ℝ) * R by ring, mul_pow]
  ring

private lemma tendsto_rpow_blowup_of_eventually_ge {F : ℝ → ℝ} (C : ℝ) {α q : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hα : 0 < -2 + α * q)
    (hF : ∀ᶠ R in Filter.atTop, C * R ^ α ≤ F R) :
    Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * F R ^ q) Filter.atTop Filter.atTop := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ C ^ q * R ^ (-2 + α * q)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).const_mul_atTop (Real.rpow_pos_of_pos hC _)
  refine tendsto_atTop_mono' Filter.atTop ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hF] with R hR hFC
  have h1 : (C * R ^ α) ^ q ≤ F R ^ q := Real.rpow_le_rpow (by positivity) hFC hq.le
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le] at h1
  calc C ^ q * R ^ (-2 + α * q)
      = C ^ q * (R ^ (-2 : ℝ) * R ^ (α * q)) := by rw [← Real.rpow_add hR]
    _ = R ^ (-2 : ℝ) * (C ^ q * R ^ (α * q)) := by ring
    _ ≤ R ^ (-2 : ℝ) * F R ^ q := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR.le _)

private lemma tendsto_rpow_exp_blowup {C κ q : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hq : 0 < q) :
    Filter.Tendsto (fun R : ℝ ↦ R ^ (-2 : ℝ) * (C * Real.exp (κ * R)) ^ q)
      Filter.atTop Filter.atTop := by
  have hev : (fun R : ℝ ↦ R ^ (-2 : ℝ) * (C * Real.exp (κ * R)) ^ q) =ᶠ[Filter.atTop]
      fun R : ℝ ↦ C ^ q * (Real.exp (κ * q * R) / R ^ (2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.mul_rpow hC.le (Real.exp_nonneg _), ← Real.exp_mul, mul_right_comm κ R q,
      show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hR.le, div_eq_mul_inv]
    ring
  rw [tendsto_congr' hev]
  have hlim : Filter.Tendsto (fun R : ℝ ↦ Real.exp (κ * q * R) / R ^ (2 : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_exp_mul_div_rpow_atTop 2 (κ * q) (by positivity)
  exact hlim.const_mul_atTop (Real.rpow_pos_of_pos hC _)

private lemma cor3_nonexistence_of_flrwAsymptoticConditions {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ a₀ σ H m₀ N : ℝ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₀ : 0 < a₀) (hN : 0 ≤ N)
    (hσH : 0 ≤ (1 + σ) * H)
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hasymp : FlrwAsymptoticConditions n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H))
    (hS_lt : initialDataThreshold n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁) :
    ¬ ∃ u : ℝ → Space n → ℂ,
      IsWeakGlobalNLKGSolution c lam p (flrwScale n a₀ σ H)
        (curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H)) u u₀ u₁ ∧
      HasFinitePropagationSpeed c (flrwScale n a₀ σ H) r₀ u ∧
      Integrable
        (fun q : ℝ × Space n ↦
          curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H) q.1 * u q.1 q.2)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  rintro ⟨u, hsol, hfps, hMu_int⟩
  have ha_cont : ContinuousOn (flrwScale n a₀ σ H) (Ici 0) :=
    (flrwScale_contDiff hn hσH).continuousOn
  have hM_cont : ContinuousOn (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) (Ici 0) := by
    rw [show flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H = fun t ↦
        -(m₀ ^ 2) + σ * ((n : ℝ) * H / (2 * c)) ^ 2 *
          (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (-2 : ℤ) from
      funext (flrwCurvedMassSq_def n c (-(m₀ ^ 2)) σ H)]
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    refine ContinuousOn.zpow₀ ?_ (-2) fun t ht ↦ Or.inl ?_
    · fun_prop
    · exact (flrwBase_pos_of_nonneg hn hσH ht).ne'
  have hsol' : IsWeakGlobalNLKGSolution c lam p (flrwScale n a₀ σ H)
      (fun t ↦ (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H t : ℂ)) u u₀ u₁ := by
    refine isWeakGlobalNLKGSolution_congr_Msq (fun t ht ↦ ?_) hsol
    exact curvedMassSq_flrwScale_imag_eq hn ha₀ hc.ne' hσH ht.le
  refine nonexistence_global_weak_nlkg_solution hn hc hlam hp hr₀ hθ0 hθ1 hN
    ha_cont (fun t ht ↦ flrwScale_pos hn ha₀ hσH ht)
    hM_cont hu₀ hu₁ hsupp₁ hasymp hS_lt hw₁ ⟨u, hsol', hfps, ?_⟩
  refine hMu_int.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
  rw [curvedMassSq_flrwScale_imag_eq hn ha₀ hc.ne' hσH hq.1.le]

/-! ### Corollary 1.3: Nonexistence of global weak solutions in FLRW spacetimes -/

/-- **Corollary 1.3 (1)**: Nonexistence of global weak solutions in Minkowski
spacetime ($H = 0$, $\sigma \in \mathbb{R}$, $m = i m_0$, $N = |m_0|$, and $1 < p < \infty$ for
$n = 1$ or $1 < p < 1 + 2/(n-1)$ for $n \ge 2$). -/
theorem cor3_nonexistence_case1 {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ a₀ σ H m₀ N : ℝ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₀ : 0 < a₀)
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hH : H = 0) (hN : N = |m₀|)
    (hp_sub : n = 1 ∨ (2 ≤ n ∧ p < 1 + 2 / ((n : ℝ) - 1)))
    (hS_lt : initialDataThreshold n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁) :
    ¬ ∃ u : ℝ → Space n → ℂ,
      IsWeakGlobalNLKGSolution c lam p (flrwScale n a₀ σ H)
        (curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H)) u u₀ u₁ ∧
      HasFinitePropagationSpeed c (flrwScale n a₀ σ H) r₀ u ∧
      Integrable
        (fun q : ℝ × Space n ↦
          curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H) q.1 * u q.1 q.2)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  have hσH : 0 ≤ (1 + σ) * H := by simp [hH]
  have hp_sub' : n = 1 ∨ p < 1 + 2 / ((n : ℝ) - 1) := hp_sub.imp id fun h ↦ h.2
  exact cor3_nonexistence_of_flrwAsymptoticConditions hn hc hlam hp hr₀ hθ0 hθ1 ha₀
    (by rw [hN]; exact abs_nonneg m₀) hσH hu₀ hu₁ hsupp₁
    (flrw_case1_satisfies hn hlam hp hc hr₀ hθ1 ha₀ hH hN hp_sub').1 hS_lt hw₁

/-- **Corollary 1.3 (2)**: Nonexistence of global weak solutions in the expanding
FLRW regime $H > 0$, $-1 < \sigma < \infty$, $m = i m_0$, with $N$ and $p$ satisfying
`(1.21)`. -/
theorem cor3_nonexistence_case2 {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ a₀ σ H m₀ N : ℝ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₀ : 0 < a₀)
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hH : 0 < H) (hσ : -1 < σ)
    (hN : (0 < σ ∧ Real.sqrt σ * (n : ℝ) * H / (2 * c) ≤ |m₀| ∧ N = |m₀|) ∨
          (σ = 0 ∧ N = |m₀|) ∨
          (-1 < σ ∧ σ < 0 ∧ N = Real.sqrt (m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2)))
    (hp_upper :
      (n = 1 ∧ 0 ≤ σ) ∨
      (n = 2 ∧ σ = -1 + 2 / (n : ℝ)) ∨
      (2 ≤ n ∧ -1 + 2 / (n : ℝ) < σ ∧
        p < (((n : ℝ) + 1) * (1 + σ) - 1) / (((n : ℝ) - 1) * (1 + σ) - 1)) ∨
      (3 ≤ n ∧ σ = -1 + 2 / (n : ℝ) ∧ p < ((n : ℝ) + 2) / ((n : ℝ) - 2)) ∨
      (n = 1 ∧ -1 < σ ∧ σ < 0 ∧ p < -(2 + σ) / σ) ∨
      (2 ≤ n ∧ -1 < σ ∧ σ < -1 + 2 / (n : ℝ) ∧ p < -(2 + σ) / σ))
    (hS_lt : initialDataThreshold n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁) :
    ¬ ∃ u : ℝ → Space n → ℂ,
      IsWeakGlobalNLKGSolution c lam p (flrwScale n a₀ σ H)
        (curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H)) u u₀ u₁ ∧
      HasFinitePropagationSpeed c (flrwScale n a₀ σ H) r₀ u ∧
      Integrable
        (fun q : ℝ × Space n ↦
          curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H) q.1 * u q.1 q.2)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  have hσH : 0 ≤ (1 + σ) * H := mul_nonneg (by linarith) hH.le
  have hN_nn : 0 ≤ N := by
    rcases hN with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact abs_nonneg _
    · exact abs_nonneg _
    · exact Real.sqrt_nonneg _
  exact cor3_nonexistence_of_flrwAsymptoticConditions hn hc hlam hp hr₀ hθ0 hθ1 ha₀
    hN_nn hσH hu₀ hu₁ hsupp₁
    (flrw_case2_satisfies hn hlam hp hc hr₀ hθ1 ha₀ hH hσ hN hp_upper) hS_lt hw₁

/-- **Corollary 1.3 (3)**: Nonexistence of global weak solutions in the
contracting FLRW regime $H < 0$, $\sigma < -1 - 2/n$, $m = i m_0$,
$N = \sqrt{-m^2 - \sigma (nH/2c)^2}$, and $1 < p < p_0$. -/
theorem cor3_nonexistence_case3 {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ a₀ σ H m₀ N : ℝ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₀ : 0 < a₀)
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hH : H < 0) (hσ : σ < -1 - 2 / (n : ℝ))
    (hN : N = Real.sqrt (m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2))
    (hp_lt : p < cor3CriticalExp n σ)
    (hS_lt : initialDataThreshold n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁) :
    ¬ ∃ u : ℝ → Space n → ℂ,
      IsWeakGlobalNLKGSolution c lam p (flrwScale n a₀ σ H)
        (curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H)) u u₀ u₁ ∧
      HasFinitePropagationSpeed c (flrwScale n a₀ σ H) r₀ u ∧
      Integrable
        (fun q : ℝ × Space n ↦
          curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H) q.1 * u q.1 q.2)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  have hσH : 0 ≤ (1 + σ) * H := mul_nonneg_of_nonpos_of_nonpos (by linarith) hH.le
  exact cor3_nonexistence_of_flrwAsymptoticConditions hn hc hlam hp hr₀ hθ0 hθ1 ha₀
    (by rw [hN]; exact Real.sqrt_nonneg _) hσH hu₀ hu₁ hsupp₁
    (flrw_case3_satisfies hn hlam hp hc hr₀ hθ1 ha₀ hH hσ hN hp_lt) hS_lt hw₁

/-- **Corollary 1.3**: Combined nonexistence theorem for global weak solutions
of `(1.4)` under the FLRW scale factor `(1.16)` and curved mass `(1.3)` across
regimes (1), (2), and (3). -/
theorem cor3_nonexistence_flrw {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ a₀ σ H m₀ N : ℝ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha₀ : 0 < a₀)
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hS_lt : initialDataThreshold n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁)
    (hregime :
      (H = 0 ∧ N = |m₀| ∧ (n = 1 ∨ (2 ≤ n ∧ p < 1 + 2 / ((n : ℝ) - 1)))) ∨
      (0 < H ∧ -1 < σ ∧
        ((0 < σ ∧ Real.sqrt σ * (n : ℝ) * H / (2 * c) ≤ |m₀| ∧ N = |m₀|) ∨
          (σ = 0 ∧ N = |m₀|) ∨
          (-1 < σ ∧ σ < 0 ∧ N = Real.sqrt (m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2))) ∧
        ((n = 1 ∧ 0 ≤ σ) ∨
          (n = 2 ∧ σ = -1 + 2 / (n : ℝ)) ∨
          (2 ≤ n ∧ -1 + 2 / (n : ℝ) < σ ∧
            p < (((n : ℝ) + 1) * (1 + σ) - 1) / (((n : ℝ) - 1) * (1 + σ) - 1)) ∨
          (3 ≤ n ∧ σ = -1 + 2 / (n : ℝ) ∧ p < ((n : ℝ) + 2) / ((n : ℝ) - 2)) ∨
          (n = 1 ∧ -1 < σ ∧ σ < 0 ∧ p < -(2 + σ) / σ) ∨
          (2 ≤ n ∧ -1 < σ ∧ σ < -1 + 2 / (n : ℝ) ∧ p < -(2 + σ) / σ))) ∨
      (H < 0 ∧ σ < -1 - 2 / (n : ℝ) ∧
        N = Real.sqrt (m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2) ∧
        p < cor3CriticalExp n σ)) :
    ¬ ∃ u : ℝ → Space n → ℂ,
      IsWeakGlobalNLKGSolution c lam p (flrwScale n a₀ σ H)
        (curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H)) u u₀ u₁ ∧
      HasFinitePropagationSpeed c (flrwScale n a₀ σ H) r₀ u ∧
      Integrable
        (fun q : ℝ × Space n ↦
          curvedMassSq c ((m₀ : ℂ) * Complex.I) n (flrwScale n a₀ σ H) q.1 * u q.1 q.2)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  rcases hregime with ⟨hH, hN, hp_sub⟩ | ⟨hH, hσ, hN, hp_upper⟩ | ⟨hH, hσ, hN, hp_lt⟩
  · exact cor3_nonexistence_case1 hn hc hlam hp hr₀ hθ0 hθ1 ha₀ hu₀ hu₁ hsupp₁
      hH hN hp_sub hS_lt hw₁
  · exact cor3_nonexistence_case2 hn hc hlam hp hr₀ hθ0 hθ1 ha₀ hu₀ hu₁ hsupp₁
      hH hσ hN hp_upper hS_lt hw₁
  · exact cor3_nonexistence_case3 hn hc hlam hp hr₀ hθ0 hθ1 ha₀ hu₀ hu₁ hsupp₁
      hH hσ hN hp_lt hS_lt hw₁

/-- Intended-domain non-vacuity witness for Corollary 1.3 (`cor3_nonexistence_flrw`): in 1D
Minkowski spacetime ($n = 1, c = 1, a_0 = 1, H = 0, \sigma = 0, m_0 = 0, \lambda = 1, p = 2,
\theta = 1/2, r_0 = 1$) with smooth compactly supported positive initial displacement
$u_0(x) = \phi(x)$ and zero initial velocity $u_1 = 0$, every hypothesis of Corollary 1.3 holds
jointly and no global weak solution exists. -/
theorem cor3_minkowski_nonvacuous :
    let u₀ : Space 1 → ℂ := fun x ↦ (spaceCutoff x : ℂ)
    let u₁ : Space 1 → ℂ := fun _ ↦ 0
    Integrable u₀ volume ∧
    Integrable u₁ volume ∧
    (∀ x : Space 1, (1 : ℝ) < ‖x‖ → u₁ x = 0) ∧
    initialDataThreshold 1 1 2 1 1 (1 / 2) 0 (flrwScale 1 1 0 0)
      (flrwCurvedMassSq 1 1 (-(0 ^ 2)) 0 0) < weakInitialMass0 u₀ ∧
    1 * 0 * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁ ∧
    ¬ ∃ u : ℝ → Space 1 → ℂ,
      IsWeakGlobalNLKGSolution 1 1 2 (flrwScale 1 1 0 0)
        (curvedMassSq 1 ((0 : ℂ) * Complex.I) 1 (flrwScale 1 1 0 0)) u u₀ u₁ ∧
      HasFinitePropagationSpeed 1 (flrwScale 1 1 0 0) 1 u ∧
      Integrable
        (fun q : ℝ × Space 1 ↦
          curvedMassSq 1 ((0 : ℂ) * Complex.I) 1 (flrwScale 1 1 0 0) q.1 * u q.1 q.2)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  intro u₀ u₁
  have hφ_cont : Continuous (spaceCutoff : Space 1 → ℝ) :=
    (contDiff_spaceCutoff 1).continuous
  have hφ_comp : HasCompactSupport (spaceCutoff : Space 1 → ℝ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 1) 1) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hx (spaceCutoff_eq_zero_of_norm_ge hgt.le)
  have hu₀_int : Integrable u₀ volume :=
    (Complex.continuous_ofReal.comp hφ_cont).integrable_of_hasCompactSupport
      (hφ_comp.comp_left Complex.ofReal_zero)
  have hu₁_int : Integrable u₁ volume := integrable_zero _ _ _
  have hsupp₁ : ∀ x : Space 1, (1 : ℝ) < ‖x‖ → u₁ x = 0 := fun _ _ ↦ rfl
  have hS0 : initialDataThreshold 1 1 2 1 1 (1 / 2) 0 (flrwScale 1 1 0 0)
      (flrwCurvedMassSq 1 1 (-(0 ^ 2)) 0 0) = 0 :=
    (flrw_case1_satisfies le_rfl zero_lt_one one_lt_two zero_lt_one zero_lt_one (by norm_num)
      zero_lt_one rfl (by simp) (Or.inl rfl)).2
  have hw₀_pos : 0 < weakInitialMass0 u₀ := by
    rw [weakInitialMass0_def]
    have hre : (∫ x : Space 1, u₀ x).re = ∫ x : Space 1, spaceCutoff x := by
      change (∫ x : Space 1, Complex.ofRealCLM (spaceCutoff x)).re = _
      rw [Complex.ofRealCLM.integral_comp_comm
        (hφ_cont.integrable_of_hasCompactSupport hφ_comp)]
      simp
    rw [hre]
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ spaceCutoff_nonneg x)
      (hφ_cont.integrable_of_hasCompactSupport hφ_comp)).mpr ?_
    have hsub : Metric.ball (0 : Space 1) (1 / 2) ⊆
        Function.support (spaceCutoff : Space 1 → ℝ) := by
      intro x hx
      rw [Function.mem_support, spaceCutoff_eq_one_of_norm_le]
      · exact one_ne_zero
      · have := Metric.mem_ball.mp hx; rw [dist_zero_right] at this; exact this.le
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num)))
      (measure_mono hsub)
  have hS_lt : initialDataThreshold 1 1 2 1 1 (1 / 2) 0 (flrwScale 1 1 0 0)
      (flrwCurvedMassSq 1 1 (-(0 ^ 2)) 0 0) < weakInitialMass0 u₀ := by
    rw [hS0]; exact hw₀_pos
  have hw₁ : 1 * 0 * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁ := by
    rw [weakInitialMass1_def]; simp [u₁]
  refine ⟨hu₀_int, hu₁_int, hsupp₁, hS_lt, hw₁, ?_⟩
  exact cor3_nonexistence_flrw le_rfl zero_lt_one zero_lt_one one_lt_two zero_lt_one
    (by norm_num) (by norm_num) zero_lt_one hu₀_int hu₁_int hsupp₁ hS_lt hw₁
    (Or.inl ⟨rfl, by simp, Or.inl rfl⟩)

/-! ### Remark 1.4: Properties and asymptotic limits of `p₀` (plus erratum check) -/

/-- **Remark 1.4**: In the contracting regime $\sigma < -1 - 2/n$, the critical exponent
$p_0 = \frac{n\{(n+1)(\sigma+1)+1\}}{n(n-1)(\sigma+1)+n-4}$ satisfies:
1. $1 < p_0 < \frac{n+1}{n-1}$ for all $n \ge 2$, and $1 < p_0$ for $n = 1$;
2. $\lim_{\sigma \to -\infty} p_0(\sigma) = \frac{n+1}{n-1}$ for $n \ge 2$;
3. $\lim_{\sigma \to -\infty} p_0(\sigma) = +\infty$ for $n = 1$. -/
theorem cor3CriticalExp_bounds_and_limits :
    (∀ {n : ℕ} {σ : ℝ}, 2 ≤ n → σ < -1 - 2 / (n : ℝ) →
      1 < cor3CriticalExp n σ ∧ cor3CriticalExp n σ < ((n : ℝ) + 1) / ((n : ℝ) - 1)) ∧
    (∀ {σ : ℝ}, σ < -3 → 1 < cor3CriticalExp 1 σ) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      Filter.Tendsto (cor3CriticalExp n) Filter.atBot
        (nhds (((n : ℝ) + 1) / ((n : ℝ) - 1)))) ∧
    Filter.Tendsto (cor3CriticalExp 1) Filter.atBot Filter.atTop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n σ hn hσ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn2_ge : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h1σ_lt : (n : ℝ) * (1 + σ) < -2 := by
      have : (n : ℝ) * (1 + σ) < (n : ℝ) * (-(2 / (n : ℝ))) :=
        mul_lt_mul_of_pos_left (by linarith) hn_pos
      have : (n : ℝ) * (-(2 / (n : ℝ))) = -2 := by field_simp [hn_pos.ne']
      linarith
    have hD_neg : (n : ℝ) * ((n : ℝ) - 1) * (σ + 1) + (n : ℝ) - 4 < 0 := by nlinarith
    have hN_neg : (n : ℝ) * (((n : ℝ) + 1) * (σ + 1) + 1) < 0 := by nlinarith
    rw [cor3CriticalExp_def]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div_of_neg hD_neg]; nlinarith
    · rw [div_lt_iff_of_neg hD_neg, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
      nlinarith
  · intro σ hσ
    rw [cor3CriticalExp_def]
    simp only [Nat.cast_one]
    have hD_neg : (1 : ℝ) * ((1 : ℝ) - 1) * (σ + 1) + (1 : ℝ) - 4 < 0 := by norm_num
    rw [one_lt_div_of_neg hD_neg]; norm_num; linarith
  · intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn2_ge : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have hev : cor3CriticalExp n =ᶠ[Filter.atBot] fun σ : ℝ ↦
        (((n : ℝ) + 1) / ((n : ℝ) - 1) + ((n : ℝ) + 2) * σ⁻¹ / ((n : ℝ) - 1)) /
          (1 + ((n : ℝ) ^ 2 - 4) * σ⁻¹ / ((n : ℝ) * ((n : ℝ) - 1))) := by
      filter_upwards [eventually_lt_atBot (-2 : ℝ)] with σ hσ
      have hσ_ne : σ ≠ 0 := by linarith
      have hD_ne : (n : ℝ) * ((n : ℝ) - 1) * (σ + 1) + (n : ℝ) - 4 ≠ 0 := by
        have : (n : ℝ) * ((n : ℝ) - 1) * (σ + 1) ≤ (n : ℝ) * ((n : ℝ) - 1) * (-1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
        nlinarith
      have hden_ne : 1 + ((n : ℝ) ^ 2 - 4) * σ⁻¹ / ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := by
        intro h
        have h1 : (n : ℝ) * ((n : ℝ) - 1) * σ + ((n : ℝ) ^ 2 - 4) = 0 := by
          have hmul := congrArg (fun z ↦ z * ((n : ℝ) * ((n : ℝ) - 1) * σ)) h
          field_simp [hn_pos.ne', hn1_ne, hσ_ne] at hmul; linarith
        have : (n : ℝ) * ((n : ℝ) - 1) * σ ≤ (n : ℝ) * ((n : ℝ) - 1) * (-2) :=
          mul_le_mul_of_nonneg_left hσ.le (by nlinarith)
        nlinarith
      rw [cor3CriticalExp_def]
      have hrhs :
          (((n : ℝ) + 1) / ((n : ℝ) - 1) + ((n : ℝ) + 2) * σ⁻¹ / ((n : ℝ) - 1)) /
            (1 + ((n : ℝ) ^ 2 - 4) * σ⁻¹ / ((n : ℝ) * ((n : ℝ) - 1))) =
          ((n : ℝ) * (((n : ℝ) + 1) * σ + ((n : ℝ) + 2))) /
            ((n : ℝ) * ((n : ℝ) - 1) * σ + ((n : ℝ) ^ 2 - 4)) := by
        have h1 : (n : ℝ) * ((n : ℝ) - 1) * σ + ((n : ℝ) ^ 2 - 4) ≠ 0 := by
          have : (n : ℝ) * ((n : ℝ) - 1) * σ ≤ (n : ℝ) * ((n : ℝ) - 1) * (-2) :=
            mul_le_mul_of_nonneg_left hσ.le (by nlinarith)
          nlinarith
        field_simp [hn_pos.ne', hn1_ne, hσ_ne, h1]
      rw [hrhs, div_eq_div_iff hD_ne (by
        have : (n : ℝ) * ((n : ℝ) - 1) * σ ≤ (n : ℝ) * ((n : ℝ) - 1) * (-2) :=
          mul_le_mul_of_nonneg_left hσ.le (by nlinarith)
        nlinarith)]
      ring
    rw [tendsto_congr' hev]
    have hnum : Filter.Tendsto
        (fun σ : ℝ ↦ ((n : ℝ) + 1) / ((n : ℝ) - 1) + ((n : ℝ) + 2) * σ⁻¹ / ((n : ℝ) - 1))
        Filter.atBot (nhds (((n : ℝ) + 1) / ((n : ℝ) - 1))) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atBot_zero.const_mul ((n : ℝ) + 2)).div_const ((n : ℝ) - 1))
    have hden : Filter.Tendsto
        (fun σ : ℝ ↦ 1 + ((n : ℝ) ^ 2 - 4) * σ⁻¹ / ((n : ℝ) * ((n : ℝ) - 1)))
        Filter.atBot (nhds 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atBot_zero.const_mul ((n : ℝ) ^ 2 - 4)).div_const ((n : ℝ) * ((n : ℝ) - 1)))
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  · have heq : cor3CriticalExp 1 = fun σ : ℝ ↦ (2 / 3 : ℝ) * (-σ) - 1 := by
      ext σ; rw [cor3CriticalExp_def]; norm_num; ring
    rw [heq]
    exact ((tendsto_neg_atBot_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)).atTop_add
      tendsto_const_nhds)

/-- **Remark 1.4 (repaired boundary identity)**: At the subcritical threshold
$\sigma = -1 - 2/n$ (equation `(B4)`, $2 + n(1 + \sigma) = 0$), the critical exponent satisfies
$p_0 = 1$ for every spatial dimension $n \ge 1$. -/
theorem cor3CriticalExp_at_subcrit_boundary {n : ℕ} (hn : 1 ≤ n) :
    cor3CriticalExp n (-1 - 2 / (n : ℝ)) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden : -2 - (n : ℝ) ≠ 0 := by linarith
  rw [cor3CriticalExp_def]
  field_simp [hn_pos.ne', hden]
  rw [div_eq_one_iff_eq (by linarith)]
  ring

/-- **Source erratum counterexample (`arXiv:2505.18633v1`, Section 1, Remark 1.4, line 524)**:
Remark 1.4 states "$p_0 = 1$ if $\sigma = -1 + 2/n$" instead of $\sigma = -1 - 2/n$
(equation `(B4)`, line 1314). For $n = 3$ and $\sigma = -1 + 2/3 = -1/3$, $p_0 = 11/3 \ne 1$. -/
theorem cor3CriticalExp_erratum_counterexample :
    cor3CriticalExp 3 (-1 + 2 / (3 : ℝ)) = 11 / 3 ∧
      cor3CriticalExp 3 (-1 + 2 / (3 : ℝ)) ≠ 1 := by
  rw [cor3CriticalExp_def]
  norm_num

/-! ### Remark 1.5: Comparison of initial-data thresholds with Nakamura–Yoshizumi (JMP 2025) -/

/-- **Remark 1.5**: The initial-velocity and initial-mass assumptions of
Corollary 1.3 (`w₁ ≥ c N w₀` and `w₀ > S`) are weaker than (implied by) the conditions
`(1.23)` and `(1.24)` in Nakamura–Yoshizumi (*J. Math. Phys.* 66, 2025,
Corollary 1.2). -/
theorem cor3_threshold_weaker_than_jmp2025 {n : ℕ} {lam p c r₀ θ a₀ N w₀ w₁ : ℝ}
    {a MsqReal : ℝ → ℝ}
    (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀) (hθ : θ < 1)
    (ha₀ : 0 < a₀)
    (ha_pos : ∀ t > 0, 0 < a t)
    (hr_pos : ∀ t > 0, 0 < charRadius c a r₀ t)
    (hM_nonneg : ∀ t > 0, 0 ≤ N ^ 2 + MsqReal t)
    (hS_jmp_bdd : BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦
      unitBallVol n / Real.exp (c * N * t.1) *
        max ((a₀ * r₀ ^ 2) ^ ((n : ℝ) / 2)) ((a t.1 * charRadius c a r₀ t.1 ^ 2) ^ ((n : ℝ) / 2)) *
        ((N ^ 2 + MsqReal t.1) / ((1 - θ) * lam)) ^ (1 / (p - 1))))
    (hw₁_jmp : max (c * N * w₀)
      (Real.sqrt (2 * lam * c ^ 2 * θ / (p + 1)) *
        (w₀ ^ ((p + 1) / 2) / (unitBallVol n ^ (2 / (n : ℝ)) * a₀ * r₀ ^ 2) ^
          ((n : ℝ) * (p - 1) / 4))) ≤ w₁)
    (hw₀_jmp : sSup (Set.range fun t : Ioi (0 : ℝ) ↦
      unitBallVol n / Real.exp (c * N * t.1) *
        max ((a₀ * r₀ ^ 2) ^ ((n : ℝ) / 2)) ((a t.1 * charRadius c a r₀ t.1 ^ 2) ^ ((n : ℝ) / 2)) *
        ((N ^ 2 + MsqReal t.1) / ((1 - θ) * lam)) ^ (1 / (p - 1))) < w₀) :
    c * N * w₀ ≤ w₁ ∧
      initialDataThreshold n lam p c r₀ θ N a MsqReal < w₀ := by
  refine ⟨le_trans (le_max_left _ _) hw₁_jmp, ?_⟩
  refine lt_of_le_of_lt ?_ hw₀_jmp
  rw [initialDataThreshold_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have hω : 0 < unitBallVol n := unitBallVol_pos n
  have har : 0 < a t * charRadius c a r₀ t ^ 2 :=
    mul_pos (ha_pos t ht) (sq_pos_of_pos (hr_pos t ht))
  have ha₀r₀ : 0 ≤ (a₀ * r₀ ^ 2) ^ ((n : ℝ) / 2) := by positivity
  have hp1 : 0 < p - 1 := by linarith
  have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ
  have h_id :
      Real.exp (-c * N * t) *
        ((N ^ 2 + MsqReal t) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t)) ^ (1 / (p - 1)) =
      unitBallVol n / Real.exp (c * N * t) *
        (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) / 2) *
        ((N ^ 2 + MsqReal t) / ((1 - θ) * lam)) ^ (1 / (p - 1)) := by
    rw [nlkgCoeffB_def]
    have hquot :
        (N ^ 2 + MsqReal t) /
          ((1 - θ) * (lam / (unitBallVol n ^ (p - 1) *
            (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) * (p - 1) / 2)))) =
        unitBallVol n ^ (p - 1) *
          (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) * (p - 1) / 2) *
          ((N ^ 2 + MsqReal t) / ((1 - θ) * lam)) := by
      field_simp [hθ1.ne', hlam.ne', hω.ne', har.ne']
    rw [hquot, Real.mul_rpow (by positivity) (div_nonneg (hM_nonneg t ht) (by positivity)),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hω.le, ← Real.rpow_mul har.le]
    have he1 : (p - 1) * (1 / (p - 1)) = 1 := mul_one_div_cancel hp1.ne'
    have he2 : (n : ℝ) * (p - 1) / 2 * (1 / (p - 1)) = (n : ℝ) / 2 := by
      field_simp [hp1.ne']
    rw [he1, Real.rpow_one, he2, show -c * N * t = -(c * N * t) by ring, Real.exp_neg,
      div_eq_mul_inv]
    ring
  have hpoint :
      Real.exp (-c * N * t) *
        ((N ^ 2 + MsqReal t) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t)) ^ (1 / (p - 1)) ≤
      unitBallVol n / Real.exp (c * N * t) *
        max ((a₀ * r₀ ^ 2) ^ ((n : ℝ) / 2)) ((a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) / 2)) *
        ((N ^ 2 + MsqReal t) / ((1 - θ) * lam)) ^ (1 / (p - 1)) := by
    rw [h_id]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      (Real.rpow_nonneg (div_nonneg (hM_nonneg t ht) (by positivity)) _)
  exact hpoint.trans (le_csSup hS_jmp_bdd ⟨⟨t, ht⟩, rfl⟩)

/-! ### Remark 3.2: Obstruction in expanding and contracting de Sitter spacetimes -/

/-- **Remark 3.2 (curved mass and threshold in de Sitter spacetime)**: For
$H \ne 0$ and $\sigma = -1$, $M^2 = m^2 - (nH/2c)^2 \le 0$ holds if and only if $m \in \mathbb{R}$
with $|m| \le n|H|/(2c)$ or $m \in i\mathbb{R}$, and with $N = \sqrt{(nH/2c)^2 - m^2}$ we have
$N^2 + M^2 = 0$ and $S = 0$. -/
theorem deSitter_curvedMass_characterization {n : ℕ} {lam p c r₀ θ a₀ H m₀ : ℝ}
    (hn : 1 ≤ n) (hp : 1 < p) (hc : 0 < c) (hH : H ≠ 0) :
    let Msq_re := flrwCurvedMassSq n c (m₀ ^ 2) (-1) H
    let Msq_im := flrwCurvedMassSq n c (-(m₀ ^ 2)) (-1) H
    ((∀ t, Msq_re t ≤ 0) ↔ |m₀| ≤ (n : ℝ) * |H| / (2 * c)) ∧
    (∀ t, Msq_im t ≤ 0) ∧
    (|m₀| ≤ (n : ℝ) * |H| / (2 * c) →
      let N := Real.sqrt (((n : ℝ) * H / (2 * c)) ^ 2 - m₀ ^ 2);
      (∀ t, N ^ 2 + Msq_re t = 0) ∧
      initialDataThreshold n lam p c r₀ θ N (flrwScale n a₀ (-1) H) Msq_re = 0) ∧
    (let N := Real.sqrt (((n : ℝ) * H / (2 * c)) ^ 2 + m₀ ^ 2);
      (∀ t, N ^ 2 + Msq_im t = 0) ∧
      initialDataThreshold n lam p c r₀ θ N (flrwScale n a₀ (-1) H) Msq_im = 0) := by
  intro Msq_re Msq_im
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hre_eq : ∀ t, Msq_re t = m₀ ^ 2 - ((n : ℝ) * H / (2 * c)) ^ 2 :=
    (flrwCurvedMassSq_cases hn hc.ne').2.1 ⟨hH, rfl⟩
  have him_eq : ∀ t, Msq_im t = -(m₀ ^ 2) - ((n : ℝ) * H / (2 * c)) ^ 2 :=
    (flrwCurvedMassSq_cases hn hc.ne').2.1 ⟨hH, rfl⟩
  have habs_eq : ((n : ℝ) * |H| / (2 * c)) ^ 2 = ((n : ℝ) * H / (2 * c)) ^ 2 := by
    simp only [div_pow, mul_pow, sq_abs]
  have hS_zero : ∀ {Msq : ℝ → ℝ} {N : ℝ},
      (∀ t, N ^ 2 + Msq t = 0) →
      initialDataThreshold n lam p c r₀ θ N (flrwScale n a₀ (-1) H) Msq = 0 := by
    intro Msq N hNM
    have hp1 : 0 < p - 1 := by linarith
    rw [initialDataThreshold_def]
    have hcongr : (Set.range fun t : Ioi (0 : ℝ) ↦
        Real.exp (-c * N * t.1) *
          ((N ^ 2 + Msq t.1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ (flrwScale n a₀ (-1) H) t.1)) ^
            (1 / (p - 1))) = {0} := by
      ext y; simp only [Set.mem_range, Subtype.exists, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, _, rfl⟩
        rw [hNM t, zero_div, Real.zero_rpow (one_div_pos.mpr hp1).ne', mul_zero]
      · rintro rfl
        refine ⟨1, zero_lt_one, ?_⟩
        rw [hNM 1, zero_div, Real.zero_rpow (one_div_pos.mpr hp1).ne', mul_zero]
    rw [hcongr, csSup_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hle
      have hsq : |m₀| ^ 2 ≤ ((n : ℝ) * |H| / (2 * c)) ^ 2 := by
        rw [sq_abs, habs_eq]; linarith [hre_eq 0, hle 0]
      exact (sq_le_sq₀ (abs_nonneg m₀) (by positivity)).mp hsq
    · intro hle t
      have hsq : |m₀| ^ 2 ≤ ((n : ℝ) * |H| / (2 * c)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg m₀) hle 2
      rw [sq_abs, habs_eq] at hsq
      rw [hre_eq t]; linarith
  · intro t; rw [him_eq t]; nlinarith [sq_nonneg m₀, sq_nonneg ((n : ℝ) * H / (2 * c))]
  · intro hle
    have hsq : |m₀| ^ 2 ≤ ((n : ℝ) * |H| / (2 * c)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg m₀) hle 2
    rw [sq_abs, habs_eq] at hsq
    have hNM : ∀ t, (Real.sqrt (((n : ℝ) * H / (2 * c)) ^ 2 - m₀ ^ 2)) ^ 2 + Msq_re t = 0 := by
      intro t; rw [Real.sq_sqrt (by linarith), hre_eq t]; ring
    exact ⟨hNM, hS_zero hNM⟩
  · have hNM : ∀ t, (Real.sqrt (((n : ℝ) * H / (2 * c)) ^ 2 + m₀ ^ 2)) ^ 2 + Msq_im t = 0 := by
      intro t; rw [Real.sq_sqrt (by positivity), him_eq t]; ring
    exact ⟨hNM, hS_zero hNM⟩

/-- **Remark 3.2 (expanding de Sitter obstruction)**: In expanding de Sitter
spacetime ($H > 0$, $\sigma = -1$), for every $1 < p < \infty$:
1. $\mathrm{III}'_R = 0$ for all $R > 2(r_0 + c/(a_0 H))$, so `(1.13)` holds;
2. for all $R \ge 2(r_0 + c/(a_0 H))$,
   $$\omega_n r_0^n \frac{2 a_0^{n/2} e^{nHR/2}(1 - e^{-nHR/4})}{nH} \le \mathrm{II}'_R \le
     \omega_n \left(r_0 + \frac{c}{a_0 H}\right)^n
     \frac{2 a_0^{n/2} e^{nHR/2}(1 - e^{-nHR/4})}{nH},$$
   and hence $\lim_{R \to \infty} R^{-2} (\mathrm{II}'_R)^{1/p'} = +\infty$, so
   `(1.12)` fails. -/
theorem deSitter_expanding_obstruction {n : ℕ} {c r₀ a₀ H p : ℝ}
    (hn : 1 ≤ n) (hc : 0 < c) (hr₀ : 0 < r₀) (ha₀ : 0 < a₀) (hH : 0 < H) (hp : 1 < p) :
    let a := flrwScale n a₀ (-1) H
    let p' := p / (p - 1)
    let r_inf := r₀ + c / (a₀ * H)
    (∀ R > 2 * r_inf, testDecayTerm2 n c r₀ p' a R = 0) ∧
    (∀ R ≥ 2 * r_inf,
      unitBallVol n * r₀ ^ n *
        (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
          (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H)) ≤
        testDecayTerm1 n c r₀ a R ∧
      testDecayTerm1 n c r₀ a R ≤
        unitBallVol n * r_inf ^ n *
          (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
            (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H))) ∧
    Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / p'))
      Filter.atTop Filter.atTop := by
  intro a p' r_inf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmono_int : ∀ {f : ℝ → ℝ} {x y z : ℝ}, x ≤ y → y ≤ z →
      IntervalIntegrable f volume x z →
      IntervalIntegrable f volume x y ∧ IntervalIntegrable f volume y z := by
    intro f x y z hxy hyz hf
    have hy : y ∈ uIcc x z := mem_uIcc.mpr (Or.inl ⟨hxy, hyz⟩)
    exact ⟨hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hy),
      hf.mono_set (uIcc_subset_uIcc hy right_mem_uIcc)⟩
  have hr_eq : ∀ t, charRadius c a r₀ t = r₀ + c / (a₀ * H) * (1 - Real.exp (-H * t)) :=
    fun t ↦ charRadius_flrwScale_deSitter ha₀ hH.ne' rfl
  have hr_le : ∀ t ≥ 0, charRadius c a r₀ t ≤ r_inf := by
    intro t _
    rw [hr_eq t]; dsimp [r_inf]
    have h1 : 1 - Real.exp (-H * t) ≤ 1 := by linarith [Real.exp_pos (-H * t)]
    have hC : 0 ≤ c / (a₀ * H) := by positivity
    nlinarith
  have hr_ge : ∀ t ≥ 0, r₀ ≤ charRadius c a r₀ t := by
    intro t ht
    rw [hr_eq t]
    have hexp1 : Real.exp (-H * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hC : 0 ≤ c / (a₀ * H) := by positivity
    nlinarith
  have ht2_zero : ∀ R > 2 * r_inf, testDecayTerm2 n c r₀ p' a R = 0 := by
    intro R hR_gt
    have hr_inf_pos : 0 < r_inf := by dsimp [r_inf]; positivity
    have hR0 : 0 < R := by linarith
    rw [testDecayTerm2_def]
    have hcongr : EqOn
        (fun t ↦ volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
          a t ^ ((n : ℝ) / 2 - 2 * p')) (fun _ ↦ 0) (uIcc 0 R) := by
      intro t ht; rw [uIcc_of_le hR0.le] at ht
      have hemp : {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} = ∅ := by
        ext x; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        exact (min_le_right R _).trans ((hr_le t ht.1).trans (by linarith))
      dsimp only
      rw [hemp, measureReal_empty, zero_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hint_exp : ∀ R : ℝ,
      (∫ t in (R / 2)..R, a t ^ ((n : ℝ) / 2)) =
        2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
          (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H) := by
    intro R
    have heq_f : (fun t ↦ a t ^ ((n : ℝ) / 2)) =
        fun t ↦ a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H / 2 * t) := by
      ext t; dsimp [a]; rw [flrwScale_eq_exp, Real.mul_rpow ha₀.le (Real.exp_nonneg _),
        ← Real.exp_mul]; congr 2; ring
    set F : ℝ → ℝ := fun t ↦ 2 * a₀ ^ ((n : ℝ) / 2) / ((n : ℝ) * H) * Real.exp ((n : ℝ) * H / 2 * t)
    have hF_deriv : ∀ t ∈ uIcc (R / 2) R, HasDerivAt F (a t ^ ((n : ℝ) / 2)) t := by
      intro t _; rw [congrFun heq_f t]
      have hd := (((hasDerivAt_id t).const_mul ((n : ℝ) * H / 2)).exp).const_mul
        (2 * a₀ ^ ((n : ℝ) / 2) / ((n : ℝ) * H))
      exact hd.congr_deriv (by dsimp [id]; field_simp [hn_pos.ne', hH.ne'])
    have hint_able : IntervalIntegrable (fun t ↦ a t ^ ((n : ℝ) / 2)) volume (R / 2) R := by
      rw [heq_f]; exact (by fun_prop : Continuous fun t ↦
        a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H / 2 * t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_able]
    dsimp [F]
    have hexp_split : Real.exp ((n : ℝ) * H / 2 * (R / 2)) =
        Real.exp ((n : ℝ) * H * R / 2) * Real.exp (-((n : ℝ) * H * R / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show (n : ℝ) * H / 2 * R = (n : ℝ) * H * R / 2 by ring, hexp_split]
    field_simp [hn_pos.ne', hH.ne']
  have ht1_bounds : ∀ R ≥ 2 * r_inf,
      unitBallVol n * r₀ ^ n *
        (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
          (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H)) ≤
        testDecayTerm1 n c r₀ a R ∧
      testDecayTerm1 n c r₀ a R ≤
        unitBallVol n * r_inf ^ n *
          (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
            (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H)) := by
    intro R hR_ge
    have hr_inf_pos : 0 < r_inf := by dsimp [r_inf]; positivity
    have hR0 : 0 < R := by linarith
    have hint_a : IntervalIntegrable (fun t ↦ a t ^ ((n : ℝ) / 2)) volume (R / 2) R := by
      have : Continuous fun t ↦ a t ^ ((n : ℝ) / 2) := by
        dsimp [a]; rw [show flrwScale n a₀ (-1) H = fun t ↦ a₀ * Real.exp (H * t) from
          funext (flrwScale_eq_exp n a₀ H)]; dsimp only; fun_prop
      exact this.intervalIntegrable _ _
    have hint_mid : IntervalIntegrable
        (fun t ↦ (min R (charRadius c a r₀ t)) ^ n * a t ^ ((n : ℝ) / 2)) volume (R / 2) R := by
      have h1 : Continuous fun t ↦ min R (charRadius c a r₀ t) := by
        rw [show charRadius c a r₀ = fun t ↦ r₀ + c / (a₀ * H) * (1 - Real.exp (-H * t)) from
          funext hr_eq]; fun_prop
      have h2 : Continuous fun t ↦ a t ^ ((n : ℝ) / 2) := by
        dsimp [a]; rw [show flrwScale n a₀ (-1) H = fun t ↦ a₀ * Real.exp (H * t) from
          funext (flrwScale_eq_exp n a₀ H)]; dsimp only; fun_prop
      exact ((h1.pow n).mul h2).intervalIntegrable _ _
    have hlow := intervalIntegral.integral_mono_on (by linarith)
      (hint_a.const_mul (r₀ ^ n)) hint_mid fun t ht ↦ by
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
        have hmin : min R (charRadius c a r₀ t) = charRadius c a r₀ t :=
          min_eq_right ((hr_le t ht0).trans (by linarith))
        rw [hmin]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le (hr_ge t ht0) n)
          (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht0).le _)
    have hhigh := intervalIntegral.integral_mono_on (by linarith)
      hint_mid (hint_a.const_mul (r_inf ^ n)) fun t ht ↦ by
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
        have hmin : min R (charRadius c a r₀ t) = charRadius c a r₀ t :=
          min_eq_right ((hr_le t ht0).trans (by linarith))
        rw [hmin]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (le_trans hr₀.le (hr_ge t ht0)) (hr_le t ht0) n)
          (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht0).le _)
    rw [intervalIntegral.integral_const_mul, hint_exp] at hlow hhigh
    rw [testDecayTerm1_def]
    have hω := (unitBallVol_pos n).le
    refine ⟨?_, ?_⟩
    · calc unitBallVol n * r₀ ^ n *
            (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
              (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H))
          = unitBallVol n * (r₀ ^ n *
              (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
                (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H))) := by ring
        _ ≤ unitBallVol n * ∫ t in (R / 2)..R,
              (min R (charRadius c a r₀ t)) ^ n * a t ^ ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hlow hω
    · calc unitBallVol n * ∫ t in (R / 2)..R,
              (min R (charRadius c a r₀ t)) ^ n * a t ^ ((n : ℝ) / 2)
          ≤ unitBallVol n * (r_inf ^ n *
              (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
                (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H))) :=
            mul_le_mul_of_nonneg_left hhigh hω
        _ = unitBallVol n * r_inf ^ n *
              (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
                (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H)) := by ring
  refine ⟨ht2_zero, ht1_bounds, ?_⟩
  have hq : 0 < 1 / p' := one_div_pos.mpr (div_pos (zero_lt_one.trans hp) (by linarith))
  have hr_inf_pos : 0 < r_inf := by dsimp [r_inf]; positivity
  set C₀ : ℝ := unitBallVol n * r₀ ^ n * (a₀ ^ ((n : ℝ) / 2) / ((n : ℝ) * H))
  have hC₀ : 0 < C₀ := by have := unitBallVol_pos n; positivity
  refine tendsto_atTop_mono' Filter.atTop ?_
    (tendsto_rpow_exp_blowup hC₀ (by positivity : 0 < (n : ℝ) * H / 2) hq)
  have hlim_exp : Filter.Tendsto (fun R : ℝ ↦ Real.exp (-((n : ℝ) * H * R / 4)))
      Filter.atTop (nhds 0) := by
    have : (fun R : ℝ ↦ Real.exp (-((n : ℝ) * H * R / 4))) =
        fun R : ℝ ↦ Real.exp (-(((n : ℝ) * H / 4) * R)) := by ext R; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < (n : ℝ) * H / 4))
  filter_upwards [eventually_ge_atTop (max (2 * r_inf) 1),
    (tendsto_order.mp hlim_exp).2 (1 / 2) (by norm_num)] with R hR hlt
  have hR_ge : 2 * r_inf ≤ R := le_trans (le_max_left _ _) hR
  have hR0 : 0 < R := zero_lt_one.trans_le (le_trans (le_max_right _ _) hR)
  have hlow := (ht1_bounds R hR_ge).1
  have h1_sub : 1 / 2 ≤ 1 - Real.exp (-((n : ℝ) * H * R / 4)) := by linarith
  have hC_le : C₀ * Real.exp ((n : ℝ) * H / 2 * R) ≤ testDecayTerm1 n c r₀ a R := by
    have h1 : C₀ * Real.exp ((n : ℝ) * H / 2 * R) ≤
        unitBallVol n * r₀ ^ n *
          (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
            (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H)) := by
      dsimp [C₀]
      rw [show (n : ℝ) * H / 2 * R = (n : ℝ) * H * R / 2 by ring]
      have hω := (unitBallVol_pos n).le
      have hpos1 : 0 ≤ unitBallVol n * r₀ ^ n * a₀ ^ ((n : ℝ) / 2) *
          Real.exp ((n : ℝ) * H * R / 2) / ((n : ℝ) * H) := by positivity
      calc unitBallVol n * r₀ ^ n * (a₀ ^ ((n : ℝ) / 2) / ((n : ℝ) * H)) *
            Real.exp ((n : ℝ) * H * R / 2)
          = (unitBallVol n * r₀ ^ n * a₀ ^ ((n : ℝ) / 2) *
              Real.exp ((n : ℝ) * H * R / 2) / ((n : ℝ) * H)) * (2 * (1 / 2)) := by ring
        _ ≤ (unitBallVol n * r₀ ^ n * a₀ ^ ((n : ℝ) / 2) *
              Real.exp ((n : ℝ) * H * R / 2) / ((n : ℝ) * H)) *
              (2 * (1 - Real.exp (-((n : ℝ) * H * R / 4)))) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos1
        _ = unitBallVol n * r₀ ^ n *
              (2 * a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 2) *
                (1 - Real.exp (-((n : ℝ) * H * R / 4))) / ((n : ℝ) * H)) := by ring
    exact h1.trans hlow
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hC_le hq.le) (Real.rpow_nonneg hR0.le _)

/-- **Remark 3.2 (contracting de Sitter obstruction)**: In contracting de Sitter
spacetime ($H < 0$, $\sigma = -1$), for every $1 < p < \infty$:
1. $\mathrm{II}'_R \le \omega_n a_0^{n/2} (R/2) R^n e^{n H R / 4}$ for sufficiently large $R$, so
   $\lim_{R \to \infty} R^{-2} (\mathrm{II}'_R)^{1/p'} = 0$ and `(1.12)` holds;
2. $\lim_{R \to \infty} R^{-2} (\mathrm{III}'_R)^{1/p'} = +\infty$ across all three regimes
   $n/2 - 2p' > 0$, $n/2 - 2p' < 0$, and $n/2 - 2p' = 0$, so `(1.13)` fails. -/
theorem deSitter_contracting_obstruction {n : ℕ} {c r₀ a₀ H p : ℝ}
    (hn : 1 ≤ n) (hc : 0 < c) (hr₀ : 0 < r₀) (ha₀ : 0 < a₀) (hH : H < 0) (hp : 1 < p) :
    let a := flrwScale n a₀ (-1) H
    let p' := p / (p - 1)
    (∀ᶠ R in Filter.atTop,
      testDecayTerm1 n c r₀ a R ≤
        unitBallVol n * a₀ ^ ((n : ℝ) / 2) * (R / 2) * R ^ n *
          Real.exp ((n : ℝ) * H * R / 4)) ∧
    Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / p'))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm2 n c r₀ p' a R ^ (1 / p'))
      Filter.atTop Filter.atTop := by
  intro a p'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hH_abs : 0 < -H := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp'_gt1 : 1 < p' := by dsimp [p']; rw [one_lt_div hp1_pos]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  have hq : 0 < 1 / p' := one_div_pos.mpr hp'_pos
  have hmono_int : ∀ {f : ℝ → ℝ} {x y z : ℝ}, x ≤ y → y ≤ z →
      IntervalIntegrable f volume x z →
      IntervalIntegrable f volume x y ∧ IntervalIntegrable f volume y z := by
    intro f x y z hxy hyz hf
    have hy : y ∈ uIcc x z := mem_uIcc.mpr (Or.inl ⟨hxy, hyz⟩)
    exact ⟨hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hy),
      hf.mono_set (uIcc_subset_uIcc hy right_mem_uIcc)⟩
  have hr_eq : ∀ t, charRadius c a r₀ t = r₀ + c / (a₀ * (-H)) * (Real.exp ((-H) * t) - 1) := by
    intro t; rw [charRadius_flrwScale_deSitter_neg ha₀ hH rfl]
    field_simp [ha₀.ne', hH.ne]; ring
  have hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t := by
    intro t ht; rw [hr_eq t]
    have h1 : 1 ≤ Real.exp ((-H) * t) := Real.one_le_exp (by positivity)
    have hC : 0 ≤ c / (a₀ * (-H)) := by positivity
    nlinarith
  have hr_mono : MonotoneOn (charRadius c a r₀) (Ici 0) :=
    charRadius_mono hc.le (flrwScale_contDiff hn (by simp)).continuousOn
      (fun t ht ↦ flrwScale_pos hn ha₀ (by simp) ht) r₀
  set K_r : ℝ := c / (a₀ * (-H))
  have hKr : 0 < K_r := by dsimp [K_r]; positivity
  -- Eventually R ≤ r(R/2)
  have hR_le_r : ∀ᶠ R in Filter.atTop, R ≤ charRadius c a r₀ (R / 2) := by
    have hlim : Filter.Tendsto (fun R : ℝ ↦ Real.exp ((-H) / 2 * R) / R ^ (1 : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_exp_mul_div_rpow_atTop 1 ((-H) / 2) (by positivity)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_atTop.mp hlim ((1 + K_r) / K_r + 1)] with R hR1 hgt
    have hR : 0 < R := zero_lt_one.trans_le hR1
    rw [Real.rpow_one] at hgt
    have hlt : (1 + K_r) / K_r * R < Real.exp ((-H) / 2 * R) := by
      have : (1 + K_r) / K_r < Real.exp ((-H) / 2 * R) / R := by linarith
      exact (lt_div_iff₀ hR).mp this
    rw [hr_eq (R / 2), show (-H) * (R / 2) = (-H) / 2 * R by ring]
    have : (1 + K_r) * R < K_r * Real.exp ((-H) / 2 * R) := by
      calc (1 + K_r) * R = K_r * ((1 + K_r) / K_r * R) := by field_simp [hKr.ne']
        _ < K_r * Real.exp ((-H) / 2 * R) := mul_lt_mul_of_pos_left hlt hKr
    dsimp [K_r] at hKr this ⊢
    have h1_dist : (1 + c / (a₀ * -H)) * R = R + c / (a₀ * -H) * R := by ring
    have hexp_dist : c / (a₀ * -H) * (Real.exp (-H / 2 * R) - 1) =
        c / (a₀ * -H) * Real.exp (-H / 2 * R) - c / (a₀ * -H) := by ring
    nlinarith
  have ht1_ev : ∀ᶠ R in Filter.atTop,
      testDecayTerm1 n c r₀ a R ≤
        unitBallVol n * a₀ ^ ((n : ℝ) / 2) * (R / 2) * R ^ n *
          Real.exp ((n : ℝ) * H * R / 4) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hint_mid : IntervalIntegrable
        (fun t ↦ (min R (charRadius c a r₀ t)) ^ n * a t ^ ((n : ℝ) / 2)) volume (R / 2) R := by
      have h1 : Continuous fun t ↦ min R (charRadius c a r₀ t) := by
        rw [show charRadius c a r₀ = fun t ↦ r₀ + c / (a₀ * (-H)) * (Real.exp ((-H) * t) - 1) from
          funext hr_eq]; fun_prop
      have h2 : Continuous fun t ↦ a t ^ ((n : ℝ) / 2) := by
        dsimp [a]; rw [show flrwScale n a₀ (-1) H = fun t ↦ a₀ * Real.exp (H * t) from
          funext (flrwScale_eq_exp n a₀ H)]; dsimp only; fun_prop
      exact ((h1.pow n).mul h2).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_mid intervalIntegrable_const
      fun t ht ↦ by
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
        have ha_le : a t ^ ((n : ℝ) / 2) ≤
            a₀ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * H * R / 4) := by
          dsimp [a]; rw [flrwScale_eq_exp, Real.mul_rpow ha₀.le (Real.exp_nonneg _), ← Real.exp_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have : H * t ≤ H * (R / 2) := mul_le_mul_of_nonpos_left ht.1 hH.le
          nlinarith
        exact mul_le_mul
          (pow_le_pow_left₀ (le_min hR.le (hr_pos t ht0).le) (min_le_left R _) n)
          ha_le (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht0).le _) (pow_nonneg hR.le n)
    rw [intervalIntegral.integral_const, smul_eq_mul, show R - R / 2 = R / 2 by ring] at hmono
    rw [testDecayTerm1_def]
    exact (mul_le_mul_of_nonneg_left hmono (unitBallVol_pos n).le).trans_eq (by ring)
  have ht1_tendsto : Filter.Tendsto
      (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / p')) Filter.atTop (nhds 0) := by
    have hω := (unitBallVol_pos n).le
    set C₁ : ℝ := unitBallVol n * a₀ ^ ((n : ℝ) / 2) * (1 / 2)
    have hC₁ : 0 ≤ C₁ := by positivity
    have hlim_exp : Filter.Tendsto
        (fun R : ℝ ↦ C₁ ^ (1 / p') *
          (Real.exp (((n : ℝ) * (-H) / 4 * (1 / p')) * R) / R ^ (-2 + ((n : ℝ) + 1) * (1 / p')))⁻¹)
        Filter.atTop (nhds 0) := by
      have h1 := (tendsto_exp_mul_div_rpow_atTop (-2 + ((n : ℝ) + 1) * (1 / p'))
        ((n : ℝ) * (-H) / 4 * (1 / p')) (by positivity)).inv_tendsto_atTop
      simpa using h1.const_mul (C₁ ^ (1 / p'))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [testDecayTerm1_def]
      refine mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg ?_ _)
      refine mul_nonneg hω (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_)
      have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
      exact mul_nonneg (pow_nonneg (le_min hR.le (hr_pos t ht0).le) n)
        (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht0).le _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), ht1_ev] with R hR hle
      have hR_alg : unitBallVol n * a₀ ^ ((n : ℝ) / 2) * (R / 2) * R ^ n *
          Real.exp ((n : ℝ) * H * R / 4) =
          C₁ * R ^ ((n : ℝ) + 1) * Real.exp (-((n : ℝ) * (-H) / 4 * R)) := by
        calc unitBallVol n * a₀ ^ ((n : ℝ) / 2) * (R / 2) * R ^ n *
              Real.exp ((n : ℝ) * H * R / 4)
            = C₁ * (R ^ (1 : ℝ) * R ^ (n : ℝ)) * Real.exp (-((n : ℝ) * (-H) / 4 * R)) := by
              dsimp [C₁]
              rw [Real.rpow_one, Real.rpow_natCast,
                show (n : ℝ) * H * R / 4 = -((n : ℝ) * (-H) / 4 * R) by ring]
              ring
          _ = C₁ * R ^ ((n : ℝ) + 1) * Real.exp (-((n : ℝ) * (-H) / 4 * R)) := by
              rw [← Real.rpow_add hR, add_comm]
      rw [hR_alg] at hle
      have hpow := Real.rpow_le_rpow (by
        rw [testDecayTerm1_def]
        refine mul_nonneg hω (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_)
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
        exact mul_nonneg (pow_nonneg (le_min hR.le (hr_pos t ht0).le) n)
          (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht0).le _)) hle hq.le
      rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
        Real.mul_rpow hC₁ (Real.rpow_nonneg hR.le _),
        ← Real.rpow_mul hR.le, ← Real.exp_mul,
        show -((n : ℝ) * (-H) / 4 * R) * (1 / p') =
          -(((n : ℝ) * (-H) / 4 * R) * (1 / p')) by ring,
        Real.exp_neg] at hpow
      calc R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / p')
          ≤ R ^ (-2 : ℝ) * (C₁ ^ (1 / p') * R ^ (((n : ℝ) + 1) * (1 / p')) *
              (Real.exp (((n : ℝ) * (-H) / 4 * R) * (1 / p')))⁻¹) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hR.le _)
        _ = C₁ ^ (1 / p') * (R ^ (-2 + ((n : ℝ) + 1) * (1 / p')) *
              (Real.exp (((n : ℝ) * (-H) / 4 * (1 / p')) * R))⁻¹) := by
            have hR_exp : R ^ (-2 : ℝ) * R ^ (((n : ℝ) + 1) * (1 / p')) =
                R ^ (-2 + ((n : ℝ) + 1) * (1 / p')) := (Real.rpow_add hR _ _).symm
            have hexp_arg : ((n : ℝ) * (-H) / 4 * R) * (1 / p') =
                ((n : ℝ) * (-H) / 4 * (1 / p')) * R := by ring
            rw [hexp_arg]
            calc R ^ (-2 : ℝ) * (C₁ ^ (1 / p') * R ^ (((n : ℝ) + 1) * (1 / p')) *
                  (Real.exp (((n : ℝ) * (-H) / 4 * (1 / p')) * R))⁻¹)
                = C₁ ^ (1 / p') * ((R ^ (-2 : ℝ) * R ^ (((n : ℝ) + 1) * (1 / p'))) *
                    (Real.exp (((n : ℝ) * (-H) / 4 * (1 / p')) * R))⁻¹) := by ring
              _ = C₁ ^ (1 / p') * (R ^ (-2 + ((n : ℝ) + 1) * (1 / p')) *
                    (Real.exp (((n : ℝ) * (-H) / 4 * (1 / p')) * R))⁻¹) := by rw [hR_exp]
        _ = C₁ ^ (1 / p') *
              (Real.exp (((n : ℝ) * (-H) / 4 * (1 / p')) * R) /
                R ^ (-2 + ((n : ℝ) + 1) * (1 / p')))⁻¹ := by
            congr 1; rw [inv_div, ← div_eq_mul_inv]
  -- Now prove testDecayTerm2 blows up in all three regimes of n/2 - 2p'
  have ht2_blowup : Filter.Tendsto
      (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm2 n c r₀ p' a R ^ (1 / p'))
      Filter.atTop Filter.atTop := by
    let t_inv : ℝ → ℝ := fun R ↦ (1 / (-H)) * Real.log (1 + (R - r₀) / K_r)
    have ht_inv_spec : ∀ R > r₀, 0 < t_inv R ∧ charRadius c a r₀ (t_inv R) = R := by
      intro R hR
      have harg : 1 < 1 + (R - r₀) / K_r := by linarith [div_pos (by linarith : 0 < R - r₀) hKr]
      refine ⟨mul_pos (one_div_pos.mpr hH_abs) (Real.log_pos harg), ?_⟩
      rw [hr_eq (t_inv R)]
      have hexp : Real.exp ((-H) * t_inv R) = 1 + (R - r₀) / K_r := by
        dsimp [t_inv]
        have hmul : (-H) * (1 / (-H) * Real.log (1 + (R - r₀) / K_r)) =
            Real.log (1 + (R - r₀) / K_r) := by
          rw [← mul_assoc, mul_one_div_cancel hH_abs.ne', one_mul]
        rw [hmul, Real.exp_log (zero_lt_one.trans harg)]
      rw [hexp]; change r₀ + K_r * (1 + (R - r₀) / K_r - 1) = R
      field_simp [hKr.ne']; ring
    have ht_inv_ev : ∀ᶠ R in Filter.atTop,
        r₀ < R ∧ 0 < t_inv R ∧ t_inv R + 1 ≤ R / 2 ∧ R / 2 ≤ R := by
      have hlim_log : Filter.Tendsto (fun R : ℝ ↦ t_inv R / R) Filter.atTop (nhds 0) := by
        have hlim1 : Filter.Tendsto (fun R : ℝ ↦ (1 / (-H)) * (Real.log (1 + R / K_r) / R))
            Filter.atTop (nhds 0) := by
          have hlog_r : Filter.Tendsto (fun R : ℝ ↦ Real.log (1 + R / K_r) / R)
              Filter.atTop (nhds 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by simpa [mul_zero] using (tendsto_rpow_neg_atTop
                (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * (1 + 1 / K_r))) ?_ ?_
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
              exact div_nonneg (Real.log_nonneg (by linarith [div_pos hR hKr])) hR.le
            · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
              have hR0 : 0 < R := zero_lt_one.trans_le hR1
              have h1 := Real.log_le_sub_one_of_pos
                (Real.rpow_pos_of_pos (show 0 < 1 + R / K_r by positivity) (1 / 2 : ℝ))
              rw [Real.log_rpow (by positivity)] at h1
              have h2 : (1 + R / K_r) ^ (1 / 2 : ℝ) ≤ (1 + 1 / K_r) * R ^ (1 / 2 : ℝ) := by
                have := Real.rpow_le_rpow (by positivity)
                  (show 1 + R / K_r ≤ (1 + 1 / K_r) * R by
                    rw [add_mul, one_mul, div_eq_mul_inv, one_div]; nlinarith)
                  (by norm_num : (0 : ℝ) ≤ 1 / 2)
                rw [Real.mul_rpow (by positivity) hR0.le] at this
                have hpow_le1 : (1 + 1 / K_r) ^ (1 / 2 : ℝ) ≤ 1 + 1 / K_r :=
                  (Real.rpow_le_rpow_of_exponent_le (by linarith [one_div_pos.mpr hKr])
                    (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
                exact this.trans
                  (mul_le_mul_of_nonneg_right hpow_le1 (Real.rpow_nonneg hR0.le _))
              calc Real.log (1 + R / K_r) / R
                  ≤ 2 * ((1 + 1 / K_r) * R ^ (1 / 2 : ℝ)) / R :=
                    div_le_div_of_nonneg_right (by linarith) hR0.le
                _ = 2 * (1 + 1 / K_r) * (R ^ (1 / 2 : ℝ) * R ^ (-1 : ℝ)) := by
                    rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
                _ = 2 * (1 + 1 / K_r) * R ^ (1 / 2 + (-1 : ℝ)) := by
                    rw [← Real.rpow_add hR0]
                _ ≤ 2 * (1 + K_r⁻¹) * R ^ (-2⁻¹ : ℝ) :=
                    le_of_eq (by norm_num)
          simpa using hlog_r.const_mul (1 / (-H))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1 ?_ ?_
        · filter_upwards [eventually_gt_atTop (max r₀ 0)] with R hR
          have hR0 : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
          have hRr : r₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
          exact div_nonneg (ht_inv_spec R hRr).1.le hR0.le
        · filter_upwards [eventually_gt_atTop (max r₀ 0)] with R hR
          have hR0 : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
          have hRr : r₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
          have harg_le1 : 1 + (R - r₀) / K_r ≤ 1 + R / K_r := by
            rw [sub_div]; linarith [div_pos hr₀ hKr]
          dsimp [t_inv]
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) harg_le1) hR0.le)
            (one_div_nonneg.mpr hH_abs.le)
      filter_upwards [eventually_gt_atTop (max r₀ 4),
        (tendsto_order.mp hlim_log).2 (1 / 4) (by norm_num)] with R hR hlt
      have hRr : r₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hR4 : 4 < R := lt_of_le_of_lt (le_max_right _ _) hR
      have hR0 : 0 < R := by linarith
      have ht_le : t_inv R < R / 4 := by
        have := (div_lt_iff₀ hR0).mp hlt; linarith
      exact ⟨hRr, (ht_inv_spec R hRr).1, by linarith, by linarith⟩
    -- Lower bound testDecayTerm2 R on [t_inv R, R]
    set C_ann : ℝ := unitBallVol n * (1 - (1 / 2 : ℝ) ^ n) * a₀ ^ ((n : ℝ) / 2 - 2 * p')
    have hCann : 0 < C_ann := by
      have hω := unitBallVol_pos n
      have hhalf : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      positivity
    have ht2_ge_int : ∀ᶠ R in Filter.atTop,
        C_ann * R ^ n * ∫ t in (t_inv R)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) ≤
          testDecayTerm2 n c r₀ p' a R := by
      filter_upwards [ht_inv_ev] with R ⟨hRr, htR0, htR_half, _⟩
      have hR0 : 0 < R := lt_trans hr₀ hRr
      have htR_leR : t_inv R ≤ R := by linarith
      have hr_tR : charRadius c a r₀ (t_inv R) = R := (ht_inv_spec R hRr).2
      have hcont_a : Continuous fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p') := by
        dsimp [a]
        rw [show flrwScale n a₀ (-1) H = fun t ↦ a₀ * Real.exp (H * t) from
          funext (flrwScale_eq_exp n a₀ H)]
        exact ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).rpow_const fun _ ↦
          Or.inl (mul_ne_zero ha₀.ne' (Real.exp_ne_zero _)))
      have hmeas_vol : Measurable fun t ↦
          volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} := by
        have hcont_r : Continuous (charRadius c a r₀) := by
          rw [show charRadius c a r₀ = fun t ↦ r₀ + c / (a₀ * (-H)) * (Real.exp ((-H) * t) - 1) from
            funext hr_eq]; fun_prop
        have hvol_fn : (fun t ↦
            volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)}) =
            fun t ↦ if min R (charRadius c a r₀ t) ≤ R / 2 then 0
              else unitBallVol n * ((min R (charRadius c a r₀ t)) ^ n - (R / 2) ^ n) := by
          ext t
          by_cases hle : min R (charRadius c a r₀ t) ≤ R / 2
          · simp only [hle, ↓reduceIte]
            have hemp : {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} = ∅ :=
              Set.eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.1, hx.2]
            rw [hemp, measureReal_empty]
          · simp only [hle, ↓reduceIte]
            push Not at hle
            have hset : {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} =
                Metric.ball (0 : Space n) (min R (charRadius c a r₀ t)) \
                  Metric.closedBall (0 : Space n) (R / 2) := by
              ext x; simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
                dist_zero_right, not_le]
              exact ⟨fun hx ↦ ⟨hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1⟩⟩
            have hsub : Metric.closedBall (0 : Space n) (R / 2) ⊆
                Metric.ball (0 : Space n) (min R (charRadius c a r₀ t)) :=
              Metric.closedBall_subset_ball hle
            have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
            have hnt : Nontrivial (Space n) :=
              ⟨⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ by
                have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hn_pos⟩; simp at this⟩⟩
            have hvol_b : ∀ ρ : ℝ, 0 < ρ → volume.real (Metric.ball (0 : Space n) ρ) =
                unitBallVol n * ρ ^ n := fun ρ hρ ↦ by
              rw [unitBallVol_def, measureReal_def, measureReal_def,
                Measure.addHaar_ball_of_pos volume (0 : Space n) hρ, ENNReal.toReal_mul,
                finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hρ.le n), mul_comm]
            have hfin : volume (Metric.closedBall (0 : Space n) (R / 2)) ≠ ⊤ :=
              measure_closedBall_lt_top.ne
            rw [hset, measureReal_def,
              measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet hfin,
              ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
              ← measureReal_def, ← measureReal_def, hvol_b _ (lt_trans (by positivity) hle),
              measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
              hvol_b _ (by linarith)]
            ring
        rw [hvol_fn]
        exact Measurable.ite
          (isClosed_le (continuous_const.min hcont_r) continuous_const).measurableSet
          measurable_const (by fun_prop)
      have hint_all : IntervalIntegrable
          (fun t ↦ volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
            a t ^ ((n : ℝ) / 2 - 2 * p')) volume 0 R := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le]
        have hbdd : ∀ t ∈ Ioc 0 R,
            ‖volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
              a t ^ ((n : ℝ) / 2 - 2 * p')‖ ≤
              unitBallVol n * R ^ n * max (a₀ ^ ((n : ℝ) / 2 - 2 * p'))
                (a R ^ ((n : ℝ) / 2 - 2 * p')) := by
          intro t ht
          have hvol_le :
              volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} ≤
              unitBallVol n * R ^ n := by
            have hsub : {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} ⊆
                Metric.ball (0 : Space n) R := fun x hx ↦ by
              rw [Metric.mem_ball, dist_zero_right]
              exact lt_of_lt_of_le hx.2 (min_le_left R _)
            refine (measureReal_mono hsub measure_ball_lt_top.ne).trans_eq ?_
            rw [unitBallVol_def, measureReal_def, measureReal_def,
              Measure.addHaar_ball_of_pos volume (0 : Space n) hR0, ENNReal.toReal_mul,
              finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hR0.le n), mul_comm]
          have ha_le : a t ^ ((n : ℝ) / 2 - 2 * p') ≤
              max (a₀ ^ ((n : ℝ) / 2 - 2 * p')) (a R ^ ((n : ℝ) / 2 - 2 * p')) := by
            by_cases hexp : 0 ≤ (n : ℝ) / 2 - 2 * p'
            · refine le_trans ?_ (le_max_left _ _)
              dsimp [a]; rw [flrwScale_eq_exp]
              have : a₀ * Real.exp (H * t) ≤ a₀ :=
                mul_le_of_le_one_right ha₀.le (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
              exact Real.rpow_le_rpow (by positivity) this hexp
            · push Not at hexp
              refine le_trans ?_ (le_max_right _ _)
              dsimp [a]; rw [flrwScale_eq_exp, flrwScale_eq_exp]
              have : a₀ * Real.exp (H * R) ≤ a₀ * Real.exp (H * t) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) ha₀.le
              exact Real.rpow_le_rpow_of_nonpos (by positivity) this hexp.le
          rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg
            (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht.1.le).le _))]
          exact mul_le_mul hvol_le ha_le
            (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht.1.le).le _)
            (mul_nonneg (unitBallVol_pos n).le (pow_nonneg hR0.le n))
        exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
          ((hmeas_vol.mul hcont_a.measurable).aestronglyMeasurable)
          (ae_restrict_mem measurableSet_Ioc |>.mono hbdd)
      obtain ⟨hint1, hint2⟩ := hmono_int htR0.le htR_leR hint_all
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hleft_nn : 0 ≤ ∫ t in (0 : ℝ)..(t_inv R),
          volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
            a t ^ ((n : ℝ) / 2 - 2 * p') :=
        intervalIntegral.integral_nonneg htR0.le fun t ht ↦
          mul_nonneg measureReal_nonneg
            (Real.rpow_nonneg (flrwScale_pos hn ha₀ (by simp) ht.1).le _)
      have hright_eq : (∫ t in (t_inv R)..R,
          volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
            a t ^ ((n : ℝ) / 2 - 2 * p')) =
          C_ann * R ^ n * ∫ t in (t_inv R)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le htR_leR] at ht
        have hmin : min R (charRadius c a r₀ t) = R :=
          min_eq_left (hr_tR ▸ hr_mono htR0.le (le_trans htR0.le ht.1) ht.1)
        have hvol : volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} =
            unitBallVol n * (1 - (1 / 2 : ℝ) ^ n) * R ^ n := by
          rw [hmin]; exact full_annulus_volumeReal hn hR0
        have ha_pow : a t ^ ((n : ℝ) / 2 - 2 * p') =
            a₀ ^ ((n : ℝ) / 2 - 2 * p') * Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) := by
          dsimp [a]; rw [flrwScale_eq_exp, Real.mul_rpow ha₀.le (Real.exp_nonneg _), ← Real.exp_mul]
          congr 2; ring
        rw [hvol, ha_pow]; dsimp [C_ann]; ring
      rw [testDecayTerm2_def]; linarith
    rcases lt_trichotomy ((n : ℝ) / 2 - 2 * p') 0 with hneg | hzero | hpos
    · -- Case n/2 - 2p' < 0: exponential blow-up
      have hα_pos : 0 < ((n : ℝ) / 2 - 2 * p') * H := mul_pos_of_neg_of_neg hneg hH
      refine tendsto_atTop_mono' Filter.atTop ?_
        (tendsto_rpow_exp_blowup (by positivity : 0 < C_ann * (1 / 2))
          (by positivity : 0 < ((n : ℝ) / 2 - 2 * p') * H / 2) hq)
      filter_upwards [eventually_ge_atTop (1 : ℝ), ht_inv_ev, ht2_ge_int] with
        R hR1 ⟨_, htR0, htR_half, _⟩ hge
      have hR0 : 0 < R := zero_lt_one.trans_le hR1
      have htR_leR : t_inv R ≤ R := by linarith
      have hint_exp : IntervalIntegrable (fun t ↦ Real.exp (((n : ℝ) / 2 - 2 * p') * H * t))
          volume (t_inv R) R :=
        (by fun_prop : Continuous fun t ↦
          Real.exp (((n : ℝ) / 2 - 2 * p') * H * t)).intervalIntegrable _ _
      obtain ⟨hint1, hint2⟩ :=
        hmono_int (by linarith : t_inv R ≤ R / 2) (by linarith : R / 2 ≤ R) hint_exp
      have hint_sub : ∫ t in (R / 2)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) ≤
          ∫ t in (t_inv R)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) := by
        have hs := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hnn : 0 ≤ ∫ t in (t_inv R)..(R / 2), Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) :=
          intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ Real.exp_nonneg _
        linarith
      have hlow_int : (R / 2) * Real.exp (((n : ℝ) / 2 - 2 * p') * H / 2 * R) ≤
          ∫ t in (R / 2)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) := by
        have hm := intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_const (c := Real.exp (((n : ℝ) / 2 - 2 * p') * H / 2 * R))) hint2
          fun t ht ↦ Real.exp_le_exp.mpr (by
            have h1 := mul_le_mul_of_nonneg_left ht.1 hα_pos.le
            have heq : ((n : ℝ) / 2 - 2 * p') * H / 2 * R =
                ((n : ℝ) / 2 - 2 * p') * H * (R / 2) := by ring
            linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul, show R - R / 2 = R / 2 by ring] at hm
        exact hm
      have hRn1 : 1 ≤ R ^ n := one_le_pow₀ hR1
      have hC_le : C_ann * (1 / 2) * Real.exp (((n : ℝ) / 2 - 2 * p') * H / 2 * R) ≤
          testDecayTerm2 n c r₀ p' a R := by
        calc C_ann * (1 / 2) * Real.exp (((n : ℝ) / 2 - 2 * p') * H / 2 * R)
            ≤ C_ann * R ^ n * ((R / 2) * Real.exp (((n : ℝ) / 2 - 2 * p') * H / 2 * R)) := by
              have : C_ann * (1 / 2) * Real.exp (((n : ℝ) / 2 - 2 * p') * H / 2 * R) =
                  C_ann * 1 * ((1 / 2) * Real.exp (((n : ℝ) / 2 - 2 * p') * H / 2 * R)) := by ring
              rw [this]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hRn1 hCann.le)
                (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
                (by positivity) (by positivity)
          _ ≤ C_ann * R ^ n * ∫ t in (t_inv R)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) :=
              mul_le_mul_of_nonneg_left (hlow_int.trans hint_sub) (by positivity)
          _ ≤ testDecayTerm2 n c r₀ p' a R := hge
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hC_le hq.le)
        (Real.rpow_nonneg hR0.le _)
    · -- Case n/2 - 2p' = 0: R^(n+1) blow-up
      have hp'_eq : p' = (n : ℝ) / 4 := by linarith
      have hexp_pos : 0 < -2 + ((n : ℝ) + 1) * (1 / p') := by
        rw [hp'_eq]; field_simp [hn_pos.ne']; linarith
      refine tendsto_rpow_blowup_of_eventually_ge (C_ann * (1 / 2)) hq (by positivity) hexp_pos ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), ht_inv_ev, ht2_ge_int] with
        R hR ⟨_, _, htR_half, _⟩ hge
      have hR_sub : R / 2 ≤ R - t_inv R := by linarith
      have hint1 :
          ∫ t in (t_inv R)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) = R - t_inv R := by
        simp [hzero]
      rw [hint1] at hge
      calc C_ann * (1 / 2) * R ^ ((n : ℝ) + 1)
          = C_ann * (1 / 2) * (R ^ (n : ℝ) * R ^ (1 : ℝ)) := by rw [Real.rpow_add hR]
        _ = C_ann * R ^ n * (R / 2) := by rw [Real.rpow_natCast, Real.rpow_one]; ring
        _ ≤ C_ann * R ^ n * (R - t_inv R) := mul_le_mul_of_nonneg_left hR_sub (by positivity)
        _ ≤ testDecayTerm2 n c r₀ p' a R := hge
    · -- Case n/2 - 2p' > 0: R^(n/2 + 2p') blow-up
      have hα_neg : ((n : ℝ) / 2 - 2 * p') * H < 0 := mul_neg_of_pos_of_neg hpos hH
      have hexp_pos : 0 < -2 + ((n : ℝ) / 2 + 2 * p') * (1 / p') := by
        have : ((n : ℝ) / 2 + 2 * p') * (1 / p') = 2 + (n : ℝ) / (2 * p') := by
          field_simp [hp'_pos.ne']; ring
        rw [this]; linarith [div_pos hn_pos (mul_pos two_pos hp'_pos)]
      set C₂ : ℝ :=
        C_ann * Real.exp (((n : ℝ) / 2 - 2 * p') * H) / (1 + 1 / K_r) ^ ((n : ℝ) / 2 - 2 * p')
      refine tendsto_rpow_blowup_of_eventually_ge C₂ hq (by dsimp [C₂]; positivity) hexp_pos ?_
      filter_upwards [eventually_ge_atTop (max 1 r₀), ht_inv_ev, ht2_ge_int] with
        R hR ⟨hRr, htR0, htR_half, _⟩ hge
      have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
      have hR0 : 0 < R := zero_lt_one.trans_le hR1
      have htR_leR : t_inv R ≤ R := by linarith
      have htR1_le : t_inv R + 1 ≤ R := by linarith
      have hint_exp : IntervalIntegrable (fun t ↦ Real.exp (((n : ℝ) / 2 - 2 * p') * H * t))
          volume (t_inv R) R :=
        (by fun_prop : Continuous fun t ↦
          Real.exp (((n : ℝ) / 2 - 2 * p') * H * t)).intervalIntegrable _ _
      obtain ⟨hint1, hint2⟩ := hmono_int (by linarith : t_inv R ≤ t_inv R + 1) htR1_le hint_exp
      have hint_sub : ∫ t in (t_inv R)..(t_inv R + 1), Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) ≤
          ∫ t in (t_inv R)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) := by
        have hs := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hnn : 0 ≤ ∫ t in (t_inv R + 1)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) :=
          intervalIntegral.integral_nonneg htR1_le fun t _ ↦ Real.exp_nonneg _
        linarith
      have hlow_int : Real.exp (((n : ℝ) / 2 - 2 * p') * H * (t_inv R + 1)) ≤
          ∫ t in (t_inv R)..(t_inv R + 1), Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) := by
        have hm := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint1
          fun t ht ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 hα_neg.le)
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show t_inv R + 1 - t_inv R = 1 by ring, one_mul] at hm
        exact hm
      have hexp_tR : Real.exp (((n : ℝ) / 2 - 2 * p') * H * (t_inv R + 1)) =
          Real.exp (((n : ℝ) / 2 - 2 * p') * H) *
            (1 + (R - r₀) / K_r) ^ (-((n : ℝ) / 2 - 2 * p')) := by
        have harg : 0 < 1 + (R - r₀) / K_r := by linarith [div_pos (by linarith : 0 < R - r₀) hKr]
        rw [mul_add, mul_one, Real.exp_add,
          mul_comm (Real.exp (((n : ℝ) / 2 - 2 * p') * H * t_inv R))]
        congr 1
        dsimp [t_inv]
        rw [show ((n : ℝ) / 2 - 2 * p') * H * (1 / (-H) * Real.log (1 + (R - r₀) / K_r)) =
              (-((n : ℝ) / 2 - 2 * p')) * Real.log (1 + (R - r₀) / K_r) by
              field_simp [hH.ne],
          Real.rpow_def_of_pos harg, mul_comm]
      have harg_le : 1 + (R - r₀) / K_r ≤ (1 + 1 / K_r) * R := by
        have h1 : (R - r₀) / K_r ≤ R / K_r := div_le_div_of_nonneg_right (by linarith) hKr.le
        simp only [add_mul, one_mul, div_eq_mul_inv] at *; nlinarith
      have hrpow_ge : ((1 + 1 / K_r) * R) ^ (-((n : ℝ) / 2 - 2 * p')) ≤
          (1 + (R - r₀) / K_r) ^ (-((n : ℝ) / 2 - 2 * p')) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) harg_le (by linarith)
      rw [Real.mul_rpow (by positivity) hR0.le, Real.rpow_neg (by positivity),
        Real.rpow_neg hR0.le, inv_mul_eq_div] at hrpow_ge
      calc C₂ * R ^ ((n : ℝ) / 2 + 2 * p')
          = C_ann * R ^ (n : ℝ) * (Real.exp (((n : ℝ) / 2 - 2 * p') * H) *
              ((R ^ ((n : ℝ) / 2 - 2 * p'))⁻¹ / (1 + 1 / K_r) ^ ((n : ℝ) / 2 - 2 * p'))) := by
            dsimp [C₂]
            rw [show R ^ ((n : ℝ) / 2 + 2 * p') = R ^ (n : ℝ) * (R ^ ((n : ℝ) / 2 - 2 * p'))⁻¹ by
              rw [← Real.rpow_neg hR0.le, ← Real.rpow_add hR0]; congr 1; ring]
            ring
        _ ≤ C_ann * R ^ n * (Real.exp (((n : ℝ) / 2 - 2 * p') * H) *
              (1 + (R - r₀) / K_r) ^ (-((n : ℝ) / 2 - 2 * p'))) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_ge (Real.exp_nonneg _)) (by positivity)
        _ ≤ C_ann * R ^ n * ∫ t in (t_inv R)..R, Real.exp (((n : ℝ) / 2 - 2 * p') * H * t) := by
            rw [← hexp_tR]
            exact mul_le_mul_of_nonneg_left (hlow_int.trans hint_sub) (by positivity)
        _ ≤ testDecayTerm2 n c r₀ p' a R := hge
  exact ⟨ht1_ev, ht1_tendsto, ht2_blowup⟩

end Papers.arxiv_2505_18633
