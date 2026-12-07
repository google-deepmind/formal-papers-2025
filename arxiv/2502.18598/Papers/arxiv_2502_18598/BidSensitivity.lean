module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Bolun Xu, "Locational Energy
   Storage Bid Bounds for Facilitating Social Welfare Convergence", arXiv:2502.18598 (v3),
   https://arxiv.org/abs/2502.18598, DOI: https://doi.org/10.1109/TEMPR.2025.3579671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18598.BidBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2502_18598.DispatchOptimality

/-!
# Comparative Statics of Storage Bid Bounds and Economic Withholding Formulations

Formalization of Section IV-B, Section IV-C (Remark 3 and Propositions 1–3), Appendix B
(eqs. `(15)`–`(18)`), Appendix C (eqs. `(19)`–`(20)`), and the Section V-A (step 3-d) bid-capping
operator of Ning Qi and Bolun Xu, *Locational Energy Storage Bid Bounds for Facilitating Social
Welfare Convergence* (`arXiv:2502.18598v3`):

1. **Remark 3 (`discreteSecondDeriv`, eq. `(8)`)**: nonnegativity and strict positivity of centered
   discrete second-order cost differences under convexity / strict convexity, and limit $C_i''(g)$.
2. **Proposition 1 (`dischargeBidBoundOfPrevSoC`, `chargeBidBoundOfPrevSoC`, eqs. `(15)`–`(16)`)**:
   `PowerNetwork` bridges, exact derivatives $-\eta_s C_i''(g_{i,t}) \le 0$ and
   $-C_i''(g_{i,t})/\eta_s \le 0$, global antitone decrease in $e_{s,t-1}$, and convexity in
   $e_{s,t-1}$ under convex marginal cost $C_i'$.
3. **Propositions 2–3 (`riskAwareLmpOfSigma`, `riskAwareLmpOfEps`, eqs. `(17)`–`(18)`)**:
   `PowerNetwork` and Corollary 1 bridges under `(5a)`, exact derivatives, and monotonicity of
   $\widehat{\mathrm{LMP}}_{m,t}$ and $\overline{A}_{s,t}, \overline{B}_{s,t}$ wrt $\sigma_{n,t}$
   and $\epsilon$ across all Remark 2 and Table 1 quantile models.
4. **Appendix C & Bid Capping (`bellmanStageReward`, `bellmanValueStep`,
   `bellmanExpectedValue`, `withholdingDischargeBid`, `withholdingChargeBid`, `cappedDischargeBid`,
   `cappedChargeBid`, eqs. `(19)`–`(20)`)**: Bellman recursion with boundedness (`Nonempty` +
   `BddAbove`), economic withholding curves, zero-quantity reduction, monotonicity, and clipping.
5. **Witness (`exists_nondegenerate_bid_sensitivity_witness`)**: concrete `PowerNetwork` KKT
   witness verifying all bridges, Remark 3, Propositions 1–3, and Appendix C simultaneously.

## Source correspondence (`CCOP.tex`, `arXiv:2502.18598v3`)
Sections IV-B–IV-C (Remark 3 eq. `(8)`, Propositions 1–3); Appendix B (eqs. `(15)`–`(18)`);
Appendix C & Section V-A step 3-d (eqs. `(19)`–`(20)`).
-/

public section

namespace Papers.arxiv_2502_18598

open MeasureTheory Set

/-! ### Section IV-B (Remark 3): Discrete Second-Order Derivative Approximation -/

/-- Centered discrete second-order difference quotient
$(C(g + \Delta g) + C(g - \Delta g) - 2 C(g)) / \Delta g^2$ approximating $C''(g)$ (Remark 3,
eq. (8)). -/
noncomputable def discreteSecondDeriv (C : ℝ → ℝ) (g dg : ℝ) : ℝ :=
  (C (g + dg) + C (g - dg) - 2 * C g) / dg ^ 2

/-- Function-level unfolding of `discreteSecondDeriv`. -/
theorem discreteSecondDeriv_def (C : ℝ → ℝ) (g : ℝ) :
    discreteSecondDeriv C g = fun dg ↦ (C (g + dg) + C (g - dg) - 2 * C g) / dg ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `discreteSecondDeriv`. -/
@[simp, grind =]
theorem discreteSecondDeriv_apply (C : ℝ → ℝ) (g dg : ℝ) :
    discreteSecondDeriv C g dg = (C (g + dg) + C (g - dg) - 2 * C g) / dg ^ 2 :=
  (rfl)

/-- For any convex cost function $C : \mathbb{R} \to \mathbb{R}$ and step $\Delta g$, the discrete
second-order difference quotient is nonnegative (Remark 3, eq. (8)). -/
theorem discreteSecondDeriv_nonneg_of_convexOn {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (g dg : ℝ) :
    0 ≤ discreteSecondDeriv C g dg := by
  have hMid := hConv.2 (mem_univ (g + dg)) (mem_univ (g - dg))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hArg : (1 / 2 : ℝ) • (g + dg) + (1 / 2 : ℝ) • (g - dg) = g := by
    simp only [smul_eq_mul]; ring
  rw [hArg, smul_eq_mul, smul_eq_mul] at hMid
  rw [discreteSecondDeriv_apply]
  exact div_nonneg (by linarith) (sq_nonneg dg)

/-- For any strictly convex cost function $C : \mathbb{R} \to \mathbb{R}$ and nonzero step
$\Delta g \ne 0$, the discrete second-order difference quotient is strictly positive. -/
theorem discreteSecondDeriv_pos_of_strictConvexOn {C : ℝ → ℝ} (hStrict : StrictConvexOn ℝ univ C)
    (g : ℝ) {dg : ℝ} (hdg : dg ≠ 0) :
    0 < discreteSecondDeriv C g dg := by
  have hNe : g + dg ≠ g - dg := fun h ↦ hdg (by linarith)
  have hMid := hStrict.2 (mem_univ (g + dg)) (mem_univ (g - dg)) hNe
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hArg : (1 / 2 : ℝ) • (g + dg) + (1 / 2 : ℝ) • (g - dg) = g := by
    simp only [smul_eq_mul]; ring
  rw [hArg, smul_eq_mul, smul_eq_mul] at hMid
  rw [discreteSecondDeriv_apply]
  exact div_pos (by linarith) (sq_pos_of_ne_zero hdg)

/-- When $C$ is differentiable near $g$ and $C'$ is differentiable at $g$, the centered discrete
second-order difference quotient converges to $C''(g)$ as $\Delta g \to 0$ with $\Delta g \ne 0$. -/
theorem tendsto_discreteSecondDeriv {C : ℝ → ℝ} {g : ℝ}
    (hC1 : ∀ᶠ x in nhds g, HasDerivAt C (deriv C x) x)
    (hC2 : HasDerivAt (deriv C) (deriv (deriv C) g) g) :
    Filter.Tendsto (discreteSecondDeriv C g) (nhdsWithin 0 {0}ᶜ)
      (nhds (deriv (deriv C) g)) := by
  rw [discreteSecondDeriv_def]
  have hAddTend : Filter.Tendsto (fun t : ℝ ↦ g + t) (nhdsWithin 0 {0}ᶜ) (nhds g) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add g).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hSubTend : Filter.Tendsto (fun t : ℝ ↦ g - t) (nhdsWithin 0 {0}ᶜ) (nhds g) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub g).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hPlus : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      HasDerivAt (fun u ↦ C (g + u)) (deriv C (g + t)) t := by
    filter_upwards [hAddTend.eventually hC1] with t ht
    exact (ht.comp t ((hasDerivAt_id t).const_add g)).congr_deriv (by simp)
  have hMinus : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      HasDerivAt (fun u ↦ C (g - u)) (-deriv C (g - t)) t := by
    filter_upwards [hSubTend.eventually hC1] with t ht
    exact (ht.comp t ((hasDerivAt_id t).const_sub g)).congr_deriv (by simp)
  have hNumDeriv : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      HasDerivAt (fun u ↦ C (g + u) + C (g - u) - 2 * C g)
        (deriv C (g + t) - deriv C (g - t)) t := by
    filter_upwards [hPlus, hMinus] with t hp hm
    simpa [sub_eq_add_neg] using (hp.add hm).sub_const (2 * C g)
  have hDenDeriv : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hasDerivAt_pow 2 t
  have hDenNe : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, (2 : ℝ) * t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero two_ne_zero ht
  have hNumZero : Filter.Tendsto (fun u ↦ C (g + u) + C (g - u) - 2 * C g)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hC0 : HasDerivAt C (deriv C g) g := by simpa using hC1.self_of_nhds
    have h0P : HasDerivAt (fun u ↦ C (g + u)) (deriv C g) 0 :=
      ((by simpa using hC0 : HasDerivAt C (deriv C (g + 0)) (g + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add g)).congr_deriv (by simp)
    have h0M : HasDerivAt (fun u ↦ C (g - u)) (-deriv C g) 0 :=
      ((by simpa using hC0 : HasDerivAt C (deriv C (g - 0)) (g - 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_sub g)).congr_deriv (by simp)
    simpa [two_mul] using ((h0P.add h0M).sub_const (2 * C g)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hDenZero : Filter.Tendsto (fun u : ℝ ↦ u ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hSlopePlus : Filter.Tendsto (fun t : ℝ ↦ (deriv C (g + t) - deriv C g) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv C) g)) := by
    have hEv : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, g + t ∈ ({g}ᶜ : Set ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢; exact fun h ↦ ht (by linarith)
    refine ((hasDerivAt_iff_tendsto_slope.mp hC2).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hAddTend hEv)).congr fun t ↦ ?_
    simp [slope_def_field]
  have hSlopeMinus : Filter.Tendsto (fun t : ℝ ↦ (deriv C g - deriv C (g - t)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv C) g)) := by
    have hEv : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, g - t ∈ ({g}ᶜ : Set ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢; exact fun h ↦ ht (sub_eq_self.mp h)
    refine ((hasDerivAt_iff_tendsto_slope.mp hC2).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSubTend hEv)).congr fun t ↦ ?_
    simp only [Function.comp_def, slope_def_field, sub_sub_cancel_left]; ring
  have hRatio : Filter.Tendsto (fun t : ℝ ↦ (deriv C (g + t) - deriv C (g - t)) / (2 * t))
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv C) g)) := by
    have hAvg := (hSlopePlus.add hSlopeMinus).div_const (2 : ℝ)
    rw [show (deriv (deriv C) g + deriv (deriv C) g) / 2 = deriv (deriv C) g by ring] at hAvg
    exact hAvg.congr fun t ↦ by ring
  exact HasDerivAt.lhopital_zero_nhdsNE hNumDeriv hDenDeriv hDenNe hNumZero hDenZero hRatio

/-! ### Section IV-B & Appendix B.1: Proposition 1 — SoC Monotonicity and Convexity -/

/-- Discharge bid bound $\overline{A}_{s,t}(e_{s,t-1}) = C_i'(d_{\mathrm{res}} -
(e_{s,t-1} - e_{s,t})\eta_s) + c_{\mathrm{shift}}$ expressed as a function of previous-period
state of charge $e_{s,t-1}$ (Proposition 1, Appendix B.1 eq. (15)). -/
noncomputable def dischargeBidBoundOfPrevSoC (C : ℝ → ℝ) (η dRes eNext cShift ePrev : ℝ) : ℝ :=
  deriv C (dRes - (ePrev - eNext) * η) + cShift

/-- Function-level unfolding of `dischargeBidBoundOfPrevSoC`. -/
theorem dischargeBidBoundOfPrevSoC_def (C : ℝ → ℝ) (η dRes eNext cShift : ℝ) :
    dischargeBidBoundOfPrevSoC C η dRes eNext cShift =
      fun ePrev ↦ deriv C (dRes - (ePrev - eNext) * η) + cShift :=
  (rfl)

/-- Pointwise evaluation of `dischargeBidBoundOfPrevSoC`. -/
@[simp, grind =]
theorem dischargeBidBoundOfPrevSoC_apply (C : ℝ → ℝ) (η dRes eNext cShift ePrev : ℝ) :
    dischargeBidBoundOfPrevSoC C η dRes eNext cShift ePrev =
      deriv C (dRes - (ePrev - eNext) * η) + cShift :=
  (rfl)

/-- Charge bid bound $\overline{B}_{s,t}(e_{s,t-1}) = C_i'(d_{\mathrm{res}} +
(e_{s,t} - e_{s,t-1})/\eta_s) + c_{\mathrm{shift}}$ expressed as a function of previous-period
state of charge $e_{s,t-1}$ (Proposition 1, Appendix B.1 eq. (16)). -/
noncomputable def chargeBidBoundOfPrevSoC (C : ℝ → ℝ) (η dRes eNext cShift ePrev : ℝ) : ℝ :=
  deriv C (dRes + (eNext - ePrev) / η) + cShift

/-- Function-level unfolding of `chargeBidBoundOfPrevSoC`. -/
theorem chargeBidBoundOfPrevSoC_def (C : ℝ → ℝ) (η dRes eNext cShift : ℝ) :
    chargeBidBoundOfPrevSoC C η dRes eNext cShift =
      fun ePrev ↦ deriv C (dRes + (eNext - ePrev) / η) + cShift :=
  (rfl)

/-- Pointwise evaluation of `chargeBidBoundOfPrevSoC`. -/
@[simp, grind =]
theorem chargeBidBoundOfPrevSoC_apply (C : ℝ → ℝ) (η dRes eNext cShift ePrev : ℝ) :
    chargeBidBoundOfPrevSoC C η dRes eNext cShift ePrev =
      deriv C (dRes + (eNext - ePrev) / η) + cShift :=
  (rfl)

private lemma sum_storage_split_at {S : Type*} [Fintype S] (f : S → ℝ) (s : S) :
    (∑ u : S, f u) = f s + ∑ u : S, ({s}ᶜ : Set S).indicator f u := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ s)]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
  have hs : ({s}ᶜ : Set S).indicator f s = 0 := by simp [Set.indicator]
  rw [hs, zero_add]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp [Set.indicator, Finset.ne_of_mem_erase hu]

/-- **`PowerNetwork` bridge for Proposition 1 (discharge)**: when storage unit `s` is cleared in
discharging mode (`b_{s,t} = 0`, non-binding discharge bounds at `(s, t)`) under KKT stationarity,
system power balance, SoC dynamics, and marginal generator `i`, the network's locational discharge
bid bound coincides with `dischargeBidBoundOfPrevSoC` evaluated at `prevSoC net sched.e s t`. -/
theorem dischargeBidBound_eq_dischargeBidBoundOfPrevSoC {G S N L : Type*} [Fintype G]
    [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {d : N → Fin H → ℝ} {i : G} {s : S} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals)
    (hBal : IsPowerBalancedAt d sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t)
    (hSoC : IsSoCBalancedAt net sched.p sched.b sched.e s t)
    (hη : 0 < net.η s)
    (hbZero : sched.b s t = 0)
    (hSlack : duals.betaUnder s t = 0 ∧ duals.betaOver s t = 0) :
    dischargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      dischargeBidBoundOfPrevSoC (net.cost i) (net.η s)
        ((∑ n : N, d n t) -
          (∑ u : S, ({s}ᶜ : Set S).indicator (fun v ↦ sched.p v t - sched.b v t) u) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (sched.e s t)
        (congestionCost net duals.omegaUnder duals.omegaOver (net.storageNode s) t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        (prevSoC net sched.e s t) := by
  rw [corollary_1_dischargeBidBound_eq_riskAwareLmp_at hKKT s t hη hSlack,
    hKKT.riskAwareLmp_eq_marginalGenLmp hBal hMarg (net.storageNode s),
    marginalGenLmp_apply, dischargeBidBoundOfPrevSoC_apply]
  simp only [CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
  have hDyn := (isSoCBalancedAt_iff net sched.p sched.b sched.e s t).mp hSoC
  rw [hbZero, zero_mul, add_zero, neg_div] at hDyn
  have hpDiv : sched.p s t / net.η s = prevSoC net sched.e s t - sched.e s t := by linarith
  have hpEq : sched.p s t = (prevSoC net sched.e s t - sched.e s t) * net.η s :=
    (div_eq_iff hη.ne').mp hpDiv
  have hSplit := sum_storage_split_at (fun v ↦ sched.p v t - sched.b v t) s
  have hArg : marginalGenOutput d sched.g sched.p sched.b i t =
      (∑ n : N, d n t) -
        (∑ u : S, ({s}ᶜ : Set S).indicator (fun v ↦ sched.p v t - sched.b v t) u) -
        (∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j) -
        (prevSoC net sched.e s t - sched.e s t) * net.η s := by
    rw [marginalGenOutput_apply, hSplit, hbZero, sub_zero, hpEq]
    ring
  rw [hArg]
  ring

/-- **`PowerNetwork` bridge for Proposition 1 (charge)**: when storage unit `s` is cleared in
charging mode (`p_{s,t} = 0`, non-binding charge bounds at `(s, t)`) under KKT stationarity,
system power balance, SoC dynamics, and marginal generator `i`, the network's locational charge
bid bound coincides with `chargeBidBoundOfPrevSoC` evaluated at `prevSoC net sched.e s t`. -/
theorem chargeBidBound_eq_chargeBidBoundOfPrevSoC {G S N L : Type*} [Fintype G]
    [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {d : N → Fin H → ℝ} {i : G} {s : S} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals)
    (hBal : IsPowerBalancedAt d sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t)
    (hSoC : IsSoCBalancedAt net sched.p sched.b sched.e s t)
    (hη : 0 < net.η s)
    (hpZero : sched.p s t = 0)
    (hSlack : duals.alphaUnder s t = 0 ∧ duals.alphaOver s t = 0) :
    chargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      chargeBidBoundOfPrevSoC (net.cost i) (net.η s)
        ((∑ n : N, d n t) -
          (∑ u : S, ({s}ᶜ : Set S).indicator (fun v ↦ sched.p v t - sched.b v t) u) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (sched.e s t)
        (congestionCost net duals.omegaUnder duals.omegaOver (net.storageNode s) t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        (prevSoC net sched.e s t) := by
  rw [corollary_1_chargeBidBound_eq_riskAwareLmp_at hKKT s t hη hSlack,
    hKKT.riskAwareLmp_eq_marginalGenLmp hBal hMarg (net.storageNode s),
    marginalGenLmp_apply, chargeBidBoundOfPrevSoC_apply]
  simp only [CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
  have hDyn := (isSoCBalancedAt_iff net sched.p sched.b sched.e s t).mp hSoC
  rw [hpZero, neg_zero, zero_div, zero_add] at hDyn
  have hbEq : sched.b s t = (sched.e s t - prevSoC net sched.e s t) / net.η s :=
    (eq_div_iff hη.ne').mpr hDyn.symm
  have hSplit := sum_storage_split_at (fun v ↦ sched.p v t - sched.b v t) s
  have hArg : marginalGenOutput d sched.g sched.p sched.b i t =
      (∑ n : N, d n t) -
        (∑ u : S, ({s}ᶜ : Set S).indicator (fun v ↦ sched.p v t - sched.b v t) u) -
        (∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j) +
        (sched.e s t - prevSoC net sched.e s t) / net.η s := by
    rw [marginalGenOutput_apply, hSplit, hpZero, zero_sub, hbEq]
    ring
  rw [hArg]
  ring

/-- Exact derivative of the discharge bid bound with respect to previous state of charge
(eq. (15)):
$\partial \overline{A}_{s,t}/\partial e_{s,t-1} = -\eta_s C_i''(g_{i,t})$. -/
theorem hasDerivAt_dischargeBidBoundOfPrevSoC {C : ℝ → ℝ} {η dRes eNext cShift ePrev : ℝ}
    (hC2 : HasDerivAt (deriv C) (deriv (deriv C) (dRes - (ePrev - eNext) * η))
      (dRes - (ePrev - eNext) * η)) :
    HasDerivAt (dischargeBidBoundOfPrevSoC C η dRes eNext cShift)
      (-η * deriv (deriv C) (dRes - (ePrev - eNext) * η)) ePrev := by
  rw [dischargeBidBoundOfPrevSoC_def]
  have hArg : HasDerivAt (fun e : ℝ ↦ dRes - (e - eNext) * η) (-η) ePrev := by
    have h1 : HasDerivAt (fun e : ℝ ↦ (e - eNext) * η) (1 * η) ePrev :=
      ((hasDerivAt_id ePrev).sub_const eNext).mul_const η
    simpa using h1.const_sub dRes
  have hComp := (hC2.comp ePrev hArg).add_const cShift
  exact hComp.congr_deriv (by ring)

/-- Nonpositivity of $\partial \overline{A}_{s,t}/\partial e_{s,t-1} = -\eta_s C_i''(g_{i,t})$
when $\eta_s \ge 0$ and $C_i''(g_{i,t}) \ge 0$ (Proposition 1). -/
theorem deriv_dischargeBidBoundOfPrevSoC_nonpos {C : ℝ → ℝ} {η g : ℝ}
    (hη : 0 ≤ η) (hC2 : 0 ≤ deriv (deriv C) g) :
    -η * deriv (deriv C) g ≤ 0 := by
  nlinarith

/-- Global antitone decrease of the discharge bid bound in previous state of charge $e_{s,t-1}$
for any differentiable convex cost function $C$ and $\eta \ge 0$ (Proposition 1). -/
theorem antitone_dischargeBidBoundOfPrevSoC {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {η : ℝ} (hη : 0 ≤ η) (dRes eNext cShift : ℝ) :
    Antitone (dischargeBidBoundOfPrevSoC C η dRes eNext cShift) := by
  intro e₁ e₂ he
  simp only [dischargeBidBoundOfPrevSoC_apply]
  have hArg : dRes - (e₂ - eNext) * η ≤ dRes - (e₁ - eNext) * η :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_right he eNext) hη) dRes
  have hMono := ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x) (mem_univ _) (mem_univ _) hArg
  linarith

/-- Convexity of the discharge bid bound in previous state of charge $e_{s,t-1}$ whenever the
marginal cost curve $C'$ is convex (including quadratic and convex-marginal super-quadratic costs,
Section IV-B). -/
theorem convexOn_dischargeBidBoundOfPrevSoC {C : ℝ → ℝ} (hConvDeriv : ConvexOn ℝ univ (deriv C))
    (η dRes eNext cShift : ℝ) :
    ConvexOn ℝ univ (dischargeBidBoundOfPrevSoC C η dRes eNext cShift) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dischargeBidBoundOfPrevSoC_apply, smul_eq_mul]
  have hAff : dRes - ((a * x + b * y) - eNext) * η =
      a * (dRes - (x - eNext) * η) + b * (dRes - (y - eNext) * η) := by
    linear_combination -(dRes + eNext * η) * hab
  rw [hAff]
  have h := hConvDeriv.2 (mem_univ (dRes - (x - eNext) * η))
    (mem_univ (dRes - (y - eNext) * η)) ha hb hab
  simp only [smul_eq_mul] at h
  have hc : a * cShift + b * cShift = cShift := by linear_combination cShift * hab
  linarith

/-- Exact derivative of the charge bid bound with respect to previous state of charge
(eq. (16)):
$\partial \overline{B}_{s,t}/\partial e_{s,t-1} = -C_i''(g_{i,t}) / \eta_s$. -/
theorem hasDerivAt_chargeBidBoundOfPrevSoC {C : ℝ → ℝ} {η dRes eNext cShift ePrev : ℝ}
    (hC2 : HasDerivAt (deriv C) (deriv (deriv C) (dRes + (eNext - ePrev) / η))
      (dRes + (eNext - ePrev) / η)) :
    HasDerivAt (chargeBidBoundOfPrevSoC C η dRes eNext cShift)
      (-deriv (deriv C) (dRes + (eNext - ePrev) / η) / η) ePrev := by
  rw [chargeBidBoundOfPrevSoC_def]
  have hArg : HasDerivAt (fun e : ℝ ↦ dRes + (eNext - e) / η) (-1 / η) ePrev := by
    have h1 : HasDerivAt (fun e : ℝ ↦ (eNext - e) / η) ((-1) / η) ePrev :=
      ((hasDerivAt_id ePrev).const_sub eNext).div_const η
    simpa using h1.const_add dRes
  have hComp := (hC2.comp ePrev hArg).add_const cShift
  exact hComp.congr_deriv (by ring)

/-- Nonpositivity of $\partial \overline{B}_{s,t}/\partial e_{s,t-1} = -C_i''(g_{i,t})/\eta_s$
when $\eta_s > 0$ and $C_i''(g_{i,t}) \ge 0$ (Proposition 1). -/
theorem deriv_chargeBidBoundOfPrevSoC_nonpos {C : ℝ → ℝ} {η g : ℝ}
    (hη : 0 < η) (hC2 : 0 ≤ deriv (deriv C) g) :
    -deriv (deriv C) g / η ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC2) hη.le

/-- Global antitone decrease of the charge bid bound in previous state of charge $e_{s,t-1}$
for any differentiable convex cost function $C$ and $\eta > 0$ (Proposition 1). -/
theorem antitone_chargeBidBoundOfPrevSoC {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {η : ℝ} (hη : 0 < η) (dRes eNext cShift : ℝ) :
    Antitone (chargeBidBoundOfPrevSoC C η dRes eNext cShift) := by
  intro e₁ e₂ he
  simp only [chargeBidBoundOfPrevSoC_apply]
  have hDiv : (eNext - e₂) / η ≤ (eNext - e₁) / η :=
    div_le_div_of_nonneg_right (sub_le_sub_left he eNext) hη.le
  have hArg : dRes + (eNext - e₂) / η ≤ dRes + (eNext - e₁) / η := by linarith
  have hMono := ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x) (mem_univ _) (mem_univ _) hArg
  linarith

/-- Convexity of the charge bid bound in previous state of charge $e_{s,t-1}$ whenever the
marginal cost curve $C'$ is convex and $\eta > 0$ (Section IV-B). -/
theorem convexOn_chargeBidBoundOfPrevSoC {C : ℝ → ℝ} (hConvDeriv : ConvexOn ℝ univ (deriv C))
    {η : ℝ} (hη : 0 < η) (dRes eNext cShift : ℝ) :
    ConvexOn ℝ univ (chargeBidBoundOfPrevSoC C η dRes eNext cShift) := by
  have hηNe : η ≠ 0 := hη.ne'
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [chargeBidBoundOfPrevSoC_apply, smul_eq_mul]
  have hAff : dRes + (eNext - (a * x + b * y)) / η =
      a * (dRes + (eNext - x) / η) + b * (dRes + (eNext - y) / η) := by
    field_simp [hηNe]
    linear_combination -(dRes * η + eNext) * hab
  rw [hAff]
  have h := hConvDeriv.2 (mem_univ (dRes + (eNext - x) / η))
    (mem_univ (dRes + (eNext - y) / η)) ha hb hab
  simp only [smul_eq_mul] at h
  have hc : a * cShift + b * cShift = cShift := by linear_combination cShift * hab
  linarith

/-! ### Section IV-C & Appendix B.2–B.3: Propositions 2 and 3 — Uncertainty & Risk Monotonicity -/

/-- Risk-aware locational marginal price (and anticipated storage bid bound)
$\widehat{\mathrm{LMP}}_{m,t}(\sigma_{n,t}) = C_i'(g_0 + q \sigma_{n,t}) + c_{\mathrm{shift}}$
parameterized by nodal netload standard deviation $\sigma_{n,t}$, where $q = F^{-1}(1 - \epsilon)$
(Proposition 2, Appendix B.2 eq. (17)). -/
noncomputable def riskAwareLmpOfSigma (C : ℝ → ℝ) (q g0 cShift σ : ℝ) : ℝ :=
  deriv C (g0 + q * σ) + cShift

/-- Function-level unfolding of `riskAwareLmpOfSigma`. -/
theorem riskAwareLmpOfSigma_def (C : ℝ → ℝ) (q g0 cShift : ℝ) :
    riskAwareLmpOfSigma C q g0 cShift = fun σ ↦ deriv C (g0 + q * σ) + cShift :=
  (rfl)

/-- Pointwise evaluation of `riskAwareLmpOfSigma`. -/
@[simp, grind =]
theorem riskAwareLmpOfSigma_apply (C : ℝ → ℝ) (q g0 cShift σ : ℝ) :
    riskAwareLmpOfSigma C q g0 cShift σ = deriv C (g0 + q * σ) + cShift :=
  (rfl)

/-- **`PowerNetwork` bridge for Proposition 2**: under binding reformulated power balance
$d^+_{n',t} = \mu_{n',t} + F^{-1}(1 - \epsilon)\sigma_{n',t}$ (eq. (5a)), KKT
stationarity, and marginal generator `i`, `riskAwareLmp` at any bus `m` equals
`riskAwareLmpOfSigma` evaluated at nodal uncertainty $\sigma_{n,t}$. -/
theorem riskAwareLmp_eq_riskAwareLmpOfSigma {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε : ℝ} {i : G} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals)
    (hBal : IsPowerBalancedAt (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
      sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t) (n m : N) :
    riskAwareLmp net duals m t =
      riskAwareLmpOfSigma (net.cost i) (invCdf (1 - ε))
        ((∑ n' : N, μ n' t) +
          (∑ n' : N, ({n}ᶜ : Set N).indicator (fun u ↦ invCdf (1 - ε) * σ u t) n') -
          (∑ s : S, (sched.p s t - sched.b s t)) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (congestionCost net duals.omegaUnder duals.omegaOver m t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        (σ n t) := by
  rw [hKKT.riskAwareLmp_eq_marginalGenLmp hBal hMarg m, marginalGenLmp_apply,
    riskAwareLmpOfSigma_apply]
  simp only [CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
  have hSplit := sum_storage_split_at (fun u ↦ invCdf (1 - ε) * σ u t) n
  have hArg : marginalGenOutput (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
        sched.g sched.p sched.b i t =
      (∑ n' : N, μ n' t) +
        (∑ n' : N, ({n}ᶜ : Set N).indicator (fun u ↦ invCdf (1 - ε) * σ u t) n') -
        (∑ s : S, (sched.p s t - sched.b s t)) -
        (∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j) +
        invCdf (1 - ε) * σ n t := by
    rw [marginalGenOutput_apply, Finset.sum_add_distrib, hSplit]
    ring
  rw [hArg]
  ring

/-- Exact derivative of the risk-aware LMP and storage bid bounds with respect to netload standard
deviation $\sigma_{n,t}$ (eq. (17)):
$\partial \widehat{\mathrm{LMP}}_{m,t}/\partial \sigma_{n,t} =
C_i''(g_{i,t}) F^{-1}(1 - \epsilon)$. -/
theorem hasDerivAt_riskAwareLmpOfSigma {C : ℝ → ℝ} {q g0 cShift σ : ℝ}
    (hC2 : HasDerivAt (deriv C) (deriv (deriv C) (g0 + q * σ)) (g0 + q * σ)) :
    HasDerivAt (riskAwareLmpOfSigma C q g0 cShift)
      (deriv (deriv C) (g0 + q * σ) * q) σ := by
  rw [riskAwareLmpOfSigma_def]
  have hArg : HasDerivAt (fun s : ℝ ↦ g0 + q * s) q σ := by
    simpa using ((hasDerivAt_id σ).const_mul q).const_add g0
  exact (hC2.comp σ hArg).add_const cShift

/-- Nonnegativity of $\partial \widehat{\mathrm{LMP}}_{m,t}/\partial \sigma_{n,t} =
C_i''(g_{i,t}) F^{-1}(1 - \epsilon)$ when $C_i''(g_{i,t}) \ge 0$ and $F^{-1}(1 - \epsilon) \ge 0$
(Proposition 2). -/
theorem deriv_riskAwareLmpOfSigma_nonneg {C : ℝ → ℝ} {q g : ℝ}
    (hC2 : 0 ≤ deriv (deriv C) g) (hq : 0 ≤ q) :
    0 ≤ deriv (deriv C) g * q :=
  mul_nonneg hC2 hq

/-- Global monotone increase of the risk-aware LMP and storage bid bounds in netload standard
deviation $\sigma_{n,t}$ when $C$ is differentiable and convex and
$q = F^{-1}(1 - \epsilon) \ge 0$ (Proposition 2). -/
theorem monotone_riskAwareLmpOfSigma {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {q : ℝ} (hq : 0 ≤ q) (g0 cShift : ℝ) :
    Monotone (riskAwareLmpOfSigma C q g0 cShift) := by
  intro σ₁ σ₂ hσ
  simp only [riskAwareLmpOfSigma_apply]
  have hMul := mul_le_mul_of_nonneg_left hσ hq
  have hArg : g0 + q * σ₁ ≤ g0 + q * σ₂ := by linarith
  have hMono := ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x) (mem_univ _) (mem_univ _) hArg
  linarith

/-- Comparison against the deterministic $\sigma_{n,t} = 0$ baseline (Section IV-C, `CCOP.tex:478`):
for $\sigma \ge 0$ and $q = F^{-1}(1 - \epsilon) \ge 0$, uncertainty-aware bid bounds dominate
deterministic bounds without uncertainty. -/
theorem riskAwareLmpOfSigma_zero_le {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {q σ : ℝ} (hq : 0 ≤ q) (hσ : 0 ≤ σ) (g0 cShift : ℝ) :
    riskAwareLmpOfSigma C q g0 cShift 0 ≤ riskAwareLmpOfSigma C q g0 cShift σ :=
  monotone_riskAwareLmpOfSigma hConv hDiff hq g0 cShift hσ

/-- **Corollary 1 + Proposition 2 discharge bid-bound bridge (Proposition 2, eqs. (7) &
(17))**: at an interior cleared discharge period `t`, `dischargeBidBound` ($\overline{A}_{s,t}$)
on `PowerNetwork` equals `riskAwareLmpOfSigma` at $\sigma_{n,t}$. -/
theorem dischargeBidBound_eq_riskAwareLmpOfSigma {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε : ℝ} {i : G} {s : S} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals) (hη : 0 < net.η s)
    (hSlack : duals.betaUnder s t = 0 ∧ duals.betaOver s t = 0)
    (hBal : IsPowerBalancedAt (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
      sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t) (n : N) :
    dischargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      riskAwareLmpOfSigma (net.cost i) (invCdf (1 - ε))
        ((∑ n' : N, μ n' t) +
          (∑ n' : N, ({n}ᶜ : Set N).indicator (fun u ↦ invCdf (1 - ε) * σ u t) n') -
          (∑ u : S, (sched.p u t - sched.b u t)) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (congestionCost net duals.omegaUnder duals.omegaOver (net.storageNode s) t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        (σ n t) := by
  rw [corollary_1_dischargeBidBound_eq_riskAwareLmp_at hKKT s t hη hSlack,
    riskAwareLmp_eq_riskAwareLmpOfSigma hKKT hBal hMarg n (net.storageNode s)]

/-- **Corollary 1 + Proposition 2 charge bid-bound bridge (Proposition 2, eqs. (7) &
(17))**: at an interior cleared charge period `t`, `chargeBidBound` ($\overline{B}_{s,t}$)
on `PowerNetwork` equals `riskAwareLmpOfSigma` at $\sigma_{n,t}$. -/
theorem chargeBidBound_eq_riskAwareLmpOfSigma {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε : ℝ} {i : G} {s : S} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals) (hη : 0 < net.η s)
    (hSlack : duals.alphaUnder s t = 0 ∧ duals.alphaOver s t = 0)
    (hBal : IsPowerBalancedAt (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
      sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t) (n : N) :
    chargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      riskAwareLmpOfSigma (net.cost i) (invCdf (1 - ε))
        ((∑ n' : N, μ n' t) +
          (∑ n' : N, ({n}ᶜ : Set N).indicator (fun u ↦ invCdf (1 - ε) * σ u t) n') -
          (∑ u : S, (sched.p u t - sched.b u t)) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (congestionCost net duals.omegaUnder duals.omegaOver (net.storageNode s) t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        (σ n t) := by
  rw [corollary_1_chargeBidBound_eq_riskAwareLmp_at hKKT s t hη hSlack,
    riskAwareLmp_eq_riskAwareLmpOfSigma hKKT hBal hMarg n (net.storageNode s)]

/-- **Proposition 2 exact derivative for `dischargeBidBound` (Proposition 2, Appendix B.2)**:
when a KKT family `duals` on `PowerNetwork` equates `dischargeBidBound` to `riskAwareLmpOfSigma`
along $\sigma_{n,t}$, $\partial \overline{A}_{s,t}/\partial \sigma_{n,t} = C_i''(g_{i,t})
F^{-1}(1 - \epsilon)$. -/
theorem hasDerivAt_dischargeBidBound_of_sigma {G S N L : Type*} {H : ℕ}
    {net : PowerNetwork G S N L} {duals : ℝ → CEDDuals G S N L H}
    {i : G} {s : S} {t : Fin H} {q g0 cShift σ : ℝ}
    (hBridge : ∀ u, dischargeBidBound (net.degCost s) (net.η s) ((duals u).theta s t) =
      riskAwareLmpOfSigma (net.cost i) q g0 cShift u)
    (hC2 : HasDerivAt (deriv (net.cost i)) (deriv (deriv (net.cost i)) (g0 + q * σ))
      (g0 + q * σ)) :
    HasDerivAt (fun u ↦ dischargeBidBound (net.degCost s) (net.η s) ((duals u).theta s t))
      (deriv (deriv (net.cost i)) (g0 + q * σ) * q) σ :=
  (hasDerivAt_riskAwareLmpOfSigma hC2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hBridge)

/-- **Proposition 2 exact derivative for `chargeBidBound` (Proposition 2, Appendix B.2)**:
when a KKT family `duals` on `PowerNetwork` equates `chargeBidBound` to `riskAwareLmpOfSigma`
along $\sigma_{n,t}$, $\partial \overline{B}_{s,t}/\partial \sigma_{n,t} = C_i''(g_{i,t})
F^{-1}(1 - \epsilon)$. -/
theorem hasDerivAt_chargeBidBound_of_sigma {G S N L : Type*} {H : ℕ}
    {net : PowerNetwork G S N L} {duals : ℝ → CEDDuals G S N L H}
    {i : G} {s : S} {t : Fin H} {q g0 cShift σ : ℝ}
    (hBridge : ∀ u, chargeBidBound (net.degCost s) (net.η s) ((duals u).theta s t) =
      riskAwareLmpOfSigma (net.cost i) q g0 cShift u)
    (hC2 : HasDerivAt (deriv (net.cost i)) (deriv (deriv (net.cost i)) (g0 + q * σ))
      (g0 + q * σ)) :
    HasDerivAt (fun u ↦ chargeBidBound (net.degCost s) (net.η s) ((duals u).theta s t))
      (deriv (deriv (net.cost i)) (g0 + q * σ) * q) σ :=
  (hasDerivAt_riskAwareLmpOfSigma hC2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hBridge)

private lemma riskAwareLmp_le_of_demand_le {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} {net : PowerNetwork G S N L}
    {sched₁ sched₂ : OEDSchedule G S H} {duals₁ duals₂ : CEDDuals G S N L H}
    {d₁ d₂ : N → Fin H → ℝ} {i : G} {s : S} {τ : Fin H}
    (hConv : ConvexOn ℝ univ (net.cost i)) (hDiff : Differentiable ℝ (net.cost i))
    (hKKT₁ : IsKKTStationary net sched₁ duals₁) (hKKT₂ : IsKKTStationary net sched₂ duals₂)
    (hBal₁ : IsPowerBalancedAt d₁ sched₁.g sched₁.p sched₁.b τ)
    (hBal₂ : IsPowerBalancedAt d₂ sched₂.g sched₂.p sched₂.b τ)
    (hMarg₁ : IsMarginalGenAt duals₁ i τ) (hMarg₂ : IsMarginalGenAt duals₂ i τ)
    (hDem : ∑ n' : N, d₁ n' τ ≤ ∑ n' : N, d₂ n' τ)
    (hNM : (∑ s' : S, (sched₂.p s' τ - sched₂.b s' τ)) +
        ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched₂.g k τ) j ≤
      (∑ s' : S, (sched₁.p s' τ - sched₁.b s' τ)) +
        ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched₁.g k τ) j)
    (hCg : congestionCost net duals₁.omegaUnder duals₁.omegaOver (net.storageNode s) τ -
        congestionCost net duals₁.omegaUnder duals₁.omegaOver (net.genNode i) τ ≤
      congestionCost net duals₂.omegaUnder duals₂.omegaOver (net.storageNode s) τ -
        congestionCost net duals₂.omegaUnder duals₂.omegaOver (net.genNode i) τ) :
    riskAwareLmp net duals₁ (net.storageNode s) τ ≤
      riskAwareLmp net duals₂ (net.storageNode s) τ := by
  rw [hKKT₁.riskAwareLmp_eq_marginalGenLmp hBal₁ hMarg₁ _,
    hKKT₂.riskAwareLmp_eq_marginalGenLmp hBal₂ hMarg₂ _,
    marginalGenLmp_apply, marginalGenLmp_apply]
  simp only [CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
  have hOut : marginalGenOutput d₁ sched₁.g sched₁.p sched₁.b i τ ≤
      marginalGenOutput d₂ sched₂.g sched₂.p sched₂.b i τ := by
    rw [marginalGenOutput_apply, marginalGenOutput_apply]; linarith
  have hCost := ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x) (mem_univ _) (mem_univ _) hOut
  linarith

/-- **Proposition 2 — Multi-period discharge bid bound increases monotonically with netload
uncertainty (Proposition 2, Appendix B.2)**: substituting eq. (17) into Corollary 1
(eq. (7)), across any nonempty set `T_dis` of interior cleared discharge periods,
$\overline{A}_{s,t}(u) = M_s + (\max_{\tau \in T_{\mathrm{dis}}} \hat{\theta}_{s,\tau}(u))/\eta_s$
is `Monotone` in the uncertainty parameter `u` whenever nodal standard deviations are monotone in
`u`, $F^{-1}(1 - \epsilon) \ge 0$, marginal generator costs are differentiable and convex,
non-marginal/storage offset is antitone, and congestion differential is monotone. -/
theorem proposition_2_monotone_dischargeBidBound {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : ℝ → OEDSchedule G S H)
    (duals : ℝ → CEDDuals G S N L H) (μ : N → Fin H → ℝ) (σ : ℝ → N → Fin H → ℝ)
    (invCdf : ℝ → ℝ) (ε : ℝ) (iGen : Fin H → G) (s : S)
    (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty)
    (hη : 0 < net.η s) (hq : 0 ≤ invCdf (1 - ε))
    (hConv : ∀ τ ∈ T_dis, ConvexOn ℝ univ (net.cost (iGen τ)))
    (hDiff : ∀ τ ∈ T_dis, Differentiable ℝ (net.cost (iGen τ)))
    (hKKT : ∀ u, IsKKTStationary net (sched u) (duals u))
    (hSlack : ∀ u, ∀ τ ∈ T_dis,
      (duals u).betaUnder s τ = 0 ∧ (duals u).betaOver s τ = 0)
    (hBal : ∀ u, ∀ τ ∈ T_dis,
      IsPowerBalancedAt (fun n' v ↦ μ n' v + invCdf (1 - ε) * σ u n' v)
        (sched u).g (sched u).p (sched u).b τ)
    (hMarg : ∀ u, ∀ τ ∈ T_dis, IsMarginalGenAt (duals u) (iGen τ) τ)
    (hσMono : ∀ τ ∈ T_dis, ∀ n', Monotone (fun u ↦ σ u n' τ))
    (hNonMarg : ∀ τ ∈ T_dis, Antitone (fun u ↦
      (∑ s' : S, ((sched u).p s' τ - (sched u).b s' τ)) +
        ∑ j : G, ({iGen τ}ᶜ : Set G).indicator (fun k ↦ (sched u).g k τ) j))
    (hCong : ∀ τ ∈ T_dis, Monotone (fun u ↦
      congestionCost net (duals u).omegaUnder (duals u).omegaOver (net.storageNode s) τ -
        congestionCost net (duals u).omegaUnder (duals u).omegaOver
          (net.genNode (iGen τ)) τ)) :
    Monotone (fun u ↦ dischargeBidBound (net.degCost s) (net.η s)
      (T_dis.sup' hT (fun τ ↦ (duals u).theta s τ))) := by
  intro u₁ u₂ hu; dsimp only
  rw [corollary_1_dischargeBidBound_eq_sup_riskAwareLmp (hKKT u₁) s hη T_dis hT (hSlack u₁),
    corollary_1_dischargeBidBound_eq_sup_riskAwareLmp (hKKT u₂) s hη T_dis hT (hSlack u₂)]
  refine Finset.sup'_le hT _ fun τ hτ ↦
    (riskAwareLmp_le_of_demand_le (hConv τ hτ) (hDiff τ hτ) (hKKT u₁) (hKKT u₂) (hBal u₁ τ hτ)
      (hBal u₂ τ hτ) (hMarg u₁ τ hτ) (hMarg u₂ τ hτ)
      (Finset.sum_le_sum fun n' _ ↦
        add_le_add_right (mul_le_mul_of_nonneg_left (hσMono τ hτ n' hu) hq) (μ n' τ))
      (hNonMarg τ hτ hu) (hCong τ hτ hu)).trans
    (Finset.le_sup' (f := fun v ↦ riskAwareLmp net (duals u₂) (net.storageNode s) v) hτ)

/-- **Proposition 2 — Multi-period charge bid bound increases monotonically with netload
uncertainty (Proposition 2, Appendix B.2)**: substituting eq. (17) into Corollary 1
(eq. (7)), across any nonempty set `T_ch` of interior cleared charge periods,
$\overline{B}_{s,t}(u) = (\min_{\tau \in T_{\mathrm{ch}}} \hat{\theta}_{s,\tau}(u))\eta_s - M_s$
is `Monotone` in the uncertainty parameter `u`. -/
theorem proposition_2_monotone_chargeBidBound {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : ℝ → OEDSchedule G S H)
    (duals : ℝ → CEDDuals G S N L H) (μ : N → Fin H → ℝ) (σ : ℝ → N → Fin H → ℝ)
    (invCdf : ℝ → ℝ) (ε : ℝ) (iGen : Fin H → G) (s : S)
    (T_ch : Finset (Fin H)) (hT : T_ch.Nonempty)
    (hη : 0 < net.η s) (hq : 0 ≤ invCdf (1 - ε))
    (hConv : ∀ τ ∈ T_ch, ConvexOn ℝ univ (net.cost (iGen τ)))
    (hDiff : ∀ τ ∈ T_ch, Differentiable ℝ (net.cost (iGen τ)))
    (hKKT : ∀ u, IsKKTStationary net (sched u) (duals u))
    (hSlack : ∀ u, ∀ τ ∈ T_ch,
      (duals u).alphaUnder s τ = 0 ∧ (duals u).alphaOver s τ = 0)
    (hBal : ∀ u, ∀ τ ∈ T_ch,
      IsPowerBalancedAt (fun n' v ↦ μ n' v + invCdf (1 - ε) * σ u n' v)
        (sched u).g (sched u).p (sched u).b τ)
    (hMarg : ∀ u, ∀ τ ∈ T_ch, IsMarginalGenAt (duals u) (iGen τ) τ)
    (hσMono : ∀ τ ∈ T_ch, ∀ n', Monotone (fun u ↦ σ u n' τ))
    (hNonMarg : ∀ τ ∈ T_ch, Antitone (fun u ↦
      (∑ s' : S, ((sched u).p s' τ - (sched u).b s' τ)) +
        ∑ j : G, ({iGen τ}ᶜ : Set G).indicator (fun k ↦ (sched u).g k τ) j))
    (hCong : ∀ τ ∈ T_ch, Monotone (fun u ↦
      congestionCost net (duals u).omegaUnder (duals u).omegaOver (net.storageNode s) τ -
        congestionCost net (duals u).omegaUnder (duals u).omegaOver
          (net.genNode (iGen τ)) τ)) :
    Monotone (fun u ↦ chargeBidBound (net.degCost s) (net.η s)
      (T_ch.inf' hT (fun τ ↦ (duals u).theta s τ))) := by
  intro u₁ u₂ hu; dsimp only
  rw [corollary_1_chargeBidBound_eq_inf_riskAwareLmp (hKKT u₁) s hη T_ch hT (hSlack u₁),
    corollary_1_chargeBidBound_eq_inf_riskAwareLmp (hKKT u₂) s hη T_ch hT (hSlack u₂)]
  refine Finset.le_inf' hT _ fun τ hτ ↦
    (Finset.inf'_le (f := fun v ↦ riskAwareLmp net (duals u₁) (net.storageNode s) v) hτ).trans
      (riskAwareLmp_le_of_demand_le (hConv τ hτ) (hDiff τ hτ) (hKKT u₁) (hKKT u₂) (hBal u₁ τ hτ)
        (hBal u₂ τ hτ) (hMarg u₁ τ hτ) (hMarg u₂ τ hτ)
        (Finset.sum_le_sum fun n' _ ↦
          add_le_add_right (mul_le_mul_of_nonneg_left (hσMono τ hτ n' hu) hq) (μ n' τ))
        (hNonMarg τ hτ hu) (hCong τ hτ hu))

/-- Risk-aware locational marginal price (and anticipated storage bid bound)
$\widehat{\mathrm{LMP}}_{m,t}(\epsilon) = C_i'(g_0 + \sigma F^{-1}(1 - \epsilon)) +
c_{\mathrm{shift}}$ parameterized by chance-constraint violation tolerance $\epsilon$
(Proposition 3, Appendix B.3 eq. (18)). -/
noncomputable def riskAwareLmpOfEps (C : ℝ → ℝ) (invCdf : ℝ → ℝ) (σ g0 cShift ε : ℝ) : ℝ :=
  deriv C (g0 + σ * invCdf (1 - ε)) + cShift

/-- Function-level unfolding of `riskAwareLmpOfEps`. -/
theorem riskAwareLmpOfEps_def (C invCdf : ℝ → ℝ) (σ g0 cShift : ℝ) :
    riskAwareLmpOfEps C invCdf σ g0 cShift =
      fun ε ↦ deriv C (g0 + σ * invCdf (1 - ε)) + cShift :=
  (rfl)

/-- Pointwise evaluation of `riskAwareLmpOfEps`. -/
@[simp, grind =]
theorem riskAwareLmpOfEps_apply (C invCdf : ℝ → ℝ) (σ g0 cShift ε : ℝ) :
    riskAwareLmpOfEps C invCdf σ g0 cShift ε =
      deriv C (g0 + σ * invCdf (1 - ε)) + cShift :=
  (rfl)

/-- **`PowerNetwork` bridge for Proposition 3**: under binding reformulated power balance
$d^+_{n',t} = \mu_{n',t} + F^{-1}(1 - \epsilon)\sigma_{n',t}$, KKT stationarity, and marginal
generator `i`, `riskAwareLmp` at any bus `m` equals `riskAwareLmpOfEps` evaluated at risk
tolerance $\epsilon$ with total system uncertainty $\sum_n \sigma_{n,t}$. -/
theorem riskAwareLmp_eq_riskAwareLmpOfEps {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε : ℝ} {i : G} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals)
    (hBal : IsPowerBalancedAt (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
      sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t) (m : N) :
    riskAwareLmp net duals m t =
      riskAwareLmpOfEps (net.cost i) invCdf (∑ n : N, σ n t)
        ((∑ n : N, μ n t) - (∑ s : S, (sched.p s t - sched.b s t)) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (congestionCost net duals.omegaUnder duals.omegaOver m t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        ε := by
  rw [hKKT.riskAwareLmp_eq_marginalGenLmp hBal hMarg m, marginalGenLmp_apply,
    riskAwareLmpOfEps_apply]
  simp only [CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
  have hFactor : (∑ n : N, invCdf (1 - ε) * σ n t) = (∑ n : N, σ n t) * invCdf (1 - ε) := by
    rw [← Finset.mul_sum, mul_comm]
  have hArg : marginalGenOutput (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
        sched.g sched.p sched.b i t =
      (∑ n : N, μ n t) - (∑ s : S, (sched.p s t - sched.b s t)) -
        (∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j) +
        (∑ n : N, σ n t) * invCdf (1 - ε) := by
    rw [marginalGenOutput_apply, Finset.sum_add_distrib, hFactor]
    ring
  rw [hArg]
  ring

/-- Exact derivative of the risk-aware LMP and storage bid bounds with respect to violation
tolerance $\epsilon$ (eq. (18)):
$\partial \widehat{\mathrm{LMP}}_{m,t}/\partial \epsilon =
-C_i''(g_{i,t}) \sigma (F^{-1})'(1 - \epsilon)$. -/
theorem hasDerivAt_riskAwareLmpOfEps {C invCdf : ℝ → ℝ} {σ g0 cShift ε q' : ℝ}
    (hC2 : HasDerivAt (deriv C) (deriv (deriv C) (g0 + σ * invCdf (1 - ε)))
      (g0 + σ * invCdf (1 - ε)))
    (hQ : HasDerivAt invCdf q' (1 - ε)) :
    HasDerivAt (riskAwareLmpOfEps C invCdf σ g0 cShift)
      (-deriv (deriv C) (g0 + σ * invCdf (1 - ε)) * (σ * q')) ε := by
  rw [riskAwareLmpOfEps_def]
  have hU : HasDerivAt (fun e : ℝ ↦ 1 - e) (-1) ε := by
    simpa using (hasDerivAt_id ε).const_sub (1 : ℝ)
  have hQComp : HasDerivAt (fun e : ℝ ↦ invCdf (1 - e)) (q' * -1) ε := hQ.comp ε hU
  have hArg : HasDerivAt (fun e : ℝ ↦ g0 + σ * invCdf (1 - e)) (σ * (q' * -1)) ε :=
    (hQComp.const_mul σ).const_add g0
  have hComp := (hC2.comp ε hArg).add_const cShift
  exact hComp.congr_deriv (by ring)

/-- Nonpositivity of $\partial \widehat{\mathrm{LMP}}_{m,t}/\partial \epsilon =
-C_i''(g_{i,t}) \sigma (F^{-1})'(1 - \epsilon)$ when $C_i''(g_{i,t}) \ge 0$, $\sigma \ge 0$,
and $(F^{-1})'(1 - \epsilon) \ge 0$ (Proposition 3). -/
theorem deriv_riskAwareLmpOfEps_nonpos {C : ℝ → ℝ} {g σ q' : ℝ}
    (hC2 : 0 ≤ deriv (deriv C) g) (hσ : 0 ≤ σ) (hq' : 0 ≤ q') :
    -deriv (deriv C) g * (σ * q') ≤ 0 := by
  have hProd : 0 ≤ deriv (deriv C) g * (σ * q') := mul_nonneg hC2 (mul_nonneg hσ hq')
  linarith

/-- Global antitone decrease of the risk-aware LMP and storage bid bounds in violation tolerance
$\epsilon$ on any set `s` where $\epsilon \mapsto F^{-1}(1 - \epsilon)$ is antitone, provided $C$
is differentiable and convex and $\sigma \ge 0$ (Proposition 3). -/
theorem antitoneOn_riskAwareLmpOfEps {C invCdf : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {σ : ℝ} (hσ : 0 ≤ σ) (g0 cShift : ℝ) {s : Set ℝ}
    (hAntiQ : AntitoneOn (fun ε ↦ invCdf (1 - ε)) s) :
    AntitoneOn (riskAwareLmpOfEps C invCdf σ g0 cShift) s := by
  intro ε₁ hε₁ ε₂ hε₂ hε
  simp only [riskAwareLmpOfEps_apply]
  have hMul : σ * invCdf (1 - ε₂) ≤ σ * invCdf (1 - ε₁) :=
    mul_le_mul_of_nonneg_left (hAntiQ hε₁ hε₂ hε) hσ
  have hArg : g0 + σ * invCdf (1 - ε₂) ≤ g0 + σ * invCdf (1 - ε₁) := by linarith
  have hMono := ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x) (mem_univ _) (mem_univ _) hArg
  linarith

/-- Proposition 3 specialized to the standard normal quantile model on $\epsilon \in (0, 1)$. -/
theorem antitoneOn_riskAwareLmpOfEps_gaussian {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {σ : ℝ} (hσ : 0 ≤ σ) (g0 cShift : ℝ) :
    AntitoneOn
      (riskAwareLmpOfEps C
        (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)))
        σ g0 cShift)
      (Ioo 0 1) := by
  refine antitoneOn_riskAwareLmpOfEps hConv hDiff hσ g0 cShift ?_
  simpa only [gaussianUpperQuantile_def] using antitoneOn_gaussianUpperQuantile

/-- Proposition 3 specialized to Cantelli's No Assumption (NA) quantile bound on
$\epsilon \in (0, 1]$. -/
theorem antitoneOn_riskAwareLmpOfEps_cantelli {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {σ : ℝ} (hσ : 0 ≤ σ) (g0 cShift : ℝ) :
    AntitoneOn
      (riskAwareLmpOfEps C (fun u ↦ ProbabilityTheory.cantelliQuantileBound (1 - u)) σ g0 cShift)
      (Ioc 0 1) := by
  refine antitoneOn_riskAwareLmpOfEps hConv hDiff hσ g0 cShift ?_
  simpa only [sub_sub_cancel] using ProbabilityTheory.cantelliQuantileBound_antitoneOn

/-- Proposition 3 specialized to the Symmetric Chebyshev (S) quantile bound on
$\epsilon \in (0, 1]$. -/
theorem antitoneOn_riskAwareLmpOfEps_symmetricChebyshev {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {σ : ℝ} (hσ : 0 ≤ σ) (g0 cShift : ℝ) :
    AntitoneOn
      (riskAwareLmpOfEps C (fun u ↦ ProbabilityTheory.symmetricChebyshevQuantileBound (1 - u))
        σ g0 cShift)
      (Ioc 0 1) := by
  refine antitoneOn_riskAwareLmpOfEps hConv hDiff hσ g0 cShift ?_
  simpa only [sub_sub_cancel] using ProbabilityTheory.symmetricChebyshevQuantileBound_antitoneOn

/-- Proposition 3 specialized to the Unimodal Vysochanskij–Petunin (U) quantile bound on
$\epsilon \in (0, 1]$. -/
theorem antitoneOn_riskAwareLmpOfEps_unimodal {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {σ : ℝ} (hσ : 0 ≤ σ) (g0 cShift : ℝ) :
    AntitoneOn
      (riskAwareLmpOfEps C (fun u ↦ ProbabilityTheory.unimodalQuantileBound (1 - u)) σ g0 cShift)
      (Ioc 0 1) := by
  refine antitoneOn_riskAwareLmpOfEps hConv hDiff hσ g0 cShift ?_
  simpa only [sub_sub_cancel] using ProbabilityTheory.unimodalQuantileBound_antitoneOn

/-- Proposition 3 specialized to Gauss's Symmetric & Unimodal (SU) quantile bound on
$\epsilon \in (0, 1]$. -/
theorem antitoneOn_riskAwareLmpOfEps_symmetricUnimodal {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {σ : ℝ} (hσ : 0 ≤ σ) (g0 cShift : ℝ) :
    AntitoneOn
      (riskAwareLmpOfEps C (fun u ↦ ProbabilityTheory.symmetricUnimodalQuantileBound (1 - u))
        σ g0 cShift)
      (Ioc 0 1) := by
  refine antitoneOn_riskAwareLmpOfEps hConv hDiff hσ g0 cShift ?_
  simpa only [sub_sub_cancel] using ProbabilityTheory.symmetricUnimodalQuantileBound_antitoneOn

/-- Proposition 3 specialized to the three-parameter Versatile distribution quantile on
$\epsilon \in (0, 1)$ for $a > 0$, $b > 0$, and $\sigma \ge 0$. -/
theorem antitoneOn_riskAwareLmpOfEps_versatile {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C)
    (hDiff : Differentiable ℝ C) {a b c σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ)
    (g0 cShift : ℝ) :
    AntitoneOn (riskAwareLmpOfEps C (ProbabilityTheory.versatileQuantile a b c) σ g0 cShift)
      (Ioo 0 1) :=
  antitoneOn_riskAwareLmpOfEps hConv hDiff hσ g0 cShift
    (ProbabilityTheory.antitoneOn_versatileQuantile_one_sub ha hb)

/-- **Corollary 1 + Proposition 3 discharge bid-bound bridge (Proposition 3, eqs. (7) &
(18))**: at an interior cleared discharge period `t`, `dischargeBidBound` ($\overline{A}_{s,t}$)
on `PowerNetwork` equals `riskAwareLmpOfEps` evaluated at $\epsilon$. -/
theorem dischargeBidBound_eq_riskAwareLmpOfEps {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε : ℝ} {i : G} {s : S} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals) (hη : 0 < net.η s)
    (hSlack : duals.betaUnder s t = 0 ∧ duals.betaOver s t = 0)
    (hBal : IsPowerBalancedAt (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
      sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t) :
    dischargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      riskAwareLmpOfEps (net.cost i) invCdf (∑ n : N, σ n t)
        ((∑ n : N, μ n t) - (∑ u : S, (sched.p u t - sched.b u t)) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (congestionCost net duals.omegaUnder duals.omegaOver (net.storageNode s) t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        ε := by
  rw [corollary_1_dischargeBidBound_eq_riskAwareLmp_at hKKT s t hη hSlack,
    riskAwareLmp_eq_riskAwareLmpOfEps hKKT hBal hMarg (net.storageNode s)]

/-- **Corollary 1 + Proposition 3 charge bid-bound bridge (Proposition 3, eqs. (7) &
(18))**: at an interior cleared charge period `t`, `chargeBidBound` ($\overline{B}_{s,t}$)
on `PowerNetwork` equals `riskAwareLmpOfEps` evaluated at $\epsilon$. -/
theorem chargeBidBound_eq_riskAwareLmpOfEps {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε : ℝ} {i : G} {s : S} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals) (hη : 0 < net.η s)
    (hSlack : duals.alphaUnder s t = 0 ∧ duals.alphaOver s t = 0)
    (hBal : IsPowerBalancedAt (fun n' τ ↦ μ n' τ + invCdf (1 - ε) * σ n' τ)
      sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t) :
    chargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      riskAwareLmpOfEps (net.cost i) invCdf (∑ n : N, σ n t)
        ((∑ n : N, μ n t) - (∑ u : S, (sched.p u t - sched.b u t)) -
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ sched.g k t) j)
        (congestionCost net duals.omegaUnder duals.omegaOver (net.storageNode s) t -
          congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t)
        ε := by
  rw [corollary_1_chargeBidBound_eq_riskAwareLmp_at hKKT s t hη hSlack,
    riskAwareLmp_eq_riskAwareLmpOfEps hKKT hBal hMarg (net.storageNode s)]

/-- **Proposition 3 exact derivative for `dischargeBidBound` (Proposition 3, Appendix B.3)**:
when a KKT family `duals` on `PowerNetwork` equates `dischargeBidBound` to `riskAwareLmpOfEps`
along $\epsilon$, $\partial \overline{A}_{s,t}/\partial \epsilon = -C_i''(g_{i,t})\sigma
(F^{-1})'(1 - \epsilon)$. -/
theorem hasDerivAt_dischargeBidBound_of_eps {G S N L : Type*} {H : ℕ}
    {net : PowerNetwork G S N L} {duals : ℝ → CEDDuals G S N L H}
    {invCdf : ℝ → ℝ} {i : G} {s : S} {t : Fin H} {σ g0 cShift ε q' : ℝ}
    (hBridge : ∀ e, dischargeBidBound (net.degCost s) (net.η s) ((duals e).theta s t) =
      riskAwareLmpOfEps (net.cost i) invCdf σ g0 cShift e)
    (hC2 : HasDerivAt (deriv (net.cost i))
      (deriv (deriv (net.cost i)) (g0 + σ * invCdf (1 - ε))) (g0 + σ * invCdf (1 - ε)))
    (hQ : HasDerivAt invCdf q' (1 - ε)) :
    HasDerivAt (fun e ↦ dischargeBidBound (net.degCost s) (net.η s) ((duals e).theta s t))
      (-deriv (deriv (net.cost i)) (g0 + σ * invCdf (1 - ε)) * (σ * q')) ε :=
  (hasDerivAt_riskAwareLmpOfEps hC2 hQ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hBridge)

/-- **Proposition 3 exact derivative for `chargeBidBound` (Proposition 3, Appendix B.3)**:
when a KKT family `duals` on `PowerNetwork` equates `chargeBidBound` to `riskAwareLmpOfEps`
along $\epsilon$, $\partial \overline{B}_{s,t}/\partial \epsilon = -C_i''(g_{i,t})\sigma
(F^{-1})'(1 - \epsilon)$. -/
theorem hasDerivAt_chargeBidBound_of_eps {G S N L : Type*} {H : ℕ}
    {net : PowerNetwork G S N L} {duals : ℝ → CEDDuals G S N L H}
    {invCdf : ℝ → ℝ} {i : G} {s : S} {t : Fin H} {σ g0 cShift ε q' : ℝ}
    (hBridge : ∀ e, chargeBidBound (net.degCost s) (net.η s) ((duals e).theta s t) =
      riskAwareLmpOfEps (net.cost i) invCdf σ g0 cShift e)
    (hC2 : HasDerivAt (deriv (net.cost i))
      (deriv (deriv (net.cost i)) (g0 + σ * invCdf (1 - ε))) (g0 + σ * invCdf (1 - ε)))
    (hQ : HasDerivAt invCdf q' (1 - ε)) :
    HasDerivAt (fun e ↦ chargeBidBound (net.degCost s) (net.η s) ((duals e).theta s t))
      (-deriv (deriv (net.cost i)) (g0 + σ * invCdf (1 - ε)) * (σ * q')) ε :=
  (hasDerivAt_riskAwareLmpOfEps hC2 hQ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hBridge)

/-- **Proposition 3 — Multi-period discharge bid bound decreases monotonically with risk tolerance
$\epsilon$ (Proposition 3, Appendix B.3)**: substituting eq. (18) into Corollary 1
(eq. (7)), across any nonempty set `T_dis` of interior cleared discharge periods,
$\overline{A}_{s,t}(\epsilon) = M_s + (\max_{\tau \in T_{\mathrm{dis}}} \hat{\theta}_{s,\tau}
(\epsilon))/\eta_s$ is `AntitoneOn` any risk domain `E` on which $\epsilon \mapsto F^{-1}(1 -
\epsilon)$ is antitone. -/
theorem proposition_3_antitoneOn_dischargeBidBound {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : ℝ → OEDSchedule G S H)
    (duals : ℝ → CEDDuals G S N L H) (μ σ : N → Fin H → ℝ)
    (invCdf : ℝ → ℝ) (iGen : Fin H → G) (s : S)
    (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty) (E : Set ℝ)
    (hη : 0 < net.η s) (hAntiQ : AntitoneOn (fun ε ↦ invCdf (1 - ε)) E)
    (hσ : ∀ τ ∈ T_dis, ∀ n', 0 ≤ σ n' τ)
    (hConv : ∀ τ ∈ T_dis, ConvexOn ℝ univ (net.cost (iGen τ)))
    (hDiff : ∀ τ ∈ T_dis, Differentiable ℝ (net.cost (iGen τ)))
    (hKKT : ∀ ε ∈ E, IsKKTStationary net (sched ε) (duals ε))
    (hSlack : ∀ ε ∈ E, ∀ τ ∈ T_dis,
      (duals ε).betaUnder s τ = 0 ∧ (duals ε).betaOver s τ = 0)
    (hBal : ∀ ε ∈ E, ∀ τ ∈ T_dis,
      IsPowerBalancedAt (fun n' v ↦ μ n' v + invCdf (1 - ε) * σ n' v)
        (sched ε).g (sched ε).p (sched ε).b τ)
    (hMarg : ∀ ε ∈ E, ∀ τ ∈ T_dis, IsMarginalGenAt (duals ε) (iGen τ) τ)
    (hNonMarg : ∀ τ ∈ T_dis, MonotoneOn (fun ε ↦
      (∑ s' : S, ((sched ε).p s' τ - (sched ε).b s' τ)) +
        ∑ j : G, ({iGen τ}ᶜ : Set G).indicator (fun k ↦ (sched ε).g k τ) j) E)
    (hCong : ∀ τ ∈ T_dis, AntitoneOn (fun ε ↦
      congestionCost net (duals ε).omegaUnder (duals ε).omegaOver (net.storageNode s) τ -
        congestionCost net (duals ε).omegaUnder (duals ε).omegaOver
          (net.genNode (iGen τ)) τ) E) :
    AntitoneOn (fun ε ↦ dischargeBidBound (net.degCost s) (net.η s)
      (T_dis.sup' hT (fun τ ↦ (duals ε).theta s τ))) E := by
  intro ε₁ hε₁ ε₂ hε₂ hε; dsimp only
  rw [corollary_1_dischargeBidBound_eq_sup_riskAwareLmp (hKKT ε₂ hε₂) s hη T_dis hT
      (hSlack ε₂ hε₂),
    corollary_1_dischargeBidBound_eq_sup_riskAwareLmp (hKKT ε₁ hε₁) s hη T_dis hT
      (hSlack ε₁ hε₁)]
  refine Finset.sup'_le hT _ fun τ hτ ↦
    (riskAwareLmp_le_of_demand_le (hConv τ hτ) (hDiff τ hτ) (hKKT ε₂ hε₂) (hKKT ε₁ hε₁)
      (hBal ε₂ hε₂ τ hτ) (hBal ε₁ hε₁ τ hτ) (hMarg ε₂ hε₂ τ hτ) (hMarg ε₁ hε₁ τ hτ)
      (Finset.sum_le_sum fun n' _ ↦
        add_le_add_right (mul_le_mul_of_nonneg_right (hAntiQ hε₁ hε₂ hε) (hσ τ hτ n')) (μ n' τ))
      (hNonMarg τ hτ hε₁ hε₂ hε) (hCong τ hτ hε₁ hε₂ hε)).trans
    (Finset.le_sup' (f := fun v ↦ riskAwareLmp net (duals ε₁) (net.storageNode s) v) hτ)

/-- **Proposition 3 — Multi-period charge bid bound decreases monotonically with risk tolerance
$\epsilon$ (Proposition 3, Appendix B.3)**: substituting eq. (18) into Corollary 1
(eq. (7)), across any nonempty set `T_ch` of interior cleared charge periods,
$\overline{B}_{s,t}(\epsilon) = (\min_{\tau \in T_{\mathrm{ch}}} \hat{\theta}_{s,\tau}(\epsilon))
\eta_s - M_s$ is `AntitoneOn` any risk domain `E` on which $\epsilon \mapsto F^{-1}(1 - \epsilon)$
is antitone. -/
theorem proposition_3_antitoneOn_chargeBidBound {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : ℝ → OEDSchedule G S H)
    (duals : ℝ → CEDDuals G S N L H) (μ σ : N → Fin H → ℝ)
    (invCdf : ℝ → ℝ) (iGen : Fin H → G) (s : S)
    (T_ch : Finset (Fin H)) (hT : T_ch.Nonempty) (E : Set ℝ)
    (hη : 0 < net.η s) (hAntiQ : AntitoneOn (fun ε ↦ invCdf (1 - ε)) E)
    (hσ : ∀ τ ∈ T_ch, ∀ n', 0 ≤ σ n' τ)
    (hConv : ∀ τ ∈ T_ch, ConvexOn ℝ univ (net.cost (iGen τ)))
    (hDiff : ∀ τ ∈ T_ch, Differentiable ℝ (net.cost (iGen τ)))
    (hKKT : ∀ ε ∈ E, IsKKTStationary net (sched ε) (duals ε))
    (hSlack : ∀ ε ∈ E, ∀ τ ∈ T_ch,
      (duals ε).alphaUnder s τ = 0 ∧ (duals ε).alphaOver s τ = 0)
    (hBal : ∀ ε ∈ E, ∀ τ ∈ T_ch,
      IsPowerBalancedAt (fun n' v ↦ μ n' v + invCdf (1 - ε) * σ n' v)
        (sched ε).g (sched ε).p (sched ε).b τ)
    (hMarg : ∀ ε ∈ E, ∀ τ ∈ T_ch, IsMarginalGenAt (duals ε) (iGen τ) τ)
    (hNonMarg : ∀ τ ∈ T_ch, MonotoneOn (fun ε ↦
      (∑ s' : S, ((sched ε).p s' τ - (sched ε).b s' τ)) +
        ∑ j : G, ({iGen τ}ᶜ : Set G).indicator (fun k ↦ (sched ε).g k τ) j) E)
    (hCong : ∀ τ ∈ T_ch, AntitoneOn (fun ε ↦
      congestionCost net (duals ε).omegaUnder (duals ε).omegaOver (net.storageNode s) τ -
        congestionCost net (duals ε).omegaUnder (duals ε).omegaOver
          (net.genNode (iGen τ)) τ) E) :
    AntitoneOn (fun ε ↦ chargeBidBound (net.degCost s) (net.η s)
      (T_ch.inf' hT (fun τ ↦ (duals ε).theta s τ))) E := by
  intro ε₁ hε₁ ε₂ hε₂ hε; dsimp only
  rw [corollary_1_chargeBidBound_eq_inf_riskAwareLmp (hKKT ε₂ hε₂) s hη T_ch hT (hSlack ε₂ hε₂),
    corollary_1_chargeBidBound_eq_inf_riskAwareLmp (hKKT ε₁ hε₁) s hη T_ch hT (hSlack ε₁ hε₁)]
  refine Finset.le_inf' hT _ fun τ hτ ↦
    (Finset.inf'_le (f := fun v ↦ riskAwareLmp net (duals ε₂) (net.storageNode s) v) hτ).trans
      (riskAwareLmp_le_of_demand_le (hConv τ hτ) (hDiff τ hτ) (hKKT ε₂ hε₂) (hKKT ε₁ hε₁)
        (hBal ε₂ hε₂ τ hτ) (hBal ε₁ hε₁ τ hτ) (hMarg ε₂ hε₂ τ hτ) (hMarg ε₁ hε₁ τ hτ)
        (Finset.sum_le_sum fun n' _ ↦
          add_le_add_right (mul_le_mul_of_nonneg_right (hAntiQ hε₁ hε₂ hε) (hσ τ hτ n')) (μ n' τ))
        (hNonMarg τ hτ hε₁ hε₂ hε) (hCong τ hτ hε₁ hε₂ hε))

/-! ### Appendix C & Section V-A: Bellman Recursion, Economic Withholding, and Bid Capping -/

/-- Single-stage Bellman reward $\lambda_t(p_{s,t} - b_{s,t}) - M_s(p_{s,t} + b_{s,t}) +
V_{s,t}(e_{s,t})$ (eq. (19)). -/
def bellmanStageReward (lam M : ℝ) (V : ℝ → ℝ) (p b eNext : ℝ) : ℝ :=
  lam * (p - b) - M * (p + b) + V eNext

/-- Function-level unfolding of `bellmanStageReward`. -/
theorem bellmanStageReward_def (lam M : ℝ) (V : ℝ → ℝ) :
    bellmanStageReward lam M V = fun p b eNext ↦ lam * (p - b) - M * (p + b) + V eNext := (rfl)

/-- Pointwise evaluation of `bellmanStageReward`. -/
@[simp, grind =]
theorem bellmanStageReward_apply (lam M : ℝ) (V : ℝ → ℝ) (p b eNext : ℝ) :
    bellmanStageReward lam M V p b eNext = lam * (p - b) - M * (p + b) + V eNext := (rfl)

/-- Feasible stage rewards achievable from `ePrev` (eq. (19)). -/
def bellmanFeasibleRewards (M η pMax eMin eMax : ℝ) (V : ℝ → ℝ) (lam ePrev : ℝ) : Set ℝ :=
  {val : ℝ | ∃ p b eNext : ℝ, 0 ≤ b ∧ b ≤ pMax ∧ 0 ≤ p ∧ p ≤ pMax ∧ b * p = 0 ∧
    eMin ≤ eNext ∧ eNext ≤ eMax ∧ eNext - ePrev = -p / η + b * η ∧
    val = bellmanStageReward lam M V p b eNext}

/-- Unfolding identity for `bellmanFeasibleRewards`. -/
theorem bellmanFeasibleRewards_def (M η pMax eMin eMax : ℝ) (V : ℝ → ℝ) (lam ePrev : ℝ) :
    bellmanFeasibleRewards M η pMax eMin eMax V lam ePrev =
      {val : ℝ | ∃ p b eNext : ℝ, 0 ≤ b ∧ b ≤ pMax ∧ 0 ≤ p ∧ p ≤ pMax ∧ b * p = 0 ∧
        eMin ≤ eNext ∧ eNext ≤ eMax ∧ eNext - ePrev = -p / η + b * η ∧
        val = bellmanStageReward lam M V p b eNext} := (rfl)

/-- Idle action $(0, 0, e_{\mathrm{prev}})$ witnesses nonemptiness of `bellmanFeasibleRewards`. -/
theorem nonempty_bellmanFeasibleRewards {M η pMax eMin eMax : ℝ} {V : ℝ → ℝ} {lam ePrev : ℝ}
    (hp : 0 ≤ pMax) (heMin : eMin ≤ ePrev) (heMax : ePrev ≤ eMax) :
    (bellmanFeasibleRewards M η pMax eMin eMax V lam ePrev).Nonempty :=
  ⟨V ePrev, 0, 0, ePrev, le_rfl, hp, le_rfl, hp, mul_zero 0, heMin, heMax, by simp,
    by simp [bellmanStageReward_apply]⟩

/-- Continuity of $V$ on $[e_{\min}, e_{\max}]$ implies `BddAbove` for `bellmanFeasibleRewards`. -/
theorem bddAbove_bellmanFeasibleRewards_of_continuousOn {M η pMax eMin eMax : ℝ} {V : ℝ → ℝ}
    (hCont : ContinuousOn V (Icc eMin eMax)) (lam ePrev : ℝ) :
    BddAbove (bellmanFeasibleRewards M η pMax eMin eMax V lam ePrev) := by
  obtain ⟨cV, hcV⟩ := (isCompact_Icc.image_of_continuousOn hCont).bddAbove
  refine ⟨(|lam| + |M|) * (2 * |pMax|) + cV, ?_⟩
  rintro _ ⟨p, b, eNext, hb0, hbMax, hp0, hpMax, _, heMin, heMax, _, rfl⟩
  have hV : V eNext ≤ cV := hcV ⟨eNext, ⟨heMin, heMax⟩, rfl⟩
  have h1 : lam * (p - b) ≤ |lam| * (2 * |pMax|) := (le_abs_self _).trans
    ((abs_mul lam (p - b)).le.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [le_abs_self pMax], by linarith [le_abs_self pMax]⟩)
      (abs_nonneg lam)))
  have h2 : -(M * (p + b)) ≤ |M| * (2 * |pMax|) := (neg_le_abs _).trans
    ((abs_mul M (p + b)).le.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [le_abs_self pMax], by linarith [le_abs_self pMax]⟩)
      (abs_nonneg M)))
  rw [bellmanStageReward_apply]; linarith

/-- Bellman value-to-go maximization step $Q_{s,t-1}(e_{s,t-1})$ (eq. (19)). -/
noncomputable def bellmanValueStep (M η pMax eMin eMax : ℝ) (V : ℝ → ℝ) (lam ePrev : ℝ) : ℝ :=
  sSup (bellmanFeasibleRewards M η pMax eMin eMax V lam ePrev)

/-- Unfolding identity for `bellmanValueStep`. -/
theorem bellmanValueStep_def (M η pMax eMin eMax : ℝ) (V : ℝ → ℝ) (lam ePrev : ℝ) :
    bellmanValueStep M η pMax eMin eMax V lam ePrev =
      sSup (bellmanFeasibleRewards M η pMax eMin eMax V lam ePrev) := (rfl)

/-- Staying idle achieves at least $V_{s,t}(e_{s,t-1})$ in `bellmanValueStep`. -/
theorem le_bellmanValueStep_of_continuousOn {M η pMax eMin eMax : ℝ} {V : ℝ → ℝ}
    (hCont : ContinuousOn V (Icc eMin eMax)) {lam ePrev : ℝ}
    (hp : 0 ≤ pMax) (heMin : eMin ≤ ePrev) (heMax : ePrev ≤ eMax) :
    V ePrev ≤ bellmanValueStep M η pMax eMin eMax V lam ePrev :=
  le_csSup (bddAbove_bellmanFeasibleRewards_of_continuousOn hCont lam ePrev)
    ⟨0, 0, ePrev, le_rfl, hp, le_rfl, hp, mul_zero 0, heMin, heMax, by simp,
      by simp [bellmanStageReward_apply]⟩

/-- Expected Bellman continuation value $V_{s,t}(e_{s,t-1}) = \mathbb{E}[Q_{s,t-1}(e_{s,t-1})]$
(eq. (19)). -/
noncomputable def bellmanExpectedValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M η pMax eMin eMax : ℝ) (V : ℝ → ℝ) (lam : Ω → ℝ) (ePrev : ℝ) : ℝ :=
  ∫ ω, bellmanValueStep M η pMax eMin eMax V (lam ω) ePrev ∂P

/-- Unfolding identity for `bellmanExpectedValue`. -/
theorem bellmanExpectedValue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M η pMax eMin eMax : ℝ) (V : ℝ → ℝ) (lam : Ω → ℝ) (ePrev : ℝ) :
    bellmanExpectedValue P M η pMax eMin eMax V lam ePrev =
      ∫ ω, bellmanValueStep M η pMax eMin eMax V (lam ω) ePrev ∂P := (rfl)

/-- Economic withholding discharge bid curve (eq. (20a)). -/
noncomputable def withholdingDischargeBid (M η : ℝ) (v : ℝ → ℝ) (ePrev p : ℝ) : ℝ :=
  M + v (ePrev - p / η) / η

/-- Pointwise evaluation of `withholdingDischargeBid`. -/
@[simp, grind =]
theorem withholdingDischargeBid_apply (M η : ℝ) (v : ℝ → ℝ) (ePrev p : ℝ) :
    withholdingDischargeBid M η v ePrev p = M + v (ePrev - p / η) / η := (rfl)

/-- Economic withholding charge bid curve (eq. (20b)). -/
def withholdingChargeBid (M η : ℝ) (v : ℝ → ℝ) (ePrev b : ℝ) : ℝ := η * v (ePrev + b * η) - M

/-- Pointwise evaluation of `withholdingChargeBid`. -/
@[simp, grind =]
theorem withholdingChargeBid_apply (M η : ℝ) (v : ℝ → ℝ) (ePrev b : ℝ) :
    withholdingChargeBid M η v ePrev b = η * v (ePrev + b * η) - M := (rfl)

/-- At $p = 0$, `withholdingDischargeBid` reduces to `hindsightDischargeCost`. -/
theorem withholdingDischargeBid_zero (M η : ℝ) (v : ℝ → ℝ) (ePrev : ℝ) :
    withholdingDischargeBid M η v ePrev 0 = hindsightDischargeCost M η (v ePrev) := by
  simp [withholdingDischargeBid_apply, hindsightDischargeCost_apply]

/-- At $b = 0$, `withholdingChargeBid` reduces to `hindsightChargeCost`. -/
theorem withholdingChargeBid_zero (M η : ℝ) (v : ℝ → ℝ) (ePrev : ℝ) :
    withholdingChargeBid M η v ePrev 0 = hindsightChargeCost M η (v ePrev) := by
  simp [withholdingChargeBid_apply, hindsightChargeCost_apply, mul_comm]

/-- For antitone $v$ and $\eta > 0$, `withholdingDischargeBid` is `Monotone` in $p$. -/
theorem monotone_withholdingDischargeBid {M η : ℝ} (hη : 0 < η) {v : ℝ → ℝ}
    (hv : Antitone v) (ePrev : ℝ) : Monotone (withholdingDischargeBid M η v ePrev) := by
  intro p₁ p₂ hp; simp only [withholdingDischargeBid_apply]
  linarith [div_le_div_of_nonneg_right (hv (sub_le_sub_left
    (div_le_div_of_nonneg_right hp hη.le) ePrev)) hη.le]

/-- For antitone subderivative $v$ and $\eta > 0$, `withholdingChargeBid` is `Antitone` in $b$. -/
theorem antitone_withholdingChargeBid {M η : ℝ} (hη : 0 < η) {v : ℝ → ℝ}
    (hv : Antitone v) (ePrev : ℝ) : Antitone (withholdingChargeBid M η v ePrev) := by
  intro b₁ b₂ hb; simp only [withholdingChargeBid_apply]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hv (add_le_add_right
    (mul_le_mul_of_nonneg_right hb hη.le) ePrev)) hη.le) M

/-- Capped discharge offer $\min(A_{s,t}, \overline{A}_{s,t})$ (Section V-A, step 3-d). -/
def cappedDischargeBid (bidA aMax : ℝ) : ℝ := min bidA aMax

/-- Pointwise evaluation of `cappedDischargeBid`. -/
@[simp, grind =] theorem cappedDischargeBid_apply (bidA aMax : ℝ) :
    cappedDischargeBid bidA aMax = min bidA aMax := (rfl)

/-- Capped charge bid $\min(B_{s,t}, \overline{B}_{s,t})$ (Section V-A, step 3-d). -/
def cappedChargeBid (bidB bMax : ℝ) : ℝ := min bidB bMax

/-- Pointwise evaluation of `cappedChargeBid`. -/
@[simp, grind =] theorem cappedChargeBid_apply (bidB bMax : ℝ) :
    cappedChargeBid bidB bMax = min bidB bMax := (rfl)

/-- The capped discharge offer never exceeds $\overline{A}_{s,t}$. -/
theorem cappedDischargeBid_le_bound (bidA aMax : ℝ) : cappedDischargeBid bidA aMax ≤ aMax :=
  min_le_right bidA aMax
/-- When $A_{s,t} \le \overline{A}_{s,t}$, bid capping leaves the offer unchanged. -/
theorem cappedDischargeBid_eq_self_of_le {bidA aMax : ℝ} (h : bidA ≤ aMax) :
    cappedDischargeBid bidA aMax = bidA := min_eq_left h
/-- The capped charge bid never exceeds $\overline{B}_{s,t}$. -/
theorem cappedChargeBid_le_bound (bidB bMax : ℝ) : cappedChargeBid bidB bMax ≤ bMax :=
  min_le_right bidB bMax
/-- When $B_{s,t} \le \overline{B}_{s,t}$, bid capping leaves the bid unchanged. -/
theorem cappedChargeBid_eq_self_of_le {bidB bMax : ℝ} (h : bidB ≤ bMax) :
    cappedChargeBid bidB bMax = bidB := min_eq_left h

/-! ### Concrete Intended-Domain Witness for Propositions 1–3 and Appendix C -/

private noncomputable def sensQuadCost (g : ℝ) : ℝ := g ^ 2 + 10 * g
private lemma hasDerivAt_sensQuadCost (g : ℝ) : HasDerivAt sensQuadCost (2 * g + 10) g :=
  (by simpa using hasDerivAt_pow 2 g : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * g) g).add
    (by simpa using (hasDerivAt_id g).const_mul (10 : ℝ))
private lemma deriv_sensQuadCost (g : ℝ) : deriv sensQuadCost g = 2 * g + 10 :=
  (hasDerivAt_sensQuadCost g).deriv
private lemma hasDerivAt_deriv_sensQuadCost (g : ℝ) : HasDerivAt (deriv sensQuadCost) 2 g := by
  rw [show deriv sensQuadCost = fun x : ℝ ↦ 2 * x + 10 from funext deriv_sensQuadCost]
  simpa using ((hasDerivAt_id g).const_mul (2 : ℝ)).add_const (10 : ℝ)
private lemma strictConvexOn_sensQuadCost : StrictConvexOn ℝ univ sensQuadCost := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩; obtain rfl : b = 1 - a := by linarith
  have hSq : 0 < a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  simp only [sensQuadCost, smul_eq_mul]
  linarith [show a * (x ^ 2 + 10 * x) + (1 - a) * (y ^ 2 + 10 * y) -
      ((a * x + (1 - a) * y) ^ 2 + 10 * (a * x + (1 - a) * y)) =
      a * (1 - a) * (x - y) ^ 2 by ring]
private lemma convexOn_sensQuadCost : ConvexOn ℝ univ sensQuadCost :=
  strictConvexOn_sensQuadCost.convexOn
private lemma differentiable_sensQuadCost : Differentiable ℝ sensQuadCost :=
  fun x ↦ (hasDerivAt_sensQuadCost x).differentiableAt
private lemma convexOn_deriv_sensQuadCost : ConvexOn ℝ univ (deriv sensQuadCost) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩; simp only [deriv_sensQuadCost, smul_eq_mul]
  linarith [show 2 * (a * x + b * y) + 10 = a * (2 * x + 10) + b * (2 * y + 10) by
    linear_combination -10 * hab]

private noncomputable def sensNet : PowerNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  cost _ := sensQuadCost; genNode _ := 0; gMin _ := 0; gMax _ := 100; rampDown _ := 100
  rampUp _ := 100; gInit _ := 2; reserveRatio := 1 / 10; ptdf _ _ := 0; fMax _ := 50
  storageNode _ := 0; degCost _ := 1; pMax _ := 4; eMin _ := 1; eMax _ := 10
  η _ := 1 / 2; eInit _ := 2

private noncomputable def sensMean : Fin 1 → Fin 3 → ℝ :=
  fun _ t ↦ if t = 0 then 0 else if t = 1 then 53 / 2 else 20

private def sensStdScale : Fin 1 → Fin 3 → ℝ :=
  fun _ t ↦ if t = 0 then 1 else if t = 1 then 4 else 0

private noncomputable def sensSchedOfZ (z : ℝ) : OEDSchedule (Fin 1) (Fin 1) 3 where
  g _ t := if t = 0 then 2 + z else if t = 1 then 51 / 2 + 4 * z else 20
  r _ _ := 5; p _ t := if t = 1 then 1 else 0; b _ t := if t = 0 then 2 else 0
  e _ t := if t = 0 then 3 else 1

private noncomputable def sensDualsOfZ (z : ℝ) : CEDDuals (Fin 1) (Fin 1) (Fin 1) (Fin 1) 3 where
  lam t := if t = 0 then 14 + 2 * z else if t = 1 then 61 + 8 * z else 50
  omegaUnder _ _ := 0; omegaOver _ _ := 0; nuUnder _ _ := 0; nuOver _ _ := 0
  kappaUnder _ _ := 0; kappaOver _ _ := 0
  alphaUnder _ t := if t = 0 then 0 else if t = 1 then 47 + 6 * z else 36 - 2 * z
  alphaOver _ _ := 0
  betaUnder _ t := if t = 0 then 47 + 6 * z else if t = 1 then 0 else 11 + 8 * z
  betaOver _ _ := 0; iotaUnder _ t := if t = 2 then 30 + 4 * z else 0; iotaOver _ _ := 0
  theta _ _ := 30 + 4 * z

private lemma sens_kkt (z : ℝ) : IsKKTStationary sensNet (sensSchedOfZ z) (sensDualsOfZ z) where
  genDifferentiable _ t := differentiable_sensQuadCost ((sensSchedOfZ z).g 0 t)
  genStationarity i t := by
    fin_cases i; fin_cases t <;>
      simp [deriv_sensQuadCost, sensNet, sensSchedOfZ, sensDualsOfZ,
        nextKappaUnder_def, nextKappaOver_def] <;> ring
  chargeStationarity s t := by fin_cases s; fin_cases t <;> simp [sensNet, sensDualsOfZ] <;> ring
  dischargeStationarity s t := by
    fin_cases s; fin_cases t <;> simp [sensNet, sensDualsOfZ] <;> ring
  socStationarity s t := by fin_cases s; fin_cases t <;> simp [nextTheta_def, sensDualsOfZ]

private lemma sens_bal (z : ℝ) (t : Fin 3) :
    IsPowerBalancedAt (fun n v ↦ sensMean n v + z * sensStdScale n v)
      (sensSchedOfZ z).g (sensSchedOfZ z).p (sensSchedOfZ z).b t := by
  fin_cases t <;> simp [sensMean, sensStdScale, sensSchedOfZ]; ring

private lemma sens_isCEDReformulatedFeasible {invCdf : ℝ → ℝ} {ε scale : ℝ}
    (hz0 : 0 ≤ invCdf (1 - ε) * scale) (hz4 : invCdf (1 - ε) * scale ≤ 4) :
    IsCEDReformulatedFeasible sensNet sensMean (fun n v ↦ scale * sensStdScale n v) invCdf ε
      (sensSchedOfZ (invCdf (1 - ε) * scale)) where
  powerBalance t := by
    fin_cases t <;> dsimp [sensMean, sensStdScale, sensSchedOfZ] <;>
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] <;> linarith
  lineFlow l t := by fin_cases l; fin_cases t <;> simp [nodalInjection_apply, sensNet]
  genBounds i t := by
    fin_cases i; fin_cases t <;> simp only [isGenWithinBoundsAt_iff] <;>
      dsimp [sensNet, sensSchedOfZ] <;> exact ⟨by linarith, by linarith⟩
  reserve t := by
    fin_cases t <;> dsimp [sensNet, sensMean, sensStdScale, sensSchedOfZ] <;>
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] <;> linarith
  genRamp i t := by
    fin_cases i; fin_cases t <;> simp only [isGenRampFeasibleAt_iff, prevGen_def] <;>
      dsimp [sensNet, sensSchedOfZ] <;> exact ⟨by linarith, by linarith⟩
  storagePower s t := by
    fin_cases s; fin_cases t <;>
      simp [isStoragePowerFeasibleAt_iff, sensNet, sensSchedOfZ]; norm_num
  complementarity s t := by fin_cases s; fin_cases t <;> simp [isComplementaryAt_iff, sensSchedOfZ]
  socBounds s t := by
    fin_cases s; fin_cases t <;> simp [isSoCWithinBoundsAt_iff, sensNet, sensSchedOfZ]; norm_num
  socDynamics s t := by
    fin_cases s; fin_cases t <;>
      simp [isSoCBalancedAt_iff, prevSoC_def, sensNet, sensSchedOfZ] <;> norm_num

private lemma sens_dualNonneg {z : ℝ} (hz0 : 0 ≤ z) (hz4 : z ≤ 4) :
    (sensDualsOfZ z).IsDualNonneg where
  lam_nonneg t := by fin_cases t <;> dsimp [sensDualsOfZ] <;> linarith
  omegaUnder_nonneg _ _ := by norm_num [sensDualsOfZ]
  omegaOver_nonneg _ _ := by norm_num [sensDualsOfZ]
  nuUnder_nonneg _ _ := by norm_num [sensDualsOfZ]
  nuOver_nonneg _ _ := by norm_num [sensDualsOfZ]
  kappaUnder_nonneg _ _ := by norm_num [sensDualsOfZ]
  kappaOver_nonneg _ _ := by norm_num [sensDualsOfZ]
  alphaUnder_nonneg s t := by fin_cases s; fin_cases t <;> dsimp [sensDualsOfZ] <;> linarith
  alphaOver_nonneg _ _ := by norm_num [sensDualsOfZ]
  betaUnder_nonneg s t := by fin_cases s; fin_cases t <;> dsimp [sensDualsOfZ] <;> linarith
  betaOver_nonneg _ _ := by norm_num [sensDualsOfZ]
  iotaUnder_nonneg s t := by fin_cases s; fin_cases t <;> dsimp [sensDualsOfZ] <;> linarith
  iotaOver_nonneg _ _ := by norm_num [sensDualsOfZ]

private lemma sens_ced_cs (invCdf : ℝ → ℝ) (ε scale : ℝ) :
    IsCEDRefComplementarySlackness sensNet sensMean (fun n v ↦ scale * sensStdScale n v)
      invCdf ε (sensSchedOfZ (invCdf (1 - ε) * scale))
      (sensDualsOfZ (invCdf (1 - ε) * scale)) where
  lam_cs t := by
    fin_cases t <;> dsimp [sensMean, sensStdScale, sensSchedOfZ, sensDualsOfZ] <;>
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_eq_zero] <;>
      exact Or.inr (by ring)
  omegaUnder_cs _ _ := by simp [sensDualsOfZ]
  omegaOver_cs _ _ := by simp [sensDualsOfZ]
  nuUnder_cs _ _ := by simp [sensDualsOfZ]
  nuOver_cs _ _ := by simp [sensDualsOfZ]
  kappaUnder_cs _ _ := by simp [sensDualsOfZ]
  kappaOver_cs _ _ := by simp [sensDualsOfZ]
  alphaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [sensSchedOfZ, sensDualsOfZ]
  alphaOver_cs _ _ := by simp [sensDualsOfZ]
  betaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [sensSchedOfZ, sensDualsOfZ]
  betaOver_cs _ _ := by simp [sensDualsOfZ]
  iotaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [sensNet, sensSchedOfZ, sensDualsOfZ]
  iotaOver_cs _ _ := by simp [sensDualsOfZ]

private lemma symmUnimodal_le_two_of_mem {e : ℝ} (he1 : 1 / 18 ≤ e) :
    ProbabilityTheory.symmetricUnimodalQuantileBound e ≤ 2 := by
  by_cases h16 : e ≤ 1 / 6
  · rw [symmetricUnimodalQuantileBound_of_le_sixth h16, Real.sqrt_le_iff]
    exact ⟨by norm_num, (div_le_iff₀ (by linarith : (0 : ℝ) < 9 * e)).mpr (by linarith)⟩
  · push Not at h16
    by_cases h12 : e ≤ 1 / 2
    · rw [symmetricUnimodalQuantileBound_of_sixth_lt_of_le_half h16 h12]
      have h3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlin : (1 : ℝ) - 2 * e ≤ 1 := by linarith
      nlinarith [Real.sqrt_nonneg 3]
    · push Not at h12; rw [symmetricUnimodalQuantileBound_of_half_lt h12]; norm_num

/-- Concrete intended-domain `PowerNetwork` witness simultaneously verifying Remark 3,
Proposition 1 SoC antitonicity and convexity, Proposition 2 uncertainty monotonicity on
$\overline{A}_{s,t}$ and $\overline{B}_{s,t}$, Proposition 3 risk-preference antitonicity on
$\overline{A}_{s,t}$ and $\overline{B}_{s,t}$, full KKT feasibility, dual nonnegativity,
stationarity, complementary slackness, and global optimality along both comparative-statics
families, Bellman continuation lower bounds, and bid capping. -/
theorem exists_nondegenerate_bid_sensitivity_witness :
    ∃ (net : PowerNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (schedSigma dualsSigmaSched : ℝ → OEDSchedule (Fin 1) (Fin 1) 3)
      (dualsSigma dualsEps : ℝ → CEDDuals (Fin 1) (Fin 1) (Fin 1) (Fin 1) 3)
      (μ : Fin 1 → Fin 3 → ℝ) (σSigma : ℝ → Fin 1 → Fin 3 → ℝ) (σEps : Fin 1 → Fin 3 → ℝ)
      (invCdf : ℝ → ℝ) (ε σ g0 : ℝ),
      StrictConvexOn ℝ univ (net.cost 0) ∧ 0 < net.η 0 ∧ 0 < ε ∧ ε < 1 ∧ 0 < σ ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsCEDReformulatedFeasible net μ (σSigma u) invCdf ε (schedSigma u) ∧
        (dualsSigma u).IsDualNonneg ∧ IsKKTStationary net (schedSigma u) (dualsSigma u) ∧
        IsCEDRefComplementarySlackness net μ (σSigma u) invCdf ε (schedSigma u) (dualsSigma u) ∧
        (∀ sched', IsCEDReformulatedFeasible net μ (σSigma u) invCdf ε sched' →
          oedObjective net (schedSigma u) ≤ oedObjective net sched')) ∧
      (∀ e ∈ Icc (1 / 18 : ℝ) 1,
        IsCEDReformulatedFeasible net μ σEps invCdf e (dualsSigmaSched e) ∧
        (dualsEps e).IsDualNonneg ∧ IsKKTStationary net (dualsSigmaSched e) (dualsEps e) ∧
        IsCEDRefComplementarySlackness net μ σEps invCdf e (dualsSigmaSched e) (dualsEps e) ∧
        (∀ sched', IsCEDReformulatedFeasible net μ σEps invCdf e sched' →
          oedObjective net (dualsSigmaSched e) ≤ oedObjective net sched')) ∧
      0 < discreteSecondDeriv (net.cost 0) g0 1 ∧
      Filter.Tendsto (discreteSecondDeriv (net.cost 0) g0) (nhdsWithin 0 {0}ᶜ)
        (nhds (deriv (deriv (net.cost 0)) g0)) ∧
      Antitone (dischargeBidBoundOfPrevSoC (net.cost 0) (net.η 0) g0 2 0) ∧
      ConvexOn ℝ univ (dischargeBidBoundOfPrevSoC (net.cost 0) (net.η 0) g0 2 0) ∧
      Antitone (chargeBidBoundOfPrevSoC (net.cost 0) (net.η 0) g0 2 0) ∧
      ConvexOn ℝ univ (chargeBidBoundOfPrevSoC (net.cost 0) (net.η 0) g0 2 0) ∧
      Monotone (fun u ↦ dischargeBidBound (net.degCost 0) (net.η 0)
        (({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
          (fun τ ↦ (dualsSigma u).theta 0 τ))) ∧
      Monotone (fun u ↦ chargeBidBound (net.degCost 0) (net.η 0)
        (({0} : Finset (Fin 3)).inf' (Finset.singleton_nonempty 0)
          (fun τ ↦ (dualsSigma u).theta 0 τ))) ∧
      AntitoneOn (fun e ↦ dischargeBidBound (net.degCost 0) (net.η 0)
        (({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
          (fun τ ↦ (dualsEps e).theta 0 τ))) (Icc (1 / 18) 1) ∧
      AntitoneOn (fun e ↦ chargeBidBound (net.degCost 0) (net.η 0)
        (({0} : Finset (Fin 3)).inf' (Finset.singleton_nonempty 0)
          (fun τ ↦ (dualsEps e).theta 0 τ))) (Icc (1 / 18) 1) ∧
      (5 : ℝ) ≤ bellmanValueStep (net.degCost 0) (net.η 0) 4 0 10 (fun e ↦ e) 20 5 ∧
      Monotone (withholdingDischargeBid (net.degCost 0) (net.η 0) (fun e ↦ 10 - e) 2) ∧
      cappedDischargeBid
        (withholdingDischargeBid (net.degCost 0) (net.η 0) (fun e ↦ 10 - e) 2 1) 20 ≤ 20 := by
  let invSU : ℝ → ℝ := fun u ↦ ProbabilityTheory.symmetricUnimodalQuantileBound (1 - u)
  let q0 : ℝ := invSU (1 - 1 / 5)
  have hq0 : 0 ≤ q0 := ProbabilityTheory.symmetricUnimodalQuantileBound_nonneg _
  have hq0Le2 : q0 ≤ 2 := symmUnimodal_le_two_of_mem (by norm_num)
  have hAntiSU : AntitoneOn (fun e ↦ invSU (1 - e)) (Icc (1 / 18) 1) :=
    (ProbabilityTheory.symmetricUnimodalQuantileBound_antitoneOn.mono
      fun e (he : e ∈ Icc (1 / 18 : ℝ) 1) ↦ ⟨by linarith [he.1], he.2⟩).congr
      (fun e _ ↦ by simp [invSU])
  have hEta : 0 < sensNet.η 0 := by norm_num [sensNet]
  have hBalEq : ∀ (a b : ℝ) (t : Fin 3),
      IsPowerBalancedAt (fun n v ↦ sensMean n v + a * (b * sensStdScale n v))
        (sensSchedOfZ (a * b)).g (sensSchedOfZ (a * b)).p (sensSchedOfZ (a * b)).b t :=
    fun a b t ↦ by simpa only [mul_assoc] using sens_bal (a * b) t
  have hMargSens : ∀ z τ, IsMarginalGenAt (sensDualsOfZ z) 0 τ := fun _ _ ↦ by
    simp [isMarginalGenAt_iff, sensDualsOfZ, nextKappaUnder_def, nextKappaOver_def]
  have hSlackS : ∀ (u : ℝ), ∀ τ ∈ ({1} : Finset (Fin 3)),
      (sensDualsOfZ u).betaUnder 0 τ = 0 ∧ (sensDualsOfZ u).betaOver 0 τ = 0 :=
    fun _ τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact ⟨rfl, rfl⟩
  have hSlackC : ∀ (u : ℝ), ∀ τ ∈ ({0} : Finset (Fin 3)),
      (sensDualsOfZ u).alphaUnder 0 τ = 0 ∧ (sensDualsOfZ u).alphaOver 0 τ = 0 :=
    fun _ τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact ⟨rfl, rfl⟩
  refine ⟨sensNet, fun u ↦ sensSchedOfZ (q0 * u), fun e ↦ sensSchedOfZ (invSU (1 - e) * 2),
    fun u ↦ sensDualsOfZ (q0 * u), fun e ↦ sensDualsOfZ (invSU (1 - e) * 2),
    sensMean, fun u n v ↦ u * sensStdScale n v, fun n v ↦ 2 * sensStdScale n v,
    invSU, 1 / 5, 2, 4, strictConvexOn_sensQuadCost, hEta, by norm_num, by norm_num, by norm_num,
    ?_, ?_, discreteSecondDeriv_pos_of_strictConvexOn strictConvexOn_sensQuadCost 4 one_ne_zero, ?_,
    antitone_dischargeBidBoundOfPrevSoC convexOn_sensQuadCost differentiable_sensQuadCost hEta.le
      4 2 0,
    convexOn_dischargeBidBoundOfPrevSoC convexOn_deriv_sensQuadCost (sensNet.η 0) 4 2 0,
    antitone_chargeBidBoundOfPrevSoC convexOn_sensQuadCost differentiable_sensQuadCost hEta 4 2 0,
    convexOn_chargeBidBoundOfPrevSoC convexOn_deriv_sensQuadCost hEta 4 2 0, ?_, ?_, ?_, ?_,
    le_bellmanValueStep_of_continuousOn continuousOn_id (by norm_num) (by norm_num) (by norm_num),
    monotone_withholdingDischargeBid hEta (fun _ _ h ↦ by linarith) 2,
    cappedDischargeBid_le_bound _ 20⟩
  · intro u hu
    have hz0 : 0 ≤ q0 * u := mul_nonneg hq0 hu.1
    have hz4 : q0 * u ≤ 4 := by nlinarith [hu.1, hu.2]
    have hqEq : invSU (1 - (1 / 5 : ℝ)) = q0 := rfl
    have hFeas : IsCEDReformulatedFeasible sensNet sensMean (fun n v ↦ u * sensStdScale n v)
        invSU (1 / 5) (sensSchedOfZ (q0 * u)) := by
      simpa only [hqEq] using sens_isCEDReformulatedFeasible (invCdf := invSU)
        (ε := 1 / 5) (scale := u) hz0 hz4
    have hCS : IsCEDRefComplementarySlackness sensNet sensMean (fun n v ↦ u * sensStdScale n v)
        invSU (1 / 5) (sensSchedOfZ (q0 * u)) (sensDualsOfZ (q0 * u)) := by
      simpa only [hqEq] using sens_ced_cs invSU (1 / 5) u
    exact ⟨hFeas, sens_dualNonneg hz0 hz4, sens_kkt _, hCS, fun sched' hFeas' ↦
      (sens_kkt _).oedObjective_le_of_isCEDReformulatedFeasible (fun _ ↦ by norm_num [sensNet])
        (fun i ↦ by fin_cases i; exact convexOn_sensQuadCost)
        (fun i _ ↦ by fin_cases i; exact (differentiable_sensQuadCost _)) hFeas
        (sens_dualNonneg hz0 hz4) hCS (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas'⟩
  · intro e he
    have hqLo : 0 ≤ invSU (1 - e) := ProbabilityTheory.symmetricUnimodalQuantileBound_nonneg _
    have hqHi : invSU (1 - e) ≤ 2 := by simpa [invSU] using symmUnimodal_le_two_of_mem he.1
    have hFeas := sens_isCEDReformulatedFeasible (invCdf := invSU) (ε := e) (scale := 2)
      (by linarith) (by linarith)
    have hCS := sens_ced_cs invSU e 2
    exact ⟨hFeas, sens_dualNonneg (by linarith) (by linarith), sens_kkt _, hCS,
      fun sched' hFeas' ↦ (sens_kkt _).oedObjective_le_of_isCEDReformulatedFeasible
        (fun _ ↦ by norm_num [sensNet]) (fun i ↦ by fin_cases i; exact convexOn_sensQuadCost)
        (fun i _ ↦ by fin_cases i; exact (differentiable_sensQuadCost _)) hFeas
        (sens_dualNonneg (by linarith) (by linarith)) hCS
        (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas'⟩
  · refine tendsto_discreteSecondDeriv (Filter.Eventually.of_forall fun x ↦ ?_) ?_
    · change HasDerivAt sensQuadCost (deriv sensQuadCost x) x
      rw [deriv_sensQuadCost]; exact hasDerivAt_sensQuadCost x
    · change HasDerivAt (deriv sensQuadCost) (deriv (deriv sensQuadCost) 4) 4
      rw [(hasDerivAt_deriv_sensQuadCost 4).deriv]; exact hasDerivAt_deriv_sensQuadCost 4
  · exact proposition_2_monotone_dischargeBidBound sensNet (fun u ↦ sensSchedOfZ (q0 * u))
      (fun u ↦ sensDualsOfZ (q0 * u)) sensMean (fun u n v ↦ u * sensStdScale n v) invSU (1 / 5)
      (fun _ ↦ 0) 0 {1} (Finset.singleton_nonempty 1) hEta hq0 (fun _ _ ↦ convexOn_sensQuadCost)
      (fun _ _ ↦ differentiable_sensQuadCost) (fun u ↦ sens_kkt _) (fun u ↦ hSlackS _)
      (fun u τ _ ↦ hBalEq q0 u τ) (fun u τ _ ↦ hMargSens _ τ)
      (fun τ _ n _ _ h ↦ mul_le_mul_of_nonneg_right h (by fin_cases τ <;> norm_num [sensStdScale]))
      (fun _ _ _ _ _ ↦ by simp [Set.indicator, sensSchedOfZ])
      (fun _ _ _ _ _ ↦ by simp [congestionCost_apply, sensDualsOfZ])
  · exact proposition_2_monotone_chargeBidBound sensNet (fun u ↦ sensSchedOfZ (q0 * u))
      (fun u ↦ sensDualsOfZ (q0 * u)) sensMean (fun u n v ↦ u * sensStdScale n v) invSU (1 / 5)
      (fun _ ↦ 0) 0 {0} (Finset.singleton_nonempty 0) hEta hq0 (fun _ _ ↦ convexOn_sensQuadCost)
      (fun _ _ ↦ differentiable_sensQuadCost) (fun u ↦ sens_kkt _) (fun u ↦ hSlackC _)
      (fun u τ _ ↦ hBalEq q0 u τ) (fun u τ _ ↦ hMargSens _ τ)
      (fun τ _ n _ _ h ↦ mul_le_mul_of_nonneg_right h (by fin_cases τ <;> norm_num [sensStdScale]))
      (fun _ _ _ _ _ ↦ by simp [Set.indicator, sensSchedOfZ])
      (fun _ _ _ _ _ ↦ by simp [congestionCost_apply, sensDualsOfZ])
  · exact proposition_3_antitoneOn_dischargeBidBound sensNet
      (fun e ↦ sensSchedOfZ (invSU (1 - e) * 2)) (fun e ↦ sensDualsOfZ (invSU (1 - e) * 2))
      sensMean (fun n v ↦ 2 * sensStdScale n v) invSU (fun _ ↦ 0) 0 {1}
      (Finset.singleton_nonempty 1) (Icc (1 / 18) 1) hEta hAntiSU
      (fun τ _ _ ↦ by fin_cases τ <;> norm_num [sensStdScale]) (fun _ _ ↦ convexOn_sensQuadCost)
      (fun _ _ ↦ differentiable_sensQuadCost) (fun e _ ↦ sens_kkt _) (fun e _ ↦ hSlackS _)
      (fun e _ τ _ ↦ hBalEq (invSU (1 - e)) 2 τ) (fun e _ τ _ ↦ hMargSens _ τ)
      (fun _ _ _ _ _ _ _ ↦ by simp [Set.indicator, sensSchedOfZ])
      (fun _ _ _ _ _ _ _ ↦ by simp [congestionCost_apply, sensDualsOfZ])
  · exact proposition_3_antitoneOn_chargeBidBound sensNet
      (fun e ↦ sensSchedOfZ (invSU (1 - e) * 2)) (fun e ↦ sensDualsOfZ (invSU (1 - e) * 2))
      sensMean (fun n v ↦ 2 * sensStdScale n v) invSU (fun _ ↦ 0) 0 {0}
      (Finset.singleton_nonempty 0) (Icc (1 / 18) 1) hEta hAntiSU
      (fun τ _ _ ↦ by fin_cases τ <;> norm_num [sensStdScale]) (fun _ _ ↦ convexOn_sensQuadCost)
      (fun _ _ ↦ differentiable_sensQuadCost) (fun e _ ↦ sens_kkt _) (fun e _ ↦ hSlackC _)
      (fun e _ τ _ ↦ hBalEq (invSU (1 - e)) 2 τ) (fun e _ τ _ ↦ hMargSens _ τ)
      (fun _ _ _ _ _ _ _ ↦ by simp [Set.indicator, sensSchedOfZ])
      (fun _ _ _ _ _ _ _ ↦ by simp [congestionCost_apply, sensDualsOfZ])
end Papers.arxiv_2502_18598
end
