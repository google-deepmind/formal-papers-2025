module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.MarketMakerProblem
public import Papers.arxiv_2511_02518.StabilityMoments

/-!
# Controlled-Market Order Book, Inventory, Measurability, and Payoff Helpers

Reusable pathwise order-book bounds, orderly option-inventory integer bridge, Tonelli/Fubini
time-integral helper, linear-growth option payoff `L¹` bound, and left-limit / execution /
predictable measurability lemmas supporting `ControlledSystem` and well-posedness proofs for
Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with
hedging-induced market impact* (`main.tex`, `arXiv:2511.02518v2`,
§§2.1–2.3 & Appendix A.2).

## Main declarations

- **Unconditional order-book, inventory, Fubini, and payoff utilities**:
  `invLiquidityBid_eq_zero_of_gt`, `invLiquidityAsk_eq_zero_of_gt`,
  `execRevenueBid_le_mul_of_nonneg`, `abs_execRevenueBid_le`, `execCostAsk_le_add_mul_of_nonneg`,
  `optionInventoryInt_coe_eq_of_orderly`, `integrable_and_expectation_time_integral_le`,
  `option_payoff_L1_and_abs_bound`.
- **Counting/stopping/left-limit/execution/predictable measurability**:
  `continuousWithinAt_seqCountingProcess`, `continuousWithinAt_stoppingSumFrom`,
  `measurable_stoppingSumFrom`, `measurable_stoppingSumFrom_ambient`,
  `measurable_leftLim_at_stoppingTime`, `measurable_preJumpQuote_at_stoppingTime`,
  `measurable_execRevenueBid_comp`, `measurable_execCostAsk_comp`,
  `aestronglyMeasurable_predictable_prod`.

## Source correspondence

- `\label{EQN:underyling_bid_price}`, `\label{EQN:underyling_ask_price}`,
  `\label{EQN:market_maker_cash_dynamics}`, `\label{EQN:market_making_PA_rep}`,
  `\label{PROP:market_making_lower_bound_value_function}`,
  `\label{PROP:market_making_upper_bound_value_function}` (`main.tex` lines 137–175, 378–386,
  1790–1919).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section ControlledSystemHelpers

/-- When `y > Φ_B(U_B)`, the admissible bid-depth inversion set is empty, so `Φ_B⁻¹(y) = 0`. -/
theorem invLiquidityBid_eq_zero_of_gt {fB fA : ℝ → ℝ} {UB UA y : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hy : cumLiquidityBid fB UB < y) :
    invLiquidityBid fB y = 0 := by
  have hempty : {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityBid fB x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    exact (cumLiquidityBid_bounds h (le_rfl : x ≤ x)).2.2.trans_lt hy
  rw [invLiquidityBid_apply, hempty, Real.sInf_empty]

/-- When `y > Φ_A(+∞)`, the admissible ask-depth inversion set is empty, so `Φ_A⁻¹(y) = 0`. -/
theorem invLiquidityAsk_eq_zero_of_gt {fB fA : ℝ → ℝ} {UB UA y : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hy : totalLiquidityAsk fA < y) :
    invLiquidityAsk fA y = 0 := by
  have hempty : {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityAsk fA x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    exact (cumLiquidityAsk_le_totalLiquidityAsk h.integrable x).trans_lt hy
  rw [invLiquidityAsk_apply, hempty, Real.sInf_empty]

private lemma invLiquidityBid_mem_Icc_all {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (y : ℝ) :
    invLiquidityBid fB y ∈ Icc 0 UB := by
  have hUB : 0 ≤ UB := (isRightTruncatedOrderBook_iff.mp h.rightTruncated).1.le
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [invLiquidityBid_of_nonpos fB hy0]; exact ⟨le_rfl, hUB⟩
  · rcases le_or_gt y (cumLiquidityBid fB UB) with hyU | hyU
    · exact invLiquidityBid_mem_Icc h ⟨hy0.le, hyU⟩
    · rw [invLiquidityBid_eq_zero_of_gt h hyU]; exact ⟨le_rfl, hUB⟩

/-- Unconditional upper bound `P_B(b, q) ≤ b * min q (Φ_B(U_B))` for `0 ≤ b` and `0 ≤ q`. -/
theorem execRevenueBid_le_mul_of_nonneg {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    execRevenueBid fB b q ≤ b * min q (cumLiquidityBid fB UB) := by
  rcases le_or_gt q (cumLiquidityBid fB UB) with hqU | hqU
  · rw [min_eq_left hqU, execRevenueBid_apply]
    set x := invLiquidityBid fB q
    have hle : ∫ u in Ioc (-x) 0, (b + u) * fB u ≤ ∫ u in Ioc (-x) 0, b * fB u := by
      refine setIntegral_mono_on (h.integrable.integrableOn_add_mul_bid_Ioc b x)
        ((h.integrable.integrableOn_bid_Ioc x).const_mul b) measurableSet_Ioc fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hu.2]) (h.integrable.nonneg_bid hu.2)
    have hrhs : ∫ u in Ioc (-x) 0, b * fB u = b * q := by
      rw [integral_const_mul, ← cumLiquidityBid_apply,
        cumLiquidityBid_invLiquidityBid h.integrable ⟨hq, hqU⟩]
    exact hle.trans_eq hrhs
  · rw [execRevenueBid_apply, invLiquidityBid_eq_zero_of_gt h hqU, neg_zero, Ioc_self,
      setIntegral_empty]
    exact mul_nonneg hb (le_min hq (cumLiquidityBid_nonneg h.integrable UB))

/-- Unconditional magnitude bound `|P_B(b, q)| ≤ (|b| + U_B) * Φ_B(U_B)` for all `b, q : ℝ`. -/
theorem abs_execRevenueBid_le {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (b q : ℝ) :
    |execRevenueBid fB b q| ≤ (|b| + UB) * cumLiquidityBid fB UB := by
  rw [execRevenueBid_apply]
  set x := invLiquidityBid fB q
  have hx := invLiquidityBid_mem_Icc_all h q
  have h1 : |∫ u in Ioc (-x) 0, (b + u) * fB u| ≤ ∫ u in Ioc (-x) 0, ‖(b + u) * fB u‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have h2 : ∫ u in Ioc (-x) 0, ‖(b + u) * fB u‖ ≤ ∫ u in Ioc (-x) 0, (|b| + UB) * fB u := by
    refine setIntegral_mono_on (h.integrable.integrableOn_add_mul_bid_Ioc b x).norm
      ((h.integrable.integrableOn_bid_Ioc x).const_mul (|b| + UB)) measurableSet_Ioc
      fun u hu ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.integrable.nonneg_bid hu.2)]
    have hub : |b + u| ≤ |b| + UB := (abs_add_le b u).trans <| add_le_add_right
      (abs_le.mpr ⟨by linarith [hu.1, hx.2], by linarith [hu.2, hx.1, hx.2]⟩) _
    exact mul_le_mul_of_nonneg_right hub (h.integrable.nonneg_bid hu.2)
  have h3 : ∫ u in Ioc (-x) 0, (|b| + UB) * fB u ≤ (|b| + UB) * cumLiquidityBid fB UB := by
    rw [integral_const_mul, ← cumLiquidityBid_apply]
    exact mul_le_mul_of_nonneg_left ((cumLiquidityBid_bounds h (le_rfl : x ≤ x)).2.2)
      (by linarith [abs_nonneg b, hx.1, hx.2])
  exact h1.trans (h2.trans h3)

/-- Unconditional upper bound `P_A(a, q) ≤ (a + U_A) * q` for all `0 ≤ a` and `0 ≤ q`. -/
theorem execCostAsk_le_add_mul_of_nonneg {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    execCostAsk fA a q ≤ (a + UA) * q := by
  rcases le_or_gt q (totalLiquidityAsk fA) with hqU | hqU
  · exact execCostAsk_le_add_mul h hq hqU
  · rw [execCostAsk_apply, invLiquidityAsk_eq_zero_of_gt h hqU, Ioc_self, setIntegral_empty]
    have hUA := (isRightTruncatedOrderBook_iff.mp h.rightTruncated).2.1.le
    exact mul_nonneg (add_nonneg ha hUA) hq

/-- Over `[0, u]` with `0 ≤ t ≤ u` and orderly counting representations,
`(optionInventoryInt ... : ℝ)` agrees with `optionInventoryProcess`. -/
theorem optionInventoryInt_coe_eq_of_orderly {Ω : Type*}
    {Nb Na : ℝ → Ω → ℝ} {τb τa : ℕ → Ω → ℝ} {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hτb : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τb n ω))
    (hNb : ∀ s ≥ 0, ∀ ω, Nb s ω = seqCountingProcess τb s ω)
    (hτa : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τa n ω))
    (hNa : ∀ s ≥ 0, ∀ ω, Na s ω = seqCountingProcess τa s ω) (i : ℤ) (ω : Ω) :
    (optionInventoryInt i Nb Na t u ω : ℝ) = optionInventoryProcess i Nb Na t u ω := by
  have hu : 0 ≤ u := ht.trans htu
  have hnb : Nb u ω - Nb t ω =
      ((epochCount (fun n ↦ τb n ω) u : ℤ) - (epochCount (fun n ↦ τb n ω) t : ℤ) : ℤ) := by
    rw [hNb u hu ω, hNb t ht ω, seqCountingProcess_eq_epochCount (hτb ω) u,
      seqCountingProcess_eq_epochCount (hτb ω) t]
    push_cast; rfl
  have hna : Na u ω - Na t ω =
      ((epochCount (fun n ↦ τa n ω) u : ℤ) - (epochCount (fun n ↦ τa n ω) t : ℤ) : ℤ) := by
    rw [hNa u hu ω, hNa t ht ω, seqCountingProcess_eq_epochCount (hτa ω) u,
      seqCountingProcess_eq_epochCount (hτa ω) t]
    push_cast; rfl
  exact optionInventoryInt_coe_eq i hnb hna

/-- Fubini/Tonelli helper: if `F ≥ 0` on `(t, T] × Ω` is jointly `AEStronglyMeasurable` with
uniform slice expectation `𝔼[F u] ≤ K`, then `ω ↦ ∫ u in Ioc t T, F u ω` is `μ`-integrable,
a.e. `ω` has `IntegrableOn (F · ω) (Ioc t T)`, and `𝔼[∫ u in Ioc t T, F u] ≤ (T - t) * K`. -/
theorem integrable_and_expectation_time_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t T K : ℝ} (htu : t ≤ T)
    {F : ℝ → Ω → ℝ}
    (hF_meas : AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioc t T)).prod μ))
    (hF_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ F u ω)
    (hF_slice : ∀ u ∈ Ioc t T, Integrable (F u) μ ∧ ∫ ω, F u ω ∂μ ≤ K) :
    Integrable (fun ω ↦ ∫ u in Ioc t T, F u ω) μ ∧
    (∀ᵐ ω ∂μ, IntegrableOn (fun u ↦ F u ω) (Ioc t T)) ∧
    ∫ ω, (∫ u in Ioc t T, F u ω) ∂μ ≤ (T - t) * K := by
  let ν := volume.restrict (Ioc t T)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hprod_int : Integrable (uncurry F) (ν.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    have hae_int : ∀ᵐ u ∂ν, Integrable (F u) μ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ (hF_slice u hu).1
    refine ⟨hae_int, ?_⟩
    have hnorm_eq : ∀ᵐ u ∂ν, (∫ ω, ‖F u ω‖ ∂μ) = ∫ ω, F u ω ∂μ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        integral_congr_ae (ae_of_all μ fun ω ↦ Real.norm_of_nonneg (hF_nn u hu ω))
    have hmeas_int : AEStronglyMeasurable (fun u ↦ ∫ ω, ‖F u ω‖ ∂μ) ν :=
      hF_meas.norm.integral_prod_right'
    refine (integrable_const K).mono' hmeas_int ?_
    filter_upwards [hnorm_eq, ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
      (hF_slice u hu).2, ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
      integral_nonneg (μ := μ) (f := F u) (fun ω ↦ hF_nn u hu ω)] with u heq hle hnn
    change ‖∫ ω, ‖F u ω‖ ∂μ‖ ≤ K
    rw [Real.norm_eq_abs, heq, abs_of_nonneg hnn]
    exact hle
  have hae_fiber : ∀ᵐ ω ∂μ, Integrable (fun u ↦ F u ω) ν :=
    (integrable_prod_iff' hF_meas).mp hprod_int |>.1
  have hint_right : Integrable (fun ω ↦ ∫ u, F u ω ∂ν) μ := hprod_int.integral_prod_right
  have hswap : ∫ ω, (∫ u, F u ω ∂ν) ∂μ = ∫ u, (∫ ω, F u ω ∂μ) ∂ν :=
    (integral_prod_symm (uncurry F) hprod_int).symm.trans (integral_prod (uncurry F) hprod_int)
  have hbound : ∫ u, (∫ ω, F u ω ∂μ) ∂ν ≤ (T - t) * K := by
    calc ∫ u, (∫ ω, F u ω ∂μ) ∂ν
        ≤ ∫ _, K ∂ν := integral_mono_ae hprod_int.integral_prod_left (integrable_const K)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ (hF_slice u hu).2)
      _ = (T - t) * K := by
          simp [ν, Real.volume_real_Ioc_of_le htu, smul_eq_mul]
  exact ⟨hint_right, hae_fiber, hswap ▸ hbound⟩

/-- `L¹` integrability and quadratic Young upper bound for linear-growth terminal option payoff
`Cφ * (|I_T| + |I_T| * |P_T|)`. -/
theorem option_payoff_L1_and_abs_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {Cφ : ℝ} (hφ : IsLinearGrowthPayoff φ Cφ)
    {IT PT : Ω → ℝ} (hIT_L2 : MemLp IT 2 μ) (hPT_L2 : MemLp PT 2 μ) :
    Integrable (fun ω ↦ Cφ * (|IT ω| + |IT ω| * |PT ω|)) μ ∧
    ∫ ω, Cφ * (|IT ω| + |IT ω| * |PT ω|) ∂μ ≤
      Cφ * (1 / 2 + (∫ ω, (IT ω) ^ 2 ∂μ) + (1 / 2) * (∫ ω, (PT ω) ^ 2 ∂μ)) := by
  have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) + (IT ω) ^ 2 + (1 / 2) * (PT ω) ^ 2) μ :=
    ((integrable_const _).add hIT_L2.integrable_sq).add (hPT_L2.integrable_sq.const_mul (1 / 2))
  have hpt : ∀ ω, |IT ω| + |IT ω| * |PT ω| ≤
      (1 / 2 : ℝ) + (IT ω) ^ 2 + (1 / 2) * (PT ω) ^ 2 := by
    intro ω
    have h1 : |IT ω| ≤ 1 / 2 + (1 / 2) * (IT ω) ^ 2 := by
      have hsq := sq_nonneg (|IT ω| - 1)
      have hsqI : |IT ω| ^ 2 = (IT ω) ^ 2 := sq_abs _
      nlinarith only [hsq, hsqI]
    have h2 : |IT ω| * |PT ω| ≤ (1 / 2) * (IT ω) ^ 2 + (1 / 2) * (PT ω) ^ 2 := by
      have hsq := sq_nonneg (|IT ω| - |PT ω|)
      have hsqI : |IT ω| ^ 2 = (IT ω) ^ 2 := sq_abs _
      have hsqP : |PT ω| ^ 2 = (PT ω) ^ 2 := sq_abs _
      nlinarith only [hsq, hsqI, hsqP]
    linarith only [h1, h2]
  have hmeas : AEStronglyMeasurable (fun ω ↦ |IT ω| + |IT ω| * |PT ω|) μ :=
    hIT_L2.aestronglyMeasurable.norm.add
      (hIT_L2.aestronglyMeasurable.norm.mul hPT_L2.aestronglyMeasurable.norm)
  have hint_inner : Integrable (fun ω ↦ |IT ω| + |IT ω| * |PT ω|) μ := by
    refine hdom.mono hmeas (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ |IT ω| + |IT ω| * |PT ω| := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (hnn.trans (hpt ω))]
    exact hpt ω
  have hCφ_pos := (isLinearGrowthPayoff_iff.mp hφ).1
  refine ⟨hint_inner.const_mul Cφ, ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hCφ_pos.le
  calc ∫ ω, (|IT ω| + |IT ω| * |PT ω|) ∂μ
      ≤ ∫ ω, ((1 / 2 : ℝ) + (IT ω) ^ 2 + (1 / 2) * (PT ω) ^ 2) ∂μ :=
        integral_mono hint_inner hdom hpt
    _ = 1 / 2 + (∫ ω, (IT ω) ^ 2 ∂μ) + (1 / 2) * (∫ ω, (PT ω) ^ 2 ∂μ) := by
        rw [integral_add (f := fun ω ↦ (1 / 2 : ℝ) + (IT ω) ^ 2)
            (g := fun ω ↦ (1 / 2) * (PT ω) ^ 2)
            ((integrable_const _).add hIT_L2.integrable_sq)
            (hPT_L2.integrable_sq.const_mul (1 / 2)),
          integral_add (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun ω ↦ (IT ω) ^ 2)
            (integrable_const _) hIT_L2.integrable_sq]
        simp [integral_const_mul]

end ControlledSystemHelpers

section ControlledMeasurability

private lemma continuousWithinAt_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (t : Finset ι) {f : ι → α → ℝ} {s : Set α} {x : α}
    (hf : ∀ i ∈ t, ContinuousWithinAt (f i) s x) :
    ContinuousWithinAt (fun a ↦ ∑ i ∈ t, f i a) s x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousWithinAt_const]
  | insert a t ha ih =>
    have hfun : (fun x' ↦ ∑ i ∈ insert a t, f i x') =
        fun x' ↦ f a x' + ∑ i ∈ t, f i x' := by
      ext x'; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Right-continuity of an orderly sequence counting process `seqCountingProcess τ · ω` on `ℝ`. -/
theorem continuousWithinAt_seqCountingProcess {Ω : Type*} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (u : ℝ) (ω : Ω) :
    ContinuousWithinAt (fun v ↦ seqCountingProcess τ v ω) (Ici u) u := by
  obtain ⟨M, hM⟩ := (hτ ω).exists_forall_gt (u + 1)
  have hev_M : ∀ v ∈ Icc u (u + 1), seqCountingProcess τ v ω =
      ∑ n ∈ Finset.range M, if τ n ω ≤ v then (1 : ℝ) else 0 := fun v hv ↦
    seqCountingProcess_eq_sum_range_of_gt fun n hn ↦ lt_of_le_of_lt hv.2 (hM n hn)
  have hcont_n (n : ℕ) :
      ContinuousWithinAt (fun v ↦ if τ n ω ≤ v then (1 : ℝ) else 0) (Ici u) u := by
    by_cases hle : τ n ω ≤ u
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun v hv ↦ by simp [hle.trans hv]) (by simp [hle])
    · have hlt : u < τ n ω := not_le.mp hle
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun v hv ↦ ?_)
        (by simp [hle])
      simp [hv.not_ge]
  have hsum_c : ContinuousWithinAt
      (fun v ↦ ∑ n ∈ Finset.range M, if τ n ω ≤ v then (1 : ℝ) else 0) (Ici u) u :=
    continuousWithinAt_finset_sum' (Finset.range M) fun n _ ↦ hcont_n n
  have hev_Ici : (fun v ↦ seqCountingProcess τ v ω) =ᶠ[𝓝[Ici u] u]
      (fun v ↦ ∑ n ∈ Finset.range M, if τ n ω ≤ v then (1 : ℝ) else 0) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one u)),
      self_mem_nhdsWithin] with v hv1 hvu
    exact hev_M v ⟨hvu, hv1.le⟩
  exact hsum_c.congr_of_eventuallyEq hev_Ici (hev_M u ⟨le_rfl, (lt_add_one u).le⟩)

/-- Right-continuity of `stoppingSumFrom τ sz t · ω` on `ℝ` under non-accumulation `hfin`. -/
theorem continuousWithinAt_stoppingSumFrom {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    (sz : ℕ → Ω → ℝ) (hfin : ∀ (v : ℝ) ω, ∃ M : ℕ, ∀ k ≥ M, (v : WithTop ℝ) < τ k ω)
    (t u : ℝ) (ω : Ω) :
    ContinuousWithinAt (fun v ↦ stoppingSumFrom τ sz t v ω) (Ici u) u := by
  obtain ⟨M, hM⟩ := hfin (u + 1) ω
  have hev_M : ∀ v ∈ Icc u (u + 1), stoppingSumFrom τ sz t v ω =
      ∑ k ∈ Finset.range M,
        if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (v : WithTop ℝ) then sz k ω else 0 :=
    fun v hv ↦ stoppingSumFrom_eq_sum_range_of_gt fun k hk ↦
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hv.2) (hM k hk)
  have hcont_k (k : ℕ) : ContinuousWithinAt
      (fun v : ℝ ↦ if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (v : WithTop ℝ) then sz k ω else 0)
      (Ici u) u := by
    by_cases hle : τ k ω ≤ (u : WithTop ℝ)
    · refine continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun v hv ↦ ?_) rfl
      have hle_v : τ k ω ≤ (v : WithTop ℝ) := hle.trans (WithTop.coe_le_coe.mpr hv)
      simp [hle, hle_v]
    · cases hτk : τ k ω with
      | top =>
        exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun v _ ↦ by simp) (by simp)
      | coe r =>
        have hlt : u < r := not_le.mp (by rwa [hτk, WithTop.coe_le_coe] at hle)
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun v hv ↦ ?_)
          (by simp [WithTop.coe_le_coe, hlt.not_ge])
        simp [WithTop.coe_le_coe, hv.not_ge]
  have hsum_c : ContinuousWithinAt
      (fun v : ℝ ↦ ∑ k ∈ Finset.range M,
        if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (v : WithTop ℝ) then sz k ω else 0) (Ici u) u :=
    continuousWithinAt_finset_sum' (Finset.range M) fun k _ ↦ hcont_k k
  have hev_Ici : (fun v : ℝ ↦ stoppingSumFrom τ sz t v ω) =ᶠ[𝓝[Ici u] u]
      (fun v : ℝ ↦ ∑ k ∈ Finset.range M,
        if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (v : WithTop ℝ) then sz k ω else 0) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one u)),
      self_mem_nhdsWithin] with v hv1 hvu
    exact hev_M v ⟨hvu, hv1.le⟩
  exact hsum_c.congr_of_eventuallyEq hev_Ici (hev_M u ⟨le_rfl, (lt_add_one u).le⟩)

/-- Ambient measurability of `stoppingSumFrom τ sz t T` from ambient measurability of active
summands on `τ k ω ≤ T`. -/
theorem measurable_stoppingSumFrom_ambient {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (τ : ℕ → Ω → WithTop ℝ) (sz : ℕ → Ω → ℝ) (t T : ℝ)
    (hτ : ∀ k, Measurable (τ k))
    (hsz : ∀ k, Measurable (fun ω ↦ if τ k ω ≤ (T : WithTop ℝ) then sz k ω else 0))
    (hfin : ∀ (u : ℝ) ω, ∃ M : ℕ, ∀ k ≥ M, (u : WithTop ℝ) < τ k ω) :
    Measurable (stoppingSumFrom τ sz t T) := by
  have hterm (k : ℕ) : Measurable
      (fun ω ↦ if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (T : WithTop ℝ) then sz k ω else 0) := by
    have hset : MeasurableSet {ω | (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (T : WithTop ℝ)} :=
      (measurableSet_le measurable_const (hτ k)).inter (measurableSet_le (hτ k) measurable_const)
    have heq : (fun ω ↦
        if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (T : WithTop ℝ) then sz k ω else 0) =
        fun ω ↦ if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (T : WithTop ℝ) then
          (if τ k ω ≤ (T : WithTop ℝ) then sz k ω else 0) else 0 := by
      ext ω
      by_cases h1 : (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (T : WithTop ℝ)
      · simp [h1]
      · simp [h1]
    rw [heq]
    exact (hsz k).ite hset measurable_const
  refine measurable_of_tendsto_metrizable'
    (f := fun M ω ↦ ∑ k ∈ Finset.range M,
      if (t : WithTop ℝ) ≤ τ k ω ∧ τ k ω ≤ (T : WithTop ℝ) then sz k ω else 0)
    atTop (fun M ↦ Finset.measurable_sum _ fun k _ ↦ hterm k) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  obtain ⟨M, hM⟩ := hfin T ω
  exact tendsto_atTop_of_eventually_const (i₀ := M) fun K hK ↦
    (stoppingSumFrom_eq_sum_range_of_gt fun k hk ↦ hM k (hK.trans hk)).symm

/-- Ambient measurability of `stoppingSumFrom τ sz t T` when `(τ k)` are `ℱ`-stopping times and
`sz k` are `ℱ_{τ_k}`-measurable. -/
theorem measurable_stoppingSumFrom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ}
    (τ : ℕ → Ω → WithTop ℝ) (sz : ℕ → Ω → ℝ) (t T : ℝ)
    (hst : ∀ k, ∃ hτ : IsStoppingTime ℱ (τ k), Measurable[hτ.measurableSpace] (sz k))
    (hfin : ∀ (u : ℝ) ω, ∃ M : ℕ, ∀ k ≥ M, (u : WithTop ℝ) < τ k ω) :
    Measurable (stoppingSumFrom τ sz t T) := by
  refine measurable_stoppingSumFrom_ambient τ sz t T (fun k ↦ (hst k).choose.measurable')
    (fun k ↦ ?_) hfin
  rcases hst k with ⟨hτ, hsz⟩
  exact (hsz.mono hτ.measurableSpace_le le_rfl).ite
    (measurableSet_le hτ.measurable' measurable_const) measurable_const

/-- Ambient measurability of `ω ↦ Function.leftLim (F · ω) (τ ω)` at a positive `WithTop ℝ`
stopping time `τ` when `F` has slicewise measurability and pathwise left limits on `(0, ∞)`. -/
theorem measurable_leftLim_at_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : ℝ → Ω → ℝ) (hF_m : ∀ v : ℝ, Measurable (F v))
    (hF_lim : ∀ ω, ∀ u > 0, ∃ y, Tendsto (fun v ↦ F v ω) (𝓝[<] u) (𝓝 y))
    (τ : Ω → WithTop ℝ) (hτ_m : Measurable τ)
    (hτ_pos : ∀ ω, (0 : WithTop ℝ) < τ ω) :
    Measurable
      (fun ω ↦ match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ F v ω) r) := by
  have hm_top : Measurable (fun x : WithTop ℝ ↦ match x with | ⊤ => (0 : ℝ) | (r : ℝ) => r) := by
    refine measurable_of_Iic fun c ↦ ?_
    by_cases hc : 0 ≤ c
    · have hpre : (fun x : WithTop ℝ ↦ match x with | ⊤ => (0 : ℝ) | (r : ℝ) => r) ⁻¹' Iic c =
          {⊤} ∪ ((WithTop.some) '' Iic c) := by
        ext x; cases x with
        | top => simp [hc]
        | coe r => simp
      rw [hpre]
      refine (measurableSet_singleton ⊤).union ?_
      have heq : ((WithTop.some) '' Iic c) = {x : WithTop ℝ | x ≤ (c : WithTop ℝ)} := by
        ext x; cases x with
        | top => simp
        | coe r => simp [WithTop.coe_le_coe]
      rw [heq]; exact measurableSet_le measurable_id measurable_const
    · have hc' : c < 0 := not_le.mp hc
      have hpre : (fun x : WithTop ℝ ↦ match x with | ⊤ => (0 : ℝ) | (r : ℝ) => r) ⁻¹' Iic c =
          {x : WithTop ℝ | x ≤ (c : WithTop ℝ)} := by
        ext x; cases x with
        | top => simp [hc'.not_ge]
        | coe r => simp [WithTop.coe_le_coe]
      rw [hpre]; exact measurableSet_le measurable_id measurable_const
  have hτ_r : Measurable (fun ω ↦ match τ ω with | ⊤ => (0 : ℝ) | (r : ℝ) => r) :=
    hm_top.comp hτ_m
  let kFn (n : ℕ) (ω : Ω) : ℤ :=
    ⌈(match τ ω with | ⊤ => (0 : ℝ) | (r : ℝ) => r) * (2 : ℝ) ^ n⌉ - 1
  let approx (n : ℕ) (ω : Ω) : ℝ :=
    if τ ω = ⊤ then 0 else F ((kFn n ω : ℝ) / (2 : ℝ) ^ n) ω
  have happrox_m (n : ℕ) : Measurable (approx n) := by
    have hk_m : Measurable (kFn n) :=
      (Int.measurable_ceil.comp (hτ_r.mul measurable_const)).sub_const 1
    have hdyad_m : Measurable (fun ω ↦ F ((kFn n ω : ℝ) / (2 : ℝ) ^ n) ω) := by
      intro s hs
      have hpre : (fun ω ↦ F ((kFn n ω : ℝ) / (2 : ℝ) ^ n) ω) ⁻¹' s =
          ⋃ z : ℤ, (kFn n ⁻¹' {z}) ∩ (F ((z : ℝ) / (2 : ℝ) ^ n) ⁻¹' s) := by
        ext ω; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun z ↦
        (hk_m (measurableSet_singleton z)).inter ((hF_m ((z : ℝ) / (2 : ℝ) ^ n)) hs)
    have htop_m : MeasurableSet {ω | τ ω = ⊤} := measurableSet_eq_fun hτ_m measurable_const
    exact Measurable.ite htop_m measurable_const hdyad_m
  have htend : ∀ ω, Tendsto (fun n ↦ approx n ω) atTop
      (𝓝 (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ F v ω) r)) := by
    intro ω
    cases hτ : τ ω with
    | top =>
        simp only [approx, hτ, ↓reduceIte]
        exact tendsto_const_nhds
    | coe r =>
        have hne : ((r : ℝ) : WithTop ℝ) ≠ ⊤ := WithTop.coe_ne_top
        have hr_pos : 0 < r := WithTop.coe_lt_coe.mp (hτ ▸ hτ_pos ω)
        obtain ⟨y, hy⟩ := hF_lim ω r hr_pos
        have hy_ll := tendsto_leftLim_of_tendsto ⟨y, hy⟩
        let uSeq (n : ℕ) : ℝ := ((kFn n ω : ℝ) / (2 : ℝ) ^ n)
        have hu_mem (n : ℕ) : uSeq n < r := by
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hk_eq : (kFn n ω : ℝ) = ((⌈r * (2 : ℝ) ^ n⌉ : ℤ) : ℝ) - 1 := by
            simp [kFn, hτ]
          have hceil_lt : ((⌈r * (2 : ℝ) ^ n⌉ : ℤ) : ℝ) < r * (2 : ℝ) ^ n + 1 :=
            Int.ceil_lt_add_one _
          dsimp only [uSeq]
          rw [hk_eq, div_lt_iff₀ h2n]
          linarith only [hceil_lt]
        have hu_ge (n : ℕ) : r - (1 / 2 : ℝ) ^ n ≤ uSeq n := by
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hk_eq : (kFn n ω : ℝ) = ((⌈r * (2 : ℝ) ^ n⌉ : ℤ) : ℝ) - 1 := by
            simp [kFn, hτ]
          have hle_ceil : r * (2 : ℝ) ^ n ≤ ((⌈r * (2 : ℝ) ^ n⌉ : ℤ) : ℝ) := Int.le_ceil _
          dsimp only [uSeq]
          have hpow : (1 : ℝ) / 2 ^ n = (1 / 2 : ℝ) ^ n := by rw [one_div, ← inv_pow, one_div]
          have hdiv := div_le_div_of_nonneg_right hle_ceil h2n.le
          rw [mul_div_cancel_right₀ _ h2n.ne'] at hdiv
          have hsub_eq : (↑⌈r * 2 ^ n⌉ : ℝ) / 2 ^ n - (1 : ℝ) / 2 ^ n =
              (↑⌈r * 2 ^ n⌉ - 1) / 2 ^ n := (sub_div _ _ _).symm
          rw [hk_eq]
          linarith only [hdiv, hsub_eq, hpow]
        have hu_tend : Tendsto uSeq atTop (𝓝[<] r) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall hu_mem⟩
          have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have hsub : Tendsto (fun n : ℕ ↦ r - (1 / 2 : ℝ) ^ n) atTop (𝓝 r) := by
            simpa using hpow0.const_sub r
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds hu_ge
            (fun n ↦ (hu_mem n).le)
        have hcomp := hy_ll.comp hu_tend
        refine hcomp.congr fun n ↦ ?_
        simp [approx, hτ, hne, uSeq]
  exact measurable_of_tendsto_metrizable' atTop happrox_m (tendsto_pi_nhds.mpr htend)

/-- Ambient measurability of active pre-jump best bid or ask quote truncated on `τ ω ≤ T`. -/
theorem measurable_preJumpQuote_at_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P S : ℝ → Ω → ℝ) (hP_m : ∀ v : ℝ, Measurable (P v)) (hS_m : ∀ v : ℝ, Measurable (S v))
    (hP_lim : ∀ ω, ∀ u > 0, ∃ y, Tendsto (fun v ↦ P v ω) (𝓝[<] u) (𝓝 y))
    (hS_lim : ∀ ω, ∀ u > 0, ∃ y, Tendsto (fun v ↦ S v ω) (𝓝[<] u) (𝓝 y))
    (τ : Ω → WithTop ℝ) (hτ_m : Measurable τ) (hτ_pos : ∀ ω, (0 : WithTop ℝ) < τ ω)
    (T : ℝ) (isAsk : Bool) :
    Measurable (fun ω ↦ if τ ω ≤ (T : WithTop ℝ) then
      (if isAsk then preJumpBestAsk P S (τ ω).untopA ω
        else preJumpBestBid P S (τ ω).untopA ω) else 0) := by
  have hmP := measurable_leftLim_at_stoppingTime P hP_m hP_lim τ hτ_m hτ_pos
  have hmS := measurable_leftLim_at_stoppingTime S hS_m hS_lim τ hτ_m hτ_pos
  have hset : MeasurableSet {ω | τ ω ≤ (T : WithTop ℝ)} := measurableSet_le hτ_m measurable_const
  have hraw : Measurable (fun ω ↦
      if isAsk then
        bestAsk (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ P v ω) r)
          (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ S v ω) r)
      else
        bestBid (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ P v ω) r)
          (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ S v ω) r)) := by
    cases isAsk
    · simp only [Bool.false_eq_true, ↓reduceIte, bestBid_apply]; exact hmP.sub (hmS.div_const 2)
    · simp only [↓reduceIte, bestAsk_apply]; exact hmP.add (hmS.div_const 2)
  have heq : (fun ω ↦ if τ ω ≤ (T : WithTop ℝ) then
        (if isAsk then
          bestAsk (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ P v ω) r)
            (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ S v ω) r)
        else
          bestBid (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ P v ω) r)
            (match τ ω with | ⊤ => 0 | (r : ℝ) => Function.leftLim (fun v ↦ S v ω) r))
        else 0) =
      fun ω ↦ if τ ω ≤ (T : WithTop ℝ) then
        (if isAsk then preJumpBestAsk P S (τ ω).untopA ω
          else preJumpBestBid P S (τ ω).untopA ω) else 0 := by
    ext ω
    by_cases hle : τ ω ≤ (T : WithTop ℝ)
    · have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      cases hτ : τ ω with
      | top => exact absurd hτ hne
      | coe r =>
        have huntop : ((r : ℝ) : WithTop ℝ).untopA = r := by
          rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        cases isAsk <;> simp [huntop, preJumpBestBid_apply, preJumpBestAsk_apply]
    · simp [hle]
  rw [← heq]
  exact hraw.ite hset measurable_const

/-- Borel composition measurability of `ω ↦ execRevenueBid fB (bFn ω) (qFn ω)`. -/
theorem measurable_execRevenueBid_comp {Ω : Type*} [MeasurableSpace Ω]
    {fB fA : ℝ → ℝ} {UB UA : ℝ} (hbook : IsAdmissibleOrderBook fB fA UB UA)
    {bFn qFn : Ω → ℝ} (hb : Measurable bFn) (hq : Measurable qFn) :
    Measurable (fun ω ↦ execRevenueBid fB (bFn ω) (qFn ω)) := by
  let bidMom (x : ℝ) : ℝ := ∫ u in Ioc (-x) 0, u * fB u
  have hanti : Antitone bidMom := by
    intro x y hxy
    rcases le_or_gt x 0 with hx0 | hx0
    · have hzero : bidMom x = 0 := by
        dsimp only [bidMom]; rw [Ioc_eq_empty (not_lt.mpr (neg_nonneg.mpr hx0)), setIntegral_empty]
      rw [hzero]
      rcases le_or_gt y 0 with hy0 | hy0
      · dsimp only [bidMom]; rw [Ioc_eq_empty (not_lt.mpr (neg_nonneg.mpr hy0)), setIntegral_empty]
      · exact setIntegral_nonpos measurableSet_Ioc fun u hu ↦
          mul_nonpos_of_nonpos_of_nonneg hu.2 (hbook.integrable.nonneg_bid hu.2)
    · have hunion : Ioc (-y) 0 = Ioc (-y) (-x) ∪ Ioc (-x) 0 :=
        (Ioc_union_Ioc_eq_Ioc (neg_le_neg hxy) (neg_nonpos.mpr hx0.le)).symm
      have hint := hbook.integrable.integrableOn_mul_bid_Ioc y
      have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right (neg_nonpos.mpr hx0.le)))
        (hbook.integrable.integrableOn_mul_bid_Ioc x)
      rw [← hunion] at hsplit
      have hnonpos : ∫ u in Ioc (-y) (-x), u * fB u ≤ 0 :=
        setIntegral_nonpos measurableSet_Ioc fun u hu ↦
          mul_nonpos_of_nonpos_of_nonneg (hu.2.trans (neg_nonpos.mpr hx0.le))
            (hbook.integrable.nonneg_bid (hu.2.trans (neg_nonpos.mpr hx0.le)))
      change bidMom y ≤ bidMom x
      linarith only [hsplit, hnonpos]
  have hmom_m : Measurable bidMom := hanti.measurable
  have hinv_m := (measurable_invLiquidityBid hbook).comp hq
  have hcum_m := (measurable_cumLiquidityBid hbook.integrable).comp hinv_m
  have heq : (fun ω ↦ bFn ω * cumLiquidityBid fB (invLiquidityBid fB (qFn ω)) +
        bidMom (invLiquidityBid fB (qFn ω))) =
      fun ω ↦ execRevenueBid fB (bFn ω) (qFn ω) := by
    ext ω
    set x := invLiquidityBid fB (qFn ω)
    have hsum : (fun u ↦ (bFn ω + u) * fB u) = fun u ↦ bFn ω * fB u + u * fB u := funext fun _ ↦ by
      ring
    rw [execRevenueBid_apply, hsum,
      integral_add ((hbook.integrable.integrableOn_bid_Ioc x).const_mul _)
        (hbook.integrable.integrableOn_mul_bid_Ioc x),
      integral_const_mul, ← cumLiquidityBid_apply]
  rw [← heq]
  exact (hb.mul hcum_m).add (hmom_m.comp hinv_m)

/-- Borel composition measurability of `ω ↦ execCostAsk fA (aFn ω) (qFn ω)`. -/
theorem measurable_execCostAsk_comp {Ω : Type*} [MeasurableSpace Ω]
    {fB fA : ℝ → ℝ} {UB UA : ℝ} (hbook : IsAdmissibleOrderBook fB fA UB UA)
    {aFn qFn : Ω → ℝ} (ha : Measurable aFn) (hq : Measurable qFn) :
    Measurable (fun ω ↦ execCostAsk fA (aFn ω) (qFn ω)) := by
  let askMom (x : ℝ) : ℝ := ∫ u in Ioc 0 x, u * fA u
  have hmono : Monotone askMom := by
    intro x y hxy
    rcases le_or_gt x 0 with hx0 | hx0
    · have hzero : askMom x = 0 := by
        dsimp only [askMom]; rw [Ioc_eq_empty (not_lt.mpr hx0), setIntegral_empty]
      rw [hzero]
      exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        mul_nonneg hu.1.le (hbook.integrable.nonneg_ask hu.1.le)
    · have hunion : Ioc 0 y = Ioc 0 x ∪ Ioc x y :=
        (Ioc_union_Ioc_eq_Ioc hx0.le hxy).symm
      have hint := hbook.integrable.integrableOn_mul_ask_Ioc y
      have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hbook.integrable.integrableOn_mul_ask_Ioc x)
        (hint.mono_set (Ioc_subset_Ioc_left hx0.le))
      rw [← hunion] at hsplit
      have hnn : 0 ≤ ∫ u in Ioc x y, u * fA u :=
        setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          mul_nonneg (hx0.le.trans hu.1.le) (hbook.integrable.nonneg_ask (hx0.le.trans hu.1.le))
      change askMom x ≤ askMom y
      linarith only [hsplit, hnn]
  have hmom_m : Measurable askMom := hmono.measurable
  have hinv_m := (measurable_invLiquidityAsk hbook).comp hq
  have hcum_m := (measurable_cumLiquidityAsk hbook.integrable).comp hinv_m
  have heq : (fun ω ↦ aFn ω * cumLiquidityAsk fA (invLiquidityAsk fA (qFn ω)) +
        askMom (invLiquidityAsk fA (qFn ω))) =
      fun ω ↦ execCostAsk fA (aFn ω) (qFn ω) := by
    ext ω
    set x := invLiquidityAsk fA (qFn ω)
    have hsum : (fun u ↦ (aFn ω + u) * fA u) = fun u ↦ aFn ω * fA u + u * fA u := funext fun _ ↦ by
      ring
    rw [execCostAsk_apply, hsum,
      integral_add ((hbook.integrable.integrableOn_ask_Ioc x).const_mul _)
        (hbook.integrable.integrableOn_mul_ask_Ioc x),
      integral_const_mul, ← cumLiquidityAsk_apply]
  rw [← heq]
  exact (ha.mul hcum_m).add (hmom_m.comp hinv_m)

/-- Product `AEStronglyMeasurable` on `(volume.restrict (Ioc t T)).prod μ` (`0 ≤ t`) for any
`(filtrationNNReal ℱ).IsPredictable` real process `H`. -/
theorem aestronglyMeasurable_predictable_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} [SFinite μ] {t T : ℝ} (ht : 0 ≤ t)
    {H : ℝ → Ω → ℝ} (hH : (filtrationNNReal ℱ).IsPredictable (fun s : ℝ≥0 ↦ H (s : ℝ))) :
    AEStronglyMeasurable (uncurry H) ((volume.restrict (Ioc t T)).prod μ) := by
  have hm_le : (filtrationNNReal ℱ).predictable ≤
      (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    (filtrationNNReal ℱ).predictable_le_prod
  have hH_prod : Measurable (uncurry (fun s : ℝ≥0 ↦ H (s : ℝ))) := hH.mono hm_le le_rfl
  have htoNN : Measurable (fun p : ℝ × Ω ↦ (Real.toNNReal p.1, p.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  refine (hH_prod.comp htoNN).aestronglyMeasurable.congr ?_
  have hmem : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Ioc t T)).prod μ), p.1 ∈ Ioc t T :=
    (Measure.ae_prod_iff_ae_ae
      (measurable_fst (measurableSet_Ioc : MeasurableSet (Ioc t T)))).mpr
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact ae_of_all _ fun _ ↦ hu)
  filter_upwards [hmem] with ⟨u, ω⟩ hu
  simp only [Function.comp_apply, uncurry_apply_pair,
    Real.coe_toNNReal u (ht.trans hu.1.le)]

end ControlledMeasurability

end Papers.arxiv_2511_02518
