module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05691.MeanField
public import Papers.arxiv_2511_05691.Stationary

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Mean-Field Time Monotonicity and Quantitative Risk-Amplification Gaps

This module formalizes the time-step monotonicity, reverse time-step monotonicity, exact nodewise
amplification criterion, and quantitative amplification gap results from Section 3.3, Appendix B.2,
and Appendix D.3 of `arXiv:2511.05691v2`.

## Main declarations

- `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryMarginal_eq_limitMeanProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryExpectedLoss_eq_dotProduct_limitMeanProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.expectedLoss_zero`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.limitMeanProb_sub_risk`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.risk_le_limitMeanProb_iff`
- `Papers.«arxiv-2511.05691».ContractorNetwork.HasLargerNeighborRisk`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb_le_succ`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.monotone_meanFailProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.risk_le_limitMeanProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.monotone_expectedLoss`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.expectedLoss_zero_le_stationaryExpectedLoss`
- `Papers.«arxiv-2511.05691».ContractorNetwork.HasSmallerNeighborRisk`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb_succ_le_of_isPrincipal`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.limitMeanProb_le_risk_of_isPrincipal`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.expectedLoss_succ_le`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryExpectedLoss_le_expectedLoss_zero`
- `Papers.«arxiv-2511.05691».ContractorNetwork.HasStrictlyLargerNeighborRisk`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.gapFactorMatrix`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.gapFactorMatrix_mulVec_risk_le_meanFailProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.limitMeanProb_sub_risk_ge`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryExpectedLoss_sub_expectedLoss_zero_ge`

## Source correspondence

- `parts/mean_field_analysis.tex`
  (`\label{sec:marginal_risk_increase}`, `\label{ass:larger_neighbors}`,
  `\label{ass:strictly_larger_neighbors}`, `\label{thm:gap}`, lines 153–221).
- `parts/app_mean_field_proofs.tex`
  (`\label{lem:monotonicity}`, `\label{cor:monotonicity_loss}`,
  `\label{cor:reverse_mean_monotonicity}`, `\label{lem:mean_risk_increase}`, lines 123–162 and
  202–327).
- `parts/app_simulations.tex`
  (`\label{app:sims_not_satisfying_assumption}`, lines 60–100).

-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix
open scoped Topology

namespace ContractorNetwork

/-! ### 1. Stationary Bridges and Exact Nodewise Risk-Amplification Criterion -/

section StationaryAndAmplification

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Coordinate `i`'s stationary marginal failure probability `∑_x π(x) x_i` equals `m_i`. -/
theorem stationaryMarginal_eq_limitMeanProb (i : V) :
    ∑ x : V → Bool, net.stationaryDist x * failInd x i = net.limitMeanProb i :=
  tendsto_nhds_unique (net.tendsto_meanFailProb_stationaryMarginal i) (net.tendsto_meanFailProb i)

/-- Expected global financial loss under the stationary distribution equals `β ⬝ᵥ m`. -/
theorem stationaryExpectedLoss_eq_dotProduct_limitMeanProb :
    net.stationaryExpectedLoss = net.loss ⬝ᵥ net.limitMeanProb :=
  tendsto_nhds_unique net.tendsto_expectedLoss net.tendsto_expectedLoss_limitMeanProb

/-- Initial expected global financial loss equals `β ⬝ᵥ r`. -/
@[simp]
theorem expectedLoss_zero : net.expectedLoss 0 = net.loss ⬝ᵥ net.risk := by
  rw [net.expectedLoss_eq_dotProduct_meanFailProb 0, net.meanFailProb_zero_eq]

/-- Exact risk-amplification vector identity `m - r = (I - A * W)⁻¹ * A * (W - I) *ᵥ r`. -/
theorem limitMeanProb_sub_risk :
    net.limitMeanProb - net.risk =
      ((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix * (net.weight - 1)) *ᵥ
        net.risk := by
  set R : Matrix V V ℝ := (1 - net.exposureMatrix * net.weight)⁻¹
  have hinv : R * (1 - net.exposureMatrix * net.weight) = 1 := by
    simpa only [propMatrix_def] using net.inv_mul_one_sub_propMatrix
  have hhr : net.risk = R *ᵥ ((1 - net.exposureMatrix * net.weight) *ᵥ net.risk) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have halg :
      (1 - net.exposureMatrix) - (1 - net.exposureMatrix * net.weight) =
        net.exposureMatrix * (net.weight - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  have hsub : net.limitMeanProb - net.risk =
      net.limitMeanProb - R *ᵥ ((1 - net.exposureMatrix * net.weight) *ᵥ net.risk) := by
    rw [← hhr]
  rw [hsub, net.limitMeanProb_def, ← Matrix.mulVec_sub, ← Matrix.sub_mulVec, halg,
    Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Node `i`'s limiting failure probability exceeds or equals its idiosyncratic risk `r_i` if and
only if coordinate `i` of `(I - A * W)⁻¹ * A * (W - I) *ᵥ r` is nonnegative. -/
theorem risk_le_limitMeanProb_iff (i : V) :
    net.risk i ≤ net.limitMeanProb i ↔
      0 ≤ (((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix *
        (net.weight - 1)) *ᵥ net.risk) i := by
  rw [← sub_nonneg, ← Pi.sub_apply, net.limitMeanProb_sub_risk]

/-- Exact difference between stationary and initial expected global financial loss:
`E[L(X^∞)] - E[L(X^0)] = β ⬝ᵥ ((I - A * W)⁻¹ * A * (W - I) *ᵥ r)`. -/
theorem stationaryExpectedLoss_sub_expectedLoss_zero :
    net.stationaryExpectedLoss - net.expectedLoss 0 =
      net.loss ⬝ᵥ (((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix *
        (net.weight - 1)) *ᵥ net.risk) := by
  rw [net.stationaryExpectedLoss_eq_dotProduct_limitMeanProb, net.expectedLoss_zero,
    ← dotProduct_sub, net.limitMeanProb_sub_risk]

end StationaryAndAmplification

/-! ### 2. Neighbor-Risk Majorization, Time Monotonicity, and Loss Amplification -/

section LargerNeighborRiskDef

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Every intermediary `i` has contract-weighted incoming neighbor risk at least as large as its
own idiosyncratic risk: `r_i ≤ ∑_{j ∈ δ_in(i)} w_{ij} r_j`. -/
def HasLargerNeighborRisk : Prop :=
  ∀ i : V, net.IsIntermediary i →
    net.risk i ≤ ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j

lemma hasLargerNeighborRisk_def :
    net.HasLargerNeighborRisk =
      (∀ i : V, net.IsIntermediary i →
        net.risk i ≤ ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j) := by rfl

@[simp, grind =]
lemma hasLargerNeighborRisk_iff :
    net.HasLargerNeighborRisk ↔
      ∀ i : V, net.IsIntermediary i →
        net.risk i ≤ ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j := by rfl

end LargerNeighborRiskDef

section TimeMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

private lemma meanFailProb_succ_sub_meanFailProb (t : ℕ) (i : V) :
    net.meanFailProb (t + 2) i - net.meanFailProb (t + 1) i =
      net.exposure i * ∑ j ∈ net.inNeighborFinset i,
        net.weight i j * (net.meanFailProb (t + 1) j - net.meanFailProb t j) := by
  rw [net.meanFailProb_succ (t + 1) i, net.meanFailProb_succ t i]
  have hsum :
      (∑ j ∈ net.inNeighborFinset i, net.weight i j * net.meanFailProb (t + 1) j) -
        ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.meanFailProb t j =
      ∑ j ∈ net.inNeighborFinset i,
        net.weight i j * (net.meanFailProb (t + 1) j - net.meanFailProb t j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  linarith [congrArg (net.exposure i * ·) hsum]

/-- Under `HasLargerNeighborRisk`, marginal failure probabilities are coordinatewise
nondecreasing at every time step (`m_i^t ≤ m_i^{t+1}`). -/
theorem meanFailProb_le_succ (h : net.HasLargerNeighborRisk) (t : ℕ) (i : V) :
    net.meanFailProb t i ≤ net.meanFailProb (t + 1) i := by
  induction t generalizing i with
  | zero =>
    rw [net.meanFailProb_zero i, net.meanFailProb_succ 0 i]
    simp_rw [net.meanFailProb_zero]
    rcases net.role_trichotomy i with hp | hm | ho
    · rw [net.exposure_eq_zero_of_purePrincipal i (net.isPurePrincipal_iff.mp hp)]
      linarith
    · have hα : 0 ≤ net.exposure i := net.exposure_nonneg i
      nlinarith [h i hm]
    · rw [net.risk_eq_zero_of_pureObligee i (net.isPureObligee_iff.mp ho),
        net.exposure_eq_one_of_pureObligee i (net.isPureObligee_iff.mp ho)]
      have hnn : 0 ≤ ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (net.weight_nonneg i j) (net.risk_nonneg j)
      linarith
  | succ t ih =>
    have hdiff := net.meanFailProb_succ_sub_meanFailProb t i
    have hnn : 0 ≤ net.exposure i * ∑ j ∈ net.inNeighborFinset i,
        net.weight i j * (net.meanFailProb (t + 1) j - net.meanFailProb t j) :=
      mul_nonneg (net.exposure_nonneg i) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (net.weight_nonneg i j) (sub_nonneg.mpr (ih j)))
    linarith

/-- Under `HasLargerNeighborRisk`, the mean failure probability trajectory `t ↦ m^t` is monotone. -/
theorem monotone_meanFailProb (h : net.HasLargerNeighborRisk) : Monotone net.meanFailProb :=
  monotone_nat_of_le_succ fun t i ↦ net.meanFailProb_le_succ h t i

/-- Under `HasLargerNeighborRisk`, every finite-time marginal failure probability is bounded above
by its steady-state limit (`m_i^t ≤ m_i`). -/
theorem meanFailProb_le_limitMeanProb (h : net.HasLargerNeighborRisk) (t : ℕ) (i : V) :
    net.meanFailProb t i ≤ net.limitMeanProb i :=
  ge_of_tendsto (net.tendsto_meanFailProb i)
    (eventually_atTop.mpr ⟨t, fun _ hts ↦ net.monotone_meanFailProb h hts i⟩)

/-- Under `HasLargerNeighborRisk`, limiting failure probabilities dominate idiosyncratic risks
across the entire network (`r_i ≤ m_i`). -/
theorem risk_le_limitMeanProb (h : net.HasLargerNeighborRisk) (i : V) :
    net.risk i ≤ net.limitMeanProb i := by
  simpa only [net.meanFailProb_zero] using net.meanFailProb_le_limitMeanProb h 0 i

/-- Under `HasLargerNeighborRisk`, expected global financial loss is nondecreasing in `t`
(`E[L(X^t)] ≤ E[L(X^{t+1})]`). -/
theorem expectedLoss_le_succ (h : net.HasLargerNeighborRisk) (t : ℕ) :
    net.expectedLoss t ≤ net.expectedLoss (t + 1) := by
  rw [net.expectedLoss_eq_dotProduct_meanFailProb, net.expectedLoss_eq_dotProduct_meanFailProb]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (net.meanFailProb_le_succ h t i) (net.loss_nonneg i)

/-- Under `HasLargerNeighborRisk`, expected global financial loss `t ↦ E[L(X^t)]` is monotone. -/
theorem monotone_expectedLoss (h : net.HasLargerNeighborRisk) : Monotone net.expectedLoss :=
  monotone_nat_of_le_succ (net.expectedLoss_le_succ h)

/-- Under `HasLargerNeighborRisk`, time-`t` expected global financial loss never exceeds stationary
expected global financial loss (`E[L(X^t)] ≤ E[L(X^∞)]`). -/
theorem expectedLoss_le_stationaryExpectedLoss (h : net.HasLargerNeighborRisk) (t : ℕ) :
    net.expectedLoss t ≤ net.stationaryExpectedLoss :=
  ge_of_tendsto net.tendsto_expectedLoss
    (eventually_atTop.mpr ⟨t, fun _ hts ↦ net.monotone_expectedLoss h hts⟩)

/-- Under `HasLargerNeighborRisk`, stationary expected global financial loss is at least as large
as expected loss under independent failures at `t = 0` (`E[L(X^0)] ≤ E[L(X^∞)]`). -/
theorem expectedLoss_zero_le_stationaryExpectedLoss (h : net.HasLargerNeighborRisk) :
    net.expectedLoss 0 ≤ net.stationaryExpectedLoss :=
  net.expectedLoss_le_stationaryExpectedLoss h 0

end TimeMonotonicity

/-! ### 3. Reverse Neighbor-Risk Time Monotonicity -/

section SmallerNeighborRiskDef

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Every intermediary `i` has contract-weighted incoming neighbor risk at most its own
idiosyncratic risk: `∑_{j ∈ δ_in(i)} w_{ij} r_j ≤ r_i`. -/
def HasSmallerNeighborRisk : Prop :=
  ∀ i : V, net.IsIntermediary i →
    ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j ≤ net.risk i

lemma hasSmallerNeighborRisk_def :
    net.HasSmallerNeighborRisk =
      (∀ i : V, net.IsIntermediary i →
        ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j ≤ net.risk i) := by rfl

@[simp, grind =]
lemma hasSmallerNeighborRisk_iff :
    net.HasSmallerNeighborRisk ↔
      ∀ i : V, net.IsIntermediary i →
        ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j ≤ net.risk i := by rfl

end SmallerNeighborRiskDef

section ReverseTimeMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Under `HasSmallerNeighborRisk`, marginal failure probabilities are nonincreasing in `t` on all
principals and intermediaries (`j ∈ N = V \ O`): `m_j^{t+1} ≤ m_j^t`. -/
theorem meanFailProb_succ_le_of_isPrincipal (h : net.HasSmallerNeighborRisk) (t : ℕ)
    {j : V} (hj : net.IsPrincipal j) :
    net.meanFailProb (t + 1) j ≤ net.meanFailProb t j := by
  induction t generalizing j with
  | zero =>
    rw [net.meanFailProb_zero j, net.meanFailProb_succ 0 j]
    simp_rw [net.meanFailProb_zero]
    rcases net.isPrincipal_iff_purePrincipal_or_intermediary.mp hj with hp | hm
    · rw [net.exposure_eq_zero_of_purePrincipal j (net.isPurePrincipal_iff.mp hp)]
      linarith
    · have hα : 0 ≤ net.exposure j := net.exposure_nonneg j
      nlinarith [h j hm]
  | succ t ih =>
    have hdiff := net.meanFailProb_succ_sub_meanFailProb t j
    have hnp : net.exposure j * ∑ k ∈ net.inNeighborFinset j,
        net.weight j k * (net.meanFailProb (t + 1) k - net.meanFailProb t k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (net.exposure_nonneg j)
        (Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (net.weight_nonneg j k)
          (sub_nonpos.mpr (ih (net.isPrincipal_of_adj (net.mem_inNeighborFinset.mp hk)))))
    linarith

/-- Under `HasSmallerNeighborRisk`, `t ↦ m_j^t` is antitone for every `j ∈ N = V \ O`. -/
theorem antitone_meanFailProb_of_isPrincipal (h : net.HasSmallerNeighborRisk)
    {j : V} (hj : net.IsPrincipal j) :
    Antitone (fun t : ℕ ↦ net.meanFailProb t j) :=
  antitone_nat_of_succ_le fun t ↦ net.meanFailProb_succ_le_of_isPrincipal h t hj

/-- Under `HasSmallerNeighborRisk`, `m_j ≤ m_j^t` for all `t ∈ ℕ` and `j ∈ N = V \ O`. -/
theorem limitMeanProb_le_meanFailProb_of_isPrincipal (h : net.HasSmallerNeighborRisk) (t : ℕ)
    {j : V} (hj : net.IsPrincipal j) :
    net.limitMeanProb j ≤ net.meanFailProb t j :=
  le_of_tendsto (net.tendsto_meanFailProb j)
    (eventually_atTop.mpr ⟨t, fun _ hts ↦ net.antitone_meanFailProb_of_isPrincipal h hj hts⟩)

/-- Under `HasSmallerNeighborRisk`, limiting failure probabilities are bounded above by
idiosyncratic risks on all principals and intermediaries (`m_j ≤ r_j` for `j ∈ N`). -/
theorem limitMeanProb_le_risk_of_isPrincipal (h : net.HasSmallerNeighborRisk)
    {j : V} (hj : net.IsPrincipal j) :
    net.limitMeanProb j ≤ net.risk j := by
  simpa only [net.meanFailProb_zero] using
    net.limitMeanProb_le_meanFailProb_of_isPrincipal h 0 hj

/-- Under `HasSmallerNeighborRisk`, expected global financial loss is nonincreasing across all
nodes (`E[L(X^{t+1})] ≤ E[L(X^t)]`), since pure obligees incur zero direct loss (`β_i = 0`). -/
theorem expectedLoss_succ_le (h : net.HasSmallerNeighborRisk) (t : ℕ) :
    net.expectedLoss (t + 1) ≤ net.expectedLoss t := by
  rw [net.expectedLoss_eq_dotProduct_meanFailProb, net.expectedLoss_eq_dotProduct_meanFailProb]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases ho : net.IsPureObligee i
  · rw [net.loss_eq_zero_of_pureObligee i (net.isPureObligee_iff.mp ho), zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (net.meanFailProb_succ_le_of_isPrincipal h t ((net.isPrincipal_def i).symm ▸ ho))
      (net.loss_nonneg i)

/-- Under `HasSmallerNeighborRisk`, expected global financial loss `t ↦ E[L(X^t)]` is antitone. -/
theorem antitone_expectedLoss (h : net.HasSmallerNeighborRisk) : Antitone net.expectedLoss :=
  antitone_nat_of_succ_le (net.expectedLoss_succ_le h)

/-- Under `HasSmallerNeighborRisk`, stationary expected global financial loss is at most time-`t`
expected global financial loss (`E[L(X^∞)] ≤ E[L(X^t)]`). -/
theorem stationaryExpectedLoss_le_expectedLoss (h : net.HasSmallerNeighborRisk) (t : ℕ) :
    net.stationaryExpectedLoss ≤ net.expectedLoss t :=
  le_of_tendsto net.tendsto_expectedLoss
    (eventually_atTop.mpr ⟨t, fun _ hts ↦ net.antitone_expectedLoss h hts⟩)

/-- Under `HasSmallerNeighborRisk`, stationary expected global financial loss does not exceed
initial independent-failure expected loss (`E[L(X^∞)] ≤ E[L(X^0)]`). -/
theorem stationaryExpectedLoss_le_expectedLoss_zero (h : net.HasSmallerNeighborRisk) :
    net.stationaryExpectedLoss ≤ net.expectedLoss 0 :=
  net.stationaryExpectedLoss_le_expectedLoss h 0

end ReverseTimeMonotonicity

/-! ### 5. Strict Neighbor-Risk Margin and Quantitative Amplification Gap -/

section StrictlyLargerNeighborRiskDef

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Every intermediary `i` has contract-weighted incoming neighbor risk exceeding its own
idiosyncratic risk by a relative margin `δ > 0`:
`δ * r_i ≤ (∑_{j ∈ δ_in(i)} w_{ij} r_j) - r_i`. -/
def HasStrictlyLargerNeighborRisk (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ i : V, net.IsIntermediary i →
    δ * net.risk i ≤ (∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j) - net.risk i

lemma hasStrictlyLargerNeighborRisk_def (δ : ℝ) :
    net.HasStrictlyLargerNeighborRisk δ =
      (0 < δ ∧ ∀ i : V, net.IsIntermediary i →
        δ * net.risk i ≤
          (∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j) - net.risk i) := by rfl

@[simp, grind =]
lemma hasStrictlyLargerNeighborRisk_iff {δ : ℝ} :
    net.HasStrictlyLargerNeighborRisk δ ↔
      0 < δ ∧ ∀ i : V, net.IsIntermediary i →
        δ * net.risk i ≤
          (∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j) - net.risk i := by rfl

lemma HasStrictlyLargerNeighborRisk.pos {net : ContractorNetwork V} {δ : ℝ}
    (h : net.HasStrictlyLargerNeighborRisk δ) : 0 < δ :=
  h.1

/-- Strict neighbor-risk dominance `HasStrictlyLargerNeighborRisk δ` implies
`HasLargerNeighborRisk`. -/
lemma HasStrictlyLargerNeighborRisk.hasLargerNeighborRisk {net : ContractorNetwork V} {δ : ℝ}
    (h : net.HasStrictlyLargerNeighborRisk δ) : net.HasLargerNeighborRisk := by
  intro i hi
  have hnn : 0 ≤ δ * net.risk i := mul_nonneg h.1.le (net.risk_nonneg i)
  linarith [h.2 i hi]

end StrictlyLargerNeighborRiskDef

section QuantitativeGap

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Finite-horizon cumulative risk-amplification factor matrix
`f_t(δ) = I + δ • ∑_{k < t} (A * W)^k * A`. -/
def gapFactorMatrix (δ : ℝ) (t : ℕ) : Matrix V V ℝ :=
  1 + δ • ∑ k ∈ Finset.range t, net.propMatrix ^ k * net.exposureMatrix

lemma gapFactorMatrix_def (δ : ℝ) (t : ℕ) :
    net.gapFactorMatrix δ t =
      1 + δ • ∑ k ∈ Finset.range t, net.propMatrix ^ k * net.exposureMatrix := by rfl

@[simp]
lemma gapFactorMatrix_zero (δ : ℝ) : net.gapFactorMatrix δ 0 = 1 := by
  simp [gapFactorMatrix_def]

lemma gapFactorMatrix_pos (δ : ℝ) {t : ℕ} (_ht : 0 < t) :
    net.gapFactorMatrix δ t =
      1 + δ • ∑ k ∈ Finset.range t,
        (net.exposureMatrix * net.weight) ^ k * net.exposureMatrix := by
  simp_rw [gapFactorMatrix_def, propMatrix_def]

lemma gapFactorMatrix_succ (δ : ℝ) (t : ℕ) :
    net.gapFactorMatrix δ (t + 1) =
      net.gapFactorMatrix δ t + δ • (net.propMatrix ^ t * net.exposureMatrix) := by
  rw [gapFactorMatrix_def, gapFactorMatrix_def, Finset.sum_range_succ, smul_add, add_assoc]

private lemma meanFailProb_succ_sub_eq_propMatrix_pow_mulVec :
    ∀ t : ℕ, net.meanFailProb (t + 1) - net.meanFailProb t =
      (net.propMatrix ^ t) *ᵥ (net.meanFailProb 1 - net.meanFailProb 0)
  | 0 => by rw [pow_zero, Matrix.one_mulVec]
  | t + 1 => by
    have hstep : net.meanFailProb (t + 2) - net.meanFailProb (t + 1) =
        net.propMatrix *ᵥ (net.meanFailProb (t + 1) - net.meanFailProb t) := by
      rw [net.meanFailProb_succ_propMatrix (t + 1), net.meanFailProb_succ_propMatrix t,
        add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
    rw [hstep, meanFailProb_succ_sub_eq_propMatrix_pow_mulVec t, Matrix.mulVec_mulVec, ← pow_succ']

private lemma one_add_mul_exposure_risk_le_propMatrix_mulVec {δ : ℝ}
    (h : net.HasStrictlyLargerNeighborRisk δ) (i : V) :
    (1 + δ) * (net.exposure i * net.risk i) ≤ (net.propMatrix *ᵥ net.risk) i := by
  have hrhs : (net.propMatrix *ᵥ net.risk) i =
      net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [net.propMatrix_apply i, mul_assoc, ← Finset.mul_sum]
    rw [← net.sum_inNeighborFinset_weight_mul]
  rw [hrhs]
  rcases net.role_trichotomy i with hp | hm | ho
  · rw [net.exposure_eq_zero_of_purePrincipal i (net.isPurePrincipal_iff.mp hp)]
    linarith
  · have hα : 0 ≤ net.exposure i := net.exposure_nonneg i
    have hmargin : (1 + δ) * net.risk i ≤
        ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j := by
      linarith [h.2 i hm]
    calc (1 + δ) * (net.exposure i * net.risk i)
        = net.exposure i * ((1 + δ) * net.risk i) := by ring
      _ ≤ net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.risk j :=
          mul_le_mul_of_nonneg_left hmargin hα
  · rw [net.risk_eq_zero_of_pureObligee i (net.isPureObligee_iff.mp ho), mul_zero, mul_zero]
    exact mul_nonneg (net.exposure_nonneg i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (net.weight_nonneg i j) (net.risk_nonneg j))

/-- Under `HasStrictlyLargerNeighborRisk δ`, time-`t` marginal failure probabilities satisfy the
cumulative amplification bound `f_t(δ) *ᵥ r ≤ m^t`. -/
theorem gapFactorMatrix_mulVec_risk_le_meanFailProb {δ : ℝ}
    (h : net.HasStrictlyLargerNeighborRisk δ) (t : ℕ) (i : V) :
    (net.gapFactorMatrix δ t *ᵥ net.risk) i ≤ net.meanFailProb t i := by
  have hstep0 : ∀ j : V,
      δ * (net.exposureMatrix *ᵥ net.risk) j ≤
        (net.meanFailProb 1 - net.meanFailProb 0) j := fun j ↦ by
    rw [Pi.sub_apply, net.meanFailProb_zero j, net.exposureMatrix_def, Matrix.mulVec_diagonal]
    have h1 := congrFun (net.meanFailProb_succ_propMatrix 0) j
    rw [Pi.add_apply, net.meanFailProb_zero_eq, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, net.exposureMatrix_def, Matrix.mulVec_diagonal] at h1
    linarith [net.one_add_mul_exposure_risk_le_propMatrix_mulVec h j]
  induction t with
  | zero =>
    rw [net.gapFactorMatrix_zero, Matrix.one_mulVec, net.meanFailProb_zero]
  | succ t ih =>
    have hinc :
        δ * ((net.propMatrix ^ t * net.exposureMatrix) *ᵥ net.risk) i ≤
          net.meanFailProb (t + 1) i - net.meanFailProb t i := by
      have hdiff := congrFun (net.meanFailProb_succ_sub_eq_propMatrix_pow_mulVec t) i
      rw [Pi.sub_apply] at hdiff
      rw [hdiff, ← Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hpow_nn := (net.isRowSubstochastic_propMatrix.pow t).nonneg i j
      calc δ * ((net.propMatrix ^ t) i j * (net.exposureMatrix *ᵥ net.risk) j)
          = (net.propMatrix ^ t) i j * (δ * (net.exposureMatrix *ᵥ net.risk) j) := by ring
        _ ≤ (net.propMatrix ^ t) i j * (net.meanFailProb 1 - net.meanFailProb 0) j :=
            mul_le_mul_of_nonneg_left (hstep0 j) hpow_nn
    rw [net.gapFactorMatrix_succ, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith

/-- As `t → ∞`, the cumulative amplification matrix `f_t(δ)` converges to
`I + δ • ((I - A * W)⁻¹ * A)`. -/
theorem tendsto_gapFactorMatrix (δ : ℝ) :
    Tendsto (net.gapFactorMatrix δ) atTop
      (𝓝 (1 + δ • ((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix))) := by
  have hhas : HasSum (fun k : ℕ ↦ net.propMatrix ^ k)
      (1 - net.exposureMatrix * net.weight)⁻¹ := by
    simpa only [← propMatrix_def] using net.hasSum_propMatrix_pow
  have hcont : Continuous
      (fun M : Matrix V V ℝ ↦ (1 : Matrix V V ℝ) + δ • (M * net.exposureMatrix)) := by
    fun_prop
  refine ((hcont.tendsto _).comp hhas.tendsto_sum_nat).congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [gapFactorMatrix_def, Finset.sum_mul]

/-- Under `HasStrictlyLargerNeighborRisk δ`, limiting node failure probabilities satisfy the
quantitative lower gap `δ * (((I - A * W)⁻¹ * A) *ᵥ r)_i ≤ m_i - r_i`. -/
theorem limitMeanProb_sub_risk_ge {δ : ℝ} (h : net.HasStrictlyLargerNeighborRisk δ) (i : V) :
    δ * (((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix) *ᵥ net.risk) i ≤
      net.limitMeanProb i - net.risk i := by
  have hcont_eval : Continuous (fun M : Matrix V V ℝ ↦ (M *ᵥ net.risk) i) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hlim_lhs :
      Tendsto (fun t : ℕ ↦ (net.gapFactorMatrix δ t *ᵥ net.risk) i) atTop
        (𝓝 (((1 + δ • ((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix)) *ᵥ
          net.risk) i)) :=
    (hcont_eval.tendsto _).comp (net.tendsto_gapFactorMatrix δ)
  have hle := le_of_tendsto_of_tendsto hlim_lhs (net.tendsto_meanFailProb i)
    (Eventually.of_forall fun t ↦ net.gapFactorMatrix_mulVec_risk_le_meanFailProb h t i)
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hle
  linarith

/-- Under `HasStrictlyLargerNeighborRisk δ`, stationary expected global financial loss exceeds
initial independent-failure expected loss by at least `δ * (β ⬝ᵥ (((I - A * W)⁻¹ * A) *ᵥ r))`. -/
theorem stationaryExpectedLoss_sub_expectedLoss_zero_ge {δ : ℝ}
    (h : net.HasStrictlyLargerNeighborRisk δ) :
    δ * (net.loss ⬝ᵥ
        (((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix) *ᵥ net.risk)) ≤
      net.stationaryExpectedLoss - net.expectedLoss 0 := by
  rw [net.stationaryExpectedLoss_eq_dotProduct_limitMeanProb, net.expectedLoss_zero,
    ← dotProduct_sub, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u := (((1 - net.exposureMatrix * net.weight)⁻¹ * net.exposureMatrix) *ᵥ net.risk) i
  calc δ * (net.loss i * u)
      = net.loss i * (δ * u) := by ring
    _ ≤ net.loss i * (net.limitMeanProb - net.risk) i :=
          mul_le_mul_of_nonneg_left (net.limitMeanProb_sub_risk_ge h i) (net.loss_nonneg i)

end QuantitativeGap

end ContractorNetwork

end Papers.arxiv_2511_05691
