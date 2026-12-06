module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_05877.AsymptoticRates
public import Papers.arxiv_2508_05877.ContinuousOR
public import Papers.arxiv_2508_05877.DTDRecourse
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.EuclideanRouting

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Asymptotic Rates and Worst-Case Ratio for the ECC-VRPSD

Formalization of Section 8.5 of `main_v2.tex`: the VRPSD with expected capacity constraints
(ECC-VRPSD), the asymptotic rate bounds under both OR and DTD recourse policies (Theorem 12),
tightness constructions via colocated deterministic and scaled Bernoulli demands (Proposition 7),
and the worst-case asymptotic ratio `3` over admissible models (Corollary 1).

## Main declarations
- **ECC-VRPSD formulation & bounds**: `IsECCVRPSDPartition`,
  `isECCVRPSDPartition_iff_isCVRPFeasible`, `isECCVRPSDPartition_iff_isPathPartition_meanDemand`,
  `eccVRPSDOptValueOR`, `eccVRPSDOptValueDTD`, `eccVRPSDOptValueOR_le_dtd`,
  `cvrpOptValue_le_eccVRPSDOptValueOR`, `cvrpOptValue_le_eccVRPSDOptValueDTD`,
  `eccVRPSDOptValueDTD_le_cvrpOptValue_mul`.
- **Asymptotic ECC rate (Theorem 12)**: `eccVRPSDOptValueOR_rate_ae`,
  `eccVRPSDOptValueDTD_rate_ae`.
- **Tightness constructions (Proposition 7)**: `colocatedDetModel`,
  `eccVRPSD_tightness_det_or`, `eccVRPSD_tightness_det_dtd`, `colocatedBernoulliModel`,
  `colocatedBernoulli_totalFailureTrips_eq_successes`, `colocatedBernoulli_dtdRecourse_eq`,
  `colocatedBernoulli_orRecourseReal_eq`, `eccVRPSD_tightness_bernoulli_or`,
  `eccVRPSD_tightness_bernoulli_dtd`.
- **Worst-case ratio (Corollary 1)**: `AdmissibleECCModel`, `eccRatioEssLimsupOR`,
  `eccRatioEssLimsupDTD`, `eccWorstCaseRatioSetOR`, `eccWorstCaseRatioSetDTD`,
  `eccRatioEssLimsupOR_le_alpha_add_one`, `eccRatioEssLimsupDTD_le_alpha_add_one`,
  `eccRatioEssLimsupOR_eq_of_ae_eq`, `eccRatioEssLimsupDTD_eq_of_ae_eq`,
  `eccVRPSD_worst_case_ratio_or`, `eccVRPSD_worst_case_ratio_dtd`.

## Source correspondence
- `main_v2.tex`, Section 8.5 (`main_v2.tex:1403-1490`):
  - Theorem 12 (`main_v2.tex:1407-1412`),
  - Proposition 7 (`main_v2.tex:1432-1445`),
  - Corollary 1 (`main_v2.tex:1464-1470`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### 1. ECC-VRPSD formulation and CVRP comparison -/

section ECCFormulation

/-- A finite collection `π` of routes on `Fin n` is feasible for the ECC-VRPSD with per-route
customer cap `κ` if it is a path partition with unit customer weights and capacity `κ`. -/
@[expose] def IsECCVRPSDPartition (n : ℕ) (κ : ℕ) (π : Finset (List (Fin n))) : Prop :=
  IsPathPartition (fun _ ↦ (1 : ℝ)) 1 (κ : ℝ) Finset.univ π.card π

lemma isECCVRPSDPartition_def (n : ℕ) (κ : ℕ) (π : Finset (List (Fin n))) :
    IsECCVRPSDPartition n κ π ↔
      IsPathPartition (fun _ ↦ (1 : ℝ)) 1 (κ : ℝ) Finset.univ π.card π := Iff.rfl

/-- `IsECCVRPSDPartition n κ π` coincides with `IsCVRPFeasible κ π`. -/
theorem isECCVRPSDPartition_iff_isCVRPFeasible (n : ℕ) (κ : ℕ) (π : Finset (List (Fin n))) :
    IsECCVRPSDPartition n κ π ↔ IsCVRPFeasible κ π := Iff.rfl

/-- For any `M : EuclideanIIDModel Ω`, unit-weight path partitions with cap `M.binPackingCap`
coincide with expected-demand path partitions with demand `M.meanDemand` and capacity `M.Q`. -/
theorem isECCVRPSDPartition_iff_isPathPartition_meanDemand {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (n : ℕ) (π : Finset (List (Fin n))) :
    IsECCVRPSDPartition n M.binPackingCap π ↔
      IsPathPartition (fun _ ↦ M.meanDemand) 1 M.Q Finset.univ π.card π := by
  have hpath : ∀ p : List (Fin n),
      IsFeasiblePath (fun _ ↦ (1 : ℝ)) 1 (M.binPackingCap : ℝ) p ↔
        IsFeasiblePath (fun _ ↦ M.meanDemand) 1 M.Q p := fun p ↦ by
    simp only [isFeasiblePath_iff, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul]
    constructor <;> rintro ⟨hne, hnd, hcap⟩ <;> refine ⟨hne, hnd, ?_⟩
    · have hle_nat : (pathNodes p).card ≤ M.binPackingCap := by exact_mod_cast hcap
      have hfloor : ((pathNodes p).card : ℝ) ≤ M.Q / M.meanDemand :=
        (Nat.le_floor_iff (div_nonneg M.Q_pos.le M.meanDemand_pos.le)).mp hle_nat
      exact (le_div_iff₀ M.meanDemand_pos).mp hfloor
    · have hfloor : ((pathNodes p).card : ℝ) ≤ M.Q / M.meanDemand :=
        (le_div_iff₀ M.meanDemand_pos).mpr hcap
      exact_mod_cast (Nat.le_floor_iff (div_nonneg M.Q_pos.le M.meanDemand_pos.le)).mpr hfloor
  constructor <;> rintro ⟨hcard, hfeas, hdisj, hcov⟩ <;> refine ⟨hcard, ?_, hdisj, hcov⟩
  · exact fun p hp ↦ (hpath p).mp (hfeas p hp)
  · exact fun p hp ↦ (hpath p).mpr (hfeas p hp)

/-- Optimal value `V^{E, OR}_n(ω)` of the ECC-VRPSD under the continuous-support OR policy
(`b^F = b^P = 0`). -/
@[expose] noncomputable def eccVRPSDOptValueOR {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (n : ℕ) (ω : Ω) : ℝ :=
  let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
  sInf ((fun π ↦ ∑ p ∈ π,
      (routeLen x p + orRecourseReal (eucMetricCost x) 0 0 M.Q (fun _ ↦ M.demandLaw) p)) ''
    {π | IsECCVRPSDPartition n M.binPackingCap π})

lemma eccVRPSDOptValueOR_def {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (n : ℕ) (ω : Ω) :
    eccVRPSDOptValueOR M n ω =
      let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
      sInf ((fun π ↦ ∑ p ∈ π,
          (routeLen x p + orRecourseReal (eucMetricCost x) 0 0 M.Q (fun _ ↦ M.demandLaw) p)) ''
        {π | IsECCVRPSDPartition n M.binPackingCap π}) := rfl

/-- Optimal value `V^{E, DTD}_n(ω)` of the ECC-VRPSD under the DTD policy (`b^F = 0`). -/
@[expose] noncomputable def eccVRPSDOptValueDTD {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (n : ℕ) (ω : Ω) : ℝ :=
  let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
  sInf ((fun π ↦ ∑ p ∈ π,
      (routeLen x p + dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p)) ''
    {π | IsECCVRPSDPartition n M.binPackingCap π})

lemma eccVRPSDOptValueDTD_def {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (n : ℕ) (ω : Ω) :
    eccVRPSDOptValueDTD M n ω =
      let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
      sInf ((fun π ↦ ∑ p ∈ π,
          (routeLen x p + dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p)) ''
        {π | IsECCVRPSDPartition n M.binPackingCap π}) := rfl

private lemma eccOptValue_nonneg_aux {n : ℕ} (x : Fin n → Euc2) (κ : ℕ) (rec : List (Fin n) → ℝ)
    (hrec : ∀ p, 0 ≤ rec p) :
    0 ≤ sInf ((fun π ↦ ∑ p ∈ π, (routeLen x p + rec p)) '' {π | IsECCVRPSDPartition n κ π}) := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨_, _, rfl⟩
  exact Finset.sum_nonneg fun p _ ↦ add_nonneg (routeLen_nonneg _ p) (hrec p)

private lemma eccOptValue_le_of_partition_aux {n : ℕ} (x : Fin n → Euc2) (κ : ℕ)
    (rec : List (Fin n) → ℝ) (hrec : ∀ p, 0 ≤ rec p) {π : Finset (List (Fin n))}
    (hπ : IsECCVRPSDPartition n κ π) :
    sInf ((fun π' ↦ ∑ p ∈ π', (routeLen x p + rec p)) '' {π' | IsECCVRPSDPartition n κ π'}) ≤
      ∑ p ∈ π, (routeLen x p + rec p) := by
  refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact Finset.sum_nonneg fun p _ ↦ add_nonneg (routeLen_nonneg _ p) (hrec p)

theorem eccVRPSDOptValueOR_nonneg {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (n : ℕ) (ω : Ω) : 0 ≤ eccVRPSDOptValueOR M n ω :=
  eccOptValue_nonneg_aux _ _ _ fun p ↦ orRecourseReal_nonneg _ le_rfl le_rfl M.Q _ p

theorem eccVRPSDOptValueDTD_nonneg {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (n : ℕ) (ω : Ω) : 0 ≤ eccVRPSDOptValueDTD M n ω :=
  eccOptValue_nonneg_aux _ _ _ fun p ↦ dtdRecourse_nonneg _ le_rfl M.Q M.P _ p

theorem eccVRPSDOptValueOR_le_of_partition {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (n : ℕ) (ω : Ω) {π : Finset (List (Fin n))} (hπ : IsECCVRPSDPartition n M.binPackingCap π) :
    eccVRPSDOptValueOR M n ω ≤ ∑ p ∈ π, (routeLen (fun i : Fin n ↦ M.X i.1 ω) p +
      orRecourseReal (eucMetricCost (fun i : Fin n ↦ M.X i.1 ω)) 0 0 M.Q
        (fun _ ↦ M.demandLaw) p) :=
  eccOptValue_le_of_partition_aux _ _ _ (fun p ↦ orRecourseReal_nonneg _ le_rfl le_rfl M.Q _ p) hπ

theorem eccVRPSDOptValueDTD_le_of_partition {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (n : ℕ) (ω : Ω) {π : Finset (List (Fin n))}
    (hπ : IsECCVRPSDPartition n M.binPackingCap π) :
    eccVRPSDOptValueDTD M n ω ≤ ∑ p ∈ π, (routeLen (fun i : Fin n ↦ M.X i.1 ω) p +
      dtdRecourse (eucMetricCost (fun i : Fin n ↦ M.X i.1 ω)) 0 M.Q M.P
        (fun i : Fin n ↦ M.ξ i.1) p) :=
  eccOptValue_le_of_partition_aux _ _ _ (fun p ↦ dtdRecourse_nonneg _ le_rfl M.Q M.P _ p) hπ

/-- For any realization `ω`, the ECC-VRPSD optimal value under OR never exceeds that under DTD. -/
theorem eccVRPSDOptValueOR_le_dtd {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (hμQ : M.meanDemand ≤ M.Q) (n : ℕ) (ω : Ω) :
    eccVRPSDOptValueOR M n ω ≤ eccVRPSDOptValueDTD M n ω := by
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isCVRPFeasible (n := n) (M.one_le_binPackingCap hμQ)
  refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine (eccVRPSDOptValueOR_le_of_partition M n ω hπ).trans ?_
  refine Finset.sum_le_sum fun p hp ↦ add_le_add le_rfl ?_
  exact orRecourseReal_le_dtdRecourse (eucMetricCost _) le_rfl le_rfl M.Q_pos
    (M.iIndep_ξ.precomp Fin.val_injective) (fun i ↦ M.hasLaw_ξ i.1)
    (fun i ↦ M.ξ_nonneg i.1) (fun i ↦ M.integrable_ξ i.1) (hπ.2.1 p hp).2.1

private lemma cvrpOptValue_le_sInf_add {n : ℕ} (x : Fin n → Euc2) (κ : ℕ)
    (rec : List (Fin n) → ℝ) (hrec : ∀ p, 0 ≤ rec p) :
    cvrpOptValue x κ ≤
      sInf ((fun π ↦ ∑ p ∈ π, (routeLen x p + rec p)) '' {π | IsECCVRPSDPartition n κ π}) := by
  by_cases hne : ∃ π, IsECCVRPSDPartition n κ π
  · rcases hne with ⟨π₀, hπ₀⟩
    refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact (cvrpOptValue_le_of_isCVRPFeasible x hπ).trans
      (Finset.sum_le_sum fun p _ ↦ le_add_of_nonneg_right (hrec p))
  · have hemp : {π : Finset (List (Fin n)) | IsECCVRPSDPartition n κ π} = ∅ := by
      ext π; exact ⟨fun h ↦ hne ⟨π, h⟩, False.elim⟩
    rw [cvrpOptValue_def]; simp_rw [← isECCVRPSDPartition_iff_isCVRPFeasible n]; simp [hemp]

/-- The deterministic CVRP optimal value is a lower bound on the ECC-VRPSD optimal value under
the OR policy. -/
theorem cvrpOptValue_le_eccVRPSDOptValueOR {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (n : ℕ) (ω : Ω) :
    cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap ≤ eccVRPSDOptValueOR M n ω :=
  cvrpOptValue_le_sInf_add _ M.binPackingCap _
    fun p ↦ orRecourseReal_nonneg _ le_rfl le_rfl M.Q _ p

/-- The deterministic CVRP optimal value is a lower bound on the ECC-VRPSD optimal value under
the DTD policy. -/
theorem cvrpOptValue_le_eccVRPSDOptValueDTD {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (n : ℕ) (ω : Ω) :
    cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap ≤ eccVRPSDOptValueDTD M n ω :=
  cvrpOptValue_le_sInf_add _ M.binPackingCap _
    fun p ↦ dtdRecourse_nonneg _ le_rfl M.Q M.P _ p

/-- Upper bound (Eq. (8.17), `main_v2.tex:1420`): under `μ ≤ Q`,
`V^{E, DTD}_n(ω) ≤ V^{CVRP}_n(ω) * (1 + κ * μ / Q)`. -/
theorem eccVRPSDOptValueDTD_le_cvrpOptValue_mul {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (hμQ : M.meanDemand ≤ M.Q) (n : ℕ) (ω : Ω) :
    eccVRPSDOptValueDTD M n ω ≤
      cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap *
        (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) := by
  let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
  obtain ⟨π, hπ, hcvrp⟩ := exists_isCVRPFeasible_eq_cvrpOptValue x (M.one_le_binPackingCap hμQ)
  refine (eccVRPSDOptValueDTD_le_of_partition M n ω hπ).trans ?_
  have hroute : ∀ p ∈ π, routeLen x p +
      dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p ≤
      routeLen x p * (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) := fun p hp ↦ by
    have hp_feas := hπ.2.1 p hp
    have hp_len : (p.length : ℝ) ≤ (M.binPackingCap : ℝ) := by
      have hcard : ((pathNodes p).card : ℝ) ≤ (M.binPackingCap : ℝ) := by simpa using hp_feas.2.2
      rwa [← pathNodes_card_eq_length hp_feas.2.1]
    have hdtd1 : dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p ≤
        dtdOrientedRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p :=
      min_le_left _ _
    have hdtd2 := dtdOrientedRecourse_le_routeLen_mul M x hp_feas.2.1
    have hmul : (p.length : ℝ) * M.meanDemand / M.Q ≤
        (M.binPackingCap : ℝ) * M.meanDemand / M.Q :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp_len M.meanDemand_pos.le) M.Q_pos.le
    have hdtd3 := mul_le_mul_of_nonneg_left hmul (routeLen_nonneg x p)
    linarith
  calc ∑ p ∈ π, (routeLen x p +
          dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p)
      ≤ ∑ p ∈ π, routeLen x p * (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) :=
        Finset.sum_le_sum hroute
    _ = (∑ p ∈ π, routeLen x p) * (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) :=
        (Finset.sum_mul _ _ _).symm
    _ = cvrpOptValue x M.binPackingCap * (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) := by
        rw [hcvrp]

end ECCFormulation

/-! ### 2. Theorem 12: Asymptotic rate of the ECC-VRPSD -/

section ECCRate

private lemma binPackingAlpha_mul_one_add_cap {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (hμQ : M.meanDemand ≤ M.Q) :
    (M.binPackingAlpha * (2 * M.meanDemand * M.meanDist / M.Q)) *
        (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) =
      (M.binPackingAlpha + 1) * (2 * M.meanDemand * M.meanDist / M.Q) := by
  have hκ_pos : (0 : ℝ) < (M.binPackingCap : ℝ) := by exact_mod_cast M.one_le_binPackingCap hμQ
  have hQ : M.Q ≠ 0 := ne_of_gt M.Q_pos
  have hμ : M.meanDemand ≠ 0 := ne_of_gt M.meanDemand_pos
  have hκ : (M.binPackingCap : ℝ) ≠ 0 := ne_of_gt hκ_pos
  change (M.Q / (M.meanDemand * (M.binPackingCap : ℝ)) *
        (2 * M.meanDemand * M.meanDist / M.Q)) *
      (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) =
    (M.Q / (M.meanDemand * (M.binPackingCap : ℝ)) + 1) * (2 * M.meanDemand * M.meanDist / M.Q)
  field_simp [hQ, hμ, hκ]

private lemma isBoundedUnder_ecc_dtd_div {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (hμQ : M.meanDemand ≤ M.Q) (ω : Ω) {L : ℝ}
    (hcvrp : Tendsto (fun n : ℕ ↦
      cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap / (n : ℝ)) atTop (nhds L)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) := by
  rcases hcvrp.isBoundedUnder_le with ⟨C, hC⟩
  have hfac_nn : 0 ≤ 1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) M.meanDemand_pos.le)
      M.Q_pos.le)
  refine ⟨⟨C * (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q), ?_⟩,
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
      div_nonneg (eccVRPSDOptValueDTD_nonneg M n ω) (Nat.cast_nonneg n))⟩⟩
  rw [eventually_map] at hC ⊢
  filter_upwards [hC] with n hn
  have hdiv : eccVRPSDOptValueDTD M n ω / (n : ℝ) ≤
      (cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap / (n : ℝ)) *
        (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (eccVRPSDOptValueDTD_le_cvrpOptValue_mul M hμQ n ω)
      (Nat.cast_nonneg n)
  exact hdiv.trans (mul_le_mul_of_nonneg_right hn hfac_nn)

private lemma isBoundedUnder_ecc_or_div {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (hμQ : M.meanDemand ≤ M.Q) (ω : Ω) {L : ℝ}
    (hcvrp : Tendsto (fun n : ℕ ↦
      cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap / (n : ℝ)) atTop (nhds L)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) := by
  obtain ⟨⟨C, hC⟩, _⟩ := isBoundedUnder_ecc_dtd_div M hμQ ω hcvrp
  refine ⟨⟨C, ?_⟩, ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
    div_nonneg (eccVRPSDOptValueOR_nonneg M n ω) (Nat.cast_nonneg n))⟩⟩
  rw [eventually_map] at hC ⊢
  filter_upwards [hC] with n hn
  exact (div_le_div_of_nonneg_right (eccVRPSDOptValueOR_le_dtd M hμQ n ω)
    (Nat.cast_nonneg n)).trans hn

/-- Theorem 12 (`main_v2.tex:1407-1412`, DTD policy): under `μ ≤ Q`, almost surely the
per-customer DTD ECC-VRPSD optimal value has `liminf` at least `α * (2 * μ * dBar / Q)` and
`limsup` at most `(α + 1) * (2 * μ * dBar / Q)`. -/
theorem eccVRPSDOptValueDTD_rate_ae {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (hμQ : M.meanDemand ≤ M.Q) :
    ∀ᵐ ω ∂M.P,
      M.binPackingAlpha * (2 * M.meanDemand * M.meanDist / M.Q) ≤
        liminf (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop ∧
      liminf (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop ≤
        limsup (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop ∧
      limsup (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop ≤
        (M.binPackingAlpha + 1) * (2 * M.meanDemand * M.meanDist / M.Q) := by
  filter_upwards [haimovich_cvrp_ae M hμQ] with ω hcvrp
  have hbd := isBoundedUnder_ecc_dtd_div M hμQ ω hcvrp
  have hlo : M.binPackingAlpha * (2 * M.meanDemand * M.meanDist / M.Q) ≤
      liminf (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop := by
    rw [← hcvrp.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (cvrpOptValue_le_eccVRPSDOptValueDTD M n ω) (Nat.cast_nonneg n))
      hcvrp.isBoundedUnder_ge hbd.1.isCoboundedUnder_ge
  have hhi_lim : Tendsto (fun n ↦
      (cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap / (n : ℝ)) *
        (1 + (M.binPackingCap : ℝ) * M.meanDemand / M.Q)) atTop
      (nhds ((M.binPackingAlpha + 1) * (2 * M.meanDemand * M.meanDist / M.Q))) := by
    rw [← binPackingAlpha_mul_one_add_cap M hμQ]; exact hcvrp.mul tendsto_const_nhds
  have hhi : limsup (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop ≤
      (M.binPackingAlpha + 1) * (2 * M.meanDemand * M.meanDist / M.Q) := by
    rw [← hhi_lim.limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_) hbd.2.isCoboundedUnder_le
      hhi_lim.isBoundedUnder_le
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (eccVRPSDOptValueDTD_le_cvrpOptValue_mul M hμQ n ω)
      (Nat.cast_nonneg n)
  exact ⟨hlo, liminf_le_limsup hbd.1 hbd.2, hhi⟩

/-- Theorem 12 (`main_v2.tex:1407-1412`, OR policy): under `μ ≤ Q`, almost surely the per-customer
OR ECC-VRPSD optimal value has `liminf` at least `α * (2 * μ * dBar / Q)` and `limsup` at most
`(α + 1) * (2 * μ * dBar / Q)`. -/
theorem eccVRPSDOptValueOR_rate_ae {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (hμQ : M.meanDemand ≤ M.Q) :
    ∀ᵐ ω ∂M.P,
      M.binPackingAlpha * (2 * M.meanDemand * M.meanDist / M.Q) ≤
        liminf (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop ∧
      liminf (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop ≤
        limsup (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop ∧
      limsup (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop ≤
        (M.binPackingAlpha + 1) * (2 * M.meanDemand * M.meanDist / M.Q) := by
  filter_upwards [haimovich_cvrp_ae M hμQ, eccVRPSDOptValueDTD_rate_ae M hμQ] with ω hcvrp hdtd
  have hbd_or := isBoundedUnder_ecc_or_div M hμQ ω hcvrp
  have hbd_dtd := isBoundedUnder_ecc_dtd_div M hμQ ω hcvrp
  have hlo : M.binPackingAlpha * (2 * M.meanDemand * M.meanDist / M.Q) ≤
      liminf (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop := by
    rw [← hcvrp.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (cvrpOptValue_le_eccVRPSDOptValueOR M n ω) (Nat.cast_nonneg n))
      hcvrp.isBoundedUnder_ge hbd_or.1.isCoboundedUnder_ge
  have hhi_le : limsup (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop ≤
      limsup (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop :=
    limsup_le_limsup (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (eccVRPSDOptValueOR_le_dtd M hμQ n ω) (Nat.cast_nonneg n))
      hbd_or.2.isCoboundedUnder_le hbd_dtd.1
  exact ⟨hlo, liminf_le_limsup hbd_or.1 hbd_or.2, hhi_le.trans hdtd.2.2⟩

end ECCRate

/-! ### 3. Proposition 7: Tightness constructions via colocated customers -/

section ECCTightness

private lemma indepFun_const_left {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] (a : α) (f : Ω → β) :
    IndepFun (fun _ : Ω ↦ a) f P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases ha : a ∈ s
  · rw [show (fun _ : Ω ↦ a) ⁻¹' s = Set.univ by ext _; simp [ha], Set.univ_inter, measure_univ,
      one_mul]
  · rw [show (fun _ : Ω ↦ a) ⁻¹' s = ∅ by ext _; simp [ha], Set.empty_inter, measure_empty,
      zero_mul]

/-- Explicit `EuclideanIIDModel Unit` with customers colocated at `xStar` and deterministic
demands `ξ_i = μ`. -/
@[expose] noncomputable def colocatedDetModel (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q : ℝ)
    (hμ : 0 < μ) (hQ : 0 < Q) : EuclideanIIDModel Unit :=
  let P₀ : Measure Unit := Measure.dirac ()
  have hiIndep : iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ (xStar, μ)) P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases hmem : ∀ i ∈ S, (xStar, μ) ∈ sets i
    · rw [show (⋂ i ∈ S, (fun _ : Unit ↦ (xStar, μ)) ⁻¹' sets i) = Set.univ from by
        ext ⟨⟩; simpa using hmem, measure_univ]
      exact (Finset.prod_eq_one fun i hi ↦ by simp [hmem i hi, P₀]).symm
    · push Not at hmem; rcases hmem with ⟨i₀, hi₀, hnot⟩
      rw [show (⋂ i ∈ S, (fun _ : Unit ↦ (xStar, μ)) ⁻¹' sets i) = ∅ from by
        ext ⟨⟩; simpa using ⟨i₀, hi₀, hnot⟩, measure_empty]
      exact (Finset.prod_eq_zero hi₀ (by simp [hnot, P₀])).symm
  { P := P₀, X := fun _ _ ↦ xStar, ξ := fun _ _ ↦ μ, R := ‖xStar‖, Q := Q,
    X_meas := fun _ ↦ measurable_const, ξ_meas := fun _ ↦ measurable_const, iIndep := hiIndep,
    ident := fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable,
    indep_loc_dem := fun _ ↦ indepFun_const_left xStar (fun _ : Unit ↦ μ),
    R_nonneg := norm_nonneg _, X_norm_le := fun _ _ ↦ le_rfl, ξ_nonneg := fun _ _ ↦ hμ.le,
    ξ_integrable := integrable_const μ, Q_pos := hQ,
    meanDemand_pos := by simpa [P₀] using hμ, meanDist_pos := by simpa [P₀] using hx }

@[simp] lemma colocatedDetModel_Q (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q : ℝ)
    (hμ : 0 < μ) (hQ : 0 < Q) : (colocatedDetModel xStar hx μ Q hμ hQ).Q = Q := rfl

@[simp] lemma colocatedDetModel_X (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q : ℝ)
    (hμ : 0 < μ) (hQ : 0 < Q) (i : ℕ) (ω : Unit) :
    (colocatedDetModel xStar hx μ Q hμ hQ).X i ω = xStar := rfl

@[simp] lemma colocatedDetModel_ξ (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q : ℝ)
    (hμ : 0 < μ) (hQ : 0 < Q) (i : ℕ) (ω : Unit) :
    (colocatedDetModel xStar hx μ Q hμ hQ).ξ i ω = μ := rfl

@[simp] lemma colocatedDetModel_meanDemand (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q : ℝ)
    (hμ : 0 < μ) (hQ : 0 < Q) : (colocatedDetModel xStar hx μ Q hμ hQ).meanDemand = μ := by
  change ∫ _ : Unit, μ ∂Measure.dirac () = μ; simp

@[simp] lemma colocatedDetModel_meanDist (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q : ℝ)
    (hμ : 0 < μ) (hQ : 0 < Q) : (colocatedDetModel xStar hx μ Q hμ hQ).meanDist = ‖xStar‖ := by
  change ∫ _ : Unit, ‖xStar‖ ∂Measure.dirac () = ‖xStar‖; simp

/-- Under deterministic demands `ξ_i = M.meanDemand` and `M.meanDemand ≤ M.Q`, every ECC-feasible
route has zero DTD and OR recourse, so both ECC-VRPSD optimal values equal `cvrpOptValue`. -/
theorem eccVRPSDOptValue_eq_cvrp_of_det {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (hμQ : M.meanDemand ≤ M.Q) (hdet : ∀ i ω, M.ξ i ω = M.meanDemand) (n : ℕ) (ω : Ω) :
    eccVRPSDOptValueOR M n ω = cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap ∧
      eccVRPSDOptValueDTD M n ω = cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω) M.binPackingCap := by
  let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
  have hdtd_zero : ∀ p : List (Fin n), p.Nodup → p.length ≤ M.binPackingCap →
      dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p = 0 := by
    intro p _ hlen
    have hori_zero : ∀ q : List (Fin n), q.length ≤ M.binPackingCap →
        dtdOrientedRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) q = 0 := by
      intro q hqlen
      rw [dtdOrientedRecourse_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hemp : ∀ l : ℕ, dtdFailureEvent M.Q (fun i : Fin n ↦ M.ξ i.1) q j l = ∅ := fun l ↦ by
        ext ω'
        simp only [mem_dtdFailureEvent_iff, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        rw [show ∑ k : Fin (j.1 + 1), M.ξ (q[k.1]).1 ω' = ((j.1 + 1 : ℕ) : ℝ) * M.meanDemand by
          simp [hdet]]
        have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (M.binPackingCap : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt j.2).trans hqlen
        have hcap : (M.binPackingCap : ℝ) * M.meanDemand ≤ M.Q :=
          (le_div_iff₀ M.meanDemand_pos).mp
            (Nat.floor_le (div_nonneg M.Q_pos.le M.meanDemand_pos.le))
        exact (mul_le_mul_of_nonneg_right hj1 M.meanDemand_pos.le).trans
          (hcap.trans (le_mul_of_one_le_left M.Q_pos.le (by exact_mod_cast Nat.succ_pos l)))
      simp [hemp]
    rw [dtdRecourse_def, hori_zero p hlen, hori_zero p.reverse (by simpa using hlen), min_self]
  have hdtd_le : eccVRPSDOptValueDTD M n ω ≤ cvrpOptValue x M.binPackingCap := by
    obtain ⟨π, hπ, hcvrp⟩ := exists_isCVRPFeasible_eq_cvrpOptValue x (M.one_le_binPackingCap hμQ)
    refine (eccVRPSDOptValueDTD_le_of_partition M n ω hπ).trans ?_
    rw [hcvrp]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_feas := hπ.2.1 p hp
    have hlen : p.length ≤ M.binPackingCap := by
      have hcard : (pathNodes p).card ≤ M.binPackingCap := by simpa using hp_feas.2.2
      rwa [← pathNodes_card_eq_length hp_feas.2.1]
    rw [hdtd_zero p hp_feas.2.1 hlen, add_zero]
  have hle_or := cvrpOptValue_le_eccVRPSDOptValueOR M n ω
  have hle_dtd := eccVRPSDOptValueOR_le_dtd M hμQ n ω
  exact ⟨le_antisymm (hle_dtd.trans hdtd_le) hle_or, le_antisymm hdtd_le (hle_or.trans hle_dtd)⟩

private lemma meanDist_eq_norm_of_colocated {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (xStar : Euc2) (hx_loc : ∀ i ω, M.X i ω = xStar) :
    M.meanDist = ‖xStar‖ := by
  change ∫ ω : Ω, ‖M.X 0 ω‖ ∂M.P = ‖xStar‖; let _ := M.isProbabilityMeasure; simp [hx_loc]

/-- Proposition 7(i) (`main_v2.tex:1432-1438`, Eq. (8.18), OR policy): for deterministic demands
`ξ_i = μ ≤ Q` and customers colocated at `xStar` with `‖xStar‖ > 0`,
`V^{E, OR}_n / n → α * (2 * μ * ‖xStar‖ / Q)` a.s. -/
theorem eccVRPSD_tightness_det_or {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (xStar : Euc2) (hx_loc : ∀ i ω, M.X i ω = xStar) (hμQ : M.meanDemand ≤ M.Q)
    (hdet : ∀ i ω, M.ξ i ω = M.meanDemand) :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop
      (nhds (M.binPackingAlpha * (2 * M.meanDemand * ‖xStar‖ / M.Q))) := by
  rw [← meanDist_eq_norm_of_colocated M xStar hx_loc]
  exact (haimovich_cvrp_ae M hμQ).mono fun ω hω ↦
    hω.congr fun n ↦ by rw [(eccVRPSDOptValue_eq_cvrp_of_det M hμQ hdet n ω).1]

/-- Proposition 7(i) (`main_v2.tex:1432-1438`, Eq. (8.18), DTD policy): for deterministic demands
`ξ_i = μ ≤ Q` and customers colocated at `xStar` with `‖xStar‖ > 0`,
`V^{E, DTD}_n / n → α * (2 * μ * ‖xStar‖ / Q)` a.s. -/
theorem eccVRPSD_tightness_det_dtd {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (xStar : Euc2) (hx_loc : ∀ i ω, M.X i ω = xStar) (hμQ : M.meanDemand ≤ M.Q)
    (hdet : ∀ i ω, M.ξ i ω = M.meanDemand) :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop
      (nhds (M.binPackingAlpha * (2 * M.meanDemand * ‖xStar‖ / M.Q))) := by
  rw [← meanDist_eq_norm_of_colocated M xStar hx_loc]
  exact (haimovich_cvrp_ae M hμQ).mono fun ω hω ↦
    hω.congr fun n ↦ by rw [(eccVRPSDOptValue_eq_cvrp_of_det M hμQ hdet n ω).2]

private lemma bernoulliMeasure_nat_real_singleton (p : unitInterval) (k : ℕ) :
    (bernoulliMeasure (1 : ℕ) 0 p).real {k} =
      if k = 1 then (p : ℝ) else if k = 0 then 1 - (p : ℝ) else 0 := by
  rw [Measure.real, bernoulliMeasure_apply p (measurableSet_singleton k)]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · by_cases hk0 : k = 0
    · subst hk0; simp [unitInterval.coe_symm_eq]
    · simp [hk1, hk0, Ne.symm hk1, Ne.symm hk0]

private lemma integral_bernoulliMeasure_nat (p : unitInterval) (h : ℕ → ℝ) :
    ∫ b : ℕ, h b ∂(bernoulliMeasure (1 : ℕ) 0 p) = (p : ℝ) * h 1 + (1 - (p : ℝ)) * h 0 := by
  rw [integral_countable (integrable_bernoulliMeasure (1 : ℕ) 0 p h)]
  simp only [smul_eq_mul, bernoulliMeasure_nat_real_singleton]
  have hsupp : ∀ b ∉ ({0, 1} : Finset ℕ),
      (if b = 1 then (p : ℝ) else if b = 0 then 1 - (p : ℝ) else 0) * h b = 0 := fun b hb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb; simp [hb.1, hb.2]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
  simp only [zero_ne_one, ↓reduceIte]; ring

private noncomputable def bernoulliParam (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q)
    (hε : 0 < ε) : unitInterval :=
  ⟨μ / (Q + ε), div_nonneg hμ.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Explicit `EuclideanIIDModel (ℕ → ℕ)` with customers colocated at `xStar` and i.i.d.
scaled Bernoulli demands `ξ_i ~ (Q + ε) * Bern(μ / (Q + ε))`. -/
noncomputable def colocatedBernoulliModel (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) : EuclideanIIDModel (ℕ → ℕ) :=
  let prob := bernoulliParam μ Q ε hμ hμQ hε
  let ν₀ : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 prob
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ ν₀)
  let _ : IsProbabilityMeasure ν₀ := inferInstance
  let _ : IsProbabilityMeasure P₀ := inferInstance
  have heval_map : ∀ i : ℕ, P₀.map (fun ω : ℕ → ℕ ↦ ω i) = ν₀ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀)
  have hf_meas : Measurable (fun b : ℕ ↦ (xStar, (Q + ε) * (b : ℝ))) :=
    measurable_const.prodMk (measurable_const.mul measurable_from_top)
  have hX_meas : ∀ i : ℕ, Measurable (fun _ : ℕ → ℕ ↦ xStar) := fun _ ↦ measurable_const
  have hξ_meas : ∀ i : ℕ, Measurable (fun ω : ℕ → ℕ ↦ (Q + ε) * (ω i : ℝ)) := fun i ↦
    measurable_const.mul (measurable_from_top.comp (measurable_pi_apply i))
  have hident : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → ℕ ↦ (xStar, (Q + ε) * (ω i : ℝ)))
      (fun ω : ℕ → ℕ ↦ (xStar, (Q + ε) * (ω 0 : ℝ))) P₀ P₀ := fun i ↦ by
    refine ⟨((hX_meas i).prodMk (hξ_meas i)).aemeasurable,
      ((hX_meas 0).prodMk (hξ_meas 0)).aemeasurable, ?_⟩
    change P₀.map ((fun b : ℕ ↦ (xStar, (Q + ε) * (b : ℝ))) ∘ (fun ω ↦ ω i)) =
      P₀.map ((fun b : ℕ ↦ (xStar, (Q + ε) * (b : ℝ))) ∘ (fun ω ↦ ω 0))
    rw [← Measure.map_map hf_meas (measurable_pi_apply i),
      ← Measure.map_map hf_meas (measurable_pi_apply 0), heval_map i, heval_map 0]
  have hξ_int : Integrable (fun ω : ℕ → ℕ ↦ (Q + ε) * (ω 0 : ℝ)) P₀ := by
    have hint0 : Integrable (fun b : ℕ ↦ (Q + ε) * (b : ℝ)) (P₀.map (fun ω : ℕ → ℕ ↦ ω 0)) := by
      rw [heval_map 0]
      exact integrable_bernoulliMeasure (1 : ℕ) 0 prob (fun b : ℕ ↦ (Q + ε) * (b : ℝ))
    exact (integrable_map_measure (measurable_const.mul measurable_from_top).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hint0
  have hmean : ∫ ω : ℕ → ℕ, (Q + ε) * (ω 0 : ℝ) ∂P₀ = μ := by
    have h0 : ∫ b : ℕ, (Q + ε) * (b : ℝ) ∂ν₀ = μ := by
      rw [integral_bernoulliMeasure_nat]
      simp only [prob, bernoulliParam, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero]
      field_simp [(by linarith : Q + ε ≠ 0)]
    rwa [← heval_map 0, integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_const.mul measurable_from_top).aestronglyMeasurable] at h0
  { P := P₀, X := fun _ _ ↦ xStar, ξ := fun i ω ↦ (Q + ε) * (ω i : ℝ), R := ‖xStar‖, Q := Q,
    X_meas := hX_meas, ξ_meas := hξ_meas,
    iIndep := iIndepFun_infinitePi (X := fun (_ : ℕ) (b : ℕ) ↦ (xStar, (Q + ε) * (b : ℝ)))
      (fun _ ↦ hf_meas),
    ident := hident,
    indep_loc_dem := fun i ↦ indepFun_const_left xStar (fun ω : ℕ → ℕ ↦ (Q + ε) * (ω i : ℝ)),
    R_nonneg := norm_nonneg _, X_norm_le := fun _ _ ↦ le_rfl,
    ξ_nonneg := fun i ω ↦ mul_nonneg (by linarith) (Nat.cast_nonneg _), ξ_integrable := hξ_int,
    Q_pos := lt_of_lt_of_le hμ hμQ, meanDemand_pos := by rw [hmean]; exact hμ,
    meanDist_pos := by simpa using hx }

@[simp] lemma colocatedBernoulliModel_Q (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).Q = Q := by dsimp [colocatedBernoulliModel]

@[simp] lemma colocatedBernoulliModel_X (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) (i : ℕ) (ω : ℕ → ℕ) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).X i ω = xStar := by
  dsimp [colocatedBernoulliModel]

@[simp] lemma colocatedBernoulliModel_ξ (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) (i : ℕ) (ω : ℕ → ℕ) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).ξ i ω = (Q + ε) * (ω i : ℝ) := by
  dsimp [colocatedBernoulliModel]

@[simp] lemma colocatedBernoulliModel_meanDemand (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).meanDemand = μ := by
  let prob := bernoulliParam μ Q ε hμ hμQ hε
  let ν₀ : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 prob
  have heval : (Measure.infinitePi (fun _ : ℕ ↦ ν₀)).map (fun ω : ℕ → ℕ ↦ ω 0) = ν₀ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) 0
  have h0 : ∫ b : ℕ, (Q + ε) * (b : ℝ) ∂ν₀ = μ := by
    rw [integral_bernoulliMeasure_nat]
    simp only [prob, bernoulliParam, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero]
    field_simp [(by linarith [lt_of_lt_of_le hμ hμQ] : Q + ε ≠ 0)]
  rw [← heval, integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_const.mul measurable_from_top).aestronglyMeasurable] at h0
  exact h0

@[simp] lemma colocatedBernoulliModel_meanDist (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).meanDist = ‖xStar‖ := by
  let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
  let _ := M.isProbabilityMeasure
  change ∫ ω : ℕ → ℕ, ‖xStar‖ ∂M.P = ‖xStar‖; simp

lemma colocatedBernoulliModel_binPackingCap (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).binPackingCap = Nat.floor (Q / μ) := by
  change Nat.floor ((colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).Q /
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).meanDemand) = Nat.floor (Q / μ)
  rw [colocatedBernoulliModel_Q, colocatedBernoulliModel_meanDemand]

lemma colocatedBernoulliModel_binPackingAlpha (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ)
    (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).binPackingAlpha =
      Q / (μ * (Nat.floor (Q / μ) : ℝ)) := by
  let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
  change M.Q / (M.meanDemand * (M.binPackingCap : ℝ)) = Q / (μ * (Nat.floor (Q / μ) : ℝ))
  rw [colocatedBernoulliModel_Q, colocatedBernoulliModel_meanDemand,
    colocatedBernoulliModel_binPackingCap]

private lemma colocatedBernoulliModel_ae_zero_or_one (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) :
    ∀ᵐ ω ∂(colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).P,
      ∀ i : ℕ, ω i = 0 ∨ ω i = 1 := by
  let prob := bernoulliParam μ Q ε hμ hμQ hε
  let ν₀ : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 prob
  have hP : (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).P =
      Measure.infinitePi (fun _ : ℕ ↦ ν₀) := by dsimp [colocatedBernoulliModel]
  rw [hP, ae_all_iff]
  intro i
  have h01 : ν₀ ({0, 1}ᶜ : Set ℕ) = 0 := by
    refine bernoulliMeasure_apply_of_notMem_of_notMem prob
      (MeasurableSet.compl (by measurability)) ?_ ?_ <;> simp
  have hpre : {ω : ℕ → ℕ | ¬ (ω i = 0 ∨ ω i = 1)} = (fun ω : ℕ → ℕ ↦ ω i) ⁻¹' ({0, 1}ᶜ) := by
    ext ω; simp
  rw [ae_iff, hpre, ← Measure.map_apply (measurable_pi_apply i)
    (MeasurableSet.compl (by measurability)), Measure.infinitePi_map_eval, h01]

private lemma colocatedBernoulliModel_prob_eq_one (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) (i : ℕ) :
    (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).P.real {ω : ℕ → ℕ | ω i = 1} =
      μ / (Q + ε) := by
  let prob := bernoulliParam μ Q ε hμ hμQ hε
  let ν₀ : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 prob
  have hP : (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).P =
      Measure.infinitePi (fun _ : ℕ ↦ ν₀) := by dsimp [colocatedBernoulliModel]
  rw [hP, Measure.real, show {ω : ℕ → ℕ | ω i = 1} = (fun ω : ℕ → ℕ ↦ ω i) ⁻¹' {1} by ext; simp,
    ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 1),
    Measure.infinitePi_map_eval]
  change ν₀.real {1} = μ / (Q + ε)
  rw [bernoulliMeasure_nat_real_singleton]; simp [prob, bernoulliParam]

/-- Pathwise characterization of the DTD failure event along a route of length at most `κ`
for the scaled Bernoulli model with `ε ≤ Q / κ` (`R^DTD_k = M_k` step-by-step). -/
theorem colocatedBernoulli_dtdFailureEvent_iff (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) {n : ℕ} {p : List (Fin n)}
    (hp_len : p.length ≤ Nat.floor (Q / μ)) (j : Fin p.length) (l : ℕ)
    {ω : ℕ → ℕ} (hω : ∀ k, ω k = 0 ∨ ω k = 1) :
    ω ∈ dtdFailureEvent Q (fun i : Fin n ↦
        (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).ξ i.1) p j l ↔
      ω (p[j]).1 = 1 ∧ (∑ k : Fin j.1, ω (p[k.1]).1) = l := by
  let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
  have hQ_pos : 0 < Q := lt_of_lt_of_le hμ hμQ
  let m : ℕ := ∑ k : Fin j.1, ω (p[k.1]).1
  have hm_le_j : m ≤ j.1 :=
    (Finset.sum_le_sum (g := fun _ ↦ 1) fun k _ ↦ by
      rcases hω (p[k.1]).1 with h | h <;> simp [h]).trans_eq (by simp)
  have hκ_pos : (0 : ℝ) < (Nat.floor (Q / μ) : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr ((one_le_div hμ).mpr hμQ)
  have hm1_ε : ((m + 1 : ℕ) : ℝ) * ε ≤ Q :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt
      (lt_of_le_of_lt hm_le_j j.2)).trans hp_len :
        ((m + 1 : ℕ) : ℝ) ≤ (Nat.floor (Q / μ) : ℝ)) hε.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ hκ_pos).mp hε_le)
  have hm_ε_lt : (m : ℝ) * ε < Q := by
    have : ((m + 1 : ℕ) : ℝ) * ε = (m : ℝ) * ε + ε := by push_cast; ring
    linarith
  have hS_pre : (∑ k : Fin j.1, M.ξ (p[k.1]).1 ω) = (m : ℝ) * Q + (m : ℝ) * ε := by
    simp only [M, colocatedBernoulliModel_ξ, ← Finset.mul_sum]
    rw [show (∑ k : Fin j.1, (ω (p[k.1]).1 : ℝ)) = (m : ℝ) by simp [m, Nat.cast_sum]]; ring
  have hS_post : (∑ k : Fin (j.1 + 1), M.ξ (p[k.1]).1 ω) =
      (m : ℝ) * Q + (m : ℝ) * ε + (Q + ε) * (ω (p[j]).1 : ℝ) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    change (∑ k : Fin j.1, M.ξ (p[k.1]).1 ω) + M.ξ (p[j]).1 ω = _
    rw [hS_pre, colocatedBernoulliModel_ξ]
  rw [mem_dtdFailureEvent_iff]
  change (∑ k : Fin j.1, M.ξ (p[k.1]).1 ω) ≤ ((l + 1 : ℕ) : ℝ) * Q ∧
      ((l + 1 : ℕ) : ℝ) * Q < (∑ k : Fin (j.1 + 1), M.ξ (p[k.1]).1 ω) ↔ _
  rw [hS_pre, hS_post]
  rcases hω (p[j]).1 with hj0 | hj1
  · simp only [hj0, Nat.cast_zero, mul_zero, add_zero, zero_ne_one, false_and, iff_false, not_and]
    exact fun hle ↦ not_lt.mpr hle
  · simp only [hj1, Nat.cast_one, mul_one, true_and]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hhi' : ((l + 1 : ℕ) : ℝ) * Q < ((m + 2 : ℕ) : ℝ) * Q := by
        have h1 : (m : ℝ) * Q + (m : ℝ) * ε + (Q + ε) =
            ((m + 1 : ℕ) : ℝ) * Q + ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
        have h2 : ((m + 2 : ℕ) : ℝ) * Q = ((m + 1 : ℕ) : ℝ) * Q + Q := by push_cast; ring
        linarith
      have hl_le : l ≤ m := by
        have hnat : l + 1 < m + 2 := by exact_mod_cast lt_of_mul_lt_mul_right hhi' hQ_pos.le
        omega
      by_cases hm0 : m = 0
      · omega
      · have hm_pos : 0 < (m : ℝ) * ε := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) hε
        have hnat : m < l + 1 := by
          exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * Q < ((l + 1 : ℕ) : ℝ) * Q)
            hQ_pos.le
        omega
    · rintro rfl
      have hmq : ((m + 1 : ℕ) : ℝ) * Q = (m : ℝ) * Q + Q := by push_cast; ring
      exact ⟨by linarith, by linarith [mul_nonneg (Nat.cast_nonneg m) hε.le]⟩

/-- Pathwise total DTD restocking trips along any ECC-feasible route equals the total number of
Bernoulli successes along the route (`R^DTD_k = M_k`). -/
theorem colocatedBernoulli_totalFailureTrips_eq_successes (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) {n : ℕ} {p : List (Fin n)}
    (hp_len : p.length ≤ Nat.floor (Q / μ)) {ω : ℕ → ℕ} (hω : ∀ k, ω k = 0 ∨ ω k = 1) :
    failureTripsReal Q (∑ j : Fin p.length,
        (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).ξ (p[j]).1 ω) Q =
      ∑ j : Fin p.length, ω (p[j]).1 := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le hμ hμQ
  let m : ℕ := ∑ j : Fin p.length, ω (p[j]).1
  have hm_le : m ≤ p.length :=
    (Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦
      show ω (p[j]).1 ≤ 1 from by rcases hω (p[j]).1 with h | h <;> omega).trans_eq (by simp)
  have hκ_pos : (0 : ℝ) < (Nat.floor (Q / μ) : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr ((one_le_div hμ).mpr hμQ)
  have hm_ε : (m : ℝ) * ε ≤ Q :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le.trans hp_len :
      (m : ℝ) ≤ (Nat.floor (Q / μ) : ℝ)) hε.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ hκ_pos).mp hε_le)
  have hS : (∑ j : Fin p.length,
      (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).ξ (p[j]).1 ω) =
      (m : ℝ) * Q + (m : ℝ) * ε := by
    simp only [colocatedBernoulliModel_ξ, ← Finset.mul_sum]
    rw [show (∑ j : Fin p.length, (ω (p[j]).1 : ℝ)) = (m : ℝ) by simp [m, Nat.cast_sum]]; ring
  rw [hS]
  by_cases hm0 : m = 0
  · change failureTripsReal Q ((m : ℝ) * Q + (m : ℝ) * ε) Q = m
    rw [hm0]; simp [failureTripsReal_eq_zero_of_le hQ_pos.le]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hmε_pos : 0 < (m : ℝ) * ε := mul_pos (by exact_mod_cast hm1) hε
    have hgt : Q < (m : ℝ) * Q + (m : ℝ) * ε := by
      linarith [le_mul_of_one_le_left hQ_pos.le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
    rw [failureTripsReal_of_lt hgt]
    refine (Nat.ceil_eq_iff hm0).mpr ⟨?_, (div_le_iff₀ hQ_pos).mpr (by linarith)⟩
    rw [Nat.cast_sub hm1, Nat.cast_one, lt_div_iff₀ hQ_pos]; linarith

/-- Exact oriented DTD expected recourse for an ECC-feasible route in the colocated scaled
Bernoulli model: `E[R^DTD_p] * 2‖x^*‖ = p.length * (μ / (Q + ε)) * (2‖x^*‖)`. -/
theorem colocatedBernoulli_dtdOrientedRecourse_eq (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) {n : ℕ} {p : List (Fin n)}
    (hp_len : p.length ≤ Nat.floor (Q / μ)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    let x : Fin n → Euc2 := fun _ ↦ xStar
    dtdOrientedRecourse (eucMetricCost x) 0 Q M.P (fun i : Fin n ↦ M.ξ i.1) p =
      (p.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) := by
  intro M x
  let _ : IsProbabilityMeasure M.P := M.isProbabilityMeasure
  let S_ae : Set (ℕ → ℕ) := {ω | ∀ i : ℕ, ω i = 0 ∨ ω i = 1}
  have hS_meas : MeasurableSet S_ae := by
    rw [show S_ae = ⋂ i : ℕ, {ω : ℕ → ℕ | ω i = 0 ∨ ω i = 1} from by ext ω; simp [S_ae]]
    exact MeasurableSet.iInter fun i ↦ ((measurable_pi_apply i) (measurableSet_singleton 0)).union
      ((measurable_pi_apply i) (measurableSet_singleton 1))
  have hS_compl : M.P S_aeᶜ = 0 := by
    change M.P {ω : ℕ → ℕ | ¬ ∀ i : ℕ, ω i = 0 ∨ ω i = 1} = 0
    rw [← ae_iff]; exact colocatedBernoulliModel_ae_zero_or_one xStar hx μ Q ε hμ hμQ hε
  rw [dtdOrientedRecourse_def]
  have hstep : ∀ j : Fin p.length,
      (∑' l : ℕ, M.P.real (dtdFailureEvent Q (fun i : Fin n ↦ M.ξ i.1) p j l)) *
          failureCost (eucMetricCost x) 0 (p[j]) = (μ / (Q + ε)) * (2 * ‖xStar‖) := fun j ↦ by
    let E : ℕ → Set (ℕ → ℕ) := fun l ↦ dtdFailureEvent Q (fun i : Fin n ↦ M.ξ i.1) p j l ∩ S_ae
    have hE_meas : ∀ l : ℕ, MeasurableSet (E l) := fun l ↦
      (((Finset.measurable_sum _ fun k _ ↦ M.ξ_meas _) measurableSet_Iic).inter
        ((Finset.measurable_sum _ fun k _ ↦ M.ξ_meas _) measurableSet_Ioi)).inter hS_meas
    have hE_disj : Pairwise (fun l₁ l₂ ↦ Disjoint (E l₁) (E l₂)) := fun l₁ l₂ hne ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne
        (((colocatedBernoulli_dtdFailureEvent_iff xStar hx μ Q ε hμ hμQ hε hε_le
            hp_len j l₁ h₁.2).mp h₁.1).2.symm.trans
          ((colocatedBernoulli_dtdFailureEvent_iff xStar hx μ Q ε hμ hμQ hε hε_le
            hp_len j l₂ h₂.2).mp h₂.1).2)
    have hE_union : (⋃ l : ℕ, E l) = {ω : ℕ → ℕ | ω (p[j]).1 = 1} ∩ S_ae := by
      ext ω; simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨l, hm, hS⟩ ↦ ⟨((colocatedBernoulli_dtdFailureEvent_iff xStar hx μ Q ε hμ hμQ hε
          hε_le hp_len j l hS).mp hm).1, hS⟩,
        fun ⟨h1, hS⟩ ↦ ⟨_, (colocatedBernoulli_dtdFailureEvent_iff xStar hx μ Q ε hμ hμQ hε hε_le
          hp_len j _ hS).mpr ⟨h1, rfl⟩, hS⟩⟩
    have hP_inter : ∀ A : Set (ℕ → ℕ), M.P (A ∩ S_ae) = M.P A := fun A ↦ by
      rw [← measure_inter_add_sdiff A hS_meas, measure_mono_null (Set.sdiff_subset_compl A S_ae)
        hS_compl, add_zero]
    have htsum_enn : (∑' l : ℕ, M.P (dtdFailureEvent Q (fun i : Fin n ↦ M.ξ i.1) p j l)) =
        M.P {ω : ℕ → ℕ | ω (p[j]).1 = 1} := by
      simp_rw [← hP_inter (dtdFailureEvent Q (fun i : Fin n ↦ M.ξ i.1) p j _)]
      change (∑' l : ℕ, M.P (E l)) = _
      rw [← measure_iUnion hE_disj hE_meas, hE_union, hP_inter]
    have hP_sum : (∑' l : ℕ, M.P.real (dtdFailureEvent Q (fun i : Fin n ↦ M.ξ i.1) p j l)) =
        M.P.real {ω : ℕ → ℕ | ω (p[j]).1 = 1} := by
      have htsum_real := ENNReal.tsum_toReal_eq (fun l : ℕ ↦
        measure_ne_top M.P (dtdFailureEvent Q (fun i : Fin n ↦ M.ξ i.1) p j l))
      simp only [Measure.real] at htsum_real ⊢; rw [← htsum_real, htsum_enn]
    rw [hP_sum, colocatedBernoulliModel_prob_eq_one]
    simp [failureCost_eucMetricCost, x]
  simp_rw [hstep, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Exact unoriented DTD expected recourse for an ECC-feasible route in the colocated scaled
Bernoulli model. -/
theorem colocatedBernoulli_dtdRecourse_eq (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) {n : ℕ} {p : List (Fin n)}
    (hp_len : p.length ≤ Nat.floor (Q / μ)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    let x : Fin n → Euc2 := fun _ ↦ xStar
    dtdRecourse (eucMetricCost x) 0 Q M.P (fun i : Fin n ↦ M.ξ i.1) p =
      (p.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) := by
  intro M x
  rw [dtdRecourse_def,
    colocatedBernoulli_dtdOrientedRecourse_eq xStar hx μ Q ε hμ hμQ hε hε_le hp_len,
    colocatedBernoulli_dtdOrientedRecourse_eq xStar hx μ Q ε hμ hμQ hε hε_le
      (by simpa using hp_len),
    List.length_reverse, min_self]

/-- Lower bound on `orCostToGoReal` for any path and residual capacity `q ∈ [0, Q]` in the
colocated scaled Bernoulli model: every success `Q + ε > Q` forces at least one restock. -/
theorem colocatedBernoulli_orCostToGoReal_ge (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) {n : ℕ} :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    let x : Fin n → Euc2 := fun _ ↦ xStar
    ∀ (p : List (Fin n)) (prev : Option (Fin n)) {q : ℝ}, q ∈ Set.Icc 0 Q →
      (p.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) ≤
        orCostToGoReal (eucMetricCost x) 0 0 Q (fun _ ↦ M.demandLaw) prev p q := by
  intro M x p
  have hQ_pos : 0 < Q := lt_of_lt_of_le hμ hμQ
  let prob := bernoulliParam μ Q ε hμ hμQ hε
  let ν₀ : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 prob
  have hlaw_eq : M.demandLaw = ν₀.map (fun b : ℕ ↦ (Q + ε) * (b : ℝ)) := by
    change M.P.map (M.ξ 0) = _
    have hP_eq : M.P = Measure.infinitePi (fun _ : ℕ ↦ ν₀) := by dsimp [M, colocatedBernoulliModel]
    rw [show M.ξ 0 = (fun b : ℕ ↦ (Q + ε) * (b : ℝ)) ∘ (fun ω : ℕ → ℕ ↦ ω 0) by ext; simp [M],
      ← Measure.map_map (Measurable.of_discrete (f := fun b : ℕ ↦ (Q + ε) * (b : ℝ)))
        (measurable_pi_apply 0), hP_eq, Measure.infinitePi_map_eval]
  let _ : IsProbabilityMeasure M.demandLaw := M.isProbabilityMeasure_demandLaw
  induction p with
  | nil => intro _ q _; simp
  | cons v rest ih =>
    intro prev q hq
    have hproc : ∀ q' : ℝ, q' ∈ Set.Icc 0 Q →
        ((v :: rest).length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) ≤
          orProceedReal (eucMetricCost x) 0 0 Q (fun _ ↦ M.demandLaw) v rest q' := fun q' hq' ↦ by
      rw [orProceedReal_def]
      let g : ℝ → ℝ := fun s ↦ failureCost (eucMetricCost x) 0 v * (failureTripsReal Q s q' : ℝ) +
        orCostToGoReal (eucMetricCost x) 0 0 Q (fun _ ↦ M.demandLaw) (some v) rest
          (residualAfterReal Q s q')
      have hft_m : Measurable fun s : ℝ ↦ (failureTripsReal Q s q' : ℝ) :=
        measurable_from_top.comp (Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const
          (Nat.ceil_mono.measurable.comp ((measurable_id.sub_const q').div_const Q)))
      have hg_meas : Measurable g := (measurable_const.mul hft_m).add
        ((measurable_orCostToGoReal (eucMetricCost x) 0 0 Q (fun _ ↦ M.demandLaw)
          (some v) rest).comp (((hft_m.mul_const Q).add_const q').sub measurable_id))
      have hint_eq : ∫ s : ℝ, g s ∂M.demandLaw =
          (prob : ℝ) * g (Q + ε) + (1 - (prob : ℝ)) * g 0 := by
        rw [hlaw_eq, integral_map Measurable.of_discrete.aemeasurable hg_meas.aestronglyMeasurable,
          integral_bernoulliMeasure_nat]
        simp [mul_one, mul_zero]
      change ∫ s : ℝ, g s ∂M.demandLaw ≥ _
      rw [hint_eq]
      have hres_Qε : residualAfterReal Q (Q + ε) q' ∈ Set.Icc 0 Q :=
        ⟨residualAfterReal_nonneg hQ_pos,
          residualAfterReal_le hQ_pos (by linarith : Q + ε ≥ 0) hq'.2⟩
      have hres_0 : residualAfterReal Q 0 q' ∈ Set.Icc 0 Q :=
        ⟨residualAfterReal_nonneg hQ_pos, residualAfterReal_le hQ_pos le_rfl hq'.2⟩
      have hft_ge : (1 : ℝ) ≤ (failureTripsReal Q (Q + ε) q' : ℝ) := by
        exact_mod_cast failureTripsReal_pos_of_lt hQ_pos (by linarith [hq'.2])
      have hg_Qε : 2 * ‖xStar‖ + (rest.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) ≤ g (Q + ε) := by
        have h1 : 2 * ‖xStar‖ ≤ failureCost (eucMetricCost x) 0 v *
            (failureTripsReal Q (Q + ε) q' : ℝ) := by
          rw [show failureCost (eucMetricCost x) 0 v = 2 * ‖xStar‖ by
            simp [failureCost_eucMetricCost, x]]
          exact le_mul_of_one_le_right (by positivity) hft_ge
        linarith [ih (some v) hres_Qε]
      have hg_0 : (rest.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) ≤ g 0 := by
        have hnn : 0 ≤ failureCost (eucMetricCost x) 0 v * (failureTripsReal Q 0 q' : ℝ) :=
          mul_nonneg (failureCost_nonneg _ le_rfl v) (Nat.cast_nonneg _)
        linarith [ih (some v) hres_0]
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hg_Qε prob.2.1)
        (mul_le_mul_of_nonneg_left hg_0 (sub_nonneg.mpr prob.2.2))
      have hprob : (prob : ℝ) = μ / (Q + ε) := rfl
      have heq_lhs : (prob : ℝ) * (2 * ‖xStar‖ +
            (rest.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖)) +
          (1 - (prob : ℝ)) * ((rest.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖)) =
          ((v :: rest).length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) := by
        rw [hprob]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      exact le_trans heq_lhs.ge hcomb
    rw [orCostToGoReal_cons]
    exact le_min (hproc q hq) ((hproc Q ⟨hQ_pos.le, le_rfl⟩).trans
      (le_add_of_nonneg_left (preventiveCost_nonneg _ le_rfl prev (some v))))

/-- Exact unoriented OR expected recourse for an ECC-feasible route in the colocated scaled
Bernoulli model: `E[R^OR_p] = E[R^DTD_p] = p.length * (μ / (Q + ε))` (scaled by `2‖x^*‖`). -/
theorem colocatedBernoulli_orRecourseReal_eq (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) {n : ℕ} {p : List (Fin n)}
    (hp : p.Nodup) (hp_len : p.length ≤ Nat.floor (Q / μ)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    let x : Fin n → Euc2 := fun _ ↦ xStar
    orRecourseReal (eucMetricCost x) 0 0 Q (fun _ ↦ M.demandLaw) p =
      (p.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) := by
  intro M x
  have hQ_pos : 0 < Q := lt_of_lt_of_le hμ hμQ
  have hle : orRecourseReal (eucMetricCost x) 0 0 Q (fun _ ↦ M.demandLaw) p ≤
      (p.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) :=
    (orRecourseReal_le_dtdRecourse (eucMetricCost x) le_rfl le_rfl hQ_pos
      (M.iIndep_ξ.precomp Fin.val_injective) (fun i ↦ M.hasLaw_ξ i.1)
      (fun i ↦ M.ξ_nonneg i.1) (fun i ↦ M.integrable_ξ i.1) hp).trans_eq
      (colocatedBernoulli_dtdRecourse_eq xStar hx μ Q ε hμ hμQ hε hε_le hp_len)
  have hge : (p.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖) ≤
      orRecourseReal (eucMetricCost x) 0 0 Q (fun _ ↦ M.demandLaw) p := by
    rw [orRecourseReal_def]
    refine le_min (colocatedBernoulli_orCostToGoReal_ge xStar hx μ Q ε hμ hμQ hε p none
      ⟨hQ_pos.le, le_rfl⟩) ?_
    rw [orOrientedRecourseReal_def]
    simpa using colocatedBernoulli_orCostToGoReal_ge xStar hx μ Q ε hμ hμQ hε p.reverse none
      ⟨hQ_pos.le, le_rfl⟩
  exact le_antisymm hle hge

private lemma routeLen_colocated {n : ℕ} (xStar : Euc2) {p : List (Fin n)} (hp : p ≠ []) :
    routeLen (fun _ : Fin n ↦ xStar) p = 2 * ‖xStar‖ := by
  have hpf : ∀ q : List (Fin n), pathFlow (eucMetricCost (fun _ ↦ xStar)).cost q = 0 := fun q ↦ by
    induction q with | nil => simp | cons a t ih => cases t with
      | nil => simp | cons b _ => simp [pathFlow_cons_cons, ih]
  cases p with | nil => exact absurd rfl hp | cons a rest => rw [routeLen_cons, hpf]; ring

private lemma exists_eccPartition_card_ceil {n κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ π : Finset (List (Fin n)), IsECCVRPSDPartition n κ π ∧
      π.card = Nat.ceil ((n : ℝ) / (κ : ℝ)) := by
  classical
  let K : ℕ := Nat.ceil ((n : ℝ) / (κ : ℝ))
  let chunk : ℕ → List (Fin n) := fun k ↦ ((List.finRange n).drop (k * κ)).take κ
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hn_le_Kκ : n ≤ K * κ := by
    exact_mod_cast (div_le_iff₀ hκ_pos).mp (Nat.le_ceil ((n : ℝ) / (κ : ℝ)))
  have hk_mul_lt : ∀ k ∈ Finset.range K, k * κ < n := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hlt_ceil : ((K - 1 : ℕ) : ℝ) < (n : ℝ) / (κ : ℝ) := by
      by_contra hge
      exact absurd (Nat.ceil_le.mpr (not_lt.mp hge)) (by omega : ¬ K ≤ K - 1)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right κ (by omega : k ≤ K - 1))
      (by exact_mod_cast (lt_div_iff₀ hκ_pos).mp hlt_ceil)
  have hchunk_ne : ∀ k ∈ Finset.range K, chunk k ≠ [] := fun k hk ↦ by
    rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_drop, List.length_finRange]
    exact lt_min hκ (Nat.sub_pos_of_lt (hk_mul_lt k hk))
  have hchunk_mem : ∀ k (i : Fin n), i ∈ chunk k ↔ k * κ ≤ i.1 ∧ i.1 < (k + 1) * κ := fun k i ↦ by
    constructor
    · intro hi; obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hi
      have hm_κ : m < κ :=
        lt_of_lt_of_le (by simpa [chunk] using hm) (min_le_left _ _)
      have hm_drop : m < ((List.finRange n).drop (k * κ)).length :=
        lt_of_lt_of_le (by simpa [chunk] using hm) (min_le_right _ _)
      have hget : (chunk k)[m]'hm = ((List.finRange n).drop (k * κ))[m]'hm_drop :=
        List.getElem_take
      rw [List.getElem_drop, List.getElem_finRange] at hget
      have hi_eq : k * κ + m = i.1 := by simpa using congrArg Fin.val (hget.symm.trans hmeq)
      rw [← hi_eq]; exact ⟨Nat.le_add_right _ _, by rw [Nat.add_mul, one_mul]; omega⟩
    · rintro ⟨hlo, hhi⟩
      have hsub_lt_κ : i.1 - k * κ < κ := by rw [Nat.add_mul, one_mul] at hhi; omega
      have hm_lt : i.1 - k * κ < (chunk k).length := by
        dsimp only [chunk]; rw [List.length_take, List.length_drop, List.length_finRange]; omega
      refine List.mem_iff_getElem.mpr ⟨i.1 - k * κ, hm_lt, ?_⟩
      dsimp only [chunk]; rw [List.getElem_take, List.getElem_drop, List.getElem_finRange]
      ext; simp; omega
  have hdisj_k : ∀ {k₁ k₂ : ℕ} {a : Fin n}, k₁ ≠ k₂ → a ∈ chunk k₁ → a ∈ chunk k₂ → False := by
    intro k₁ k₂ a hne h₁ h₂; rw [hchunk_mem] at h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * κ ≤ k₂ * κ := Nat.mul_le_mul_right κ hlt; omega
    · have : (k₂ + 1) * κ ≤ k₁ * κ := Nat.mul_le_mul_right κ hgt; omega
  have hchunk_inj : Set.InjOn chunk (Finset.range K) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (chunk k₁) (hchunk_ne k₁ hk₁)
    by_contra hne; exact hdisj_k hne ha (heq ▸ ha)
  refine ⟨(Finset.range K).image chunk, ⟨rfl, ?_, ?_, ?_⟩,
    (Finset.card_image_of_injOn hchunk_inj).trans (Finset.card_range K)⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    have hnd : (chunk k).Nodup := ((List.nodup_finRange n).drop).take
    refine ⟨hchunk_ne k hk, hnd, ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, pathNodes_card_eq_length hnd]
    exact_mod_cast List.length_take_le κ _
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨k₁, _, rfl⟩; rcases hp₂ with ⟨k₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hdisj_k (fun h ↦ hne (by rw [h])) (mem_pathNodes_iff.mp hi₁) (mem_pathNodes_iff.mp hi₂)
  · intro i; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, mem_pathNodes_iff,
      true_iff]
    refine ⟨chunk (i.1 / κ), ⟨i.1 / κ, Nat.lt_of_mul_lt_mul_right
      (lt_of_le_of_lt (Nat.div_mul_le_self i.1 κ) (lt_of_lt_of_le i.2 hn_le_Kκ)), rfl⟩, ?_⟩
    rw [hchunk_mem, Nat.add_mul, one_mul]; exact ⟨Nat.div_mul_le_self i.1 κ, Nat.lt_div_mul_add hκ⟩

private lemma colocatedBernoulli_sInf_eq (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) {n : ℕ}
    (rec : List (Fin n) → ℝ)
    (hrec : ∀ p : List (Fin n), p.Nodup → p.length ≤ Nat.floor (Q / μ) →
      rec p = (p.length : ℝ) * (μ / (Q + ε)) * (2 * ‖xStar‖)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    sInf ((fun π ↦ ∑ p ∈ π, (routeLen (fun _ : Fin n ↦ xStar) p + rec p)) ''
        {π | IsECCVRPSDPartition n M.binPackingCap π}) =
      (Nat.ceil ((n : ℝ) / (M.binPackingCap : ℝ)) : ℝ) * (2 * ‖xStar‖) +
        (n : ℝ) * (2 * μ * ‖xStar‖ / (Q + ε)) := by
  intro M
  have hκ1 : 1 ≤ M.binPackingCap := by
    rw [colocatedBernoulliModel_binPackingCap]; exact Nat.floor_pos.mpr ((one_le_div hμ).mpr hμQ)
  have hκ_pos : (0 : ℝ) < (M.binPackingCap : ℝ) := by exact_mod_cast hκ1
  have hcard_sum : ∀ {π}, IsECCVRPSDPartition n M.binPackingCap π →
      ∑ p ∈ π, (pathNodes p).card = n := fun hπ ↦ by
    rw [← Finset.card_biUnion hπ.2.2.1, biUnion_eq_of_isPathPartition hπ, Finset.card_fin]
  have hsum : ∀ π : Finset (List (Fin n)), IsECCVRPSDPartition n M.binPackingCap π →
      ∑ p ∈ π, (routeLen (fun _ : Fin n ↦ xStar) p + rec p) =
        (π.card : ℝ) * (2 * ‖xStar‖) + (n : ℝ) * (2 * μ * ‖xStar‖ / (Q + ε)) := fun π hπ ↦ by
    have hterm : ∀ p ∈ π, routeLen (fun _ : Fin n ↦ xStar) p + rec p =
        2 * ‖xStar‖ + (p.length : ℝ) * (2 * μ * ‖xStar‖ / (Q + ε)) := fun p hp ↦ by
      have hp_feas := hπ.2.1 p hp
      have hp_len : p.length ≤ Nat.floor (Q / μ) := by
        have hcard : (pathNodes p).card ≤ M.binPackingCap := by simpa using hp_feas.2.2
        rw [colocatedBernoulliModel_binPackingCap] at hcard
        rwa [← pathNodes_card_eq_length hp_feas.2.1]
      rw [routeLen_colocated xStar hp_feas.1, hrec p hp_feas.2.1 hp_len]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul]
    have hlen_sum : ∑ p ∈ π, (p.length : ℝ) = (n : ℝ) := by
      exact_mod_cast (Finset.sum_congr rfl fun p hp ↦
        (pathNodes_card_eq_length (hπ.2.1 p hp).2.1).symm).trans (hcard_sum hπ)
    rw [hlen_sum]
  have hcard_ge : ∀ π : Finset (List (Fin n)), IsECCVRPSDPartition n M.binPackingCap π →
      Nat.ceil ((n : ℝ) / (M.binPackingCap : ℝ)) ≤ π.card := fun π hπ ↦ by
    rw [Nat.ceil_le, div_le_iff₀ hκ_pos]
    have h1 : (n : ℝ) = ∑ p ∈ π, ((pathNodes p).card : ℝ) := by
      exact_mod_cast (hcard_sum hπ).symm
    have h2 : ∑ p ∈ π, ((pathNodes p).card : ℝ) ≤ (π.card : ℝ) * (M.binPackingCap : ℝ) := by
      exact_mod_cast (Finset.sum_le_sum fun p hp ↦ by
        simpa using (hπ.2.1 p hp).2.2).trans_eq (by simp)
    linarith
  obtain ⟨π_opt, hπ_opt, hcard_opt⟩ := exists_eccPartition_card_ceil (n := n) hκ1
  refine le_antisymm ?_ ?_
  · have hcs := csInf_le (s := (fun π ↦ ∑ p ∈ π, (routeLen (fun _ : Fin n ↦ xStar) p + rec p)) ''
        {π | IsECCVRPSDPartition n M.binPackingCap π})
      ⟨(n : ℝ) * (2 * μ * ‖xStar‖ / (Q + ε)), by
        rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [hsum π hπ]
        exact le_add_of_nonneg_left (by positivity)⟩ ⟨π_opt, hπ_opt, rfl⟩
    exact hcs.trans_eq (by dsimp only; rw [hsum π_opt hπ_opt, hcard_opt])
  · refine le_csInf ⟨_, π_opt, hπ_opt, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [hsum π hπ]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard_ge π hπ))
      (by positivity)) le_rfl

/-- Exact ECC-VRPSD optimal values (OR and DTD) for the colocated scaled Bernoulli model. -/
theorem colocatedBernoulli_eccVRPSDOptValue_eq (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) (n : ℕ) (ω : ℕ → ℕ) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    eccVRPSDOptValueOR M n ω =
        (Nat.ceil ((n : ℝ) / (M.binPackingCap : ℝ)) : ℝ) * (2 * ‖xStar‖) +
          (n : ℝ) * (2 * μ * ‖xStar‖ / (Q + ε)) ∧
      eccVRPSDOptValueDTD M n ω =
        (Nat.ceil ((n : ℝ) / (M.binPackingCap : ℝ)) : ℝ) * (2 * ‖xStar‖) +
          (n : ℝ) * (2 * μ * ‖xStar‖ / (Q + ε)) := by
  intro M
  have hX : (fun i : Fin n ↦ M.X i.1 ω) = fun _ : Fin n ↦ xStar := funext fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [eccVRPSDOptValueOR_def]; dsimp only; rw [hX, colocatedBernoulliModel_Q]
    exact colocatedBernoulli_sInf_eq xStar hx μ Q ε hμ hμQ hε _ fun p hp hp_len ↦
      colocatedBernoulli_orRecourseReal_eq xStar hx μ Q ε hμ hμQ hε hε_le hp hp_len
  · rw [eccVRPSDOptValueDTD_def]; dsimp only; rw [hX, colocatedBernoulliModel_Q]
    exact colocatedBernoulli_sInf_eq xStar hx μ Q ε hμ hμQ hε _ fun p _ hp_len ↦
      colocatedBernoulli_dtdRecourse_eq xStar hx μ Q ε hμ hμQ hε hε_le hp_len

private lemma tendsto_ceil_div_div_self {κ : ℕ} (hκ : 1 ≤ κ) :
    Tendsto (fun n : ℕ ↦ (Nat.ceil ((n : ℝ) / (κ : ℝ)) : ℝ) / (n : ℝ))
      atTop (nhds (1 / (κ : ℝ))) := by
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hhi : Tendsto (fun n : ℕ ↦ 1 / (κ : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 / (κ : ℝ))) := by
    simpa using (tendsto_const_nhds (x := 1 / (κ : ℝ))).add
      (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ hκ_pos hn_pos, one_mul]; exact (div_le_iff₀ hκ_pos).mp (Nat.le_ceil _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hceil := Nat.ceil_lt_add_one (div_nonneg hn_pos.le hκ_pos.le)
    rw [div_le_iff₀ hn_pos]
    linarith [show (1 / (κ : ℝ) + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) / (κ : ℝ) + 1 by
      field_simp [hκ_pos.ne', hn_pos.ne']]

private lemma colocatedBernoulli_tightness_tendsto (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε) (f : ℕ → ℝ)
    (hf : ∀ᶠ n in atTop, f n =
      (Nat.ceil ((n : ℝ) / ((colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).binPackingCap :
          ℝ)) : ℝ) * (2 * ‖xStar‖) + (n : ℝ) * (2 * μ * ‖xStar‖ / (Q + ε))) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop
      (nhds (M.binPackingAlpha * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε))) := by
  intro M
  have hκ1 : 1 ≤ M.binPackingCap := by
    rw [colocatedBernoulliModel_binPackingCap]; exact Nat.floor_pos.mpr ((one_le_div hμ).mpr hμQ)
  have hrate : M.binPackingAlpha * (2 * μ * ‖xStar‖ / Q) =
      (1 / (M.binPackingCap : ℝ)) * (2 * ‖xStar‖) := by
    have hmul := M.binPackingAlpha_mul_sdvrpRate (by simp [M, hμQ])
    rw [colocatedBernoulliModel_Q, colocatedBernoulliModel_meanDemand,
      colocatedBernoulliModel_meanDist] at hmul
    rw [hmul]; ring
  have hlim : Tendsto (fun n : ℕ ↦
      ((Nat.ceil ((n : ℝ) / (M.binPackingCap : ℝ)) : ℝ) / (n : ℝ)) * (2 * ‖xStar‖) +
        2 * μ * ‖xStar‖ / (Q + ε)) atTop
      (nhds (M.binPackingAlpha * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε))) := by
    rw [hrate]
    exact ((tendsto_ceil_div_div_self hκ1).mul tendsto_const_nhds).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hf] with n hn hfn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hfn]; dsimp only [M]; field_simp [hn_pos.ne']

/-- Proposition 7(ii) (`main_v2.tex:1439-1445`, Eq. (8.19), OR policy): for `0 < μ ≤ Q` and
`0 < ε ≤ Q / κ`, the colocated scaled Bernoulli model satisfies
`V^{E, OR}_n / n → α * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε)` a.s. -/
theorem eccVRPSD_tightness_bernoulli_or (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω / (n : ℝ)) atTop
      (nhds (M.binPackingAlpha * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε))) :=
  ae_of_all _ fun ω ↦ colocatedBernoulli_tightness_tendsto xStar hx μ Q ε hμ hμQ hε _
    (Eventually.of_forall fun n ↦
      (colocatedBernoulli_eccVRPSDOptValue_eq xStar hx μ Q ε hμ hμQ hε hε_le n ω).1)

/-- Proposition 7(ii) (`main_v2.tex:1439-1445`, Eq. (8.19), DTD policy): for `0 < μ ≤ Q` and
`0 < ε ≤ Q / κ`, the colocated scaled Bernoulli model satisfies
`V^{E, DTD}_n / n → α * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε)` a.s. -/
theorem eccVRPSD_tightness_bernoulli_dtd (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω / (n : ℝ)) atTop
      (nhds (M.binPackingAlpha * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε))) :=
  ae_of_all _ fun ω ↦ colocatedBernoulli_tightness_tendsto xStar hx μ Q ε hμ hμQ hε _
    (Eventually.of_forall fun n ↦
      (colocatedBernoulli_eccVRPSDOptValue_eq xStar hx μ Q ε hμ hμQ hε hε_le n ω).2)

end ECCTightness

/-! ### 4. Corollary 1: Worst-case asymptotic ratio -/

section WorstCaseRatio

private lemma limsup_div_le_of_tendsto_pos {a b : ℕ → ℝ} {U r₀ : ℝ} (hr₀ : 0 < r₀)
    (ha_nn : ∀ n, 0 ≤ a n) (ha_bd : IsBoundedUnder (· ≤ ·) atTop a)
    (ha : limsup a atTop ≤ U) (hb : Tendsto b atTop (nhds r₀)) :
    limsup (fun n : ℕ ↦ a n / b n) atTop ≤ U / r₀ := by
  have hU_nn : 0 ≤ U := (le_limsup_of_frequently_le (Frequently.of_forall ha_nn) ha_bd).trans ha
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hc_pos : 0 < c := lt_of_le_of_lt (div_nonneg hU_nn hr₀.le) hc
  have hU_lt : U < c * r₀ := (div_lt_iff₀ hr₀).mp hc
  let δ : ℝ := min (r₀ / 2) ((c * r₀ - U) / (2 * (c + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hU_lt) (by positivity))
  have hr_pos : 0 < r₀ - δ := by linarith [min_le_left (r₀ / 2) ((c * r₀ - U) / (2 * (c + 1)))]
  have hδ_mul : δ * (c + 1) < c * r₀ - U := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (r₀ / 2) ((c * r₀ - U) / (2 * (c + 1))))
      (by positivity : 0 ≤ c + 1)
    linarith [show ((c * r₀ - U) / (2 * (c + 1))) * (c + 1) = (c * r₀ - U) / 2 by
      field_simp [(by positivity : (0 : ℝ) < c + 1).ne']]
  have ha_ev := eventually_lt_of_limsup_lt (lt_add_of_le_of_pos ha hδ) ha_bd
  have hb_ev := hb.eventually (Ioi_mem_nhds (sub_lt_self r₀ hδ))
  refine limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr
    (hb_ev.mono fun n hbn ↦ div_nonneg (ha_nn n) (hr_pos.trans hbn).le)⟩) ?_
  filter_upwards [ha_ev, hb_ev] with n han hbn
  exact ((div_le_div_iff₀ (hr_pos.trans hbn) hr_pos).mpr
    (mul_le_mul han.le hbn.le hr_pos.le (by linarith [ha_nn n]))).trans
    ((div_le_iff₀ hr_pos).mpr (by linarith))

private lemma eccVRPSD_ratio_limsup_bounds_aux (f g : ℕ → ℝ) (α r₀ : ℝ) (hr₀ : 0 < r₀)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_bd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f n / (n : ℝ)))
    (hf_sup : limsup (fun n ↦ f n / (n : ℝ)) atTop ≤ (α + 1) * r₀)
    (hg_lim : Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds r₀)) :
    0 ≤ limsup (fun n ↦ f n / g n) atTop ∧ limsup (fun n ↦ f n / g n) atTop ≤ α + 1 := by
  have hev : (fun n : ℕ ↦ f n / g n) =ᶠ[atTop] (fun n : ℕ ↦ (f n / (n : ℝ)) / (g n / (n : ℝ))) :=
    eventually_ge_atTop 1 |>.mono fun n hn ↦
      (div_div_div_cancel_right₀ (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne') _ _).symm
  have hle := limsup_div_le_of_tendsto_pos hr₀
    (fun n ↦ div_nonneg (hf_nn n) (Nat.cast_nonneg n)) hf_bd hf_sup hg_lim
  rw [mul_div_cancel_right₀ _ hr₀.ne'] at hle
  have hf_ev := eventually_lt_of_limsup_lt (lt_add_of_le_of_pos hf_sup zero_lt_one) hf_bd
  have hg_ev := hg_lim.eventually (Ioi_mem_nhds (half_lt_self hr₀))
  have hnn : ∀ᶠ n in atTop, 0 ≤ f n / g n := by
    filter_upwards [eventually_ge_atTop 1, hg_ev] with n hn hgn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : r₀ / 2 * (n : ℝ) < g n := (lt_div_iff₀ hn_pos).mp hgn
    exact div_nonneg (hf_nn n) (by linarith [mul_pos (half_pos hr₀) hn_pos])
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f n / g n) := by
    refine ⟨((α + 1) * r₀ + 1) / (r₀ / 2), eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1, hf_ev, hg_ev] with n hn hfn hgn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← div_div_div_cancel_right₀ hn_pos.ne']
    exact div_le_div₀ (by linarith [div_nonneg (hf_nn n) hn_pos.le]) hfn.le (half_pos hr₀) hgn.le
  exact ⟨le_limsup_of_frequently_le hnn.frequently hbd, (limsup_congr hev).trans_le hle⟩

/-- For any `EuclideanIIDModel Ω` with `μ ≤ Q`, almost surely the limsup of `V^{E, OR}_n / V^{OR}_n`
is at most `α + 1 < 3`. -/
theorem eccVRPSD_ratio_limsup_le_alpha_add_one_or {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (hμQ : M.meanDemand ≤ M.Q) :
    ∀ᵐ ω ∂M.P, limsup (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω /
      basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q (fun _ ↦ M.demandLaw)) atTop ≤
      M.binPackingAlpha + 1 := by
  filter_upwards [haimovich_cvrp_ae M hμQ, eccVRPSDOptValueOR_rate_ae M hμQ,
    basicVRPSDOptValueOR_tendsto_ae M] with ω hcvrp hecc hbasic
  exact (eccVRPSD_ratio_limsup_bounds_aux _ _ M.binPackingAlpha _
    (div_pos (mul_pos (mul_pos zero_lt_two M.meanDemand_pos) M.meanDist_pos) M.Q_pos)
    (eccVRPSDOptValueOR_nonneg M · ω) (isBoundedUnder_ecc_or_div M hμQ ω hcvrp).1
    hecc.2.2 hbasic).2

/-- For any `EuclideanIIDModel Ω` with `μ ≤ Q`, almost surely the limsup of
`V^{E, DTD}_n / V^{DTD}_n` is at most `α + 1 < 3`. -/
theorem eccVRPSD_ratio_limsup_le_alpha_add_one_dtd {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (hμQ : M.meanDemand ≤ M.Q) :
    ∀ᵐ ω ∂M.P, limsup (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω /
      basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
        (fun i : Fin n ↦ M.ξ i.1)) atTop ≤
      M.binPackingAlpha + 1 := by
  filter_upwards [haimovich_cvrp_ae M hμQ, eccVRPSDOptValueDTD_rate_ae M hμQ,
    basicVRPSDOptValueDTD_tendsto_ae M] with ω hcvrp hecc hbasic
  exact (eccVRPSD_ratio_limsup_bounds_aux _ _ M.binPackingAlpha _
    (div_pos (mul_pos (mul_pos zero_lt_two M.meanDemand_pos) M.meanDist_pos) M.Q_pos)
    (eccVRPSDOptValueDTD_nonneg M · ω) (isBoundedUnder_ecc_dtd_div M hμQ ω hcvrp).1
    hecc.2.2 hbasic).2

private lemma colocatedBernoulli_ratio_tendsto_aux (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε α : ℝ) (hμ : 0 < μ) (hQ : 0 < Q) (hε : 0 < ε) (f g : ℕ → ℝ)
    (hf : Tendsto (fun n ↦ f n / (n : ℝ)) atTop
      (nhds (α * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε))))
    (hg : Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds (2 * μ * ‖xStar‖ / Q))) :
    Tendsto (fun n ↦ f n / g n) atTop (nhds (α + Q / (Q + ε))) := by
  have hdiv := hf.div hg (by positivity : (2 * μ * ‖xStar‖ / Q) ≠ 0)
  have hlim_eq : (α * (2 * μ * ‖xStar‖ / Q) + 2 * μ * ‖xStar‖ / (Q + ε)) /
      (2 * μ * ‖xStar‖ / Q) = α + Q / (Q + ε) := by
    field_simp [hQ.ne', hμ.ne', hx.ne', (show Q + ε ≠ 0 by linarith)]
  rw [hlim_eq] at hdiv
  exact hdiv.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦
    div_div_div_cancel_right₀ (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne') _ _)

/-- Exact limiting ratio `α + Q / (Q + ε)` for the colocated scaled Bernoulli model under OR. -/
theorem colocatedBernoulli_ratio_tendsto_or (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ eccVRPSDOptValueOR M n ω /
      basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q (fun _ ↦ M.demandLaw)) atTop
      (nhds (M.binPackingAlpha + Q / (Q + ε))) := by
  intro M
  filter_upwards [eccVRPSD_tightness_bernoulli_or xStar hx μ Q ε hμ hμQ hε hε_le,
    basicVRPSDOptValueOR_tendsto_ae M] with ω hecc hbasic
  rw [colocatedBernoulliModel_Q, colocatedBernoulliModel_meanDemand,
    colocatedBernoulliModel_meanDist] at hbasic
  exact colocatedBernoulli_ratio_tendsto_aux xStar hx μ Q ε M.binPackingAlpha hμ
    (lt_of_lt_of_le hμ hμQ) hε _ _ hecc hbasic

/-- Exact limiting ratio `α + Q / (Q + ε)` for the colocated scaled Bernoulli model under DTD. -/
theorem colocatedBernoulli_ratio_tendsto_dtd (xStar : Euc2) (hx : 0 < ‖xStar‖)
    (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε)
    (hε_le : ε ≤ Q / (Nat.floor (Q / μ) : ℝ)) :
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ eccVRPSDOptValueDTD M n ω /
      basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
        (fun i : Fin n ↦ M.ξ i.1)) atTop
      (nhds (M.binPackingAlpha + Q / (Q + ε))) := by
  intro M
  filter_upwards [eccVRPSD_tightness_bernoulli_dtd xStar hx μ Q ε hμ hμQ hε hε_le,
    basicVRPSDOptValueDTD_tendsto_ae M] with ω hecc hbasic
  rw [colocatedBernoulliModel_Q, colocatedBernoulliModel_meanDemand,
    colocatedBernoulliModel_meanDist] at hbasic
  exact colocatedBernoulli_ratio_tendsto_aux xStar hx μ Q ε M.binPackingAlpha hμ
    (lt_of_lt_of_le hμ hμQ) hε _ _ hecc hbasic

/-- Class of admissible Euclidean i.i.d. VRPSD models in `Type` satisfying `μ ≤ Q`. -/
@[ext]
structure AdmissibleECCModel where
  /-- Ambient sample space. -/
  Ω : Type
  /-- Measurable space instance on `Ω`. -/
  [instMeas : MeasurableSpace Ω]
  /-- Underlying Euclidean i.i.d. stochastic demand model. -/
  model : EuclideanIIDModel Ω
  /-- Expected-capacity feasibility condition `μ ≤ Q`. -/
  meanDemand_le_Q : model.meanDemand ≤ model.Q

/-- Essential supremum (a.s. upper envelope) of the limiting OR ratio
`limsup_{n → ∞} V^{E, OR}_n / V^{OR}_n` for an admissible model `A`. -/
@[expose] noncomputable def eccRatioEssLimsupOR (A : AdmissibleECCModel) : ℝ :=
  let _ := A.instMeas
  sInf {c : ℝ | ∀ᵐ ω ∂A.model.P, limsup (fun n : ℕ ↦ eccVRPSDOptValueOR A.model n ω /
    basicVRPSDOptValueOR (fun i : Fin n ↦ A.model.X i.1 ω) A.model.Q
      (fun _ ↦ A.model.demandLaw)) atTop ≤ c}

/-- Essential supremum (a.s. upper envelope) of the limiting DTD ratio
`limsup_{n → ∞} V^{E, DTD}_n / V^{DTD}_n` for an admissible model `A`. -/
@[expose] noncomputable def eccRatioEssLimsupDTD (A : AdmissibleECCModel) : ℝ :=
  let _ := A.instMeas
  sInf {c : ℝ | ∀ᵐ ω ∂A.model.P, limsup (fun n : ℕ ↦ eccVRPSDOptValueDTD A.model n ω /
    basicVRPSDOptValueDTD (fun i : Fin n ↦ A.model.X i.1 ω) A.model.Q A.model.P
      (fun i : Fin n ↦ A.model.ξ i.1)) atTop ≤ c}

private lemma eccRatioEssLimsup_le_alpha_add_one_aux (A : AdmissibleECCModel)
    (num den : ℕ → A.Ω → ℝ) (hnn_num : ∀ n ω, 0 ≤ num n ω)
    (hae_bd : let _ := A.instMeas
      ∀ᵐ ω ∂A.model.P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ num n ω / (n : ℝ)) ∧
        limsup (fun n ↦ num n ω / (n : ℝ)) atTop ≤
          (A.model.binPackingAlpha + 1) * (2 * A.model.meanDemand * A.model.meanDist / A.model.Q) ∧
        Tendsto (fun n ↦ den n ω / (n : ℝ)) atTop
          (nhds (2 * A.model.meanDemand * A.model.meanDist / A.model.Q))) :
    let _ := A.instMeas
    sInf {c : ℝ | ∀ᵐ ω ∂A.model.P, limsup (fun n ↦ num n ω / den n ω) atTop ≤ c} ≤
      A.model.binPackingAlpha + 1 := by
  let _ := A.instMeas; let _ := A.model.isProbabilityMeasure
  have hbounds : ∀ᵐ ω ∂A.model.P,
      0 ≤ limsup (fun n ↦ num n ω / den n ω) atTop ∧
      limsup (fun n ↦ num n ω / den n ω) atTop ≤ A.model.binPackingAlpha + 1 := by
    filter_upwards [hae_bd] with ω ⟨hbd, hsup, hlim⟩
    exact eccVRPSD_ratio_limsup_bounds_aux _ _ A.model.binPackingAlpha _
      (div_pos (mul_pos (mul_pos zero_lt_two A.model.meanDemand_pos) A.model.meanDist_pos)
        A.model.Q_pos) (hnn_num · ω) hbd hsup hlim
  refine csInf_le ⟨0, fun _ hc ↦ ?_⟩ (hbounds.mono fun _ h ↦ h.2)
  obtain ⟨_, h1, h2⟩ := ((hbounds.mono fun _ h ↦ h.1).and hc).exists; exact h1.trans h2

private lemma eccRatioEssLimsup_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} {r : ℝ} (hae : ∀ᵐ ω ∂P, φ ω = r) :
    sInf {c : ℝ | ∀ᵐ ω ∂P, φ ω ≤ c} = r := by
  rw [show {c : ℝ | ∀ᵐ ω ∂P, φ ω ≤ c} = Set.Ici r from by
    ext c; exact ⟨fun hc ↦ by obtain ⟨_, h1, h2⟩ := (hae.and hc).exists; exact h1 ▸ h2,
      fun hrc ↦ hae.mono fun _ h ↦ h ▸ hrc⟩, csInf_Ici]

/-- For every admissible model `A`, `eccRatioEssLimsupOR A ≤ A.model.binPackingAlpha + 1`. -/
theorem eccRatioEssLimsupOR_le_alpha_add_one (A : AdmissibleECCModel) :
    let _ := A.instMeas
    eccRatioEssLimsupOR A ≤ A.model.binPackingAlpha + 1 := by
  let _ := A.instMeas
  refine eccRatioEssLimsup_le_alpha_add_one_aux A _ _ (eccVRPSDOptValueOR_nonneg A.model) ?_
  filter_upwards [haimovich_cvrp_ae A.model A.meanDemand_le_Q,
    eccVRPSDOptValueOR_rate_ae A.model A.meanDemand_le_Q,
    basicVRPSDOptValueOR_tendsto_ae A.model] with ω hcvrp hecc hbasic
  exact ⟨(isBoundedUnder_ecc_or_div A.model A.meanDemand_le_Q ω hcvrp).1, hecc.2.2, hbasic⟩

/-- For every admissible model `A`, `eccRatioEssLimsupOR A < 3`. -/
theorem eccRatioEssLimsupOR_lt_three (A : AdmissibleECCModel) : eccRatioEssLimsupOR A < 3 :=
  let _ := A.instMeas
  by linarith [eccRatioEssLimsupOR_le_alpha_add_one A,
    A.model.binPackingAlpha_lt_two A.meanDemand_le_Q]

/-- When the OR ratio limsup of `A` is almost surely constant `r`, `eccRatioEssLimsupOR A = r`. -/
theorem eccRatioEssLimsupOR_eq_of_ae_eq (A : AdmissibleECCModel) {r : ℝ}
    (hae : let _ := A.instMeas
      ∀ᵐ ω ∂A.model.P, limsup (fun n : ℕ ↦ eccVRPSDOptValueOR A.model n ω /
        basicVRPSDOptValueOR (fun i : Fin n ↦ A.model.X i.1 ω) A.model.Q
          (fun _ ↦ A.model.demandLaw)) atTop = r) :
    eccRatioEssLimsupOR A = r :=
  let _ := A.instMeas; let _ := A.model.isProbabilityMeasure; eccRatioEssLimsup_eq_of_ae_eq hae

/-- For every admissible model `A`, `eccRatioEssLimsupDTD A ≤ A.model.binPackingAlpha + 1`. -/
theorem eccRatioEssLimsupDTD_le_alpha_add_one (A : AdmissibleECCModel) :
    let _ := A.instMeas
    eccRatioEssLimsupDTD A ≤ A.model.binPackingAlpha + 1 := by
  let _ := A.instMeas
  refine eccRatioEssLimsup_le_alpha_add_one_aux A _ _ (eccVRPSDOptValueDTD_nonneg A.model) ?_
  filter_upwards [haimovich_cvrp_ae A.model A.meanDemand_le_Q,
    eccVRPSDOptValueDTD_rate_ae A.model A.meanDemand_le_Q,
    basicVRPSDOptValueDTD_tendsto_ae A.model] with ω hcvrp hecc hbasic
  exact ⟨(isBoundedUnder_ecc_dtd_div A.model A.meanDemand_le_Q ω hcvrp).1, hecc.2.2, hbasic⟩

/-- For every admissible model `A`, `eccRatioEssLimsupDTD A < 3`. -/
theorem eccRatioEssLimsupDTD_lt_three (A : AdmissibleECCModel) : eccRatioEssLimsupDTD A < 3 :=
  let _ := A.instMeas
  by linarith [eccRatioEssLimsupDTD_le_alpha_add_one A,
    A.model.binPackingAlpha_lt_two A.meanDemand_le_Q]

/-- When the DTD ratio limsup of `A` is almost surely constant `r`, `eccRatioEssLimsupDTD A = r`. -/
theorem eccRatioEssLimsupDTD_eq_of_ae_eq (A : AdmissibleECCModel) {r : ℝ}
    (hae : let _ := A.instMeas
      ∀ᵐ ω ∂A.model.P, limsup (fun n : ℕ ↦ eccVRPSDOptValueDTD A.model n ω /
        basicVRPSDOptValueDTD (fun i : Fin n ↦ A.model.X i.1 ω) A.model.Q A.model.P
          (fun i : Fin n ↦ A.model.ξ i.1)) atTop = r) :
    eccRatioEssLimsupDTD A = r :=
  let _ := A.instMeas; let _ := A.model.isProbabilityMeasure; eccRatioEssLimsup_eq_of_ae_eq hae

/-- Set of essential a.s. limiting ratios `limsup_{n → ∞} V^{E, OR}_n / V^{OR}_n` across all
admissible models `A : AdmissibleECCModel`. -/
@[expose] noncomputable def eccWorstCaseRatioSetOR : Set ℝ := Set.range eccRatioEssLimsupOR

/-- Set of essential a.s. limiting ratios `limsup_{n → ∞} V^{E, DTD}_n / V^{DTD}_n` across all
admissible models `A : AdmissibleECCModel`. -/
@[expose] noncomputable def eccWorstCaseRatioSetDTD : Set ℝ := Set.range eccRatioEssLimsupDTD

private lemma exists_bernoulli_ratio_gt {δ : ℝ} (hδ : 0 < δ) :
    ∃ (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q) (hε : 0 < ε),
      ε ≤ Q / (Nat.floor (Q / μ) : ℝ) ∧
      3 - δ < (colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε).binPackingAlpha + Q / (Q + ε) := by
  let xStar : Euc2 := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, 0]
  have hx : ‖xStar‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [xStar]
  set t : ℝ := min (1 / 4) (δ / 8); set μ : ℝ := 1 / 2 + t; set ε : ℝ := min 1 (δ / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hμ_le : μ ≤ 1 := by dsimp [μ]; linarith [min_le_left (1 / 4 : ℝ) (δ / 8)]
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hfloor : Nat.floor (1 / μ) = 1 :=
    (Nat.floor_eq_iff (div_nonneg zero_le_one hμ_pos.le)).mpr
      ⟨by exact_mod_cast (one_le_div hμ_pos).mpr hμ_le,
        by rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, div_lt_iff₀ hμ_pos]
           dsimp [μ]; linarith⟩
  refine ⟨xStar, by rw [hx]; norm_num, μ, 1, ε, hμ_pos, hμ_le, hε_pos,
    by rw [hfloor, Nat.cast_one, div_one]; exact min_le_left _ _, ?_⟩
  rw [colocatedBernoulliModel_binPackingAlpha, one_div, hfloor, Nat.cast_one, mul_one]
  have hα_lt : 2 - μ⁻¹ < δ / 2 := by
    have h1 : 2 - μ⁻¹ = 2 * t / μ := by dsimp [μ]; field_simp [hμ_pos.ne']; ring
    linarith [div_lt_div_of_pos_left (by positivity : 0 < 2 * t) (by norm_num)
      (by dsimp [μ]; linarith : (1 / 2 : ℝ) < μ), min_le_right (1 / 4 : ℝ) (δ / 8)]
  have hε_lt : 1 - 1 / (1 + ε) < δ / 2 := by
    have h1 : 1 - 1 / (1 + ε) = ε / (1 + ε) := by
      field_simp [(by linarith : 1 + ε ≠ 0)]; ring
    linarith [div_lt_self hε_pos (by linarith : 1 < 1 + ε), min_le_right (1 : ℝ) (δ / 4)]
  linarith

private lemma eccVRPSD_worst_case_ratio_aux (f : AdmissibleECCModel → ℝ)
    (hupper : ∀ A, f A < 3)
    (hlower : ∀ (xStar : Euc2) (hx : 0 < ‖xStar‖) (μ Q ε : ℝ) (hμ : 0 < μ) (hμQ : μ ≤ Q)
      (hε : 0 < ε), ε ≤ Q / (Nat.floor (Q / μ) : ℝ) →
      let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
      f ⟨ℕ → ℕ, M, by simp [M, hμQ]⟩ = M.binPackingAlpha + Q / (Q + ε)) :
    sSup (Set.range f) = 3 := by
  have hlo : ∀ δ > 0, ∃ r ∈ Set.range f, 3 - δ < r := fun δ hδ ↦ by
    obtain ⟨xStar, hx, μ, Q, ε, hμ, hμQ, hε, hε_le, hgt⟩ := exists_bernoulli_ratio_gt hδ
    let M := colocatedBernoulliModel xStar hx μ Q ε hμ hμQ hε
    exact ⟨M.binPackingAlpha + Q / (Q + ε),
      ⟨⟨ℕ → ℕ, M, by simp [M, hμQ]⟩, hlower xStar hx μ Q ε hμ hμQ hε hε_le⟩, hgt⟩
  obtain ⟨r₀, hr₀, _⟩ := hlo 1 one_pos
  refine le_antisymm (csSup_le ⟨r₀, hr₀⟩ fun r ⟨A, hA⟩ ↦ hA ▸ (hupper A).le) ?_
  by_contra hlt
  obtain ⟨r, hr, hgt⟩ := hlo (3 - sSup (Set.range f)) (sub_pos.mpr (not_le.mp hlt))
  rw [show 3 - (3 - sSup (Set.range f)) = sSup (Set.range f) by ring] at hgt
  exact (not_lt.mpr (le_csSup ⟨3, fun _ ha ↦ by rcases ha with ⟨A, rfl⟩; exact (hupper A).le⟩
    hr)) hgt

/-- Corollary 1 (`main_v2.tex:1464-1470`, OR policy):
the worst-case limiting ratio `sup_{P ∈ D} limsup_{n → ∞} V^{E, OR}_n / V^{OR}_n` equals `3`. -/
theorem eccVRPSD_worst_case_ratio_or : sSup eccWorstCaseRatioSetOR = 3 :=
  eccVRPSD_worst_case_ratio_aux eccRatioEssLimsupOR eccRatioEssLimsupOR_lt_three
    fun xStar hx μ Q ε hμ hμQ hε hε_le ↦ eccRatioEssLimsupOR_eq_of_ae_eq _
      ((colocatedBernoulli_ratio_tendsto_or xStar hx μ Q ε hμ hμQ hε hε_le).mono
        fun _ h ↦ h.limsup_eq)

/-- Corollary 1 (`main_v2.tex:1464-1470`, DTD policy):
the worst-case limiting ratio `sup_{P ∈ D} limsup_{n → ∞} V^{E, DTD}_n / V^{DTD}_n` equals `3`. -/
theorem eccVRPSD_worst_case_ratio_dtd : sSup eccWorstCaseRatioSetDTD = 3 :=
  eccVRPSD_worst_case_ratio_aux eccRatioEssLimsupDTD eccRatioEssLimsupDTD_lt_three
    fun xStar hx μ Q ε hμ hμQ hε hε_le ↦ eccRatioEssLimsupDTD_eq_of_ae_eq _
      ((colocatedBernoulli_ratio_tendsto_dtd xStar hx μ Q ε hμ hμQ hε hε_le).mono
        fun _ h ↦ h.limsup_eq)
end WorstCaseRatio

attribute [nolint defsWithUnderscore] IsECCVRPSDPartition eccVRPSDOptValueOR
  eccVRPSDOptValueDTD colocatedDetModel colocatedBernoulliModel AdmissibleECCModel.Ω
  AdmissibleECCModel.instMeas AdmissibleECCModel.model eccRatioEssLimsupOR
  eccRatioEssLimsupDTD eccWorstCaseRatioSetOR eccWorstCaseRatioSetDTD

end Papers.arxiv_2508_05877
