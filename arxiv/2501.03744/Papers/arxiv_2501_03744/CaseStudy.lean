module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sezen Ece Kayacık, Beste Basciftci, Albert
   H. Schrotenboer, Iris F. A. Vis, Evrim Ursavas, "Hydrogen Network Expansion Planning
   considering the Chicken-and-egg Dilemma and Market Uncertainty", arXiv:2501.03744 (v2),
   https://arxiv.org/abs/2501.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2501_03744.BenchmarkModels
public import Papers.arxiv_2501_03744.MomentVariants

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# HEAVENN Northern Netherlands Case Study and Unconditional Reformulation Instantiations

This module formalizes the Northern Netherlands green hydrogen valley case study (HEAVENN —
Hydrogen Energy Applications in Valley Environments for Northern Netherlands) under standard Lean
axioms, providing joint intended-domain non-vacuity witnesses, existence of optimal
expansion plans, and unconditional instantiations of all five main reformulation theorems and
algorithmic/deterministic bounds:

1. **HEAVENN Northern Netherlands dataset**:
   - Candidate supply locations `HeavennSupply` (`Fin 5`: Eemshaven, Delfzijl, Emmen, Groningen,
     Zuidwending), import gateway `HeavennPort` (`Fin 1`: Eemshaven Port), demand clusters
     `HeavennDemand` (`Fin 13`: D1–D13), planning horizon `heavennPeriods` (`5` five-year steps
     from 2030 to 2050), and capacity regimes `HeavennCapRange` (`Fin 3`).
   - Geographic coordinates `heavennSupplyCoord`, `heavennPortCoord`, `heavennDemandCoord`,
     `heavennNodeCoord`, and planar kilometric distance `heavennDistKm`.
   - Baseline 2030 and 2050 hydrogen demands `heavennDemand2030`, `heavennDemand2050`, linear
     multi-period trajectory `heavennInterp`, `heavennBarMu`, normalized exponential distance
     spillover `heavennLamL`, and program family `heavennProgram` (`heavennBaseProgram`).
2. **Joint intended-domain non-vacuity and endogenous moment properties**:
   - Well-posedness `isWellPosedProgram_heavenn`, strict support box width
     `heavenn_demandLow_lt_demandHigh`, spillover normalization `heavenn_sum_lamL`, and strict
     spillover positivity `heavenn_lamL_pos`.
   - Unconditional endogenous moment support containment
     `heavenn_unboundedLocMoment_mem_demandSupport` and ambiguity-set nonemptiness
     `heavenn_ambiguitySet_nonempty` for every `ε_pct` (including `ε_pct = 0`) and every
     first-stage feasible `(x, y)`.
   - Strict endogenous demand increase under facility opening
     (`heavenn_ddu_strict_demand_increase`).
   - Bounded location-based moment cap `heavennBarB` (`0.20`), strict cap activation at full
     facility opening (`heavenn_boundedLocMoment_lt_unboundedLocMoment_one`), and unconditional
     bounded-moment ambiguity nonemptiness (`heavenn_bounded_ambiguitySet_nonempty`).
   - Three-regime capacity-based parameters `heavennCapLow`, `heavennCapHigh`, `heavennCapBigM`,
     `heavennLamC`, `heavennCapBarB`, `heavennCapProgram`, universal partitionability
     `exists_heavenn_capRange_partition`, and capacity-moment ambiguity nonemptiness.
   - Two-point comonotonic discrete scenario support `heavennDiscreteScenarios` and discrete
     moment feasibility `heavenn_discrete_ambiguity_nonempty`.
3. **Existence of optimal plans, unconditional HEAVENN reformulations & algorithmic bounds**:
   - Lipschitz continuity of `worstCaseExpectedCost` in `y`, general finite-binary + compact-box
     existence of robust optimal plans `exists_isRobustOptimal_of_locMoment`, and HEAVENN
     existence `exists_isRobustOptimal_heavenn` and `exists_isRobustOptimal_heavenn_bounded`.
   - Unconditional HEAVENN instantiations `heavenn_monolithic_reformulation`,
     `heavenn_continuous_reformulation`, `heavenn_discrete_reformulation`,
     `heavenn_bounded_moment_reformulation`, `heavenn_capacity_based_reformulation`, and
     `heavenn_bounded_capacity_based_reformulation`.
   - HEAVENN `65`-scenario single-spike warm-start cardinality `heavenn_card_singleSpikeScenarios`,
     C&CG master lower and candidate upper bounds `heavenn_ccgMaster_le_robustObjective` and
     `heavenn_robustObjective_le_ccgCandidateUB`, and `DET+DDU` global optimum existence and
     `DET+DDU ≤ DRO+DDU` dominance `heavenn_exists_isLeast_deterministicObj` and
     `heavenn_deterministic_le_robustObjective`.

## Main declarations

- `HeavennSupply`, `HeavennPort`, `HeavennDemand`, `heavennPeriods`, `HeavennCapRange`.
- `heavennSupplyCoord`, `heavennPortCoord`, `heavennDemandCoord`, `heavennNodeCoord`,
  `heavennDistKm`, `heavennDistKm_nonneg`.
- `heavennDemand2030`, `heavennDemand2050`, `heavennInterp`, `heavennBarMu`, `heavennBarMu_pos`,
  `heavennLamL`, `heavenn_lamL_pos`, `heavenn_sum_lamL`, `heavennProgram`, `heavennBaseProgram`.
- `isWellPosedProgram_heavenn`, `heavenn_demandLow_lt_demandHigh`,
  `heavenn_unboundedLocMoment_mem_demandSupport`, `heavenn_ambiguitySet_nonempty`,
  `heavenn_ddu_strict_demand_increase`.
- `heavennBarB`, `heavenn_boundedLocMoment_lt_unboundedLocMoment_one`,
  `heavenn_bounded_ambiguitySet_nonempty`.
- `heavennCapLow`, `heavennCapHigh`, `heavennCapBigM`, `heavennCapScale`, `heavennLamC`,
  `heavennCapBarB`, `heavennCapProgram`, `exists_heavenn_capRange_partition`,
  `heavennDiscreteScenarios`, `heavenn_discrete_ambiguity_nonempty`.
- `exists_isRobustOptimal_of_locMoment`, `exists_isRobustOptimal_heavenn`,
  `IsKKTDualCutFeasible`, `heavenn_monolithic_reformulation`, `heavenn_continuous_reformulation`,
  `heavenn_discrete_reformulation`, `heavenn_bounded_moment_reformulation`,
  `heavenn_capacity_based_reformulation`, `heavenn_bounded_capacity_based_reformulation`.
- `heavenn_card_singleSpikeScenarios`, `heavenn_ccgMaster_le_robustObjective`,
  `heavenn_robustObjective_le_ccgCandidateUB`, `heavenn_exists_isLeast_deterministicObj`,
  `heavenn_deterministic_le_robustObjective`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 4.2: multi-period cost and demand parameter calibration,
  normalized exponential distance spillover `\exp(-\Delta_{ij}/25)` summing to `0.25`, value of
  decision-dependent uncertainty, and Section 4.2.4 three-tier
  capacity-based moment calibration (`0%`, `15%`, `30%`).
- Appendix C: Table 4 candidate
  supply and port coordinates and Table 5 demand cluster coordinates and
  2030/2050 baseline hydrogen demands.

## Formalization Notes

See `README.md#formalization-notes` for details: (1) at `main.tex` line 906 the prose prints
`0.75 * \bar\mu_{j1}` and `1.25 * \overline{\xi}_{jt}` for the period-`t` baseline mean
`\bar\mu_{jt}` established at line 707 (`0.75 * \overline{\mu}_{jt}` and
`1.25 * \overline{\mu}_{jt}`), formalized as `0.75 * heavennBarMu j t` and
`1.25 * heavennBarMu j t`; and (2) `heavennDistKm` computes planar Euclidean kilometric distances
from the tabulated Tables 4–5 coordinates in place of the untabulated OSRM driving distances.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2501_03744

/-! ### 1. HEAVENN Northern Netherlands Network Topology, Coordinates, and Distances -/

/-- Candidate green hydrogen electrolyzer supply nodes in Northern Netherlands:
`0` Eemshaven (S1), `1` Delfzijl (S2), `2` Emmen (S3), `3` Groningen (S4), and
`4` Zuidwending (S5). -/
abbrev HeavennSupply : Type := Fin 5

/-- Hydrogen import port node in Northern Netherlands: `0` Eemshaven Port (P1). -/
abbrev HeavennPort : Type := Fin 1

/-- Hydrogen demand cluster nodes in Northern Netherlands (`0`–`12` corresponding to D1–D13). -/
abbrev HeavennDemand : Type := Fin 13

/-- Five-year investment planning periods (`0`–`4` for 2030, 2035, 2040, 2045, and 2050). -/
abbrev heavennPeriods : ℕ := 5

/-- Three-tier cumulative electrolyzer production capacity regime index (`0`, `1`, `2`). -/
abbrev HeavennCapRange : Type := Fin 3

/-- Geographic `(latitude, longitude)` coordinates (in degrees) of the five candidate HEAVENN
electrolyzer supply locations. -/
def heavennSupplyCoord : HeavennSupply → ℝ × ℝ
  | ⟨0, _⟩ => (53.44059, 6.82363)
  | ⟨1, _⟩ => (53.31919, 6.944017)
  | ⟨2, _⟩ => (52.754560, 6.936359)
  | ⟨3, _⟩ => (53.194191, 6.621600)
  | ⟨4, _⟩ => (53.080842, 6.928074)

/-- Geographic `(latitude, longitude)` coordinates (in degrees) of the Eemshaven import port. -/
def heavennPortCoord : HeavennPort → ℝ × ℝ
  | ⟨0, _⟩ => (53.45162, 6.82991)

/-- Geographic `(latitude, longitude)` coordinates (in degrees) of the thirteen HEAVENN hydrogen
demand clusters (D1–D13). -/
def heavennDemandCoord : HeavennDemand → ℝ × ℝ
  | ⟨0, _⟩ => (53.316718, 6.952066)
  | ⟨1, _⟩ => (53.44026, 6.83999)
  | ⟨2, _⟩ => (53.09345, 6.88291)
  | ⟨3, _⟩ => (52.774836, 6.906929)
  | ⟨4, _⟩ => (53.17392, 5.807429)
  | ⟨5, _⟩ => (52.72928, 6.507629)
  | ⟨6, _⟩ => (52.707468, 6.411857)
  | ⟨7, _⟩ => (53.206287, 6.598420)
  | ⟨8, _⟩ => (53.319264, 6.944039)
  | ⟨9, _⟩ => (52.77276, 6.449729)
  | ⟨10, _⟩ => (53.187391, 5.756540)
  | ⟨11, _⟩ => (53.321321, 6.942968)
  | ⟨12, _⟩ => (53.12805, 6.58622)

/-- Unified `(latitude, longitude)` coordinate map across all supply, port, and demand nodes in the
HEAVENN network. -/
def heavennNodeCoord : NetworkNode HeavennSupply HeavennPort HeavennDemand → ℝ × ℝ
  | Sum.inl i => heavennSupplyCoord i
  | Sum.inr (Sum.inl p) => heavennPortCoord p
  | Sum.inr (Sum.inr j) => heavennDemandCoord j

@[simp]
lemma heavennNodeCoord_supplyNode (i : HeavennSupply) :
    heavennNodeCoord (supplyNode i) = heavennSupplyCoord i := by rw [supplyNode_def]; rfl

@[simp]
lemma heavennNodeCoord_portNode (p : HeavennPort) :
    heavennNodeCoord (portNode p) = heavennPortCoord p := by rw [portNode_def]; rfl

@[simp]
lemma heavennNodeCoord_demandNode (j : HeavennDemand) :
    heavennNodeCoord (demandNode j) = heavennDemandCoord j := by rw [demandNode_def]; rfl

/-- Planar Euclidean distance (in kilometers, using `111` km/deg latitude and `67` km/deg
longitude at `53°N`) between any two nodes of the HEAVENN network. -/
noncomputable def heavennDistKm
    (u w : NetworkNode HeavennSupply HeavennPort HeavennDemand) : ℝ :=
  Real.sqrt ((((heavennNodeCoord u).1 - (heavennNodeCoord w).1) * 111) ^ 2 +
    (((heavennNodeCoord u).2 - (heavennNodeCoord w).2) * 67) ^ 2)

lemma heavennDistKm_def (u w : NetworkNode HeavennSupply HeavennPort HeavennDemand) :
    heavennDistKm u w =
      Real.sqrt ((((heavennNodeCoord u).1 - (heavennNodeCoord w).1) * 111) ^ 2 +
        (((heavennNodeCoord u).2 - (heavennNodeCoord w).2) * 67) ^ 2) := by rfl

/-- Nonnegativity of the planar kilometric distance between any pair of HEAVENN nodes. -/
theorem heavennDistKm_nonneg (u w : NetworkNode HeavennSupply HeavennPort HeavennDemand) :
    0 ≤ heavennDistKm u w :=
  Real.sqrt_nonneg _

@[simp]
theorem heavennDistKm_self (u : NetworkNode HeavennSupply HeavennPort HeavennDemand) :
    heavennDistKm u u = 0 := by
  simp [heavennDistKm]

theorem heavennDistKm_comm (u w : NetworkNode HeavennSupply HeavennPort HeavennDemand) :
    heavennDistKm u w = heavennDistKm w u := by
  rw [heavennDistKm_def, heavennDistKm_def]
  congr 1
  ring

/-! ### 2. Baseline Demand Trajectories, Cost Interpolation, Spillovers, and `heavennProgram` -/

/-- Year-2030 baseline annual hydrogen demand (in tons) at each HEAVENN demand cluster D1–D13. -/
def heavennDemand2030 : HeavennDemand → ℝ
  | ⟨0, _⟩ => 120000
  | ⟨1, _⟩ => 50000
  | ⟨2, _⟩ => 30000
  | ⟨3, _⟩ => 150
  | ⟨4, _⟩ => 4000
  | ⟨5, _⟩ => 3000
  | ⟨6, _⟩ => 75
  | ⟨7, _⟩ => 365
  | ⟨8, _⟩ => 32.5
  | ⟨9, _⟩ => 32.5
  | ⟨10, _⟩ => 32.5
  | ⟨11, _⟩ => 14.34
  | ⟨12, _⟩ => 16.43

/-- Year-2050 baseline annual hydrogen demand (in tons) at each HEAVENN demand cluster D1–D13. -/
def heavennDemand2050 : HeavennDemand → ℝ
  | ⟨0, _⟩ => 260000
  | ⟨1, _⟩ => 90000
  | ⟨2, _⟩ => 60000
  | ⟨3, _⟩ => 400
  | ⟨4, _⟩ => 12000
  | ⟨5, _⟩ => 9000
  | ⟨6, _⟩ => 200
  | ⟨7, _⟩ => 700
  | ⟨8, _⟩ => 55
  | ⟨9, _⟩ => 55
  | ⟨10, _⟩ => 55
  | ⟨11, _⟩ => 20
  | ⟨12, _⟩ => 27.38

/-- Strict positivity of 2030 baseline demand at every Northern Netherlands demand cluster. -/
theorem heavennDemand2030_pos (j : HeavennDemand) : 0 < heavennDemand2030 j := by
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hj⟩
  all_goals first | (norm_num [heavennDemand2030]; done) | omega

/-- Strict positivity of 2050 baseline demand at every Northern Netherlands demand cluster. -/
theorem heavennDemand2050_pos (j : HeavennDemand) : 0 < heavennDemand2050 j := by
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hj⟩
  all_goals first | (norm_num [heavennDemand2050]; done) | omega

/-- Strict baseline demand growth between 2030 and 2050 across all thirteen HEAVENN clusters. -/
theorem heavennDemand2030_lt_2050 (j : HeavennDemand) :
    heavennDemand2030 j < heavennDemand2050 j := by
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hj⟩
  all_goals first | (norm_num [heavennDemand2030, heavennDemand2050]; done) | omega

/-- Linear multi-period interpolation between 2030 (`t = 0`) and 2050 (`t = 4`) across the five
five-year planning periods. -/
noncomputable def heavennInterp (v₀ v₄ : ℝ) (t : Fin heavennPeriods) : ℝ :=
  v₀ + ((t.val : ℝ) / 4) * (v₄ - v₀)

lemma heavennInterp_def (v₀ v₄ : ℝ) (t : Fin heavennPeriods) :
    heavennInterp v₀ v₄ t = v₀ + ((t.val : ℝ) / 4) * (v₄ - v₀) := by rfl

@[simp]
lemma heavennInterp_zero (v₀ v₄ : ℝ) : heavennInterp v₀ v₄ 0 = v₀ := by
  simp [heavennInterp]

@[simp]
lemma heavennInterp_four (v₀ v₄ : ℝ) : heavennInterp v₀ v₄ ⟨4, by decide⟩ = v₄ := by
  norm_num [heavennInterp]

/-- Any value interpolated by `heavennInterp` lies between `min v₀ v₄` and `max v₀ v₄`. -/
theorem min_le_heavennInterp (v₀ v₄ : ℝ) (t : Fin heavennPeriods) :
    min v₀ v₄ ≤ heavennInterp v₀ v₄ t := by
  have ht0 : (0 : ℝ) ≤ (t.val : ℝ) / 4 := by positivity
  have ht1 : (t.val : ℝ) / 4 ≤ 1 := by
    have hlt5 : t.val < 5 := t.isLt
    have hlt : t.val ≤ 4 := by omega
    have hcast : (t.val : ℝ) ≤ 4 := by exact_mod_cast hlt
    linarith
  have hconv : heavennInterp v₀ v₄ t = (1 - (t.val : ℝ) / 4) * v₀ + ((t.val : ℝ) / 4) * v₄ := by
    rw [heavennInterp_def]; ring
  rw [hconv]
  have hm0 : (1 - (t.val : ℝ) / 4) * min v₀ v₄ ≤ (1 - (t.val : ℝ) / 4) * v₀ :=
    mul_le_mul_of_nonneg_left (min_le_left v₀ v₄) (by linarith)
  have hm4 : ((t.val : ℝ) / 4) * min v₀ v₄ ≤ ((t.val : ℝ) / 4) * v₄ :=
    mul_le_mul_of_nonneg_left (min_le_right v₀ v₄) ht0
  linarith

theorem heavennInterp_pos {v₀ v₄ : ℝ} (hv₀ : 0 < v₀) (hv₄ : 0 < v₄) (t : Fin heavennPeriods) :
    0 < heavennInterp v₀ v₄ t :=
  (lt_min hv₀ hv₄).trans_le (min_le_heavennInterp v₀ v₄ t)

theorem heavennInterp_nonneg {v₀ v₄ : ℝ} (hv₀ : 0 ≤ v₀) (hv₄ : 0 ≤ v₄) (t : Fin heavennPeriods) :
    0 ≤ heavennInterp v₀ v₄ t :=
  (le_min hv₀ hv₄).trans (min_le_heavennInterp v₀ v₄ t)

/-- Baseline mean hydrogen demand `μ̄_{jt}` across all thirteen HEAVENN demand clusters and five
planning periods, interpolated linearly from 2030 to 2050. -/
noncomputable def heavennBarMu (j : HeavennDemand) (t : Fin heavennPeriods) : ℝ :=
  heavennInterp (heavennDemand2030 j) (heavennDemand2050 j) t

lemma heavennBarMu_def (j : HeavennDemand) (t : Fin heavennPeriods) :
    heavennBarMu j t = heavennInterp (heavennDemand2030 j) (heavennDemand2050 j) t := by rfl

/-- Strict positivity of baseline mean hydrogen demand at every HEAVENN cluster and period. -/
theorem heavennBarMu_pos (j : HeavennDemand) (t : Fin heavennPeriods) :
    0 < heavennBarMu j t :=
  heavennInterp_pos (heavennDemand2030_pos j) (heavennDemand2050_pos j) t

theorem heavennBarMu_nonneg (j : HeavennDemand) (t : Fin heavennPeriods) :
    0 ≤ heavennBarMu j t :=
  (heavennBarMu_pos j t).le

/-- Strict temporal growth of baseline mean demand across periods at every HEAVENN cluster. -/
theorem heavennBarMu_strictMono (j : HeavennDemand) {t₁ t₂ : Fin heavennPeriods} (ht : t₁ < t₂) :
    heavennBarMu j t₁ < heavennBarMu j t₂ := by
  rw [heavennBarMu_def, heavennBarMu_def, heavennInterp_def, heavennInterp_def]
  have hlt_nat : t₁.val < t₂.val := ht
  have hlt_real : (t₁.val : ℝ) < (t₂.val : ℝ) := by exact_mod_cast hlt_nat
  have hdiff : 0 < heavennDemand2050 j - heavennDemand2030 j :=
    sub_pos.mpr (heavennDemand2030_lt_2050 j)
  nlinarith

/-- Normalized exponential distance spillover `λ^l_{ij} = 0.25 * exp(-Δ_{ij}/25) / ∑_{i'} exp(...)`
assigning higher demand growth sensitivity to closer candidate electrolyzer locations and summing
to `0.25` (25% maximum endogenous demand uplift) at each demand cluster `j`. -/
noncomputable def heavennLamL (i : HeavennSupply) (j : HeavennDemand) : ℝ :=
  0.25 * (Real.exp (-heavennDistKm (supplyNode i) (demandNode j) / 25) /
    ∑ i' : HeavennSupply, Real.exp (-heavennDistKm (supplyNode i') (demandNode j) / 25))

lemma heavennLamL_def (i : HeavennSupply) (j : HeavennDemand) :
    heavennLamL i j =
      0.25 * (Real.exp (-heavennDistKm (supplyNode i) (demandNode j) / 25) /
        ∑ i' : HeavennSupply, Real.exp (-heavennDistKm (supplyNode i') (demandNode j) / 25)) := by
  rfl

private lemma heavenn_exp_denom_pos (j : HeavennDemand) :
    0 < ∑ i' : HeavennSupply, Real.exp (-heavennDistKm (supplyNode i') (demandNode j) / 25) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Strict positivity of every location-based spillover coefficient `heavennLamL i j`. -/
theorem heavenn_lamL_pos (i : HeavennSupply) (j : HeavennDemand) :
    0 < heavennLamL i j := by
  rw [heavennLamL_def]
  exact mul_pos (by norm_num) (div_pos (Real.exp_pos _) (heavenn_exp_denom_pos j))

theorem heavenn_lamL_nonneg (i : HeavennSupply) (j : HeavennDemand) :
    0 ≤ heavennLamL i j :=
  (heavenn_lamL_pos i j).le

/-- Exact 25% normalization of location-based spillover coefficients across all five HEAVENN
supply nodes at every demand cluster `j`. -/
theorem heavenn_sum_lamL (j : HeavennDemand) :
    ∑ i : HeavennSupply, heavennLamL i j = 0.25 := by
  simp only [heavennLamL_def, ← Finset.mul_sum, ← Finset.sum_div]
  rw [div_self (heavenn_exp_denom_pos j).ne', mul_one]

/-- Distance monotonicity of `heavennLamL`: closer supply locations exert a strictly stronger
endogenous demand spillover on demand cluster `j`. -/
theorem heavennLamL_lt_of_dist_gt {i₁ i₂ : HeavennSupply} {j : HeavennDemand}
    (hdist : heavennDistKm (supplyNode i₁) (demandNode j) <
      heavennDistKm (supplyNode i₂) (demandNode j)) :
    heavennLamL i₂ j < heavennLamL i₁ j := by
  rw [heavennLamL_def, heavennLamL_def]
  have hexp : Real.exp (-heavennDistKm (supplyNode i₂) (demandNode j) / 25) <
      Real.exp (-heavennDistKm (supplyNode i₁) (demandNode j) / 25) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hexp (heavenn_exp_denom_pos j))
    (by norm_num)

/-- Multi-period hydrogen network expansion program for the HEAVENN Northern Netherlands case
study parameterized by relative mean-ambiguity radius `ε_pct`, using the direct numerical parameter
values calibrated from 2030 to 2050:
- `50_000_000` fixed electrolyzer set-up cost;
- variable PEM electrolyzer capital cost declining linearly from `1225` in 2030 to `550` in 2050;
- local production cost declining linearly from `3.8` in 2030 to `2.2` in 2050;
- port import cost equal to `3.8` in 2030 and 30% above local production cost in 2050;
- tube-trailer transportation cost proportional to `heavennDistKm`, declining linearly from
  `0.01` in 2030 to `0.008` in 2050;
- hydrogen selling revenue 20% above local production cost;
- demand support box `[0.75 * heavennBarMu, 1.25 * heavennBarMu]` and mean-ambiguity radius
  `|ε_pct| * heavennBarMu`. -/
noncomputable def heavennProgram (ε_pct : ℝ) :
    HydrogenExpansionProgram HeavennSupply HeavennPort HeavennDemand heavennPeriods where
  setupCost := fun _ _ ↦ 50_000_000
  varCapCost := fun _ t ↦ heavennInterp 1225 550 t
  capLimit := fun _ _ ↦ 2_000_000
  prodCost := fun _ t ↦ heavennInterp 3.8 2.2 t
  importCost := fun _ t ↦ heavennInterp 3.8 (1.3 * 2.2) t
  transCost := fun u w t ↦ heavennDistKm u w * heavennInterp 0.01 0.008 t
  revenue := fun _ t ↦ 1.2 * heavennInterp 3.8 2.2 t
  demandLow := fun j t ↦ 0.75 * heavennBarMu j t
  demandHigh := fun j t ↦ 1.25 * heavennBarMu j t
  meanRadius := fun j t ↦ |ε_pct| * heavennBarMu j t

/-- Baseline HEAVENN program instance with 5% relative mean-ambiguity tolerance (`ε_pct = 0.05`). -/
noncomputable def heavennBaseProgram :
    HydrogenExpansionProgram HeavennSupply HeavennPort HeavennDemand heavennPeriods :=
  heavennProgram 0.05

lemma heavennProgram_meanRadius_of_nonneg {ε_pct : ℝ} (hε : 0 ≤ ε_pct)
    (j : HeavennDemand) (t : Fin heavennPeriods) :
    (heavennProgram ε_pct).meanRadius j t = ε_pct * heavennBarMu j t := by
  change |ε_pct| * heavennBarMu j t = ε_pct * heavennBarMu j t
  rw [abs_of_nonneg hε]

/-! ### 3. Joint Intended-Domain Non-Vacuity and Structural Verification on HEAVENN -/

/-- Well-posedness of `heavennProgram ε_pct` for every relative ambiguity parameter `ε_pct`. -/
theorem isWellPosedProgram_heavenn (ε_pct : ℝ) :
    IsWellPosedProgram (heavennProgram ε_pct) := by
  rw [isWellPosedProgram_iff]
  refine ⟨fun _ _ ↦ by norm_num [heavennProgram],
    fun j t ↦ mul_nonneg (by norm_num) (heavennBarMu_nonneg j t),
    fun j t ↦ ?_,
    fun j t ↦ mul_nonneg (abs_nonneg ε_pct) (heavennBarMu_nonneg j t)⟩
  change 0.75 * heavennBarMu j t ≤ 1.25 * heavennBarMu j t
  linarith [heavennBarMu_pos j t]

/-- Strict support box width on HEAVENN: `demandLow j t < demandHigh j t` at every demand cluster
and planning period. -/
theorem heavenn_demandLow_lt_demandHigh (ε_pct : ℝ)
    (j : HeavennDemand) (t : Fin heavennPeriods) :
    (heavennProgram ε_pct).demandLow j t < (heavennProgram ε_pct).demandHigh j t := by
  change 0.75 * heavennBarMu j t < 1.25 * heavennBarMu j t
  linarith [heavennBarMu_pos j t]

/-- Explicit non-zero, full-network first-stage expansion plan (`x = 1`, `y = 500` MW per period)
witnessing interior first-stage feasibility on `heavennProgram ε_pct`. -/
theorem isFirstStageFeasible_heavenn_fullOpen (ε_pct : ℝ) :
    IsFirstStageFeasible (heavennProgram ε_pct) 1 (fun _ _ ↦ 500) := by
  rw [isFirstStageFeasible_iff]
  refine ⟨fun _ _ ↦ by norm_num [heavennProgram],
    fun i t ht ↦ ?_,
    fun _ _ ↦ Optimization.isBinary_one,
    fun _ _ ↦ by norm_num⟩
  rw [prevOpen_of_pos _ i t ht]
  exact le_rfl

/-- For every first-stage feasible `(x, y)` on HEAVENN, the cumulative location spillover
`∑ i, heavennLamL i j * x i t` lies in `[0, 0.25]`. -/
theorem heavenn_sum_lamL_mul_mem_Icc {ε_pct : ℝ}
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y)
    (j : HeavennDemand) (t : Fin heavennPeriods) :
    0 ≤ ∑ i : HeavennSupply, heavennLamL i j * x i t ∧
      ∑ i : HeavennSupply, heavennLamL i j * x i t ≤ 0.25 := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (heavenn_lamL_nonneg i j) (hfeas.x_nonneg i t),
    ?_⟩
  calc ∑ i : HeavennSupply, heavennLamL i j * x i t
      ≤ ∑ i : HeavennSupply, heavennLamL i j * 1 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hfeas.x_le_one i t) (heavenn_lamL_nonneg i j)
    _ = 0.25 := by simp [heavenn_sum_lamL j]

/-- Unconditional Endogenous Moment Support Containment: for every first-stage feasible `(x, y)` on
HEAVENN, `unboundedLocMoment heavennBarMu heavennLamL x` lies inside the demand support box
`[0.75 * heavennBarMu, 1.25 * heavennBarMu]`. -/
theorem heavenn_unboundedLocMoment_mem_demandSupport (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y) :
    unboundedLocMoment heavennBarMu heavennLamL x ∈ demandSupport (heavennProgram ε_pct) := by
  rw [mem_demandSupport_iff]
  intro j t
  obtain ⟨hlo, hhi⟩ := heavenn_sum_lamL_mul_mem_Icc hfeas j t
  have hmu := heavennBarMu_pos j t
  rw [unboundedLocMoment_apply]
  change 0.75 * heavennBarMu j t ≤ heavennBarMu j t * (1 + ∑ i, heavennLamL i j * x i t) ∧
    heavennBarMu j t * (1 + ∑ i, heavennLamL i j * x i t) ≤ 1.25 * heavennBarMu j t
  exact ⟨by nlinarith, by nlinarith⟩

/-- Explicit Dirac probability measure witnessing membership in the HEAVENN ambiguity set for every
`ε_pct` (including `ε_pct = 0`) and every first-stage feasible `(x, y)`. -/
theorem dirac_mem_heavenn_ambiguitySet (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y) :
    Measure.dirac (unboundedLocMoment heavennBarMu heavennLamL x) ∈
      ambiguitySet (heavennProgram ε_pct) (unboundedLocMoment heavennBarMu heavennLamL x) := by
  rw [dirac_mem_ambiguitySet_iff]
  refine ⟨heavenn_unboundedLocMoment_mem_demandSupport ε_pct hfeas, fun j t ↦ ?_⟩
  have hrad : 0 ≤ (heavennProgram ε_pct).meanRadius j t :=
    (isWellPosedProgram_heavenn ε_pct).meanRadius_nonneg j t
  exact ⟨by linarith, by linarith⟩

/-- Unconditional Ambiguity-Set Nonemptiness on HEAVENN: for every `ε_pct` (including `ε_pct = 0`)
and every first-stage feasible `(x, y)`, the endogenous ambiguity set is nonempty. -/
theorem heavenn_ambiguitySet_nonempty (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y) :
    (ambiguitySet (heavennProgram ε_pct)
      (unboundedLocMoment heavennBarMu heavennLamL x)).Nonempty :=
  ⟨_, dirac_mem_heavenn_ambiguitySet ε_pct hfeas⟩

/-- Strict Endogenous Demand Shift on HEAVENN: whenever opening profile `x` is nonnegative at
period `t` and opens at least one electrolyzer `i₀` (`0 < x i₀ t`, e.g., `x i₀ t = 1`), the
decision-dependent expected demand strictly exceeds the exogenous without-DDU baseline (`lamL = 0`)
at every Northern Netherlands demand cluster `j`. -/
theorem heavenn_ddu_strict_demand_increase
    {x : HeavennSupply → Fin heavennPeriods → ℝ} {t : Fin heavennPeriods}
    (hx_nn : ∀ i : HeavennSupply, 0 ≤ x i t)
    {i₀ : HeavennSupply} (hx_pos : 0 < x i₀ t) (j : HeavennDemand) :
    unboundedLocMoment heavennBarMu 0 x j t <
      unboundedLocMoment heavennBarMu heavennLamL x j t := by
  rw [unboundedLocMoment_apply, unboundedLocMoment_apply]
  have hzero : (∑ i : HeavennSupply, (0 : HeavennSupply → HeavennDemand → ℝ) i j * x i t) = 0 := by
    simp
  have hsingle : heavennLamL i₀ j * x i₀ t ≤
      ∑ i : HeavennSupply, heavennLamL i j * x i t :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (heavenn_lamL_nonneg i j) (hx_nn i))
      (Finset.mem_univ i₀)
  have hpos_sum : 0 < ∑ i : HeavennSupply, heavennLamL i j * x i t :=
    (mul_pos (heavenn_lamL_pos i₀ j) hx_pos).trans_le hsingle
  rw [hzero]
  nlinarith [heavennBarMu_pos j t]

/-- Bounded location-based moment cap `B̄_{jt} = 0.20` (20% maximum demand uplift) on HEAVENN. -/
def heavennBarB : HeavennDemand → Fin heavennPeriods → ℝ :=
  fun _ _ ↦ 0.20

theorem heavennBarB_nonneg (j : HeavennDemand) (t : Fin heavennPeriods) :
    0 ≤ heavennBarB j t := by
  norm_num [heavennBarB]

/-- Strict cap activation on HEAVENN: when all five Northern Netherlands electrolyzers are open
(`x = 1`, which is feasible via `isFirstStageFeasible_heavenn_fullOpen`), the 20% bounded moment
strictly caps the 25% unbounded moment at every demand cluster `j` and period `t`. -/
theorem heavenn_boundedLocMoment_lt_unboundedLocMoment_one
    (j : HeavennDemand) (t : Fin heavennPeriods) :
    boundedLocMoment heavennBarMu heavennLamL heavennBarB 1 j t <
      unboundedLocMoment heavennBarMu heavennLamL 1 j t := by
  rw [boundedLocMoment_apply, unboundedLocMoment_apply]
  have hsum : (∑ i : HeavennSupply, heavennLamL i j * (1 : HeavennSupply → Fin heavennPeriods → ℝ)
      i t) = 0.25 := by
    simp [heavenn_sum_lamL j]
  rw [hsum]
  change min (heavennBarMu j t * (1 + 0.25)) (heavennBarMu j t * (1 + 0.20)) <
    heavennBarMu j t * (1 + 0.25)
  have hmu := heavennBarMu_pos j t
  rw [min_eq_right (by linarith)]
  linarith

/-- Every first-stage feasible `(x, y)` on HEAVENN maps into `demandSupport` under
`boundedLocMoment heavennBarMu heavennLamL heavennBarB`. -/
theorem heavenn_boundedLocMoment_mem_demandSupport (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y) :
    boundedLocMoment heavennBarMu heavennLamL heavennBarB x ∈
      demandSupport (heavennProgram ε_pct) := by
  rw [mem_demandSupport_iff]
  intro j t
  obtain ⟨hlo, hhi⟩ := heavenn_sum_lamL_mul_mem_Icc hfeas j t
  have hmu := heavennBarMu_pos j t
  rw [boundedLocMoment_apply]
  change 0.75 * heavennBarMu j t ≤
      min (heavennBarMu j t * (1 + ∑ i, heavennLamL i j * x i t))
        (heavennBarMu j t * (1 + 0.20)) ∧
    min (heavennBarMu j t * (1 + ∑ i, heavennLamL i j * x i t))
        (heavennBarMu j t * (1 + 0.20)) ≤ 1.25 * heavennBarMu j t
  refine ⟨le_min (by nlinarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- Unconditional Ambiguity-Set Nonemptiness for bounded location-based moments on HEAVENN. -/
theorem heavenn_bounded_ambiguitySet_nonempty (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y) :
    (ambiguitySet (heavennProgram ε_pct)
      (boundedLocMoment heavennBarMu heavennLamL heavennBarB x)).Nonempty := by
  refine ⟨Measure.dirac (boundedLocMoment heavennBarMu heavennLamL heavennBarB x), ?_⟩
  rw [dirac_mem_ambiguitySet_iff]
  have hrad := (isWellPosedProgram_heavenn ε_pct).meanRadius_nonneg
  exact ⟨heavenn_boundedLocMoment_mem_demandSupport ε_pct hfeas,
    fun j t ↦ ⟨by linarith [hrad j t], by linarith [hrad j t]⟩⟩

/-! ### 4. Three-Tier Capacity-Based Moment Instance and Discrete Scenario Support on HEAVENN -/

/-- Lower thresholds `[0, 200, 400]` (in MW) for the three HEAVENN cumulative capacity regimes. -/
def heavennCapLow : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ
  | _, _, ⟨0, _⟩ => 0
  | _, _, ⟨1, _⟩ => 200
  | _, _, ⟨2, _⟩ => 400

/-- Upper thresholds `[200, 400, 10_000_000]` (in MW, where `10_000_000 = 5 * capLimit` bounds
cumulative 5-period capacity) for the three HEAVENN cumulative capacity regimes. -/
def heavennCapHigh : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ
  | _, _, ⟨0, _⟩ => 200
  | _, _, ⟨1, _⟩ => 400
  | _, _, ⟨2, _⟩ => 10_000_000

/-- Big-M constant `10_000_000` for the three-tier HEAVENN cumulative capacity indicator
constraints. -/
def heavennCapBigM : ℝ := 10_000_000

/-- Regime-level total demand spillover scales (`0%`, `15%`, `30%` for capacity ranges 1, 2, 3). -/
def heavennCapScale : HeavennCapRange → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0.15
  | ⟨2, _⟩ => 0.30

/-- Normalized exponential distance spillover `heavennLamC i j r` for capacity regime `r`, summing
over `i : HeavennSupply` to `0`, `0.15`, and `0.30` in ranges `0`, `1`, and `2`. -/
noncomputable def heavennLamC
    (i : HeavennSupply) (j : HeavennDemand) (r : HeavennCapRange) : ℝ :=
  heavennCapScale r * (Real.exp (-heavennDistKm (supplyNode i) (demandNode j) / 25) /
    ∑ i' : HeavennSupply, Real.exp (-heavennDistKm (supplyNode i') (demandNode j) / 25))

/-- Bounded capacity-based moment cap `B̄_{jt} = 0.25` compatible with `[0.75 * μ̄, 1.25 * μ̄]`. -/
def heavennCapBarB : HeavennDemand → Fin heavennPeriods → ℝ :=
  fun _ _ ↦ 0.25

/-- Capacity-based HEAVENN program variant with support box `[0.70 * heavennBarMu,
1.30 * heavennBarMu]` accommodating the full 30% range-3 unbounded capacity spillover. -/
noncomputable def heavennCapProgram (ε_pct : ℝ) :
    HydrogenExpansionProgram HeavennSupply HeavennPort HeavennDemand heavennPeriods :=
  { heavennProgram ε_pct with
    demandLow := fun j t ↦ 0.70 * heavennBarMu j t
    demandHigh := fun j t ↦ 1.30 * heavennBarMu j t }

theorem isWellPosedProgram_heavennCap (ε_pct : ℝ) :
    IsWellPosedProgram (heavennCapProgram ε_pct) := by
  rw [isWellPosedProgram_iff]
  refine ⟨fun _ _ ↦ by norm_num [heavennCapProgram, heavennProgram],
    fun j t ↦ mul_nonneg (by norm_num) (heavennBarMu_nonneg j t),
    fun j t ↦ ?_,
    fun j t ↦ mul_nonneg (abs_nonneg ε_pct) (heavennBarMu_nonneg j t)⟩
  change 0.70 * heavennBarMu j t ≤ 1.30 * heavennBarMu j t
  linarith [heavennBarMu_pos j t]

theorem heavenn_lamC_nonneg (i : HeavennSupply) (j : HeavennDemand) (r : HeavennCapRange) :
    0 ≤ heavennLamC i j r := by
  have hsc : 0 ≤ heavennCapScale r := by
    rcases r with ⟨_ | _ | _ | n, hr⟩
    all_goals first | (norm_num [heavennCapScale]; done) | omega
  exact mul_nonneg hsc (div_nonneg (Real.exp_nonneg _) (heavenn_exp_denom_pos j).le)

theorem heavenn_sum_lamC (j : HeavennDemand) (r : HeavennCapRange) :
    ∑ i : HeavennSupply, heavennLamC i j r = heavennCapScale r := by
  simp only [heavennLamC, ← Finset.mul_sum, ← Finset.sum_div]
  rw [div_self (heavenn_exp_denom_pos j).ne', mul_one]

private lemma cumCapacity_le_heavennCapBigM {P : HydrogenExpansionProgram
    HeavennSupply HeavennPort HeavennDemand heavennPeriods}
    (hcap : ∀ i t, P.capLimit i t = 2_000_000)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (i : HeavennSupply) (t : Fin heavennPeriods) :
    0 ≤ cumCapacity y i t ∧ cumCapacity y i t ≤ heavennCapBigM := by
  refine ⟨cumCapacity_nonneg (fun t' ↦ hfeas.y_nonneg i t') t, ?_⟩
  have hle_univ : cumCapacity y i t ≤ ∑ t' : Fin heavennPeriods, y i t' := by
    rw [cumCapacity_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun t' _ _ ↦ hfeas.y_nonneg i t'
  have hy_bd : ∀ t', y i t' ≤ 2_000_000 := fun t' ↦ by
    have hb := hfeas.y_le_capLimit (fun i' s ↦ by rw [hcap i' s]; norm_num) i t'
    rwa [hcap i t'] at hb
  calc cumCapacity y i t
      ≤ ∑ _t' : Fin heavennPeriods, (2_000_000 : ℝ) :=
        hle_univ.trans (Finset.sum_le_sum fun t' _ ↦ hy_bd t')
    _ = heavennCapBigM := by norm_num [heavennCapBigM, heavennPeriods]

private noncomputable def heavennCapIndicator (c : ℝ) : HeavennCapRange → ℝ
  | ⟨0, _⟩ => if c ≤ 200 then 1 else 0
  | ⟨1, _⟩ => if 200 < c ∧ c ≤ 400 then 1 else 0
  | ⟨2, _⟩ => if 400 < c then 1 else 0

/-- Universal Capacity-Range Partitionability: every first-stage feasible `(x, y)` on a program `P`
with `capLimit = 2_000_000` (including both `heavennProgram ε_pct` and `heavennCapProgram ε_pct`)
admits a binary regime indicator `e` satisfying `IsCapFirstStageFeasible`. -/
theorem exists_heavenn_capRange_partition
    {P : HydrogenExpansionProgram HeavennSupply HeavennPort HeavennDemand heavennPeriods}
    (hcap : ∀ i t, P.capLimit i t = 2_000_000)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ} (hfeas : IsFirstStageFeasible P x y) :
    ∃ e : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ,
      IsCapFirstStageFeasible P heavennCapLow heavennCapHigh heavennCapBigM x y e := by
  refine ⟨fun i t r ↦ heavennCapIndicator (cumCapacity y i t) r,
    isCapFirstStageFeasible_iff.mpr ⟨hfeas, ?_⟩⟩
  rw [isCapacityRangeFeasible_iff]
  refine ⟨fun i t r ↦ ?_, fun i t ↦ ?_, fun i t r ↦ ?_⟩
  · obtain ⟨hc_lo, hc_hi⟩ := cumCapacity_le_heavennCapBigM hcap hfeas i t
    dsimp [heavennCapBigM] at hc_hi ⊢
    rcases r with ⟨_ | _ | _ | n, hr⟩
    · dsimp [heavennCapIndicator, heavennCapLow, heavennCapHigh]
      split_ifs with h1 <;> exact ⟨by linarith, by linarith⟩
    · dsimp [heavennCapIndicator, heavennCapLow, heavennCapHigh]
      split_ifs with h1
      · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exact ⟨by linarith, by linarith⟩
    · dsimp [heavennCapIndicator, heavennCapLow, heavennCapHigh]
      split_ifs with h1 <;> exact ⟨by linarith, by linarith⟩
    · omega
  · rw [Fin.sum_univ_three]
    let c := cumCapacity y i t
    change (if c ≤ 200 then (1 : ℝ) else 0) +
      (if 200 < c ∧ c ≤ 400 then 1 else 0) +
      (if 400 < c then 1 else 0) = 1
    by_cases h1 : c ≤ 200
    · have h2 : ¬ (200 < c ∧ c ≤ 400) := fun h ↦ by linarith [h.1]
      have h3 : ¬ (400 < c) := by linarith
      simp [h1, h2, h3]
    · by_cases h2 : c ≤ 400
      · have h2' : 200 < c ∧ c ≤ 400 := ⟨by linarith, h2⟩
        have h3 : ¬ (400 < c) := by linarith
        simp [h1, h2', h3]
      · have h2' : ¬ (200 < c ∧ c ≤ 400) := fun h ↦ h2 h.2
        have h3 : 400 < c := by linarith
        simp [h1, h2', h3]
  · rcases r with ⟨_ | _ | _ | n, hr⟩
    · dsimp [heavennCapIndicator]
      split_ifs
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
    · dsimp [heavennCapIndicator]
      split_ifs
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
    · dsimp [heavennCapIndicator]
      split_ifs
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
    · omega

private lemma heavenn_sum_lamC_mul_mem_Icc
    {y : HeavennSupply → Fin heavennPeriods → ℝ}
    {e : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ}
    (hcap : IsCapacityRangeFeasible heavennCapLow heavennCapHigh heavennCapBigM y e)
    (j : HeavennDemand) (t : Fin heavennPeriods) :
    0 ≤ ∑ i : HeavennSupply, ∑ r : HeavennCapRange, heavennLamC i j r * e i t r ∧
      ∑ i : HeavennSupply, ∑ r : HeavennCapRange, heavennLamC i j r * e i t r ≤ 0.30 := by
  rcases isCapacityRangeFeasible_iff.mp hcap with ⟨_, hcap_sum, hcap_bin⟩
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (heavenn_lamC_nonneg i j r) (hcap_bin i t r).nonneg, ?_⟩
  have hr_le : ∀ i r, heavennLamC i j r ≤ heavennLamC i j ⟨2, by decide⟩ := fun i r ↦ by
    dsimp [heavennLamC]
    refine mul_le_mul_of_nonneg_right ?_
      (div_nonneg (Real.exp_nonneg _) (heavenn_exp_denom_pos j).le)
    rcases r with ⟨_ | _ | _ | n, hr⟩
    all_goals first | (norm_num [heavennCapScale]; done) | omega
  calc ∑ i : HeavennSupply, ∑ r : HeavennCapRange, heavennLamC i j r * e i t r
      ≤ ∑ i : HeavennSupply, ∑ r : HeavennCapRange,
          heavennLamC i j ⟨2, by decide⟩ * e i t r :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (hr_le i r) (hcap_bin i t r).nonneg
    _ = ∑ i : HeavennSupply, heavennLamC i j ⟨2, by decide⟩ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, hcap_sum i t, mul_one]
    _ = 0.30 := by
        rw [heavenn_sum_lamC j ⟨2, by decide⟩]
        rfl

/-- Unconditional Ambiguity-Set Nonemptiness for `unboundedCapMoment` on `heavennCapProgram`. -/
theorem heavennCap_ambiguitySet_nonempty (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    {e : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ}
    (hfeas : IsCapFirstStageFeasible (heavennCapProgram ε_pct)
      heavennCapLow heavennCapHigh heavennCapBigM x y e) :
    (ambiguitySet (heavennCapProgram ε_pct)
      (unboundedCapMoment heavennBarMu heavennLamC e)).Nonempty := by
  refine ⟨Measure.dirac (unboundedCapMoment heavennBarMu heavennLamC e), ?_⟩
  rw [dirac_mem_ambiguitySet_iff, mem_demandSupport_iff]
  refine ⟨fun j t ↦ ?_, fun j t ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := heavenn_sum_lamC_mul_mem_Icc (isCapFirstStageFeasible_iff.mp hfeas).2 j t
    have hmu := heavennBarMu_pos j t
    rw [unboundedCapMoment_apply]
    change 0.70 * heavennBarMu j t ≤
        heavennBarMu j t * (1 + ∑ i, ∑ r, heavennLamC i j r * e i t r) ∧
      heavennBarMu j t * (1 + ∑ i, ∑ r, heavennLamC i j r * e i t r) ≤
        1.30 * heavennBarMu j t
    exact ⟨by nlinarith, by nlinarith⟩
  · have hrad := (isWellPosedProgram_heavennCap ε_pct).meanRadius_nonneg j t
    exact ⟨by linarith, by linarith⟩

/-- Unconditional Ambiguity-Set Nonemptiness for `boundedCapMoment` on `heavennProgram` with cap
`heavennCapBarB = 0.25`. -/
theorem heavenn_boundedCap_ambiguitySet_nonempty (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    {e : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ}
    (hfeas : IsCapFirstStageFeasible (heavennProgram ε_pct)
      heavennCapLow heavennCapHigh heavennCapBigM x y e) :
    (ambiguitySet (heavennProgram ε_pct)
      (boundedCapMoment heavennBarMu heavennLamC heavennCapBarB e)).Nonempty := by
  refine ⟨Measure.dirac (boundedCapMoment heavennBarMu heavennLamC heavennCapBarB e), ?_⟩
  rw [dirac_mem_ambiguitySet_iff, mem_demandSupport_iff]
  refine ⟨fun j t ↦ ?_, fun j t ↦ ?_⟩
  · obtain ⟨hlo, _⟩ := heavenn_sum_lamC_mul_mem_Icc (isCapFirstStageFeasible_iff.mp hfeas).2 j t
    have hmu := heavennBarMu_pos j t
    rw [boundedCapMoment_apply]
    change 0.75 * heavennBarMu j t ≤
        min (heavennBarMu j t * (1 + ∑ i, ∑ r, heavennLamC i j r * e i t r))
          (heavennBarMu j t * (1 + 0.25)) ∧
      min (heavennBarMu j t * (1 + ∑ i, ∑ r, heavennLamC i j r * e i t r))
          (heavennBarMu j t * (1 + 0.25)) ≤ 1.25 * heavennBarMu j t
    exact ⟨le_min (by nlinarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  · have hrad := (isWellPosedProgram_heavenn ε_pct).meanRadius_nonneg j t
    exact ⟨by linarith, by linarith⟩

/-- Two-scenario index type for the comonotonic discrete HEAVENN demand support. -/
abbrev HeavennScenarioIdx : Type := Fin 2

/-- Full two-scenario finite index set `{0, 1}` on HEAVENN. -/
def heavennScenarioSet : Finset HeavennScenarioIdx := Finset.univ

/-- Non-degenerate two-point discrete scenario family consisting of the lower (`0.75 * μ̄`) and
upper (`1.25 * μ̄`) support endpoints across all HEAVENN demand clusters and periods. -/
noncomputable def heavennDiscreteScenarios :
    HeavennScenarioIdx → HeavennDemand → Fin heavennPeriods → ℝ
  | ⟨0, _⟩, j, t => 0.75 * heavennBarMu j t
  | ⟨1, _⟩, j, t => 1.25 * heavennBarMu j t

/-- Strict separation between the low and high discrete scenarios at every cluster and period. -/
theorem heavennDiscreteScenarios_lt (j : HeavennDemand) (t : Fin heavennPeriods) :
    heavennDiscreteScenarios 0 j t < heavennDiscreteScenarios 1 j t := by
  change 0.75 * heavennBarMu j t < 1.25 * heavennBarMu j t
  linarith [heavennBarMu_pos j t]

/-- Every scenario in `heavennDiscreteScenarios` lies in `demandSupport (heavennProgram ε_pct)`. -/
theorem heavennDiscreteScenarios_mem_demandSupport (ε_pct : ℝ) :
    ∀ k ∈ heavennScenarioSet,
      heavennDiscreteScenarios k ∈ demandSupport (heavennProgram ε_pct) := by
  intro k _
  rw [mem_demandSupport_iff]
  intro j t
  have hmu := heavennBarMu_pos j t
  rcases k with ⟨_ | _ | n, hk⟩
  · change 0.75 * heavennBarMu j t ≤ 0.75 * heavennBarMu j t ∧
      0.75 * heavennBarMu j t ≤ 1.25 * heavennBarMu j t
    exact ⟨le_rfl, by linarith⟩
  · change 0.75 * heavennBarMu j t ≤ 1.25 * heavennBarMu j t ∧
      1.25 * heavennBarMu j t ≤ 1.25 * heavennBarMu j t
    exact ⟨by linarith, le_rfl⟩
  · omega

/-- Uniform (`1/2`, `1/2`) weights witness discrete moment feasibility on `heavennProgram ε_pct`
simultaneously across all `(j, t)` and all first-stage feasible `(x, y)` whenever `0.25 ≤ ε_pct`. -/
theorem heavenn_discrete_ambiguity_nonempty {ε_pct : ℝ} (hε : 0.25 ≤ ε_pct)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y) :
    ∃ π : HeavennScenarioIdx → ℝ,
      (∀ k ∈ heavennScenarioSet, 0 ≤ π k) ∧ ∑ k ∈ heavennScenarioSet, π k = 1 ∧
      ∀ j t, unboundedLocMoment heavennBarMu heavennLamL x j t -
          (heavennProgram ε_pct).meanRadius j t ≤
            ∑ k ∈ heavennScenarioSet, π k * heavennDiscreteScenarios k j t ∧
        ∑ k ∈ heavennScenarioSet, π k * heavennDiscreteScenarios k j t ≤
          unboundedLocMoment heavennBarMu heavennLamL x j t +
            (heavennProgram ε_pct).meanRadius j t := by
  refine ⟨fun _ ↦ 0.5, fun _ _ ↦ by norm_num, ?_, fun j t ↦ ?_⟩
  · simp [heavennScenarioSet]
    norm_num
  · have havg : ∑ k ∈ heavennScenarioSet, (0.5 : ℝ) * heavennDiscreteScenarios k j t =
        heavennBarMu j t := by
      simp only [heavennScenarioSet, Fin.sum_univ_two]
      change 0.5 * (0.75 * heavennBarMu j t) + 0.5 * (1.25 * heavennBarMu j t) = heavennBarMu j t
      ring
    rw [havg, heavennProgram_meanRadius_of_nonneg (by linarith), unboundedLocMoment_apply]
    obtain ⟨hlo, hhi⟩ := heavenn_sum_lamL_mul_mem_Icc hfeas j t
    have hmu := heavennBarMu_pos j t
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### 5. Existence of Robust Optimal Plans and Unconditional HEAVENN Reformulation Theorems -/

/-- Global `ℓ₁`-Lipschitz continuity of `y ↦ worstCaseExpectedCost P m y` on the nonnegative
capacity orthant for any well-posed program `P` and nonempty `ambiguitySet P m`. -/
theorem exists_lipschitz_worstCaseExpectedCost {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {m : Demand → Fin T → ℝ} (hne : (ambiguitySet P m).Nonempty) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {y₁ y₂ : Supply → Fin T → ℝ},
      (∀ i t, 0 ≤ y₁ i t) → (∀ i t, 0 ≤ y₂ i t) →
      |worstCaseExpectedCost P m y₁ - worstCaseExpectedCost P m y₂| ≤
        L * ∑ i : Supply, ∑ t : Fin T, |y₁ i t - y₂ i t| := by
  obtain ⟨L, hL_nn, hLip⟩ := exists_lipschitz_recourseValue_pair P
  have half : ∀ {ya yb : Supply → Fin T → ℝ}, (∀ i t, 0 ≤ ya i t) → (∀ i t, 0 ≤ yb i t) →
      worstCaseExpectedCost P m ya - worstCaseExpectedCost P m yb ≤
        L * ∑ i : Supply, ∑ t : Fin T, |ya i t - yb i t| := by
    intro ya yb hya hyb
    let Δ : ℝ := L * ∑ i : Supply, ∑ t : Fin T, |ya i t - yb i t|
    suffices hle : worstCaseExpectedCost P m ya ≤ worstCaseExpectedCost P m yb + Δ by linarith
    rw [worstCaseExpectedCost_def P m ya]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨hprob, hsupp, _⟩ := mem_ambiguitySet_iff.mp hμ
    have hint_a := integrable_recourseValue_of_mem_ambiguitySet hP hya hμ
    have hint_b := integrable_recourseValue_of_mem_ambiguitySet hP hyb hμ
    have hae : ∀ᵐ ξ ∂μ, recourseValue P ya ξ ≤ recourseValue P yb ξ + Δ := by
      refine (ae_iff.mpr hsupp).mono fun ξ hξ ↦ ?_
      have hξ_nn : ∀ j t, 0 ≤ ξ j t :=
        fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
      have hbd := hLip hya hyb hξ_nn hξ_nn
      have hzero : (∑ j : Demand, ∑ t : Fin T, |ξ j t - ξ j t|) = 0 := by simp
      rw [hzero, add_zero] at hbd
      linarith [(abs_le.mp hbd).2]
    calc ∫ ξ, recourseValue P ya ξ ∂μ
        ≤ ∫ ξ, (recourseValue P yb ξ + Δ) ∂μ :=
          integral_mono_ae hint_a (hint_b.add (integrable_const Δ)) hae
      _ = (∫ ξ, recourseValue P yb ξ ∂μ) + Δ := by
          rw [integral_add hint_b (integrable_const Δ), integral_const, smul_eq_mul,
            measureReal_def, hprob.measure_univ, ENNReal.toReal_one, one_mul]
      _ ≤ worstCaseExpectedCost P m yb + Δ := by
          linarith [integral_recourseValue_le_worstCaseExpectedCost hP hyb hμ]
  refine ⟨L, hL_nn, fun {y₁ y₂} hy₁ hy₂ ↦ abs_sub_le_iff.mpr ⟨half hy₁ hy₂, ?_⟩⟩
  have hrev := half hy₂ hy₁
  have hsym : (∑ i : Supply, ∑ t : Fin T, |y₂ i t - y₁ i t|) =
      ∑ i : Supply, ∑ t : Fin T, |y₁ i t - y₂ i t| :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  rwa [hsym] at hrev

/-- Continuity of `y ↦ worstCaseExpectedCost P m y` on `{y | ∀ i t, 0 ≤ y i t}`. -/
theorem continuousOn_worstCaseExpectedCost {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {m : Demand → Fin T → ℝ} (hne : (ambiguitySet P m).Nonempty) :
    ContinuousOn (worstCaseExpectedCost P m) {y : Supply → Fin T → ℝ | ∀ i t, 0 ≤ y i t} := by
  obtain ⟨L, hL_nn, hLip⟩ := exists_lipschitz_worstCaseExpectedCost hP hne
  rw [Metric.continuousOn_iff]
  intro y₁ hy₁ ε hε
  let N : ℝ := (Fintype.card Supply : ℝ) * (T : ℝ)
  let K : ℝ := L * N + 1
  have hN_nn : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hL_nn hN_nn) zero_lt_one
  refine ⟨ε / K, div_pos hε hK, fun y₂ hy₂ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hy_c : ∀ i t, |y₂ i t - y₁ i t| ≤ dist y₂ y₁ := fun i t ↦ by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (y₂ i) (y₁ i) t).trans (dist_le_pi_dist y₂ y₁ i)
  have hsum_le : (∑ i : Supply, ∑ t : Fin T, |y₂ i t - y₁ i t|) ≤ N * dist y₂ y₁ := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hy_c i t).trans_eq ?_
    simp [N, mul_assoc]
  have h1 : |worstCaseExpectedCost P m y₂ - worstCaseExpectedCost P m y₁| ≤
      L * (N * dist y₂ y₁) :=
    (hLip hy₂ hy₁).trans (mul_le_mul_of_nonneg_left hsum_le hL_nn)
  have h2 : L * (N * dist y₂ y₁) ≤ K * dist y₂ y₁ := by
    have heq : L * (N * dist y₂ y₁) = (L * N) * dist y₂ y₁ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) dist_nonneg
  have h3 : K * dist y₂ y₁ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
  have h4 : K * (ε / K) = ε := mul_div_cancel₀ ε hK.ne'
  linarith

/-- General Existence of Robust Optimal Expansion Plans: for any well-posed finite-network program
`P` and opening-dependent moment map `μ` admitting nonempty ambiguity sets on all feasible plans,
there exists a robust optimal expansion plan `(x, y)`. -/
theorem exists_isRobustOptimal_of_locMoment {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (μ : (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (h_ne : ∀ x y, IsFirstStageFeasible P x y → (ambiguitySet P (μ x)).Nonempty) :
    ∃ x y, IsRobustOptimal P (fun x _ ↦ μ x) x y := by
  classical
  let xOfBool (b : Supply → Fin T → Bool) : Supply → Fin T → ℝ :=
    fun i t ↦ if b i t then 1 else 0
  let B : Finset (Supply → Fin T → Bool) := Finset.univ.filter fun b ↦
    ∀ i (t : Fin T), 0 < t.val → prevOpen (xOfBool b) i t ≤ xOfBool b i t
  have hb₀_mem : (fun _ _ ↦ false) ∈ B := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i t _ ↦ ?_⟩
    have hz : xOfBool (fun _ _ ↦ false) = 0 := rfl
    rw [hz, prevOpen_zero_fun]; exact le_rfl
  have hfeas_zero : ∀ b ∈ B, IsFirstStageFeasible P (xOfBool b) 0 := by
    intro b hb
    rw [isFirstStageFeasible_iff]
    refine ⟨fun i t ↦ mul_nonneg (hP.capLimit_nonneg i t)
        (by dsimp [xOfBool]; split_ifs <;> norm_num),
      (Finset.mem_filter.mp hb).2,
      fun i t ↦ by
        dsimp [xOfBool]; split_ifs
        · exact Optimization.isBinary_one
        · exact Optimization.isBinary_zero,
      fun _ _ ↦ le_rfl⟩
  have hex_y : ∀ b : {b // b ∈ B}, ∃ y : Supply → Fin T → ℝ,
      IsFirstStageFeasible P (xOfBool b.1) y ∧
      ∀ y', IsFirstStageFeasible P (xOfBool b.1) y' →
        robustObjective P (fun x _ ↦ μ x) (xOfBool b.1) y ≤
          robustObjective P (fun x _ ↦ μ x) (xOfBool b.1) y' := by
    intro ⟨b, hb⟩
    have hf0 := hfeas_zero b hb
    rcases isFirstStageFeasible_iff.mp hf0 with ⟨_, hf0_prev, hf0_bin, _⟩
    let Y : Set (Supply → Fin T → ℝ) :=
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun t ↦ Set.Icc 0 (P.capLimit i t * xOfBool b i t)
    have hY_iff : ∀ y, y ∈ Y ↔ IsFirstStageFeasible P (xOfBool b) y := fun y ↦ by
      simp only [Y, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
        isFirstStageFeasible_iff]
      exact ⟨fun h ↦ ⟨fun i t ↦ (h i t).2, hf0_prev, hf0_bin, fun i t ↦ (h i t).1⟩,
        fun h i t ↦ ⟨h.2.2.2 i t, h.1 i t⟩⟩
    have hY_comp : IsCompact Y :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcont_f : Continuous (fun y : Supply → Fin T → ℝ ↦ firstStageCost P (xOfBool b) y) :=
      (continuous_firstStageCost P).comp (continuous_const.prodMk continuous_id)
    have hcont_w : ContinuousOn (worstCaseExpectedCost P (μ (xOfBool b))) Y :=
      (continuousOn_worstCaseExpectedCost hP (h_ne _ 0 hf0)).mono
        fun y hy i t ↦ (hy i trivial t trivial).1
    have hcont_obj : ContinuousOn (fun y ↦ robustObjective P (fun x _ ↦ μ x) (xOfBool b) y) Y := by
      simp_rw [robustObjective_apply]
      exact hcont_f.continuousOn.add hcont_w
    obtain ⟨y_min, hy_mem, hy_min⟩ := hY_comp.exists_isMinOn ⟨0, (hY_iff 0).mpr hf0⟩ hcont_obj
    exact ⟨y_min, (hY_iff y_min).mp hy_mem,
      fun y' hy' ↦ isMinOn_iff.mp hy_min y' ((hY_iff y').mpr hy')⟩
  choose yOpt hyOpt using hex_y
  have hSub_ne : (Finset.univ : Finset {b // b ∈ B}).Nonempty := ⟨⟨_, hb₀_mem⟩, Finset.mem_univ _⟩
  obtain ⟨b_star, _, hb_min⟩ := Finset.exists_min_image Finset.univ
    (fun b : {b // b ∈ B} ↦ robustObjective P (fun x _ ↦ μ x) (xOfBool b.1) (yOpt b)) hSub_ne
  refine ⟨xOfBool b_star.1, yOpt b_star,
    isRobustOptimal_iff.mpr ⟨(hyOpt b_star).1, fun x' y' hfeas' ↦ ?_⟩⟩
  let b' : Supply → Fin T → Bool := fun i t ↦ decide (x' i t = 1)
  have hx'_eq : xOfBool b' = x' := by
    ext i t
    dsimp [xOfBool, b']
    rcases hfeas'.x_isBinary i t with hx0 | hx1
    · simp [hx0]
    · simp [hx1]
  have hb'_mem : b' ∈ B := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hx'_eq]
    exact fun i t ht ↦ hfeas'.prevOpen_le_x i ht
  have h1 := hb_min ⟨b', hb'_mem⟩ (Finset.mem_univ _)
  have h2 := (hyOpt ⟨b', hb'_mem⟩).2 y' (by rwa [hx'_eq])
  dsimp only at h1 h2
  rw [hx'_eq] at h1 h2
  exact h1.trans h2

/-- Existence of a Robust Optimal Expansion Plan on the HEAVENN Northern Netherlands network for
every relative ambiguity radius `ε_pct`. -/
theorem exists_isRobustOptimal_heavenn (ε_pct : ℝ) :
    ∃ x y, IsRobustOptimal (heavennProgram ε_pct)
      (fun x _ ↦ unboundedLocMoment heavennBarMu heavennLamL x) x y :=
  exists_isRobustOptimal_of_locMoment (isWellPosedProgram_heavenn ε_pct)
    (unboundedLocMoment heavennBarMu heavennLamL)
    (fun _ _ hf ↦ heavenn_ambiguitySet_nonempty ε_pct hf)

/-- Existence of a Robust Optimal Expansion Plan on HEAVENN under the 20% bounded location-based
moment function `heavennBarB`. -/
theorem exists_isRobustOptimal_heavenn_bounded (ε_pct : ℝ) :
    ∃ x y, IsRobustOptimal (heavennProgram ε_pct)
      (fun x _ ↦ boundedLocMoment heavennBarMu heavennLamL heavennBarB x) x y :=
  exists_isRobustOptimal_of_locMoment (isWellPosedProgram_heavenn ε_pct)
    (boundedLocMoment heavennBarMu heavennLamL heavennBarB)
    (fun _ _ hf ↦ heavenn_bounded_ambiguitySet_nonempty ε_pct hf)

/-- Unconditional Monolithic Reformulation on HEAVENN: `(x, y)` is robust optimal for the Northern
Netherlands expansion problem if and only if `(x, y)` extends to an optimal solution of the
dualized monolithic program. -/
theorem heavenn_monolithic_reformulation (ε_pct : ℝ)
    (x y : HeavennSupply → Fin heavennPeriods → ℝ) :
    let P := heavennProgram ε_pct
    let μ := fun x (_ : HeavennSupply → Fin heavennPeriods → ℝ) ↦
      unboundedLocMoment heavennBarMu heavennLamL x
    IsRobustOptimal P μ x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : HeavennDemand → Fin heavennPeriods → ℝ,
        IsFirstStageFeasible P x y ∧ IsMomentDualFeasible P y α β₁ β₂ ∧
        ∀ x' y' α' β₁' β₂', IsFirstStageFeasible P x' y' →
          IsMomentDualFeasible P y' α' β₁' β₂' →
          firstStageCost P x y + momentDualObjective P (μ x y) α β₁ β₂ ≤
            firstStageCost P x' y' + momentDualObjective P (μ x' y') α' β₁' β₂' :=
  monolithic_reformulation (isWellPosedProgram_heavenn ε_pct)
    (fun x _ ↦ unboundedLocMoment heavennBarMu heavennLamL x)
    (fun _ _ hf ↦ heavenn_ambiguitySet_nonempty ε_pct hf) x y

/-- Linearized KKT worst-case epigraph cut condition over `demandSupport P`, stating that
`sSup { kktSubproblemVal ... } - ∑_{t, j} (β₁ j t - β₂ j t) * ξ j t ≤ α` for every
`ξ ∈ demandSupport P`. -/
def IsKKTDualCutFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) : Prop :=
  ∀ ξ ∈ demandSupport P,
    sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
      IsKKTLinearFeasible P y ξ (validKKTBigM P)
        h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
      val = kktSubproblemVal P ξ h z v} -
      ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤ α

lemma isKKTDualCutFeasible_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    IsKKTDualCutFeasible P y α β₁ β₂ =
      (∀ ξ ∈ demandSupport P,
        sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
          IsKKTLinearFeasible P y ξ (validKKTBigM P)
            h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
          val = kktSubproblemVal P ξ h z v} -
          ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤ α) := by rfl

@[simp, grind =]
lemma isKKTDualCutFeasible_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} :
    IsKKTDualCutFeasible P y α β₁ β₂ ↔
      ∀ ξ ∈ demandSupport P,
        sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
          IsKKTLinearFeasible P y ξ (validKKTBigM P)
            h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
          val = kktSubproblemVal P ξ h z v} -
          ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤ α := .rfl

/-- Unconditional Continuous-Support Reformulation on HEAVENN: exact equivalence between
`IsRobustOptimal` on the Northern Netherlands dataset and the McCormick + Big-M KKT continuous
reformulation with zero unverified hypotheses. -/
theorem heavenn_continuous_reformulation (ε_pct : ℝ)
    (x y : HeavennSupply → Fin heavennPeriods → ℝ) :
    let P := heavennProgram ε_pct
    IsRobustOptimal P (fun x _ ↦ unboundedLocMoment heavennBarMu heavennLamL x) x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ Φ₁ Φ₂ : HeavennSupply → HeavennDemand → Fin heavennPeriods → ℝ,
        IsFirstStageFeasible P x y ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
        IsKKTDualCutFeasible P y α β₁ β₂ ∧
        ∀ x' y' α' β₁' β₂' Φ₁' Φ₂',
          IsFirstStageFeasible P x' y' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x' β₁' β₂' Φ₁' Φ₂' →
          IsKKTDualCutFeasible P y' α' β₁' β₂' →
          locationReformulationObj P heavennBarMu heavennLamL x y α β₁ β₂ Φ₁ Φ₂ ≤
            locationReformulationObj P heavennBarMu heavennLamL x' y' α' β₁' β₂' Φ₁' Φ₂' :=
  continuous_reformulation (isWellPosedProgram_heavenn ε_pct) heavennBarMu heavennLamL
    (fun _ _ hf ↦ heavenn_ambiguitySet_nonempty ε_pct hf) x y

/-- Discrete-Support Single-Stage MILP Reformulation on HEAVENN over `heavennDiscreteScenarios`
for `0.25 ≤ ε_pct` (including `ε_pct = 0.25`), discharging well-posedness, support containment,
and discrete ambiguity nonemptiness internally. -/
theorem heavenn_discrete_reformulation {ε_pct : ℝ} (hε : 0.25 ≤ ε_pct)
    (x y : HeavennSupply → Fin heavennPeriods → ℝ) :
    let P := heavennProgram ε_pct
    let K := heavennScenarioSet
    let ξ := heavennDiscreteScenarios
    IsDiscreteRobustOptimal P K ξ
        (fun x _ ↦ unboundedLocMoment heavennBarMu heavennLamL x) x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ Φ₁ Φ₂ : HeavennSupply → HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ h : HeavennScenarioIdx → HeavennSupply → Fin heavennPeriods → ℝ,
      ∃ z : HeavennScenarioIdx →
        NetworkNode HeavennSupply HeavennPort HeavennDemand →
        NetworkNode HeavennSupply HeavennPort HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ v : HeavennScenarioIdx → HeavennPort → Fin heavennPeriods → ℝ,
        IsFirstStageFeasible P x y ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validDiscreteBetaBound P K ξ) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validDiscreteBetaBound P K ξ) ∧
        IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
          x β₁ β₂ Φ₁ Φ₂ ∧
        IsDiscreteRecourseFeasible P K ξ y α β₁ β₂ h z v ∧
        ∀ x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v',
          IsFirstStageFeasible P x' y' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validDiscreteBetaBound P K ξ) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validDiscreteBetaBound P K ξ) →
          IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
            x' β₁' β₂' Φ₁' Φ₂' →
          IsDiscreteRecourseFeasible P K ξ y' α' β₁' β₂' h' z' v' →
          locationReformulationObj P heavennBarMu heavennLamL x y α β₁ β₂ Φ₁ Φ₂ ≤
            locationReformulationObj P heavennBarMu heavennLamL x' y' α' β₁' β₂' Φ₁' Φ₂' :=
  discrete_reformulation (isWellPosedProgram_heavenn ε_pct)
    heavennScenarioSet heavennDiscreteScenarios
    (heavennDiscreteScenarios_mem_demandSupport ε_pct) heavennBarMu heavennLamL
    (fun _ _ hf ↦ heavenn_discrete_ambiguity_nonempty hε hf) x y

/-- Unconditional Bounded Location-Based Moment Reformulation on HEAVENN under the 20% demand
uplift cap `heavennBarB`. -/
theorem heavenn_bounded_moment_reformulation (ε_pct : ℝ)
    (x y : HeavennSupply → Fin heavennPeriods → ℝ) :
    let P := heavennProgram ε_pct
    let M := validBoundedMomentBigM heavennLamL heavennBarB
      (validBetaBoundFn P) (validBetaBoundFn P)
    IsRobustOptimal P (fun x _ ↦ boundedLocMoment heavennBarMu heavennLamL heavennBarB x) x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ Φ₁ Φ₂ : HeavennSupply → HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ Υ₁ Υ₂ a : HeavennDemand → Fin heavennPeriods → ℝ,
        IsFirstStageFeasible P x y ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
        IsBoundedMinFeasible heavennLamL heavennBarB M x β₁ β₂ Φ₁ Φ₂ Υ₁ Υ₂ a ∧
        IsKKTDualCutFeasible P y α β₁ β₂ ∧
        ∀ x' y' α' β₁' β₂' Φ₁' Φ₂' Υ₁' Υ₂' a',
          IsFirstStageFeasible P x' y' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x' β₁' β₂' Φ₁' Φ₂' →
          IsBoundedMinFeasible heavennLamL heavennBarB M x' β₁' β₂' Φ₁' Φ₂' Υ₁' Υ₂' a' →
          IsKKTDualCutFeasible P y' α' β₁' β₂' →
          boundedReformulationObj P heavennBarMu x y α β₁ β₂ Υ₁ Υ₂ ≤
            boundedReformulationObj P heavennBarMu x' y' α' β₁' β₂' Υ₁' Υ₂' :=
  bounded_moment_reformulation (isWellPosedProgram_heavenn ε_pct)
    heavennBarMu heavennLamL heavennBarB heavennBarMu_nonneg heavenn_lamL_nonneg
    heavennBarB_nonneg (fun _ _ hf ↦ heavenn_bounded_ambiguitySet_nonempty ε_pct hf) x y

/-- Unconditional Capacity-Based Moment Reformulation on HEAVENN (`heavennCapProgram` with
three-tier `[0, 200], [200, 400], [400, 10_000_000]` MW regimes and `0%`, `15%`, `30%`
spillovers). -/
theorem heavenn_capacity_based_reformulation (ε_pct : ℝ)
    (x y : HeavennSupply → Fin heavennPeriods → ℝ)
    (e : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ) :
    let P := heavennCapProgram ε_pct
    IsCapRobustOptimal P heavennCapLow heavennCapHigh heavennCapBigM
        (unboundedCapMoment heavennBarMu heavennLamC) x y e ↔
      ∃ α : ℝ, ∃ β₁ β₂ : HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ ζ₁ ζ₂ : HeavennSupply → HeavennDemand → Fin heavennPeriods → HeavennCapRange → ℝ,
        IsCapFirstStageFeasible P heavennCapLow heavennCapHigh heavennCapBigM x y e ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e β₁ β₂ ζ₁ ζ₂ ∧
        IsKKTDualCutFeasible P y α β₁ β₂ ∧
        ∀ x' y' e' α' β₁' β₂' ζ₁' ζ₂',
          IsCapFirstStageFeasible P heavennCapLow heavennCapHigh heavennCapBigM x' y' e' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e' β₁' β₂' ζ₁' ζ₂' →
          IsKKTDualCutFeasible P y' α' β₁' β₂' →
          capReformulationObj P heavennBarMu heavennLamC x y α β₁ β₂ ζ₁ ζ₂ ≤
            capReformulationObj P heavennBarMu heavennLamC x' y' α' β₁' β₂' ζ₁' ζ₂' :=
  capacity_based_reformulation (isWellPosedProgram_heavennCap ε_pct)
    heavennCapLow heavennCapHigh heavennCapBigM heavennBarMu heavennLamC
    (fun _ _ _ hf ↦ heavennCap_ambiguitySet_nonempty ε_pct hf) x y e

/-- Unconditional Bounded Capacity-Based Reformulation on `heavennProgram ε_pct` with three-tier
spillovers `heavennLamC` (`0%`, `15%`, `30%`) capped at `heavennCapBarB = 0.25`. -/
theorem heavenn_bounded_capacity_based_reformulation (ε_pct : ℝ)
    (x y : HeavennSupply → Fin heavennPeriods → ℝ)
    (e : HeavennSupply → Fin heavennPeriods → HeavennCapRange → ℝ) :
    let P := heavennProgram ε_pct
    let M := validBoundedCapBigM heavennLamC heavennCapBarB
      (validBetaBoundFn P) (validBetaBoundFn P)
    IsCapRobustOptimal P heavennCapLow heavennCapHigh heavennCapBigM
        (boundedCapMoment heavennBarMu heavennLamC heavennCapBarB) x y e ↔
      ∃ α : ℝ, ∃ β₁ β₂ : HeavennDemand → Fin heavennPeriods → ℝ,
      ∃ ζ₁ ζ₂ : HeavennSupply → HeavennDemand → Fin heavennPeriods → HeavennCapRange → ℝ,
      ∃ Υ₁ Υ₂ a : HeavennDemand → Fin heavennPeriods → ℝ,
        IsCapFirstStageFeasible P heavennCapLow heavennCapHigh heavennCapBigM x y e ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e β₁ β₂ ζ₁ ζ₂ ∧
        IsBoundedCapMinFeasible heavennLamC heavennCapBarB M e β₁ β₂ ζ₁ ζ₂ Υ₁ Υ₂ a ∧
        IsKKTDualCutFeasible P y α β₁ β₂ ∧
        ∀ x' y' e' α' β₁' β₂' ζ₁' ζ₂' Υ₁' Υ₂' a',
          IsCapFirstStageFeasible P heavennCapLow heavennCapHigh heavennCapBigM x' y' e' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e' β₁' β₂' ζ₁' ζ₂' →
          IsBoundedCapMinFeasible heavennLamC heavennCapBarB M e' β₁' β₂' ζ₁' ζ₂' Υ₁' Υ₂' a' →
          IsKKTDualCutFeasible P y' α' β₁' β₂' →
          boundedReformulationObj P heavennBarMu x y α β₁ β₂ Υ₁ Υ₂ ≤
            boundedReformulationObj P heavennBarMu x' y' α' β₁' β₂' Υ₁' Υ₂' :=
  bounded_capacity_based_reformulation (isWellPosedProgram_heavenn ε_pct)
    heavennCapLow heavennCapHigh heavennCapBigM heavennBarMu heavennLamC heavennCapBarB
    heavennBarMu_nonneg heavenn_lamC_nonneg (fun _ _ ↦ by norm_num [heavennCapBarB])
    (fun _ _ _ hf ↦ heavenn_boundedCap_ambiguitySet_nonempty ε_pct hf) x y e

/-! ### 4. HEAVENN Algorithmic Warm-Start, C&CG Bounds, and Deterministic Comparison -/

/-- Exact cardinality `13 × 5 = 65` of the predetermined single-spike warm-start scenario set on
`heavennProgram ε_pct`. -/
theorem heavenn_card_singleSpikeScenarios (ε_pct : ℝ) :
    ((Finset.univ : Finset (HeavennDemand × Fin heavennPeriods)).image
      (fun p ↦ singleSpikeScenario (heavennProgram ε_pct) p.1 p.2)).card = 65 := by
  rw [card_image_singleSpikeScenario (heavenn_demandLow_lt_demandHigh ε_pct)]
  rfl

/-- Unconditional C&CG master lower-bound validity on `heavennProgram ε_pct` over any scenario
subset `S' ⊆ demandSupport (heavennProgram ε_pct)`. -/
theorem heavenn_ccgMaster_le_robustObjective {Idx : Type*} (ε_pct : ℝ)
    (S' : Finset Idx) (ξ_S : Idx → HeavennDemand → Fin heavennPeriods → ℝ)
    (hS'_supp : ∀ k ∈ S', ξ_S k ∈ demandSupport (heavennProgram ε_pct))
    {z_MP : ℝ}
    (hz : ∀ x y α β₁ β₂ Φ₁ Φ₂ h z v,
      IsCCGMasterFeasible (heavennProgram ε_pct) S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v →
      z_MP ≤ locationReformulationObj (heavennProgram ε_pct) heavennBarMu heavennLamL
        x y α β₁ β₂ Φ₁ Φ₂)
    {x' y' : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas' : IsFirstStageFeasible (heavennProgram ε_pct) x' y') :
    z_MP ≤ robustObjective (heavennProgram ε_pct)
      (fun x _ ↦ unboundedLocMoment heavennBarMu heavennLamL x) x' y' :=
  ccgMaster_le_robustObjective (isWellPosedProgram_heavenn ε_pct) S' ξ_S hS'_supp
    heavennBarMu heavennLamL hz hfeas' (heavenn_ambiguitySet_nonempty ε_pct hfeas')

/-- Unconditional C&CG candidate upper-bound validity on `heavennProgram ε_pct`. -/
theorem heavenn_robustObjective_le_ccgCandidateUB (ε_pct : ℝ)
    {βbar₁ βbar₂ : HeavennDemand → Fin heavennPeriods → ℝ}
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y)
    {β₁ β₂ : HeavennDemand → Fin heavennPeriods → ℝ}
    (hβ₁ : ∀ j t, 0 ≤ β₁ j t) (hβ₂ : ∀ j t, 0 ≤ β₂ j t)
    {Φ₁ Φ₂ : HeavennSupply → HeavennDemand → Fin heavennPeriods → ℝ}
    (hmc : IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂) :
    robustObjective (heavennProgram ε_pct)
        (fun x _ ↦ unboundedLocMoment heavennBarMu heavennLamL x) x y ≤
      ccgCandidateUB (heavennProgram ε_pct) heavennBarMu heavennLamL x y β₁ β₂ Φ₁ Φ₂ :=
  robustObjective_le_ccgCandidateUB (isWellPosedProgram_heavenn ε_pct)
    heavennBarMu heavennLamL hfeas hβ₁ hβ₂ hmc (heavenn_ambiguitySet_nonempty ε_pct hfeas)

/-- Unconditional existence of a global minimum for the decision-dependent deterministic (`DET+DDU`)
formulation on `heavennProgram ε_pct`. -/
theorem heavenn_exists_isLeast_deterministicObj (ε_pct : ℝ) :
    let P := heavennProgram ε_pct
    ∃ (x y : HeavennSupply → Fin heavennPeriods → ℝ)
      (h : HeavennSupply → Fin heavennPeriods → ℝ)
      (z : NetworkNode HeavennSupply HeavennPort HeavennDemand →
        NetworkNode HeavennSupply HeavennPort HeavennDemand → Fin heavennPeriods → ℝ)
      (v : HeavennPort → Fin heavennPeriods → ℝ),
      IsDeterministicFeasible P heavennBarMu heavennLamL x y h z v ∧
      deterministicObj P heavennBarMu heavennLamL x y h z v =
        firstStageCost P x y +
          recourseValue P y (unboundedLocMoment heavennBarMu heavennLamL x) ∧
      ∀ x' y' h' z' v', IsDeterministicFeasible P heavennBarMu heavennLamL x' y' h' z' v' →
        deterministicObj P heavennBarMu heavennLamL x y h z v ≤
          deterministicObj P heavennBarMu heavennLamL x' y' h' z' v' :=
  exists_isLeast_deterministicObj (heavennProgram ε_pct) heavennBarMu heavennLamL
    heavennBarMu_nonneg heavenn_lamL_nonneg

/-- Unconditional `DET+DDU ≤ DRO+DDU` objective comparison on `heavennProgram ε_pct` for every
first-stage feasible expansion plan `(x, y)`. -/
theorem heavenn_deterministic_le_robustObjective (ε_pct : ℝ)
    {x y : HeavennSupply → Fin heavennPeriods → ℝ}
    (hfeas : IsFirstStageFeasible (heavennProgram ε_pct) x y) :
    let P := heavennProgram ε_pct
    firstStageCost P x y + recourseValue P y (unboundedLocMoment heavennBarMu heavennLamL x) ≤
      robustObjective P (fun x _ ↦ unboundedLocMoment heavennBarMu heavennLamL x) x y :=
  deterministic_le_robustObjective (isWellPosedProgram_heavenn ε_pct)
    heavennBarMu heavennLamL hfeas (heavenn_unboundedLocMoment_mem_demandSupport ε_pct hfeas)

end Papers.arxiv_2501_03744
