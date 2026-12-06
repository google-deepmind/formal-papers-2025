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

public import Papers.arxiv_2508_05877.DLShaped

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Witness for Remark 3: DL-Shaped Validity Without Global Superadditivity for Specific Fleet Sets

This module constructs a 6-customer Detour-to-Depot (DTD) VRPSD instance satisfying all standing
model assumptions of Legault et al. (`arXiv:2508.05877` (v2)) on which global superadditivity
(`Papers.arxiv_2508_05877.IsSuperadditive`) fails, yet the DL-shaped master reformulation
(`Papers.arxiv_2508_05877.IsValidDLReformulation`) remains valid for specific fleet-size sets
`M ⊂ {1, ..., n}`:
- the fixed-fleet domain `M = {2}` (attaining `minVehicles = 2`), and
- the gapped fleet domain `M = {2, 6}` (satisfying `max M = 6 ≥ minVehicles + 1 = 3`).

This complements the single-customer-per-route case `M = {n}` discussed in Remark 3 by showing
that validity of MP without global superadditivity can also
occur on proper fleet-size sets below `n` and on gapped sets containing `minVehicles`.

## Mathematical construction

- **Graph & metric**: 6 customers `Fin 6` and depot `none` on the real line at distinct coordinates
  `0, 1 / 100, 10, 2 / 100, 11, 100, 101`, with strictly positive Euclidean distances
  `|pos u - pos v|` for `u ≠ v` and failure penalty `bF = 0`.
- **Vehicle & load factor**: capacity `Q = 4`, load factor `f = 9 / 4` (`f * Q = 9`).
- **Independent demands**: product probability space `(Fin 6 → ℕ, Measure.pi ...)` of independent
  `Bern(1 / 4)` coordinates, with `ξ_i(ω) = 2` (`μ_i = 2`) for `i ∈ {0, 1, 2, 3}` and
  `ξ_i(ω) = 4 + 4 * ω_i` (`ξ_i ∈ {4, 8}` with probabilities `3 / 4, 1 / 4`, mean `μ_i = 5`) for
  `i ∈ {4, 5}`.
- **Failure of global superadditivity**: `[0, 1, 2, 3]` is feasible (`2 + 2 + 2 + 2 = 8 ≤ 9`), with
  `remNecessityRecourse [0, 1, 2, 3] = 1 / 25 < 0 + 20 =`
  `remNecessityRecourse [0] + remNecessityRecourse [1, 2, 3]`.
- **Validity of MP on `M = {2}` and `M = {2, 6}`**: customers `4` and `5` cannot share a feasible
  route (`5 + 5 = 10 > 9`), so in any 2-route partition each route contains one customer in `{4, 5}`
  and at most two customers in `{0, 1, 2, 3}` (`5 + 2 + 2 + 2 = 11 > 9`), while in any 6-route
  partition every route is a singleton. Every such route satisfies contiguous subpath
  superadditivity, whence `Papers.arxiv_2508_05877.dlMaster_valid_of_partition_superadditive`
  yields `Papers.arxiv_2508_05877.IsValidDLReformulation`.

## Main declarations

- **Instance data**: `Papers.arxiv_2508_05877.remNecessityPos`,
  `Papers.arxiv_2508_05877.remNecessityCost`, `Papers.arxiv_2508_05877.remNecessityProb`,
  `Papers.arxiv_2508_05877.remNecessityLaw`, `Papers.arxiv_2508_05877.remNecessityMeasure`,
  `Papers.arxiv_2508_05877.remNecessityDemand`, `Papers.arxiv_2508_05877.remNecessityMean`,
  `Papers.arxiv_2508_05877.remNecessityRecourse`.
- **Standing assumptions**: `Papers.arxiv_2508_05877.remNecessityCost_pos_of_ne`,
  `Papers.arxiv_2508_05877.remNecessityDemand_indep`,
  `Papers.arxiv_2508_05877.remNecessityDemand_nonneg`,
  `Papers.arxiv_2508_05877.remNecessityDemand_integrable`,
  `Papers.arxiv_2508_05877.remNecessityDemand_mean_eq`,
  `Papers.arxiv_2508_05877.remNecessity_minVehicles_eq_two`.
- **Remark 3 witness theorems**: `Papers.arxiv_2508_05877.remNecessity_dtd_not_superadditive`,
  `Papers.arxiv_2508_05877.remNecessity_valid_M_singleton_2`,
  `Papers.arxiv_2508_05877.remNecessity_valid_M_gapped_2_6`.

## Source correspondence

- `main_v2.tex`, Section 3.2 (Remark 3, lines 400--402): positive witness illustrating that for
  specific fleet-size sets `M ⊂ {1, ..., n}`, `IsValidDLReformulation` can hold even when
  `IsSuperadditive` fails.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

/-! ### 1. Instance coordinates, metric, and independent demand model -/

section InstanceData

/-- 1D Euclidean coordinates on `Option (Fin 6)`: depot at `0` and customers `0..5` at distinct
positive positions `1 / 100, 10, 2 / 100, 11, 100, 101`. -/
noncomputable def remNecessityPos : Option (Fin 6) → ℝ
  | none => 0
  | some 0 => 1 / 100
  | some 1 => 10
  | some 2 => 2 / 100
  | some 3 => 11
  | some 4 => 100
  | some 5 => 101

/-- 1D Euclidean metric cost structure on `Fin 6` for the Remark 3 necessity witness. -/
noncomputable def remNecessityCost : MetricCost (Fin 6) where
  cost := Sym2.lift ⟨fun u v ↦ |remNecessityPos u - remNecessityPos v|, fun u v ↦ abs_sub_comm _ _⟩
  nonneg e := by induction e using Sym2.ind with | _ u v => exact abs_nonneg _
  diag_zero u := by change |remNecessityPos u - remNecessityPos u| = 0; simp
  triangle u v w := by
    change |remNecessityPos u - remNecessityPos w| ≤
      |remNecessityPos u - remNecessityPos v| + |remNecessityPos v - remNecessityPos w|
    exact abs_sub_le (remNecessityPos u) (remNecessityPos v) (remNecessityPos w)

@[simp]
private lemma remNecessityCost_apply (u v : Option (Fin 6)) :
    remNecessityCost.cost s(u, v) = |remNecessityPos u - remNecessityPos v| := rfl

/-- Every distinct pair of nodes in `Option (Fin 6)` has strictly positive travel distance under
`remNecessityCost`. -/
theorem remNecessityCost_pos_of_ne {u v : Option (Fin 6)} (huv : u ≠ v) :
    0 < remNecessityCost.cost s(u, v) := by
  rw [remNecessityCost_apply, abs_pos, sub_ne_zero]
  intro heq
  apply huv
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some j => exfalso; fin_cases j <;> norm_num [remNecessityPos] at heq
  | some i =>
    cases v with
    | none => exfalso; fin_cases i <;> norm_num [remNecessityPos] at heq
    | some j =>
      fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; norm_num [remNecessityPos] at heq)

/-- Bernoulli parameter `1 / 4` for the high-demand customers `{4, 5}`. -/
noncomputable def remNecessityProb : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- Coordinate Bernoulli laws `Bern(1 / 4)` on `Fin 6`. -/
noncomputable def remNecessityLaw : Fin 6 → Measure ℕ :=
  fun _ ↦ bernoulliMeasure (1 : ℕ) 0 remNecessityProb

private instance instIsProbabilityMeasureRemNecessityLaw (i : Fin 6) :
    IsProbabilityMeasure (remNecessityLaw i) := by
  rw [remNecessityLaw]; infer_instance

/-- Product probability measure on `Fin 6 → ℕ` driving `remNecessityDemand`. -/
noncomputable def remNecessityMeasure : Measure (Fin 6 → ℕ) :=
  Measure.pi remNecessityLaw

private instance instIsProbabilityMeasureRemNecessityMeasure :
    IsProbabilityMeasure remNecessityMeasure := by
  rw [remNecessityMeasure]; infer_instance

/-- Stochastic demand variables on `Fin 6`: deterministic `2` on `{0, 1, 2, 3}`, and `4 + 4 * ω i`
(taking values `4` with probability `3 / 4` and `8` with probability `1 / 4`) on `{4, 5}`. -/
def remNecessityDemand (i : Fin 6) (ω : Fin 6 → ℕ) : ℝ :=
  if i.1 < 4 then 2 else 4 + 4 * (ω i : ℝ)

/-- Expected customer demands `μ = ![2, 2, 2, 2, 5, 5]` on `Fin 6`. -/
def remNecessityMean (i : Fin 6) : ℝ :=
  if i.1 < 4 then 2 else 5

/-- The customer demand random variables `remNecessityDemand` are mutually independent under
`remNecessityMeasure`. -/
theorem remNecessityDemand_indep : iIndepFun remNecessityDemand remNecessityMeasure := by
  have hcoord : iIndepFun (fun i (ω : Fin 6 → ℕ) ↦ ω i) remNecessityMeasure := by
    rw [remNecessityMeasure]
    exact iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  exact hcoord.comp (fun i (n : ℕ) ↦ if i.1 < 4 then (2 : ℝ) else 4 + 4 * (n : ℝ))
    fun _ ↦ .of_discrete

/-- Customer demands `remNecessityDemand` are pointwise non-negative. -/
theorem remNecessityDemand_nonneg (i : Fin 6) (ω : Fin 6 → ℕ) : 0 ≤ remNecessityDemand i ω := by
  rw [remNecessityDemand]
  split_ifs <;> positivity

private lemma remNecessity_coord_hasLaw (i : Fin 6) :
    HasLaw (fun ω : Fin 6 → ℕ ↦ ω i) (remNecessityLaw i) remNecessityMeasure := by
  rw [remNecessityMeasure]
  exact (measurePreserving_eval remNecessityLaw i).hasLaw

private lemma remNecessityLaw_prob_zero (i : Fin 6) : (remNecessityLaw i).real {0} = 3 / 4 := by
  rw [remNecessityLaw,
    bernoulliMeasure_real_apply_of_notMem_of_mem remNecessityProb .of_discrete (by simp) rfl]
  norm_num [remNecessityProb]

private lemma remNecessityLaw_prob_one (i : Fin 6) : (remNecessityLaw i).real {1} = 1 / 4 := by
  rw [remNecessityLaw,
    bernoulliMeasure_real_apply_of_mem_of_notMem remNecessityProb .of_discrete rfl (by simp)]
  norm_num [remNecessityProb]

private lemma remNecessityLaw_null_gt_one (i : Fin 6) :
    remNecessityLaw i {n : ℕ | 1 < n} = 0 := by
  rw [remNecessityLaw]
  refine bernoulliMeasure_apply_of_notMem_of_notMem remNecessityProb .of_discrete ?_ ?_ <;> simp

private lemma integrable_natCast_remNecessityLaw (i : Fin 6) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (remNecessityLaw i) := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 ?_
  rw [ae_iff]
  refine measure_mono_null (fun n hn ↦ ?_) (remNecessityLaw_null_gt_one i)
  change ¬ ‖(n : ℝ)‖ ≤ 1 at hn
  rw [Real.norm_natCast] at hn
  change 1 < n
  exact_mod_cast not_le.mp hn

private lemma integrable_coord_remNecessityMeasure (i : Fin 6) :
    Integrable (fun ω : Fin 6 → ℕ ↦ (ω i : ℝ)) remNecessityMeasure :=
  (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (remNecessity_coord_hasLaw i).aemeasurable).mp
    (by
      rw [(remNecessity_coord_hasLaw i).map_eq]
      exact integrable_natCast_remNecessityLaw i)

/-- Each customer demand `remNecessityDemand i` is integrable under `remNecessityMeasure`. -/
theorem remNecessityDemand_integrable (i : Fin 6) :
    Integrable (remNecessityDemand i) remNecessityMeasure := by
  rw [show remNecessityDemand i = fun ω : Fin 6 → ℕ ↦
      if i.1 < 4 then (2 : ℝ) else 4 + 4 * (ω i : ℝ) from rfl]
  split_ifs
  · exact integrable_const 2
  · exact (integrable_const 4).add ((integrable_coord_remNecessityMeasure i).const_mul 4)

/-- The expectation of `remNecessityDemand i` under `remNecessityMeasure` equals
`remNecessityMean i`. -/
theorem remNecessityDemand_mean_eq (i : Fin 6) :
    ∫ ω, remNecessityDemand i ω ∂remNecessityMeasure = remNecessityMean i := by
  rw [show remNecessityDemand i = fun ω : Fin 6 → ℕ ↦
      if i.1 < 4 then (2 : ℝ) else 4 + 4 * (ω i : ℝ) from rfl, remNecessityMean]
  split_ifs
  · simp [probReal_univ]
  · rw [integral_add (integrable_const 4) ((integrable_coord_remNecessityMeasure i).const_mul 4),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hmap :
        ∫ ω, (ω i : ℝ) ∂remNecessityMeasure = ∫ n : ℕ, (n : ℝ) ∂remNecessityLaw i := by
      rw [← (remNecessity_coord_hasLaw i).map_eq,
        integral_map (remNecessity_coord_hasLaw i).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
    rw [hmap, integral_countable (integrable_natCast_remNecessityLaw i)]
    have hsupp : ∀ n : ℕ, n ∉ Finset.range 2 → (remNecessityLaw i).real {n} • (n : ℝ) = 0 := by
      intro n hn
      have hn2 : 2 ≤ n := by have := Finset.mem_range.not.mp hn; omega
      rw [remNecessityLaw, bernoulliMeasure_real_apply_of_notMem_of_notMem remNecessityProb
        .of_discrete (by simp [show 1 ≠ n by omega]) (by simp [show 0 ≠ n by omega]),
        zero_smul]
    rw [tsum_eq_sum hsupp, Finset.sum_range_succ, Finset.sum_range_one, remNecessityLaw_prob_zero,
      remNecessityLaw_prob_one]
    norm_num

end InstanceData

/-! ### 2. Coordinate probability evaluation of `dtdOrientedRecourse` -/

section ProbabilityEval

/-- Unoriented DTD recourse functional on the 6-customer Remark 3 witness (`bF = 0`, `Q = 4`). -/
noncomputable abbrev remNecessityRecourse : List (Fin 6) → ℝ :=
  dtdRecourse remNecessityCost 0 4 remNecessityMeasure remNecessityDemand

private lemma remNecessity_failureCost_eq (i : Fin 6) :
    failureCost remNecessityCost 0 i = 2 * remNecessityPos (some i) := by
  rw [failureCost_def, remNecessityCost_apply]
  fin_cases i <;> norm_num [remNecessityPos]

private lemma remNecessityMeasure_null_gt_one (x : Fin 6) :
    remNecessityMeasure {ω : Fin 6 → ℕ | 1 < ω x} = 0 := by
  have hpre :
      {ω : Fin 6 → ℕ | 1 < ω x} = (fun ω : Fin 6 → ℕ ↦ ω x) ⁻¹' {n : ℕ | 1 < n} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply _) .of_discrete,
    (remNecessity_coord_hasLaw x).map_eq]
  exact remNecessityLaw_null_gt_one x

private lemma remNecessityMeasure_real_eq_nat (x : Fin 6) (k : ℕ) :
    remNecessityMeasure.real {ω : Fin 6 → ℕ | ω x = k} = (remNecessityLaw x).real {k} := by
  simpa using
    (remNecessity_coord_hasLaw x).measureReal_eq (p := fun n : ℕ ↦ n = k) .of_discrete

private lemma remNecessity_prob_eval_coord (x : Fin 6) {A : Set (Fin 6 → ℕ)} (p0 p1 : Prop)
    [Decidable p0] [Decidable p1]
    (h0 : ∀ ω, ω x = 0 → (ω ∈ A ↔ p0)) (h1 : ∀ ω, ω x = 1 → (ω ∈ A ↔ p1)) :
    remNecessityMeasure.real A =
      (if p0 then (3 / 4 : ℝ) else 0) + (if p1 then (1 / 4 : ℝ) else 0) := by
  let S0 : Set (Fin 6 → ℕ) := if p0 then {ω | ω x = 0} else ∅
  let S1 : Set (Fin 6 → ℕ) := if p1 then {ω | ω x = 1} else ∅
  let E : Set (Fin 6 → ℕ) := {ω | 1 < ω x}
  have hae : A =ᵐ[remNecessityMeasure] S0 ∪ S1 := by
    have hmem : Eᶜ ∈ ae remNecessityMeasure := by
      rw [mem_ae_iff, compl_compl]; exact remNecessityMeasure_null_gt_one x
    filter_upwards [hmem] with ω hω
    have hle : ω x ≤ 1 := Nat.le_of_not_gt hω
    have h01 : ω x = 0 ∨ ω x = 1 := by omega
    rcases h01 with hz | ho
    · rw [h0 ω hz]; dsimp only [S0, S1]
      by_cases hp0 : p0 <;> by_cases hp1 : p1 <;> simp [hp0, hp1, hz]
    · rw [h1 ω ho]; dsimp only [S0, S1]
      by_cases hp0 : p0 <;> by_cases hp1 : p1 <;> simp [hp0, hp1, ho]
  have hdisj : Disjoint S0 S1 := by
    rw [Set.disjoint_left]; intro ω hL hR
    dsimp only [S0, S1] at hL hR
    by_cases hp0 : p0 <;> by_cases hp1 : p1 <;> simp [hp0, hp1] at hL hR
    omega
  have hm1 : MeasurableSet S1 := by
    dsimp only [S1]; split_ifs
    · exact (measurable_pi_apply x) (measurableSet_singleton 1)
    · exact MeasurableSet.empty
  have hr0 : remNecessityMeasure.real S0 = if p0 then (3 / 4 : ℝ) else 0 := by
    dsimp only [S0]; split_ifs
    · rw [remNecessityMeasure_real_eq_nat x 0, remNecessityLaw_prob_zero]
    · simp
  have hr1 : remNecessityMeasure.real S1 = if p1 then (1 / 4 : ℝ) else 0 := by
    dsimp only [S1]; split_ifs
    · rw [remNecessityMeasure_real_eq_nat x 1, remNecessityLaw_prob_one]
    · simp
  rw [measureReal_congr hae, measureReal_union hdisj hm1, hr0, hr1]

private def remNecessityDemVal (i : Fin 6) (w : ℕ) : ℕ :=
  if i.1 < 4 then 2 else 4 + 4 * w

private lemma remNecessityDemand_eq_val (x i : Fin 6) {ω : Fin 6 → ℕ}
    (hother : i ≠ x → i.1 < 4) :
    remNecessityDemand i ω = (remNecessityDemVal i (if i = x then ω x else 0) : ℝ) := by
  by_cases hlt : i.1 < 4
  · simp [remNecessityDemand, remNecessityDemVal, hlt]
  · have hix : i = x := by by_contra hne; exact hlt (hother hne)
    subst hix
    simp [remNecessityDemand, remNecessityDemVal, hlt]

private lemma remNecessity_step_prob_eq (x : Fin 6) (p : List (Fin 6))
    (hp : ∀ y ∈ p, y ≠ x → y.1 < 4) (j : Fin p.length) (l : ℕ) :
    remNecessityMeasure.real (dtdFailureEvent 4 remNecessityDemand p j l) =
      (if (∑ k : Fin j.1, remNecessityDemVal (p[k.1]) 0) ≤ (l + 1) * 4 ∧
          (l + 1) * 4 < ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) 0
        then (3 / 4 : ℝ) else 0) +
      (if (∑ k : Fin j.1, remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0)) ≤
          (l + 1) * 4 ∧
          (l + 1) * 4 <
            ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0)
        then (1 / 4 : ℝ) else 0) := by
  have hmem_dem : ∀ (m : ℕ) (hm : m ≤ p.length) (k : Fin m) (ω : Fin 6 → ℕ),
      remNecessityDemand (p[k.1]) ω =
        (remNecessityDemVal (p[k.1]) (if p[k.1] = x then ω x else 0) : ℝ) :=
    fun m hm k ω ↦
      remNecessityDemand_eq_val x (p[k.1])
        (hp (p[k.1]) (List.getElem_mem (lt_of_lt_of_le k.isLt hm)))
  refine remNecessity_prob_eval_coord x
    ((∑ k : Fin j.1, remNecessityDemVal (p[k.1]) 0) ≤ (l + 1) * 4 ∧
      (l + 1) * 4 < ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) 0)
    ((∑ k : Fin j.1, remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0)) ≤
        (l + 1) * 4 ∧
      (l + 1) * 4 <
        ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0))
    (fun ω h0 ↦ ?_) (fun ω h1 ↦ ?_)
  · rw [mem_dtdFailureEvent_iff]
    have hs1 : (∑ k : Fin j.1, remNecessityDemand (p[k.1]) ω) =
        ((∑ k : Fin j.1, remNecessityDemVal (p[k.1]) 0 : ℕ) : ℝ) := by
      simp_rw [hmem_dem j.1 j.isLt.le _ ω, h0, ite_self, Nat.cast_sum]
    have hs2 : (∑ k : Fin (j.1 + 1), remNecessityDemand (p[k.1]) ω) =
        ((∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) 0 : ℕ) : ℝ) := by
      simp_rw [hmem_dem (j.1 + 1) j.isLt _ ω, h0, ite_self, Nat.cast_sum]
    rw [hs1, hs2, show (((l + 1 : ℕ) : ℝ) * 4) = (((l + 1) * 4 : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast Iff.rfl
  · rw [mem_dtdFailureEvent_iff]
    have hs1 : (∑ k : Fin j.1, remNecessityDemand (p[k.1]) ω) =
        ((∑ k : Fin j.1, remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0) : ℕ) : ℝ) :=
      by simp_rw [hmem_dem j.1 j.isLt.le _ ω, h1, Nat.cast_sum]
    have hs2 : (∑ k : Fin (j.1 + 1), remNecessityDemand (p[k.1]) ω) =
        ((∑ k : Fin (j.1 + 1),
          remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0) : ℕ) : ℝ) := by
      simp_rw [hmem_dem (j.1 + 1) j.isLt _ ω, h1, Nat.cast_sum]
    rw [hs1, hs2, show (((l + 1 : ℕ) : ℝ) * 4) = (((l + 1) * 4 : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast Iff.rfl

private lemma remNecessity_dtdOriented_eq_finSum (x : Fin 6) (p : List (Fin 6))
    (hp_len : p.length ≤ 4) (hp : ∀ y ∈ p, y ≠ x → y.1 < 4) :
    dtdOrientedRecourse remNecessityCost 0 4 remNecessityMeasure remNecessityDemand p =
      ∑ j : Fin p.length,
        (∑ l ∈ Finset.range 8,
          ((if (∑ k : Fin j.1, remNecessityDemVal (p[k.1]) 0) ≤ (l + 1) * 4 ∧
              (l + 1) * 4 < ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) 0
            then (3 / 4 : ℝ) else 0) +
          (if (∑ k : Fin j.1, remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0)) ≤
              (l + 1) * 4 ∧
              (l + 1) * 4 <
                ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0)
            then (1 / 4 : ℝ) else 0))) * failureCost remNecessityCost 0 (p[j]) := by
  rw [dtdOrientedRecourse_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  simp_rw [remNecessity_step_prob_eq x p hp j]
  refine tsum_eq_sum fun l hl ↦ ?_
  have hl8 : 8 ≤ l := by have := Finset.mem_range.not.mp hl; omega
  have hbound : ∀ w : Fin 6 → ℕ, (∀ i, w i ≤ 1) →
      ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (w (p[k.1])) ≤ 32 := fun w hw ↦ by
    calc ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (w (p[k.1]))
        ≤ ∑ _k : Fin (j.1 + 1), 8 := Finset.sum_le_sum fun k _ ↦ by
          dsimp only [remNecessityDemVal]
          split_ifs <;> [omega; (have := hw (p[k.1]); omega)]
      _ = (j.1 + 1) * 8 := by simp
      _ ≤ 32 := by have := j.isLt; omega
  have h0_le : ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) 0 ≤ 32 :=
    hbound (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)
  have h1_le :
      ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0) ≤ 32 :=
    hbound (fun y ↦ if y = x then 1 else 0) (fun y ↦ by split_ifs <;> omega)
  have hnot0 : ¬ (l + 1) * 4 < ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) 0 := by omega
  have hnot1 : ¬ (l + 1) * 4 <
      ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0) := by omega
  simp [hnot0, hnot1]

private def remNecessityPosNat (i : Fin 6) : ℕ :=
  match i with
  | 0 => 1
  | 1 => 1000
  | 2 => 2
  | 3 => 1100
  | 4 => 10000
  | 5 => 10100

private lemma failureCost_remNecessity_eq_posNat (i : Fin 6) :
    failureCost remNecessityCost 0 i = (2 * remNecessityPosNat i : ℝ) / 100 := by
  rw [remNecessity_failureCost_eq i]
  fin_cases i <;> norm_num [remNecessityPos, remNecessityPosNat]

private def remNecessityOrientedScaled (x : Fin 6) (p : List (Fin 6)) : ℕ :=
  ∑ j : Fin p.length,
    (∑ l ∈ Finset.range 8,
      ((if (∑ k : Fin j.1, remNecessityDemVal (p[k.1]) 0) ≤ (l + 1) * 4 ∧
          (l + 1) * 4 < ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) 0
        then 3 else 0) +
      (if (∑ k : Fin j.1, remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0)) ≤
          (l + 1) * 4 ∧
          (l + 1) * 4 <
            ∑ k : Fin (j.1 + 1), remNecessityDemVal (p[k.1]) (if p[k.1] = x then 1 else 0)
        then 1 else 0))) * (2 * remNecessityPosNat (p[j]))

private lemma remNecessityRecourse_eq_scaled (x : Fin 6) (p : List (Fin 6))
    (hp_len : p.length ≤ 4) (hp : ∀ y ∈ p, y ≠ x → y.1 < 4) :
    remNecessityRecourse p =
      ((min (remNecessityOrientedScaled x p) (remNecessityOrientedScaled x p.reverse) : ℕ) : ℝ) /
        400 := by
  have horient : ∀ q : List (Fin 6), q.length ≤ 4 → (∀ y ∈ q, y ≠ x → y.1 < 4) →
      dtdOrientedRecourse remNecessityCost 0 4 remNecessityMeasure remNecessityDemand q =
        (remNecessityOrientedScaled x q : ℝ) / 400 := fun q hql hq ↦ by
    rw [remNecessity_dtdOriented_eq_finSum x q hql hq, remNecessityOrientedScaled, Nat.cast_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [failureCost_remNecessity_eq_posNat (q[j]), Nat.cast_mul, Nat.cast_sum]
    have hinner : ∀ l ∈ Finset.range 8,
        ((if (∑ k : Fin j.1, remNecessityDemVal (q[k.1]) 0) ≤ (l + 1) * 4 ∧
            (l + 1) * 4 < ∑ k : Fin (j.1 + 1), remNecessityDemVal (q[k.1]) 0
          then (3 / 4 : ℝ) else 0) +
        (if (∑ k : Fin j.1, remNecessityDemVal (q[k.1]) (if q[k.1] = x then 1 else 0)) ≤
            (l + 1) * 4 ∧
            (l + 1) * 4 <
              ∑ k : Fin (j.1 + 1), remNecessityDemVal (q[k.1]) (if q[k.1] = x then 1 else 0)
          then (1 / 4 : ℝ) else 0)) =
        ((((if (∑ k : Fin j.1, remNecessityDemVal (q[k.1]) 0) ≤ (l + 1) * 4 ∧
            (l + 1) * 4 < ∑ k : Fin (j.1 + 1), remNecessityDemVal (q[k.1]) 0
          then 3 else 0) +
        (if (∑ k : Fin j.1, remNecessityDemVal (q[k.1]) (if q[k.1] = x then 1 else 0)) ≤
            (l + 1) * 4 ∧
            (l + 1) * 4 <
              ∑ k : Fin (j.1 + 1), remNecessityDemVal (q[k.1]) (if q[k.1] = x then 1 else 0)
          then 1 else 0) : ℕ) : ℝ) / 4) := fun l _ ↦ by
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div]
    push_cast; ring
  rw [remNecessityRecourse, dtdRecourse_def, horient p hp_len hp,
    horient p.reverse (by simpa using hp_len) (fun y hy ↦ hp y (List.mem_reverse.mp hy)),
    min_div_div_right (by norm_num : (0 : ℝ) ≤ 400), Nat.cast_min]

end ProbabilityEval

/-! ### 3. Remark 3 witness theorems -/

section RemarkWitnessTheorems

/-- The 6-customer DTD recourse instance violates `IsSuperadditive` on `[0]` and `[1, 2, 3]`
(`1 / 25 < 0 + 20`). -/
theorem remNecessity_dtd_not_superadditive :
    ¬ IsSuperadditive remNecessityMean (9 / 4) 4 remNecessityRecourse := by
  intro hsup
  have hp0 : IsFeasiblePath remNecessityMean (9 / 4) 4 [0] :=
    ⟨by simp, by decide,
      by rw [pathNodes_singleton, Finset.sum_singleton]; norm_num [remNecessityMean]⟩
  have hp123 : IsFeasiblePath remNecessityMean (9 / 4) 4 [1, 2, 3] := by
    refine ⟨by simp, by decide, ?_⟩
    have hnodes : pathNodes ([1, 2, 3] : List (Fin 6)) = {1, 2, 3} := by
      classical ext x; fin_cases x <;> simp
    rw [hnodes]; norm_num [remNecessityMean]
  have hp0123 : IsFeasiblePath remNecessityMean (9 / 4) 4 ([0] ++ [1, 2, 3]) := by
    change IsFeasiblePath remNecessityMean (9 / 4) 4 [0, 1, 2, 3]
    refine ⟨by simp, by decide, ?_⟩
    have hnodes : pathNodes ([0, 1, 2, 3] : List (Fin 6)) = {0, 1, 2, 3} := by
      classical ext x; fin_cases x <;> simp
    rw [hnodes]; norm_num [remNecessityMean]
  have hle := hsup [0] [1, 2, 3] hp0 hp123 hp0123
  have hq0 : remNecessityRecourse [0] = ((0 : ℕ) : ℝ) / 400 := by
    rw [remNecessityRecourse_eq_scaled 4 [0] (by simp) (by simp)]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) / 400) (by decide)
  have hq123 : remNecessityRecourse [1, 2, 3] = ((8000 : ℕ) : ℝ) / 400 := by
    rw [remNecessityRecourse_eq_scaled 4 [1, 2, 3] (by simp) (by decide)]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) / 400) (by decide)
  have hq0123 : remNecessityRecourse ([0] ++ [1, 2, 3]) = ((16 : ℕ) : ℝ) / 400 := by
    change remNecessityRecourse [0, 1, 2, 3] = _
    rw [remNecessityRecourse_eq_scaled 4 [0, 1, 2, 3] (by simp) (by decide)]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) / 400) (by decide)
  rw [hq0, hq123, hq0123] at hle
  norm_num at hle

/-- The minimum number of feasible vehicles covering all 6 customers is `minVehicles = 2`. -/
theorem remNecessity_minVehicles_eq_two :
    minVehicles remNecessityMean (9 / 4) 4 (Finset.univ : Finset (Fin 6)) = 2 := by
  have hn1 : pathNodes ([0, 1, 4] : List (Fin 6)) = {0, 1, 4} := by
    classical ext x; fin_cases x <;> simp
  have hn2 : pathNodes ([2, 3, 5] : List (Fin 6)) = {2, 3, 5} := by
    classical ext x; fin_cases x <;> simp
  have hp1 : IsFeasiblePath remNecessityMean (9 / 4) 4 [0, 1, 4] :=
    ⟨by simp, by decide, by rw [hn1]; norm_num [remNecessityMean]⟩
  have hp2 : IsFeasiblePath remNecessityMean (9 / 4) 4 [2, 3, 5] :=
    ⟨by simp, by decide, by rw [hn2]; norm_num [remNecessityMean]⟩
  have hdisj12 : Disjoint (pathNodes ([0, 1, 4] : List (Fin 6)))
      (pathNodes ([2, 3, 5] : List (Fin 6))) := by
    rw [hn1, hn2]; decide
  have hπ : IsPathPartition remNecessityMean (9 / 4) 4 Finset.univ 2 {[0, 1, 4], [2, 3, 5]} := by
    refine ⟨by simp, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, fun i ↦ by fin_cases i <;> simp⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hp1
      · exact (Finset.mem_singleton.mp hp') ▸ hp2
    · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj12
      · exact hdisj12.symm
      · exact absurd rfl hne
  have hle : minVehicles remNecessityMean (9 / 4) 4 Finset.univ ≤ 2 :=
    minVehicles_le_of_isPathPartition hπ
  have hge : 2 ≤ minVehicles remNecessityMean (9 / 4) 4 Finset.univ := by
    have hceil := ceil_div_le_minVehicles (S := (Finset.univ : Finset (Fin 6)))
      (μ := remNecessityMean) (f := 9 / 4) (Q := 4) (by norm_num) (fun i _ ↦ by
        fin_cases i <;> norm_num [remNecessityMean])
    have hsum : (∑ i : Fin 6, remNecessityMean i) = 18 := by
      rw [Fin.sum_univ_six]; norm_num [remNecessityMean]
    rw [hsum, show (18 : ℝ) / (9 / 4 * 4) = ((2 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast] at hceil
    exact hceil
  exact le_antisymm hle hge

private def remNecessityScaledRec (x : Fin 6) (p : List (Fin 6)) : ℕ :=
  min (remNecessityOrientedScaled x p) (remNecessityOrientedScaled x p.reverse)

private lemma remNecessityScaled_superadd_pair :
    ∀ (x a b : Fin 6), remNecessityScaledRec x [a] + remNecessityScaledRec x [b] ≤
      remNecessityScaledRec x [a, b] := by decide

private def smallNode (k : Fin 4) : Fin 6 := ⟨k.1, by omega⟩

private lemma exists_smallNode {x : Fin 6} (hx : x.1 < 4) :
    ∃ k : Fin 4, x = smallNode k :=
  ⟨⟨x.1, hx⟩, Fin.ext rfl⟩

private lemma remNecessityScaled_triple_4_pos0 :
    ∀ p : Fin 4 × Fin 4,
      remNecessityScaledRec 4 [4] + remNecessityScaledRec 4 [smallNode p.1, smallNode p.2] ≤
        remNecessityScaledRec 4 [4, smallNode p.1, smallNode p.2] ∧
      remNecessityScaledRec 4 [4, smallNode p.1] + remNecessityScaledRec 4 [smallNode p.2] ≤
        remNecessityScaledRec 4 [4, smallNode p.1, smallNode p.2] := by decide

private lemma remNecessityScaled_triple_4_pos1 :
    ∀ p : Fin 4 × Fin 4,
      remNecessityScaledRec 4 [smallNode p.1] + remNecessityScaledRec 4 [4, smallNode p.2] ≤
        remNecessityScaledRec 4 [smallNode p.1, 4, smallNode p.2] ∧
      remNecessityScaledRec 4 [smallNode p.1, 4] + remNecessityScaledRec 4 [smallNode p.2] ≤
        remNecessityScaledRec 4 [smallNode p.1, 4, smallNode p.2] := by decide

private lemma remNecessityScaled_triple_4_pos2 :
    ∀ p : Fin 4 × Fin 4,
      remNecessityScaledRec 4 [smallNode p.1] + remNecessityScaledRec 4 [smallNode p.2, 4] ≤
        remNecessityScaledRec 4 [smallNode p.1, smallNode p.2, 4] ∧
      remNecessityScaledRec 4 [smallNode p.1, smallNode p.2] + remNecessityScaledRec 4 [4] ≤
        remNecessityScaledRec 4 [smallNode p.1, smallNode p.2, 4] := by decide

private lemma remNecessityScaled_triple_5_pos0 :
    ∀ p : Fin 4 × Fin 4,
      remNecessityScaledRec 5 [5] + remNecessityScaledRec 5 [smallNode p.1, smallNode p.2] ≤
        remNecessityScaledRec 5 [5, smallNode p.1, smallNode p.2] ∧
      remNecessityScaledRec 5 [5, smallNode p.1] + remNecessityScaledRec 5 [smallNode p.2] ≤
        remNecessityScaledRec 5 [5, smallNode p.1, smallNode p.2] := by decide

private lemma remNecessityScaled_triple_5_pos1 :
    ∀ p : Fin 4 × Fin 4,
      remNecessityScaledRec 5 [smallNode p.1] + remNecessityScaledRec 5 [5, smallNode p.2] ≤
        remNecessityScaledRec 5 [smallNode p.1, 5, smallNode p.2] ∧
      remNecessityScaledRec 5 [smallNode p.1, 5] + remNecessityScaledRec 5 [smallNode p.2] ≤
        remNecessityScaledRec 5 [smallNode p.1, 5, smallNode p.2] := by decide

private lemma remNecessityScaled_triple_5_pos2 :
    ∀ p : Fin 4 × Fin 4,
      remNecessityScaledRec 5 [smallNode p.1] + remNecessityScaledRec 5 [smallNode p.2, 5] ≤
        remNecessityScaledRec 5 [smallNode p.1, smallNode p.2, 5] ∧
      remNecessityScaledRec 5 [smallNode p.1, smallNode p.2] + remNecessityScaledRec 5 [5] ≤
        remNecessityScaledRec 5 [smallNode p.1, smallNode p.2, 5] := by decide

private lemma remNecessityScaled_superadd_triple_big (big : Fin 6) (hbig : big = 4 ∨ big = 5)
    {a b c : Fin 6} (hnodup : ([a, b, c] : List (Fin 6)).Nodup)
    (hmem : big ∈ ([a, b, c] : List (Fin 6)))
    (hsmall : ∀ y ∈ ([a, b, c] : List (Fin 6)), y ≠ big → y.1 < 4) :
    remNecessityScaledRec big [a] + remNecessityScaledRec big [b, c] ≤
        remNecessityScaledRec big [a, b, c] ∧
      remNecessityScaledRec big [a, b] + remNecessityScaledRec big [c] ≤
        remNecessityScaledRec big [a, b, c] := by
  have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnodup).1 (by simp [h])
  have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hnodup).1 (by simp [h])
  have hbc : b ≠ c := fun h ↦ (List.nodup_cons.mp hnodup.of_cons).1 (by simp [h])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hbig with rfl | rfl
  · rcases hmem with rfl | rfl | rfl
    · obtain ⟨k1, rfl⟩ := exists_smallNode (hsmall b (by simp) hab.symm)
      obtain ⟨k2, rfl⟩ := exists_smallNode (hsmall c (by simp) hac.symm)
      exact remNecessityScaled_triple_4_pos0 (k1, k2)
    · obtain ⟨k1, rfl⟩ := exists_smallNode (hsmall a (by simp) hab)
      obtain ⟨k2, rfl⟩ := exists_smallNode (hsmall c (by simp) hbc.symm)
      exact remNecessityScaled_triple_4_pos1 (k1, k2)
    · obtain ⟨k1, rfl⟩ := exists_smallNode (hsmall a (by simp) hac)
      obtain ⟨k2, rfl⟩ := exists_smallNode (hsmall b (by simp) hbc)
      exact remNecessityScaled_triple_4_pos2 (k1, k2)
  · rcases hmem with rfl | rfl | rfl
    · obtain ⟨k1, rfl⟩ := exists_smallNode (hsmall b (by simp) hab.symm)
      obtain ⟨k2, rfl⟩ := exists_smallNode (hsmall c (by simp) hac.symm)
      exact remNecessityScaled_triple_5_pos0 (k1, k2)
    · obtain ⟨k1, rfl⟩ := exists_smallNode (hsmall a (by simp) hab)
      obtain ⟨k2, rfl⟩ := exists_smallNode (hsmall c (by simp) hbc.symm)
      exact remNecessityScaled_triple_5_pos1 (k1, k2)
    · obtain ⟨k1, rfl⟩ := exists_smallNode (hsmall a (by simp) hac)
      obtain ⟨k2, rfl⟩ := exists_smallNode (hsmall b (by simp) hbc)
      exact remNecessityScaled_triple_5_pos2 (k1, k2)

private lemma not_both_four_five_of_feasible {r : List (Fin 6)}
    (hr : IsFeasiblePath remNecessityMean (9 / 4) 4 r) (h4 : (4 : Fin 6) ∈ r)
    (h5 : (5 : Fin 6) ∈ r) : False := by
  have hsub : ({4, 5} : Finset (Fin 6)) ⊆ pathNodes r := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact mem_pathNodes_iff.mpr h4; exact mem_pathNodes_iff.mpr h5]
  have hle : ∑ z ∈ ({4, 5} : Finset (Fin 6)), remNecessityMean z ≤
      ∑ z ∈ pathNodes r, remNecessityMean z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
      fin_cases z <;> norm_num [remNecessityMean]
  have hcap := hr.2.2
  have h10 : ∑ z ∈ ({4, 5} : Finset (Fin 6)), remNecessityMean z = 10 := by
    rw [Finset.sum_pair (by decide)]; norm_num [remNecessityMean]
  linarith

private lemma length_le_three_of_feasible_with_big {r : List (Fin 6)}
    (hr : IsFeasiblePath remNecessityMean (9 / 4) 4 r) {b : Fin 6} (hb_mem : b ∈ r)
    (hb_big : ¬ b.1 < 4) : r.length ≤ 3 := by
  classical
  have hnodup := hr.2.1
  have hb_nodes : b ∈ pathNodes r := mem_pathNodes_iff.mpr hb_mem
  have hsum_split : ∑ z ∈ pathNodes r, remNecessityMean z =
      remNecessityMean b + ∑ z ∈ (pathNodes r).erase b, remNecessityMean z :=
    (Finset.add_sum_erase _ _ hb_nodes).symm
  have hb_val : remNecessityMean b = 5 := by simp [remNecessityMean, hb_big]
  have hrest_ge : 2 * (((pathNodes r).erase b).card : ℝ) ≤
      ∑ z ∈ (pathNodes r).erase b, remNecessityMean z := by
    calc 2 * (((pathNodes r).erase b).card : ℝ)
        = ∑ _z ∈ (pathNodes r).erase b, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ z ∈ (pathNodes r).erase b, remNecessityMean z := Finset.sum_le_sum fun z _ ↦ by
          fin_cases z <;> norm_num [remNecessityMean]
  have hcap := hr.2.2
  have hcard_erase : ((pathNodes r).erase b).card ≤ 2 := by
    exact_mod_cast (by linarith : (((pathNodes r).erase b).card : ℝ) ≤ 2)
  have hlen_eq : r.length = (pathNodes r).card := (pathNodes_card_eq_length hnodup).symm
  have hcard_ins : (pathNodes r).card = ((pathNodes r).erase b).card + 1 :=
    (Finset.card_erase_add_one hb_nodes).symm
  omega

private lemma partition_two_or_six_route_struct {m : ℕ} (hm : m = 2 ∨ m = 6)
    {π : Finset (List (Fin 6))} (hπ : IsPathPartition remNecessityMean (9 / 4) 4 Finset.univ m π)
    {r : List (Fin 6)} (hr : r ∈ π) :
    r.length ≤ 1 ∨
      (∃ big : Fin 6, (big = 4 ∨ big = 5) ∧ big ∈ r ∧
        (∀ y ∈ r, y ≠ big → y.1 < 4) ∧ r.length ≤ 3) := by
  classical
  rcases hm with rfl | rfl
  · obtain ⟨r₄, hr₄, h4_in⟩ := (hπ.2.2.2 4).mp (Finset.mem_univ 4)
    obtain ⟨r₅, hr₅, h5_in⟩ := (hπ.2.2.2 5).mp (Finset.mem_univ 5)
    have h4_mem : (4 : Fin 6) ∈ r₄ := mem_pathNodes_iff.mp h4_in
    have h5_mem : (5 : Fin 6) ∈ r₅ := mem_pathNodes_iff.mp h5_in
    have hne45 : r₄ ≠ r₅ := fun heq ↦
      not_both_four_five_of_feasible (hπ.2.1 r₄ hr₄) h4_mem (heq ▸ h5_mem)
    have hpair_sub : ({r₄, r₅} : Finset (List (Fin 6))) ⊆ π := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hπ_eq : ({r₄, r₅} : Finset (List (Fin 6))) = π :=
      Finset.eq_of_subset_of_card_le hpair_sub (by rw [hπ.1, Finset.card_pair hne45])
    have hr_cases : r = r₄ ∨ r = r₅ := by
      rw [← hπ_eq, Finset.mem_insert, Finset.mem_singleton] at hr; exact hr
    rcases hr_cases with heq | heq
    · subst heq; right
      have hn5 : (5 : Fin 6) ∉ r := fun h5 ↦
        not_both_four_five_of_feasible (hπ.2.1 r hr₄) h4_mem h5
      refine ⟨4, Or.inl rfl, h4_mem, fun y hy hy4 ↦ ?_,
        length_le_three_of_feasible_with_big (hπ.2.1 r hr₄) h4_mem (by decide)⟩
      have hy5 : y ≠ 5 := fun he ↦ hn5 (he ▸ hy)
      fin_cases y <;> simp_all
    · subst heq; right
      have hn4 : (4 : Fin 6) ∉ r := fun h4 ↦
        not_both_four_five_of_feasible (hπ.2.1 r hr₅) h4 h5_mem
      refine ⟨5, Or.inr rfl, h5_mem, fun y hy hy5 ↦ ?_,
        length_le_three_of_feasible_with_big (hπ.2.1 r hr₅) h5_mem (by decide)⟩
      have hy4 : y ≠ 4 := fun he ↦ hn4 (he ▸ hy)
      fin_cases y <;> simp_all
  · left
    have hsum_card : ∑ q ∈ π, (pathNodes q).card = 6 := by
      have hbi := biUnion_eq_of_isPathPartition hπ
      have hc := congrArg Finset.card hbi
      rwa [Finset.card_biUnion hπ.2.2.1, Finset.card_univ, Fintype.card_fin] at hc
    have hpos : ∀ q ∈ π, 1 ≤ (pathNodes q).card := fun q hq ↦ by
      rw [pathNodes_card_eq_length (hπ.2.1 q hq).2.1]
      exact List.length_pos_iff.mpr (hπ.2.1 q hq).1
    have hge_erase : 5 ≤ ∑ q ∈ π.erase r, (pathNodes q).card := by
      calc 5 = ∑ _q ∈ π.erase r, 1 := by simp [Finset.card_erase_of_mem hr, hπ.1]
        _ ≤ ∑ q ∈ π.erase r, (pathNodes q).card :=
            Finset.sum_le_sum fun q hq ↦ hpos q (Finset.mem_of_mem_erase hq)
    have hsplit := (Finset.add_sum_erase π (fun q ↦ (pathNodes q).card) hr).symm
    rw [hsum_card] at hsplit
    rw [← pathNodes_card_eq_length (hπ.2.1 r hr).2.1]
    omega

private lemma local_superadd_of_route_struct {r : List (Fin 6)} (hr_nodup : r.Nodup)
    (hstruct : r.length ≤ 1 ∨
      (∃ big : Fin 6, (big = 4 ∨ big = 5) ∧ big ∈ r ∧
        (∀ y ∈ r, y ≠ big → y.1 < 4) ∧ r.length ≤ 3))
    {p₁ p₂ : List (Fin 6)} (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ []) (hinf : p₁ ++ p₂ <:+: r) :
    remNecessityRecourse p₁ + remNecessityRecourse p₂ ≤ remNecessityRecourse (p₁ ++ p₂) := by
  rcases hinf with ⟨l, t, heq⟩
  have h1_pos : 1 ≤ p₁.length := List.length_pos_iff.mpr hp₁
  have h2_pos : 1 ≤ p₂.length := List.length_pos_iff.mpr hp₂
  have hlen_le : p₁.length + p₂.length ≤ r.length := by
    have := congrArg List.length heq
    simp only [List.length_append] at this; omega
  rcases hstruct with h1 | ⟨big, hbig, hmem_big, hsmall_r, h3⟩
  · omega
  · have hsmall : ∀ q : List (Fin 6), q <:+: r → ∀ y ∈ q, y ≠ big → y.1 < 4 :=
      fun q hqr y hyq ↦ hsmall_r y (hqr.sublist.subset hyq)
    have hinf12 : p₁ ++ p₂ <:+: r := ⟨l, t, heq⟩
    have hinf1 : p₁ <:+: r := ⟨l, p₂ ++ t, by simpa [List.append_assoc] using heq⟩
    have hinf2 : p₂ <:+: r := ⟨l ++ p₁, t, by simpa [List.append_assoc] using heq⟩
    have hcases : (p₁.length = 1 ∧ p₂.length = 1) ∨
        ((p₁.length = 1 ∧ p₂.length = 2 ∨ p₁.length = 2 ∧ p₂.length = 1) ∧ l = [] ∧ t = []) := by
      have hlr := congrArg List.length heq
      simp only [List.length_append] at hlr
      by_cases hsum2 : p₁.length + p₂.length = 2
      · exact Or.inl ⟨by omega, by omega⟩
      · right
        have hsum3 : p₁.length + p₂.length = 3 := by omega
        exact ⟨by omega, List.length_eq_zero_iff.mp (by omega),
          List.length_eq_zero_iff.mp (by omega)⟩
    rcases hcases with ⟨hl1, hl2⟩ | ⟨h12_len, rfl, rfl⟩
    · rcases List.length_eq_one_iff.mp hl1 with ⟨a, rfl⟩
      rcases List.length_eq_one_iff.mp hl2 with ⟨b, rfl⟩
      change remNecessityRecourse [a] + remNecessityRecourse [b] ≤ remNecessityRecourse [a, b]
      rw [remNecessityRecourse_eq_scaled big [a] (by simp) (hsmall [a] hinf1),
        remNecessityRecourse_eq_scaled big [b] (by simp) (hsmall [b] hinf2),
        remNecessityRecourse_eq_scaled big [a, b] (by simp) (hsmall [a, b] hinf12), ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast remNecessityScaled_superadd_pair big a b
    · simp only [List.nil_append, List.append_nil] at heq
      rcases h12_len with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
      · rcases List.length_eq_one_iff.mp hl1 with ⟨a, rfl⟩
        rcases List.length_eq_two.mp hl2 with ⟨b, c, rfl⟩
        subst heq
        change remNecessityRecourse [a] + remNecessityRecourse [b, c] ≤
          remNecessityRecourse [a, b, c]
        rw [remNecessityRecourse_eq_scaled big [a] (by simp) (hsmall [a] hinf1),
          remNecessityRecourse_eq_scaled big [b, c] (by simp) (hsmall [b, c] hinf2),
          remNecessityRecourse_eq_scaled big [a, b, c] (by simp) (hsmall [a, b, c] hinf12),
          ← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast
          (remNecessityScaled_superadd_triple_big big hbig hr_nodup hmem_big hsmall_r).1
      · rcases List.length_eq_two.mp hl1 with ⟨a, b, rfl⟩
        rcases List.length_eq_one_iff.mp hl2 with ⟨c, rfl⟩
        subst heq
        change remNecessityRecourse [a, b] + remNecessityRecourse [c] ≤
          remNecessityRecourse [a, b, c]
        rw [remNecessityRecourse_eq_scaled big [a, b] (by simp) (hsmall [a, b] hinf1),
          remNecessityRecourse_eq_scaled big [c] (by simp) (hsmall [c] hinf2),
          remNecessityRecourse_eq_scaled big [a, b, c] (by simp) (hsmall [a, b, c] hinf12),
          ← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast
          (remNecessityScaled_superadd_triple_big big hbig hr_nodup hmem_big hsmall_r).2

/-- Despite violating `IsSuperadditive`, the DL-shaped master reformulation MP is valid on the
fixed-fleet domain `M = {2}` for any valid S-cut family `S_fam`. -/
theorem remNecessity_valid_M_singleton_2 (S_fam : Finset (Finset (Fin 6)))
    (mS : Finset (Fin 6) → ℕ) (LS : Finset (Fin 6) → ℝ)
    (hS_spec : ∀ S ∈ S_fam,
      IsValidSCutSpec remNecessityRecourse remNecessityMean (9 / 4) 4 S (mS S) (LS S)) :
    IsValidDLReformulation remNecessityMean (9 / 4) 4 {2} remNecessityRecourse S_fam mS LS :=
  dlMaster_valid_of_partition_superadditive
    (fun i ↦ by fin_cases i <;> norm_num [remNecessityMean]) {2}
    (fun p _ ↦
      dtdRecourse_nonneg remNecessityCost le_rfl 4 remNecessityMeasure remNecessityDemand p)
    (fun p ↦ dtdRecourse_reverse remNecessityCost 0 4 remNecessityMeasure remNecessityDemand p)
    (fun m hm _ hπ r hr _ _ hp₁ hp₂ hinf ↦
      local_superadd_of_route_struct (hπ.2.1 r hr).2.1
        (partition_two_or_six_route_struct (Or.inl (Finset.mem_singleton.mp hm)) hπ hr)
        hp₁ hp₂ hinf)
    S_fam mS LS hS_spec

/-- Despite violating `IsSuperadditive`, the DL-shaped master reformulation MP is also valid on the
gapped fleet domain `M = {2, 6}` (where `max M = 6 ≥ minVehicles + 1 = 3`) for any valid S-cut
family `S_fam`. -/
theorem remNecessity_valid_M_gapped_2_6 (S_fam : Finset (Finset (Fin 6)))
    (mS : Finset (Fin 6) → ℕ) (LS : Finset (Fin 6) → ℝ)
    (hS_spec : ∀ S ∈ S_fam,
      IsValidSCutSpec remNecessityRecourse remNecessityMean (9 / 4) 4 S (mS S) (LS S)) :
    IsValidDLReformulation remNecessityMean (9 / 4) 4 {2, 6} remNecessityRecourse S_fam mS LS :=
  dlMaster_valid_of_partition_superadditive
    (fun i ↦ by fin_cases i <;> norm_num [remNecessityMean]) {2, 6}
    (fun p _ ↦
      dtdRecourse_nonneg remNecessityCost le_rfl 4 remNecessityMeasure remNecessityDemand p)
    (fun p ↦ dtdRecourse_reverse remNecessityCost 0 4 remNecessityMeasure remNecessityDemand p)
    (fun m hm _ hπ r hr _ _ hp₁ hp₂ hinf ↦ by
      have hm26 : m = 2 ∨ m = 6 := by simpa using hm
      exact local_superadd_of_route_struct (hπ.2.1 r hr).2.1
        (partition_two_or_six_route_struct hm26 hπ hr) hp₁ hp₂ hinf)
    S_fam mS LS hS_spec

end RemarkWitnessTheorems

attribute [nolint defsWithUnderscore] remNecessityPos remNecessityCost remNecessityProb
  remNecessityLaw remNecessityMeasure remNecessityDemand remNecessityMean remNecessityRecourse

end Papers.arxiv_2508_05877
