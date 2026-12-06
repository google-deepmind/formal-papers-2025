module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.PostQuantumBoostingTrain
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Masking
public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Clipped
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Progress
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Boosting Margin Bridges and Weak-Learner Analysis

This module defines the exact analytic margins (`codeMargin`, `stateMargin`, `shiftedMargin`) of
candidates in the uniform `ClassicalQPT` Holenstein boosting predictor, proves the empirical-to-
analytic approximation bounds (`approxMaskPMF_abs_sub_weight_le`, `approxMask_density_abs_sub_le`,
`clippedPredict_abs_sub_le`, `empMajority_err_le_below_add`), and proves the weak-learner
correlation guarantee (`learnPMF_correlation_failure_le`) under the no-good-mask hypothesis.

## Main definitions

* `Papers.arxiv_2506_19542.BoostSpec.codeMargin`, `stateMargin`, `shiftedMargin`: exact
  analytic prediction margins of candidates and boosting states.

## Main results

* `Papers.arxiv_2506_19542.BoostSpec.approxMaskPMF_abs_sub_weight_le`,
  `approxMask_density_abs_sub_le`, `clippedPredict_abs_sub_le`, `empMajority_err_le_below_add`:
  empirical-to-analytic approximation bounds for `K`-copy voting.
* `Papers.arxiv_2506_19542.BoostSpec.learnPMF_correlation_failure_le`: weak-learner correlation
  guarantee for `learnPMF` under the no-good-mask hypothesis.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.Boosting BitString
open Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

namespace BoostSpec

variable (S : BoostSpec)

/-! ### Positivity Helpers and Exact Analytic Margins -/

theorem D_pos (n : ℕ) : 0 < S.D n := dyadicSize_pos _

theorem invRate_pos (n : ℕ) : 0 < S.invRate n := dyadicSize_pos _

theorem invPrec_pos (n : ℕ) : 0 < S.invPrec n := dyadicSize_pos _

theorem invEps_pos (n : ℕ) : 0 < S.invEps n := by
  rw [invEps_eq]
  have h1 := S.hgap_pos n
  have h2 := S.D_pos n
  have h3 := S.invRate_pos n
  positivity

theorem clock_pos (n : ℕ) : 0 < S.clock n := by
  rw [clock_eq]
  have h1 := S.invRate_pos n
  have h2 := S.D_pos n
  positivity

/-- Exact signed prediction margin of a single candidate `c` on latent sample `x`. -/
noncomputable def codeMargin (n i : ℕ) (c : BoostCode) (x : S.pair.Observation n × Bool) : ℝ :=
  2 * (S.evalCodePMF n i c (S.pair.encode n x.1) x.2).toReal - 1

theorem abs_codeMargin_le_one (n i : ℕ) (c : BoostCode) (x : S.pair.Observation n × Bool) :
    |S.codeMargin n i c x| ≤ 1 := by
  unfold codeMargin
  have h0 : 0 ≤ (S.evalCodePMF n i c (S.pair.encode n x.1) x.2).toReal := ENNReal.toReal_nonneg
  have h1 : (S.evalCodePMF n i c (S.pair.encode n x.1) x.2).toReal ≤ 1 :=
    Probability.PMF.toReal_apply_le_one _ _
  rw [abs_le]; constructor <;> linarith

/-- Cumulative analytic signed margin of a list of candidates on latent sample `x`. -/
noncomputable def stateMargin (n i : ℕ) (codes : List BoostCode)
    (x : S.pair.Observation n × Bool) : ℝ :=
  ∑ j : Fin codes.length, S.codeMargin n i codes[j] x

theorem stateMargin_nil (n i : ℕ) (x : S.pair.Observation n × Bool) :
    S.stateMargin n i [] x = 0 := by
  simp [stateMargin]

/-- Appending one predictor adds its `codeMargin` to `stateMargin`. -/
theorem stateMargin_append_singleton (n i : ℕ) (codes : List BoostCode) (c : BoostCode)
    (x : S.pair.Observation n × Bool) :
    S.stateMargin n i (codes ++ [c]) x = S.stateMargin n i codes x + S.codeMargin n i c x := by
  unfold stateMargin
  have hlen : (codes ++ [c]).length = codes.length + 1 := by simp
  let e : Fin (codes.length + 1) ≃ Fin (codes ++ [c]).length := finCongr hlen.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < codes.length := j.isLt
    simp [e, List.getElem_append_left hj]
  · simp [e]

/-- The magnitude of `stateMargin` is bounded by the number of predictors in the ensemble. -/
theorem abs_stateMargin_le (n i : ℕ) (codes : List BoostCode)
    (x : S.pair.Observation n × Bool) :
    |S.stateMargin n i codes x| ≤ (codes.length : ℝ) := by
  unfold stateMargin
  calc |∑ j : Fin codes.length, S.codeMargin n i codes[j] x|
      ≤ ∑ j : Fin codes.length, |S.codeMargin n i codes[j] x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin codes.length, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => S.abs_codeMargin_le_one n i codes[j] x
    _ = codes.length := by simp

/-- Threshold-shifted analytic margin of a boosting state `st` on latent sample `x`. -/
@[expose] noncomputable def shiftedMargin (n i : ℕ) (st : BoostState)
    (x : S.pair.Observation n × Bool) : ℝ :=
  S.stateMargin n i st.1 x - (st.2.1 : ℝ)

/-- Margin difference formula for `shiftedMargin`. -/
theorem shiftedMargin_eq (n i : ℕ) (st : BoostState) (x : S.pair.Observation n × Bool) :
    S.shiftedMargin n i st x = S.stateMargin n i st.1 x - (st.2.1 : ℝ) := rfl

/-! ### Empirical-to-Analytic Bridges -/

private theorem evalVotesPMF_eq_pi (n i : ℕ) (codes : List BoostCode) (obs : List Bool) :
    S.evalVotesPMF n i codes obs =
      (Probability.PMF.pi fun idx : Fin (codes.length * S.K n) =>
        S.evalCodePMF n i
          (codes[idx.val / S.K n]'(Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))))
          obs).map List.ofFn := by
  rw [evalVotesPMF_eq]
  congr 1
  ext f
  rw [finPi_apply, Probability.PMF.pi_apply]
  refine Finset.prod_congr rfl fun idx _ => ?_
  have hlt : idx.val / S.K n < codes.length :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem kBound_le_K (n : ℕ) : S.kBound n ≤ S.K n :=
  (lt_dyadicSize (S.kBound n)).le

private theorem four_mul_invEps_cube_le_K (n : ℕ) {t : ℕ} (ht : t ≤ S.clock n) :
    4 * (t + 1) * S.invEps n ^ 3 ≤ S.K n := by
  have h1 : 4 * (t + 1) * S.invEps n ^ 3 ≤ S.kBound n := by
    rw [kBound_eq]
    have : t + 1 ≤ S.clock n + 1 := Nat.add_le_add_right ht 1
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 this)
  exact h1.trans (S.kBound_le_K n)

/-- Pointwise empirical-to-analytic approximation of `approxMaskPMF` against `Boosting.weight`. -/
theorem approxMaskPMF_abs_sub_weight_le (n i : ℕ) {st : BoostState}
    (hlen : st.1.length ≤ S.clock n) (x : S.pair.Observation n × Bool) :
    |(S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal -
      weight (1 / (S.invRate n : ℝ)) (S.shiftedMargin n i st x)| ≤ 2 / (S.invEps n : ℝ) := by
  rw [approxMaskPMF_eq, S.evalVotesPMF_eq_pi, PMF.bind_map, Probability.PMF.bind_apply_toReal]
  have hpt (f : Fin (st.1.length * S.K n) → Bool) :
      (ProbComp.eval (sampleWeight (S.K n * S.invRate n) 2 (st.2.1 * S.K n)
        (List.ofFn f) x.2) true).toReal =
      weight (1 / (S.invRate n : ℝ))
        (listVoteMargin (List.ofFn f) x.2 / (S.K n : ℝ) - (st.2.1 : ℝ)) := by
    simpa only [K_eq, invRate_eq] using eval_sampleWeight_scaled (S.kBound n) (S.rateBound n) st.2.1
      (List.ofFn f) x.2
  simp_rw [Function.comp_apply, hpt]
  have hrate_nonneg : (0 : ℝ) ≤ 1 / (S.invRate n : ℝ) := by positivity
  have hrate_le : (1 : ℝ) / (S.invRate n : ℝ) ≤ 1 := by
    exact div_le_one_of_le₀ (by exact_mod_cast (S.invRate_pos n).nat_succ_le) (by positivity)
  have hlip := empMargin_lip_expect_le (dyadicSize_pos (S.kBound n)) (S.invEps_pos n)
    (S.four_mul_invEps_cube_le_K n hlen)
    (fun j : Fin st.1.length => S.evalCodePMF n i st.1[j] (S.pair.encode n x.1)) x.2
    (fun m => weight (1 / (S.invRate n : ℝ)) (m - (st.2.1 : ℝ))) hrate_nonneg
    (fun m => weight_mem_Icc _ _)
    (fun a b => by
      simpa only [sub_sub_sub_cancel_right] using
        weight_lipschitz hrate_nonneg (a - (st.2.1 : ℝ)) (b - (st.2.1 : ℝ)))
  dsimp only at hlip
  change |(∑ f : Fin (st.1.length * S.K n) → Bool,
      ((Probability.PMF.pi fun idx : Fin (st.1.length * S.K n) =>
        S.evalCodePMF n i
          (st.1[idx.val / S.K n]'(Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))))
          (S.pair.encode n x.1)) f).toReal *
        weight (1 / (S.invRate n : ℝ))
          (listVoteMargin (List.ofFn f) x.2 / (S.K n : ℝ) - (st.2.1 : ℝ))) -
      weight (1 / (S.invRate n : ℝ)) (S.shiftedMargin n i st x)| ≤
    (1 / (S.invRate n : ℝ) + 1) / (S.invEps n : ℝ) at hlip
  exact hlip.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Average empirical mask acceptance approximates `Boosting.density` within `2 / invEps n`. -/
theorem approxMask_density_abs_sub_le (n i : ℕ) [Fintype (S.pair.Observation n)] {st : BoostState}
    (hlen : st.1.length ≤ S.clock n) :
    |(((ProbComp.eval (S.pair.sample n)).bind fun xb =>
        S.approxMaskPMF n i st xb) true).toReal -
      density (S.pair.joint n) (1 / (S.invRate n : ℝ)) (S.shiftedMargin n i st)| ≤
      2 / (S.invEps n : ℝ) := by
  rw [S.pair.eval_sample, PMF.bind_map, Probability.PMF.bind_apply_toReal]
  dsimp only [Function.comp_apply, density]
  rw [← Finset.sum_sub_distrib]
  calc |∑ x : S.pair.Observation n × Bool,
        ((S.pair.joint n x).toReal *
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal -
         (S.pair.joint n x).toReal *
          weight (1 / (S.invRate n : ℝ)) (S.shiftedMargin n i st x))|
      ≤ ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          |(S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal -
            weight (1 / (S.invRate n : ℝ)) (S.shiftedMargin n i st x)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal * (2 / (S.invEps n : ℝ)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (S.approxMaskPMF_abs_sub_weight_le n i hlen x) ENNReal.toReal_nonneg
    _ = 2 / (S.invEps n : ℝ) := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- Pointwise empirical-to-analytic approximation of `clippedPredict` error against
`1 - clippedProbability`. -/
theorem clippedPredict_abs_sub_le (n i : ℕ) {st : BoostState}
    (hlen : st.1.length ≤ S.clock n) {slope : ℕ} (hslope : slope ≤ S.invPrec n)
    (x : S.pair.Observation n × Bool) :
    |(((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).bind fun votes =>
        ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) votes)) (!x.2)).toReal -
      (1 - clippedProbability ((slope : ℝ) / (S.invPrec n : ℝ)) (S.stateMargin n i st.1 x))| ≤
      2 / (S.invEps n : ℝ) := by
  rw [S.evalVotesPMF_eq_pi, PMF.bind_map, Probability.PMF.bind_apply_toReal]
  have hpt (f : Fin (st.1.length * S.K n) → Bool) :
      (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) (List.ofFn f))
        (!x.2)).toReal =
      1 - clippedProbability ((slope : ℝ) / (S.invPrec n : ℝ))
        (listVoteMargin (List.ofFn f) x.2 / (S.K n : ℝ)) := by
    have ht := Probability.PMF.toReal_true_add_toReal_false
      (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) (List.ofFn f)))
    have hok :
        (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) (List.ofFn f))
          x.2).toReal =
        clippedProbability ((slope : ℝ) / (S.invPrec n : ℝ))
          (listVoteMargin (List.ofFn f) x.2 / (S.K n : ℝ)) := by
      simpa only [K_eq, invPrec_eq] using
        eval_clippedPredict_scaled (S.kBound n) (S.precBound n) slope (List.ofFn f) x.2
    cases hx : x.2 <;> simp only [hx, Bool.not_true, Bool.not_false] at hok ⊢ <;> linarith
  simp_rw [Function.comp_apply, hpt]
  have hP_pos : (0 : ℝ) < S.invPrec n := Nat.cast_pos.mpr (S.invPrec_pos n)
  have hsl_nonneg : (0 : ℝ) ≤ (slope : ℝ) / S.invPrec n := by positivity
  have hsl_le : (slope : ℝ) / S.invPrec n ≤ 1 :=
    (div_le_one hP_pos).mpr (Nat.cast_le.mpr hslope)
  have hlip := empMargin_lip_expect_le (dyadicSize_pos (S.kBound n)) (S.invEps_pos n)
    (S.four_mul_invEps_cube_le_K n hlen)
    (fun j : Fin st.1.length => S.evalCodePMF n i st.1[j] (S.pair.encode n x.1)) x.2
    (fun m => 1 - clippedProbability ((slope : ℝ) / S.invPrec n) m)
    (L := 1 / 2) (by norm_num)
    (fun m => by
      have hm := clippedProbability_mem_Icc ((slope : ℝ) / S.invPrec n) m
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩)
    (fun a b => by
      have hc := clippedProbability_lipschitz_margin ((slope : ℝ) / S.invPrec n) a b
      rw [abs_of_nonneg hsl_nonneg] at hc
      have h1 : (1 - clippedProbability ((slope : ℝ) / S.invPrec n) a) -
          (1 - clippedProbability ((slope : ℝ) / S.invPrec n) b) =
          -(clippedProbability ((slope : ℝ) / S.invPrec n) a -
            clippedProbability ((slope : ℝ) / S.invPrec n) b) := by ring
      rw [h1, abs_neg]
      calc |clippedProbability ((slope : ℝ) / S.invPrec n) a -
            clippedProbability ((slope : ℝ) / S.invPrec n) b|
          ≤ ((slope : ℝ) / S.invPrec n) * |a - b| / 2 := hc
        _ ≤ 1 * |a - b| / 2 := by gcongr
        _ = 1 / 2 * |a - b| := by ring)
  dsimp only at hlip
  change |(∑ f : Fin (st.1.length * S.K n) → Bool,
      ((Probability.PMF.pi fun idx : Fin (st.1.length * S.K n) =>
        S.evalCodePMF n i
          (st.1[idx.val / S.K n]'(Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))))
          (S.pair.encode n x.1)) f).toReal *
        (1 - clippedProbability ((slope : ℝ) / S.invPrec n)
          (listVoteMargin (List.ofFn f) x.2 / (S.K n : ℝ)))) -
      (1 - clippedProbability ((slope : ℝ) / S.invPrec n) (S.stateMargin n i st.1 x))| ≤
    (1 / 2 + 1) / (S.invEps n : ℝ) at hlip
  exact hlip.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- Empirical majority error is bounded by `Pr[shiftedMargin ≤ 1 / 8] + 1 / invEps n`. -/
theorem empMajority_err_le_below_add (n i : ℕ) {st : BoostState}
    (hlen : st.1.length ≤ S.clock n) :
    (((ProbComp.eval (S.pair.sample n)).bind fun xb =>
      (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
        decide (listStrictMajority votes ≠ xb.2)) true).toReal ≤
      ((S.pair.joint n).toOuterMeasure {x | S.shiftedMargin n i st x ≤ 1 / 8}).toReal +
        1 / (S.invEps n : ℝ) := by
  classical
  have : Fintype (S.pair.Observation n) := Fintype.ofFinite (S.pair.Observation n)
  rw [S.pair.eval_sample, PMF.bind_map, Probability.PMF.bind_apply_toReal]
  have h8 : 8 ≤ S.invEps n := by
    have h1 : 1 ≤ S.count n + 1 := Nat.succ_pos _
    have h2 : 1 ≤ S.inverseGap n := S.hgap_pos n
    have h3 : 1 ≤ S.invRate n := S.invRate_pos n
    have h4 : 1 ≤ S.D n ^ 2 := Nat.pow_pos (S.D_pos n)
    have hprod : 1 ≤ (S.count n + 1) * S.inverseGap n * S.invRate n * S.D n ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    have h1024 : 1024 ≤ S.invEps n := by
      rw [invEps_eq]
      have hmul : 1024 * ((S.count n + 1) * S.inverseGap n * S.invRate n * S.D n ^ 2) =
          1024 * (S.count n + 1) * S.inverseGap n * S.invRate n * S.D n ^ 2 := by ring
      rw [← hmul]
      exact (Nat.mul_le_mul_left 1024 hprod).trans' (by omega)
    omega
  have hpt (x : S.pair.Observation n × Bool) :
      (((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).map fun votes =>
        decide (listStrictMajority votes ≠ x.2)) true).toReal ≤
      (if S.shiftedMargin n i st x ≤ 1 / 8 then (1 : ℝ) else 0) + 1 / (S.invEps n : ℝ) := by
    by_cases hx : S.shiftedMargin n i st x ≤ 1 / 8
    · simp only [hx, ↓reduceIte]
      have h1 : (((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).map fun votes =>
        decide (listStrictMajority votes ≠ x.2)) true).toReal ≤ 1 :=
        Probability.PMF.toReal_apply_le_one _ _
      linarith [show (0 : ℝ) ≤ 1 / (S.invEps n : ℝ) by positivity]
    · simp only [hx, ↓reduceIte, zero_add]
      have hgt : (1 : ℝ) / 8 < S.stateMargin n i st.1 x := by
        have hlt := lt_of_not_ge hx
        unfold shiftedMargin at hlt
        have hnn : (0 : ℝ) ≤ st.2.1 := Nat.cast_nonneg _
        linarith
      have hmaj := empMajority_wrong_le (dyadicSize_pos (S.kBound n)) h8
        (S.four_mul_invEps_cube_le_K n hlen)
        (fun j : Fin st.1.length => S.evalCodePMF n i st.1[j] (S.pair.encode n x.1)) x.2 hgt
      rw [S.evalVotesPMF_eq_pi, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply]
      have hset :
          ((fun votes => decide (listStrictMajority votes ≠ x.2)) ∘ List.ofFn) ⁻¹' {true} =
          {f : Fin (st.1.length * S.K n) → Bool | listStrictMajority (List.ofFn f) ≠ x.2} := by
        ext f; simp
      rw [hset]
      exact hmaj
  have hbelow :
      (∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal * if S.shiftedMargin n i st x ≤ 1 / 8 then (1 : ℝ) else 0) =
      ((S.pair.joint n).toOuterMeasure {x | S.shiftedMargin n i st x ≤ 1 / 8}).toReal := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ => by
        rw [Set.indicator_apply]; split_ifs
        · exact (S.pair.joint n).apply_ne_top x
        · exact ENNReal.zero_ne_top)]
    simp [Set.indicator_apply, apply_ite]
  calc ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).map fun votes =>
            decide (listStrictMajority votes ≠ x.2)) true).toReal
      ≤ ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          ((if S.shiftedMargin n i st x ≤ 1 / 8 then (1 : ℝ) else 0) + 1 / (S.invEps n : ℝ)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul, hbelow]

/-! ### Mask Perturbation, Reverse Markov, and Weak-Learner Progress -/

private theorem pmfMaskedSample_bind_abs_sub_le {α β : Type} [Finite α]
    (source : PMF α) (observe : α → β) (truth : α → Bool) (m1 m2 : α → PMF Bool)
    {ε : ℝ} (hε : ∀ x, |(m1 x true).toReal - (m2 x true).toReal| ≤ ε)
    (t : β × Bool → PMF Bool) :
    |((pmfMaskedSample source observe truth m1).bind t true).toReal -
      ((pmfMaskedSample source observe truth m2).bind t true).toReal| ≤ ε := by
  have : Fintype α := Fintype.ofFinite α
  simp only [pmfMaskedSample_eq, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
    ← Finset.sum_sub_distrib]
  calc |∑ x : α, ((source x).toReal * ((pmfMaskBit (m1 x) (truth x)).bind
          (fun b => t (observe x, b)) true).toReal -
        (source x).toReal * ((pmfMaskBit (m2 x) (truth x)).bind
          (fun b => t (observe x, b)) true).toReal)|
      ≤ ∑ x : α, (source x).toReal *
          |((pmfMaskBit (m1 x) (truth x)).bind (fun b => t (observe x, b)) true).toReal -
           ((pmfMaskBit (m2 x) (truth x)).bind (fun b => t (observe x, b)) true).toReal| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : α, (source x).toReal * ε := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
          Fintype.sum_bool, Fintype.sum_bool, pmfMaskBit_apply, pmfMaskBit_apply,
          pmfMaskBit_apply, pmfMaskBit_apply]
        have h01 (b : Bool) : (t (observe x, b) true).toReal ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
        have hdiff_le : |(t (observe x, true) true).toReal - (t (observe x, false) true).toReal| ≤
            1 := by
          rw [abs_le]; constructor <;> linarith [(h01 true).1, (h01 true).2,
            (h01 false).1, (h01 false).2]
        have hcalc :
            ((if true = truth x then 1 - (m1 x true).toReal / 2 else (m1 x true).toReal / 2) *
              (t (observe x, true) true).toReal +
             (if false = truth x then 1 - (m1 x true).toReal / 2 else (m1 x true).toReal / 2) *
              (t (observe x, false) true).toReal) -
            ((if true = truth x then 1 - (m2 x true).toReal / 2 else (m2 x true).toReal / 2) *
              (t (observe x, true) true).toReal +
             (if false = truth x then 1 - (m2 x true).toReal / 2 else (m2 x true).toReal / 2) *
              (t (observe x, false) true).toReal) =
            (if truth x then -1 / 2 else 1 / 2) *
              ((m1 x true).toReal - (m2 x true).toReal) *
              ((t (observe x, true) true).toReal - (t (observe x, false) true).toReal) := by
          cases truth x <;> simp <;> ring
        rw [hcalc, abs_mul, abs_mul]
        have hhalf : |(if truth x then (-1 : ℝ) / 2 else 1 / 2)| = 1 / 2 := by
          cases truth x <;> norm_num
        rw [hhalf]
        have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (hε x)
        calc (1 : ℝ) / 2 * |(m1 x true).toReal - (m2 x true).toReal| *
              |(t (observe x, true) true).toReal - (t (observe x, false) true).toReal|
            ≤ 1 / 2 * ε * 1 := by gcongr; exact hε x
          _ ≤ ε := by linarith
    _ = ε := by rw [← Finset.sum_mul, sum_toReal, one_mul]

private theorem reverse_markov_pmf {α : Type*} (p : PMF α) (f : α → ℝ) {μ τ : ℝ}
    (h0 : ∀ a, f a ≤ 1 / 2) (hμ : μ ≤ ∑' a, (p a).toReal * f a)
    (hτ : τ < 1 / 2) (hf_summ : Summable fun a => (p a).toReal * f a) :
    (μ - τ) / (1 / 2 - τ) ≤ (p.toOuterMeasure {a | τ ≤ f a}).toReal := by
  classical
  have hpos : 0 < 1 / 2 - τ := by linarith
  rw [div_le_iff₀ hpos]
  let g (a : α) : ℝ := if τ ≤ f a then 1 / 2 else τ
  have hfg (a : α) : f a ≤ g a := by
    dsimp only [g]; split_ifs with h
    · exact h0 a
    · exact (lt_of_not_ge h).le
  have h1s : Summable fun a => (p a).toReal * (if τ ≤ f a then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun a => by
        split_ifs
        · simp
        · simp [ENNReal.toReal_nonneg])
      p.summable_toReal
  have hg_eq (a : α) : (p a).toReal * g a =
      (p a).toReal * τ + (1 / 2 - τ) * ((p a).toReal * if τ ≤ f a then 1 else 0) := by
    dsimp only [g]; split_ifs <;> ring
  have hg_summ : Summable fun a => (p a).toReal * g a := by
    simp_rw [hg_eq]
    exact (p.summable_toReal.mul_right τ).add (h1s.mul_left (1 / 2 - τ))
  have hle : (∑' a, (p a).toReal * f a) ≤ ∑' a, (p a).toReal * g a :=
    hf_summ.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hfg a) ENNReal.toReal_nonneg) hg_summ
  have hind : (∑' a, (p a).toReal * if τ ≤ f a then (1 : ℝ) else 0) =
      (p.toOuterMeasure {a | τ ≤ f a}).toReal := by
    rw [PMF.toOuterMeasure_apply]
    have hnn : ∀ a, (Set.indicator {a | τ ≤ f a} p a) ≠ ⊤ := fun a => by
      rw [Set.indicator_apply]; split_ifs
      · exact p.apply_ne_top a
      · exact ENNReal.zero_ne_top
    rw [ENNReal.tsum_toReal_eq hnn]
    refine tsum_congr fun a => ?_
    rw [Set.indicator_apply]
    by_cases h : τ ≤ f a
    · simp [h]
    · simp [h]
  have hsum_g : (∑' a, (p a).toReal * g a) =
      τ + (1 / 2 - τ) * (p.toOuterMeasure {a | τ ≤ f a}).toReal := by
    simp_rw [hg_eq]
    rw [(p.summable_toReal.mul_right τ).tsum_add (h1s.mul_left (1 / 2 - τ)), tsum_mul_right,
      Probability.PMF.tsum_toReal p, one_mul, tsum_mul_left, hind]
  linarith

private theorem weightedTrial_flip_neg (n i : ℕ) (st : BoostState)
    (neg : Bool) (rest : ℕ × List (List Bool × Bool) × List (List Bool × Bool)) :
    (S.weightedTrialPMF n i st (!neg, rest) true).toReal - 1 / 2 =
      -((S.weightedTrialPMF n i st (neg, rest) true).toReal - 1 / 2) := by
  have : Fintype (S.pair.Observation n) := Fintype.ofFinite (S.pair.Observation n)
  have hwt (b : Bool) :
      (S.weightedTrialPMF n i st (b, rest) true).toReal - 1 / 2 =
      ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
          (((S.evalCodePMF n i (b, rest) (S.pair.encode n x.1)).map fun g => g == x.2)
            true).toReal -
      (1 / 2) * ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal := by
    have h1 : S.weightedTrialPMF n i st (b, rest) =
        pmfWeightedTrial (S.pair.joint n)
          (fun x => S.approxMaskPMF n i st (S.pair.encode n x.1, x.2))
          (fun x => (S.evalCodePMF n i (b, rest) (S.pair.encode n x.1)).map fun g => g == x.2) := by
      simp only [weightedTrialPMF_eq, pmfWeightedTrial_eq, S.pair.eval_sample, PMF.bind_map]; rfl
    rw [h1, pmfWeightedTrial_true, add_sub_cancel_left]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hwt (!neg), hwt neg]
  have hpt (x : S.pair.Observation n × Bool) :
      (((S.evalCodePMF n i (!neg, rest) (S.pair.encode n x.1)).map fun g => g == x.2)
        true).toReal =
      1 - (((S.evalCodePMF n i (neg, rest) (S.pair.encode n x.1)).map fun g => g == x.2)
        true).toReal := by
    have hmap (b : Bool) :
        (((S.evalCodePMF n i (b, rest) (S.pair.encode n x.1)).map fun g => g == x.2)
          true).toReal =
        (S.evalCodePMF n i (b, rest) (S.pair.encode n x.1) x.2).toReal := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases x.2 <;> simp
    rw [hmap (!neg), hmap neg]
    have hxor : S.evalCodePMF n i (!neg, rest) (S.pair.encode n x.1) =
        (S.evalCodePMF n i (neg, rest) (S.pair.encode n x.1)).map Bool.not := by
      rw [evalCodePMF_eq, evalCodePMF_eq]
      rw [PMF.map_comp]
      congr 1; funext a; cases neg <;> cases a <;> rfl
    rw [hxor, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have hm := Probability.PMF.toReal_true_add_toReal_false
      (S.evalCodePMF n i (neg, rest) (S.pair.encode n x.1))
    cases x.2 <;> simp <;> linarith
  simp_rw [hpt]
  have hsum :
      (∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
          (1 - (((S.evalCodePMF n i (neg, rest) (S.pair.encode n x.1)).map fun g => g == x.2)
            true).toReal)) =
      (∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal) -
      (∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
          (((S.evalCodePMF n i (neg, rest) (S.pair.encode n x.1)).map fun g => g == x.2)
            true).toReal) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hsum]; ring

private theorem weightedTrialPMF_eq_pmfWeightedTrial (n i : ℕ) (st : BoostState) (c : BoostCode) :
    S.weightedTrialPMF n i st c =
      pmfWeightedTrial (S.pair.joint n)
        (fun x => S.approxMaskPMF n i st (S.pair.encode n x.1, x.2))
        (fun x => (S.evalCodePMF n i c (S.pair.encode n x.1)).map fun g => g == x.2) := by
  simp only [weightedTrialPMF_eq, pmfWeightedTrial_eq, S.pair.eval_sample, PMF.bind_map,
    Function.comp_def]

private theorem correlation_of_weightedTrial_ge (n i : ℕ) [Fintype (S.pair.Observation n)]
    {st : BoostState} (hlen : st.1.length ≤ S.clock n)
    (hnum_pos : 0 < S.numerator n i) (c : BoostCode)
    (hgood : 1 / 2 + 7 / (16 * (S.inverseGap n : ℝ)) -
      2 / ((16 * S.inverseGap n : ℕ) : ℝ) ≤ (S.weightedTrialPMF n i st c true).toReal) :
    let rate : ℝ := 1 / (S.invRate n : ℝ)
    let δ : ℝ := (S.numerator n i : ℝ) / S.D n
    let γ : ℝ := rate / δ
    γ * density (S.pair.joint n) rate (S.shiftedMargin n i st) ≤
      ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (weight rate (S.shiftedMargin n i st x) * S.codeMargin n i c x) := by
  intro rate δ γ
  have hD_pos : (0 : ℝ) < S.D n := Nat.cast_pos.mpr (S.D_pos n)
  have hG_pos : (0 : ℝ) < S.inverseGap n := Nat.cast_pos.mpr (S.hgap_pos n)
  have hE_pos : (0 : ℝ) < S.invEps n := Nat.cast_pos.mpr (S.invEps_pos n)
  have hδ_ge : 1 / (S.D n : ℝ) ≤ δ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnum_pos) hD_pos.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hwt_eq :
      (S.weightedTrialPMF n i st c true).toReal =
      1 / 2 + (1 / 2) * ∑ x : S.pair.Observation n × Bool,
        (S.pair.joint n x).toReal *
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
          S.codeMargin n i c x := by
    rw [S.weightedTrialPMF_eq_pmfWeightedTrial, pmfWeightedTrial_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hhit :
        (((S.evalCodePMF n i c (S.pair.encode n x.1)).map fun g => g == x.2) true).toReal =
        (S.evalCodePMF n i c (S.pair.encode n x.1) x.2).toReal := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases x.2 <;> simp
    rw [hhit, codeMargin]; ring
  have happrox_corr :
      5 / (8 * (S.inverseGap n : ℝ)) ≤
        ∑ x : S.pair.Observation n × Bool,
          (S.pair.joint n x).toReal *
            (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
            S.codeMargin n i c x := by
    rw [hwt_eq] at hgood
    have h2 : (2 : ℝ) / ((16 * S.inverseGap n : ℕ) : ℝ) = 1 / (8 * S.inverseGap n) := by
      push_cast; ring
    have h5 : (5 : ℝ) / (8 * S.inverseGap n) =
        2 * (7 / (16 * (S.inverseGap n : ℝ)) - 1 / (8 * S.inverseGap n)) := by ring
    rw [h2] at hgood
    linarith
  have hdiff_corr :
      |(∑ x : S.pair.Observation n × Bool,
          (S.pair.joint n x).toReal *
            (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
            S.codeMargin n i c x) -
        (∑ x : S.pair.Observation n × Bool,
          (S.pair.joint n x).toReal *
            (weight rate (S.shiftedMargin n i st x) * S.codeMargin n i c x))| ≤
      2 / (S.invEps n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ x : S.pair.Observation n × Bool,
          ((S.pair.joint n x).toReal *
              (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
              S.codeMargin n i c x -
            (S.pair.joint n x).toReal *
              (weight rate (S.shiftedMargin n i st x) * S.codeMargin n i c x))|
        ≤ ∑ x : S.pair.Observation n × Bool,
          (S.pair.joint n x).toReal *
            (|(S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal -
              weight rate (S.shiftedMargin n i st x)| * |S.codeMargin n i c x|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          have hfac :
              (S.pair.joint n x).toReal *
                (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal *
                S.codeMargin n i c x -
              (S.pair.joint n x).toReal *
                (weight rate (S.shiftedMargin n i st x) * S.codeMargin n i c x) =
              (S.pair.joint n x).toReal *
                (((S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal -
                  weight rate (S.shiftedMargin n i st x)) * S.codeMargin n i c x) := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ x : S.pair.Observation n × Bool,
          (S.pair.joint n x).toReal * (2 / (S.invEps n : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc |(S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal -
                weight rate (S.shiftedMargin n i st x)| * |S.codeMargin n i c x|
              ≤ (2 / (S.invEps n : ℝ)) * 1 := mul_le_mul
                (S.approxMaskPMF_abs_sub_weight_le n i hlen x) (S.abs_codeMargin_le_one n i c x)
                (abs_nonneg _) (by positivity)
            _ = 2 / (S.invEps n : ℝ) := mul_one _
      _ = 2 / (S.invEps n : ℝ) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have h2eps : 2 / (S.invEps n : ℝ) ≤ 1 / (8 * S.inverseGap n) := by
    rw [div_le_div_iff₀ hE_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ ((S.count n : ℝ) + 1) * S.invRate n * (S.D n : ℝ) ^ 2 := by
      have ha : 1 ≤ S.count n + 1 := Nat.succ_pos _
      have hb : 1 ≤ S.invRate n := S.invRate_pos n
      have hc : 1 ≤ S.D n ^ 2 := Nat.pow_pos (S.D_pos n)
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    have hinvE : (S.invEps n : ℝ) =
        1024 * ((S.count n : ℝ) + 1) * S.inverseGap n * S.invRate n * (S.D n : ℝ) ^ 2 := by
      rw [invEps_eq]; push_cast; ring
    rw [hinvE]; nlinarith
  have hγ_le : γ ≤ 1 / (8 * S.inverseGap n) := by
    dsimp only [γ, rate]
    rw [div_le_iff₀ hδ_pos]
    have hR_gt : (8 * S.inverseGap n * S.D n : ℝ) ≤ S.invRate n := by
      simpa only [invRate_eq, rateBound_eq, Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (lt_dyadicSize (S.rateBound n)).le
    have hrate_le : (1 : ℝ) / S.invRate n ≤ 1 / (8 * S.inverseGap n * S.D n) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hR_gt
    calc (1 : ℝ) / S.invRate n
        ≤ 1 / (8 * S.inverseGap n * S.D n) := hrate_le
      _ = 1 / (8 * S.inverseGap n) * (1 / S.D n) := by ring
      _ ≤ 1 / (8 * S.inverseGap n) * δ := by gcongr
  have hdens_le_one : density (S.pair.joint n) rate (S.shiftedMargin n i st) ≤ 1 :=
    (density_mem_Icc _ _ _).2
  have hγd : γ * density (S.pair.joint n) rate (S.shiftedMargin n i st) ≤
      1 / (8 * S.inverseGap n) := by
    calc γ * density (S.pair.joint n) rate (S.shiftedMargin n i st)
        ≤ γ * 1 := mul_le_mul_of_nonneg_left hdens_le_one (by positivity)
      _ = γ := mul_one _
      _ ≤ 1 / (8 * S.inverseGap n) := hγ_le
  have hsub := (abs_le.mp hdiff_corr).2
  have h58 : (5 : ℝ) / (8 * S.inverseGap n) = 5 * (1 / (8 * (S.inverseGap n : ℝ))) := by ring
  have h18_pos : (0 : ℝ) < 1 / (8 * (S.inverseGap n : ℝ)) := by positivity
  linarith

/-- Under the no-good-mask contradiction hypothesis, `learnPMF` outputs a candidate achieving
weighted correlation at least `γ * density` except with probability `(1 + poolSize n) * (1/2)^n`.
-/
theorem learnPMF_correlation_failure_le (n i : ℕ) [Fintype (S.pair.Observation n)]
    {st : BoostState} (hlen : st.1.length ≤ S.clock n)
    (hnum_pos : 0 < S.numerator n i)
    (hdens : (S.numerator n i : ℝ) / S.D n ≤
      density (S.pair.joint n) (1 / (S.invRate n : ℝ)) (S.shiftedMargin n i st))
    (hno_mask : ∀ mask : S.pair.Observation n × Bool → ProbComp Bool,
      (S.numerator n i : ℝ) / S.D n ≤ Pr[S.pair.latentSample n >>= mask] →
      (∀ value, 0 < Pr[mask value] →
        1 / (dyadicSize (S.invEps n) : ℝ) ≤ Pr[mask value]) →
      (dyadicSize (S.count n) : ℝ) / S.inverseGap n ≤
        (Game.advantage
          ((ProbComp.eval (OracleComp.replicate (S.count n) (S.pair.sample n))).bind fun s =>
            S.test.evalBit (encPair encNI encLabeledSamples ((n, i), s)))
          ((ProbComp.eval (OracleComp.replicate (S.count n) (maskedSample (S.pair.latentSample n)
            (fun value => S.pair.encode n value.1) Prod.snd mask))).bind fun s =>
            S.test.evalBit (encPair encNI encLabeledSamples ((n, i), s))) : ℝ)) :
    let rate : ℝ := 1 / (S.invRate n : ℝ)
    let δ : ℝ := (S.numerator n i : ℝ) / S.D n
    let γ : ℝ := rate / δ
    ((S.learnPMF n i st).toOuterMeasure
      {c | ¬ (γ * density (S.pair.joint n) rate (S.shiftedMargin n i st) ≤
        ∑ x : S.pair.Observation n × Bool,
          (S.pair.joint n x).toReal *
            (weight rate (S.shiftedMargin n i st x) * S.codeMargin n i c x))}).toReal ≤
      (1 + (S.poolSize n : ℝ)) * (1 / 2 : ℝ) ^ n := by
  intro rate δ γ
  have hD_pos : (0 : ℝ) < S.D n := Nat.cast_pos.mpr (S.D_pos n)
  have hG_pos : (0 : ℝ) < S.inverseGap n := Nat.cast_pos.mpr (S.hgap_pos n)
  have hR_pos : (0 : ℝ) < S.invRate n := Nat.cast_pos.mpr (S.invRate_pos n)
  have hE_pos : (0 : ℝ) < S.invEps n := Nat.cast_pos.mpr (S.invEps_pos n)
  have hQ_pos : (0 : ℝ) < dyadicSize (S.invEps n) := Nat.cast_pos.mpr (dyadicSize_pos _)
  have hC_pos : (0 : ℝ) < dyadicSize (S.count n) := Nat.cast_pos.mpr (dyadicSize_pos _)
  have hδ_ge : 1 / (S.D n : ℝ) ≤ δ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnum_pos) hD_pos.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  let mask (x : S.pair.Observation n × Bool) : ProbComp Bool :=
    sampleDyadicCoin (S.invEps n)
      ⌈(dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x)⌉₊
  have hmask_prob (x : S.pair.Observation n × Bool) :
      Pr[mask x] =
        (⌈(dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x)⌉₊ : ℝ) /
          (dyadicSize (S.invEps n) : ℝ) := by
    have hle_Q :
        ⌈(dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x)⌉₊ ≤
          dyadicSize (S.invEps n) :=
      Nat.ceil_le.mpr (mul_le_of_le_one_right hQ_pos.le (weight_mem_Icc _ _).2)
    simpa only [mask, min_eq_right hle_Q] using
      ProbComp.eval_sampleDyadicCoin_true_toReal (S.invEps n)
        ⌈(dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x)⌉₊
  have hmask_ge (x : S.pair.Observation n × Bool) :
      weight rate (S.shiftedMargin n i st x) ≤ Pr[mask x] := by
    rw [hmask_prob, le_div_iff₀ hQ_pos, mul_comm]
    exact Nat.le_ceil _
  have hmask_le (x : S.pair.Observation n × Bool) :
      Pr[mask x] ≤ weight rate (S.shiftedMargin n i st x) + 1 / (S.invEps n : ℝ) := by
    rw [hmask_prob]
    have hceil :
        (⌈(dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x)⌉₊ : ℝ) ≤
        (dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hQ_pos.le (weight_mem_Icc _ _).1)).le
    have hq_ge : (S.invEps n : ℝ) ≤ dyadicSize (S.invEps n) :=
      Nat.cast_le.mpr (lt_dyadicSize (S.invEps n)).le
    calc (⌈(dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x)⌉₊ : ℝ) /
            (dyadicSize (S.invEps n) : ℝ)
        ≤ ((dyadicSize (S.invEps n) : ℝ) * weight rate (S.shiftedMargin n i st x) + 1) /
            (dyadicSize (S.invEps n) : ℝ) := div_le_div_of_nonneg_right hceil hQ_pos.le
      _ = weight rate (S.shiftedMargin n i st x) + 1 / (dyadicSize (S.invEps n) : ℝ) := by
          field_simp
      _ ≤ weight rate (S.shiftedMargin n i st x) + 1 / (S.invEps n : ℝ) := by gcongr
  have hmask_dens : δ ≤ Pr[S.pair.latentSample n >>= mask] := by
    rw [ProbComp.probability_bind]
    refine hdens.trans (Finset.sum_le_sum fun x _ => ?_)
    rw [S.pair.eval_latentSample]
    exact mul_le_mul_of_nonneg_left (hmask_ge x) ENNReal.toReal_nonneg
  have hmask_min (x : S.pair.Observation n × Bool) (hp : 0 < Pr[mask x]) :
      1 / (dyadicSize (S.invEps n) : ℝ) ≤ Pr[mask x] :=
    ProbComp.inv_dyadicSize_le_eval_sampleDyadicCoin _ _ hp
  have hadv_mask := hno_mask mask hmask_dens hmask_min
  let testFn (s : List (List Bool × Bool)) : PMF Bool :=
    S.test.evalBit (encPair encNI encLabeledSamples ((n, i), s))
  let realPair : PMF (List Bool × Bool) :=
    (S.pair.joint n).map fun x => (S.pair.encode n x.1, x.2)
  let maskPair : PMF (List Bool × Bool) :=
    pmfMaskedSample (S.pair.joint n) (fun x => S.pair.encode n x.1) Prod.snd
      (fun x => ProbComp.eval (mask x))
  let approxPair : PMF (List Bool × Bool) :=
    pmfMaskedSample (S.pair.joint n) (fun x => S.pair.encode n x.1) Prod.snd
      (fun x => S.approxMaskPMF n i st (S.pair.encode n x.1, x.2))
  have hreal_eq : ProbComp.eval (OracleComp.replicate (S.count n) (S.pair.sample n)) =
      pmfReplicate (S.count n) realPair := by
    rw [← pmfReplicate_eq_eval_replicate, S.pair.eval_sample]
  have hmask_eq :
      ProbComp.eval (OracleComp.replicate (S.count n)
        (maskedSample (S.pair.latentSample n)
          (fun value => S.pair.encode n value.1) Prod.snd mask)) =
      pmfReplicate (S.count n) maskPair := by
    rw [← pmfReplicate_eq_eval_replicate, eval_maskedSample, S.pair.eval_latentSample]
    congr 1; dsimp only [maskPair, pmfMaskedSample_eq]
    congr 1; funext x; rw [eval_maskBit]; rfl
  have happrox_eq : S.maskedSamplePMF n i st = approxPair := by
    simp only [maskedSamplePMF_eq, approxPair, pmfMaskedSample_eq, S.pair.eval_sample, PMF.bind_map]
    rfl
  rw [hreal_eq, hmask_eq, Game.coe_advantage] at hadv_mask
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] at hadv_mask
  have hclose_pt (x : S.pair.Observation n × Bool) :
      |((ProbComp.eval (mask x)) true).toReal -
        (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal| ≤
      3 / (S.invEps n : ℝ) := by
    have h1 := S.approxMaskPMF_abs_sub_weight_le n i hlen x
    have h2 : |((ProbComp.eval (mask x)) true).toReal -
        weight rate (S.shiftedMargin n i st x)| ≤ 1 / (S.invEps n : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hmask_ge x))]
      linarith [hmask_le x]
    calc |((ProbComp.eval (mask x)) true).toReal -
          (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal|
        ≤ |((ProbComp.eval (mask x)) true).toReal - weight rate (S.shiftedMargin n i st x)| +
          |weight rate (S.shiftedMargin n i st x) -
            (S.approxMaskPMF n i st (S.pair.encode n x.1, x.2) true).toReal| :=
          abs_sub_le _ _ _
      _ ≤ 1 / (S.invEps n : ℝ) + 2 / (S.invEps n : ℝ) := by
          rw [abs_sub_comm (weight rate _)]; linarith
      _ = 3 / (S.invEps n : ℝ) := by ring
  have hrep_diff :
      |((pmfReplicate (S.count n) maskPair).bind testFn true).toReal -
        ((pmfReplicate (S.count n) approxPair).bind testFn true).toReal| ≤
      (S.count n : ℝ) * (3 / (S.invEps n : ℝ)) :=
    pmfReplicate_abs_sub_le (S.count n) maskPair approxPair testFn
      (pmfMaskedSample_bind_abs_sub_le _ _ _ _ _ hclose_pt)
  have hcount_eps_le :
      (S.count n : ℝ) * (3 / (S.invEps n : ℝ)) ≤
        (dyadicSize (S.count n) : ℝ) / (8 * S.inverseGap n) := by
    have h1 : (S.count n : ℝ) * (3 / (S.invEps n : ℝ)) ≤ 3 / (1024 * S.inverseGap n) := by
      rw [mul_div_assoc', div_le_div_iff₀ hE_pos (by positivity)]
      have hge1 : (1 : ℝ) ≤ (S.invRate n : ℝ) * (S.D n : ℝ) ^ 2 := by
        have h1 : 1 ≤ S.invRate n := S.invRate_pos n
        have h2 : 1 ≤ S.D n ^ 2 := Nat.pow_pos (S.D_pos n)
        exact_mod_cast Nat.mul_le_mul h1 h2
      have hcnt_le : (S.count n : ℝ) ≤ (S.count n : ℝ) + 1 := by linarith
      have hinvE : (S.invEps n : ℝ) =
          1024 * ((S.count n : ℝ) + 1) * S.inverseGap n * S.invRate n * (S.D n : ℝ) ^ 2 := by
        rw [invEps_eq]; push_cast; ring
      rw [hinvE]; nlinarith
    have hC1 : (1 : ℝ) ≤ dyadicSize (S.count n) := by exact_mod_cast dyadicSize_pos _
    calc (S.count n : ℝ) * (3 / (S.invEps n : ℝ))
        ≤ 3 / (1024 * S.inverseGap n) := h1
      _ ≤ 1 / (8 * S.inverseGap n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ ≤ (dyadicSize (S.count n) : ℝ) / (8 * S.inverseGap n) :=
          div_le_div_of_nonneg_right hC1 (by positivity)
  have happrox_gap :
      (dyadicSize (S.count n) : ℝ) * (7 / (8 * S.inverseGap n)) ≤
        |((pmfReplicate (S.count n) realPair).bind testFn true).toReal -
         ((pmfReplicate (S.count n) approxPair).bind testFn true).toReal| := by
    have htri := abs_sub_le
      ((pmfReplicate (S.count n) realPair).bind testFn true).toReal
      ((pmfReplicate (S.count n) approxPair).bind testFn true).toReal
      ((pmfReplicate (S.count n) maskPair).bind testFn true).toReal
    rw [abs_sub_comm ((pmfReplicate (S.count n) approxPair).bind testFn true).toReal] at htri
    change (dyadicSize (S.count n) : ℝ) / S.inverseGap n ≤
      |((pmfReplicate (S.count n) realPair).bind testFn true).toReal -
       ((pmfReplicate (S.count n) maskPair).bind testFn true).toReal| at hadv_mask
    have : (dyadicSize (S.count n) : ℝ) / S.inverseGap n -
        (dyadicSize (S.count n) : ℝ) / (8 * S.inverseGap n) =
        (dyadicSize (S.count n) : ℝ) * (7 / (8 * S.inverseGap n)) := by ring
    linarith
  have hval := pmfMaskedSequence_validation_gap (S.pair.joint n)
    (fun x => S.pair.encode n x.1) Prod.snd
    (fun x => S.approxMaskPMF n i st (S.pair.encode n x.1, x.2)) (S.count n) testFn
  let candDist : PMF (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) :=
    (PMF.uniformOfFintype (Fin (dyadicSize (S.count n)))).bind fun split =>
      (pmfReplicate split.val approxPair).bind fun pre =>
        (pmfReplicate (S.count n - split.val - 1) realPair).map fun suf => (split.val, (pre, suf))
  have hcand_wt (c : ℕ × List (List Bool × Bool) × List (List Bool × Bool)) :
      pmfWeightedTrial (S.pair.joint n)
        (fun x => S.approxMaskPMF n i st (S.pair.encode n x.1, x.2))
        (fun x => (pmfBitPredictor fun trial =>
          if c.1 < S.count n then testFn (c.2.1 ++ (S.pair.encode n x.1, trial) :: c.2.2)
          else PMF.pure false).map fun g => g == x.2) =
      S.weightedTrialPMF n i st (false, c) := by
    simp only [weightedTrialPMF_eq, pmfWeightedTrial_eq, S.pair.eval_sample, PMF.bind_map]
    congr 1; funext x; dsimp only [Function.comp_apply]
    congr 1; funext keep
    cases keep
    · rfl
    · have hfx : (Bool.xor false) = id := funext fun b => Bool.false_xor b
      simp only [↓reduceIte, evalCodePMF_eq, hfx, PMF.map_id, testFn]
  have hcand_bias :
      7 / (8 * S.inverseGap n) ≤
        |((candDist.bind fun c => S.weightedTrialPMF n i st (false, c)) true).toReal - 1 / 2| := by
    have hval' :
        ((pmfReplicate (S.count n) realPair).bind testFn true).toReal -
          ((pmfReplicate (S.count n) approxPair).bind testFn true).toReal =
        (dyadicSize (S.count n) : ℝ) *
          (((candDist.bind fun c => S.weightedTrialPMF n i st (false, c)) true).toReal -
            1 / 2) := by
      simpa only [hcand_wt] using hval
    rw [hval', abs_mul, abs_of_pos hC_pos] at happrox_gap
    exact le_of_mul_le_mul_left happrox_gap hC_pos
  have hsigned_mean :
      ∃ neg0 : Bool, 7 / (8 * S.inverseGap n) ≤
        ∑' c, (candDist c).toReal *
          ((S.weightedTrialPMF n i st (neg0, c) true).toReal - 1 / 2) := by
    have hsum_false :
        ((candDist.bind fun c => S.weightedTrialPMF n i st (false, c)) true).toReal - 1 / 2 =
        ∑' c, (candDist c).toReal *
          ((S.weightedTrialPMF n i st (false, c) true).toReal - 1 / 2) := by
      have hsumm1 : Summable fun c =>
          (candDist c).toReal * (S.weightedTrialPMF n i st (false, c) true).toReal :=
        Summable.of_nonneg_of_le
          (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (fun c => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Probability.PMF.toReal_apply_le_one _ _))
          candDist.summable_toReal
      rw [Probability.PMF.bind_apply_toReal_tsum]
      simp_rw [mul_sub]
      rw [hsumm1.tsum_sub (candDist.summable_toReal.mul_right (1 / 2)), tsum_mul_right,
        Probability.PMF.tsum_toReal candDist, one_mul]
    rw [hsum_false] at hcand_bias
    rcases le_abs.mp hcand_bias with hpos | hneg
    · exact ⟨false, hpos⟩
    · refine ⟨true, ?_⟩
      have hflip :
          (∑' c, (candDist c).toReal *
            ((S.weightedTrialPMF n i st (true, c) true).toReal - 1 / 2)) =
          -(∑' c, (candDist c).toReal *
            ((S.weightedTrialPMF n i st (false, c) true).toReal - 1 / 2)) := by
        rw [← tsum_neg]
        refine tsum_congr fun c => ?_
        have hf := S.weightedTrial_flip_neg n i st false c
        simp only [Bool.not_false] at hf
        rw [hf]; ring
      rw [hflip]; linarith
  obtain ⟨neg0, hneg0⟩ := hsigned_mean
  have hdisc_mass :
      (1 : ℝ) / ((4 * S.inverseGap n : ℕ) : ℝ) ≤
        ((S.signedCandPMF n i st).toOuterMeasure
          {c | 1 / 2 + 7 / (16 * S.inverseGap n) ≤
            (S.weightedTrialPMF n i st c true).toReal}).toReal := by
    have hsumm : Summable fun c =>
        (candDist c).toReal * ((S.weightedTrialPMF n i st (neg0, c) true).toReal - 1 / 2) := by
      have h1 : Summable fun c =>
          (candDist c).toReal * (S.weightedTrialPMF n i st (neg0, c) true).toReal :=
        Summable.of_nonneg_of_le
          (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (fun c => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Probability.PMF.toReal_apply_le_one _ _))
          candDist.summable_toReal
      simpa only [mul_sub] using h1.sub (candDist.summable_toReal.mul_right (1 / 2))
    have hτ : (7 : ℝ) / (16 * S.inverseGap n) < 1 / 2 := by
      have h1 : (1 : ℝ) ≤ S.inverseGap n := by exact_mod_cast S.hgap_pos n
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrm := reverse_markov_pmf candDist
      (fun c => (S.weightedTrialPMF n i st (neg0, c) true).toReal - 1 / 2)
      (fun c => by
        have h1 : (S.weightedTrialPMF n i st (neg0, c) true).toReal ≤ 1 :=
          Probability.PMF.toReal_apply_le_one _ _
        linarith)
      hneg0 hτ hsumm
    have hrm_ge : (1 : ℝ) / (2 * S.inverseGap n) ≤
        (candDist.toOuterMeasure
          {c | 1 / 2 + 7 / (16 * S.inverseGap n) ≤
            (S.weightedTrialPMF n i st (neg0, c) true).toReal}).toReal := by
      have hset :
          {c | (7 : ℝ) / (16 * S.inverseGap n) ≤
            (S.weightedTrialPMF n i st (neg0, c) true).toReal - 1 / 2} =
          {c | 1 / 2 + 7 / (16 * S.inverseGap n) ≤
            (S.weightedTrialPMF n i st (neg0, c) true).toReal} := by
        ext c; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [hset] at hrm
      refine le_trans ?_ hrm
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have hsub : 7 / (8 * (S.inverseGap n : ℝ)) - 7 / (16 * S.inverseGap n) =
          7 / (16 * S.inverseGap n) := by ring
      have hmul : 7 / (16 * (S.inverseGap n : ℝ)) * (2 * S.inverseGap n) = 7 / 8 := by
        field_simp; ring
      have hnn : (0 : ℝ) ≤ 7 / (16 * S.inverseGap n) := by positivity
      rw [hsub, hmul]
      linarith
    have hsgn_eq : S.signedCandPMF n i st =
        (PMF.uniformOfFintype Bool).bind fun neg => candDist.map fun c => (neg, c) := by
      simp only [signedCandPMF_eq, candDist, happrox_eq, PMF.map_bind, PMF.map_comp,
        S.pair.eval_sample]
      rfl
    rw [hsgn_eq, PMF.toOuterMeasure_bind_apply]
    have hterm :
        (PMF.uniformOfFintype Bool neg0 *
          (candDist.map fun c => (neg0, c)).toOuterMeasure
            {c | 1 / 2 + 7 / (16 * S.inverseGap n) ≤
              (S.weightedTrialPMF n i st c true).toReal}).toReal ≤
        (∑' neg : Bool, PMF.uniformOfFintype Bool neg *
          (candDist.map fun c => (neg, c)).toOuterMeasure
            {c | 1 / 2 + 7 / (16 * S.inverseGap n) ≤
              (S.weightedTrialPMF n i st c true).toReal}).toReal := by
      refine ENNReal.toReal_mono ?_ ?_
      · rw [← PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top
          ((tsum_le_tsum fun _ => Set.indicator_le_self _ _ _).trans_eq (PMF.tsum_coe _))
      · rw [tsum_fintype, Fintype.sum_bool]
        cases neg0
        · exact le_add_self
        · exact le_self_add
    refine le_trans ?_ hterm
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun c => (neg0, c)) ⁻¹'
          {c | 1 / 2 + 7 / (16 * S.inverseGap n) ≤ (S.weightedTrialPMF n i st c true).toReal} =
        {c | 1 / 2 + 7 / (16 * S.inverseGap n) ≤
          (S.weightedTrialPMF n i st (neg0, c) true).toReal} := rfl
    rw [hpre]
    have hdiv : (1 : ℝ) / ((4 * S.inverseGap n : ℕ) : ℝ) =
        (2 : ℝ)⁻¹ * (1 / (2 * (S.inverseGap n : ℝ))) := by push_cast; ring
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left hrm_ge (by norm_num)
  have hsb := pmfSampleBest_error_pow (S.signedCandPMF n i st) (S.weightedTrialPMF n i st)
    fallbackBoostCode n (4 * S.inverseGap n) (16 * S.inverseGap n)
    (Nat.mul_pos (by decide) (S.hgap_pos n)) (Nat.mul_pos (by decide) (S.hgap_pos n))
    (1 / 2 + 7 / (16 * S.inverseGap n)) hdisc_mass
  have hpool : (1 + ((n : ℝ) + 1) * ((4 * S.inverseGap n : ℕ) : ℝ) ^ 2) =
      1 + (S.poolSize n : ℝ) := by rw [poolSize_eq]; push_cast; ring
  rw [hpool] at hsb
  change ((S.learnPMF n i st).toOuterMeasure
    {c | ¬ (1 / 2 + 7 / (16 * S.inverseGap n) - 2 / ((16 * S.inverseGap n : ℕ) : ℝ) ≤
      (S.weightedTrialPMF n i st c true).toReal)}).toReal ≤
    (1 + (S.poolSize n : ℝ)) * (1 / 2 : ℝ) ^ n at hsb
  refine le_trans ?_ hsb
  refine Probability.PMF.toOuterMeasure_toReal_mono _ fun c hbad hgood => ?_
  exact hbad (S.correlation_of_weightedTrial_ge n i hlen hnum_pos c hgood)

end BoostSpec

end Papers.arxiv_2506_19542
