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

public import Papers.arxiv_2506_19542.PostQuantumBoostingBase
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Margin Perturbation and `PMF` Masked-Sequence Validation Bounds

This module proves the analytic boosting inequalities for randomized multi-copy voting over
quantum weak predictors (`weight_lipschitz`, `clippedProbability_lipschitz_margin`,
`shift_progress_eighth`, `eval_sampleWeight_scaled`, `eval_clippedPredict_scaled`,
`empMargin_deviation_le`, `empMargin_lip_expect_le`, `empMajority_wrong_le`) together with the
exact `PMF`-level masked-sequence validation gap (`pmfMaskedSequence_validation_gap`) for
arbitrary randomized sequence distinguishers.

## Main definitions

* `Papers.arxiv_2506_19542.pmfMaskBit`, `pmfMaskedSample`, `pmfBitPredictor`,
  `pmfWeightedTrial`, `pmfReplicate`: `PMF`-level masking, bit-prediction, weighted trial, and
  independent list replication operators.

## Main results

* `Papers.arxiv_2506_19542.shift_progress_eighth`: shifted-threshold potential progress using
  the `1 / 8`-margin event compatible with empirical multi-copy voting.
* `Papers.arxiv_2506_19542.empMargin_deviation_le`, `empMargin_lip_expect_le`,
  `empMajority_wrong_le`: Hoeffding concentration and Lipschitz expectation approximation for
  `K`-copy empirical margins.
* `Papers.arxiv_2506_19542.pmfMaskedSequence_validation_gap`: exact transfer from a sequence
  distinguishing gap to weighted validation bias for arbitrary randomized `PMF` tests and masks.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.Boosting BitString
open Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Analytic Boosting Perturbation & Potential Inequalities -/

/-- `Boosting.weight rate` is `rate`-Lipschitz for `0 ≤ rate`. -/
theorem weight_lipschitz {rate : ℝ} (hrate : 0 ≤ rate) (x y : ℝ) :
    |weight rate x - weight rate y| ≤ rate * |x - y| := by
  have hmin := abs_min_sub_min_le_max (1 : ℝ) (max 0 (1 - rate * x)) 1 (max 0 (1 - rate * y))
  have hmax := abs_max_sub_max_le_max (0 : ℝ) (1 - rate * x) 0 (1 - rate * y)
  have hmaxabs (z : ℝ) : max (0 : ℝ) |z| = |z| := max_eq_right (abs_nonneg z)
  simp only [sub_self, abs_zero, hmaxabs] at hmin hmax
  calc |weight rate x - weight rate y|
      ≤ |(1 - rate * x) - (1 - rate * y)| := hmin.trans hmax
    _ = |rate * (y - x)| := by ring_nf
    _ = rate * |x - y| := by rw [abs_mul, abs_of_nonneg hrate, abs_sub_comm]

/-- `Boosting.clippedProbability slope` is `|slope| / 2`-Lipschitz in the margin. -/
theorem clippedProbability_lipschitz_margin (slope x y : ℝ) :
    |clippedProbability slope x - clippedProbability slope y| ≤ |slope| * |x - y| / 2 := by
  have hmin := abs_min_sub_min_le_max (1 : ℝ) (max 0 ((1 + slope * x) / 2))
    1 (max 0 ((1 + slope * y) / 2))
  have hmax := abs_max_sub_max_le_max (0 : ℝ) ((1 + slope * x) / 2) 0 ((1 + slope * y) / 2)
  have hmaxabs (z : ℝ) : max (0 : ℝ) |z| = |z| := max_eq_right (abs_nonneg z)
  simp only [sub_self, abs_zero, hmaxabs] at hmin hmax
  calc |clippedProbability slope x - clippedProbability slope y|
      ≤ |(1 + slope * x) / 2 - (1 + slope * y) / 2| := hmin.trans hmax
    _ = |slope * (x - y) / 2| := by ring_nf
    _ = |slope| * |x - y| / 2 := by rw [abs_div, abs_mul]; norm_num

/-- At margin `≤ 1 / 8` (with `0 < rate ≤ 1 / 2`), a unit threshold increase costs at most
`weight rate margin + rate / 8`. -/
theorem potential_sub_one_le_eighth {rate margin : ℝ} (hrate : 0 < rate) (hrate_le : rate ≤ 1 / 2)
    (hm : margin ≤ 1 / 8) :
    potential rate (margin - 1) ≤ potential rate margin + weight rate margin + rate / 8 := by
  by_cases h0 : margin ≤ 0
  · rw [potential_sub_one_of_nonpos rate h0, weight_of_nonpos hrate.le h0]
    linarith
  · push Not at h0
    have hrm : rate * margin ≤ 1 / 16 := by nlinarith
    have hm1 : margin - 1 ≤ 0 := by linarith
    have hpot_sub : potential rate (margin - 1) = 1 / (2 * rate) - (margin - 1) :=
      potential_of_nonpos rate hm1
    have hpot : potential rate margin = (1 - rate * margin) ^ 2 / (2 * rate) := by
      unfold potential
      rw [ite_eq_right (not_le.mpr h0), max_eq_right (by linarith)]
    have hw : weight rate margin = 1 - rate * margin := by
      unfold Boosting.weight
      rw [max_eq_right (by linarith), min_eq_right (by nlinarith)]
    rw [hpot_sub, hpot, hw]
    have hdiff :
        (1 / (2 * rate) - (margin - 1)) - ((1 - rate * margin) ^ 2 / (2 * rate) +
          (1 - rate * margin)) = rate * margin - rate * margin ^ 2 / 2 := by
      field_simp; ring
    have hsq : 0 ≤ rate * margin ^ 2 / 2 := by positivity
    nlinarith

/-- Shifted-threshold progress when `Pr[margin ≤ 1 / 8] ≥ 3 * δ / 8` and `rate = γ * δ ≤ 1 / 2`. -/
theorem shift_progress_eighth {α : Type*} [Fintype α] (source : PMF α) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hrate_le : γ * δ ≤ 1 / 2) (margin : α → ℝ)
    (hguard : density source (γ * δ) margin ≤ δ * (1 + γ * δ / 16))
    (hbelow : 3 * δ / 8 ≤ (source.toOuterMeasure {x | margin x ≤ 1 / 8}).toReal) :
    averagePotential source (γ * δ) (fun x => margin x - 1) ≤
      averagePotential source (γ * δ) margin + δ + γ * δ / 2 - 5 * γ * δ ^ 2 / 64 := by
  classical
  let rate := γ * δ
  have hrate : 0 < rate := mul_pos hγ hδ
  let small (x : α) : ℝ := if margin x ≤ 1 / 8 then 1 else 0
  have hsmall : (∑ x, (source x).toReal * small x) =
      (source.toOuterMeasure {x | margin x ≤ 1 / 8}).toReal := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ => by
        rw [Set.indicator_apply]; split_ifs
        · exact source.apply_ne_top x
        · exact ENNReal.zero_ne_top)]
    simp [small, Set.indicator_apply, apply_ite]
  have hpoint (x : α) : potential rate (margin x - 1) ≤
      potential rate (margin x) + weight rate (margin x) +
        (1 / 2 - 3 * small x / 8) * rate := by
    by_cases hx : margin x ≤ 1 / 8
    · have h := potential_sub_one_le_eighth hrate hrate_le hx
      simp only [small, hx, ↓reduceIte]; linarith
    · have h := potential_sub_one_le hrate (margin x)
      simp only [small, hx, ↓reduceIte]; linarith
  have hsum :
      averagePotential source rate (fun x => margin x - 1) ≤
      averagePotential source rate margin + density source rate margin +
        (1 / 2 - 3 * (source.toOuterMeasure {x | margin x ≤ 1 / 8}).toReal / 8) * rate := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_left (hpoint x) (ENNReal.toReal_nonneg (a := source x))
    have hrhs :
        (∑ x : α, (source x).toReal * (potential rate (margin x) + weight rate (margin x) +
          (1 / 2 - 3 * small x / 8) * rate)) =
        averagePotential source rate margin + density source rate margin +
          (1 / 2 - 3 * (source.toOuterMeasure {x | margin x ≤ 1 / 8}).toReal / 8) * rate := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : (∑ x : α, (source x).toReal * ((1 / 2 - 3 * small x / 8) * rate)) =
          (1 / 2 - 3 * (source.toOuterMeasure {x | margin x ≤ 1 / 8}).toReal / 8) * rate := by
        calc _ = ∑ x : α, ((1 / 2 * rate) * (source x).toReal -
                (3 * rate / 8) * ((source x).toReal * small x)) := by
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = (1 / 2 * rate) * (∑ x : α, (source x).toReal) -
                (3 * rate / 8) * (∑ x : α, (source x).toReal * small x) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = _ := by rw [sum_toReal, hsmall]; ring
      rw [h1]; rfl
    exact hle.trans_eq hrhs
  have hmul : 3 * δ / 8 * rate ≤
      (source.toOuterMeasure {x | margin x ≤ 1 / 8}).toReal * rate :=
    mul_le_mul_of_nonneg_right hbelow hrate.le
  dsimp only [rate] at hsum hmul
  linarith

/-- Exact dyadic scaling identity: when `K = dyadicSize a` and `D = dyadicSize b`,
`dyadicSize (K * D) = 2 * K * D`. -/
theorem dyadicSize_mul_dyadicSize (a b : ℕ) :
    dyadicSize (dyadicSize a * dyadicSize b) = 2 * dyadicSize a * dyadicSize b := by
  unfold dyadicSize
  rw [← pow_add, Nat.log_pow (by decide : 1 < 2), pow_succ', pow_add, mul_assoc]

/-- Exact weight identity for `K`-copy empirical votes with power-of-two `K = dyadicSize kBound`. -/
theorem eval_sampleWeight_scaled (kBound rateBound threshold : ℕ) (votes : List Bool)
    (truth : Bool) :
    (ProbComp.eval (sampleWeight (dyadicSize kBound * dyadicSize rateBound) 2
      (threshold * dyadicSize kBound) votes truth) true).toReal =
    weight (1 / dyadicSize rateBound)
      (listVoteMargin votes truth / dyadicSize kBound - threshold) := by
  rw [eval_sampleWeight_true, dyadicSize_mul_dyadicSize]
  have hK : (0 : ℝ) < dyadicSize kBound := Nat.cast_pos.mpr (dyadicSize_pos kBound)
  have hD : (0 : ℝ) < dyadicSize rateBound := Nat.cast_pos.mpr (dyadicSize_pos rateBound)
  unfold Boosting.weight
  congr 2
  push_cast
  field_simp

/-- Exact clipped-prediction identity for `K`-copy empirical votes with power-of-two `K`. -/
theorem eval_clippedPredict_scaled (kBound precBound slopeNum : ℕ) (votes : List Bool)
    (truth : Bool) :
    (ProbComp.eval (clippedPredict (dyadicSize kBound * dyadicSize precBound) (2 * slopeNum)
      votes) truth).toReal =
    clippedProbability (slopeNum / dyadicSize precBound)
      (listVoteMargin votes truth / dyadicSize kBound) := by
  rw [eval_clippedPredict_correct, dyadicSize_mul_dyadicSize]
  have hK : (0 : ℝ) < dyadicSize kBound := Nat.cast_pos.mpr (dyadicSize_pos kBound)
  have hP : (0 : ℝ) < dyadicSize precBound := Nat.cast_pos.mpr (dyadicSize_pos precBound)
  unfold clippedProbability
  congr 2
  push_cast
  field_simp

/-- Concentration of the `K`-copy empirical vote margin around the analytic margin
`∑ j : Fin t, (2 * Pr[votes_j = truth] - 1)` when `K ≥ 4 * (t + 1) * invEps ^ 3`. -/
theorem empMargin_deviation_le {t K invEps : ℕ} (hK : 0 < K) (hEps : 0 < invEps)
    (hK_ge : 4 * (t + 1) * invEps ^ 3 ≤ K)
    (p : Fin t → PMF Bool) (truth : Bool) :
    let dist : PMF (Fin (t * K) → Bool) :=
      Probability.PMF.pi fun idx : Fin (t * K) =>
        p ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩
    let mean : ℝ := ∑ j : Fin t, (2 * (p j truth).toReal - 1)
    (dist.toOuterMeasure {f | (1 : ℝ) / invEps ≤
      |listVoteMargin (List.ofFn f) truth / K - mean|}).toReal ≤ (1 : ℝ) / invEps := by
  intro dist mean
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : (dist.toOuterMeasure {f | (1 : ℝ) / invEps ≤
        |listVoteMargin (List.ofFn f) truth / K - mean|}).toReal = 0 := by
      have hset : {f : Fin (0 * K) → Bool | (1 : ℝ) / invEps ≤
          |listVoteMargin (List.ofFn f) truth / K - mean|} = ∅ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hnil : List.ofFn f = [] := by simp
        simp only [hnil, listVoteMargin_nil, zero_div, mean, Finset.univ_eq_empty,
          Finset.sum_empty, sub_self, abs_zero]
        positivity
      rw [hset]; simp
    rw [h0]; positivity
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have heR : (0 : ℝ) < invEps := Nat.cast_pos.mpr hEps
  let score (_ : Fin (t * K)) (b : Bool) : ℝ := if b = truth then 1 else 0
  have hcount_sum (f : Fin (t * K) → Bool) :
      ((List.ofFn f).count truth : ℝ) = ∑ i : Fin (t * K), score i (f i) := by
    have hnat : (List.ofFn f).count truth =
        ∑ i : Fin (t * K), (if f i = truth then 1 else 0) := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      have h1 : ∀ l : List Bool, (l.filter (· == truth)).length =
          (l.map fun b => if b = truth then 1 else 0).sum := by
        intro l; induction l with
        | nil => simp
        | cons b bs ih =>
          by_cases hb : b = truth <;> simp [hb, ih, add_comm]
      rw [h1, List.map_ofFn, List.sum_ofFn]; rfl
    rw [hnat]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : f i = truth <;> simp [score, hi]
  have hmean_score :
      (∑ idx : Fin (t * K), ∑ b : Bool,
        (p ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩ b).toReal *
          score idx b) =
      (K : ℝ) * ∑ j : Fin t, (p j truth).toReal := by
    have hinner (idx : Fin (t * K)) :
        (∑ b : Bool,
          (p ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩ b).toReal *
            score idx b) =
        (p ⟨idx.val / K,
          Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩ truth).toReal := by
      cases truth <;> simp [score]
    simp_rw [hinner]
    let e : Fin t × Fin K ≃ Fin (t * K) := finProdFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hdiv (j : Fin t) (r : Fin K) : (e (j, r)).val / K = j.val := by
      change (r.val + K * j.val) / K = j.val
      rw [add_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt r.isLt, add_zero]
    simp_rw [hdiv]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hhoeff := Probability.PMF.pi_sum_abs_sub_mean_ge
    (fun idx : Fin (t * K) =>
      p ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩)
    score (bound := 1) (ε := (K : ℝ) / (2 * invEps)) (by norm_num)
    (fun _ b _ => by dsimp only [score]; split_ifs <;> norm_num) (by positivity)
  have hset :
      {f : Fin (t * K) → Bool | (1 : ℝ) / invEps ≤
        |listVoteMargin (List.ofFn f) truth / K - mean|} =
      {f : Fin (t * K) → Bool | (K : ℝ) / (2 * invEps) ≤
        |(∑ idx : Fin (t * K), score idx (f idx)) -
          ∑ idx : Fin (t * K), ∑ b : Bool,
            (p ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩ b).toReal *
              score idx b|} := by
    ext f
    simp only [Set.mem_ofPred_eq, listVoteMargin, List.length_ofFn, hcount_sum, hmean_score, mean]
    have hmean_rewrite :
        (∑ j : Fin t, (2 * (p j truth).toReal - 1)) =
        2 * (∑ j : Fin t, (p j truth).toReal) - t := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hmean_rewrite]
    have hdiff :
        (2 * (∑ idx : Fin (t * K), score idx (f idx)) - ((t * K : ℕ) : ℝ)) / K -
          (2 * (∑ j : Fin t, (p j truth).toReal) - t) =
        2 / K * ((∑ idx : Fin (t * K), score idx (f idx)) -
          K * ∑ j : Fin t, (p j truth).toReal) := by
      push_cast; field_simp; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / K)]
    constructor <;> intro h
    · have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ K / 2)
      have h2 : (K : ℝ) / 2 * (2 / K) = 1 := by field_simp
      have h3 : (K : ℝ) / 2 * (1 / invEps) = K / (2 * invEps) := by ring
      linarith [show K / 2 * (2 / K * |∑ idx, score idx (f idx) -
        K * ∑ j, (p j truth).toReal|) =
        |∑ idx, score idx (f idx) - K * ∑ j, (p j truth).toReal| by rw [← mul_assoc, h2, one_mul]]
    · have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 / K)
      have h2 : (2 : ℝ) / K * (K / (2 * invEps)) = 1 / invEps := by field_simp
      linarith
  rw [hset]
  refine hhoeff.trans ?_
  have hexp_arg :
      -2 * ((K : ℝ) / (2 * invEps)) ^ 2 / ((Fintype.card (Fin (t * K)) : ℝ) * 1 ^ 2) =
      -((K : ℝ) / (2 * t * invEps ^ 2)) := by
    simp only [Fintype.card_fin, one_pow, mul_one, Nat.cast_mul]
    field_simp
  rw [hexp_arg]
  have hge_u : 2 * (invEps : ℝ) ≤ (K : ℝ) / (2 * t * invEps ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hK_real : 4 * ((t : ℝ) + 1) * (invEps : ℝ) ^ 3 ≤ K := by exact_mod_cast hK_ge
    nlinarith [sq_nonneg (invEps : ℝ)]
  have hexp_le : Real.exp (-((K : ℝ) / (2 * t * invEps ^ 2))) ≤ 1 / (2 * invEps) := by
    calc Real.exp (-((K : ℝ) / (2 * t * invEps ^ 2)))
        ≤ Real.exp (-(2 * invEps)) := Real.exp_le_exp.mpr (neg_le_neg hge_u)
      _ = (Real.exp (2 * invEps))⁻¹ := Real.exp_neg _
      _ ≤ (2 * (invEps : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (Real.add_one_le_exp (2 * invEps))
      _ ≤ (2 * (invEps : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 1 / (2 * invEps) := one_div _ |>.symm
  calc 2 * Real.exp (-((K : ℝ) / (2 * t * invEps ^ 2)))
      ≤ 2 * (1 / (2 * invEps)) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 1 / invEps := by field_simp

/-- Expectation approximation for a `[0, 1]`-bounded `L`-Lipschitz function of the `K`-copy
empirical margin. -/
theorem empMargin_lip_expect_le {t K invEps : ℕ} (hK : 0 < K) (hEps : 0 < invEps)
    (hK_ge : 4 * (t + 1) * invEps ^ 3 ≤ K) (p : Fin t → PMF Bool) (truth : Bool)
    (F : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) (hF01 : ∀ x, F x ∈ Set.Icc 0 1)
    (hFlip : ∀ x y, |F x - F y| ≤ L * |x - y|) :
    let dist : PMF (Fin (t * K) → Bool) :=
      Probability.PMF.pi fun idx : Fin (t * K) =>
        p ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩
    let mean : ℝ := ∑ j : Fin t, (2 * (p j truth).toReal - 1)
    |(∑ f : Fin (t * K) → Bool, (dist f).toReal * F (listVoteMargin (List.ofFn f) truth / K)) -
      F mean| ≤ (L + 1) / invEps := by
  classical
  intro dist mean
  have hdev := empMargin_deviation_le hK hEps hK_ge p truth
  let bad : Set (Fin (t * K) → Bool) :=
    {f | (1 : ℝ) / invEps ≤ |listVoteMargin (List.ofFn f) truth / K - mean|}
  have hsub :
      (∑ f, (dist f).toReal * F (listVoteMargin (List.ofFn f) truth / K)) - F mean =
      ∑ f, (dist f).toReal * (F (listVoteMargin (List.ofFn f) truth / K) - F mean) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  rw [hsub]
  calc |∑ f, (dist f).toReal * (F (listVoteMargin (List.ofFn f) truth / K) - F mean)|
      ≤ ∑ f, |(dist f).toReal * (F (listVoteMargin (List.ofFn f) truth / K) - F mean)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ f, (dist f).toReal * |F (listVoteMargin (List.ofFn f) truth / K) - F mean| := by
        refine Finset.sum_congr rfl fun f _ => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ f, (dist f).toReal * (L * (1 / invEps) + if f ∈ bad then 1 else 0) := by
        refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hf : f ∈ bad
        · simp only [hf, ↓reduceIte]
          have h1 : |F (listVoteMargin (List.ofFn f) truth / K) - F mean| ≤ 1 := by
            rw [abs_le]
            have ha := hF01 (listVoteMargin (List.ofFn f) truth / K)
            have hb := hF01 mean
            constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
          linarith [mul_nonneg hL (by positivity : (0 : ℝ) ≤ 1 / invEps)]
        · simp only [hf, ↓reduceIte, add_zero]
          have hlt : |listVoteMargin (List.ofFn f) truth / K - mean| < 1 / invEps :=
            lt_of_not_ge hf
          exact (hFlip _ _).trans (mul_le_mul_of_nonneg_left hlt.le hL)
    _ = L * (1 / invEps) + (dist.toOuterMeasure bad).toReal := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
        congr 1
        rw [PMF.toOuterMeasure_apply_fintype,
          ENNReal.toReal_sum (fun f _ => by
            rw [Set.indicator_apply]; split_ifs
            · exact dist.apply_ne_top f
            · exact ENNReal.zero_ne_top)]
        simp [Set.indicator_apply, apply_ite]
    _ ≤ L * (1 / invEps) + 1 / invEps := add_le_add le_rfl hdev
    _ = (L + 1) / invEps := by ring

/-- When `mean > 1 / 8`, the `K`-copy empirical majority errs with probability `≤ 1 / invEps`. -/
theorem empMajority_wrong_le {t K invEps : ℕ} (hK : 0 < K) (hEps : 8 ≤ invEps)
    (hK_ge : 4 * (t + 1) * invEps ^ 3 ≤ K) (p : Fin t → PMF Bool) (truth : Bool)
    (hgt : (1 : ℝ) / 8 < ∑ j : Fin t, (2 * (p j truth).toReal - 1)) :
    let dist : PMF (Fin (t * K) → Bool) :=
      Probability.PMF.pi fun idx : Fin (t * K) =>
        p ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm t K ▸ idx.isLt)⟩
    (dist.toOuterMeasure {f | listStrictMajority (List.ofFn f) ≠ truth}).toReal ≤
      (1 : ℝ) / invEps := by
  intro dist
  have hdev := empMargin_deviation_le hK (by omega : 0 < invEps) hK_ge p truth
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ fun f hne => ?_).trans hdev
  have hnonpos : listVoteMargin (List.ofFn f) truth ≤ 0 := by
    by_contra hpos
    exact hne (listStrictMajority_eq_of_pos (lt_of_not_ge hpos))
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdiv_nonpos : listVoteMargin (List.ofFn f) truth / K ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnonpos hKR.le
  have heps_le : (1 : ℝ) / invEps ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hEps
  have habs : (1 : ℝ) / 8 ≤ |listVoteMargin (List.ofFn f) truth / K -
      ∑ j : Fin t, (2 * (p j truth).toReal - 1)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact heps_le.trans habs

/-! ### Randomized `PMF` Masked-Sequence Validation Gap -/

/-- `PMF`-level label randomization mask. -/
@[expose] noncomputable def pmfMaskBit (mask : PMF Bool) (truth : Bool) : PMF Bool :=
  mask.bind fun replace => if replace then PMF.uniformOfFintype Bool else PMF.pure truth

/-- Distribution expansion of `pmfMaskBit`. -/
theorem pmfMaskBit_eq (mask : PMF Bool) (truth : Bool) :
    pmfMaskBit mask truth =
      mask.bind fun replace => if replace then PMF.uniformOfFintype Bool else PMF.pure truth := rfl

/-- Exact output probability of `pmfMaskBit`. -/
theorem pmfMaskBit_apply (mask : PMF Bool) (truth bit : Bool) :
    (pmfMaskBit mask truth bit).toReal =
      if bit = truth then 1 - (mask true).toReal / 2 else (mask true).toReal / 2 := by
  have hmass := Probability.PMF.toReal_true_add_toReal_false mask
  rw [pmfMaskBit, Probability.PMF.bind_apply_toReal]
  cases truth <;> cases bit <;>
    norm_num [Fintype.sum_bool, PMF.uniformOfFintype_apply, PMF.pure_apply] <;> linarith

/-- `PMF`-level masked sample distribution. -/
@[expose] noncomputable def pmfMaskedSample {α β : Type} (source : PMF α) (observe : α → β)
    (truth : α → Bool) (mask : α → PMF Bool) : PMF (β × Bool) :=
  source.bind fun x => (pmfMaskBit (mask x) (truth x)).map (observe x, ·)

/-- Distribution expansion of `pmfMaskedSample`. -/
theorem pmfMaskedSample_eq {α β : Type} (source : PMF α) (observe : α → β)
    (truth : α → Bool) (mask : α → PMF Bool) :
    pmfMaskedSample source observe truth mask =
      source.bind fun x => (pmfMaskBit (mask x) (truth x)).map (observe x, ·) := rfl

/-- `PMF`-level bit predictor from a randomized Boolean test `t : Bool → PMF Bool`. -/
@[expose] noncomputable def pmfBitPredictor (t : Bool → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype Bool).bind fun trial =>
    (t trial).map fun out => if out then trial else !trial

/-- Distribution expansion of `pmfBitPredictor`. -/
theorem pmfBitPredictor_eq (t : Bool → PMF Bool) :
    pmfBitPredictor t =
      (PMF.uniformOfFintype Bool).bind fun trial =>
        (t trial).map fun out => if out then trial else !trial := rfl

/-- `PMF`-level weighted validation trial. -/
@[expose] noncomputable def pmfWeightedTrial {α : Type} (source : PMF α) (mask : α → PMF Bool)
    (hit : α → PMF Bool) : PMF Bool :=
  source.bind fun x =>
    (mask x).bind fun keep => if keep then hit x else PMF.uniformOfFintype Bool

/-- Distribution expansion of `pmfWeightedTrial`. -/
theorem pmfWeightedTrial_eq {α : Type} (source : PMF α) (mask : α → PMF Bool)
    (hit : α → PMF Bool) :
    pmfWeightedTrial source mask hit =
      source.bind fun x =>
        (mask x).bind fun keep => if keep then hit x else PMF.uniformOfFintype Bool := rfl

/-- Exact acceptance probability of `pmfWeightedTrial`. -/
theorem pmfWeightedTrial_true {α : Type} [Fintype α] (source : PMF α) (mask : α → PMF Bool)
    (hit : α → PMF Bool) :
    (pmfWeightedTrial source mask hit true).toReal =
      1 / 2 + ∑ x : α, (source x).toReal * (mask x true).toReal * ((hit x true).toReal -
        1 / 2) := by
  rw [pmfWeightedTrial, Probability.PMF.bind_apply_toReal]
  have hpt (x : α) :
      (((mask x).bind fun keep => if keep then hit x else PMF.uniformOfFintype Bool) true).toReal =
        1 / 2 + (mask x true).toReal * ((hit x true).toReal - 1 / 2) := by
    rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    have hm := Probability.PMF.toReal_true_add_toReal_false (mask x)
    simp only [↓reduceIte, Bool.false_eq_true, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num; linarith
  simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
    ← mul_assoc]

/-- Prediction bias of `pmfBitPredictor`. -/
theorem pmfBitPredictor_bias (t : Bool → PMF Bool) (truth : Bool) :
    (((pmfBitPredictor t).map fun g => g == truth) true).toReal - 1 / 2 =
      ((t truth true).toReal - (t (!truth) true).toReal) / 2 := by
  rw [pmfBitPredictor, PMF.map_bind, Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  have h1 (trial : Bool) :
      (((t trial).map fun out => (if out then trial else !trial) == truth) true).toReal =
        if trial = truth then (t trial true).toReal else 1 - (t trial true).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have hm := Probability.PMF.toReal_true_add_toReal_false (t trial)
    cases trial <;> cases truth <;> simp <;> linarith
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
  rw [show ((t true).map (fun out => if out = true then true else !true)).map (· == truth) =
      (t true).map fun out => (if out = true then true else !true) == truth from PMF.map_comp _ _ _,
    show ((t false).map (fun out => if out = true then false else !false)).map (· == truth) =
      (t false).map fun out => (if out =
        true then false else !false) == truth from PMF.map_comp _ _ _,
    h1 true, h1 false]
  cases truth <;> simp <;> ring

/-- Single-bit masking distinguishing gap equals mask mass times `pmfBitPredictor` bias. -/
theorem pmfMaskBit_gap (t : Bool → PMF Bool) (mask : PMF Bool) (truth : Bool) :
    (t truth true).toReal - ((pmfMaskBit mask truth).bind t true).toReal =
      (mask true).toReal * ((((pmfBitPredictor t).map fun g => g == truth) true).toReal -
        1 / 2) := by
  rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool, pmfMaskBit_apply, pmfMaskBit_apply,
    pmfBitPredictor_bias]
  cases truth <;> simp <;> ring

/-- `PMF`-level `k`-fold independent list replication. -/
@[expose] noncomputable def pmfReplicate {α : Type} (k : ℕ) (p : PMF α) : PMF (List α) :=
  (finPi fun _ : Fin k => p).map List.ofFn

/-- Product-distribution formula for `pmfReplicate`. -/
theorem pmfReplicate_eq_finPi {α : Type} (k : ℕ) (p : PMF α) :
    pmfReplicate k p = (finPi fun _ : Fin k => p).map List.ofFn := rfl

/-- Zero-length `pmfReplicate`. -/
theorem pmfReplicate_zero {α : Type} (p : PMF α) : pmfReplicate 0 p = PMF.pure [] := by
  simp [pmfReplicate, finPi_zero]

/-- Cons-unfolding of `pmfReplicate`. -/
theorem pmfReplicate_succ {α : Type} (k : ℕ) (p : PMF α) :
    pmfReplicate (k + 1) p = p.bind fun a => (pmfReplicate k p).map (a :: ·) := by
  classical
  unfold pmfReplicate
  have hhead :
      finPi (fun _ : Fin (k + 1) => p) =
      p.bind fun a => (finPi fun _ : Fin k => p).map fun f => Fin.cons a f := by
    ext g
    rw [finPi_apply, PMF.bind_apply]
    have hinner (a : α) :
        ((finPi fun _ : Fin k => p).map fun f => Fin.cons a f) g =
          if g 0 = a then ∏ i : Fin k, p (g i.succ) else 0 := by
      rw [PMF.map_apply]
      by_cases ha : g 0 = a
      · rw [ite_eq_left ha, tsum_eq_single (fun i : Fin k => g i.succ)]
        · have heq : g = Fin.cons a (fun i => g i.succ) := by
            funext i; refine Fin.cases ?_ (fun _ => rfl) i; exact ha
          rw [ite_eq_left heq, finPi_apply]
        · intro f hf; rw [ite_eq_right]; intro heq
          apply hf; funext i; have := congrFun heq i.succ; simpa using this.symm
      · rw [ite_eq_right ha, tsum_eq_zero_iff]; intro f
        rw [ite_eq_right]; intro heq
        exact ha (by simpa using congrFun heq 0)
    simp_rw [hinner]
    rw [tsum_eq_single (g 0) (fun a ha => by simp [Ne.symm ha]), ite_eq_left rfl,
      Fin.prod_univ_succ]
  rw [hhead, PMF.map_bind]
  congr 1; funext a
  rw [PMF.map_comp, PMF.map_comp]
  congr 1; funext f
  simp [Function.comp_apply, List.ofFn_succ]

/-- Snoc-unfolding of `pmfReplicate`. -/
theorem pmfReplicate_snoc {α : Type} (k : ℕ) (p : PMF α) :
    pmfReplicate (k + 1) p = (pmfReplicate k p).bind fun l => p.map fun a => l ++ [a] := by
  simp only [pmfReplicate, finPi_succ, PMF.map_bind, PMF.bind_map]
  congr 1; funext f
  rw [PMF.map_comp]
  congr 1; funext a
  dsimp only [Function.comp_apply]
  rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append]
  congr 2; funext i; exact Fin.snoc_castSucc (α := fun _ => α) a f i

/-- `pmfReplicate` agrees with `ProbComp.eval (OracleComp.replicate k p)`. -/
theorem pmfReplicate_eq_eval_replicate {α : Type} (k : ℕ) (p : ProbComp α) :
    pmfReplicate k (ProbComp.eval p) = ProbComp.eval (OracleComp.replicate k p) := by
  induction k with
  | zero => simp [pmfReplicate_zero, OracleComp.replicate]
  | succ k ih =>
    rw [pmfReplicate_succ, ih, OracleComp.replicate_succ, ProbComp.eval_bind]
    congr 1; funext a; rw [ProbComp.eval_map]

/-- Pointwise distinguishing bound scales linearly over `count` independent samples. -/
theorem pmfReplicate_abs_sub_le {α : Type} (count : ℕ) (p q : PMF α)
    (test : List α → PMF Bool) {ε : ℝ}
    (hclose : ∀ t : α → PMF Bool, |(p.bind t true).toReal - (q.bind t true).toReal| ≤ ε) :
    |((pmfReplicate count p).bind test true).toReal -
      ((pmfReplicate count q).bind test true).toReal| ≤ count * ε := by
  let H (i : ℕ) : PMF (List α) :=
    (pmfReplicate i q).bind fun pre => (pmfReplicate (count - i) p).map (pre ++ ·)
  have hH0 : H 0 = pmfReplicate count p := by
    simp only [H, pmfReplicate_zero, PMF.pure_bind, List.nil_append, Nat.sub_zero]
    exact PMF.map_id _
  have hHc : H count = pmfReplicate count q := by
    simp [H, pmfReplicate_zero]
  have hstep (i : ℕ) (hi : i < count) :
      |((H i).bind test true).toReal - ((H (i + 1)).bind test true).toReal| ≤ ε := by
    let t (x : α) : PMF Bool :=
      (pmfReplicate i q).bind fun pre =>
        (pmfReplicate (count - i - 1) p).bind fun suf => test (pre ++ x :: suf)
    have hL : (H i).bind test = p.bind t := by
      dsimp only [H, t]
      have hsub : count - i = (count - i - 1) + 1 := by omega
      conv_lhs => rw [hsub, pmfReplicate_succ]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
      rw [PMF.bind_comm]
      congr 1
    have hR : (H (i + 1)).bind test = q.bind t := by
      dsimp only [H, t]
      rw [pmfReplicate_snoc, Nat.sub_sub]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_apply]
      rw [PMF.bind_comm]
      congr 1; funext x
      congr 1; funext pre
      congr 1; funext suf
      simp [List.append_assoc]
    rw [hL, hR]; exact hclose t
  have htele : ∀ k ≤ count,
      |((H 0).bind test true).toReal - ((H k).bind test true).toReal| ≤ k * ε := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      have htri :
          |((H 0).bind test true).toReal - ((H (k + 1)).bind test true).toReal| ≤
          |((H 0).bind test true).toReal - ((H k).bind test true).toReal| +
          |((H k).bind test true).toReal - ((H (k + 1)).bind test true).toReal| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (((H 0).bind test true).toReal - ((H k).bind test true).toReal)
          (((H k).bind test true).toReal - ((H (k + 1)).bind test true).toReal)
      push_cast; linarith
  simpa [hH0, hHc] using htele count le_rfl

/-- Exact `PMF`-level masked-sequence validation gap for any randomized sequence distinguisher
`test : List (β × Bool) → PMF Bool` and any randomized mask `mask : α → PMF Bool`. -/
theorem pmfMaskedSequence_validation_gap {α β : Type} [Finite α]
    (source : PMF α) (observe : α → β) (truth : α → Bool) (mask : α → PMF Bool)
    (count : ℕ) (test : List (β × Bool) → PMF Bool) :
    let real : PMF (β × Bool) := source.map fun x => (observe x, truth x)
    let masked : PMF (β × Bool) := pmfMaskedSample source observe truth mask
    let candDist : PMF (ℕ × List (β × Bool) × List (β × Bool)) :=
      (PMF.uniformOfFintype (Fin (dyadicSize count))).bind fun split =>
        (pmfReplicate split.val masked).bind fun pre =>
          (pmfReplicate (count - split.val - 1) real).map fun suf => (split.val, (pre, suf))
    let evalCand (c : ℕ × List (β × Bool) × List (β × Bool)) (obs : β) : PMF Bool :=
      pmfBitPredictor fun trial =>
        if c.1 < count then test (c.2.1 ++ (obs, trial) :: c.2.2) else PMF.pure false
    ((pmfReplicate count real).bind test true).toReal -
      ((pmfReplicate count masked).bind test true).toReal =
    (dyadicSize count : ℝ) *
      ((((candDist.bind fun c =>
        pmfWeightedTrial source mask fun x =>
          (evalCand c (observe x)).map fun g => g == truth x) true).toReal) - 1 / 2) := by
  have : Fintype α := Fintype.ofFinite α
  intro real masked candDist evalCand
  let H (i : ℕ) : PMF (List (β × Bool)) :=
    (pmfReplicate i masked).bind fun pre => (pmfReplicate (count - i) real).map (pre ++ ·)
  have hH0 : H 0 = pmfReplicate count real := by
    simp only [H, pmfReplicate_zero, PMF.pure_bind, List.nil_append, Nat.sub_zero]
    exact PMF.map_id _
  have hHc : H count = pmfReplicate count masked := by simp [H, pmfReplicate_zero]
  have hD_pos : (0 : ℝ) < dyadicSize count := Nat.cast_pos.mpr (dyadicSize_pos count)
  have hstep_gap (i : ℕ) (hi : i < count) :
      ((H i).bind test true).toReal - ((H (i + 1)).bind test true).toReal =
      (((pmfReplicate i masked).bind fun pre =>
        (pmfReplicate (count - i - 1) real).bind fun suf =>
          pmfWeightedTrial source mask fun x =>
            (evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true).toReal -
        1 / 2 := by
    have hL : (H i).bind test =
        (pmfReplicate i masked).bind fun pre =>
          (pmfReplicate (count - i - 1) real).bind fun suf =>
            source.bind fun x => test (pre ++ (observe x, truth x) :: suf) := by
      dsimp only [H]
      have hsub : count - i = (count - i - 1) + 1 := by omega
      conv_lhs => rw [hsub, pmfReplicate_succ]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, real]
      congr 1; funext pre; rw [PMF.bind_comm]
    have hR : (H (i + 1)).bind test =
        (pmfReplicate i masked).bind fun pre =>
          (pmfReplicate (count - i - 1) real).bind fun suf =>
            source.bind fun x =>
              (pmfMaskBit (mask x) (truth x)).bind fun b =>
                test (pre ++ (observe x, b) :: suf) := by
      dsimp only [H]
      rw [pmfReplicate_snoc, Nat.sub_sub]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_apply, masked, pmfMaskedSample]
      congr 1; funext pre
      rw [PMF.bind_comm]
      congr 1; funext x
      rw [PMF.bind_comm]
      congr 1; funext b
      congr 1; funext suf
      simp [List.append_assoc]
    have hW_eq (pre suf : List (β × Bool)) :
        ((source.bind fun x => test (pre ++ (observe x, truth x) :: suf)) true).toReal -
        ((source.bind fun x => (pmfMaskBit (mask x) (truth x)).bind fun b =>
          test (pre ++ (observe x, b) :: suf)) true).toReal =
        ((pmfWeightedTrial source mask fun x =>
          (evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true).toReal -
            1 / 2 := by
      rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
        pmfWeightedTrial_true, add_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_sub, mul_assoc]
      congr 1
      have h := pmfMaskBit_gap (fun b => test (pre ++ (observe x, b) :: suf)) (mask x) (truth x)
      simpa only [evalCand, hi, ↓reduceIte] using h
    rw [hL, hR]
    have havg (P : PMF (List (β × Bool))) (f g h : List (β × Bool) → PMF Bool)
        (heq : ∀ l, (f l true).toReal - (g l true).toReal = (h l true).toReal - 1 / 2) :
        ((P.bind f) true).toReal - ((P.bind g) true).toReal = ((P.bind h) true).toReal - 1 / 2 := by
      have h1 : ∀ F : List (β × Bool) → PMF Bool,
          ((P.bind F) true).toReal = ∑' l, (P l).toReal * (F l true).toReal := fun F =>
        Probability.PMF.bind_apply_toReal_tsum P F true
      have hsum_F (F : List (β × Bool) → PMF Bool) :
          Summable fun l => (P l).toReal * (F l true).toReal :=
        Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (fun l => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Probability.PMF.toReal_apply_le_one _ _))
          P.summable_toReal
      have hP1 : ∑' l, (P l).toReal = 1 := Probability.PMF.tsum_toReal P
      rw [h1 f, h1 g, h1 h, ← (hsum_F f).tsum_sub (hsum_F g)]
      calc ∑' l, ((P l).toReal * (f l true).toReal - (P l).toReal * (g l true).toReal)
          = ∑' l, ((P l).toReal * (h l true).toReal - (P l).toReal * (1 / 2)) := by
            refine tsum_congr fun l => ?_; rw [← mul_sub, heq l]; ring
        _ = (∑' l, (P l).toReal * (h l true).toReal) - ∑' l, (P l).toReal * (1 / 2) :=
            (hsum_F h).tsum_sub (P.summable_toReal.mul_right _)
        _ = _ := by rw [tsum_mul_right, hP1, one_mul]
    exact havg (pmfReplicate i masked) _ _ _ fun pre =>
      havg (pmfReplicate (count - i - 1) real) _ _ _ fun suf => hW_eq pre suf
  have hge_gap (i : ℕ) (hi : ¬ i < count) :
      (((pmfReplicate i masked).bind fun pre =>
        (pmfReplicate (count - i - 1) real).bind fun suf =>
          pmfWeightedTrial source mask fun x =>
            (evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true).toReal -
        1 / 2 = 0 := by
    have hinner (pre suf : List (β × Bool)) :
        ((pmfWeightedTrial source mask fun x =>
          (evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true).toReal =
            1 / 2 := by
      rw [pmfWeightedTrial_true]
      have hz (x : α) :
          (((evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true).toReal -
            1 / 2 = 0 := by
        dsimp only [evalCand]
        simp only [hi, ↓reduceIte, pmfBitPredictor_bias, sub_self, zero_div]
      have hsum0 :
          ∑ x, (source x).toReal * (mask x true).toReal *
            ((((evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true).toReal -
              1 / 2) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hz x, mul_zero]
      linarith
    have hconst :
        ((pmfReplicate i masked).bind fun pre =>
          (pmfReplicate (count - i - 1) real).bind fun suf =>
            pmfWeightedTrial source mask fun x =>
              (evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true =
        (1 / 2 : ENNReal) := by
      have hhalf (p : PMF Bool) (hp : (p true).toReal = 1 / 2) : p true = (1 / 2 : ENNReal) := by
        have h1 := ENNReal.ofReal_toReal (PMF.apply_ne_top p true)
        rw [hp] at h1
        rw [← h1, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_ofNat, one_div]
      rw [PMF.bind_apply]
      have h1 (pre : List (β × Bool)) :
          ((pmfReplicate (count - i - 1) real).bind fun suf =>
            pmfWeightedTrial source mask fun x =>
              (evalCand (i, (pre, suf)) (observe x)).map fun g => g == truth x) true =
          (1 / 2 : ENNReal) := by
        rw [PMF.bind_apply]
        simp_rw [hhalf _ (hinner pre _)]
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      simp_rw [h1, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst]; norm_num [ENNReal.toReal_div]
  have hcand_val :
      ((candDist.bind fun c =>
        pmfWeightedTrial source mask fun x =>
          (evalCand c (observe x)).map fun g => g == truth x) true).toReal - 1 / 2 =
      (1 / (dyadicSize count : ℝ)) *
        ∑ split : Fin (dyadicSize count),
          ((((pmfReplicate split.val masked).bind fun pre =>
            (pmfReplicate (count - split.val - 1) real).bind fun suf =>
              pmfWeightedTrial source mask fun x =>
                (evalCand (split.val, (pre, suf)) (observe x)).map fun g => g == truth x)
            true).toReal - 1 / 2) := by
    dsimp only [candDist]
    simp only [PMF.bind_bind, PMF.bind_map]
    rw [Probability.PMF.bind_apply_toReal]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum, one_div]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
    have hinv : (dyadicSize count : ℝ)⁻¹ * ((dyadicSize count : ℝ) * (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by
      field_simp
    rw [hinv]; rfl
  rw [hcand_val, ← mul_assoc, mul_one_div_cancel hD_pos.ne', one_mul]
  have hlt_D : count ≤ dyadicSize count := (lt_dyadicSize count).le
  have hsum_eq :
      (∑ split : Fin (dyadicSize count),
        ((((pmfReplicate split.val masked).bind fun pre =>
          (pmfReplicate (count - split.val - 1) real).bind fun suf =>
            pmfWeightedTrial source mask fun x =>
              (evalCand (split.val, (pre, suf)) (observe x)).map fun g => g == truth x)
          true).toReal - 1 / 2)) =
      ∑ i ∈ Finset.range count,
        (((H i).bind test true).toReal - ((H (i + 1)).bind test true).toReal) := by
    have hfilter :
        (∑ split : Fin (dyadicSize count),
          ((((pmfReplicate split.val masked).bind fun pre =>
            (pmfReplicate (count - split.val - 1) real).bind fun suf =>
              pmfWeightedTrial source mask fun x =>
                (evalCand (split.val, (pre, suf)) (observe x)).map fun g => g == truth x)
            true).toReal - 1 / 2)) =
        ∑ split ∈ Finset.univ.filter (fun s : Fin (dyadicSize count) => s.val < count),
          (((H split.val).bind test true).toReal - ((H (split.val +
            1)).bind test true).toReal) := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun s : Fin (dyadicSize count) => s.val < count) Finset.univ)]
      · refine Finset.sum_congr rfl fun s hs => hstep_gap s.val (Finset.mem_filter.mp hs).2 |>.symm
      · intro s _ hs
        have hnot : ¬ s.val < count :=
          fun hlt => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact hge_gap s.val hnot
    rw [hfilter]
    symm
    refine Finset.sum_bij (fun i hi => (⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hlt_D⟩ :
        Fin (dyadicSize count)))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h => by simpa using congrArg Fin.val h)
      (fun s hs => ⟨s.val, Finset.mem_range.mpr (Finset.mem_filter.mp hs).2, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_eq, Finset.sum_range_sub' (fun i => ((H i).bind test true).toReal) count, hH0, hHc]

end Papers.arxiv_2506_19542
