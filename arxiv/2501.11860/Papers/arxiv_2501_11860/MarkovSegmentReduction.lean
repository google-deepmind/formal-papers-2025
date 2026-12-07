module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_11860.MarkovOptimization
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Segmentwise ML Reduction for 1-Markov BD-QMAP (Lemma 1 and Section 4.1)

This module formalizes the single-segment scalar minimization, the repaired unconstrained and
support-clamped piecewise-constant segment reductions of Lemma 1, the bridge theorems linking
`bdqmapQuantizedObj`, `bdqmapObj`, and `qmapWeights` for the stationary 1-Markov source to
segmentwise ML optimization, and three counterexamples to literal Lemma 1 from
*Bayesian Despeckling of Structured Sources* (`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.scalar_segObj_sub_eq`, `scalar_segObj_ge_unconstrained`,
  `scalar_segObj_ge_clamped`: exact quasiconvexity and unconstrained/clamped optimality for
  `m log(a^2) + S / a^2`.
* `Papers.arxiv_2501_11860.lemma1_unconstrained_repaired`, `lemma1_interval_repaired`:
  piecewise-constant segmentwise ML reduction over `(0, ∞)^n` and `[x_m, x_M]^n`.
* `Papers.arxiv_2501_11860.markov_k2_jumpPenalty_pos`, `markov_k2_jumpPenalty_nonneg`,
  `bdqmapQuantizedObj_markov_eq`, `lemma1_markov_unconstrained_bridge`,
  `lemma1_markov_interval_bridge`, `lemma1_markov_quantizedGrid_bridge`: exact bridges connecting
  `bdqmapQuantizedObj` / `bdqmapObj` under `qmapWeights` of the stationary 1-Markov source to
  repaired Lemma 1.
* `Papers.arxiv_2501_11860.lemma1_unquantized_counterexample`,
  `lemma1_missing_eta_counterexample`, `lemma1_unclamped_support_counterexample`: three
  counterexamples documenting the unquantized-jump gap, omitted `η` in Eq. (7),
  and unclamped RMS exit from `[x_m, x_M]`.

## Source correspondence

* Section 3.2, Lemma 1 (`main.tex:330-339`) and Section 4.1 (`main.tex:541-573`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Scalar segment minimization and repaired Lemma 1 -/

/-- Exact algebraic quasiconvexity identity for `f(a) = m log(a^2) + S / a^2`. -/
theorem scalar_segObj_sub_eq (m S : ℝ) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (m * Real.log (a ^ 2) + S / a ^ 2) - (m * Real.log (c ^ 2) + S / c ^ 2) =
      m * (Real.log (a ^ 2 / c ^ 2) - (1 - (a ^ 2 / c ^ 2)⁻¹)) +
        (m * c ^ 2 - S) * (1 / c ^ 2 - 1 / a ^ 2) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [Real.log_div ha2 hc2]
  field_simp [ha2, hc2]
  ring

/-- Unconstrained optimality of `c = √(S / m)` for `m log(a^2) + S / a^2` on `(0, ∞)`. -/
theorem scalar_segObj_ge_unconstrained {m S a : ℝ} (hm : 0 < m) (hS : 0 < S) (ha : 0 < a) :
    m * Real.log (S / m) + m ≤ m * Real.log (a ^ 2) + S / a ^ 2 := by
  let c : ℝ := √(S / m)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hS hm)
  have hc2 : c ^ 2 = S / m := Real.sq_sqrt (div_pos hS hm).le
  have hmc2 : m * c ^ 2 = S := by rw [hc2]; exact mul_div_cancel₀ S hm.ne'
  have hid := scalar_segObj_sub_eq m S ha.ne' hc.ne'
  have hlog : 0 ≤ Real.log (a ^ 2 / c ^ 2) - (1 - (a ^ 2 / c ^ 2)⁻¹) :=
    sub_nonneg.mpr (Real.one_sub_inv_le_log_of_pos (div_pos (sq_pos_of_pos ha) (sq_pos_of_pos hc)))
  have hterm2 : (m * c ^ 2 - S) * (1 / c ^ 2 - 1 / a ^ 2) = 0 := by rw [hmc2, sub_self, zero_mul]
  have hval : m * Real.log (c ^ 2) + S / c ^ 2 = m * Real.log (S / m) + m := by
    rw [hc2]
    congr 1
    field_simp [hm.ne', hS.ne']
  nlinarith

/-- Constrained optimality of the clamped RMS `max x_m (min x_M √(S / m))` for
`m log(a^2) + S / a^2` on `[x_m, x_M]`. -/
theorem scalar_segObj_ge_clamped {m S xm xM a : ℝ} (hm : 0 < m) (hS : 0 ≤ S) (hxm : 0 < xm)
    (hxmxM : xm ≤ xM) (ha : a ∈ Set.Icc xm xM) :
    let c : ℝ := max xm (min xM √(S / m))
    c ∈ Set.Icc xm xM ∧
      m * Real.log (c ^ 2) + S / c ^ 2 ≤ m * Real.log (a ^ 2) + S / a ^ 2 := by
  intro c
  have hc_mem : c ∈ Set.Icc xm xM := ⟨le_max_left _ _, max_le hxmxM (min_le_left _ _)⟩
  have hc_pos : 0 < c := lt_of_lt_of_le hxm hc_mem.1
  have ha_pos : 0 < a := lt_of_lt_of_le hxm ha.1
  refine ⟨hc_mem, ?_⟩
  have hid := scalar_segObj_sub_eq m S ha_pos.ne' hc_pos.ne'
  have hlog : 0 ≤ m * (Real.log (a ^ 2 / c ^ 2) - (1 - (a ^ 2 / c ^ 2)⁻¹)) :=
    mul_nonneg hm.le (sub_nonneg.mpr
      (Real.one_sub_inv_le_log_of_pos (div_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hc_pos))))
  set r : ℝ := √(S / m)
  have hr_sq : r ^ 2 = S / m := Real.sq_sqrt (div_nonneg hS hm.le)
  have hterm2 : 0 ≤ (m * c ^ 2 - S) * (1 / c ^ 2 - 1 / a ^ 2) := by
    rcases le_total r xm with h1 | h1
    · have hc_eq : c = xm := by
        dsimp only [c]
        rw [min_eq_right (h1.trans hxmxM), max_eq_left h1]
      have hca : c ≤ a := hc_eq ▸ ha.1
      have h1_nonneg : 0 ≤ 1 / c ^ 2 - 1 / a ^ 2 :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hc_pos)
          (sq_le_sq' (by linarith) hca))
      have h2_nonneg : 0 ≤ m * c ^ 2 - S := by
        have hrc : r ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (S / m)]) (hc_eq ▸ h1)
        rw [hr_sq, div_le_iff₀ hm] at hrc
        linarith
      exact mul_nonneg h2_nonneg h1_nonneg
    · rcases le_total r xM with h2 | h2
      · have hc_eq : c = r := by
          dsimp only [c]
          rw [min_eq_right h2, max_eq_right h1]
        have hmc2 : m * c ^ 2 = S := by rw [hc_eq, hr_sq, mul_div_cancel₀ S hm.ne']
        rw [hmc2, sub_self, zero_mul]
      · have hc_eq : c = xM := by
          dsimp only [c]
          rw [min_eq_left h2, max_eq_right hxmxM]
        have hac : a ≤ c := hc_eq ▸ ha.2
        have h1_nonpos : 1 / c ^ 2 - 1 / a ^ 2 ≤ 0 :=
          sub_nonpos.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ha_pos)
            (sq_le_sq' (by linarith) hac))
        have h2_nonpos : m * c ^ 2 - S ≤ 0 := by
          have hcr : c ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) (hc_eq ▸ h2)
          rw [hr_sq, le_div_iff₀ hm] at hcr
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos h2_nonpos h1_nonpos
  linarith

private theorem sum_segInterval_piecewiseConstSeq {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hsum : ∑ j : Fin (k + 1), lens j = n) (vals : Fin (k + 1) → ℝ) (Y : Fin n → ℝ)
    (j : Fin (k + 1)) :
    (∑ l ∈ segInterval n lens j,
      (Real.log (piecewiseConstSeq (n := n) lens vals l ^ 2) +
        Y l ^ 2 / piecewiseConstSeq (n := n) lens vals l ^ 2)) =
    (lens j : ℝ) * Real.log (vals j ^ 2) +
      (∑ l ∈ segInterval n lens j, Y l ^ 2) / vals j ^ 2 := by
  have h1 : (∑ l ∈ segInterval n lens j,
      (Real.log (piecewiseConstSeq (n := n) lens vals l ^ 2) +
        Y l ^ 2 / piecewiseConstSeq (n := n) lens vals l ^ 2)) =
      ∑ l ∈ segInterval n lens j, (Real.log (vals j ^ 2) + Y l ^ 2 / vals j ^ 2) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [piecewiseConstSeq_apply_mem lens hsum vals hl]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, card_segInterval lens hsum j, nsmul_eq_mul,
    ← Finset.sum_div]

/-- **Repaired Lemma 1 (unconstrained `(0, ∞)^n` domain)**: for `n ≥ 1`, `pen ≥ 0`, and `Y`
nonzero everywhere, minimizing the unquantized-jump BD-QMAP objective over `u ∈ (0, ∞)^n`
reduces to minimizing over segment counts `k ≤ n - 1` and segment lengths `(n_1, ..., n_{k+1})`
with optimal segment estimates `√((1 / n_j) ∑_{l ∈ I_j} Y_l^2)`. -/
theorem lemma1_unconstrained_repaired {n : ℕ} (hn : 1 ≤ n) {pen : ℝ} (hpen : 0 ≤ pen)
    {Y : Fin n → ℝ} (hY : ∀ i, Y i ≠ 0) :
    let obj : (Fin n → ℝ) → ℝ := fun u ↦
      ∑ i : Fin n, (Real.log (u i ^ 2) + Y i ^ 2 / u i ^ 2) + pen * (jumpCount u : ℝ)
    let segCost : ∀ k : ℕ, (Fin (k + 1) → ℕ) → ℝ := fun k lens ↦
      ∑ j : Fin (k + 1), (lens j : ℝ) *
        Real.log ((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ)) + pen * (k : ℝ)
    (∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
      ∃ k ≤ n - 1, ∃ lens : Fin (k + 1) → ℕ,
        (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = n) ∧ segCost k lens + (n : ℝ) ≤ obj u) ∧
    (∀ k ≤ n - 1, ∀ lens : Fin (k + 1) → ℕ,
      (∀ j, 1 ≤ lens j) → (∑ j, lens j = n) →
        let aHat : Fin (k + 1) → ℝ := fun j ↦
          √((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ))
        (∀ i, 0 < piecewiseConstSeq (n := n) lens aHat i) ∧
          obj (piecewiseConstSeq (n := n) lens aHat) ≤ segCost k lens + (n : ℝ)) := by
  intro obj segCost
  have hS_pos_of : ∀ {k : ℕ} (lens : Fin (k + 1) → ℕ),
      (∀ j, 1 ≤ lens j) → (∑ j, lens j = n) →
      ∀ j, 0 < ∑ l ∈ segInterval n lens j, Y l ^ 2 := by
    intro k lens hlen hsum j
    have hcard_pos : 0 < (segInterval n lens j).card := by
      rw [card_segInterval lens hsum j]; exact hlen j
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hcard_pos
    exact Finset.sum_pos' (fun l _ ↦ sq_nonneg (Y l)) ⟨l₀, hl₀, sq_pos_of_ne_zero (hY l₀)⟩
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨k, lens, vals, hk, hlen, hsum, rfl⟩ := exists_runDecomposition hn u
    refine ⟨k, hk ▸ jumpCount_le _, lens, hlen, hsum, ?_⟩
    dsimp only [obj, segCost]
    rw [← hk, sum_eq_sum_segInterval lens hsum]
    have hseg : ∀ j : Fin (k + 1),
        (lens j : ℝ) * Real.log ((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ)) +
          (lens j : ℝ) ≤
          ∑ l ∈ segInterval n lens j,
            (Real.log (piecewiseConstSeq (n := n) lens vals l ^ 2) +
              Y l ^ 2 / piecewiseConstSeq (n := n) lens vals l ^ 2) := by
      intro j
      have hj_pos : (0 : ℝ) < (lens j : ℝ) := Nat.cast_pos.mpr (hlen j)
      have hS_pos := hS_pos_of lens hlen hsum j
      obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp
        ((card_segInterval lens hsum j).symm ▸ (hlen j))
      have hva : 0 < vals j := by
        simpa [piecewiseConstSeq_apply_mem lens hsum vals hl₀] using hu l₀
      have hle := scalar_segObj_ge_unconstrained hj_pos hS_pos hva
      rw [sum_segInterval_piecewiseConstSeq lens hsum vals Y j]
      exact hle
    have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hseg j
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, hsum] at hsum_all
    linarith
  · intro k _ lens hlen hsum aHat
    refine ⟨fun i ↦ Real.sqrt_pos.mpr
      (div_pos (hS_pos_of lens hlen hsum _) (Nat.cast_pos.mpr (hlen _))), ?_⟩
    dsimp only [obj, segCost]
    rw [sum_eq_sum_segInterval lens hsum]
    have hseg : ∀ j : Fin (k + 1),
        (∑ l ∈ segInterval n lens j,
          (Real.log (piecewiseConstSeq (n := n) lens aHat l ^ 2) +
            Y l ^ 2 / piecewiseConstSeq (n := n) lens aHat l ^ 2)) =
        (lens j : ℝ) * Real.log ((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ)) +
          (lens j : ℝ) := by
      intro j
      have hj_pos : (0 : ℝ) < (lens j : ℝ) := Nat.cast_pos.mpr (hlen j)
      have hS_pos := hS_pos_of lens hlen hsum j
      have ha2 : aHat j ^ 2 = (∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ) :=
        Real.sq_sqrt (div_nonneg hS_pos.le hj_pos.le)
      rw [sum_segInterval_piecewiseConstSeq lens hsum aHat Y j, ha2]
      congr 1
      field_simp [hj_pos.ne', hS_pos.ne']
    simp_rw [hseg, Finset.sum_add_distrib, ← Nat.cast_sum, hsum]
    have hjump : pen * (jumpCount (piecewiseConstSeq (n := n) lens aHat) : ℝ) ≤ pen * (k : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (jumpCount_piecewiseConstSeq_le lens hlen aHat)) hpen
    linarith

/-- **Repaired Lemma 1 (bounded `[x_m, x_M]^n` support domain)**: for `n ≥ 1`, `0 < x_m ≤ x_M`,
`pen ≥ 0`, and any observations `Y : Fin n → ℝ`, minimizing the unquantized-jump BD-QMAP objective
over `u ∈ [x_m, x_M]^n` reduces to minimizing over segment counts `k ≤ n - 1` and segment
lengths `(n_1, ..., n_{k+1})` with clamped RMS segment estimates
`â_j = max x_m (min x_M √((1 / n_j) ∑_{l ∈ I_j} Y_l^2))`. -/
theorem lemma1_interval_repaired {n : ℕ} (hn : 1 ≤ n) {xm xM pen : ℝ} (hxm : 0 < xm)
    (hxmxM : xm ≤ xM) (hpen : 0 ≤ pen) (Y : Fin n → ℝ) :
    let obj : (Fin n → ℝ) → ℝ := fun u ↦
      ∑ i : Fin n, (Real.log (u i ^ 2) + Y i ^ 2 / u i ^ 2) + pen * (jumpCount u : ℝ)
    let aClamp : ∀ _k : ℕ, (Fin (_k + 1) → ℕ) → Fin (_k + 1) → ℝ := fun _k lens j ↦
      max xm (min xM √((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ)))
    let segCost : ∀ k : ℕ, (Fin (k + 1) → ℕ) → ℝ := fun k lens ↦
      ∑ j : Fin (k + 1),
        ((lens j : ℝ) * Real.log (aClamp k lens j ^ 2) +
          (∑ l ∈ segInterval n lens j, Y l ^ 2) / aClamp k lens j ^ 2) + pen * (k : ℝ)
    (∀ u : Fin n → ℝ, (∀ i, u i ∈ Set.Icc xm xM) →
      ∃ k ≤ n - 1, ∃ lens : Fin (k + 1) → ℕ,
        (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = n) ∧ segCost k lens ≤ obj u) ∧
    (∀ k ≤ n - 1, ∀ lens : Fin (k + 1) → ℕ,
      (∀ j, 1 ≤ lens j) → (∑ j, lens j = n) →
        (∀ i, piecewiseConstSeq (n := n) lens (aClamp k lens) i ∈ Set.Icc xm xM) ∧
          obj (piecewiseConstSeq (n := n) lens (aClamp k lens)) ≤ segCost k lens) := by
  intro obj aClamp segCost
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨k, lens, vals, hk, hlen, hsum, rfl⟩ := exists_runDecomposition hn u
    refine ⟨k, hk ▸ jumpCount_le _, lens, hlen, hsum, ?_⟩
    dsimp only [obj, segCost]
    rw [← hk, sum_eq_sum_segInterval lens hsum]
    have hseg : ∀ j : Fin (k + 1),
        ((lens j : ℝ) * Real.log (aClamp k lens j ^ 2) +
          (∑ l ∈ segInterval n lens j, Y l ^ 2) / aClamp k lens j ^ 2) ≤
        ∑ l ∈ segInterval n lens j,
          (Real.log (piecewiseConstSeq (n := n) lens vals l ^ 2) +
            Y l ^ 2 / piecewiseConstSeq (n := n) lens vals l ^ 2) := by
      intro j
      obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp
        ((card_segInterval lens hsum j).symm ▸ (hlen j))
      have hva : vals j ∈ Set.Icc xm xM := by
        simpa [piecewiseConstSeq_apply_mem lens hsum vals hl₀] using hu l₀
      have hle := (scalar_segObj_ge_clamped (Nat.cast_pos.mpr (hlen j))
        (Finset.sum_nonneg (s := segInterval n lens j) fun l _ ↦ sq_nonneg (Y l))
        hxm hxmxM hva).2
      rw [sum_segInterval_piecewiseConstSeq lens hsum vals Y j]
      exact hle
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hseg j]
  · intro k _ lens hlen hsum
    refine ⟨fun i ↦ ⟨le_max_left _ _, max_le hxmxM (min_le_left _ _)⟩, ?_⟩
    dsimp only [obj, segCost]
    rw [sum_eq_sum_segInterval lens hsum]
    simp_rw [sum_segInterval_piecewiseConstSeq lens hsum (aClamp k lens) Y]
    have hjump : pen * (jumpCount (piecewiseConstSeq (n := n) lens (aClamp k lens)) : ℝ) ≤
        pen * (k : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (jumpCount_piecewiseConstSeq_le lens hlen (aClamp k lens))) hpen
    linarith

/-! ### Bridges from `bdqmapQuantizedObj` and `qmapWeights` to Lemma 1 -/

/-- Exact `k = 2` jump penalty coefficient
`(n / (n - 1)) * (λ / b) * (ln M - ln q_0 + ln(1 - q_0 + q_0 / M))`. -/
@[expose] noncomputable def markovJumpPenalty (n b M : ℕ) (q₀ : unitInterval) (lam : ℝ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - 1)) * (lam / (b : ℝ)) *
    (Real.log M - Real.log (q₀ : ℝ) + Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)))

/-- Definitional unfolding of `markovJumpPenalty`. -/
theorem markovJumpPenalty_def (n b M : ℕ) (q₀ : unitInterval) (lam : ℝ) :
    markovJumpPenalty n b M q₀ lam =
      ((n : ℝ) / ((n : ℝ) - 1)) * (lam / (b : ℝ)) *
        (Real.log M - Real.log (q₀ : ℝ) + Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) :=
  rfl

/-- Constant regularizer offset `(λ / b) * (ln M - ln(1 - q_0 + q_0 / M))` for the 1-Markov
`k = 2` BD-QMAP objective. -/
@[expose] noncomputable def markovConstOffset (b M : ℕ) (q₀ : unitInterval) (lam : ℝ) : ℝ :=
  (lam / (b : ℝ)) * (Real.log M - Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)))

/-- Definitional unfolding of `markovConstOffset`. -/
theorem markovConstOffset_def (b M : ℕ) (q₀ : unitInterval) (lam : ℝ) :
    markovConstOffset b M q₀ lam =
      (lam / (b : ℝ)) * (Real.log M - Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) :=
  rfl

/-- Strict positivity of the exact `k = 2` jump penalty coefficient
`(n / (n - 1)) * (λ / b) * (ln M - ln q_0 + ln(1 - q_0 + q_0 / M))` under `1 ≤ b`, `2 ≤ M`,
`0 < q_0 < 1`, `2 ≤ n`, and `0 < λ`. -/
theorem markov_k2_jumpPenalty_pos {b M n : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M) {q₀ : unitInterval}
    (hq₀_pos : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1) (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) :
    0 < ((n : ℝ) / ((n : ℝ) - 1)) * (lam / (b : ℝ)) *
      (Real.log M - Real.log (q₀ : ℝ) + Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1q : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq₀_lt
  have hfac_pos : 0 < 1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ) := by positivity
  have hprod_gt : (q₀ : ℝ) < (M : ℝ) * (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)) := by
    have heq : (M : ℝ) * (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)) =
        (M : ℝ) * (1 - (q₀ : ℝ)) + (q₀ : ℝ) := by
      field_simp [hM_pos.ne']
    rw [heq]
    linarith [mul_pos hM_pos h1q]
  have hlog_gt :
      Real.log (q₀ : ℝ) < Real.log M + Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)) := by
    rw [← Real.log_mul hM_pos.ne' hfac_pos.ne']
    exact Real.log_lt_log hq₀_pos hprod_gt
  exact mul_pos (mul_pos (div_pos hn_pos hn1_pos) (div_pos hlam hb_pos)) (by linarith)

/-- Nonnegativity of the exact `k = 2` jump penalty coefficient when `0 ≤ λ`. -/
theorem markov_k2_jumpPenalty_nonneg {b M n : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M) {q₀ : unitInterval}
    (hq₀_pos : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1) (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    0 ≤ ((n : ℝ) / ((n : ℝ) - 1)) * (lam / (b : ℝ)) *
      (Real.log M - Real.log (q₀ : ℝ) + Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · norm_num
  · exact (markov_k2_jumpPenalty_pos hb hM hq₀_pos hq₀_lt hn hlam_pos).le

/-- Exact identity expressing `(n : ℝ) * bdqmapQuantizedObj` for the stationary 1-Markov source on
`[x_m, x_M)^n` (`1 ≤ m_0`) in terms of the Gaussian fidelity sum, the quantized jump count
`N_J([u^n]_b)` weighted by `pen`, and the `u`-independent constant offset `n * constOff`, together
with strict positivity of `S` and `qmapWeights`. -/
theorem bdqmapQuantizedObj_markov_eq {n b M : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hM : 2 ≤ M)
    (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀_pos : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (lam : ℝ) (S : Finset (Fin 2 → ℝ))
    (hS : ∀ a : Fin 2 → ℝ, a ∈ S ↔ ∃ i < M, ∃ j < M,
      a = ![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))])
    (y u : Fin n → ℝ)
    (hu : ∀ t : Fin n, u t ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    let w : (Fin 2 → ℝ) → ℝ := qmapWeights μ₂ 2 b (by omega)
    let pen : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) * (lam / (b : ℝ)) *
      (Real.log M - Real.log (q₀ : ℝ) + Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)))
    let constOff : ℝ :=
      (lam / (b : ℝ)) * (Real.log M - Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)))
    (∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a) ∧
      (n : ℝ) * bdqmapQuantizedObj S b lam w y u =
        (∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2)) +
          pen * (jumpCount (quantizeVec b u) : ℝ) + (n : ℝ) * constOff := by
  intro xm xM μ₂ w pen constOff
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hxm_pos : 0 < xm := mul_pos (by exact_mod_cast hm₀) h2_pos
  have hu0 : ∀ t, u t ≠ 0 := fun t ↦ (lt_of_lt_of_le hxm_pos (hu t).1).ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hw_pos : ∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a := by
    intro a ha
    obtain ⟨i, hi, j, hj, rfl⟩ := (hS a).mp ha
    have ha_pos : ∀ idx : Fin 2, 0 <
        (![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
          ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))]) idx := by
      intro idx
      fin_cases idx
      · exact mul_pos (by exact_mod_cast (by omega : 1 ≤ m₀ + i)) h2_pos
      · exact mul_pos (by exact_mod_cast (by omega : 1 ≤ m₀ + j)) h2_pos
    have hcell := markov_k2_cell_probs_pos b M hM m₀ hq₀_pos hq₀_lt i j hi hj
    exact ⟨ha_pos, qmapWeights_pos μ₂ (by omega) le_rfl hb hcell.1 hcell.2⟩
  refine ⟨hw_pos, ?_⟩
  rw [bdqmapQuantizedObj_eq S b lam w y u (by omega) hb hu0, mul_add, ← mul_assoc,
    mul_one_div_cancel hn_pos.ne', one_mul]
  have hreg := markov_k2_regularizer_eq_jumpCount b M hb hM m₀ q₀ hq₀_pos hq₀_lt n hn lam S
    (fun i j hi hj ↦ (hS _).mpr ⟨i, hi, j, hj, rfl⟩) u hu
  dsimp only [xm, xM, μ₂] at hreg
  have hmul : (n : ℝ) * ((lam / (b : ℝ)) * qmapRegularizer S w (quantizeVec b u)) =
      pen * (jumpCount (quantizeVec b u) : ℝ) + (n : ℝ) * constOff := by
    dsimp only [w]
    rw [hreg]
    dsimp only [pen, constOff]
    field_simp [hn1_ne]
    ring
  rw [hmul]
  ring

/-- **Bridge for Lemma 1 (unconstrained `(0, ∞)^n` regime)**: links `bdqmapQuantizedObj` with
`qmapWeights` of the stationary 1-Markov source directly to `lemma1_unconstrained_repaired`:
any candidate `u ∈ [x_m, x_M)^n` preserving adjacent jumps under quantization
(`N_J([u^n]_b) = N_J(u^n)`) bounds `(n : ℝ) * bdqmapQuantizedObj` below by `segCost k lens + n +
n * constOff`, while any piecewise-constant RMS sequence whose levels lie in `[x_m, x_M)` bounds
`(n : ℝ) * bdqmapQuantizedObj` above by `segCost k lens + n + n * constOff`. -/
theorem lemma1_markov_unconstrained_bridge {n b M : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hM : 2 ≤ M)
    (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀_pos : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset (Fin 2 → ℝ))
    (hS : ∀ a : Fin 2 → ℝ, a ∈ S ↔ ∃ i < M, ∃ j < M,
      a = ![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))])
    {Y : Fin n → ℝ} (hY : ∀ i, Y i ≠ 0) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    let w : (Fin 2 → ℝ) → ℝ := qmapWeights μ₂ 2 b (by omega)
    let pen : ℝ := markovJumpPenalty n b M q₀ lam
    let constOff : ℝ := markovConstOffset b M q₀ lam
    let segCost : ∀ k : ℕ, (Fin (k + 1) → ℕ) → ℝ := fun k lens ↦
      ∑ j : Fin (k + 1), (lens j : ℝ) *
        Real.log ((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ)) + pen * (k : ℝ)
    (∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a) ∧
    (∀ u : Fin n → ℝ, (∀ t, u t ∈ Set.Ico xm xM) →
      jumpCount (quantizeVec b u) = jumpCount u →
      ∃ k ≤ n - 1, ∃ lens : Fin (k + 1) → ℕ, (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = n) ∧
        segCost k lens + (n : ℝ) + (n : ℝ) * constOff ≤
          (n : ℝ) * bdqmapQuantizedObj S b lam w Y u) ∧
    (∀ k ≤ n - 1, ∀ lens : Fin (k + 1) → ℕ,
      (∀ j, 1 ≤ lens j) → (∑ j, lens j = n) →
        let aHat : Fin (k + 1) → ℝ := fun j ↦
          √((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ))
        (∀ j, aHat j ∈ Set.Ico xm xM) →
        (∀ i, piecewiseConstSeq (n := n) lens aHat i ∈ Set.Ico xm xM) ∧
          (n : ℝ) * bdqmapQuantizedObj S b lam w Y (piecewiseConstSeq (n := n) lens aHat) ≤
            segCost k lens + (n : ℝ) + (n : ℝ) * constOff) := by
  intro xm xM μ₂ w pen constOff segCost
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hxm_pos : 0 < xm := mul_pos (by exact_mod_cast hm₀) h2_pos
  have hpen : 0 ≤ pen := markov_k2_jumpPenalty_nonneg hb hM hq₀_pos hq₀_lt hn hlam
  have hlem := lemma1_unconstrained_repaired (by omega : 1 ≤ n) hpen hY
  have hw_pos : ∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a :=
    (bdqmapQuantizedObj_markov_eq hn hb hM m₀ hm₀ hq₀_pos hq₀_lt lam S hS Y
      (fun _ ↦ xm) (fun _ ↦ ⟨le_rfl, by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        have hdiff : xM - xm = (M : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
          dsimp only [xm, xM]; push_cast; ring
        linarith [mul_pos hM_pos h2_pos]⟩)).1
  refine ⟨hw_pos, ?_, ?_⟩
  · intro u hu hjq
    have hlb := hlem.1 u (fun i ↦ lt_of_lt_of_le hxm_pos (hu i).1)
    obtain ⟨k, hk, lens, hlen, hsum, hle⟩ := hlb
    have hobj := (bdqmapQuantizedObj_markov_eq hn hb hM m₀ hm₀ hq₀_pos hq₀_lt lam S hS Y u hu).2
    refine ⟨k, hk, lens, hlen, hsum, ?_⟩
    dsimp only [pen, markovJumpPenalty] at hle
    dsimp only [segCost, pen, constOff, markovJumpPenalty, markovConstOffset]
    rw [hobj, hjq]
    linarith
  · intro k hk lens hlen hsum aHat haHat
    have hpc_mem : ∀ i, piecewiseConstSeq (n := n) lens aHat i ∈ Set.Ico xm xM := fun i ↦ by
      rw [piecewiseConstSeq_def]
      exact haHat _
    have hub := (hlem.2 k hk lens hlen hsum).2
    have hobj := (bdqmapQuantizedObj_markov_eq hn hb hM m₀ hm₀ hq₀_pos hq₀_lt lam S hS Y
      (piecewiseConstSeq (n := n) lens aHat) hpc_mem).2
    have hj_le : pen * (jumpCount (quantizeVec b (piecewiseConstSeq (n := n) lens aHat)) : ℝ) ≤
        pen * (jumpCount (piecewiseConstSeq (n := n) lens aHat) : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (jumpCount_quantizeVec_le b (piecewiseConstSeq (n := n) lens aHat))) hpen
    refine ⟨hpc_mem, ?_⟩
    dsimp only [aHat, pen, markovJumpPenalty] at hub hj_le hobj
    dsimp only [aHat, segCost, pen, constOff, markovJumpPenalty, markovConstOffset]
    rw [hobj]
    linarith

/-- **Bridge for Lemma 1 (bounded `[x_m, x_M']^n ⊂ [x_m, x_M)^n` support regime)**: links
`bdqmapQuantizedObj` with `qmapWeights` of the stationary 1-Markov source directly to
`lemma1_interval_repaired`: for any upper bound `x_m ≤ x_M' < x_M`, any jump-preserving
`u ∈ [x_m, x_M']^n` bounds `(n : ℝ) * bdqmapQuantizedObj` below by `segCost k lens + n * constOff`,
and unconditionally every clamped piecewise-constant RMS sequence stays in `[x_m, x_M']^n` and
satisfies `(n : ℝ) * bdqmapQuantizedObj ≤ segCost k lens + n * constOff`. -/
theorem lemma1_markov_interval_bridge {n b M : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hM : 2 ≤ M)
    (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀_pos : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) {lam xM' : ℝ} (hlam : 0 ≤ lam)
    (hxm_le : (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) ≤ xM')
    (hxM'_lt : xM' < ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (S : Finset (Fin 2 → ℝ))
    (hS : ∀ a : Fin 2 → ℝ, a ∈ S ↔ ∃ i < M, ∃ j < M,
      a = ![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))])
    (Y : Fin n → ℝ) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    let w : (Fin 2 → ℝ) → ℝ := qmapWeights μ₂ 2 b (by omega)
    let pen : ℝ := markovJumpPenalty n b M q₀ lam
    let constOff : ℝ := markovConstOffset b M q₀ lam
    let aClamp : ∀ _k : ℕ, (Fin (_k + 1) → ℕ) → Fin (_k + 1) → ℝ := fun _k lens j ↦
      max xm (min xM' √((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ)))
    let segCost : ∀ k : ℕ, (Fin (k + 1) → ℕ) → ℝ := fun k lens ↦
      ∑ j : Fin (k + 1),
        ((lens j : ℝ) * Real.log (aClamp k lens j ^ 2) +
          (∑ l ∈ segInterval n lens j, Y l ^ 2) / aClamp k lens j ^ 2) + pen * (k : ℝ)
    (∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a) ∧
    (∀ u : Fin n → ℝ, (∀ t, u t ∈ Set.Icc xm xM') →
      jumpCount (quantizeVec b u) = jumpCount u →
      ∃ k ≤ n - 1, ∃ lens : Fin (k + 1) → ℕ, (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = n) ∧
        segCost k lens + (n : ℝ) * constOff ≤
          (n : ℝ) * bdqmapQuantizedObj S b lam w Y u) ∧
    (∀ k ≤ n - 1, ∀ lens : Fin (k + 1) → ℕ,
      (∀ j, 1 ≤ lens j) → (∑ j, lens j = n) →
        (∀ i, piecewiseConstSeq (n := n) lens (aClamp k lens) i ∈ Set.Icc xm xM') ∧
          (n : ℝ) * bdqmapQuantizedObj S b lam w Y
              (piecewiseConstSeq (n := n) lens (aClamp k lens)) ≤
            segCost k lens + (n : ℝ) * constOff) := by
  intro xm xM μ₂ w pen constOff aClamp segCost
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hxm_pos : 0 < xm := mul_pos (by exact_mod_cast hm₀) h2_pos
  have hpen : 0 ≤ pen := markov_k2_jumpPenalty_nonneg hb hM hq₀_pos hq₀_lt hn hlam
  have hlem := lemma1_interval_repaired (by omega : 1 ≤ n) hxm_pos hxm_le hpen Y
  have hsub : ∀ {u : Fin n → ℝ}, (∀ t, u t ∈ Set.Icc xm xM') → (∀ t, u t ∈ Set.Ico xm xM) :=
    fun hu t ↦ ⟨(hu t).1, (hu t).2.trans_lt hxM'_lt⟩
  have hw_pos : ∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a :=
    (bdqmapQuantizedObj_markov_eq hn hb hM m₀ hm₀ hq₀_pos hq₀_lt lam S hS Y
      (fun _ ↦ xm) (fun _ ↦ ⟨le_rfl, hxm_le.trans_lt hxM'_lt⟩)).1
  refine ⟨hw_pos, ?_, ?_⟩
  · intro u hu hjq
    obtain ⟨k, hk, lens, hlen, hsum, hle⟩ := hlem.1 u hu
    have hobj :=
      (bdqmapQuantizedObj_markov_eq hn hb hM m₀ hm₀ hq₀_pos hq₀_lt lam S hS Y u (hsub hu)).2
    refine ⟨k, hk, lens, hlen, hsum, ?_⟩
    dsimp only [aClamp, pen, markovJumpPenalty] at hle
    dsimp only [aClamp, segCost, pen, constOff, markovJumpPenalty, markovConstOffset]
    rw [hobj, hjq]
    linarith
  · intro k hk lens hlen hsum
    obtain ⟨hpc_mem, hub⟩ := hlem.2 k hk lens hlen hsum
    have hobj := (bdqmapQuantizedObj_markov_eq hn hb hM m₀ hm₀ hq₀_pos hq₀_lt lam S hS Y
      (piecewiseConstSeq (n := n) lens (aClamp k lens)) (hsub hpc_mem)).2
    have hj_le :
        pen * (jumpCount (quantizeVec b (piecewiseConstSeq (n := n) lens (aClamp k lens))) : ℝ) ≤
          pen * (jumpCount (piecewiseConstSeq (n := n) lens (aClamp k lens)) : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr
          (jumpCount_quantizeVec_le b (piecewiseConstSeq (n := n) lens (aClamp k lens)))) hpen
    dsimp only [aClamp] at hpc_mem
    refine ⟨hpc_mem, ?_⟩
    dsimp only [aClamp, pen, markovJumpPenalty] at hub hj_le hobj
    dsimp only [aClamp, segCost, pen, constOff, markovJumpPenalty, markovConstOffset]
    rw [hobj]
    linarith

/-- **Specialization of `lemma1_markov_interval_bridge` to the finite `b`-bit alphabet `Xb`**: on
`Xb = {(m_0 + j) 2^{-b} : 0 ≤ j < M}`, every sequence `u ∈ Xb^n` is already quantized
(`quantize b (u i) = u i` and `N_J([u^n]_b) = N_J(u^n)`), so `bdqmapQuantizedObj` coincides with
`bdqmapObj` and is unconditionally bounded below by the clamped `segCost` without an auxiliary
jump-preservation hypothesis. -/
theorem lemma1_markov_quantizedGrid_bridge {n b M : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hM : 2 ≤ M)
    (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀_pos : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) {lam : ℝ} (hlam : 0 ≤ lam) (Xb : Finset ℝ)
    (hXb : ∀ x : ℝ, x ∈ Xb ↔ ∃ j : ℕ, j < M ∧ x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (S : Finset (Fin 2 → ℝ))
    (hS : ∀ a : Fin 2 → ℝ, a ∈ S ↔ ∃ i < M, ∃ j < M,
      a = ![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))])
    (Y : Fin n → ℝ) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM' : ℝ := ((m₀ + (M - 1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    let w : (Fin 2 → ℝ) → ℝ := qmapWeights μ₂ 2 b (by omega)
    let pen : ℝ := markovJumpPenalty n b M q₀ lam
    let constOff : ℝ := markovConstOffset b M q₀ lam
    let aClamp : ∀ _k : ℕ, (Fin (_k + 1) → ℕ) → Fin (_k + 1) → ℝ := fun _k lens j ↦
      max xm (min xM' √((∑ l ∈ segInterval n lens j, Y l ^ 2) / (lens j : ℝ)))
    let segCost : ∀ k : ℕ, (Fin (k + 1) → ℕ) → ℝ := fun k lens ↦
      ∑ j : Fin (k + 1),
        ((lens j : ℝ) * Real.log (aClamp k lens j ^ 2) +
          (∑ l ∈ segInterval n lens j, Y l ^ 2) / aClamp k lens j ^ 2) + pen * (k : ℝ)
    ((0 : ℝ) ∉ Xb ∧ (∀ x ∈ Xb, quantize b x = x) ∧
      (∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a)) ∧
    (∀ u : Fin n → ℝ, (∀ t, u t ∈ Xb) →
      bdqmapQuantizedObj S b lam w Y u = bdqmapObj S b lam w Y u ∧
      ∃ k ≤ n - 1, ∃ lens : Fin (k + 1) → ℕ, (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = n) ∧
        segCost k lens + (n : ℝ) * constOff ≤
          (n : ℝ) * bdqmapQuantizedObj S b lam w Y u) := by
  intro xm xM xM' μ₂ w pen constOff aClamp segCost
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hxm_le : xm ≤ xM' := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : m₀ ≤ m₀ + ((M - 1 : ℕ) : ℤ))) h2_pos.le
  have hxM'_lt : xM' < xM := mul_lt_mul_of_pos_right
    (by exact_mod_cast (by omega : m₀ + ((M - 1 : ℕ) : ℤ) < m₀ + (M : ℤ))) h2_pos
  have hbridge := lemma1_markov_interval_bridge hn hb hM m₀ hm₀ hq₀_pos hq₀_lt hlam hxm_le
    hxM'_lt S hS Y
  have hXb0 : (0 : ℝ) ∉ Xb := by
    intro h0
    obtain ⟨j, _, hj0⟩ := (hXb 0).mp h0
    have hpos : (0 : ℝ) < ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) :=
      mul_pos (by exact_mod_cast (by omega : 1 ≤ m₀ + (j : ℤ))) h2_pos
    linarith
  have hXbq : ∀ x ∈ Xb, quantize b x = x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := (hXb x).mp hx
    exact quantize_eq_of_mem_Ico le_rfl (mul_lt_mul_of_pos_right
      (by exact_mod_cast (by omega : m₀ + (j : ℤ) < m₀ + (j : ℤ) + 1)) h2_pos)
  refine ⟨⟨hXb0, hXbq, hbridge.1⟩, fun u hu ↦ ?_⟩
  have hu0 : ∀ t, u t ≠ 0 := fun t ↦ ne_of_mem_of_not_mem (hu t) hXb0
  have huq : ∀ t, quantize b (u t) = u t := fun t ↦ hXbq _ (hu t)
  have hu_Icc : ∀ t, u t ∈ Set.Icc xm xM' := by
    intro t
    obtain ⟨j, hj, hju⟩ := (hXb (u t)).mp (hu t)
    rw [hju]
    refine ⟨mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : m₀ ≤ m₀ + (j : ℤ))) h2_pos.le,
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : m₀ + (j : ℤ) ≤ m₀ + ((M - 1 : ℕ) : ℤ))) h2_pos.le⟩
  exact ⟨bdqmapQuantizedObj_eq_bdqmapObj_of_quantized S b lam w Y u (by omega) hb hu0 huq,
    hbridge.2.1 u hu_Icc (jumpCount_quantizeVec_eq_of_quantized b huq)⟩

/-- **Joint Non-Vacuity of `lemma1_markov_quantizedGrid_bridge`**: instantiates `n = 2`, `b = 1`,
`M = 2`, `m_0 = 2`, `q_0 = 1/2`, `λ = 1`, `Xb = {1, 3/2}`, `S = {1, 3/2}^2`, and `Y = ![1, 2]`,
satisfying every hypothesis of `lemma1_markov_quantizedGrid_bridge`. -/
theorem nonvacuity_lemma1_markov_quantizedGrid_bridge :
    let b : ℕ := 1
    let M : ℕ := 2
    let m₀ : ℤ := 2
    let q₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    let lam : ℝ := 1
    let Xb : Finset ℝ := {1, 3 / 2}
    let S : Finset (Fin 2 → ℝ) := {![1, 1], ![1, 3 / 2], ![3 / 2, 1], ![3 / 2, 3 / 2]}
    let Y : Fin 2 → ℝ := ![1, 2]
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM' : ℝ := ((m₀ + (M - 1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    let w : (Fin 2 → ℝ) → ℝ := qmapWeights μ₂ 2 b (by omega)
    let pen : ℝ := markovJumpPenalty 2 b M q₀ lam
    let constOff : ℝ := markovConstOffset b M q₀ lam
    let aClamp : ∀ _k : ℕ, (Fin (_k + 1) → ℕ) → Fin (_k + 1) → ℝ := fun _k lens j ↦
      max xm (min xM' √((∑ l ∈ segInterval 2 lens j, Y l ^ 2) / (lens j : ℝ)))
    let segCost : ∀ k : ℕ, (Fin (k + 1) → ℕ) → ℝ := fun k lens ↦
      ∑ j : Fin (k + 1),
        ((lens j : ℝ) * Real.log (aClamp k lens j ^ 2) +
          (∑ l ∈ segInterval 2 lens j, Y l ^ 2) / aClamp k lens j ^ 2) + pen * (k : ℝ)
    ((0 : ℝ) ∉ Xb ∧ (∀ x ∈ Xb, quantize b x = x) ∧
      (∀ a ∈ S, (∀ idx : Fin 2, 0 < a idx) ∧ 0 < w a)) ∧
    (∀ u : Fin 2 → ℝ, (∀ t, u t ∈ Xb) →
      bdqmapQuantizedObj S b lam w Y u = bdqmapObj S b lam w Y u ∧
      ∃ k ≤ 2 - 1, ∃ lens : Fin (k + 1) → ℕ, (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = 2) ∧
        segCost k lens + (2 : ℝ) * constOff ≤
          (2 : ℝ) * bdqmapQuantizedObj S b lam w Y u) := by
  intro b M m₀ q₀ lam Xb S Y
  have hXb : ∀ x : ℝ, x ∈ Xb ↔ ∃ j : ℕ, j < M ∧
      x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    intro x
    constructor
    · intro hx
      simp only [Xb, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by norm_num [M], by norm_num [m₀, b]⟩
      · exact ⟨1, by norm_num [M], by norm_num [m₀, b]⟩
    · rintro ⟨j, hj, rfl⟩
      interval_cases j
      · have h0 : (((m₀ + (0 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) = 1 := by norm_num [m₀, b]
        rw [h0]
        simp [Xb]
      · have h1 : (((m₀ + (1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) = 3 / 2 := by norm_num [m₀, b]
        rw [h1]
        simp [Xb]
  have hS : ∀ a : Fin 2 → ℝ, a ∈ S ↔ ∃ i < M, ∃ j < M,
      a = ![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] := by
    intro a
    constructor
    · intro ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · refine ⟨0, by norm_num [M], 0, by norm_num [M], ?_⟩
        ext idx; fin_cases idx <;> norm_num [m₀, b]
      · refine ⟨0, by norm_num [M], 1, by norm_num [M], ?_⟩
        ext idx; fin_cases idx <;> norm_num [m₀, b]
      · refine ⟨1, by norm_num [M], 0, by norm_num [M], ?_⟩
        ext idx; fin_cases idx <;> norm_num [m₀, b]
      · refine ⟨1, by norm_num [M], 1, by norm_num [M], ?_⟩
        ext idx; fin_cases idx <;> norm_num [m₀, b]
    · rintro ⟨i, hi, j, hj, rfl⟩
      interval_cases i <;> interval_cases j
      · have h00 : ![((m₀ + (0 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
            ((m₀ + (0 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] = ![1, 1] := by
          ext idx; fin_cases idx <;> norm_num [m₀, b]
        rw [h00]
        simp [S]
      · have h01 : ![((m₀ + (0 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
            ((m₀ + (1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] = ![1, 3 / 2] := by
          ext idx; fin_cases idx <;> norm_num [m₀, b]
        rw [h01]
        simp [S]
      · have h10 : ![((m₀ + (1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
            ((m₀ + (0 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] = ![3 / 2, 1] := by
          ext idx; fin_cases idx <;> norm_num [m₀, b]
        rw [h10]
        simp [S]
      · have h11 : ![((m₀ + (1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
            ((m₀ + (1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] = ![3 / 2, 3 / 2] := by
          ext idx; fin_cases idx <;> norm_num [m₀, b]
        rw [h11]
        simp [S]
  exact lemma1_markov_quantizedGrid_bridge (n := 2) le_rfl le_rfl le_rfl m₀ (by omega)
    (by norm_num [q₀]) (by norm_num [q₀]) (by norm_num [lam]) Xb hXb S hS Y

/-! ### Counterexamples to literal Lemma 1 -/

/-- **Counterexample 1 to literal Lemma 1**: on `b = 1`, `[x_m, x_M] = [1/8, 3/8]`, `n = 2`,
`Y = (1/4, 3/8)`, and `λ = 10`, all `u ∈ [1/8, 3/8]^2` satisfy `[u_i]_1 = 0` and `N_J([u^2]_1) = 0`,
so the non-constant sequence `u^* = (1/4, 3/8)` strictly beats every constant sequence `(c, c)` in
Eq. (5) while Eq. (7) selects `k = 0`. -/
theorem lemma1_unquantized_counterexample :
    let b : ℕ := 1
    let xm : ℝ := 1 / 8
    let xM : ℝ := 3 / 8
    let Y : Fin 2 → ℝ := ![1 / 4, 3 / 8]
    let uStar : Fin 2 → ℝ := ![1 / 4, 3 / 8]
    let cConst : ℝ := √(13 / 128)
    let uConst : Fin 2 → ℝ := fun _ ↦ cConst
    (∀ i, uStar i ∈ Set.Icc xm xM) ∧
    (∀ i, uConst i ∈ Set.Icc xm xM) ∧
    jumpCount (quantizeVec b uStar) = 0 ∧
    (∀ pen : ℝ,
      ((1 / 2 : ℝ) * ∑ i : Fin 2, (Real.log (uStar i ^ 2) + Y i ^ 2 / uStar i ^ 2) +
        pen * (jumpCount (quantizeVec b uStar) : ℝ)) <
      ((1 / 2 : ℝ) * ∑ i : Fin 2, (Real.log (uConst i ^ 2) + Y i ^ 2 / uConst i ^ 2) +
        pen * (jumpCount (quantizeVec b uConst) : ℝ))) ∧
    ((∑ i : Fin 2, (Real.log (uConst i ^ 2) + Y i ^ 2 / uConst i ^ 2)) <
      (∑ i : Fin 2, (Real.log (uStar i ^ 2) + Y i ^ 2 / uStar i ^ 2)) + 2 * (10 + 1)) := by
  intro b xm xM Y uStar cConst uConst
  have hq0 : quantize 1 (1 / 4 : ℝ) = 0 := by
    simpa [quantize_zero_bits] using
      (quantize_eq_of_mem_Ico (b := 1) (k := 0) (x := 1 / 4) (by norm_num) (by norm_num))
  have hq1 : quantize 1 (3 / 8 : ℝ) = 0 := by
    simpa [quantize_zero_bits] using
      (quantize_eq_of_mem_Ico (b := 1) (k := 0) (x := 3 / 8) (by norm_num) (by norm_num))
  have hj_star : jumpCount (quantizeVec b uStar) = 0 := by
    have hq_const : quantizeVec b uStar = fun _ : Fin 2 ↦ 0 := by
      ext i
      rw [quantizeVec_apply]
      dsimp only [uStar, b]
      fin_cases i
      · exact hq0
      · exact hq1
    rw [hq_const, jumpCount_const]
  have hc_pos : 0 < cConst := by positivity
  have hc_lo : xm ≤ cConst := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ xm)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hc_hi : cConst ≤ xM := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ xM)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hstar_sum :
      (∑ i : Fin 2, (Real.log (uStar i ^ 2) + Y i ^ 2 / uStar i ^ 2)) =
      Real.log (9 / 1024 : ℝ) + 2 := by
    rw [Fin.sum_univ_two]
    dsimp only [uStar, Y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlog : Real.log ((1 / 4 : ℝ) ^ 2) + Real.log ((3 / 8 : ℝ) ^ 2) =
        Real.log (9 / 1024 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hconst_sum :
      (∑ i : Fin 2, (Real.log (uConst i ^ 2) + Y i ^ 2 / uConst i ^ 2)) =
      Real.log (169 / 16384 : ℝ) + 2 := by
    rw [Fin.sum_univ_two]
    have hc2 : cConst ^ 2 = 13 / 128 := Real.sq_sqrt (by norm_num)
    dsimp only [uConst, Y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc2]
    have hlog : Real.log (13 / 128 : ℝ) + Real.log (13 / 128 : ℝ) =
        Real.log (169 / 16384 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlog_lt : Real.log (9 / 1024 : ℝ) < Real.log (169 / 16384 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨fun i ↦ ?_, fun _ ↦ ⟨hc_lo, hc_hi⟩, hj_star, fun pen ↦ ?_, ?_⟩
  · fin_cases i <;> simp [uStar, xm, xM] <;> norm_num
  · have hj_const : jumpCount (quantizeVec b uConst) = 0 := by
      have : quantizeVec b uConst = fun _ : Fin 2 ↦ quantize b cConst := rfl
      rw [this, jumpCount_const]
    rw [hj_star, hj_const, hstar_sum, hconst_sum]
    linarith
  · rw [hconst_sum, hstar_sum]
    have hlog_diff : Real.log (169 / 16384 : ℝ) - Real.log (9 / 1024 : ℝ) < 1 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < (169 / 16384) / (9 / 1024))
        (by norm_num)
      linarith
    linarith

/-- **Counterexample 2 to literal Lemma 1**: for `n = 2`, `b = 1` (`M = 2`), `q_0 = 1 / 4`,
`λ = 2`, and `Y = (1, 50)`, omitting `η` (`λ + 1/b`) in Eq. (7) makes `k = 1`
strictly beat `k = 0`, whereas `k = 0` strictly beats `k = 1` under the exact `k = 2` BD-QMAP jump
penalty (in both natural and base-2 logarithms) as well as under the literal `η` expression from
Eq. (5). -/
theorem lemma1_missing_eta_counterexample :
    let _n : ℕ := 2
    let b : ℕ := 1
    let M : ℕ := 2
    let q₀ : ℝ := 1 / 4
    let lam : ℝ := 2
    let exactPenNat : ℝ :=
      (lam / (b : ℝ)) * (Real.log M - Real.log q₀ + Real.log (1 - q₀ + q₀ / (M : ℝ)))
    let exactPenBase2 : ℝ :=
      (lam / (b : ℝ)) *
        (Real.logb 2 M - Real.logb 2 q₀ + Real.logb 2 (1 - q₀ + q₀ / (M : ℝ)))
    let etaLit : ℝ := -lam * Real.log q₀ - Real.log (1 - q₀ + q₀ * (2 : ℝ) ^ (-(b : ℤ)))
    let y₀ : ℝ := 1
    let y₁ : ℝ := 50
    let cost0 : ℝ := 2 * Real.log ((y₀ ^ 2 + y₁ ^ 2) / 2)
    let cost1NoEta : ℝ := Real.log (y₀ ^ 2) + Real.log (y₁ ^ 2) + 2 * (lam + 1 / (b : ℝ))
    let cost1ExactNat : ℝ := Real.log (y₀ ^ 2) + Real.log (y₁ ^ 2) + 2 * exactPenNat
    let cost1ExactBase2 : ℝ := Real.log (y₀ ^ 2) + Real.log (y₁ ^ 2) + 2 * exactPenBase2
    let cost1WithLiteralEta : ℝ :=
      Real.log (y₀ ^ 2) + Real.log (y₁ ^ 2) + 2 * (lam + etaLit / (b : ℝ))
    cost1NoEta < cost0 ∧ cost0 < cost1ExactNat ∧ cost0 < cost1ExactBase2 ∧
      cost0 < cost1WithLiteralEta := by
  intro _n b M q₀ lam exactPenNat exactPenBase2 etaLit y₀ y₁ cost0 cost1NoEta cost1ExactNat
    cost1ExactBase2 cost1WithLiteralEta
  have hnoeta : cost1NoEta = Real.log 2500 + 6 := by
    dsimp only [cost1NoEta, y₀, y₁, lam, b]
    norm_num
  have hcost0 : cost0 = 2 * Real.log (2501 / 2 : ℝ) := by
    dsimp only [cost0, y₀, y₁]
    norm_num
  have hexactPenNat : exactPenNat = 2 * Real.log 7 := by
    dsimp only [exactPenNat, lam, b, M, q₀]
    norm_num
    have hlog4 : -Real.log (1 / 4 : ℝ) = Real.log 4 := by rw [← Real.log_inv]; norm_num
    rw [sub_eq_add_neg, hlog4, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hcost1ExactNat : cost1ExactNat = Real.log 6002500 := by
    dsimp only [cost1ExactNat, y₀, y₁]
    rw [hexactPenNat]
    norm_num
    have hpow7 : 4 * Real.log 7 = Real.log (7 ^ 4 : ℝ) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [show (2 : ℝ) * (2 * Real.log 7) = 4 * Real.log 7 by ring, hpow7,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hexactPenBase2 : exactPenBase2 = exactPenNat / Real.log 2 := by
    dsimp only [exactPenBase2, exactPenNat, Real.logb]
    ring
  have hetaLit : etaLit = -2 * Real.log (1 / 4 : ℝ) - Real.log (7 / 8 : ℝ) := by
    dsimp only [etaLit, lam, q₀, b]
    norm_num
  have hwitheta : cost1WithLiteralEta =
      Real.log 2500 + 4 + (-4 * Real.log (1 / 4 : ℝ) - 2 * Real.log (7 / 8 : ℝ)) := by
    dsimp only [cost1WithLiteralEta, y₀, y₁, lam, b]
    rw [hetaLit]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnoeta, hcost0]
    have hexp6 : (6 : ℝ) < Real.log ((2501 / 2 : ℝ) ^ 2 / 2500) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp 6 = Real.exp (((6 : ℕ) : ℝ) * (1 : ℝ)) := by norm_num
        _ = Real.exp 1 ^ 6 := Real.exp_nat_mul 1 6
        _ < 2.72 ^ 6 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
        _ < (2501 / 2 : ℝ) ^ 2 / 2500 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hexp6
    push_cast at hexp6
    linarith
  · rw [hcost0, hcost1ExactNat]
    have hpow2 : 2 * Real.log (2501 / 2 : ℝ) = Real.log ((2501 / 2 : ℝ) ^ 2) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [hpow2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · have hpen_lt : exactPenNat < exactPenBase2 := by
      rw [hexactPenBase2, hexactPenNat]
      have hpos : 0 < 2 * Real.log 7 := by positivity
      exact (lt_div_iff₀ hlog2_pos).mpr (by nlinarith)
    have hnat_lt : cost0 < cost1ExactNat := by
      rw [hcost0, hcost1ExactNat,
        show 2 * Real.log (2501 / 2 : ℝ) = Real.log ((2501 / 2 : ℝ) ^ 2) by
          rw [Real.log_pow]; push_cast; ring]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    dsimp only [cost1ExactNat, cost1ExactBase2] at hnat_lt ⊢
    linarith
  · rw [hcost0, hwitheta]
    have hlog_comb : -4 * Real.log (1 / 4 : ℝ) - 2 * Real.log (7 / 8 : ℝ) =
        Real.log (16384 / 49 : ℝ) := by
      have h1 : -Real.log (1 / 4 : ℝ) = Real.log 4 := by rw [← Real.log_inv]; norm_num
      have h2 : -Real.log (7 / 8 : ℝ) = Real.log (8 / 7 : ℝ) := by rw [← Real.log_inv]; norm_num
      calc -4 * Real.log (1 / 4 : ℝ) - 2 * Real.log (7 / 8 : ℝ)
          = 4 * (-Real.log (1 / 4 : ℝ)) + 2 * (-Real.log (7 / 8 : ℝ)) := by ring
        _ = 4 * Real.log 4 + 2 * Real.log (8 / 7 : ℝ) := by rw [h1, h2]
        _ = Real.log (4 ^ 4) + Real.log ((8 / 7 : ℝ) ^ 2) := by
            rw [Real.log_pow, Real.log_pow]; push_cast; ring
        _ = Real.log (16384 / 49 : ℝ) := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hlog_comb]
    have hexp4 : Real.log ((2501 / 2 : ℝ) ^ 2 / (2500 * (16384 / 49 : ℝ))) < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (2501 / 2 : ℝ) ^ 2 / (2500 * (16384 / 49 : ℝ))
          < (2.7 : ℝ) ^ 4 := by norm_num
        _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by decide)
        _ = Real.exp (((4 : ℕ) : ℝ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hexp4
    push_cast at hexp4
    linarith

/-- **Counterexample 3 to literal Lemma 1**: for `[x_m, x_M] = [1, 2]`, `n = 1`, and `Y = (4)`,
the unconstrained segment formula Eq. (8) yields `√(Y_0^2) = 4 ∉ [1, 2]`
with strictly lower unconstrained objective, whereas the constrained BD-QMAP minimizer on `[1, 2]`
is `2`. -/
theorem lemma1_unclamped_support_counterexample :
    let xm : ℝ := 1
    let xM : ℝ := 2
    let y : ℝ := 4
    let uUnconstrained : ℝ := √(y ^ 2)
    uUnconstrained ∉ Set.Icc xm xM ∧
      Real.log (uUnconstrained ^ 2) + y ^ 2 / uUnconstrained ^ 2 <
        Real.log (xM ^ 2) + y ^ 2 / xM ^ 2 ∧
      ∀ u ∈ Set.Icc xm xM,
        Real.log (xM ^ 2) + y ^ 2 / xM ^ 2 ≤ Real.log (u ^ 2) + y ^ 2 / u ^ 2 := by
  intro xm xM y uUnconstrained
  have hu_eq : uUnconstrained = 4 := by
    dsimp only [uUnconstrained, y]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hu_eq, Set.mem_Icc]
    norm_num
  · rw [hu_eq]
    dsimp only [xM, y]
    have hlog4 : Real.log 4 < 3 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4) (by norm_num)
      linarith
    have hlog2 : Real.log (2 ^ 2 : ℝ) = Real.log 4 := by norm_num
    have hlog42 : Real.log (4 ^ 2 : ℝ) = 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [hlog2, hlog42]
    linarith
  · intro u hu
    have hclamp := (scalar_segObj_ge_clamped (m := 1) (S := y ^ 2) (xm := xm) (xM := xM) (a := u)
      one_pos (sq_nonneg y) one_pos (by norm_num) hu).2
    have hmax : max xm (min xM √(y ^ 2 / 1)) = xM := by
      dsimp only [xm, xM, y]
      rw [div_one, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hmax, one_mul, one_mul] at hclamp
    exact hclamp

end Papers.arxiv_2501_11860
