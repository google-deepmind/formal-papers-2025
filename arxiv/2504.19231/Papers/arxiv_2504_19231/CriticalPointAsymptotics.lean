module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2504_19231.OptimalSplit
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Critical Point Uniqueness, Convexity, and Asymptotics for the Leading Integrity Metric
Formalizes the partial-fraction decomposition and exact Taylor remainder identity for
`integrityMetricLeading`, its strict convexity and unique interior critical point
`criticalPointLeading` on `(0, m)`, quadratic lower and upper bounds around the critical point,
and the `O(1)` asymptotic closeness between `criticalPointLeading` and the two-term asymptotic
optimal training set size `optimalTrainingSize` in Alexander Dubbs, *Test Set Sizing for the Ridge
Regression* (`arXiv:2504.19231v2`), under standard Lean axioms.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2504_19231
open Filter Real Set
open scoped Asymptotics Topology

/-! ### 1. Partial-fraction decomposition and exact Taylor identity -/

/-- Partial-fraction decomposition of `integrityMetricLeading n σ m p` in powers of `p` and
`m - p`. -/
theorem integrityMetricLeading_partialFrac (n : ℕ) (σ m p : ℝ)
    (hm : m ≠ 0) (hp : p ≠ 0) (hmp : m - p ≠ 0) :
    let N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
    integrityMetricLeading n σ m p =
      σ ^ 4 * ((N * (1 + 2 / m)) / p ^ 2 + (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / p +
        (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / (m - p)) := by
  intro N
  rw [integrityMetricLeading_def]
  field_simp [hm, hp, hmp]
  ring

/-- Exact first-order Taylor remainder identity for `p ↦ integrityMetricLeading n σ m p`
around `p₀`. -/
theorem integrityMetricLeading_taylor_eq (n : ℕ) (σ m p p₀ : ℝ)
    (hm : m ≠ 0) (hp : p ≠ 0) (hp₀ : p₀ ≠ 0) (hmp : m - p ≠ 0) (hmp₀ : m - p₀ ≠ 0) :
    let N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
    integrityMetricLeading n σ m p - integrityMetricLeading n σ m p₀ -
      deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p₀ * (p - p₀) =
      σ ^ 4 * (p - p₀) ^ 2 *
        (N * (1 + 2 / m) * (2 * p + p₀) / (p₀ ^ 3 * p ^ 2) +
          (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (p₀ ^ 2 * p) +
          (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / ((m - p₀) ^ 2 * (m - p))) := by
  intro N
  rw [(hasDerivAt_integrityMetricLeading n σ m p₀ hp₀ hmp₀).deriv]
  rw [integrityMetricLeading_def, integrityMetricLeading_def, stationaryPolyLeading_def,
    stationaryPolyLOT_def]
  have hden : p₀ ^ 3 * p ^ 2 * (m - p₀) ^ 2 * (m - p) * m ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hmp) ?_
    · exact pow_ne_zero 3 hp₀
    · exact pow_ne_zero 2 hp
    · exact pow_ne_zero 2 hmp₀
    · exact pow_ne_zero 2 hm
  field_simp [hm, hp, hp₀, hmp, hmp₀, hden]
  ring

private lemma integrityMetricLeading_taylor_strict_pos {n : ℕ} (hn : 0 < n) {σ m p p₀ : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hp : p ∈ Ioo 0 m) (hp₀ : p₀ ∈ Ioo 0 m) (hne : p ≠ p₀) :
    0 < integrityMetricLeading n σ m p - integrityMetricLeading n σ m p₀ -
      deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p₀ * (p - p₀) := by
  rw [integrityMetricLeading_taylor_eq n σ m p p₀ hm.ne' hp.1.ne' hp₀.1.ne'
    (sub_ne_zero.2 hp.2.ne') (sub_ne_zero.2 hp₀.2.ne')]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : 0 < p := hp.1
  have hp2 : 0 < m - p := sub_pos.2 hp.2
  have hp₀1 : 0 < p₀ := hp₀.1
  have hp₀2 : 0 < m - p₀ := sub_pos.2 hp₀.2
  have hdiff : p - p₀ ≠ 0 := sub_ne_zero.2 hne
  positivity

/-! ### 2. Strict convexity and unique critical point on `(0, m)` -/

/-- For `0 < n`, `0 < σ`, and `0 < m`, `p ↦ integrityMetricLeading n σ m p` is strictly convex on
`(0, m)`. -/
theorem strictConvexOn_integrityMetricLeading {n : ℕ} (hn : 0 < n) {σ m : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) :
    StrictConvexOn ℝ (Ioo 0 m) (fun p : ℝ ↦ integrityMetricLeading n σ m p) := by
  refine ⟨convex_Ioo 0 m, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let p₀ : ℝ := a * x + b * y
  have hp₀ : p₀ ∈ Ioo 0 m := (convex_Ioo 0 m) hx hy ha.le hb.le hab
  have hxp₀ : x ≠ p₀ := by
    intro h
    have : b * (x - y) = 0 := by
      dsimp only [p₀] at h
      linear_combination h + x * hab
    rcases mul_eq_zero.1 this with hb0 | hxy0
    · linarith
    · exact hxy (sub_eq_zero.1 hxy0)
  have hyp₀ : y ≠ p₀ := by
    intro h
    have : a * (y - x) = 0 := by
      dsimp only [p₀] at h
      linear_combination h + y * hab
    rcases mul_eq_zero.1 this with ha0 | hyx0
    · linarith
    · exact hxy (sub_eq_zero.1 hyx0).symm
  have htx := integrityMetricLeading_taylor_strict_pos hn hσ hm hx hp₀ hxp₀
  have hty := integrityMetricLeading_taylor_strict_pos hn hσ hm hy hp₀ hyp₀
  have ha_htx : 0 < a * (integrityMetricLeading n σ m x - integrityMetricLeading n σ m p₀ -
      deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p₀ * (x - p₀)) :=
    mul_pos ha htx
  have hb_hty : 0 < b * (integrityMetricLeading n σ m y - integrityMetricLeading n σ m p₀ -
      deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p₀ * (y - p₀)) :=
    mul_pos hb hty
  have hlin : a * (x - p₀) + b * (y - p₀) = 0 := by
    dsimp only [p₀]
    linear_combination -(a * x + b * y) * hab
  have hsum_pos : 0 <
      a * integrityMetricLeading n σ m x + b * integrityMetricLeading n σ m y -
        (a + b) * integrityMetricLeading n σ m p₀ -
        deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p₀ *
          (a * (x - p₀) + b * (y - p₀)) := by
    linarith
  rw [hab, one_mul, hlin, mul_zero, sub_zero] at hsum_pos
  simp only [smul_eq_mul]
  linarith

/-- Existence and uniqueness of a critical point of `p ↦ integrityMetricLeading n σ m p` in
`(0, m)` for `0 < n`, `0 < σ`, and `0 < m`. -/
theorem existsUnique_criticalPoint_integrityMetricLeading {n : ℕ} (hn : 0 < n) {σ m : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) :
    ∃! p_crit ∈ Ioo 0 m, deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p_crit = 0 := by
  obtain ⟨p_crit, hp_mem, _, hderiv⟩ := exists_criticalPoint_integrityMetricLeading hn hσ hm
  refine ⟨p_crit, ⟨hp_mem, hderiv⟩, ?_⟩
  intro p ⟨hp, hd⟩
  by_contra hne
  have h1 := integrityMetricLeading_taylor_strict_pos hn hσ hm hp hp_mem hne
  have h2 := integrityMetricLeading_taylor_strict_pos hn hσ hm hp_mem hp (Ne.symm hne)
  rw [hderiv, zero_mul, sub_zero] at h1
  rw [hd, zero_mul, sub_zero] at h2
  linarith

/-- The unique critical point `p_crit ∈ (0, m)` of `p ↦ integrityMetricLeading n σ m p` for
`0 < n`, `0 < σ`, and `0 < m`. -/
def criticalPointLeading {n : ℕ} (hn : 0 < n) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) : ℝ :=
  Classical.choose (exists_criticalPoint_integrityMetricLeading hn hσ hm)

/-- Definitional unfolding of `criticalPointLeading`. -/
theorem criticalPointLeading_def {n : ℕ} (hn : 0 < n) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    criticalPointLeading hn hσ hm =
      Classical.choose (exists_criticalPoint_integrityMetricLeading hn hσ hm) := rfl

/-- `criticalPointLeading hn hσ hm` lies in the open interval `(0, m)`. -/
theorem criticalPointLeading_mem {n : ℕ} (hn : 0 < n) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    criticalPointLeading hn hσ hm ∈ Ioo 0 m :=
  (Classical.choose_spec (exists_criticalPoint_integrityMetricLeading hn hσ hm)).1

/-- The derivative of `p ↦ integrityMetricLeading n σ m p` vanishes at
`criticalPointLeading hn hσ hm`. -/
theorem deriv_criticalPointLeading {n : ℕ} (hn : 0 < n) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) (criticalPointLeading hn hσ hm) = 0 :=
  (Classical.choose_spec (exists_criticalPoint_integrityMetricLeading hn hσ hm)).2.2

/-- Any critical point `p ∈ (0, m)` of `integrityMetricLeading n σ m` equals
`criticalPointLeading hn hσ hm`. -/
theorem criticalPointLeading_unique {n : ℕ} (hn : 0 < n) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m)
    {p : ℝ} (hp : p ∈ Ioo 0 m)
    (hd : deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p = 0) :
    p = criticalPointLeading hn hσ hm :=
  (existsUnique_criticalPoint_integrityMetricLeading hn hσ hm).unique ⟨hp, hd⟩
    ⟨criticalPointLeading_mem hn hσ hm, deriv_criticalPointLeading hn hσ hm⟩

/-- `criticalPointLeading hn hσ hm` is the strict global minimizer of
`integrityMetricLeading n σ m` on `(0, m)`. -/
theorem integrityMetricLeading_strictMinOn {n : ℕ} (hn : 0 < n) {σ m : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) {p : ℝ} (hp : p ∈ Ioo 0 m)
    (hne : p ≠ criticalPointLeading hn hσ hm) :
    integrityMetricLeading n σ m (criticalPointLeading hn hσ hm) <
      integrityMetricLeading n σ m p := by
  have h := integrityMetricLeading_taylor_strict_pos hn hσ hm hp
    (criticalPointLeading_mem hn hσ hm) hne
  rw [deriv_criticalPointLeading hn hσ hm, zero_mul, sub_zero] at h
  linarith

/-! ### 3. Quadratic lower and upper bounds around `criticalPointLeading` -/

private lemma sub_criticalPointLeading_ge_first_term {n : ℕ} (hn : 0 < n) {σ m p : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hp : p ∈ Ioo 0 m) :
    σ ^ 4 * (p - criticalPointLeading hn hσ hm) ^ 2 *
        ((n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + criticalPointLeading hn hσ hm) /
          (criticalPointLeading hn hσ hm ^ 3 * p ^ 2)) ≤
      integrityMetricLeading n σ m p -
        integrityMetricLeading n σ m (criticalPointLeading hn hσ hm) := by
  have hp₀ := criticalPointLeading_mem hn hσ hm
  have ht := integrityMetricLeading_taylor_eq n σ m p (criticalPointLeading hn hσ hm)
    hm.ne' hp.1.ne' hp₀.1.ne' (sub_ne_zero.2 hp.2.ne') (sub_ne_zero.2 hp₀.2.ne')
  rw [deriv_criticalPointLeading hn hσ hm, zero_mul, sub_zero] at ht
  rw [ht]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : 0 < p := hp.1
  have hp2 : 0 < m - p := sub_pos.2 hp.2
  have hp₀1 : 0 < criticalPointLeading hn hσ hm := hp₀.1
  have hp₀2 : 0 < m - criticalPointLeading hn hσ hm := sub_pos.2 hp₀.2
  have hrem2 : 0 ≤ (2 * ((n : ℝ) * ((n : ℝ) + 2)) / m ^ 2 + 4 * (n : ℝ) / m) /
      (criticalPointLeading hn hσ hm ^ 2 * p) := by positivity
  have hrem3 : 0 ≤ (2 * ((n : ℝ) * ((n : ℝ) + 2)) / m ^ 2 + 4 * (n : ℝ) / m + 2) /
      ((m - criticalPointLeading hn hσ hm) ^ 2 * (m - p)) := by positivity
  have hnonneg : 0 ≤ σ ^ 4 * (p - criticalPointLeading hn hσ hm) ^ 2 := by positivity
  nlinarith

/-- Quadratic lower bound on `f(p) - f(p₀)` in the small-`p` regime `0 < p ≤ p₀ / 2`. -/
theorem sub_criticalPointLeading_ge_of_le_half {n : ℕ} (hn : 0 < n) {σ m p : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hp : p ∈ Ioo 0 m)
    (hle : p ≤ criticalPointLeading hn hσ hm / 2) :
    σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / (4 * p ^ 2) ≤
      integrityMetricLeading n σ m p -
        integrityMetricLeading n σ m (criticalPointLeading hn hσ hm) := by
  set p₀ := criticalPointLeading hn hσ hm
  have hp₀ := criticalPointLeading_mem hn hσ hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : 0 < p := hp.1
  have hp₀1 : 0 < p₀ := hp₀.1
  have hN : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have hsq : p₀ ^ 2 / 4 ≤ (p - p₀) ^ 2 := by
    have : p₀ / 2 ≤ p₀ - p := by linarith
    nlinarith
  have h1m : 1 ≤ 1 + 2 / m := by
    have : 0 ≤ 2 / m := by positivity
    linarith
  have h2p : p₀ ≤ 2 * p + p₀ := by linarith
  have hnum : (n : ℝ) * ((n : ℝ) + 2) * p₀ ≤
      (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) := by
    calc (n : ℝ) * ((n : ℝ) + 2) * p₀
        = (n : ℝ) * ((n : ℝ) + 2) * 1 * p₀ := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) := by gcongr
  have hfrac : (n : ℝ) * ((n : ℝ) + 2) * p₀ / (p₀ ^ 3 * p ^ 2) ≤
      (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) / (p₀ ^ 3 * p ^ 2) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hmul : σ ^ 4 * (p₀ ^ 2 / 4) * ((n : ℝ) * ((n : ℝ) + 2) * p₀ / (p₀ ^ 3 * p ^ 2)) ≤
      σ ^ 4 * (p - p₀) ^ 2 *
        ((n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) / (p₀ ^ 3 * p ^ 2)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hfrac (by positivity) (by positivity)
  have heq : σ ^ 4 * (p₀ ^ 2 / 4) * ((n : ℝ) * ((n : ℝ) + 2) * p₀ / (p₀ ^ 3 * p ^ 2)) =
      σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / (4 * p ^ 2) := by
    field_simp [hp₀1.ne', hp1.ne']
  exact (heq ▸ hmul).trans (sub_criticalPointLeading_ge_first_term hn hσ hm hp)

/-- Uniform lower bound on `f(p) - f(p₀)` in the large-`p` regime `2 p₀ ≤ p < m`. -/
theorem sub_criticalPointLeading_ge_of_two_mul_le {n : ℕ} (hn : 0 < n) {σ m p : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hp : p ∈ Ioo 0 m)
    (hle : 2 * criticalPointLeading hn hσ hm ≤ p) :
    σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / criticalPointLeading hn hσ hm ^ 2 ≤
      integrityMetricLeading n σ m p -
        integrityMetricLeading n σ m (criticalPointLeading hn hσ hm) := by
  set p₀ := criticalPointLeading hn hσ hm
  have hp₀ := criticalPointLeading_mem hn hσ hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp₀1 : 0 < p₀ := hp₀.1
  have hN : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have h2p₀_mem : 2 * p₀ ∈ Ioo 0 m := ⟨by linarith, by linarith [hp.2]⟩
  have h2p₀_bound : σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / p₀ ^ 2 ≤
      integrityMetricLeading n σ m (2 * p₀) - integrityMetricLeading n σ m p₀ := by
    have h1m : 1 ≤ 1 + 2 / m := by
      have : 0 ≤ 2 / m := by positivity
      linarith
    have hnum : 4 * ((n : ℝ) * ((n : ℝ) + 2)) * p₀ ≤
        (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * (2 * p₀) + p₀) := by
      calc 4 * ((n : ℝ) * ((n : ℝ) + 2)) * p₀
          = (n : ℝ) * ((n : ℝ) + 2) * 1 * (4 * p₀) := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * (2 * p₀) + p₀) := by
          gcongr
          linarith
    have hfrac : 4 * ((n : ℝ) * ((n : ℝ) + 2)) * p₀ / (p₀ ^ 3 * (2 * p₀) ^ 2) ≤
        (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * (2 * p₀) + p₀) /
          (p₀ ^ 3 * (2 * p₀) ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hsq : (2 * p₀ - p₀) ^ 2 = p₀ ^ 2 := by ring
    have heq : σ ^ 4 * (2 * p₀ - p₀) ^ 2 *
        (4 * ((n : ℝ) * ((n : ℝ) + 2)) * p₀ / (p₀ ^ 3 * (2 * p₀) ^ 2)) =
        σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / p₀ ^ 2 := by
      rw [hsq]
      field_simp [hp₀1.ne']
      ring
    have hmul : σ ^ 4 * (2 * p₀ - p₀) ^ 2 *
        (4 * ((n : ℝ) * ((n : ℝ) + 2)) * p₀ / (p₀ ^ 3 * (2 * p₀) ^ 2)) ≤
        σ ^ 4 * (2 * p₀ - p₀) ^ 2 *
          ((n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * (2 * p₀) + p₀) /
            (p₀ ^ 3 * (2 * p₀) ^ 2)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    exact (heq ▸ hmul).trans (sub_criticalPointLeading_ge_first_term hn hσ hm h2p₀_mem)
  have hmono : integrityMetricLeading n σ m (2 * p₀) ≤ integrityMetricLeading n σ m p := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have ht1 := integrityMetricLeading_taylor_strict_pos hn hσ hm hp₀ h2p₀_mem (by linarith)
      have hlt2 := integrityMetricLeading_strictMinOn hn hσ hm h2p₀_mem (by linarith)
      have hd_pos : 0 < deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) (2 * p₀) := by
        have hmul_pos : 0 < deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) (2 * p₀) * p₀ := by
          linarith
        exact pos_of_mul_pos_left hmul_pos hp₀1.le
      have ht2 := integrityMetricLeading_taylor_strict_pos hn hσ hm hp h2p₀_mem hlt.ne'
      have hdiff : 0 < p - 2 * p₀ := sub_pos.2 hlt
      nlinarith
  linarith

/-- Quadratic lower bound on `f(p) - f(p₀)` inside the middle window `p₀ / 2 ≤ p ≤ 2 p₀`. -/
theorem sub_criticalPointLeading_ge_of_mem_Icc {n : ℕ} (hn : 0 < n) {σ m p : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hp : p ∈ Ioo 0 m)
    (hl : criticalPointLeading hn hσ hm / 2 ≤ p)
    (hu : p ≤ 2 * criticalPointLeading hn hσ hm) :
    σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / (2 * criticalPointLeading hn hσ hm ^ 4) *
        (p - criticalPointLeading hn hσ hm) ^ 2 ≤
      integrityMetricLeading n σ m p -
        integrityMetricLeading n σ m (criticalPointLeading hn hσ hm) := by
  set p₀ := criticalPointLeading hn hσ hm
  have hp₀ := criticalPointLeading_mem hn hσ hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : 0 < p := hp.1
  have hp₀1 : 0 < p₀ := hp₀.1
  have hN : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have h1m : 1 ≤ 1 + 2 / m := by
    have : 0 ≤ 2 / m := by positivity
    linarith
  have h2p : 2 * p₀ ≤ 2 * p + p₀ := by linarith
  have hnum : (n : ℝ) * ((n : ℝ) + 2) * (2 * p₀) ≤
      (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) := by
    calc (n : ℝ) * ((n : ℝ) + 2) * (2 * p₀)
        = (n : ℝ) * ((n : ℝ) + 2) * 1 * (2 * p₀) := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) := by gcongr
  have hden : p₀ ^ 3 * p ^ 2 ≤ 4 * p₀ ^ 5 := by
    have hp2 : p ^ 2 ≤ 4 * p₀ ^ 2 := by nlinarith
    nlinarith [pow_pos hp₀1 3]
  have hfrac : (n : ℝ) * ((n : ℝ) + 2) * (2 * p₀) / (4 * p₀ ^ 5) ≤
      (n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) / (p₀ ^ 3 * p ^ 2) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have heq : σ ^ 4 * (p - p₀) ^ 2 * ((n : ℝ) * ((n : ℝ) + 2) * (2 * p₀) / (4 * p₀ ^ 5)) =
      σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / (2 * p₀ ^ 4) * (p - p₀) ^ 2 := by
    field_simp [hp₀1.ne']
    ring
  have hmul : σ ^ 4 * (p - p₀) ^ 2 * ((n : ℝ) * ((n : ℝ) + 2) * (2 * p₀) / (4 * p₀ ^ 5)) ≤
      σ ^ 4 * (p - p₀) ^ 2 *
        ((n : ℝ) * ((n : ℝ) + 2) * (1 + 2 / m) * (2 * p + p₀) / (p₀ ^ 3 * p ^ 2)) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  exact (heq ▸ hmul).trans (sub_criticalPointLeading_ge_first_term hn hσ hm hp)

/-- Quadratic upper bound on `f(p) - f(p₀)` inside the middle window `p₀ / 2 ≤ p ≤ 2 p₀`
when `1 ≤ m`, `m / 2 ≤ m - p`, and `m / 2 ≤ m - p₀`. -/
theorem sub_criticalPointLeading_le_of_mem_Icc {n : ℕ} (hn : 0 < n) {σ m p : ℝ}
    (hσ : 0 < σ) (hm1 : 1 ≤ m) (hp : p ∈ Ioo 0 m)
    (hl : criticalPointLeading hn hσ (zero_lt_one.trans_le hm1) / 2 ≤ p)
    (hu : p ≤ 2 * criticalPointLeading hn hσ (zero_lt_one.trans_le hm1))
    (hmp : m / 2 ≤ m - p)
    (hmp₀ : m / 2 ≤ m - criticalPointLeading hn hσ (zero_lt_one.trans_le hm1)) :
    integrityMetricLeading n σ m p -
        integrityMetricLeading n σ m (criticalPointLeading hn hσ (zero_lt_one.trans_le hm1)) ≤
      σ ^ 4 *
        (60 * ((n : ℝ) * ((n : ℝ) + 2)) *
            ((p - criticalPointLeading hn hσ (zero_lt_one.trans_le hm1)) ^ 2 /
              criticalPointLeading hn hσ (zero_lt_one.trans_le hm1) ^ 4) +
          (4 * ((n : ℝ) * ((n : ℝ) + 2)) + 8 * (n : ℝ)) *
            ((p - criticalPointLeading hn hσ (zero_lt_one.trans_le hm1)) ^ 2 /
              (m * criticalPointLeading hn hσ (zero_lt_one.trans_le hm1) ^ 3)) +
          (16 * ((n : ℝ) * ((n : ℝ) + 2)) + 32 * (n : ℝ) + 16) *
            ((p - criticalPointLeading hn hσ (zero_lt_one.trans_le hm1)) ^ 2 / m ^ 3)) := by
  have hm : 0 < m := zero_lt_one.trans_le hm1
  set p₀ := criticalPointLeading hn hσ hm
  have hp₀ := criticalPointLeading_mem hn hσ hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : 0 < p := hp.1
  have hp2 : 0 < m - p := sub_pos.2 hp.2
  have hp₀1 : 0 < p₀ := hp₀.1
  have hp₀2 : 0 < m - p₀ := sub_pos.2 hp₀.2
  set N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  have hN : 0 < N := by dsimp only [N]; positivity
  have ht := integrityMetricLeading_taylor_eq n σ m p p₀ hm.ne' hp1.ne' hp₀1.ne' hp2.ne' hp₀2.ne'
  rw [deriv_criticalPointLeading hn hσ hm, zero_mul, sub_zero] at ht
  rw [ht]
  have hm_sq : m ≤ m ^ 2 := by nlinarith
  have hm_inv : 1 / m ≤ 1 := (div_le_iff₀ hm).2 (by linarith)
  have hm2_inv : 1 / m ^ 2 ≤ 1 / m := by
    rw [div_le_div_iff₀ (pow_pos hm 2) hm]
    nlinarith
  have ht1 : N * (1 + 2 / m) * (2 * p + p₀) / (p₀ ^ 3 * p ^ 2) ≤ 60 * N / p₀ ^ 4 := by
    have h1m : 1 + 2 / m ≤ 3 := by linarith [show 2 / m = 2 * (1 / m) by ring]
    have h2p : 2 * p + p₀ ≤ 5 * p₀ := by linarith
    have hnum : N * (1 + 2 / m) * (2 * p + p₀) ≤ 15 * N * p₀ := by
      calc N * (1 + 2 / m) * (2 * p + p₀)
          ≤ N * 3 * (5 * p₀) := by gcongr
        _ = 15 * N * p₀ := by ring
    have hden : p₀ ^ 5 / 4 ≤ p₀ ^ 3 * p ^ 2 := by
      have hp_sq : p₀ ^ 2 / 4 ≤ p ^ 2 := by nlinarith
      nlinarith [pow_pos hp₀1 3]
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : 15 * N * p₀ / (p₀ ^ 5 / 4) = 60 * N / p₀ ^ 4 := by
      field_simp [hp₀1.ne']
      ring
    linarith
  have ht2 : (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (p₀ ^ 2 * p) ≤
      (4 * N + 8 * (n : ℝ)) / (m * p₀ ^ 3) := by
    have hnum : 2 * N / m ^ 2 + 4 * (n : ℝ) / m ≤ (2 * N + 4 * (n : ℝ)) / m := by
      have : 2 * N / m ^ 2 ≤ 2 * N / m := by
        calc 2 * N / m ^ 2 = 2 * N * (1 / m ^ 2) := by ring
          _ ≤ 2 * N * (1 / m) := by gcongr
          _ = 2 * N / m := by ring
      linarith [add_div (2 * N) (4 * (n : ℝ)) m]
    have hden : p₀ ^ 3 / 2 ≤ p₀ ^ 2 * p := by nlinarith [pow_pos hp₀1 2]
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : (2 * N + 4 * (n : ℝ)) / m / (p₀ ^ 3 / 2) =
        (4 * N + 8 * (n : ℝ)) / (m * p₀ ^ 3) := by
      field_simp [hm.ne', hp₀1.ne']
      ring
    linarith
  have ht3 : (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / ((m - p₀) ^ 2 * (m - p)) ≤
      (16 * N + 32 * (n : ℝ) + 16) / m ^ 3 := by
    have hm2_one : 1 / m ^ 2 ≤ 1 := hm2_inv.trans hm_inv
    have hnum : 2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2 ≤ 2 * N + 4 * (n : ℝ) + 2 := by
      have h1 : 2 * N / m ^ 2 ≤ 2 * N := by
        calc 2 * N / m ^ 2 = 2 * N * (1 / m ^ 2) := by ring
          _ ≤ 2 * N * 1 := by gcongr
          _ = 2 * N := by ring
      have h2 : 4 * (n : ℝ) / m ≤ 4 * (n : ℝ) := by
        calc 4 * (n : ℝ) / m = 4 * (n : ℝ) * (1 / m) := by ring
          _ ≤ 4 * (n : ℝ) * 1 := by gcongr
          _ = 4 * (n : ℝ) := by ring
      linarith
    have hden : m ^ 3 / 8 ≤ (m - p₀) ^ 2 * (m - p) := by
      have hsq : m ^ 2 / 4 ≤ (m - p₀) ^ 2 := by nlinarith
      nlinarith
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : (2 * N + 4 * (n : ℝ) + 2) / (m ^ 3 / 8) =
        (16 * N + 32 * (n : ℝ) + 16) / m ^ 3 := by
      field_simp [hm.ne']
      ring
    linarith
  have hsum : N * (1 + 2 / m) * (2 * p + p₀) / (p₀ ^ 3 * p ^ 2) +
      (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (p₀ ^ 2 * p) +
      (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / ((m - p₀) ^ 2 * (m - p)) ≤
      60 * N / p₀ ^ 4 + (4 * N + 8 * (n : ℝ)) / (m * p₀ ^ 3) +
        (16 * N + 32 * (n : ℝ) + 16) / m ^ 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ σ ^ 4 * (p - p₀) ^ 2)
  refine hmul.trans_eq ?_
  ring

/-! ### 4. `O(1)` asymptotic expansion `|criticalPointLeading - optimalTrainingSize| = O(1)` -/

private lemma optimalSplitCoeff1_pos {n : ℕ} (hn : 0 < n) : 0 < optimalSplitCoeff1 n := by
  rw [optimalSplitCoeff1_def]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  positivity

private lemma tendsto_rpow_neg_atTop_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℝ ↦ m ^ (-s)) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hs)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with m hm
  exact (Real.rpow_neg hm s).symm

private lemma eventually_optimalTrainingSize_bounds (n : ℕ) (hn : 0 < n) :
    ∀ᶠ m : ℝ in atTop,
      1 ≤ m ∧
      (optimalSplitCoeff1 n / 2) * m ^ (2 / 3 : ℝ) ≤ optimalTrainingSize n m ∧
      optimalTrainingSize n m ≤ 2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ) ∧
      optimalTrainingSize n m ≤ m / 8 ∧
      m / 2 ≤ m - optimalTrainingSize n m ∧
      optimalTrainingSize n m ∈ Ioo 0 m := by
  have hc₁ : 0 < optimalSplitCoeff1 n := optimalSplitCoeff1_pos hn
  have hlim1 := tendsto_optimalTrainingSize_div_rpow_two_thirds n
  have hlim2 := tendsto_optimalTrainingSize_div_self_zero n
  have hev_lo : ∀ᶠ m : ℝ in atTop,
      optimalSplitCoeff1 n / 2 ≤ optimalTrainingSize n m / m ^ (2 / 3 : ℝ) :=
    hlim1.eventually (eventually_ge_nhds (by linarith))
  have hev_hi : ∀ᶠ m : ℝ in atTop,
      optimalTrainingSize n m / m ^ (2 / 3 : ℝ) ≤ 2 * optimalSplitCoeff1 n :=
    hlim1.eventually (eventually_le_nhds (by linarith))
  have hev_rat : ∀ᶠ m : ℝ in atTop, optimalTrainingSize n m / m ≤ 1 / 8 :=
    hlim2.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_lo, hev_hi, hev_rat] with m hm1 hlo hhi hrat
  have hm0 : 0 < m := by linarith
  have hrpos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm0 _
  have hp_lo : (optimalSplitCoeff1 n / 2) * m ^ (2 / 3 : ℝ) ≤ optimalTrainingSize n m :=
    (le_div_iff₀ hrpos).1 hlo
  have hp_hi : optimalTrainingSize n m ≤ 2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ) :=
    (div_le_iff₀ hrpos).1 hhi
  have hp_m8 : optimalTrainingSize n m ≤ m / 8 := by
    have := (div_le_iff₀ hm0).1 hrat
    linarith
  have hp_pos : 0 < optimalTrainingSize n m :=
    lt_of_lt_of_le (mul_pos (half_pos hc₁) hrpos) hp_lo
  refine ⟨hm1, hp_lo, hp_hi, hp_m8, by linarith, ⟨hp_pos, by linarith⟩⟩

/-- The derivative of `p ↦ integrityMetricLeading n σ m p` evaluated at the two-term asymptotic
split `p*(m) = optimalTrainingSize n m` decays as `O(m^{-8/3})`. -/
theorem isBigO_deriv_integrityMetricLeading_optimalTrainingSize (n : ℕ) (hn : 0 < n) (σ : ℝ) :
    (fun m : ℝ ↦ deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) (optimalTrainingSize n m))
      =O[atTop] (fun m : ℝ ↦ m ^ (-(8 / 3 : ℝ))) := by
  have hc₁ : 0 < optimalSplitCoeff1 n := optimalSplitCoeff1_pos hn
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 (isBigO_full_stationaryPoly_optimalTrainingSize n σ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0 / ((optimalSplitCoeff1 n) ^ 5 / 128), ?_⟩
  filter_upwards [eventually_optimalTrainingSize_bounds n hn, hC] with m hb hpoly
  rcases hb with ⟨hm1, hp_lo, _, _, hmp_half, hp_mem⟩
  have hm0 : 0 < m := by linarith
  have hp_ne : optimalTrainingSize n m ≠ 0 := hp_mem.1.ne'
  have hmp_ne : m - optimalTrainingSize n m ≠ 0 := (sub_pos.2 hp_mem.2).ne'
  rw [(hasDerivAt_integrityMetricLeading n σ m (optimalTrainingSize n m) hp_ne hmp_ne).deriv,
    Real.norm_eq_abs, abs_div, abs_neg]
  have hpoly' : |stationaryPolyLeading n σ m (optimalTrainingSize n m) +
      stationaryPolyLOT n σ m (optimalTrainingSize n m)| ≤ max C 0 * m ^ (8 / 3 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hm0.le _)] at hpoly
    exact hpoly.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hm0.le _))
  have hden_pos : 0 < (m - optimalTrainingSize n m) ^ 2 * (optimalTrainingSize n m) ^ 5 :=
    mul_pos (pow_pos (sub_pos.2 hp_mem.2) 2) (pow_pos hp_mem.1 5)
  have hrpow16 : m ^ 2 * (m ^ (2 / 3 : ℝ)) ^ 5 = m ^ (16 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (m ^ (2 / 3 : ℝ)) 5, ← Real.rpow_mul hm0.le,
      ← Real.rpow_natCast m 2, ← Real.rpow_add hm0]
    norm_num
  have hbase_nn : 0 ≤ (optimalSplitCoeff1 n / 2) * m ^ (2 / 3 : ℝ) :=
    mul_nonneg (half_pos hc₁).le (Real.rpow_nonneg hm0.le _)
  have hden_ge : (optimalSplitCoeff1 n) ^ 5 / 128 * m ^ (16 / 3 : ℝ) ≤
      |(m - optimalTrainingSize n m) ^ 2 * (optimalTrainingSize n m) ^ 5| := by
    rw [abs_of_pos hden_pos, ← hrpow16]
    have h1 : (m / 2) ^ 2 ≤ (m - optimalTrainingSize n m) ^ 2 := by nlinarith
    have h2 : ((optimalSplitCoeff1 n / 2) * m ^ (2 / 3 : ℝ)) ^ 5 ≤
        (optimalTrainingSize n m) ^ 5 :=
      pow_le_pow_left₀ hbase_nn hp_lo 5
    have h3 := mul_le_mul h1 h2 (pow_nonneg hbase_nn 5) (sq_nonneg (m - optimalTrainingSize n m))
    linarith [show (m / 2) ^ 2 * ((optimalSplitCoeff1 n / 2) * m ^ (2 / 3 : ℝ)) ^ 5 =
      (optimalSplitCoeff1 n) ^ 5 / 128 * (m ^ 2 * (m ^ (2 / 3 : ℝ)) ^ 5) by ring]
  have hdiv : |stationaryPolyLeading n σ m (optimalTrainingSize n m) +
        stationaryPolyLOT n σ m (optimalTrainingSize n m)| /
      |(m - optimalTrainingSize n m) ^ 2 * (optimalTrainingSize n m) ^ 5| ≤
      (max C 0 * m ^ (8 / 3 : ℝ)) /
        ((optimalSplitCoeff1 n) ^ 5 / 128 * m ^ (16 / 3 : ℝ)) :=
    div_le_div₀ (by positivity) hpoly' (by positivity) hden_ge
  have hrpow_sub : m ^ (8 / 3 : ℝ) / m ^ (16 / 3 : ℝ) = m ^ (-(8 / 3 : ℝ)) := by
    rw [← Real.rpow_sub hm0]
    norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hm0.le _)]
  refine hdiv.trans_eq ?_
  calc (max C 0 * m ^ (8 / 3 : ℝ)) /
        ((optimalSplitCoeff1 n) ^ 5 / 128 * m ^ (16 / 3 : ℝ))
      = max C 0 / ((optimalSplitCoeff1 n) ^ 5 / 128) *
          (m ^ (8 / 3 : ℝ) / m ^ (16 / 3 : ℝ)) := by ring
    _ = max C 0 / ((optimalSplitCoeff1 n) ^ 5 / 128) * m ^ (-(8 / 3 : ℝ)) := by rw [hrpow_sub]

private lemma eventually_criticalPointLeading_lt_two_mul
    {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ m : ℝ in atTop, ∀ hm : 0 < m,
      criticalPointLeading hn hσ hm < 2 * optimalTrainingSize n m := by
  have hc₁ : 0 < optimalSplitCoeff1 n := optimalSplitCoeff1_pos hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨Cd, hCd⟩ := Asymptotics.isBigO_iff.1
    (isBigO_deriv_integrityMetricLeading_optimalTrainingSize n hn σ)
  set D : ℝ := max Cd 0
  have hD : 0 ≤ D := le_max_right Cd 0
  have hlim_neg23 : Tendsto (fun m : ℝ ↦ 2 * optimalSplitCoeff1 n * D * m ^ (-(2 / 3 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 2 / 3))
  have hev_dom : ∀ᶠ m : ℝ in atTop,
      2 * optimalSplitCoeff1 n * D * m ^ (-(2 / 3 : ℝ)) <
        5 * σ ^ 4 * N / (16 * (optimalSplitCoeff1 n) ^ 2) :=
    hlim_neg23.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [eventually_optimalTrainingSize_bounds n hn, hCd, hev_dom] with
    m hb hderiv hdom hm
  rcases hb with ⟨hm1, _, hp_hi, hp_m8, _, hp_mem⟩
  set pStar := optimalTrainingSize n m
  set p₀ := criticalPointLeading hn hσ hm
  have hp₀ := criticalPointLeading_mem hn hσ hm
  have hrpos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm _
  have hpStar_pos : 0 < pStar := hp_mem.1
  have hderiv_le : |deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar| ≤
      D * m ^ (-(8 / 3 : ℝ)) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)] at hderiv
    exact hderiv.trans (mul_le_mul_of_nonneg_right (le_max_left Cd 0) (Real.rpow_nonneg hm.le _))
  by_contra hge
  push Not at hge
  have h2p_mem : 2 * pStar ∈ Ioo 0 m := ⟨by linarith, by linarith⟩
  have h2p_gt : integrityMetricLeading n σ m pStar < integrityMetricLeading n σ m (2 * pStar) := by
    have ht := integrityMetricLeading_taylor_eq n σ m (2 * pStar) pStar
      hm.ne' h2p_mem.1.ne' hpStar_pos.ne' (sub_ne_zero.2 h2p_mem.2.ne')
      (sub_ne_zero.2 hp_mem.2.ne')
    have hrem2 : 0 ≤ (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (pStar ^ 2 * (2 * pStar)) := by
      positivity
    have hrem3 : 0 ≤ (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) /
        ((m - pStar) ^ 2 * (m - 2 * pStar)) := by
      have : 0 < m - 2 * pStar := sub_pos.2 h2p_mem.2
      positivity
    have h1m : 1 ≤ 1 + 2 / m := by
      have : 0 ≤ 2 / m := by positivity
      linarith
    have hnum : 5 * N * pStar ≤ N * (1 + 2 / m) * (2 * (2 * pStar) + pStar) := by
      calc 5 * N * pStar = N * 1 * (5 * pStar) := by ring
        _ ≤ N * (1 + 2 / m) * (2 * (2 * pStar) + pStar) := by
          gcongr
          linarith
    have hfrac : 5 * N * pStar / (pStar ^ 3 * (2 * pStar) ^ 2) ≤
        N * (1 + 2 / m) * (2 * (2 * pStar) + pStar) / (pStar ^ 3 * (2 * pStar) ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hsq2 : (2 * pStar - pStar) ^ 2 = pStar ^ 2 := by ring
    have heq : σ ^ 4 * (2 * pStar - pStar) ^ 2 *
        (5 * N * pStar / (pStar ^ 3 * (2 * pStar) ^ 2)) = 5 * σ ^ 4 * N / (4 * pStar ^ 2) := by
      rw [hsq2]
      field_simp [hpStar_pos.ne']
      ring
    have hmul : σ ^ 4 * (2 * pStar - pStar) ^ 2 *
        (5 * N * pStar / (pStar ^ 3 * (2 * pStar) ^ 2)) ≤
        σ ^ 4 * (2 * pStar - pStar) ^ 2 *
          (N * (1 + 2 / m) * (2 * (2 * pStar) + pStar) / (pStar ^ 3 * (2 * pStar) ^ 2)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    have hnonneg : 0 ≤ σ ^ 4 * (2 * pStar - pStar) ^ 2 := by positivity
    have hterm1 : 5 * σ ^ 4 * N / (4 * pStar ^ 2) ≤
        σ ^ 4 * (2 * pStar - pStar) ^ 2 *
          (N * (1 + 2 / m) * (2 * (2 * pStar) + pStar) / (pStar ^ 3 * (2 * pStar) ^ 2) +
            (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (pStar ^ 2 * (2 * pStar)) +
            (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) /
              ((m - pStar) ^ 2 * (m - 2 * pStar))) := by
      nlinarith
    have h5 : 5 * σ ^ 4 * N / (16 * (optimalSplitCoeff1 n) ^ 2) * m ^ (-(4 / 3 : ℝ)) ≤
        5 * σ ^ 4 * N / (4 * pStar ^ 2) := by
      have hpStar2 : pStar ^ 2 ≤ (2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hpStar_pos.le hp_hi 2
      have hrpow43 : (m ^ (2 / 3 : ℝ)) ^ 2 = m ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (m ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hm.le]; norm_num
      have hden_le : 4 * pStar ^ 2 ≤ 16 * (optimalSplitCoeff1 n) ^ 2 * m ^ (4 / 3 : ℝ) := by
        calc 4 * pStar ^ 2 ≤ 4 * (2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ)) ^ 2 := by linarith
          _ = 16 * (optimalSplitCoeff1 n) ^ 2 * (m ^ (2 / 3 : ℝ)) ^ 2 := by ring
          _ = 16 * (optimalSplitCoeff1 n) ^ 2 * m ^ (4 / 3 : ℝ) := by rw [hrpow43]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 5 * σ ^ 4 * N)
        (by positivity : 0 < 4 * pStar ^ 2) hden_le
      have hr43 : 0 < m ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hm _
      refine le_trans ?_ hdiv
      rw [Real.rpow_neg hm.le]
      field_simp [hc₁.ne', hr43.ne']
      linarith
    have habs : |deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar * (2 * pStar - pStar)| ≤
        2 * optimalSplitCoeff1 n * D * m ^ (-(2 : ℝ)) := by
      rw [abs_mul, show 2 * pStar - pStar = pStar by ring, abs_of_pos hpStar_pos]
      calc |deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar| * pStar
          ≤ (D * m ^ (-(8 / 3 : ℝ))) * (2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ)) :=
            mul_le_mul hderiv_le hp_hi hpStar_pos.le (by positivity)
        _ = 2 * optimalSplitCoeff1 n * D * (m ^ (-(8 / 3 : ℝ)) * m ^ (2 / 3 : ℝ)) := by ring
        _ = 2 * optimalSplitCoeff1 n * D * m ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add hm]; norm_num
    have hna := neg_abs_le
      (deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar * (2 * pStar - pStar))
    have hd_prod : -(2 * optimalSplitCoeff1 n * D * m ^ (-(2 : ℝ))) ≤
        deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar * (2 * pStar - pStar) := by
      linarith
    have hm_rpow : 0 < m ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hm _
    have hdom' : 2 * optimalSplitCoeff1 n * D * m ^ (-(2 : ℝ)) <
        5 * σ ^ 4 * N / (16 * (optimalSplitCoeff1 n) ^ 2) * m ^ (-(4 / 3 : ℝ)) := by
      have hmul_dom := mul_lt_mul_of_pos_right hdom hm_rpow
      have hexp : m ^ (-(2 / 3 : ℝ)) * m ^ (-(4 / 3 : ℝ)) = m ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hm]; norm_num
      linarith [show 2 * optimalSplitCoeff1 n * D * m ^ (-(2 / 3 : ℝ)) * m ^ (-(4 / 3 : ℝ)) =
        2 * optimalSplitCoeff1 n * D * m ^ (-(2 : ℝ)) by
          rw [mul_assoc, hexp]]
    linarith
  have ht_back := integrityMetricLeading_taylor_strict_pos hn hσ hm hp_mem h2p_mem (by linarith)
  have hd2_pos : 0 < deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) (2 * pStar) := by
    have : 0 < deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) (2 * pStar) * pStar := by
      linarith
    exact pos_of_mul_pos_left this hpStar_pos.le
  have hle_2p : integrityMetricLeading n σ m (2 * pStar) ≤ integrityMetricLeading n σ m p₀ := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq]
    · have ht_fwd := integrityMetricLeading_taylor_strict_pos hn hσ hm hp₀ h2p_mem hlt.ne'
      have hdiff : 0 < p₀ - 2 * pStar := sub_pos.2 hlt
      nlinarith
  by_cases hp₀_eq : p₀ = pStar
  · rw [hp₀_eq] at hle_2p; linarith
  · have hmin := integrityMetricLeading_strictMinOn hn hσ hm hp_mem (Ne.symm hp₀_eq)
    linarith

private lemma eventually_criticalPointLeading_sub_optimalTrainingSize_bounded
    {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in atTop, ∀ hm : 0 < m,
      |criticalPointLeading hn hσ hm - optimalTrainingSize n m| ≤ C := by
  have hc₁ : 0 < optimalSplitCoeff1 n := optimalSplitCoeff1_pos hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨Cd, hCd⟩ := Asymptotics.isBigO_iff.1
    (isBigO_deriv_integrityMetricLeading_optimalTrainingSize n hn σ)
  set D : ℝ := max Cd 0
  have hD : 0 ≤ D := le_max_right Cd 0
  refine ⟨64 * (optimalSplitCoeff1 n) ^ 4 * D / (σ ^ 4 * N), ?_⟩
  filter_upwards [eventually_optimalTrainingSize_bounds n hn, hCd,
    eventually_criticalPointLeading_lt_two_mul hn hσ] with m hb hderiv hlt2 hm
  rcases hb with ⟨_, _, hp_hi, _, _, hp_mem⟩
  set pStar := optimalTrainingSize n m
  set p₀ := criticalPointLeading hn hσ hm
  have hp₀ := criticalPointLeading_mem hn hσ hm
  have hp₀_lt_two : p₀ < 2 * pStar := hlt2 hm
  have hrpos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm _
  have hpStar_pos : 0 < pStar := hp_mem.1
  have hpStar_mp : 0 < m - pStar := sub_pos.2 hp_mem.2
  have hp₀_pos : 0 < p₀ := hp₀.1
  have hp₀_mp : 0 < m - p₀ := sub_pos.2 hp₀.2
  have hderiv_le : |deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar| ≤
      D * m ^ (-(8 / 3 : ℝ)) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)] at hderiv
    exact hderiv.trans (mul_le_mul_of_nonneg_right (le_max_left Cd 0) (Real.rpow_nonneg hm.le _))
  by_cases hp₀_eq : p₀ = pStar
  · rw [hp₀_eq, sub_self, abs_zero]
    positivity
  · have ht1 := integrityMetricLeading_taylor_eq n σ m pStar p₀
      hm.ne' hpStar_pos.ne' hp₀_pos.ne' hpStar_mp.ne' hp₀_mp.ne'
    have ht2 := integrityMetricLeading_taylor_eq n σ m p₀ pStar
      hm.ne' hp₀_pos.ne' hpStar_pos.ne' hp₀_mp.ne' hpStar_mp.ne'
    rw [deriv_criticalPointLeading hn hσ hm, zero_mul, sub_zero] at ht1
    have hrem2_nonneg : 0 ≤ σ ^ 4 * (p₀ - pStar) ^ 2 *
        (N * (1 + 2 / m) * (2 * p₀ + pStar) / (pStar ^ 3 * p₀ ^ 2) +
          (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (pStar ^ 2 * p₀) +
          (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / ((m - pStar) ^ 2 * (m - p₀))) := by
      positivity
    have hrem1_tail : 0 ≤
        (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (p₀ ^ 2 * pStar) +
        (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / ((m - p₀) ^ 2 * (m - pStar)) := by
      positivity
    have h1m : 1 ≤ 1 + 2 / m := by
      have : 0 ≤ 2 / m := by positivity
      linarith
    have hnum : N * (2 * pStar) ≤ N * (1 + 2 / m) * (2 * pStar + p₀) := by
      calc N * (2 * pStar) = N * 1 * (2 * pStar) := by ring
        _ ≤ N * (1 + 2 / m) * (2 * pStar + p₀) := by gcongr; linarith
    have hden : p₀ ^ 3 * pStar ^ 2 ≤
      128 * (optimalSplitCoeff1 n) ^ 4 * m ^ (8 / 3 : ℝ) * pStar := by
      have hp₀3 : p₀ ^ 3 ≤ 8 * pStar ^ 3 :=
        (pow_le_pow_left₀ hp₀_pos.le hp₀_lt_two.le 3).trans_eq (by ring)
      have hpStar4 : pStar ^ 4 ≤ 16 * (optimalSplitCoeff1 n) ^ 4 * m ^ (8 / 3 : ℝ) := by
        have hpow := pow_le_pow_left₀ hpStar_pos.le hp_hi 4
        have hrpow8 : (m ^ (2 / 3 : ℝ)) ^ 4 = m ^ (8 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (m ^ (2 / 3 : ℝ)) 4, ← Real.rpow_mul hm.le]; norm_num
        calc pStar ^ 4 ≤ (2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ)) ^ 4 := hpow
          _ = 16 * (optimalSplitCoeff1 n) ^ 4 * (m ^ (2 / 3 : ℝ)) ^ 4 := by ring
          _ = 16 * (optimalSplitCoeff1 n) ^ 4 * m ^ (8 / 3 : ℝ) := by rw [hrpow8]
      nlinarith [pow_pos hpStar_pos 2]
    have hfrac : N * (2 * pStar) / (128 * (optimalSplitCoeff1 n) ^ 4 * m ^ (8 / 3 : ℝ) * pStar) ≤
        N * (1 + 2 / m) * (2 * pStar + p₀) / (p₀ ^ 3 * pStar ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : σ ^ 4 * (p₀ - pStar) ^ 2 *
        (N * (2 * pStar) / (128 * (optimalSplitCoeff1 n) ^ 4 * m ^ (8 / 3 : ℝ) * pStar)) =
        σ ^ 4 * N / (64 * (optimalSplitCoeff1 n) ^ 4) * m ^ (-(8 / 3 : ℝ)) *
          (p₀ - pStar) ^ 2 := by
      rw [Real.rpow_neg hm.le]
      field_simp [hc₁.ne', hrpos.ne', hpStar_pos.ne']
      ring
    have hle_sum : N * (1 + 2 / m) * (2 * pStar + p₀) / (p₀ ^ 3 * pStar ^ 2) ≤
        N * (1 + 2 / m) * (2 * pStar + p₀) / (p₀ ^ 3 * pStar ^ 2) +
          (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (p₀ ^ 2 * pStar) +
          (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / ((m - p₀) ^ 2 * (m - pStar)) := by
      linarith
    have hmul : σ ^ 4 * (p₀ - pStar) ^ 2 *
        (N * (2 * pStar) / (128 * (optimalSplitCoeff1 n) ^ 4 * m ^ (8 / 3 : ℝ) * pStar)) ≤
        σ ^ 4 * (pStar - p₀) ^ 2 *
          (N * (1 + 2 / m) * (2 * pStar + p₀) / (p₀ ^ 3 * pStar ^ 2) +
            (2 * N / m ^ 2 + 4 * (n : ℝ) / m) / (p₀ ^ 2 * pStar) +
            (2 * N / m ^ 2 + 4 * (n : ℝ) / m + 2) / ((m - p₀) ^ 2 * (m - pStar))) := by
      rw [show (pStar - p₀) ^ 2 = (p₀ - pStar) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (hfrac.trans hle_sum) (by positivity)
    have hneg_le : -deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar * (p₀ - pStar) ≤
        D * m ^ (-(8 / 3 : ℝ)) * |p₀ - pStar| := by
      calc -deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar * (p₀ - pStar)
          ≤ |-deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar * (p₀ - pStar)| :=
            le_abs_self _
        _ = |deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) pStar| * |p₀ - pStar| := by
            rw [abs_mul, abs_neg]
        _ ≤ D * m ^ (-(8 / 3 : ℝ)) * |p₀ - pStar| :=
            mul_le_mul_of_nonneg_right hderiv_le (abs_nonneg _)
    have hquad_le : σ ^ 4 * N / (64 * (optimalSplitCoeff1 n) ^ 4) * m ^ (-(8 / 3 : ℝ)) *
          (p₀ - pStar) ^ 2 ≤
        D * m ^ (-(8 / 3 : ℝ)) * |p₀ - pStar| := by
      linarith
    have habs_pos : 0 < |p₀ - pStar| := abs_pos.2 (sub_ne_zero.2 hp₀_eq)
    have hsq_abs : (p₀ - pStar) ^ 2 = |p₀ - pStar| * |p₀ - pStar| := by
      rw [← sq, sq_abs]
    rw [hsq_abs, ← mul_assoc] at hquad_le
    have hcancel : σ ^ 4 * N / (64 * (optimalSplitCoeff1 n) ^ 4) * m ^ (-(8 / 3 : ℝ)) *
          |p₀ - pStar| ≤ D * m ^ (-(8 / 3 : ℝ)) :=
      (mul_le_mul_iff_of_pos_right habs_pos).1 hquad_le
    have hrpow_pos : 0 < m ^ (-(8 / 3 : ℝ)) := Real.rpow_pos_of_pos hm _
    have hcancel_swap : σ ^ 4 * N / (64 * (optimalSplitCoeff1 n) ^ 4) * |p₀ - pStar| *
          m ^ (-(8 / 3 : ℝ)) ≤ D * m ^ (-(8 / 3 : ℝ)) := by
      simpa only [mul_right_comm] using hcancel
    have hcancel2 : σ ^ 4 * N / (64 * (optimalSplitCoeff1 n) ^ 4) * |p₀ - pStar| ≤ D :=
      (mul_le_mul_iff_of_pos_right hrpow_pos).1 hcancel_swap
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hcancel2
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Natural-number total sample size wrapper for `criticalPointLeading`, returning `0` when
`m = 0`. -/
def criticalPointLeadingNat {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (m : ℕ) : ℝ :=
  if hm : 0 < m then criticalPointLeading hn hσ (Nat.cast_pos.2 hm) else 0

/-- Simplification of `criticalPointLeadingNat` for positive `m`. -/
@[simp]
theorem criticalPointLeadingNat_pos {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {m : ℕ} (hm : 0 < m) :
    criticalPointLeadingNat hn hσ m = criticalPointLeading hn hσ (Nat.cast_pos.2 hm) := by
  unfold criticalPointLeadingNat
  split_ifs
  rfl

/-- Simplification of `criticalPointLeadingNat` at `m = 0`. -/
@[simp]
theorem criticalPointLeadingNat_zero {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    criticalPointLeadingNat hn hσ 0 = 0 := by
  unfold criticalPointLeadingNat
  split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

/-- The exact critical point `criticalPointLeadingNat hn hσ m` differs from the two-term
asymptotic formula `optimalTrainingSize n m` by `O(1)` as `m → ∞`. -/
theorem isBigO_criticalPointLeading_sub_optimalTrainingSize (n : ℕ) (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) :
    (fun m : ℕ ↦ criticalPointLeadingNat hn hσ m - optimalTrainingSize n (m : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := eventually_criticalPointLeading_sub_optimalTrainingSize_bounded hn hσ
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, ?_⟩
  have hC_nat := tendsto_natCast_atTop_atTop.eventually hC
  filter_upwards [hC_nat, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  rw [criticalPointLeadingNat_pos hn hσ hm_pos, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one,
    mul_one]
  exact (hm hmR).trans (le_max_left C 0)

/-- For all sufficiently large `m : ℕ`, `criticalPointLeadingNat hn hσ m` lies in the
asymptotic window `[(c₁(n) / 2) m^{2/3}, 2 c₁(n) m^{2/3}]` and satisfies `p_crit ≤ m / 8`. -/
theorem eventually_bounds_criticalPointLeading (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ m : ℕ in atTop,
      (optimalSplitCoeff1 n / 2) * (m : ℝ) ^ (2 / 3 : ℝ) ≤ criticalPointLeadingNat hn hσ m ∧
        criticalPointLeadingNat hn hσ m ≤ 2 * optimalSplitCoeff1 n * (m : ℝ) ^ (2 / 3 : ℝ) ∧
        criticalPointLeadingNat hn hσ m ≤ (m : ℝ) / 8 := by
  have hc₁ : 0 < optimalSplitCoeff1 n := optimalSplitCoeff1_pos hn
  obtain ⟨C, hC⟩ := eventually_criticalPointLeading_sub_optimalTrainingSize_bounded hn hσ
  have hlim1 := tendsto_optimalTrainingSize_div_rpow_two_thirds n
  have hlim2 := tendsto_optimalTrainingSize_div_self_zero n
  have hC_rpow : Tendsto (fun m : ℝ ↦ C / m ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℝ ↦ C * m ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 2 / 3))
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with m hm
    rw [Real.rpow_neg hm, ← div_eq_mul_inv]
  have hC_self : Tendsto (fun m : ℝ ↦ C / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev_lo : ∀ᶠ m : ℝ in atTop,
      optimalSplitCoeff1 n / 2 ≤
        optimalTrainingSize n m / m ^ (2 / 3 : ℝ) - C / m ^ (2 / 3 : ℝ) :=
    (hlim1.sub hC_rpow).eventually (eventually_ge_nhds (by linarith))
  have hev_hi : ∀ᶠ m : ℝ in atTop,
      optimalTrainingSize n m / m ^ (2 / 3 : ℝ) + C / m ^ (2 / 3 : ℝ) ≤
        2 * optimalSplitCoeff1 n :=
    (hlim1.add hC_rpow).eventually (eventually_le_nhds (by linarith))
  have hev_m8 : ∀ᶠ m : ℝ in atTop,
      optimalTrainingSize n m / m + C / m ≤ 1 / 8 :=
    (hlim2.add hC_self).eventually (eventually_le_nhds (by norm_num))
  have hev_real : ∀ᶠ m : ℝ in atTop, ∀ hm : 0 < m,
      (optimalSplitCoeff1 n / 2) * m ^ (2 / 3 : ℝ) ≤ criticalPointLeading hn hσ hm ∧
        criticalPointLeading hn hσ hm ≤ 2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ) ∧
        criticalPointLeading hn hσ hm ≤ m / 8 := by
    filter_upwards [hC, hev_lo, hev_hi, hev_m8] with m hdiff hlo hhi hm8 hm
    have hrpos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm _
    have habs := abs_le.1 (hdiff hm)
    have h1 : (optimalSplitCoeff1 n / 2) * m ^ (2 / 3 : ℝ) ≤ criticalPointLeading hn hσ hm := by
      rw [← sub_div] at hlo
      have := (le_div_iff₀ hrpos).1 hlo
      linarith [habs.1]
    have h2 : criticalPointLeading hn hσ hm ≤ 2 * optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ) := by
      rw [← add_div] at hhi
      have := (div_le_iff₀ hrpos).1 hhi
      linarith [habs.2]
    have h3 : criticalPointLeading hn hσ hm ≤ m / 8 := by
      rw [← add_div] at hm8
      have := (div_le_iff₀ hm).1 hm8
      linarith [habs.2]
    exact ⟨h1, h2, h3⟩
  have hev_nat := tendsto_natCast_atTop_atTop.eventually hev_real
  filter_upwards [hev_nat, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  rw [criticalPointLeadingNat_pos hn hσ hm_pos]
  exact hm hmR

end Papers.arxiv_2504_19231
end
