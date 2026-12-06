module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.IID.Occurrence
public import Papers.arxiv_2508_03826.TolerantL1Poisson
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Empirical `ℓ₁` Testing, Clamped Polynomial Moments, and Product Expectations

Probabilistic and analytic helper lemmas used by `Papers.arxiv_2508_03826.TolerantL1`:

- `Papers.arxiv_2508_03826.empL1`, `Papers.arxiv_2508_03826.empL1Tester`, and
  `Papers.arxiv_2508_03826.empL1Tester_tolerant`: empirical `ℓ₁` tolerant tester on finite domains
  (used both as a small-support regime and exported alongside `TolerantL1`).
- Clamped estimator bounds, Poisson polynomial-estimator expectation and variance via
  `shiftedDescEst`, empirical sign-flip bias bounds, and `piFin` expectation / variance-of-sum.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal Polynomial
open Cslib.DistributionTesting Cslib.Probability.PMF Filter Topology

public section

section EmpiricalFallback

/-- Empirical `ℓ₁` distance `∑ a, |occurrenceCount x a / N - q a|` on a finite domain `α`. -/
noncomputable def empL1 {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (x : Fin N → α) (q : PMF α) : ℝ :=
  ∑ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - (q a).toReal|

theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hts : ∑ a : α, p a = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional α)]
    exact p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), hts, ENNReal.toReal_one]

private theorem sum_iid_occurrenceCount_sub {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (a : α) :
    ∀ N : ℕ, ∑ x : Fin N → α, (iid p N x).toReal *
      ((occurrenceCount x a : ℝ) - (N : ℝ) * (p a).toReal) = 0
  | 0 => by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [occurrenceCount_eq_sum]
  | N + 1 => by
    rw [sum_iid_succ_mul]
    have ih := sum_iid_occurrenceCount_sub p a N
    have hinner : ∀ b : α,
        (∑ x : Fin N → α, (iid p N x).toReal *
          ((occurrenceCount (Fin.cons b x) a : ℝ) - ((N + 1 : ℕ) : ℝ) * (p a).toReal)) =
          (if b = a then (1 : ℝ) else 0) - (p a).toReal := by
      intro b
      have hsplit : ∀ x : Fin N → α,
          (iid p N x).toReal *
            ((occurrenceCount (Fin.cons b x) a : ℝ) - ((N + 1 : ℕ) : ℝ) * (p a).toReal) =
          ((if b = a then (1 : ℝ) else 0) - (p a).toReal) * (iid p N x).toReal +
            (iid p N x).toReal * ((occurrenceCount x a : ℝ) - (N : ℝ) * (p a).toReal) := by
        intro x
        rw [occurrenceCount_cons]
        push_cast
        ring
      simp_rw [hsplit, Finset.sum_add_distrib, ih, add_zero, ← Finset.mul_sum,
        sum_toReal_pmf (iid p N), mul_one]
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_pmf p, one_mul]
    have h1 : (∑ b : α, (p b).toReal * if b = a then (1 : ℝ) else 0) = (p a).toReal := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h1, sub_self]

private theorem sum_iid_occurrenceCount_sub_sq {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (a : α) :
    ∀ N : ℕ, ∑ x : Fin N → α, (iid p N x).toReal *
      ((occurrenceCount x a : ℝ) - (N : ℝ) * (p a).toReal) ^ 2 =
      (N : ℝ) * (p a).toReal * (1 - (p a).toReal)
  | 0 => by
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [occurrenceCount_eq_sum]
  | N + 1 => by
    rw [sum_iid_succ_mul]
    have ih0 := sum_iid_occurrenceCount_sub p a N
    have ih2 := sum_iid_occurrenceCount_sub_sq p a N
    have hinner : ∀ b : α,
        (∑ x : Fin N → α, (iid p N x).toReal *
          ((occurrenceCount (Fin.cons b x) a : ℝ) - ((N + 1 : ℕ) : ℝ) * (p a).toReal) ^ 2) =
          ((if b = a then (1 : ℝ) else 0) - (p a).toReal) ^ 2 +
            (N : ℝ) * (p a).toReal * (1 - (p a).toReal) := by
      intro b
      have hsplit : ∀ x : Fin N → α,
          (iid p N x).toReal *
            ((occurrenceCount (Fin.cons b x) a : ℝ) - ((N + 1 : ℕ) : ℝ) * (p a).toReal) ^ 2 =
          (((if b = a then (1 : ℝ) else 0) - (p a).toReal) ^ 2) * (iid p N x).toReal +
            2 * ((if b = a then (1 : ℝ) else 0) - (p a).toReal) *
              ((iid p N x).toReal * ((occurrenceCount x a : ℝ) - (N : ℝ) * (p a).toReal)) +
            (iid p N x).toReal * ((occurrenceCount x a : ℝ) - (N : ℝ) * (p a).toReal) ^ 2 := by
        intro x
        rw [occurrenceCount_cons]
        push_cast
        ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal_pmf (iid p N),
        ih0, ih2, mul_one, mul_zero, add_zero]
    simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf p, one_mul]
    have hvar1 : (∑ b : α, (p b).toReal * ((if b = a then (1 : ℝ) else 0) - (p a).toReal) ^ 2) =
        (p a).toReal * (1 - (p a).toReal) := by
      have hexp : ∀ b : α,
          (p b).toReal * ((if b = a then (1 : ℝ) else 0) - (p a).toReal) ^ 2 =
          (1 - 2 * (p a).toReal) * ((p b).toReal * if b = a then (1 : ℝ) else 0) +
            (p b).toReal * (p a).toReal ^ 2 := by
        intro b
        by_cases hb : b = a
        · simp [hb]; ring
        · simp [hb]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal_pmf p,
        one_mul]
      have h1 : (∑ b : α, (p b).toReal * if b = a then (1 : ℝ) else 0) = (p a).toReal := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [h1]
      ring
    rw [hvar1]
    push_cast
    ring

private theorem sum_iid_empL1_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N : ℕ} (hN : 0 < N) :
    ∑ x : Fin N → α, (iid p N x).toReal * (empL1 x p) ^ 2 ≤ (Fintype.card α : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcs : ∀ x : Fin N → α,
      (empL1 x p) ^ 2 ≤ (Fintype.card α : ℝ) *
        ∑ a : α, ((occurrenceCount x a : ℝ) / (N : ℝ) - (p a).toReal) ^ 2 := by
    intro x
    unfold empL1
    let g : α → ℝ := fun a ↦ |(occurrenceCount x a : ℝ) / (N : ℝ) - (p a).toReal|
    have hnn : 0 ≤ ∑ a : α, ∑ b : α, (g a - g b) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
    have hexp : ∑ a : α, ∑ b : α, (g a - g b) ^ 2 =
        2 * ((Fintype.card α : ℝ) * ∑ a : α, (g a) ^ 2 - (∑ a : α, g a) ^ 2) := by
      have hsub : ∀ a b : α, (g a - g b) ^ 2 = (g a) ^ 2 + (g b) ^ 2 - 2 * (g a * g b) :=
        fun a b ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hsq_eq : ∑ a : α, (g a) ^ 2 =
        ∑ a : α, ((occurrenceCount x a : ℝ) / (N : ℝ) - (p a).toReal) ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ sq_abs _
    rw [← hsq_eq]
    change (∑ a : α, g a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a : α, (g a) ^ 2
    linarith
  calc ∑ x : Fin N → α, (iid p N x).toReal * (empL1 x p) ^ 2
      ≤ ∑ x : Fin N → α, (iid p N x).toReal *
          ((Fintype.card α : ℝ) *
            ∑ a : α, ((occurrenceCount x a : ℝ) / (N : ℝ) - (p a).toReal) ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hcs x) ENNReal.toReal_nonneg
    _ = (Fintype.card α : ℝ) / (N : ℝ) ^ 2 *
          ∑ a : α, ∑ x : Fin N → α, (iid p N x).toReal *
            ((occurrenceCount x a : ℝ) - (N : ℝ) * (p a).toReal) ^ 2 := by
        have hstep1 :
            (∑ x : Fin N → α, (iid p N x).toReal *
              ((Fintype.card α : ℝ) *
                ∑ a : α, ((occurrenceCount x a : ℝ) / (N : ℝ) - (p a).toReal) ^ 2)) =
            (Fintype.card α : ℝ) *
              ∑ x : Fin N → α, ∑ a : α,
                (iid p N x).toReal * ((occurrenceCount x a : ℝ) / (N : ℝ) - (p a).toReal) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hstep1, Finset.sum_comm, div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
        field_simp
    _ = (Fintype.card α : ℝ) / (N : ℝ) ^ 2 *
          ∑ a : α, (N : ℝ) * (p a).toReal * (1 - (p a).toReal) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ sum_iid_occurrenceCount_sub_sq p a N
    _ ≤ (Fintype.card α : ℝ) / (N : ℝ) ^ 2 * ∑ a : α, (N : ℝ) * (p a).toReal := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
        have hle1 : 1 - (p a).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p a)]
        exact mul_le_of_le_one_right (mul_nonneg hN_pos.le ENNReal.toReal_nonneg) hle1
    _ = (Fintype.card α : ℝ) / (N : ℝ) := by
        rw [← Finset.mul_sum, sum_toReal_pmf p, mul_one]
        have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
        field_simp

/-- Finite-domain deterministic empirical-`ℓ₁` threshold tester: accepts iff `empL1 x q ≤ τ`. -/
noncomputable def empL1Tester {α : Type*} [Fintype α] [DecidableEq α]
    (q : PMF α) (N : ℕ) (τ : ℝ) : (Fin N → α) → PMF Bool :=
  fun x ↦ PMF.pure (decide (empL1 x q ≤ τ))

private theorem empL1_triangle {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (x : Fin N → α) (p q : PMF α) :
    empL1 x q ≤ 2 * dist p q + empL1 x p ∧ 2 * dist p q - empL1 x p ≤ empL1 x q := by
  have h2dist : 2 * dist p q = ∑ a : α, |(p a).toReal - (q a).toReal| := by
    rw [Cslib.Probability.PMF.dist_eq]; ring
  rw [h2dist]
  unfold empL1
  constructor
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h := abs_sub_le ((occurrenceCount x a : ℝ) / (N : ℝ)) (p a).toReal (q a).toReal
    linarith
  · rw [sub_le_iff_le_add, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h := abs_sub_le (p a).toReal ((occurrenceCount x a : ℝ) / (N : ℝ)) (q a).toReal
    rw [abs_sub_comm (p a).toReal ((occurrenceCount x a : ℝ) / (N : ℝ))] at h
    linarith

/-- Correctness of the finite-domain empirical-`ℓ₁` tolerant tester at confidence `0.8 = 4 / 5`. -/
theorem empL1Tester_tolerant {α : Type*} [Fintype α] [DecidableEq α]
    (q : PMF α) {ε₁ ε₂ : ℝ} (hgap : ε₁ < ε₂) {N : ℕ}
    (hN : (20 : ℝ) * (Fintype.card α : ℝ) / (ε₂ - ε₁) ^ 2 ≤ (N : ℝ)) (hN_pos : 0 < N) :
    (∀ p : PMF α, 2 * dist p q < ε₁ →
      4 / 5 ≤ acceptProb (empL1Tester q N ((ε₁ + ε₂) / 2)) p) ∧
    (∀ p : PMF α, ε₂ ≤ 2 * dist p q →
      acceptProb (empL1Tester q N ((ε₁ + ε₂) / 2)) p ≤ 1 / 5) := by
  let t : ℝ := (ε₂ - ε₁) / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hmarkov : ∀ p : PMF α,
      (∑ x : Fin N → α, (iid p N x).toReal * if t ≤ empL1 x p then (1 : ℝ) else 0) ≤ 1 / 5 := by
    intro p
    have h1 : t ^ 2 *
        (∑ x : Fin N → α, (iid p N x).toReal * if t ≤ empL1 x p then (1 : ℝ) else 0) ≤
        ∑ x : Fin N → α, (iid p N x).toReal * (empL1 x p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hle
      · rw [mul_one, mul_comm (t ^ 2)]
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hle) ENNReal.toReal_nonneg
      · rw [mul_zero, mul_zero]
        positivity
    have h2 := h1.trans (sum_iid_empL1_sq_le p hN_pos)
    have hdiv : (Fintype.card α : ℝ) / ((N : ℝ) * t ^ 2) ≤ 1 / 5 := by
      have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hkey : 5 * (Fintype.card α : ℝ) ≤ (N : ℝ) * t ^ 2 := by
        have hmul := (div_le_iff₀ (by positivity : 0 < (ε₂ - ε₁) ^ 2)).mp hN
        have ht2 : t ^ 2 = (ε₂ - ε₁) ^ 2 / 4 := by dsimp only [t]; ring
        rw [ht2]
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : (∑ x : Fin N → α, (iid p N x).toReal * if t ≤ empL1 x p then (1 : ℝ) else 0) ≤
        (Fintype.card α : ℝ) / ((N : ℝ) * t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have := (le_div_iff₀ hN_pos').mp h2
      linarith
    exact h3.trans hdiv
  constructor
  · intro p hp
    unfold empL1Tester
    rw [acceptProb_pure_eq_one_sub]
    have hle : (∑ x : Fin N → α, (iid p N x).toReal *
        if (!decide (empL1 x q ≤ (ε₁ + ε₂) / 2)) then (1 : ℝ) else 0) ≤
        ∑ x : Fin N → α, (iid p N x).toReal * if t ≤ empL1 x p then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hfail : empL1 x q ≤ (ε₁ + ε₂) / 2
      · simp only [hfail, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
      · have ht_le : t ≤ empL1 x p := by
          have htri := (empL1_triangle x p q).1
          dsimp only [t]
          linarith
        simp [hfail, ht_le]
    linarith [hmarkov p]
  · intro p hp
    unfold empL1Tester
    rw [acceptProb_pure]
    have hle : (∑ x : Fin N → α, (iid p N x).toReal *
        if decide (empL1 x q ≤ (ε₁ + ε₂) / 2) then (1 : ℝ) else 0) ≤
        ∑ x : Fin N → α, (iid p N x).toReal * if t ≤ empL1 x p then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hacc : empL1 x q ≤ (ε₁ + ε₂) / 2
      · have ht_le : t ≤ empL1 x p := by
          have htri := (empL1_triangle x p q).2
          dsimp only [t]
          linarith
        simp [hacc, ht_le]
      · simp only [hacc, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    exact hle.trans (hmarkov p)

end EmpiricalFallback

section ClampingAndNumeric

/-- Symmetric clamping of `x` to `[-M, M]`. -/
def clamp (M x : ℝ) : ℝ := max (-M) (min M x)

theorem clamp_def (M x : ℝ) : clamp M x = max (-M) (min M x) := by unfold clamp; rfl

theorem abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clamp M x| ≤ M := by
  unfold clamp
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem abs_clamp_sub_le {M : ℝ} (hM : 0 < M) (x : ℝ) : |clamp M x - x| ≤ x ^ 2 / M := by
  unfold clamp
  by_cases h1 : M < x
  · have hmin : min M x = M := min_eq_left h1.le
    have hmax : max (-M) M = M := max_eq_right (by linarith)
    rw [hmin, hmax, abs_of_neg (by linarith), neg_sub, le_div_iff₀ hM]
    nlinarith [sq_nonneg (x - M)]
  · push Not at h1
    rw [min_eq_right h1]
    by_cases h2 : x < -M
    · rw [max_eq_left h2.le, abs_of_pos (by linarith), le_div_iff₀ hM]
      nlinarith [sq_nonneg (x + M)]
    · push Not at h2
      rw [max_eq_right h2, sub_self, abs_zero]
      positivity

theorem abs_clamp_sub_target_le {M x μ : ℝ} (hμ : |μ| ≤ M) : |clamp M x - μ| ≤ |x - μ| := by
  unfold clamp
  rw [abs_le] at hμ
  by_cases h1 : M < x
  · rw [min_eq_left h1.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · push Not at h1
    rw [min_eq_right h1]
    by_cases h2 : x < -M
    · rw [max_eq_left h2.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · push Not at h2
      rw [max_eq_right h2]

theorem sq_sum_range_le {n : ℕ} (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, f i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (f i - f j) ^ 2 =
      2 * ((n : ℝ) * ∑ i ∈ Finset.range n, (f i) ^ 2 - (∑ i ∈ Finset.range n, f i) ^ 2) := by
    have hsub : ∀ i j : ℕ, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) :=
      fun i j ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem tsum_cauchy_schwarz {α : Type*} (w f g : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf2 : Summable (fun x ↦ (f x) ^ 2 * w x))
    (hg2 : Summable (fun x ↦ (g x) ^ 2 * w x))
    (hfg : Summable (fun x ↦ |f x * g x| * w x)) :
    (∑' x, f x * g x * w x) ^ 2 ≤ (∑' x, (f x) ^ 2 * w x) * (∑' x, (g x) ^ 2 * w x) := by
  have h1 : Summable (fun x ↦ f x * g x * w x) :=
    Summable.of_norm_bounded hfg fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
  set A := ∑' x, (f x) ^ 2 * w x
  set B := ∑' x, (g x) ^ 2 * w x
  set C := ∑' x, f x * g x * w x
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := by
    intro t
    have hterm : Summable (fun x ↦ (t * f x - g x) ^ 2 * w x) := by
      have heq : (fun x ↦ (t * f x - g x) ^ 2 * w x) =
          fun x ↦ t ^ 2 * ((f x) ^ 2 * w x) - 2 * t * (f x * g x * w x) + (g x) ^ 2 * w x := by
        ext x; ring
      rw [heq]
      exact ((hf2.mul_left _).sub (h1.mul_left _)).add hg2
    have hnn : 0 ≤ ∑' x, (t * f x - g x) ^ 2 * w x :=
      tsum_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw x)
    have heq : ∑' x, (t * f x - g x) ^ 2 * w x = A * t ^ 2 - 2 * C * t + B := by
      have hfun : (fun x ↦ (t * f x - g x) ^ 2 * w x) =
          fun x ↦ t ^ 2 * ((f x) ^ 2 * w x) - 2 * t * (f x * g x * w x) + (g x) ^ 2 * w x := by
        ext x; ring
      rw [hfun, ((hf2.mul_left _).sub (h1.mul_left _)).tsum_add hg2,
        (hf2.mul_left _).tsum_sub (h1.mul_left _), tsum_mul_left, tsum_mul_left]
      ring
    linarith
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hne
      have hq := hquad ((B + 1) / (2 * C))
      rw [hA0, zero_mul, zero_sub] at hq
      have hmul : 2 * C * ((B + 1) / (2 * C)) = B + 1 := by field_simp
      linarith
    rw [hA0, hC0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne (tsum_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw x))
      (Ne.symm hA0)
    have hq := hquad (C / A)
    have hsimp : A * (C / A) ^ 2 - 2 * C * (C / A) + B = B - C ^ 2 / A := by
      have := hA_pos.ne'
      field_simp; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos] at hq
    linarith

theorem mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (_hx : 0 ≤ x) :
    x * Real.exp (-a * x) ≤ 1 / a := by
  have hexp : a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  nlinarith

theorem sq_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-a * x) ≤ 2 / a ^ 2 := by
  have hexp : (a * x) ^ 2 / 2 ≤ Real.exp (a * x) := by
    have h2 : (a * x) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp (a * x) :=
      Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) 2
    simpa [Nat.factorial_two] using h2
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

end ClampingAndNumeric

section PoissonMomentsAndTail

private lemma poissonPMF_abs_pow_summable {lam : ℝ} (hlam : 0 ≤ lam) (d : ℕ) :
    Summable (fun Z : ℕ ↦ (Z : ℝ) ^ d * (poissonPMF lam hlam Z).toReal) :=
  poissonPMF_summable_pow lam hlam d

theorem summable_shiftedDescEst_sq_poisson {lam p q : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p)
    (j : ℕ) :
    Summable (fun Z : ℕ ↦ (shiftedDescEst lam q j Z) ^ 2 *
      (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
  have h1 : ∀ Z : ℕ, |shiftedDescEst lam q j Z| ≤
      (∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * |q| ^ (j - r) / lam ^ r) *
        ((Z : ℝ) + 1) ^ j := by
    intro Z
    rw [shiftedDescEst_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast,
      abs_of_nonneg (pow_nonneg hlam.le _)]
    have hdesc : (Nat.descFactorial Z r : ℝ) ≤ ((Z : ℝ) + 1) ^ j := by
      have hdesc_le : Nat.descFactorial Z r ≤ Z ^ r := Nat.descFactorial_le_pow Z r
      have hzr : (Z : ℝ) ^ r ≤ ((Z : ℝ) + 1) ^ r := by gcongr; linarith
      have hrj : ((Z : ℝ) + 1) ^ r ≤ ((Z : ℝ) + 1) ^ j :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) Z]) hr_le
      exact (le_trans (by exact_mod_cast hdesc_le) hzr).trans hrj
    calc (Nat.choose j r : ℝ) * |q| ^ (j - r) * (Nat.descFactorial Z r : ℝ) / lam ^ r
        = ((Nat.choose j r : ℝ) * |q| ^ (j - r) / lam ^ r) * (Nat.descFactorial Z r : ℝ) := by
          ring
      _ ≤ ((Nat.choose j r : ℝ) * |q| ^ (j - r) / lam ^ r) * ((Z : ℝ) + 1) ^ j :=
          mul_le_mul_of_nonneg_left hdesc (by positivity)
      _ = (Nat.choose j r : ℝ) * |q| ^ (j - r) / lam ^ r * ((Z : ℝ) + 1) ^ j := rfl
  set K := ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * |q| ^ (j - r) / lam ^ r
  have hsumm : Summable (fun Z : ℕ ↦ K ^ 2 * ((Z : ℝ) + 1) ^ (2 * j) *
      (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
    have heq : (fun Z : ℕ ↦ K ^ 2 * ((Z : ℝ) + 1) ^ (2 * j) *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) =
        fun Z : ℕ ↦ ∑ d ∈ Finset.range (2 * j + 1),
          (K ^ 2 * (Nat.choose (2 * j) d : ℝ)) *
            ((Z : ℝ) ^ d * (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
      ext Z
      rw [add_pow]
      simp only [one_pow, mul_one, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [heq]
    exact summable_sum fun d _ ↦
      (poissonPMF_summable_pow (lam * p) (mul_nonneg hlam.le hp) d).mul_left _
  refine Summable.of_nonneg_of_le (fun Z ↦ by positivity) (fun Z ↦ ?_) hsumm
  have hsq : (shiftedDescEst lam q j Z) ^ 2 ≤ K ^ 2 * ((Z : ℝ) + 1) ^ (2 * j) := by
    have h2 := sq_le_sq' (abs_le.mp (h1 Z)).1 (abs_le.mp (h1 Z)).2
    have hpow : (K * ((Z : ℝ) + 1) ^ j) ^ 2 = K ^ 2 * ((Z : ℝ) + 1) ^ (2 * j) := by
      rw [mul_pow, ← pow_mul, mul_comm j 2]
    linarith
  exact mul_le_mul_of_nonneg_right hsq ENNReal.toReal_nonneg

theorem summable_polyDescEst_sq_poisson (c : ℕ → ℝ) (m : ℕ) {lam p q₀ : ℝ}
    (hlam : 0 < lam) (hp : 0 ≤ p) :
    Summable (fun Z : ℕ ↦
      (∑ j ∈ Finset.range (m + 1), c j * shiftedDescEst lam q₀ j Z) ^ 2 *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
  have hdom : Summable (fun Z : ℕ ↦
      ((m + 1 : ℝ) * ∑ j ∈ Finset.range (m + 1), (c j) ^ 2 * (shiftedDescEst lam q₀ j Z) ^ 2) *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
    have heq : (fun Z : ℕ ↦
        ((m + 1 : ℝ) * ∑ j ∈ Finset.range (m + 1), (c j) ^ 2 * (shiftedDescEst lam q₀ j Z) ^ 2) *
          (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) =
        fun Z : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
          ((m + 1 : ℝ) * (c j) ^ 2) * ((shiftedDescEst lam q₀ j Z) ^ 2 *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
      ext Z
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact summable_sum fun j _ ↦
      (summable_shiftedDescEst_sq_poisson hlam hp j).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun Z ↦ ?_) hdom
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have hcs := sq_sum_range_le (n := m + 1) fun j ↦ c j * shiftedDescEst lam q₀ j Z
  push_cast at hcs ⊢
  refine hcs.trans ?_
  gcongr with j _
  rw [mul_pow]

theorem tsum_polyDescEst_eq (P : ℝ[X]) (m : ℕ) (hdeg : P.natDegree ≤ m)
    {lam p q₀ scale : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p) :
    ∑' Z : ℕ, (∑ j ∈ Finset.range (m + 1),
        (P.coeff j * scale ^ j) * shiftedDescEst lam q₀ j Z) *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal =
      P.eval (scale * (p - q₀)) := by
  have hsumm : ∀ j ∈ Finset.range (m + 1),
      Summable (fun Z : ℕ ↦ (P.coeff j * scale ^ j) *
        (shiftedDescEst lam q₀ j Z * (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) := by
    intro j _
    have habs := summable_shiftedDescEst_sq_poisson (q := q₀) hlam hp j
    have h1 : Summable (fun Z : ℕ ↦
        ((shiftedDescEst lam q₀ j Z) ^ 2 + 1) *
          (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
      have heq : (fun Z : ℕ ↦ ((shiftedDescEst lam q₀ j Z) ^ 2 + 1) *
          (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) =
          fun Z : ℕ ↦ (shiftedDescEst lam q₀ j Z) ^ 2 *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal +
            (1 : ℝ) * (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal := by
        ext Z; ring
      rw [heq]
      exact habs.add ((poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 0).congr fun Z ↦ by
        simp)
    have hlin : Summable (fun Z : ℕ ↦ shiftedDescEst lam q₀ j Z *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
      refine Summable.of_norm_bounded h1 fun Z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle : |shiftedDescEst lam q₀ j Z| ≤ (shiftedDescEst lam q₀ j Z) ^ 2 + 1 := by
        nlinarith [sq_abs (shiftedDescEst lam q₀ j Z)]
      exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
    exact hlin.mul_left _
  have heq : (fun Z : ℕ ↦ (∑ j ∈ Finset.range (m + 1),
      (P.coeff j * scale ^ j) * shiftedDescEst lam q₀ j Z) *
      (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) =
      fun Z : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (P.coeff j * scale ^ j) *
        (shiftedDescEst lam q₀ j Z * (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
    ext Z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, Summable.tsum_finsetSum hsumm]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (∑' Z : ℕ, (P.coeff j * scale ^ j) *
        (shiftedDescEst lam q₀ j Z * (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) =
        P.coeff j * (scale * (p - q₀)) ^ j := by
    intro j _
    rw [tsum_mul_left, tsum_shiftedDescEst hlam hp j, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

theorem var_polyDescEst_le (c : ℕ → ℝ) (m : ℕ) {lam p q₀ : ℝ}
    (hlam : 0 < lam) (hp : 0 ≤ p) :
    ∑' Z : ℕ, ((∑ j ∈ Finset.range (m + 1), c j * shiftedDescEst lam q₀ j Z) -
        ∑ j ∈ Finset.range (m + 1), c j * (p - q₀) ^ j) ^ 2 *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal ≤
      ((m : ℝ) + 1) * ∑ j ∈ Finset.range (m + 1), (c j) ^ 2 *
        ∑ r ∈ Finset.Icc 1 j, (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) *
          (p / lam) ^ r * (p - q₀) ^ (2 * (j - r)) := by
  set P := poissonPMF (lam * p) (mul_nonneg hlam.le hp)
  have h1 : ∀ Z : ℕ,
      ((∑ j ∈ Finset.range (m + 1), c j * shiftedDescEst lam q₀ j Z) -
        ∑ j ∈ Finset.range (m + 1), c j * (p - q₀) ^ j) ^ 2 * (P Z).toReal ≤
      ∑ j ∈ Finset.range (m + 1), ((m : ℝ) + 1) * (c j) ^ 2 *
        ((shiftedDescEst lam q₀ j Z - (p - q₀) ^ j) ^ 2 * (P Z).toReal) := by
    intro Z
    have hdiff : (∑ j ∈ Finset.range (m + 1), c j * shiftedDescEst lam q₀ j Z) -
        ∑ j ∈ Finset.range (m + 1), c j * (p - q₀) ^ j =
        ∑ j ∈ Finset.range (m + 1), c j * (shiftedDescEst lam q₀ j Z - (p - q₀) ^ j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff]
    have hcs := sq_sum_range_le (n := m + 1)
      fun j ↦ c j * (shiftedDescEst lam q₀ j Z - (p - q₀) ^ j)
    push_cast at hcs
    have hmul := mul_le_mul_of_nonneg_right hcs (ENNReal.toReal_nonneg (a := P Z))
    refine hmul.trans_eq ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsumm_j : ∀ j : ℕ, Summable (fun Z : ℕ ↦
      (shiftedDescEst lam q₀ j Z - (p - q₀) ^ j) ^ 2 * (P Z).toReal) := by
    intro j
    have h0 : Summable (fun Z : ℕ ↦ (P Z).toReal) :=
      (poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 0).congr fun Z ↦ by simp [P]
    have h1j : Summable (fun Z : ℕ ↦ shiftedDescEst lam q₀ j Z * (P Z).toReal) := by
      have hdom : Summable (fun Z : ℕ ↦
          ((shiftedDescEst lam q₀ j Z) ^ 2 + 1) * (P Z).toReal) := by
        have heq : (fun Z : ℕ ↦ ((shiftedDescEst lam q₀ j Z) ^ 2 + 1) * (P Z).toReal) =
            fun Z : ℕ ↦ (shiftedDescEst lam q₀ j Z) ^ 2 * (P Z).toReal + (P Z).toReal := by
          ext Z; ring
        rw [heq]
        exact (summable_shiftedDescEst_sq_poisson hlam hp j).add h0
      refine Summable.of_norm_bounded hdom fun Z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle : |shiftedDescEst lam q₀ j Z| ≤ (shiftedDescEst lam q₀ j Z) ^ 2 + 1 := by
        nlinarith [sq_abs (shiftedDescEst lam q₀ j Z)]
      exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
    have heq : (fun Z : ℕ ↦ (shiftedDescEst lam q₀ j Z - (p - q₀) ^ j) ^ 2 * (P Z).toReal) =
        fun Z : ℕ ↦ (shiftedDescEst lam q₀ j Z) ^ 2 * (P Z).toReal -
          2 * (p - q₀) ^ j * (shiftedDescEst lam q₀ j Z * (P Z).toReal) +
          (p - q₀) ^ (2 * j) * (P Z).toReal := by
      ext Z; ring
    rw [heq]
    exact (((summable_shiftedDescEst_sq_poisson hlam hp j).sub (h1j.mul_left _)).add
      (h0.mul_left _))
  have hsumm_lhs : Summable (fun Z : ℕ ↦
      ((∑ j ∈ Finset.range (m + 1), c j * shiftedDescEst lam q₀ j Z) -
        ∑ j ∈ Finset.range (m + 1), c j * (p - q₀) ^ j) ^ 2 * (P Z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) h1 ?_
    exact summable_sum fun j _ ↦ (hsumm_j j).mul_left _
  have hsumm_rhs : Summable (fun Z : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
      ((m : ℝ) + 1) * (c j) ^ 2 * ((shiftedDescEst lam q₀ j Z - (p - q₀) ^ j) ^ 2 *
        (P Z).toReal)) :=
    summable_sum fun j _ ↦ (hsumm_j j).mul_left _
  refine (hsumm_lhs.tsum_le_tsum h1 hsumm_rhs).trans ?_
  rw [Summable.tsum_finsetSum (fun j _ ↦ (hsumm_j j).mul_left _), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [tsum_mul_left, mul_assoc]
  refine le_of_eq ?_
  congr 2
  have h0 : ∑' Z : ℕ, (P Z).toReal = 1 := by
    have h1m := poissonPMF_tsum_descFactorial (lam * p) (mul_nonneg hlam.le hp) 0
    simp [P] at h1m ⊢
  have h0s : Summable (fun Z : ℕ ↦ (P Z).toReal) :=
    (poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 0).congr fun Z ↦ by simp [P]
  have h1s : Summable (fun Z : ℕ ↦ shiftedDescEst lam q₀ j Z * (P Z).toReal) := by
    have hdom : Summable (fun Z : ℕ ↦ ((shiftedDescEst lam q₀ j Z) ^ 2 + 1) * (P Z).toReal) := by
      have heq : (fun Z : ℕ ↦ ((shiftedDescEst lam q₀ j Z) ^ 2 + 1) * (P Z).toReal) =
          fun Z : ℕ ↦ (shiftedDescEst lam q₀ j Z) ^ 2 * (P Z).toReal + (P Z).toReal := by
        ext Z; ring
      rw [heq]
      exact (summable_shiftedDescEst_sq_poisson hlam hp j).add h0s
    refine Summable.of_norm_bounded hdom fun Z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : |shiftedDescEst lam q₀ j Z| ≤ (shiftedDescEst lam q₀ j Z) ^ 2 + 1 := by
      nlinarith [sq_abs (shiftedDescEst lam q₀ j Z)]
    exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
  have hexp : (fun Z : ℕ ↦ (shiftedDescEst lam q₀ j Z - (p - q₀) ^ j) ^ 2 * (P Z).toReal) =
      fun Z : ℕ ↦ (shiftedDescEst lam q₀ j Z) ^ 2 * (P Z).toReal -
        2 * (p - q₀) ^ j * (shiftedDescEst lam q₀ j Z * (P Z).toReal) +
        (p - q₀) ^ (2 * j) * (P Z).toReal := by
    ext Z; ring
  rw [hexp, ((summable_shiftedDescEst_sq_poisson hlam hp j).sub (h1s.mul_left _)).tsum_add
    (h0s.mul_left _), (summable_shiftedDescEst_sq_poisson hlam hp j).tsum_sub (h1s.mul_left _),
    tsum_mul_left, tsum_mul_left, h0, tsum_shiftedDescEst hlam hp j,
    tsum_shiftedDescEst_sq hlam hp j]
  have hsplit : ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) *
        (p / lam) ^ r * (p - q₀) ^ (2 * (j - r)) =
      (p - q₀) ^ (2 * j) +
        ∑ r ∈ Finset.Icc 1 j, (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) *
          (p / lam) ^ r * (p - q₀) ^ (2 * (j - r)) := by
    have hico : Finset.Ico (0 + 1) (j + 1) = Finset.Icc 1 j := by
      ext x; simp
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos j),
      Finset.sum_insert (by simp), hico]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, Nat.factorial_zero, pow_zero,
      mul_one, one_mul, Nat.sub_zero]
  rw [hsplit]
  have hpow : (p - q₀) ^ j * (p - q₀) ^ j = (p - q₀) ^ (2 * j) := by
    rw [← pow_add, two_mul]
  linarith

theorem emp_poisson_moments {lam p q₀ : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p) :
    Summable (fun Z : ℕ ↦ ((Z : ℝ) / lam - p) ^ 2 *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) ∧
    Summable (fun Z : ℕ ↦ |(Z : ℝ) / lam - q₀| *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) ∧
    Summable (fun Z : ℕ ↦ |(Z : ℝ) / lam - q₀| ^ 2 *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) ∧
    ∑' Z : ℕ, ((Z : ℝ) / lam - p) ^ 2 *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal = p / lam := by
  set P := poissonPMF (lam * p) (mul_nonneg hlam.le hp)
  have h0s : Summable (fun Z : ℕ ↦ (P Z).toReal) :=
    (poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 0).congr fun Z ↦ by simp [P]
  have h1s : Summable (fun Z : ℕ ↦ (Z : ℝ) * (P Z).toReal) :=
    (poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 1).congr fun Z ↦ by simp [P]
  have h2s : Summable (fun Z : ℕ ↦ (Z : ℝ) ^ 2 * (P Z).toReal) :=
    poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 2
  have hvar_summ : Summable (fun Z : ℕ ↦ ((Z : ℝ) / lam - p) ^ 2 * (P Z).toReal) := by
    have heq : (fun Z : ℕ ↦ ((Z : ℝ) / lam - p) ^ 2 * (P Z).toReal) =
        fun Z : ℕ ↦ lam⁻¹ ^ 2 * ((Z : ℝ) ^ 2 * (P Z).toReal) -
          2 * p / lam * ((Z : ℝ) * (P Z).toReal) + p ^ 2 * (P Z).toReal := by
      ext Z; ring
    rw [heq]
    exact ((h2s.mul_left _).sub (h1s.mul_left _)).add (h0s.mul_left _)
  have habs2_summ : Summable (fun Z : ℕ ↦ |(Z : ℝ) / lam - q₀| ^ 2 * (P Z).toReal) := by
    have heq : (fun Z : ℕ ↦ |(Z : ℝ) / lam - q₀| ^ 2 * (P Z).toReal) =
        fun Z : ℕ ↦ lam⁻¹ ^ 2 * ((Z : ℝ) ^ 2 * (P Z).toReal) -
          2 * q₀ / lam * ((Z : ℝ) * (P Z).toReal) + q₀ ^ 2 * (P Z).toReal := by
      ext Z; rw [sq_abs]; ring
    rw [heq]
    exact ((h2s.mul_left _).sub (h1s.mul_left _)).add (h0s.mul_left _)
  have habs_summ : Summable (fun Z : ℕ ↦ |(Z : ℝ) / lam - q₀| * (P Z).toReal) := by
    have hdom : Summable (fun Z : ℕ ↦ lam⁻¹ * ((Z : ℝ) * (P Z).toReal) + |q₀| * (P Z).toReal) :=
      (h1s.mul_left _).add (h0s.mul_left _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun Z ↦ ?_) hdom
    have htri : |(Z : ℝ) / lam - q₀| ≤ lam⁻¹ * (Z : ℝ) + |q₀| := by
      calc |(Z : ℝ) / lam - q₀| ≤ |(Z : ℝ) / lam| + |q₀| := abs_sub _ _
        _ = lam⁻¹ * (Z : ℝ) + |q₀| := by
            rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlam.le), div_eq_mul_inv, mul_comm]
    calc |(Z : ℝ) / lam - q₀| * (P Z).toReal ≤ (lam⁻¹ * (Z : ℝ) + |q₀|) * (P Z).toReal :=
          mul_le_mul_of_nonneg_right htri ENNReal.toReal_nonneg
      _ = _ := by ring
  have hvar_eq : ∑' Z : ℕ, ((Z : ℝ) / lam - p) ^ 2 * (P Z).toReal = p / lam := by
    have heq : (fun Z : ℕ ↦ ((Z : ℝ) / lam - p) ^ 2 * (P Z).toReal) =
        fun Z : ℕ ↦ lam⁻¹ ^ 2 * (((Z : ℝ) - lam * p) ^ 2 * (P Z).toReal) := by
      ext Z
      have hne : lam ≠ 0 := hlam.ne'
      field_simp
    rw [heq, tsum_mul_left, poissonPMF_tsum_sq_sub]
    have hne : lam ≠ 0 := hlam.ne'
    field_simp
  exact ⟨hvar_summ, habs_summ, habs2_summ, hvar_eq⟩

theorem emp_sign_flip_bias_le {lam p q₀ : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p)
    {tailProb : ℝ}
    (htail : (if q₀ ≤ p then
        ((poissonPMF (lam * p) (mul_nonneg hlam.le hp)).toOuterMeasure
          {Z : ℕ | (Z : ℝ) ≤ lam * q₀}).toReal
      else
        ((poissonPMF (lam * p) (mul_nonneg hlam.le hp)).toOuterMeasure
          {Z : ℕ | lam * q₀ ≤ (Z : ℝ)}).toReal) ≤ tailProb) :
    abs ((∑' Z : ℕ, |(Z : ℝ) / lam - q₀| *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) - |p - q₀|) ≤
      2 * Real.sqrt (tailProb * (p / lam)) := by
  classical
  set P := poissonPMF (lam * p) (mul_nonneg hlam.le hp)
  have hm := emp_poisson_moments hlam hp (q₀ := q₀)
  have h0s : Summable (fun Z : ℕ ↦ (P Z).toReal) :=
    (poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 0).congr fun Z ↦ by simp [P]
  have h1s : Summable (fun Z : ℕ ↦ (Z : ℝ) * (P Z).toReal) :=
    (poissonPMF_abs_pow_summable (mul_nonneg hlam.le hp) 1).congr fun Z ↦ by simp [P]
  have hmean : ∑' Z : ℕ, ((Z : ℝ) / lam - q₀) * (P Z).toReal = p - q₀ := by
    have heq : (fun Z : ℕ ↦ ((Z : ℝ) / lam - q₀) * (P Z).toReal) =
        fun Z : ℕ ↦ lam⁻¹ * ((Z : ℝ) * (P Z).toReal) - q₀ * (P Z).toReal := by
      ext Z; ring
    have h0 : ∑' Z : ℕ, (P Z).toReal = 1 := by
      have h1m := poissonPMF_tsum_descFactorial (lam * p) (mul_nonneg hlam.le hp) 0
      simp [P] at h1m ⊢
    have h1 : ∑' Z : ℕ, (Z : ℝ) * (P Z).toReal = lam * p := poissonPMF_tsum_mean _ _
    rw [heq, (h1s.mul_left _).tsum_sub (h0s.mul_left _), tsum_mul_left, tsum_mul_left, h1, h0]
    have hne : lam ≠ 0 := hlam.ne'
    field_simp
  let E_set : Set ℕ := if q₀ ≤ p then {Z : ℕ | (Z : ℝ) ≤ lam * q₀} else {Z : ℕ | lam * q₀ ≤ (Z : ℝ)}
  have hprob_eq : (P.toOuterMeasure E_set).toReal =
      ∑' Z : ℕ, (if Z ∈ E_set then (1 : ℝ) else 0) * (P Z).toReal := by
    have hts : P.toOuterMeasure E_set ≠ ⊤ := by
      have := P.tsum_coe
      rw [PMF.toOuterMeasure_apply]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
        calc ∑' a, E_set.indicator P a ≤ ∑' a, P a :=
              tsum_le_tsum (fun a ↦ Set.indicator_le_self _ _ _)
          _ = 1 := this)
    have hne : ∀ a : ℕ, E_set.indicator P a ≠ ⊤ := fun a ↦ by
      by_cases ha : a ∈ E_set
      · simpa [ha] using P.apply_ne_top a
      · simp [ha]
    have hts' : (∑' a : ℕ, E_set.indicator P a).toReal =
        ∑' a : ℕ, (E_set.indicator P a).toReal :=
      ENNReal.tsum_toReal_eq hne
    rw [PMF.toOuterMeasure_apply, hts']
    refine tsum_congr fun Z ↦ ?_
    by_cases hZ : Z ∈ E_set
    · simp [hZ]
    · simp [hZ]
  have hpt : ∀ Z : ℕ,
      abs (|(Z : ℝ) / lam - q₀| - (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam)) ≤
        2 * ((if Z ∈ E_set then (1 : ℝ) else 0) * |(Z : ℝ) / lam - p|) := by
    intro Z
    by_cases hqp : q₀ ≤ p
    · simp only [hqp, ↓reduceIte, E_set, Set.mem_ofPred_eq]
      by_cases hZq : (Z : ℝ) ≤ lam * q₀
      · have hZl : (Z : ℝ) / lam ≤ q₀ := (div_le_iff₀ hlam).mpr (by linarith)
        have h1 : |(Z : ℝ) / lam - q₀| = q₀ - (Z : ℝ) / lam := by
          rw [abs_of_nonpos (by linarith), neg_sub]
        have h2 : |(Z : ℝ) / lam - p| = p - (Z : ℝ) / lam := by
          rw [abs_of_nonpos (by linarith), neg_sub]
        have h3 : q₀ - (Z : ℝ) / lam - ((Z : ℝ) / lam - q₀) = 2 * (q₀ - (Z : ℝ) / lam) := by
          ring
        rw [h1, h2, h3, abs_of_nonneg (by linarith), ite_eq_left_of_eq_true _ _ (eq_true hZq),
          one_mul]
        linarith
      · have hZl : q₀ < (Z : ℝ) / lam := (lt_div_iff₀ hlam).mpr (by linarith)
        have h1 : |(Z : ℝ) / lam - q₀| = (Z : ℝ) / lam - q₀ := abs_of_pos (by linarith)
        rw [h1, sub_self, abs_zero]
        positivity
    · simp only [hqp, ↓reduceIte, E_set, Set.mem_ofPred_eq]
      by_cases hZq : lam * q₀ ≤ (Z : ℝ)
      · have hZl : q₀ ≤ (Z : ℝ) / lam := (le_div_iff₀ hlam).mpr (by linarith)
        have h1 : |(Z : ℝ) / lam - q₀| = (Z : ℝ) / lam - q₀ := abs_of_nonneg (by linarith)
        have h2 : |(Z : ℝ) / lam - p| = (Z : ℝ) / lam - p := abs_of_nonneg (by linarith)
        have h3 : (Z : ℝ) / lam - q₀ - (q₀ - (Z : ℝ) / lam) = 2 * ((Z : ℝ) / lam - q₀) := by
          ring
        rw [h1, h2, h3, abs_of_nonneg (by linarith), ite_eq_left_of_eq_true _ _ (eq_true hZq),
          one_mul]
        linarith
      · have hZl : (Z : ℝ) / lam < q₀ := (div_lt_iff₀ hlam).mpr (by linarith)
        have h1 : |(Z : ℝ) / lam - q₀| = q₀ - (Z : ℝ) / lam := by
          rw [abs_of_neg (by linarith), neg_sub]
        rw [h1, sub_self, abs_zero]
        positivity
  have hsgn_summ : Summable (fun Z : ℕ ↦
      (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam) * (P Z).toReal) := by
    by_cases hqp : q₀ ≤ p
    · simp only [hqp, ↓reduceIte]
      have heq : (fun Z : ℕ ↦ ((Z : ℝ) / lam - q₀) * (P Z).toReal) =
          fun Z : ℕ ↦ lam⁻¹ * ((Z : ℝ) * (P Z).toReal) - q₀ * (P Z).toReal := by
        ext Z; ring
      rw [heq]; exact (h1s.mul_left _).sub (h0s.mul_left _)
    · simp only [hqp, ↓reduceIte]
      have heq : (fun Z : ℕ ↦ (q₀ - (Z : ℝ) / lam) * (P Z).toReal) =
          fun Z : ℕ ↦ q₀ * (P Z).toReal - lam⁻¹ * ((Z : ℝ) * (P Z).toReal) := by
        ext Z; ring
      rw [heq]; exact (h0s.mul_left _).sub (h1s.mul_left _)
  have hsgn_tsum : (∑' Z : ℕ, (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam) *
      (P Z).toReal) = |p - q₀| := by
    by_cases hqp : q₀ ≤ p
    · simp only [hqp, ↓reduceIte]
      rw [hmean, abs_of_nonneg (by linarith)]
    · simp only [hqp, ↓reduceIte]
      have heq : (fun Z : ℕ ↦ (q₀ - (Z : ℝ) / lam) * (P Z).toReal) =
          fun Z : ℕ ↦ -(((Z : ℝ) / lam - q₀) * (P Z).toReal) := by
        ext Z; ring
      rw [heq, tsum_neg, hmean, abs_of_neg (by linarith), neg_sub]
  have hdiff_summ : Summable (fun Z : ℕ ↦
      (|(Z : ℝ) / lam - q₀| - (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam)) *
        (P Z).toReal) := by
    have heq : (fun Z : ℕ ↦
        (|(Z : ℝ) / lam - q₀| - (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam)) *
          (P Z).toReal) =
        fun Z : ℕ ↦ |(Z : ℝ) / lam - q₀| * (P Z).toReal -
          (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam) * (P Z).toReal := by
      ext Z; ring
    rw [heq]; exact hm.2.1.sub hsgn_summ
  have hbind_summ : Summable (fun Z : ℕ ↦
      (if Z ∈ E_set then (1 : ℝ) else 0) * |(Z : ℝ) / lam - p| * (P Z).toReal) := by
    have hdom : Summable (fun Z : ℕ ↦ (((Z : ℝ) / lam - p) ^ 2 + 1) * (P Z).toReal) := by
      have heq : (fun Z : ℕ ↦ (((Z : ℝ) / lam - p) ^ 2 + 1) * (P Z).toReal) =
          fun Z : ℕ ↦ ((Z : ℝ) / lam - p) ^ 2 * (P Z).toReal + (P Z).toReal := by
        ext Z; ring
      rw [heq]; exact hm.1.add h0s
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun Z ↦ ?_) hdom
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    by_cases hZ : Z ∈ E_set
    · simp only [hZ, ↓reduceIte, one_mul]
      nlinarith [sq_abs ((Z : ℝ) / lam - p)]
    · simp only [hZ, ↓reduceIte, zero_mul]
      positivity
  have hcs := tsum_cauchy_schwarz (fun Z : ℕ ↦ (P Z).toReal)
    (fun Z : ℕ ↦ if Z ∈ E_set then (1 : ℝ) else 0) (fun Z : ℕ ↦ |(Z : ℝ) / lam - p|)
    (fun Z ↦ ENNReal.toReal_nonneg)
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun Z ↦ by
      by_cases hZ : Z ∈ E_set <;> simp [hZ, ENNReal.toReal_nonneg]) h0s)
    (hm.1.congr fun Z ↦ by rw [sq_abs])
    (hbind_summ.congr fun Z ↦ by
      by_cases hZ : Z ∈ E_set <;> simp [hZ])
  have hind_sq : (∑' Z : ℕ, (if Z ∈ E_set then (1 : ℝ) else 0) ^ 2 * (P Z).toReal) =
      (P.toOuterMeasure E_set).toReal := by
    rw [hprob_eq]
    refine tsum_congr fun Z ↦ ?_
    by_cases hZ : Z ∈ E_set <;> simp [hZ]
  have hvar_sq : (∑' Z : ℕ, |(Z : ℝ) / lam - p| ^ 2 * (P Z).toReal) = p / lam := by
    simpa only [sq_abs] using hm.2.2.2
  rw [hind_sq, hvar_sq] at hcs
  have hcs_sqrt : (∑' Z : ℕ,
      (if Z ∈ E_set then (1 : ℝ) else 0) * |(Z : ℝ) / lam - p| * (P Z).toReal) ≤
      Real.sqrt (tailProb * (p / lam)) := by
    have hsq_le : (∑' Z : ℕ,
        (if Z ∈ E_set then (1 : ℝ) else 0) * |(Z : ℝ) / lam - p| * (P Z).toReal) ^ 2 ≤
        tailProb * (p / lam) := by
      refine hcs.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hqp : q₀ ≤ p <;> simp only [E_set, hqp, ↓reduceIte] at htail ⊢ <;> exact htail
    exact (Real.le_sqrt_of_sq_le hsq_le)
  calc abs ((∑' Z : ℕ, |(Z : ℝ) / lam - q₀| * (P Z).toReal) - |p - q₀|)
      = |∑' Z : ℕ, (|(Z : ℝ) / lam - q₀| -
          (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam)) * (P Z).toReal| := by
          rw [← hsgn_tsum, ← hm.2.1.tsum_sub hsgn_summ]
          congr 1; refine tsum_congr fun Z ↦ by ring
    _ ≤ ∑' Z : ℕ, abs (|(Z : ℝ) / lam - q₀| -
          (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam)) * (P Z).toReal := by
          have habs_s : Summable (fun Z : ℕ ↦ abs (|(Z : ℝ) / lam - q₀| -
              (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam)) * (P Z).toReal) :=
            Summable.of_nonneg_of_le (fun _ ↦ by positivity)
              (fun Z ↦ mul_le_mul_of_nonneg_right (hpt Z) ENNReal.toReal_nonneg)
              (by simpa [mul_assoc] using hbind_summ.mul_left 2)
          have hnorm := norm_tsum_le_tsum_norm (habs_s.congr fun Z ↦ by
            rw [← abs_of_nonneg ENNReal.toReal_nonneg, ← abs_mul, ← Real.norm_eq_abs])
          simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hnorm
    _ ≤ ∑' Z : ℕ, 2 * ((if Z ∈ E_set then (1 : ℝ) else 0) * |(Z : ℝ) / lam - p| *
          (P Z).toReal) := by
          have habs_s : Summable (fun Z : ℕ ↦ abs (|(Z : ℝ) / lam - q₀| -
              (if q₀ ≤ p then (Z : ℝ) / lam - q₀ else q₀ - (Z : ℝ) / lam)) * (P Z).toReal) :=
            Summable.of_nonneg_of_le (fun _ ↦ by positivity)
              (fun Z ↦ mul_le_mul_of_nonneg_right (hpt Z) ENNReal.toReal_nonneg)
              (by simpa [mul_assoc] using hbind_summ.mul_left 2)
          refine habs_s.tsum_le_tsum (fun Z ↦ ?_) (hbind_summ.mul_left 2)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hpt Z) ENNReal.toReal_nonneg
    _ = 2 * ∑' Z : ℕ, (if Z ∈ E_set then (1 : ℝ) else 0) * |(Z : ℝ) / lam - p| *
          (P Z).toReal := tsum_mul_left
    _ ≤ 2 * Real.sqrt (tailProb * (p / lam)) := by linarith

end PoissonMomentsAndTail

section PiFinExpectation

private lemma tsum_piFin_eq_one {n : ℕ} (P : Fin n → PMF ℕ) :
    ∑' c : Fin n → ℕ, (piFin P c).toReal = 1 := by
  have h1 : (∑' c : Fin n → ℕ, (piFin P c).toReal) = (∑' c : Fin n → ℕ, piFin P c).toReal :=
    (ENNReal.tsum_toReal_eq fun c ↦ (piFin P).apply_ne_top c).symm
  rw [h1, (piFin P).tsum_coe, ENNReal.toReal_one]

private lemma summable_piFin_toReal {n : ℕ} (P : Fin n → PMF ℕ) :
    Summable (fun c : Fin n → ℕ ↦ (piFin P c).toReal) :=
  ENNReal.summable_toReal (by rw [(piFin P).tsum_coe]; exact ENNReal.one_ne_top)

theorem piFin_tsum_single {k : ℕ} (P : Fin k → PMF ℕ) (i : Fin k) (f : ℕ → ℝ)
    (hf : Summable (fun z : ℕ ↦ |f z| * (P i z).toReal)) :
    Summable (fun c : Fin k → ℕ ↦ f (c i) * (piFin P c).toReal) ∧
    (∑' c : Fin k → ℕ, f (c i) * (piFin P c).toReal) =
      ∑' z : ℕ, f z * (P i z).toReal := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  subst hk'
  let P' : Fin k' → PMF ℕ := fun r ↦ P (i.succAbove r)
  let e : (ℕ × (Fin k' → ℕ)) ≃ (Fin (k' + 1) → ℕ) :=
    { toFun := fun p ↦ i.insertNth p.1 p.2
      invFun := fun c ↦ (c i, fun r ↦ c (i.succAbove r))
      left_inv := fun ⟨z, c'⟩ ↦ by ext <;> simp
      right_inv := fun c ↦ by
        ext j
        exact Fin.succAboveCases i (by simp) (by simp) j }
  have hinv_eq : ∀ z c', (e (z, c')) i = z := fun z c' ↦ by
    simp [e]
  have hprod_eq : ∀ z c', (piFin P (e (z, c'))).toReal =
      (P i z).toReal * (piFin P' c').toReal := by
    intro z c'
    rw [piFin_apply, piFin_apply, Fin.prod_univ_succAbove _ i, ENNReal.toReal_mul,
      ENNReal.toReal_prod, ENNReal.toReal_prod]
    congr 1
    · rw [hinv_eq]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [e, P']
  have hf_s : Summable (fun z : ℕ ↦ f z * (P i z).toReal) :=
    Summable.of_norm_bounded hf fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hmul_s : Summable (fun p : ℕ × (Fin k' → ℕ) ↦
      (f p.1 * (P i p.1).toReal) * (piFin P' p.2).toReal) := by
    have hnorm : Summable (fun p : ℕ × (Fin k' → ℕ) ↦
        (|f p.1| * (P i p.1).toReal) * (piFin P' p.2).toReal) :=
      hf.mul_of_nonneg (summable_piFin_toReal P') (fun _ ↦ by positivity)
        (fun _ ↦ ENNReal.toReal_nonneg)
    refine Summable.of_norm_bounded hnorm fun ⟨z, c'⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
  have he_s : Summable (fun c : Fin (k' + 1) → ℕ ↦ f (c i) * (piFin P c).toReal) := by
    rw [← e.summable_iff]
    refine hmul_s.congr fun ⟨z, c'⟩ ↦ ?_
    simp only [Function.comp_apply, hinv_eq, hprod_eq]; ring
  refine ⟨he_s, ?_⟩
  rw [← e.tsum_eq]
  have hcongr : (fun p : ℕ × (Fin k' → ℕ) ↦ f ((e p) i) * (piFin P (e p)).toReal) =
      fun p ↦ (f p.1 * (P i p.1).toReal) * (piFin P' p.2).toReal := by
    ext ⟨z, c'⟩
    rw [hinv_eq, hprod_eq]; ring
  rw [hcongr]
  have hhas := (hf_s.hasSum.mul (summable_piFin_toReal P').hasSum hmul_s).tsum_eq
  rw [tsum_piFin_eq_one P', mul_one] at hhas
  exact hhas

theorem piFin_tsum_pair_offdiag {k : ℕ} (P : Fin k → PMF ℕ) {i j : Fin k} (hij : i ≠ j)
    (f g : ℕ → ℝ) (hf : Summable (fun n : ℕ ↦ |f n| * (P i n).toReal))
    (hg : Summable (fun n : ℕ ↦ |g n| * (P j n).toReal)) :
    Summable (fun c : Fin k → ℕ ↦ f (c i) * g (c j) * (piFin P c).toReal) ∧
    (∑' c : Fin k → ℕ, f (c i) * g (c j) * (piFin P c).toReal) =
      (∑' m : ℕ, f m * (P i m).toReal) * (∑' n : ℕ, g n * (P j n).toReal) := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  subst hk'
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let P' : Fin k' → PMF ℕ := fun r ↦ P (i.succAbove r)
  let e : (ℕ × (Fin k' → ℕ)) ≃ (Fin (k' + 1) → ℕ) :=
    { toFun := fun p ↦ i.insertNth p.1 p.2
      invFun := fun c ↦ (c i, fun r ↦ c (i.succAbove r))
      left_inv := fun ⟨z, c'⟩ ↦ by ext <;> simp
      right_inv := fun c ↦ by
        ext t
        exact Fin.succAboveCases i (by simp) (by simp) t }
  have h1 : ∀ z c', (e (z, c')) i = z := fun z c' ↦ by simp [e]
  have h2 : ∀ z c', (e (z, c')) (i.succAbove j') = c' j' := fun z c' ↦ by simp [e]
  have hprod_eq : ∀ z c', (piFin P (e (z, c'))).toReal =
      (P i z).toReal * (piFin P' c').toReal := by
    intro z c'
    rw [piFin_apply, piFin_apply, Fin.prod_univ_succAbove _ i, ENNReal.toReal_mul,
      ENNReal.toReal_prod, ENNReal.toReal_prod]
    congr 1
    · rw [h1]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [e, P']
  have hsub := piFin_tsum_single P' j' g hg
  have hsub_abs := piFin_tsum_single P' j' (fun n ↦ |g n|) (by simpa [abs_abs] using hg)
  have hf_s : Summable (fun m : ℕ ↦ f m * (P i m).toReal) :=
    Summable.of_norm_bounded hf fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hmul_abs : Summable (fun p : ℕ × (Fin k' → ℕ) ↦
      (|f p.1| * (P i p.1).toReal) * (|g (p.2 j')| * (piFin P' p.2).toReal)) :=
    hf.mul_of_nonneg hsub_abs.1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hmul_s : Summable (fun p : ℕ × (Fin k' → ℕ) ↦
      (f p.1 * (P i p.1).toReal) * (g (p.2 j') * (piFin P' p.2).toReal)) :=
    Summable.of_norm_bounded hmul_abs fun ⟨z, c'⟩ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
  have he_s : Summable (fun c : Fin (k' + 1) → ℕ ↦
      f (c i) * g (c (i.succAbove j')) * (piFin P c).toReal) := by
    rw [← e.summable_iff]
    refine hmul_s.congr fun ⟨z, c'⟩ ↦ ?_
    simp only [Function.comp_apply, h1, h2, hprod_eq]; ring
  refine ⟨he_s, ?_⟩
  rw [← e.tsum_eq]
  have hcongr : (fun p : ℕ × (Fin k' → ℕ) ↦
      f ((e p) i) * g ((e p) (i.succAbove j')) * (piFin P (e p)).toReal) =
      fun p ↦ (f p.1 * (P i p.1).toReal) * (g (p.2 j') * (piFin P' p.2).toReal) := by
    ext ⟨z, c'⟩; rw [h1, h2, hprod_eq]; ring
  rw [hcongr]
  have hhas := (hf_s.hasSum.mul hsub.1.hasSum hmul_s).tsum_eq
  rw [hsub.2] at hhas
  exact hhas

private lemma piFin_pair_dom_summable {k : ℕ} (P : Fin k → PMF ℕ) (i : Fin k)
    (d : ℕ → ℝ) (hd_nn : ∀ z, 0 ≤ d z) (hd : Summable (fun z : ℕ ↦ d z * (P i z).toReal)) :
    Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) ↦
      d (p.2 i) * (piFin P p.1).toReal * (piFin P p.2).toReal) := by
  have hd_abs : Summable (fun z : ℕ ↦ |d z| * (P i z).toReal) :=
    hd.congr fun z ↦ by rw [abs_of_nonneg (hd_nn z)]
  have h2 := (piFin_tsum_single P i d hd_abs).1
  have hmul := (summable_piFin_toReal P).mul_of_nonneg h2
    (fun _ ↦ ENNReal.toReal_nonneg) (fun p₂ ↦ mul_nonneg (hd_nn _) ENNReal.toReal_nonneg)
  exact hmul.congr fun ⟨p₁, p₂⟩ ↦ by ring

theorem piFin_pair_var_sum_le {k : ℕ} (P : Fin k → PMF ℕ)
    (g : Fin k → ℕ → ℕ → ℝ) (v C₀ C₁ : Fin k → ℝ)
    (hbound : ∀ i y z, |g i y z| ≤ C₀ i + C₁ i * (z : ℝ))
    (hpow0 : ∀ i, Summable (fun z : ℕ ↦ (P i z).toReal))
    (hpow1 : ∀ i, Summable (fun z : ℕ ↦ (z : ℝ) * (P i z).toReal))
    (hpow2 : ∀ i, Summable (fun z : ℕ ↦ (z : ℝ) ^ 2 * (P i z).toReal))
    (hmean0 : ∀ i : Fin k, ∑' y : ℕ, ∑' z : ℕ, g i y z * (P i y).toReal * (P i z).toReal = 0)
    (hvar : ∀ i : Fin k,
      ∑' y : ℕ, ∑' z : ℕ, (g i y z) ^ 2 * (P i y).toReal * (P i z).toReal ≤ v i) :
    Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) ↦
        (∑ i : Fin k, g i (p.1 i) (p.2 i)) ^ 2 * (piFin P p.1).toReal * (piFin P p.2).toReal) ∧
    (∑' p : (Fin k → ℕ) × (Fin k → ℕ),
        (∑ i : Fin k, g i (p.1 i) (p.2 i)) ^ 2 * (piFin P p.1).toReal * (piFin P p.2).toReal) ≤
      ∑ i : Fin k, v i := by
  let D : Fin k → ℕ → ℝ := fun i z ↦ 2 * (C₀ i) ^ 2 + 2 * (C₁ i) ^ 2 * (z : ℝ) ^ 2
  have hD_nn : ∀ i z, 0 ≤ D i z := fun i z ↦ by dsimp only [D]; positivity
  have hg_sq_le : ∀ i y z, (g i y z) ^ 2 ≤ D i z := fun i y z ↦ by
    have h1 := sq_abs (g i y z)
    have h2 : |g i y z| ^ 2 ≤ (C₀ i + C₁ i * (z : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound i y z) 2
    have h3 : (C₀ i + C₁ i * (z : ℝ)) ^ 2 ≤ 2 * (C₀ i) ^ 2 + 2 * (C₁ i) ^ 2 * (z : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (C₀ i - C₁ i * (z : ℝ))]
    linarith
  have hD_summ : ∀ i, Summable (fun z : ℕ ↦ D i z * (P i z).toReal) := fun i ↦ by
    have heq : (fun z : ℕ ↦ D i z * (P i z).toReal) =
        fun z : ℕ ↦ (2 * (C₀ i) ^ 2) * (P i z).toReal +
          (2 * (C₁ i) ^ 2) * ((z : ℝ) ^ 2 * (P i z).toReal) := by
      ext z; dsimp only [D]; ring
    rw [heq]
    exact ((hpow0 i).mul_left _).add ((hpow2 i).mul_left _)
  have hpair_dom : ∀ i j : Fin k,
      Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) ↦
        g i (p.1 i) (p.2 i) * g j (p.1 j) (p.2 j) *
          (piFin P p.1).toReal * (piFin P p.2).toReal) := by
    intro i j
    have hdom := (piFin_pair_dom_summable P i (D i) (hD_nn i) (hD_summ i)).add
      (piFin_pair_dom_summable P j (D j) (hD_nn j) (hD_summ j))
    refine Summable.of_norm_bounded hdom fun ⟨p₁, p₂⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    have hab : |g i (p₁ i) (p₂ i)| * |g j (p₁ j) (p₂ j)| ≤
        (g i (p₁ i) (p₂ i)) ^ 2 + (g j (p₁ j) (p₂ j)) ^ 2 := by
      nlinarith [sq_abs (g i (p₁ i) (p₂ i)), sq_abs (g j (p₁ j) (p₂ j)),
        sq_nonneg (|g i (p₁ i) (p₂ i)| - |g j (p₁ j) (p₂ j)|)]
    have hDab : |g i (p₁ i) (p₂ i)| * |g j (p₁ j) (p₂ j)| ≤ D i (p₂ i) + D j (p₂ j) :=
      hab.trans (add_le_add (hg_sq_le i _ _) (hg_sq_le j _ _))
    calc |g i (p₁ i) (p₂ i)| * |g j (p₁ j) (p₂ j)| * (piFin P p₁).toReal * (piFin P p₂).toReal
        ≤ (D i (p₂ i) + D j (p₂ j)) * (piFin P p₁).toReal * (piFin P p₂).toReal := by
          gcongr
      _ = D i (p₂ i) * (piFin P p₁).toReal * (piFin P p₂).toReal +
            D j (p₂ j) * (piFin P p₁).toReal * (piFin P p₂).toReal := by ring
  have hgz : ∀ i y, Summable (fun z : ℕ ↦ |g i y z| * (P i z).toReal) := fun i y ↦ by
    have hdom : Summable (fun z : ℕ ↦ C₀ i * (P i z).toReal + C₁ i * ((z : ℝ) * (P i z).toReal)) :=
      ((hpow0 i).mul_left _).add ((hpow1 i).mul_left _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) hdom
    calc |g i y z| * (P i z).toReal ≤ (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal :=
          mul_le_mul_of_nonneg_right (hbound i y z) ENNReal.toReal_nonneg
      _ = C₀ i * (P i z).toReal + C₁ i * ((z : ℝ) * (P i z).toReal) := by ring
  have hgy : ∀ i : Fin k, ∀ z : ℕ, Summable (fun y : ℕ ↦ |g i y z| * (P i y).toReal) :=
    fun i z ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_)
        ((hpow0 i).mul_left (C₀ i + C₁ i * (z : ℝ)))
      exact mul_le_mul_of_nonneg_right (hbound i y z) ENNReal.toReal_nonneg
  have hpair_val : ∀ i j : Fin k,
      (∑' p : (Fin k → ℕ) × (Fin k → ℕ),
        g i (p.1 i) (p.2 i) * g j (p.1 j) (p.2 j) *
          (piFin P p.1).toReal * (piFin P p.2).toReal) ≤
        if i = j then v i else 0 := by
    intro i j
    rw [Summable.tsum_prod (hpair_dom i j)]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hinner : ∀ p₁ : Fin k → ℕ,
          (∑' p₂ : Fin k → ℕ, g i (p₁ i) (p₂ i) * g i (p₁ i) (p₂ i) *
            (piFin P p₁).toReal * (piFin P p₂).toReal) =
          (∑' z : ℕ, (g i (p₁ i) z) ^ 2 * (P i z).toReal) * (piFin P p₁).toReal := by
        intro p₁
        have hf_s : Summable (fun z : ℕ ↦ |(g i (p₁ i) z) ^ 2| * (P i z).toReal) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hD_summ i)
          rw [abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hg_sq_le i _ _) ENNReal.toReal_nonneg
        have h1 := (piFin_tsum_single P i (fun z ↦ (g i (p₁ i) z) ^ 2) hf_s).2
        calc (∑' p₂ : Fin k → ℕ, g i (p₁ i) (p₂ i) * g i (p₁ i) (p₂ i) *
                (piFin P p₁).toReal * (piFin P p₂).toReal)
            = (piFin P p₁).toReal * ∑' p₂ : Fin k → ℕ,
                (g i (p₁ i) (p₂ i)) ^ 2 * (piFin P p₂).toReal := by
              rw [← tsum_mul_left]; refine tsum_congr fun p₂ ↦ by rw [sq]; ring
          _ = (∑' z : ℕ, (g i (p₁ i) z) ^ 2 * (P i z).toReal) * (piFin P p₁).toReal := by
              rw [h1, mul_comm]
      simp_rw [hinner]
      have hdom_y : Summable (fun y : ℕ ↦
          |∑' z : ℕ, (g i y z) ^ 2 * (P i z).toReal| * (P i y).toReal) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_)
          ((hpow0 i).mul_left (∑' z : ℕ, D i z * (P i z).toReal))
        refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        rw [abs_of_nonneg (tsum_nonneg fun z ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
        have hs1 : Summable (fun z : ℕ ↦ (g i y z) ^ 2 * (P i z).toReal) :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (fun z ↦ mul_le_mul_of_nonneg_right (hg_sq_le i y z) ENNReal.toReal_nonneg) (hD_summ i)
        exact hs1.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_right (hg_sq_le i y z)
          ENNReal.toReal_nonneg) (hD_summ i)
      rw [(piFin_tsum_single P i (fun y ↦ ∑' z : ℕ, (g i y z) ^ 2 * (P i z).toReal) hdom_y).2]
      calc (∑' y : ℕ, (∑' z : ℕ, (g i y z) ^ 2 * (P i z).toReal) * (P i y).toReal)
          = ∑' y : ℕ, ∑' z : ℕ, (g i y z) ^ 2 * (P i y).toReal * (P i z).toReal := by
            refine tsum_congr fun y ↦ ?_
            rw [← tsum_mul_right]; refine tsum_congr fun z ↦ by ring
        _ ≤ v i := hvar i
    · simp only [hij, ↓reduceIte]
      have hinner : ∀ p₁ : Fin k → ℕ,
          (∑' p₂ : Fin k → ℕ, g i (p₁ i) (p₂ i) * g j (p₁ j) (p₂ j) *
            (piFin P p₁).toReal * (piFin P p₂).toReal) =
          (∑' z : ℕ, g i (p₁ i) z * (P i z).toReal) *
            (∑' z : ℕ, g j (p₁ j) z * (P j z).toReal) * (piFin P p₁).toReal := by
        intro p₁
        have h1 := (piFin_tsum_pair_offdiag P hij (fun z ↦ g i (p₁ i) z) (fun z ↦ g j (p₁ j) z)
          (hgz i (p₁ i)) (hgz j (p₁ j))).2
        calc (∑' p₂ : Fin k → ℕ, g i (p₁ i) (p₂ i) * g j (p₁ j) (p₂ j) *
                (piFin P p₁).toReal * (piFin P p₂).toReal)
            = (piFin P p₁).toReal * ∑' p₂ : Fin k → ℕ,
                g i (p₁ i) (p₂ i) * g j (p₁ j) (p₂ j) * (piFin P p₂).toReal := by
              rw [← tsum_mul_left]; refine tsum_congr fun p₂ ↦ by ring
          _ = (∑' z : ℕ, g i (p₁ i) z * (P i z).toReal) *
                (∑' z : ℕ, g j (p₁ j) z * (P j z).toReal) * (piFin P p₁).toReal := by
              rw [h1]; ring
      simp_rw [hinner]
      let Fi : ℕ → ℝ := fun y ↦ ∑' z : ℕ, g i y z * (P i z).toReal
      let Gj : ℕ → ℝ := fun y ↦ ∑' z : ℕ, g j y z * (P j z).toReal
      have hFi_s : Summable (fun y : ℕ ↦ |Fi y| * (P i y).toReal) := by
        have hKi : Summable (fun z : ℕ ↦ (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal) := by
          have heq : (fun z : ℕ ↦ (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal) =
              fun z : ℕ ↦ C₀ i * (P i z).toReal + C₁ i * ((z : ℝ) * (P i z).toReal) := by
            ext z; ring
          rw [heq]; exact ((hpow0 i).mul_left _).add ((hpow1 i).mul_left _)
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_)
          ((hpow0 i).mul_left (∑' z : ℕ, (C₀ i + C₁ i * (z : ℝ)) * (P i z).toReal))
        refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        have hnorm := norm_tsum_le_tsum_norm ((hgz i y).congr fun z ↦ by
          rw [← abs_of_nonneg ENNReal.toReal_nonneg, ← abs_mul, ← Real.norm_eq_abs])
        have hle_i : |Fi y| ≤ ∑' z : ℕ, |g i y z| * (P i z).toReal := by
          simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hnorm
        refine hle_i.trans ?_
        exact (hgz i y).tsum_le_tsum
          (fun z ↦ mul_le_mul_of_nonneg_right (hbound i y z) ENNReal.toReal_nonneg) hKi
      have hGj_s : Summable (fun y : ℕ ↦ |Gj y| * (P j y).toReal) := by
        have hKj : Summable (fun z : ℕ ↦ (C₀ j + C₁ j * (z : ℝ)) * (P j z).toReal) := by
          have heq : (fun z : ℕ ↦ (C₀ j + C₁ j * (z : ℝ)) * (P j z).toReal) =
              fun z : ℕ ↦ C₀ j * (P j z).toReal + C₁ j * ((z : ℝ) * (P j z).toReal) := by
            ext z; ring
          rw [heq]; exact ((hpow0 j).mul_left _).add ((hpow1 j).mul_left _)
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_)
          ((hpow0 j).mul_left (∑' z : ℕ, (C₀ j + C₁ j * (z : ℝ)) * (P j z).toReal))
        refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        have hnorm := norm_tsum_le_tsum_norm ((hgz j y).congr fun z ↦ by
          rw [← abs_of_nonneg ENNReal.toReal_nonneg, ← abs_mul, ← Real.norm_eq_abs])
        have hle_j : |Gj y| ≤ ∑' z : ℕ, |g j y z| * (P j z).toReal := by
          simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hnorm
        refine hle_j.trans ?_
        exact (hgz j y).tsum_le_tsum
          (fun z ↦ mul_le_mul_of_nonneg_right (hbound j y z) ENNReal.toReal_nonneg) hKj
      rw [(piFin_tsum_pair_offdiag P hij Fi Gj hFi_s hGj_s).2]
      have hFi_0 : ∑' y : ℕ, Fi y * (P i y).toReal = 0 := by
        calc ∑' y : ℕ, Fi y * (P i y).toReal
            = ∑' y : ℕ, ∑' z : ℕ, g i y z * (P i y).toReal * (P i z).toReal := by
              refine tsum_congr fun y ↦ ?_
              dsimp only [Fi]; rw [← tsum_mul_right]; refine tsum_congr fun z ↦ by ring
          _ = 0 := hmean0 i
      rw [hFi_0, zero_mul]
  have heq : (fun p : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (∑ i : Fin k, g i (p.1 i) (p.2 i)) ^ 2 * (piFin P p.1).toReal * (piFin P p.2).toReal) =
      fun p ↦ ∑ i : Fin k, ∑ j : Fin k,
        g i (p.1 i) (p.2 i) * g j (p.1 j) (p.2 j) *
          (piFin P p.1).toReal * (piFin P p.2).toReal := by
    ext p
    simp only [sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hsumm : Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (∑ i : Fin k, g i (p.1 i) (p.2 i)) ^ 2 * (piFin P p.1).toReal * (piFin P p.2).toReal) := by
    rw [heq]
    exact summable_sum fun i _ ↦ summable_sum fun j _ ↦ hpair_dom i j
  refine ⟨hsumm, ?_⟩
  rw [heq, Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hpair_dom i j]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Summable.tsum_finsetSum fun j _ ↦ hpair_dom i j]
  have hle : ∑ j : Fin k, (∑' p : (Fin k → ℕ) × (Fin k → ℕ),
      g i (p.1 i) (p.2 i) * g j (p.1 j) (p.2 j) *
        (piFin P p.1).toReal * (piFin P p.2).toReal) ≤
      ∑ j : Fin k, if i = j then v i else 0 :=
    Finset.sum_le_sum fun j _ ↦ hpair_val i j
  simpa using hle

end PiFinExpectation

end

end Papers.arxiv_2508_03826
