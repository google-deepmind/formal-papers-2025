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

public import CslibFrontier.Probability.IID
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Poissonization, Falling-Factorial Moments, and Poisson Tail Bounds

Probabilistic primitives used by the sublinear `O(k / (ε² log k))` finite-domain tolerant `ℓ₁`
identity tester in `Papers.arxiv_2508_03826.TolerantL1`:

- `Papers.arxiv_2508_03826.poissonPMF`: Poisson distribution `Poisson(λ)` on `ℕ`, with falling
  factorial moments, exact second-moment identity for shifted falling-factorial estimators
  `shiftedDescEst`, and two-sided Poisson Chernoff tail bounds.
- `Papers.arxiv_2508_03826.poissonCounts`: fixed-sample Poissonization coupling mapping
  `Fin N₀ → Fin k` to independent `Poisson(λ p(a))` bin counts (on the `≥ 1 - λ / (N₀ - λ)²`
  event `M ≤ N₀`).
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

public section

section PoissonDistribution

/-- Poisson distribution with rate `lam ≥ 0` on `ℕ`. -/
noncomputable def poissonPMF (lam : ℝ) (h0 : 0 ≤ lam) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)), by
    have hsum : HasSum (fun n : ℕ ↦ Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) 1 := by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp
      refine hexp.congr_fun fun n ↦ ?_
      ring
    rw [← ENNReal.ofReal_one, ← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable]
    exact CompleteLattice.summable.hasSum⟩

theorem poissonPMF_apply_toReal (lam : ℝ) (h0 : 0 ≤ lam) (n : ℕ) :
    (poissonPMF lam h0 n).toReal = Real.exp (-lam) * lam ^ n / (n.factorial : ℝ) := by
  change (ENNReal.ofReal (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))).toReal = _
  exact ENNReal.toReal_ofReal (by positivity)

theorem poissonPMF_summable_pow (lam : ℝ) (h0 : 0 ≤ lam) (d : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ d * (poissonPMF lam h0 n).toReal) := by
  have hexp : Summable (fun n : ℕ ↦
      Real.exp (-lam) * ((2 : ℝ) ^ d * lam) ^ n / (n.factorial : ℝ)) := by
    have h := (NormedSpace.expSeries_div_summable ((2 : ℝ) ^ d * lam)).mul_left (Real.exp (-lam))
    refine h.congr fun n ↦ ?_
    ring
  refine Summable.of_nonneg_of_le (fun n ↦ by rw [poissonPMF_apply_toReal]; positivity)
    (fun n ↦ ?_) hexp
  rw [poissonPMF_apply_toReal]
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
  have hpow : (n : ℝ) ^ d ≤ ((2 : ℝ) ^ d) ^ n := by
    calc (n : ℝ) ^ d ≤ ((2 : ℝ) ^ n) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg n) hn d
      _ = ((2 : ℝ) ^ d) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
  calc (n : ℝ) ^ d * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))
      ≤ ((2 : ℝ) ^ d) ^ n * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) := by gcongr
    _ = Real.exp (-lam) * ((2 : ℝ) ^ d * lam) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

theorem poissonPMF_tsum_exp_mul (lam : ℝ) (h0 : 0 ≤ lam) (t : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (t * (n : ℝ)) * (poissonPMF lam h0 n).toReal)
      (Real.exp (lam * (Real.exp t - 1))) := by
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (lam * Real.exp t)).mul_left (Real.exp (-lam))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hexp
  have heq_exp : -lam + lam * Real.exp t = lam * (Real.exp t - 1) := by ring
  rw [heq_exp] at hexp
  refine hexp.congr_fun fun n ↦ ?_
  rw [poissonPMF_apply_toReal, mul_pow, ← Real.exp_nat_mul]
  ring

theorem poissonPMF_hasSum_descFactorial (lam : ℝ) (h0 : 0 ≤ lam) (m : ℕ) :
    HasSum (fun n : ℕ ↦ (Nat.descFactorial n m : ℝ) * (poissonPMF lam h0 n).toReal)
      (lam ^ m) := by
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-lam) * lam ^ (k + m) / (k.factorial : ℝ))
      (lam ^ m) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam) * lam ^ m)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hval : Real.exp (-lam) * lam ^ m * Real.exp lam = lam ^ m := by
      rw [mul_assoc, mul_comm (lam ^ m), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_mul]
    rw [hval] at hexp
    refine hexp.congr_fun fun k ↦ ?_
    rw [pow_add]
    ring
  rw [← hasSum_nat_add_iff' m]
  have hzero : ∑ n ∈ Finset.range m,
      (Nat.descFactorial n m : ℝ) * (poissonPMF lam h0 n).toReal = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hlt : n < m := Finset.mem_range.mp hn
    simp [Nat.descFactorial_of_lt hlt]
  rw [hzero, sub_zero]
  refine hsum.congr_fun fun k ↦ ?_
  rw [poissonPMF_apply_toReal]
  have hdesc : (k + m).descFactorial m * k.factorial = (k + m).factorial := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (k + m) m
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ k + m)
    rw [Nat.add_sub_cancel] at h2
    rw [h1, mul_comm m.factorial, h2]
  have hcast : ((Nat.descFactorial (k + m) m : ℝ) * (k.factorial : ℝ)) =
      ((k + m).factorial : ℝ) := by
    exact_mod_cast hdesc
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hkm_ne : ((k + m).factorial : ℝ) ≠ 0 := by positivity
  have : ((k + m).descFactorial m : ℝ) * (Real.exp (-lam) * lam ^ (k + m) / ↑(k + m).factorial) =
      Real.exp (-lam) * lam ^ (k + m) *
        ((Nat.descFactorial (k + m) m : ℝ) / ((k + m).factorial : ℝ)) := by ring
  rw [this]
  have hdiv : (Nat.descFactorial (k + m) m : ℝ) / ((k + m).factorial : ℝ) =
      1 / (k.factorial : ℝ) := by
    rw [div_eq_div_iff hkm_ne hk_ne]
    linarith
  rw [hdiv]
  ring

theorem poissonPMF_tsum_descFactorial (lam : ℝ) (h0 : 0 ≤ lam) (m : ℕ) :
    ∑' n : ℕ, (Nat.descFactorial n m : ℝ) * (poissonPMF lam h0 n).toReal = lam ^ m :=
  (poissonPMF_hasSum_descFactorial lam h0 m).tsum_eq

theorem poissonPMF_tsum_mean (lam : ℝ) (h0 : 0 ≤ lam) :
    ∑' n : ℕ, (n : ℝ) * (poissonPMF lam h0 n).toReal = lam := by
  simpa using poissonPMF_tsum_descFactorial lam h0 1

theorem poissonPMF_tsum_sq_sub (lam : ℝ) (h0 : 0 ≤ lam) :
    ∑' n : ℕ, ((n : ℝ) - lam) ^ 2 * (poissonPMF lam h0 n).toReal = lam := by
  have h0s : Summable (fun n : ℕ ↦ (poissonPMF lam h0 n).toReal) := by
    simpa using poissonPMF_summable_pow lam h0 0
  have h1s : Summable (fun n : ℕ ↦ (n : ℝ) * (poissonPMF lam h0 n).toReal) := by
    simpa using poissonPMF_summable_pow lam h0 1
  have h2s : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (poissonPMF lam h0 n).toReal) :=
    poissonPMF_summable_pow lam h0 2
  have hsum0 : ∑' n : ℕ, (poissonPMF lam h0 n).toReal = 1 := by
    simpa only [Nat.descFactorial_zero, Nat.cast_one, one_mul, pow_zero] using
      poissonPMF_tsum_descFactorial lam h0 0
  have hsum1 : ∑' n : ℕ, (n : ℝ) * (poissonPMF lam h0 n).toReal = lam :=
    poissonPMF_tsum_mean lam h0
  have hsum2 : ∑' n : ℕ, (n : ℝ) ^ 2 * (poissonPMF lam h0 n).toReal = lam ^ 2 + lam := by
    have hdesc2 := poissonPMF_tsum_descFactorial lam h0 2
    have hcongr : (fun n : ℕ ↦ (n : ℝ) ^ 2 * (poissonPMF lam h0 n).toReal) =
        fun n : ℕ ↦ (Nat.descFactorial n 2 : ℝ) * (poissonPMF lam h0 n).toReal +
          (n : ℝ) * (poissonPMF lam h0 n).toReal := by
      ext n
      have hd : Nat.descFactorial n 2 + n = n ^ 2 := by
        cases n with
        | zero => simp
        | succ k =>
          rw [Nat.descFactorial_succ, Nat.descFactorial_one]
          have : (k + 1) - 1 = k := by omega
          rw [this]
          ring
      have hdc : (Nat.descFactorial n 2 : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hd
      rw [← add_mul, hdc]
    rw [hcongr, Summable.tsum_add (poissonPMF_hasSum_descFactorial lam h0 2).summable h1s,
      hdesc2, hsum1]
  have hsplit : (fun n : ℕ ↦ ((n : ℝ) - lam) ^ 2 * (poissonPMF lam h0 n).toReal) =
      fun n : ℕ ↦ (n : ℝ) ^ 2 * (poissonPMF lam h0 n).toReal +
        ((-2 * lam) * ((n : ℝ) * (poissonPMF lam h0 n).toReal) +
          lam ^ 2 * (poissonPMF lam h0 n).toReal) := by
    ext n; ring
  rw [hsplit, Summable.tsum_add h2s ((h1s.mul_left (-2 * lam)).add (h0s.mul_left (lam ^ 2))),
    Summable.tsum_add (h1s.mul_left (-2 * lam)) (h0s.mul_left (lam ^ 2)),
    tsum_mul_left, tsum_mul_left, hsum2, hsum1, hsum0]
  ring

theorem poissonPMF_tail_gt_le (lam : ℝ) (h0 : 0 ≤ lam) {N₀ : ℕ} (hN : lam < (N₀ : ℝ)) :
    ((poissonPMF lam h0).toOuterMeasure {m : ℕ | N₀ < m}).toReal ≤
      lam / ((N₀ : ℝ) - lam) ^ 2 := by
  have hs := poissonPMF_summable_pow lam h0 2
  have hs0 : Summable (fun m : ℕ ↦ (poissonPMF lam h0 m).toReal) := by
    simpa using poissonPMF_summable_pow lam h0 0
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * (poissonPMF lam h0 m).toReal) := by
    simpa using poissonPMF_summable_pow lam h0 1
  have hsq_summ : Summable (fun m : ℕ ↦ ((m : ℝ) - lam) ^ 2 * (poissonPMF lam h0 m).toReal) := by
    have hcongr : (fun m : ℕ ↦ ((m : ℝ) - lam) ^ 2 * (poissonPMF lam h0 m).toReal) =
        fun m : ℕ ↦ (m : ℝ) ^ 2 * (poissonPMF lam h0 m).toReal +
          ((-2 * lam) * ((m : ℝ) * (poissonPMF lam h0 m).toReal) +
            lam ^ 2 * (poissonPMF lam h0 m).toReal) := by ext m; ring
    rw [hcongr]
    exact hs.add ((hs1.mul_left (-2 * lam)).add (hs0.mul_left (lam ^ 2)))
  have hind_summ : Summable (fun m : ℕ ↦
      if N₀ < m then (poissonPMF lam h0 m).toReal else 0) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_refl _; exact ENNReal.toReal_nonneg])
      hs0
  have hpw : ∀ m : ℕ,
      ((N₀ : ℝ) - lam) ^ 2 * (if N₀ < m then (poissonPMF lam h0 m).toReal else 0) ≤
        ((m : ℝ) - lam) ^ 2 * (poissonPMF lam h0 m).toReal := by
    intro m
    split_ifs with hm
    · have hm_gt : (N₀ : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdiff : (0 : ℝ) < (N₀ : ℝ) - lam := sub_pos.mpr hN
      have hle : (N₀ : ℝ) - lam ≤ (m : ℝ) - lam := by linarith
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hle) ENNReal.toReal_nonneg
    · rw [mul_zero]
      positivity
  have hsum_le := (hind_summ.mul_left (((N₀ : ℝ) - lam) ^ 2)).tsum_le_tsum hpw hsq_summ
  rw [tsum_mul_left, poissonPMF_tsum_sq_sub lam h0] at hsum_le
  have houter : ((poissonPMF lam h0).toOuterMeasure {m : ℕ | N₀ < m}).toReal =
      ∑' m : ℕ, if N₀ < m then (poissonPMF lam h0 m).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun m ↦
      ne_top_of_le_ne_top ((poissonPMF lam h0).apply_ne_top m) (Set.indicator_le_self _ _ m))]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : N₀ < m <;> simp [hm]
  rw [houter]
  have hpos : 0 < ((N₀ : ℝ) - lam) ^ 2 := sq_pos_of_pos (sub_pos.mpr hN)
  exact (le_div_iff₀' hpos).mpr hsum_le

/-! ### Poisson Chernoff Tail Bounds -/

private lemma exp_le_one_add_sq_of_nonneg_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s ≤ 1 + s + s ^ 2 := by
  have hb := Real.exp_bound (x := s) (n := 2) (by rw [abs_of_nonneg hs0]; exact hs1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
  have hrem : |s| ^ 2 * ((2 + 1 : ℝ) / ((2 : ℕ).factorial * (2 : ℝ))) ≤ s ^ 2 := by
    rw [abs_of_nonneg hs0]
    norm_num
    nlinarith [sq_nonneg s]
  have habs := (abs_sub_le_iff.mp hb).1
  linarith

private lemma exp_neg_le_one_sub_add_half_sq {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x))
        (0 - 1 + 2 * t ^ (2 - 1) / 2 - -Real.exp (-t)) t := by
      convert h1.sub h2 using 1
      ext x; simp [Pi.sub_def]
    convert hd using 1
    ring
  have hnonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ -1 + t + Real.exp (-t) := fun t _ ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp only [g]; fun_prop)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t ht ↦ hnonneg t (interior_subset ht))
  have hle : g 0 ≤ g s := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  dsimp only [g] at hle hg0
  linarith

theorem poissonPMF_upper_tail_le_of_le {lam t : ℝ} (hlam : 0 < lam) (ht0 : 0 ≤ t)
    (ht2 : t ≤ 2 * lam) :
    ((poissonPMF lam hlam.le).toOuterMeasure {n : ℕ | lam + t ≤ (n : ℝ)}).toReal ≤
      Real.exp (-2 * t ^ 2 / (9 * lam)) := by
  let s : ℝ := t / (3 * lam)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    rw [div_le_one (by positivity)]
    linarith
  have hexp_s : Real.exp s ≤ 1 + s + s ^ 2 := exp_le_one_add_sq_of_nonneg_le_one hs0 hs1
  have hsumm := (poissonPMF_tsum_exp_mul lam hlam.le s).summable
  have hind : Summable (fun n : ℕ ↦
      if lam + t ≤ (n : ℝ) then (poissonPMF lam hlam.le n).toReal else 0) :=
    Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_refl _; exact ENNReal.toReal_nonneg])
      (by simpa using poissonPMF_summable_pow lam hlam.le 0)
  have hpw : ∀ n : ℕ,
      Real.exp (s * (lam + t)) *
          (if lam + t ≤ (n : ℝ) then (poissonPMF lam hlam.le n).toReal else 0) ≤
        Real.exp (s * (n : ℝ)) * (poissonPMF lam hlam.le n).toReal := by
    intro n
    split_ifs with hn
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_left hn hs0
    · rw [mul_zero]; positivity
  have hsum_le := (hind.mul_left (Real.exp (s * (lam + t)))).tsum_le_tsum hpw hsumm
  rw [tsum_mul_left, (poissonPMF_tsum_exp_mul lam hlam.le s).tsum_eq] at hsum_le
  have houter : ((poissonPMF lam hlam.le).toOuterMeasure {n : ℕ | lam + t ≤ (n : ℝ)}).toReal =
      ∑' n : ℕ, if lam + t ≤ (n : ℝ) then (poissonPMF lam hlam.le n).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun n ↦
      ne_top_of_le_ne_top ((poissonPMF lam hlam.le).apply_ne_top n)
        (Set.indicator_le_self _ _ n))]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : lam + t ≤ (n : ℝ) <;> simp [hn]
  have hdiv : ((poissonPMF lam hlam.le).toOuterMeasure {n : ℕ | lam + t ≤ (n : ℝ)}).toReal ≤
      Real.exp (lam * (Real.exp s - 1) - s * (lam + t)) := by
    rw [houter, Real.exp_sub]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hsum_le
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have h1 : lam * (Real.exp s - 1) - s * (lam + t) ≤ lam * (s + s ^ 2) - s * (lam + t) := by
    gcongr; linarith
  have h2 : lam * (s + s ^ 2) - s * (lam + t) = -2 * t ^ 2 / (9 * lam) := by
    dsimp only [s]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  linarith

theorem poissonPMF_upper_tail_le_of_ge {lam t : ℝ} (h0 : 0 ≤ lam) (ht2 : 2 * lam ≤ t) :
    ((poissonPMF lam h0).toOuterMeasure {n : ℕ | lam + t ≤ (n : ℝ)}).toReal ≤
      Real.exp (-t / 4) := by
  let s : ℝ := Real.log 2
  have hs0 : 0 ≤ s := (Real.log_pos (by norm_num)).le
  have hsumm := (poissonPMF_tsum_exp_mul lam h0 s).summable
  have hind : Summable (fun n : ℕ ↦
      if lam + t ≤ (n : ℝ) then (poissonPMF lam h0 n).toReal else 0) :=
    Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_refl _; exact ENNReal.toReal_nonneg])
      (by simpa using poissonPMF_summable_pow lam h0 0)
  have hpw : ∀ n : ℕ,
      Real.exp (s * (lam + t)) *
          (if lam + t ≤ (n : ℝ) then (poissonPMF lam h0 n).toReal else 0) ≤
        Real.exp (s * (n : ℝ)) * (poissonPMF lam h0 n).toReal := by
    intro n
    split_ifs with hn
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_left hn hs0
    · rw [mul_zero]; positivity
  have hsum_le := (hind.mul_left (Real.exp (s * (lam + t)))).tsum_le_tsum hpw hsumm
  rw [tsum_mul_left, (poissonPMF_tsum_exp_mul lam h0 s).tsum_eq] at hsum_le
  have houter : ((poissonPMF lam h0).toOuterMeasure {n : ℕ | lam + t ≤ (n : ℝ)}).toReal =
      ∑' n : ℕ, if lam + t ≤ (n : ℝ) then (poissonPMF lam h0 n).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun n ↦
      ne_top_of_le_ne_top ((poissonPMF lam h0).apply_ne_top n)
        (Set.indicator_le_self _ _ n))]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : lam + t ≤ (n : ℝ) <;> simp [hn]
  have hdiv : ((poissonPMF lam h0).toOuterMeasure {n : ℕ | lam + t ≤ (n : ℝ)}).toReal ≤
      Real.exp (lam * (Real.exp s - 1) - s * (lam + t)) := by
    rw [houter, Real.exp_sub]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hsum_le
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hexps : Real.exp s = 2 := Real.exp_log (by norm_num)
  have hlog2 : (0.693 : ℝ) < s := by
    dsimp only [s]
    linarith [Real.log_two_gt_d9]
  have ht0 : 0 ≤ t := by linarith
  rw [hexps]
  nlinarith

theorem poissonPMF_lower_tail_le {lam t : ℝ} (hlam : 0 < lam) (ht0 : 0 ≤ t) :
    ((poissonPMF lam hlam.le).toOuterMeasure {n : ℕ | (n : ℝ) ≤ lam - t}).toReal ≤
      Real.exp (-3 * t ^ 2 / (8 * lam)) := by
  by_cases htl : t ≤ lam
  · let s : ℝ := t / (2 * lam)
    have hs0 : 0 ≤ s := by positivity
    have hsumm := (poissonPMF_tsum_exp_mul lam hlam.le (-s)).summable
    have hind : Summable (fun n : ℕ ↦
        if (n : ℝ) ≤ lam - t then (poissonPMF lam hlam.le n).toReal else 0) :=
      Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by split_ifs <;> [exact le_refl _; exact ENNReal.toReal_nonneg])
        (by simpa using poissonPMF_summable_pow lam hlam.le 0)
    have hpw : ∀ n : ℕ,
        Real.exp (-s * (lam - t)) *
            (if (n : ℝ) ≤ lam - t then (poissonPMF lam hlam.le n).toReal else 0) ≤
          Real.exp (-s * (n : ℝ)) * (poissonPMF lam hlam.le n).toReal := by
      intro n
      split_ifs with hn
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
        nlinarith
      · rw [mul_zero]; positivity
    have hsum_le := (hind.mul_left (Real.exp (-s * (lam - t)))).tsum_le_tsum hpw hsumm
    rw [tsum_mul_left, (poissonPMF_tsum_exp_mul lam hlam.le (-s)).tsum_eq] at hsum_le
    have houter : ((poissonPMF lam hlam.le).toOuterMeasure {n : ℕ | (n : ℝ) ≤ lam - t}).toReal =
        ∑' n : ℕ, if (n : ℝ) ≤ lam - t then (poissonPMF lam hlam.le n).toReal else 0 := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun n ↦
        ne_top_of_le_ne_top ((poissonPMF lam hlam.le).apply_ne_top n)
          (Set.indicator_le_self _ _ n))]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : (n : ℝ) ≤ lam - t <;> simp [hn]
    have hdiv : ((poissonPMF lam hlam.le).toOuterMeasure {n : ℕ | (n : ℝ) ≤ lam - t}).toReal ≤
        Real.exp (lam * (Real.exp (-s) - 1) + s * (lam - t)) := by
      rw [houter, show lam * (Real.exp (-s) - 1) + s * (lam - t) =
          lam * (Real.exp (-s) - 1) - (-s * (lam - t)) by ring, Real.exp_sub]
      exact (le_div_iff₀' (Real.exp_pos _)).mpr hsum_le
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    have h1 : lam * (Real.exp (-s) - 1) + s * (lam - t) ≤
        lam * (-s + s ^ 2 / 2) + s * (lam - t) := by
      gcongr
      linarith [exp_neg_le_one_sub_add_half_sq hs0]
    have h2 : lam * (-s + s ^ 2 / 2) + s * (lam - t) = -3 * t ^ 2 / (8 * lam) := by
      dsimp only [s]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp
      ring
    linarith
  · have hmt : lam - t < 0 := by linarith
    have hempty : {n : ℕ | (n : ℝ) ≤ lam - t} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-! ### Shifted Falling-Factorial Second-Moment Identity -/

/-- Unbiased estimator of `(p - q)^j` from a Poisson count `Z ~ Poisson(lam * p)`. -/
noncomputable def shiftedDescEst (lam q : ℝ) (j Z : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1),
    (Nat.choose j r : ℝ) * (-q) ^ (j - r) * (Nat.descFactorial Z r : ℝ) / lam ^ r

theorem shiftedDescEst_def (lam q : ℝ) (j Z : ℕ) :
    shiftedDescEst lam q j Z =
      ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℝ) * (-q) ^ (j - r) * (Nat.descFactorial Z r : ℝ) / lam ^ r := by
  unfold shiftedDescEst
  rfl

theorem descFactorial_mul_descFactorial (n a b : ℕ) :
    (Nat.descFactorial n a : ℝ) * (Nat.descFactorial n b : ℝ) =
      ∑ r ∈ Finset.range (min a b + 1),
        (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ) *
          (Nat.descFactorial n (a + b - r) : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hmul : (Nat.descFactorial n (b + 1) : ℝ) =
        (Nat.descFactorial n b : ℝ) * ((n : ℝ) - (b : ℝ)) := by
      rw [Nat.descFactorial_succ]
      by_cases hn : b ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub hn]; ring
      · have hlt : n < b := lt_of_not_ge hn
        simp [Nat.descFactorial_of_lt hlt]
    rw [hmul, ← mul_assoc, ih, Finset.sum_mul]
    have hstep : ∀ r ∈ Finset.range (min a b + 1),
        (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ) *
            (Nat.descFactorial n (a + b - r) : ℝ) * ((n : ℝ) - (b : ℝ)) =
          (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ) *
            (Nat.descFactorial n (a + b + 1 - r) : ℝ) +
          (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ) * ((a : ℝ) - (r : ℝ)) *
            (Nat.descFactorial n (a + b - r) : ℝ) := by
      intro r hr
      have hr_le : r ≤ a := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (min_le_left a b)
      have hdesc : (Nat.descFactorial n (a + b - r) : ℝ) * ((n : ℝ) - (b : ℝ)) =
          (Nat.descFactorial n (a + b + 1 - r) : ℝ) +
            ((a : ℝ) - (r : ℝ)) * (Nat.descFactorial n (a + b - r) : ℝ) := by
        have hr_le_ab : r ≤ a + b := hr_le.trans (Nat.le_add_right a b)
        have heq1 : a + b + 1 - r = (a + b - r) + 1 := by omega
        rw [heq1, Nat.descFactorial_succ]
        by_cases hle : a + b - r ≤ n
        · rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hr_le_ab, Nat.cast_add]
          ring
        · have hlt : n < a + b - r := lt_of_not_ge hle
          simp [Nat.descFactorial_of_lt hlt]
      rw [mul_assoc _ (Nat.descFactorial n (a + b - r) : ℝ) _, hdesc]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    let f : ℕ → ℝ := fun r ↦
      (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ) *
        (Nat.descFactorial n (a + b + 1 - r) : ℝ)
    let g : ℕ → ℝ := fun r ↦
      (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ) * ((a : ℝ) - (r : ℝ)) *
        (Nat.descFactorial n (a + b - r) : ℝ)
    change (∑ r ∈ Finset.range (min a b + 1), f r) + (∑ r ∈ Finset.range (min a b + 1), g r) =
      ∑ s ∈ Finset.range (min a (b + 1) + 1),
        (Nat.choose a s : ℝ) * (Nat.choose (b + 1) s : ℝ) * (s.factorial : ℝ) *
          (Nat.descFactorial n (a + (b + 1) - s) : ℝ)
    have hshift : ∑ r ∈ Finset.range (min a b + 1), g r =
        ∑ s ∈ Finset.range (min a b + 2), if s = 0 then 0 else g (s - 1) := by
      conv_rhs =>
        rw [show min a b + 2 = (min a b + 1) + 1 by rfl, Finset.sum_range_succ']
      have h0 : (if (0 : ℕ) = 0 then (0 : ℝ) else g (0 - 1)) = 0 := rfl
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp
    have hpad_f : ∑ r ∈ Finset.range (min a b + 1), f r =
        ∑ s ∈ Finset.range (min a b + 2), if s = min a b + 1 then 0 else f s := by
      conv_rhs => rw [show min a b + 2 = (min a b + 1) + 1 by rfl, Finset.sum_range_succ]
      have hlast : (if min a b + 1 = min a b + 1 then (0 : ℝ) else f (min a b + 1)) = 0 := by
        simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsne : s ≠ min a b + 1 := (Finset.mem_range.mp hs).ne
      rw [ite_eq_right]
      intro h; exact absurd h hsne
    rw [hpad_f, hshift, ← Finset.sum_add_distrib]
    have hcombine : ∀ s ∈ Finset.range (min a b + 2),
        (if s = min a b + 1 then (0 : ℝ) else f s) + (if s = 0 then (0 : ℝ) else g (s - 1)) =
          (Nat.choose a s : ℝ) * (Nat.choose (b + 1) s : ℝ) * (s.factorial : ℝ) *
            (Nat.descFactorial n (a + (b + 1) - s) : ℝ) := by
      intro s hs
      have hs_le : s ≤ min a b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      by_cases hs0 : s = 0
      · subst hs0
        have h1 : (if (0 : ℕ) = min a b + 1 then (0 : ℝ) else f 0) = f 0 := by
          rw [ite_eq_right]; intro h; omega
        have h2 : (if (0 : ℕ) = 0 then (0 : ℝ) else g (0 - 1)) = 0 := rfl
        rw [h1, h2, add_zero]
        dsimp only [f]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.factorial_zero, Nat.sub_zero]
        rw [← add_assoc]
      · have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
        have hchoose_a : (Nat.choose a (s - 1) : ℝ) * ((a : ℝ) - ((s - 1 : ℕ) : ℝ)) =
            (Nat.choose a s : ℝ) * (s : ℝ) := by
          by_cases hsa : s - 1 ≤ a
          · have hnat : Nat.choose a (s - 1) * (a - (s - 1)) = Nat.choose a s * s := by
              have h := Nat.choose_succ_right_eq a (s - 1)
              have h1 : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
              rw [h1] at h
              linarith
            have hcast : (Nat.choose a (s - 1) : ℝ) * ((a - (s - 1) : ℕ) : ℝ) =
                (Nat.choose a s : ℝ) * (s : ℝ) := by exact_mod_cast hnat
            rwa [Nat.cast_sub hsa] at hcast
          · have hgt : a < s - 1 := lt_of_not_ge hsa
            have hgt' : a < s := by omega
            simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt hgt']
        have hfac : ((s - 1).factorial : ℝ) * (s : ℝ) = (s.factorial : ℝ) := by
          have hnat : (s - 1).factorial * s = s.factorial := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
            simp [Nat.factorial_succ, mul_comm]
          exact_mod_cast hnat
        have hg_eq : g (s - 1) = (Nat.choose a s : ℝ) * (Nat.choose b (s - 1) : ℝ) *
            (s.factorial : ℝ) * (Nat.descFactorial n (a + b + 1 - s) : ℝ) := by
          dsimp only [g]
          have hsub : a + b - (s - 1) = a + b + 1 - s := by omega
          rw [hsub]
          calc (Nat.choose a (s - 1) : ℝ) * (Nat.choose b (s - 1) : ℝ) *
                ((s - 1).factorial : ℝ) * ((a : ℝ) - ((s - 1 : ℕ) : ℝ)) *
                (Nat.descFactorial n (a + b + 1 - s) : ℝ)
              = ((Nat.choose a (s - 1) : ℝ) * ((a : ℝ) - ((s - 1 : ℕ) : ℝ))) *
                  (Nat.choose b (s - 1) : ℝ) * ((s - 1).factorial : ℝ) *
                  (Nat.descFactorial n (a + b + 1 - s) : ℝ) := by ring
            _ = (Nat.choose a s : ℝ) * (s : ℝ) * (Nat.choose b (s - 1) : ℝ) *
                  ((s - 1).factorial : ℝ) * (Nat.descFactorial n (a + b + 1 - s) : ℝ) := by
                  rw [hchoose_a]
            _ = (Nat.choose a s : ℝ) * (Nat.choose b (s - 1) : ℝ) *
                  (((s - 1).factorial : ℝ) * (s : ℝ)) *
                  (Nat.descFactorial n (a + b + 1 - s) : ℝ) := by ring
            _ = _ := by rw [hfac]
        have hadd_b : (Nat.choose b s : ℝ) + (Nat.choose b (s - 1) : ℝ) =
            (Nat.choose (b + 1) s : ℝ) := by
          have hnat : Nat.choose b s + Nat.choose b (s - 1) = Nat.choose (b + 1) s := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
            simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
            rw [add_comm, Nat.choose_succ_succ]
          exact_mod_cast hnat
        by_cases hsm : s = min a b + 1
        · have h1 : (if s = min a b + 1 then (0 : ℝ) else f s) = 0 := by simp [hsm]
          have h2 : (if s = 0 then (0 : ℝ) else g (s - 1)) = g (s - 1) := by
            rw [ite_eq_right]; intro h; exact absurd h hs0
          rw [h1, h2, zero_add, hg_eq]
          by_cases hba : b < s
          · have hcb : Nat.choose b s = 0 := Nat.choose_eq_zero_of_lt hba
            have hcb' : (Nat.choose (b + 1) s : ℝ) = (Nat.choose b (s - 1) : ℝ) := by
              rw [← hadd_b, hcb, Nat.cast_zero, zero_add]
            have hsub' : a + (b + 1) - s = a + b + 1 - s := by omega
            rw [hcb', hsub']
          · have has : a < s := by omega
            simp [Nat.choose_eq_zero_of_lt has]
        · have h1 : (if s = min a b + 1 then (0 : ℝ) else f s) = f s := by
            rw [ite_eq_right]; intro h; exact absurd h hsm
          have h2 : (if s = 0 then (0 : ℝ) else g (s - 1)) = g (s - 1) := by
            rw [ite_eq_right]; intro h; exact absurd h hs0
          rw [h1, h2, hg_eq]
          dsimp only [f]
          have hsub' : a + (b + 1) - s = a + b + 1 - s := by omega
          rw [hsub', ← hadd_b]
          ring
    rw [Finset.sum_congr rfl hcombine]
    by_cases hle : min a (b + 1) = min a b
    · rw [hle, Finset.sum_range_succ]
      have hzero : (Nat.choose a (min a b + 1) : ℝ) * (Nat.choose (b + 1) (min a b + 1) : ℝ) *
          ((min a b + 1).factorial : ℝ) *
          (Nat.descFactorial n (a + (b + 1) - (min a b + 1)) : ℝ) = 0 := by
        have hlt : a < min a b + 1 := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      rw [hzero, add_zero]
    · have heq : min a (b + 1) = min a b + 1 := by omega
      rw [heq]

theorem tsum_shiftedDescEst {lam p q : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p) (j : ℕ) :
    ∑' Z : ℕ, shiftedDescEst lam q j Z *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal =
      (p - q) ^ j := by
  have hsumm : ∀ r ∈ Finset.range (j + 1),
      Summable (fun Z : ℕ ↦
        ((Nat.choose j r : ℝ) * (-q) ^ (j - r) / lam ^ r) *
          ((Nat.descFactorial Z r : ℝ) *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) := by
    intro r _
    exact (poissonPMF_hasSum_descFactorial (lam * p) (mul_nonneg hlam.le hp) r).summable.mul_left _
  have hcongr : (fun Z : ℕ ↦ shiftedDescEst lam q j Z *
      (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) =
      fun Z ↦ ∑ r ∈ Finset.range (j + 1),
        ((Nat.choose j r : ℝ) * (-q) ^ (j - r) / lam ^ r) *
          ((Nat.descFactorial Z r : ℝ) *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
    ext Z
    simp only [shiftedDescEst, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hcongr, Summable.tsum_finsetSum hsumm]
  have hterm : ∀ r ∈ Finset.range (j + 1),
      (∑' Z : ℕ, ((Nat.choose j r : ℝ) * (-q) ^ (j - r) / lam ^ r) *
          ((Nat.descFactorial Z r : ℝ) *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) =
        p ^ r * (-q) ^ (j - r) * (Nat.choose j r : ℝ) := by
    intro r _
    rw [tsum_mul_left, poissonPMF_tsum_descFactorial]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    rw [mul_pow]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← add_pow, sub_eq_add_neg]

theorem tsum_shiftedDescEst_sq {lam p q : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p) (j : ℕ) :
    ∑' Z : ℕ, (shiftedDescEst lam q j Z) ^ 2 *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal =
      ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - q) ^ (2 * (j - r)) := by
  have hsumm : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.range (j + 1),
      ∀ r ∈ Finset.range (min a b + 1),
      Summable (fun Z : ℕ ↦
        ((Nat.choose j a : ℝ) * (-q) ^ (j - a) / lam ^ a) *
          ((Nat.choose j b : ℝ) * (-q) ^ (j - b) / lam ^ b) *
          ((Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ)) *
          ((Nat.descFactorial Z (a + b - r) : ℝ) *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) := by
    intro a _ b _ r _
    exact (poissonPMF_hasSum_descFactorial (lam * p) (mul_nonneg hlam.le hp)
      (a + b - r)).summable.mul_left _
  have hcongr : (fun Z : ℕ ↦ (shiftedDescEst lam q j Z) ^ 2 *
      (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) =
      fun Z ↦ ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1),
        ∑ r ∈ Finset.range (min a b + 1),
          ((Nat.choose j a : ℝ) * (-q) ^ (j - a) / lam ^ a) *
            ((Nat.choose j b : ℝ) * (-q) ^ (j - b) / lam ^ b) *
            ((Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ)) *
            ((Nat.descFactorial Z (a + b - r) : ℝ) *
              (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal) := by
    ext Z
    rw [sq, shiftedDescEst, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdesc := descFactorial_mul_descFactorial Z a b
    have heq : ((Nat.choose j a : ℝ) * (-q) ^ (j - a) * (Z.descFactorial a : ℝ) / lam ^ a) *
        ((Nat.choose j b : ℝ) * (-q) ^ (j - b) * (Z.descFactorial b : ℝ) / lam ^ b) *
        (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal =
        ((Nat.choose j a : ℝ) * (-q) ^ (j - a) / lam ^ a) *
          ((Nat.choose j b : ℝ) * (-q) ^ (j - b) / lam ^ b) *
          ((Z.descFactorial a : ℝ) * (Z.descFactorial b : ℝ)) *
          (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal := by ring
    rw [heq, hdesc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hcongr]
  have hsumm1 : ∀ a ∈ Finset.range (j + 1),
      Summable (fun Z : ℕ ↦ ∑ b ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (min a b + 1),
        ((Nat.choose j a : ℝ) * (-q) ^ (j - a) / lam ^ a) *
          ((Nat.choose j b : ℝ) * (-q) ^ (j - b) / lam ^ b) *
          ((Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ)) *
          ((Nat.descFactorial Z (a + b - r) : ℝ) *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) := fun a ha ↦
    summable_sum fun b hb ↦ summable_sum fun r hr ↦ hsumm a ha b hb r hr
  rw [Summable.tsum_finsetSum hsumm1]
  have hinner1 : ∀ a ∈ Finset.range (j + 1),
      (∑' Z : ℕ, ∑ b ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (min a b + 1),
        ((Nat.choose j a : ℝ) * (-q) ^ (j - a) / lam ^ a) *
          ((Nat.choose j b : ℝ) * (-q) ^ (j - b) / lam ^ b) *
          ((Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ)) *
          ((Nat.descFactorial Z (a + b - r) : ℝ) *
            (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) =
      ∑ b ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (min a b + 1),
        (Nat.choose j a : ℝ) * (Nat.choose a r : ℝ) *
          ((Nat.choose j b : ℝ) * (Nat.choose b r : ℝ)) * (r.factorial : ℝ) *
          (-q) ^ (j - a) * (-q) ^ (j - b) * p ^ (a + b - r) / lam ^ r := by
    intro a ha
    have hsumm2 : ∀ b ∈ Finset.range (j + 1),
        Summable (fun Z : ℕ ↦ ∑ r ∈ Finset.range (min a b + 1),
          ((Nat.choose j a : ℝ) * (-q) ^ (j - a) / lam ^ a) *
            ((Nat.choose j b : ℝ) * (-q) ^ (j - b) / lam ^ b) *
            ((Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (r.factorial : ℝ)) *
            ((Nat.descFactorial Z (a + b - r) : ℝ) *
              (poissonPMF (lam * p) (mul_nonneg hlam.le hp) Z).toReal)) := fun b hb ↦
      summable_sum fun r hr ↦ hsumm a ha b hb r hr
    rw [Summable.tsum_finsetSum hsumm2]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Summable.tsum_finsetSum (hsumm a ha b hb)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [tsum_mul_left, poissonPMF_tsum_descFactorial]
    have hr_le : r ≤ a + b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans
      ((min_le_left a b).trans (Nat.le_add_right a b))
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hpow_lam : lam ^ (a + b - r) * lam ^ r = lam ^ (a + b) := by
      rw [← pow_add, Nat.sub_add_cancel hr_le]
    rw [mul_pow]
    field_simp
    calc (Nat.choose j a : ℝ) * (-q) ^ (j - a) * (Nat.choose j b : ℝ) * (-q) ^ (j - b) *
          (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * lam ^ (a + b - r) * p ^ (a + b - r) *
          lam ^ r
        = (Nat.choose j a : ℝ) * (-q) ^ (j - a) * (Nat.choose j b : ℝ) * (-q) ^ (j - b) *
            (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (lam ^ (a + b - r) * lam ^ r) *
            p ^ (a + b - r) := by ring
      _ = (Nat.choose j a : ℝ) * (-q) ^ (j - a) * (Nat.choose j b : ℝ) * (-q) ^ (j - b) *
            (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) * (lam ^ a * lam ^ b) *
            p ^ (a + b - r) := by rw [hpow_lam, pow_add]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hinner1]
  have hswap :
      (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (min a b + 1),
        (Nat.choose j a : ℝ) * (Nat.choose a r : ℝ) *
          ((Nat.choose j b : ℝ) * (Nat.choose b r : ℝ)) * (r.factorial : ℝ) *
          (-q) ^ (j - a) * (-q) ^ (j - b) * p ^ (a + b - r) / lam ^ r) =
      ∑ r ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1),
        if r ≤ a ∧ r ≤ b then
          (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            ((Nat.choose (j - r) (a - r) : ℝ) * p ^ (a - r) * (-q) ^ ((j - r) - (a - r))) *
            ((Nat.choose (j - r) (b - r) : ℝ) * p ^ (b - r) * (-q) ^ ((j - r) - (b - r)))
        else 0 := by
    have h1 : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.range (j + 1),
        (∑ r ∈ Finset.range (min a b + 1),
          (Nat.choose j a : ℝ) * (Nat.choose a r : ℝ) *
            ((Nat.choose j b : ℝ) * (Nat.choose b r : ℝ)) * (r.factorial : ℝ) *
            (-q) ^ (j - a) * (-q) ^ (j - b) * p ^ (a + b - r) / lam ^ r) =
        ∑ r ∈ Finset.range (j + 1), if r ≤ a ∧ r ≤ b then
          (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            ((Nat.choose (j - r) (a - r) : ℝ) * p ^ (a - r) * (-q) ^ ((j - r) - (a - r))) *
            ((Nat.choose (j - r) (b - r) : ℝ) * p ^ (b - r) * (-q) ^ ((j - r) - (b - r)))
        else 0 := by
      intro a ha b hb
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (j + 1)).filter (fun r ↦ r ≤ a ∧ r ≤ b) =
          Finset.range (min a b + 1) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
        have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_ab : r ≤ a ∧ r ≤ b := by
        have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact ⟨h.trans (min_le_left a b), h.trans (min_le_right a b)⟩
      have hra : Nat.choose j a * Nat.choose a r = Nat.choose j r * Nat.choose (j - r) (a - r) :=
        Nat.choose_mul (n := j) hr_ab.1
      have hrb : Nat.choose j b * Nat.choose b r = Nat.choose j r * Nat.choose (j - r) (b - r) :=
        Nat.choose_mul (n := j) hr_ab.2
      have hrac : (Nat.choose j a : ℝ) * (Nat.choose a r : ℝ) =
          (Nat.choose j r : ℝ) * (Nat.choose (j - r) (a - r) : ℝ) := by exact_mod_cast hra
      have hrbc : (Nat.choose j b : ℝ) * (Nat.choose b r : ℝ) =
          (Nat.choose j r : ℝ) * (Nat.choose (j - r) (b - r) : ℝ) := by exact_mod_cast hrb
      have hexp_p : a + b - r = r + (a - r) + (b - r) := by omega
      have hexp_qa : j - a = (j - r) - (a - r) := by omega
      have hexp_qb : j - b = (j - r) - (b - r) := by omega
      rw [hrac, hrbc, hexp_p, hexp_qa, hexp_qb, pow_add, pow_add, div_pow]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp
    refine (Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ h1 a ha b hb).trans ?_
    exact (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfact : ∀ a ∈ Finset.range (j + 1),
      (∑ b ∈ Finset.range (j + 1),
        if r ≤ a ∧ r ≤ b then
          (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            ((Nat.choose (j - r) (a - r) : ℝ) * p ^ (a - r) * (-q) ^ ((j - r) - (a - r))) *
            ((Nat.choose (j - r) (b - r) : ℝ) * p ^ (b - r) * (-q) ^ ((j - r) - (b - r)))
        else 0) =
      (if r ≤ a then
        ((Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          ((Nat.choose (j - r) (a - r) : ℝ) * p ^ (a - r) * (-q) ^ ((j - r) - (a - r)))) *
          (p - q) ^ (j - r)
      else 0) := by
    intro a _
    by_cases hra : r ≤ a
    · simp only [hra, true_and]
      have hpull : (∑ b ∈ Finset.range (j + 1),
          if r ≤ b then
            ((Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
              ((Nat.choose (j - r) (a - r) : ℝ) * p ^ (a - r) * (-q) ^ ((j - r) - (a - r)))) *
              ((Nat.choose (j - r) (b - r) : ℝ) * p ^ (b - r) * (-q) ^ ((j - r) - (b - r)))
          else 0) =
          ((Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            ((Nat.choose (j - r) (a - r) : ℝ) * p ^ (a - r) * (-q) ^ ((j - r) - (a - r)))) *
            ∑ b ∈ Finset.range (j + 1),
              if r ≤ b then
                (Nat.choose (j - r) (b - r) : ℝ) * p ^ (b - r) * (-q) ^ ((j - r) - (b - r))
              else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      rw [hpull]
      congr 1
      have hsum_b : (∑ b ∈ Finset.range (j + 1),
          if r ≤ b then
            (Nat.choose (j - r) (b - r) : ℝ) * p ^ (b - r) * (-q) ^ ((j - r) - (b - r))
          else 0) =
          ∑ b' ∈ Finset.range ((j - r) + 1),
            p ^ b' * (-q) ^ ((j - r) - b') * (Nat.choose (j - r) b' : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun b _ ↦ b - r) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢; omega
        · intro b₁ hb₁ b₂ hb₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂; omega
        · intro b' hb'; refine ⟨b' + r, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hb' ⊢; omega
        · intro _ _; ring
      rw [hsum_b, ← add_pow]
      ring_nf
    · simp [hra]
  rw [Finset.sum_congr rfl hfact]
  have hsum_a : (∑ a ∈ Finset.range (j + 1),
      if r ≤ a then
        ((Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          ((Nat.choose (j - r) (a - r) : ℝ) * p ^ (a - r) * (-q) ^ ((j - r) - (a - r)))) *
          (p - q) ^ (j - r)
      else 0) =
      ((Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r * (p - q) ^ (j - r)) *
        ∑ a' ∈ Finset.range ((j - r) + 1),
          p ^ a' * (-q) ^ ((j - r) - a') * (Nat.choose (j - r) a' : ℝ) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ a - r) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂; omega
    · intro a' ha'; refine ⟨a' + r, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range] at ha' ⊢; omega
    · intro a _; ring
  rw [hsum_a, ← add_pow, show p + -q = p - q by ring]
  rw [show (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
      (p - q) ^ (j - r) * (p - q) ^ (j - r) =
      (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
        ((p - q) ^ (j - r) * (p - q) ^ (j - r)) by ring,
    ← pow_add, show (j - r) + (j - r) = 2 * (j - r) by omega]

end PoissonDistribution

section PoissonizationCoupling

/-- Empirical symbol count vector of `m` samples over `Fin k`. -/
def finCounts {k m : ℕ} (y : Fin m → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun t : Fin m ↦ y t = i).card

private def finCons {k m : ℕ} (i : Fin k) (y : Fin m → Fin k) : Fin (m + 1) → Fin k :=
  Fin.cons i y

lemma sum_finCounts {k m : ℕ} (y : Fin m → Fin k) :
    ∑ i : Fin k, finCounts y i = m := by
  unfold finCounts
  have h := Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ) (t := Finset.univ)
    (fun t _ ↦ Finset.mem_univ (y t))
  simpa using h.symm

private lemma finCounts_finCons {k m : ℕ} (i : Fin k) (y : Fin m → Fin k) (j : Fin k) :
    finCounts (finCons i y) j = (if i = j then 1 else 0) + finCounts y j := by
  unfold finCounts finCons
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩) := by
    ext t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨a, rfl⟩ <;> simp
  have hcons : (Finset.univ.filter fun t : Fin m ↦ y t = j).map
      ⟨Fin.succ, Fin.succ_injective m⟩ =
      (Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩).filter
        fun t : Fin (m + 1) ↦ (Fin.cons i y : Fin (m + 1) → Fin k) t = j := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨a, rfl⟩
    · simp
    · simp [Fin.succ_inj]
  have h0_not : (0 : Fin (m + 1)) ∉ (Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩).filter
      fun t : Fin (m + 1) ↦ (Fin.cons i y : Fin (m + 1) → Fin k) t = j := by simp
  rw [huniv, Finset.filter_insert]
  by_cases hij : i = j
  · subst hij
    simp only [Fin.cons_zero, ↓reduceIte]
    rw [Finset.card_insert_of_notMem h0_not, ← hcons, Finset.card_map]
    omega
  · simp only [Fin.cons_zero, hij, ↓reduceIte, zero_add]
    rw [← hcons, Finset.card_map]

lemma card_finCounts_eq {k m : ℕ} (c : Fin k → ℕ) (hc : ∑ i : Fin k, c i = m) :
    (Finset.univ.filter fun y : Fin m → Fin k ↦ finCounts y = c).card *
        ∏ i : Fin k, (c i).factorial = m.factorial := by
  induction m generalizing c with
  | zero =>
    have hc0 : ∀ i : Fin k, c i = 0 := fun i ↦ by
      have hle : c i ≤ ∑ j : Fin k, c j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (Finset.mem_univ i)
      omega
    have heq : (Finset.univ.filter fun y : Fin 0 → Fin k ↦ finCounts y = c) = Finset.univ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      ext i; simp [finCounts, hc0 i]
    rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp [hc0]
  | succ m ih =>
    have hsplit : (Finset.univ.filter fun y : Fin (m + 1) → Fin k ↦ finCounts y = c) =
        Finset.biUnion (Finset.univ.filter fun i : Fin k ↦ 0 < c i) (fun i ↦
          (Finset.univ.filter fun y' : Fin m → Fin k ↦
            finCounts y' = Function.update c i (c i - 1)).image (finCons i)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · intro hy
        refine ⟨y 0, ?_, fun t ↦ y t.succ, ?_, ?_⟩
        · rw [← hy]; exact Finset.card_pos.mpr ⟨0, by simp⟩
        · ext j
          have hy_eq : y = finCons (y 0) (fun t ↦ y t.succ) := by
            ext t; refine Fin.cases rfl (fun _ ↦ rfl) t
          have hfin := finCounts_finCons (y 0) (fun t ↦ y t.succ) j
          rw [← hy_eq, hy] at hfin
          by_cases hj : j = y 0
          · subst hj; simp only [↓reduceIte, Function.update_self] at hfin ⊢; omega
          · have hne : y 0 ≠ j := Ne.symm hj
            simp only [hne, ↓reduceIte, zero_add] at hfin
            rw [Function.update_of_ne hj, ← hfin]
        · ext t; refine Fin.cases rfl (fun _ ↦ rfl) t
      · rintro ⟨i, hi, y', hy', rfl⟩
        ext j
        rw [finCounts_finCons, hy']
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte, Function.update_self]; omega
        · have hne : i ≠ j := Ne.symm hj
          simp [hne, Function.update_of_ne hj]
    have hdisj : Set.PairwiseDisjoint
        (Finset.univ.filter fun i : Fin k ↦ 0 < c i : Set (Fin k))
        (fun i ↦ (Finset.univ.filter fun y' : Fin m → Fin k ↦
          finCounts y' = Function.update c i (c i - 1)).image (finCons i)) := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_image] at hy₁ hy₂
      obtain ⟨y₁, _, rfl⟩ := hy₁
      obtain ⟨y₂, _, h2⟩ := hy₂
      exact hne (congrArg (fun f : Fin (m + 1) → Fin k ↦ f 0) h2).symm
    rw [hsplit, Finset.card_biUnion hdisj]
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < c i),
        ((Finset.univ.filter fun y' : Fin m → Fin k ↦
          finCounts y' = Function.update c i (c i - 1)).image (finCons i)).card *
          ∏ j : Fin k, (c j).factorial = c i * m.factorial := by
      intro i hi
      have hi_pos : 0 < c i := (Finset.mem_filter.mp hi).2
      have hcard_img : ((Finset.univ.filter fun y' : Fin m → Fin k ↦
          finCounts y' = Function.update c i (c i - 1)).image (finCons i)).card =
          (Finset.univ.filter fun y' : Fin m → Fin k ↦
            finCounts y' = Function.update c i (c i - 1)).card := by
        refine Finset.card_image_of_injective _ fun y₁ y₂ h ↦ ?_
        ext t
        have ht : (finCons i y₁) t.succ = (finCons i y₂) t.succ := congrFun h t.succ
        simp only [finCons, Fin.cons_succ] at ht
        exact congrArg Fin.val ht
      have hsum_upd : ∑ j : Fin k, Function.update c i (c i - 1) j = m := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ Function.update c i (c i - 1) j)
          (Finset.mem_univ i)
        have hadd_c := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
        have heq_erase : ∑ j ∈ Finset.univ.erase i, Function.update c i (c i - 1) j =
            ∑ j ∈ Finset.univ.erase i, c j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [Function.update_self, heq_erase] at hadd
        omega
      have ih_i := ih (Function.update c i (c i - 1)) hsum_upd
      have hprod_split : ∏ j : Fin k, (c j).factorial =
          c i * ∏ j : Fin k, (Function.update c i (c i - 1) j).factorial := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (c j).factorial) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update c i (c i - 1) j).factorial)
            (Finset.mem_univ i), Function.update_self]
        have hcongr_erase : ∏ j ∈ Finset.univ.erase i, (Function.update c i (c i - 1) j).factorial =
            ∏ j ∈ Finset.univ.erase i, (c j).factorial := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hcongr_erase]
        have hfac : (c i).factorial = c i * (c i - 1).factorial := by
          conv_lhs =>
            rw [← Nat.sub_add_cancel hi_pos, Nat.factorial_succ, Nat.sub_add_cancel hi_pos]
        rw [hfac, mul_assoc]
      rw [hcard_img, hprod_split]
      calc _ = c i * ((Finset.univ.filter fun y' : Fin m → Fin k ↦
              finCounts y' = Function.update c i (c i - 1)).card *
              ∏ j : Fin k, (Function.update c i (c i - 1) j).factorial) := by ring
        _ = c i * m.factorial := by rw [ih_i]
    rw [Finset.sum_mul]
    have hsum_filt : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < c i),
        ((Finset.univ.filter fun y' : Fin m → Fin k ↦
          finCounts y' = Function.update c i (c i - 1)).image (finCons i)).card *
          ∏ j : Fin k, (c j).factorial =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < c i), c i * m.factorial :=
      Finset.sum_congr rfl hterm
    rw [hsum_filt, ← Finset.sum_mul]
    have hc_filt : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < c i), c i = m + 1 := by
      have := hc
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ 0 < c i)] at this
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < c i), c i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h0 : ¬ 0 < c i := (Finset.mem_filter.mp hi).2
        omega
      omega
    rw [hc_filt, Nat.factorial_succ]

/-- Randomized Poissonized count coupling: given `N₀` i.i.d. draws `x : Fin N₀ → Fin k`, sample
`m ~ Poisson(lam)`; if `m ≤ N₀`, output the bin counts of the first `m` draws, else `none`. -/
noncomputable def poissonCounts {k : ℕ} (N₀ : ℕ) (lam : ℝ) (h0 : 0 ≤ lam)
    (x : Fin N₀ → Fin k) : PMF (Option (Fin k → ℕ)) :=
  (poissonPMF lam h0).map fun m ↦
    if hm : m ≤ N₀ then
      some (finCounts fun t : Fin m ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩)
    else none

theorem bind_poissonCounts_none_le {k : ℕ} (N₀ : ℕ) (lam : ℝ) (h0 : 0 ≤ lam)
    (hN : lam < (N₀ : ℝ)) (p : PMF (Fin k)) :
    (((iid p N₀).bind (poissonCounts N₀ lam h0)) none).toReal ≤ lam / ((N₀ : ℝ) - lam) ^ 2 := by
  have h1 : ((iid p N₀).bind (poissonCounts N₀ lam h0)) none =
      (poissonPMF lam h0).toOuterMeasure {m : ℕ | N₀ < m} := by
    rw [PMF.bind_apply]
    have hinner : ∀ x : Fin N₀ → Fin k,
        poissonCounts N₀ lam h0 x none = (poissonPMF lam h0).toOuterMeasure {m : ℕ | N₀ < m} := by
      intro x
      rw [poissonCounts, PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ≤ N₀
      · have hnot : ¬ N₀ < m := by omega
        simp [hm, hnot]
      · have hgt : N₀ < m := by omega
        simp [hm, hgt]
    simp_rw [hinner, ENNReal.tsum_mul_right, (iid p N₀).tsum_coe, one_mul]
  rw [h1]
  exact poissonPMF_tail_gt_le lam h0 hN

theorem bind_poissonCounts_some {k : ℕ} (N₀ : ℕ) (lam : ℝ) (h0 : 0 ≤ lam)
    (p : PMF (Fin k)) (c : Fin k → ℕ) (hc : ∑ i : Fin k, c i ≤ N₀) :
    ((iid p N₀).bind (poissonCounts N₀ lam h0)) (some c) =
      piFin (fun i : Fin k ↦ poissonPMF (lam * (p i).toReal) (mul_nonneg h0 ENNReal.toReal_nonneg))
        c := by
  let m := ∑ i : Fin k, c i
  have hm : m ≤ N₀ := hc
  rw [PMF.bind_apply]
  have hinner : ∀ x : Fin N₀ → Fin k,
      poissonCounts N₀ lam h0 x (some c) =
        if finCounts (fun t : Fin m ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩) = c then
          poissonPMF lam h0 m
        else 0 := by
    intro x
    rw [poissonCounts, PMF.map_apply, tsum_eq_single m]
    · simp only [hm, ↓reduceDIte, Option.some.injEq]
      by_cases h : finCounts (fun t : Fin m ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩) = c
      · simp [h]
      · simp [h, Ne.symm h]
    · intro n hn
      by_cases hn_le : n ≤ N₀
      · simp only [hn_le, ↓reduceDIte, Option.some.injEq]
        by_cases heq : c = finCounts (fun t : Fin n ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hn_le⟩)
        · have hsum := sum_finCounts (fun t : Fin n ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hn_le⟩)
          rw [← heq] at hsum
          exact absurd hsum.symm hn
        · simp [heq]
      · simp [hn_le]
  simp_rw [hinner]
  rw [tsum_fintype (L := SummationFilter.unconditional _)]
  have heq_sum : (∑ x : Fin N₀ → Fin k, iid p N₀ x *
      if finCounts (fun t : Fin m ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩) = c then
        poissonPMF lam h0 m else 0) =
      poissonPMF lam h0 m *
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin k ↦ finCounts y = c),
          ∏ t : Fin m, p (y t) := by
    let e : (Fin N₀ → Fin k) ≃ ((Fin m → Fin k) × (Fin (N₀ - m) → Fin k)) :=
      { toFun := fun x ↦
          (fun t ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩,
           fun u ↦ x ⟨m + u.1, by omega⟩)
        invFun := fun yz t ↦
          if ht : t.1 < m then yz.1 ⟨t.1, ht⟩ else yz.2 ⟨t.1 - m, by omega⟩
        left_inv := fun x ↦ by
          ext t
          by_cases ht : t.1 < m
          · simp [ht]
          · simp only [ht, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp [Nat.add_sub_cancel' (not_lt.mp ht)])
        right_inv := fun ⟨y, z⟩ ↦ by
          ext t
          · simp [t.2]
          · have hnot : ¬ m + t.1 < m := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp) }
    have hsum_e : (∑ x : Fin N₀ → Fin k, iid p N₀ x *
        if finCounts (fun t : Fin m ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩) = c then
          poissonPMF lam h0 m else 0) =
        ∑ yz : (Fin m → Fin k) × (Fin (N₀ - m) → Fin k),
          (if finCounts yz.1 = c then poissonPMF lam h0 m else 0) *
            (∏ t : Fin m, p (yz.1 t)) * (∏ u : Fin (N₀ - m), p (yz.2 u)) := by
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      have hprod : iid p N₀ x =
          (∏ t : Fin m, p ((e x).1 t)) * (∏ u : Fin (N₀ - m), p ((e x).2 u)) := by
        rw [iid_apply]
        let fIdx : (Fin m ⊕ Fin (N₀ - m)) ≃ Fin N₀ :=
          { toFun := Sum.elim (fun t ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩)
              (fun u ↦ ⟨m + u.1, by omega⟩)
            invFun := fun t ↦ if ht : t.1 < m then Sum.inl ⟨t.1, ht⟩
              else Sum.inr ⟨t.1 - m, by omega⟩
            left_inv := fun s ↦ by
              cases s with
              | inl t => simp [t.2]
              | inr u =>
                have hnot : ¬ m + u.1 < m := by omega
                simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
                exact Fin.ext (by simp)
            right_inv := fun t ↦ by
              by_cases ht : t.1 < m
              · simp [ht]
              · simp only [ht, ↓reduceDIte, Sum.elim_inr]
                exact Fin.ext (by simp [Nat.add_sub_cancel' (not_lt.mp ht)]) }
        rw [← Fintype.prod_equiv fIdx (fun s ↦ p (x (fIdx s))) (fun t ↦ p (x t)) (fun _ ↦ rfl)]
        rw [Fintype.prod_sum_type]
        rfl
      rw [hprod]
      have he1 : finCounts ((e x).1) =
          finCounts (fun t : Fin m ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩) :=
        rfl
      rw [he1]
      split_ifs with h
      · ring
      · simp
    rw [hsum_e, Fintype.sum_prod_type]
    have hz_sum : ∑ z : Fin (N₀ - m) → Fin k, ∏ u : Fin (N₀ - m), p (z u) = 1 := by
      have := (iid p (N₀ - m)).tsum_coe
      rw [tsum_fintype (L := SummationFilter.unconditional _)] at this
      simpa [iid_apply] using this
    have hcollapse : (∑ y : Fin m → Fin k, ∑ z : Fin (N₀ - m) → Fin k,
        (if finCounts y = c then poissonPMF lam h0 m else 0) *
          (∏ t : Fin m, p (y t)) * (∏ u : Fin (N₀ - m), p (z u))) =
        ∑ y : Fin m → Fin k,
          if finCounts y = c then poissonPMF lam h0 m * ∏ t : Fin m, p (y t) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, hz_sum, mul_one]
      split_ifs <;> simp
    rw [hcollapse, ← Finset.sum_filter, Finset.mul_sum]
  rw [heq_sum]
  have hterm : ∀ y ∈ Finset.univ.filter (fun y : Fin m → Fin k ↦ finCounts y = c),
      ∏ t : Fin m, p (y t) = ∏ i : Fin k, p i ^ c i := by
    intro y hy
    have hyc : finCounts y = c := (Finset.mem_filter.mp hy).2
    rw [← Fintype.prod_fiberwise y (fun t ↦ p (y t))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq : ∏ t : {x : Fin m // y x = i}, p (y t.1) = ∏ _t : {x : Fin m // y x = i}, p i :=
      Finset.prod_congr rfl fun t _ ↦ congrArg p t.2
    rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
    have hcard : (Finset.univ.filter fun t : Fin m ↦ y t = i).card = c i := by
      rw [← hyc]; rfl
    rw [hcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, piFin_apply]
  have hreal_eq :
      ((poissonPMF lam h0 m *
          (((Finset.univ.filter fun y : Fin m → Fin k ↦ finCounts y = c).card : ℝ≥0∞) *
            ∏ i : Fin k, p i ^ c i))).toReal =
      (∏ i : Fin k, poissonPMF (lam * (p i).toReal) (mul_nonneg h0 ENNReal.toReal_nonneg)
        (c i)).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_prod,
      ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_pow, poissonPMF_apply_toReal]
    have hcard_nat := card_finCounts_eq c rfl
    have hcard_real : ((Finset.univ.filter fun y : Fin m → Fin k ↦ finCounts y = c).card : ℝ) *
        ∏ i : Fin k, ((c i).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast hcard_nat
    have hexp_prod : ∏ i : Fin k, Real.exp (-(lam * (p i).toReal)) = Real.exp (-lam) := by
      rw [← Real.exp_sum]
      congr 1
      have hsum_p : ∑ i : Fin k, (p i).toReal = 1 := by
        have hp_sum : ∑ i : Fin k, p i = 1 := by
          rw [← tsum_fintype (L := SummationFilter.unconditional _)]
          exact p.tsum_coe
        rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), hp_sum, ENNReal.toReal_one]
      calc ∑ i : Fin k, -(lam * (p i).toReal) = (-lam) * ∑ i : Fin k, (p i).toReal := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -lam := by rw [hsum_p, mul_one]
    have hlam_prod : ∏ i : Fin k, (lam * (p i).toReal) ^ c i =
        lam ^ m * ∏ i : Fin k, (p i).toReal ^ c i := by
      have hmul_c : ∀ i : Fin k, (lam * (p i).toReal) ^ c i = lam ^ c i * (p i).toReal ^ c i :=
        fun i ↦ mul_pow lam (p i).toReal (c i)
      simp_rw [hmul_c, Finset.prod_mul_distrib]
      rw [Finset.prod_pow_eq_pow_sum]
    have hprod_fac_ne : (∏ i : Fin k, ((c i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hexp_prod, hlam_prod]
    have hdiv_card : ((Finset.univ.filter fun y : Fin m → Fin k ↦ finCounts y = c).card : ℝ) /
        (m.factorial : ℝ) = 1 / ∏ i : Fin k, ((c i).factorial : ℝ) := by
      rw [div_eq_div_iff hm_fac_ne hprod_fac_ne]
      nlinarith [hcard_real]
    calc (Real.exp (-lam) * lam ^ m / (m.factorial : ℝ)) *
          (((Finset.univ.filter fun y : Fin m → Fin k ↦ finCounts y = c).card : ℝ) *
            ∏ i : Fin k, (p i).toReal ^ c i)
        = (Real.exp (-lam) * lam ^ m) *
            (((Finset.univ.filter fun y : Fin m → Fin k ↦ finCounts y = c).card : ℝ) /
              (m.factorial : ℝ)) * ∏ i : Fin k, (p i).toReal ^ c i := by ring
      _ = (Real.exp (-lam) * lam ^ m) * (1 / ∏ i : Fin k, ((c i).factorial : ℝ)) *
            ∏ i : Fin k, (p i).toReal ^ c i := by rw [hdiv_card]
      _ = Real.exp (-lam) * (lam ^ m * ∏ i : Fin k, (p i).toReal ^ c i) /
            ∏ i : Fin k, ((c i).factorial : ℝ) := by ring
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.prod_ne_top fun i _ ↦ ENNReal.pow_ne_top (p.apply_ne_top i))))
    (ENNReal.prod_ne_top fun i _ ↦ PMF.apply_ne_top _ _)).mp hreal_eq

theorem bind_poissonCounts_some_le_piFin {k : ℕ} (N₀ : ℕ) (lam : ℝ) (h0 : 0 ≤ lam)
    (p : PMF (Fin k)) (c : Fin k → ℕ) :
    ((iid p N₀).bind (poissonCounts N₀ lam h0)) (some c) ≤
      piFin (fun i : Fin k ↦ poissonPMF (lam * (p i).toReal) (mul_nonneg h0 ENNReal.toReal_nonneg))
        c := by
  by_cases hc : ∑ i : Fin k, c i ≤ N₀
  · exact (bind_poissonCounts_some N₀ lam h0 p c hc).le
  · have hzero : ((iid p N₀).bind (poissonCounts N₀ lam h0)) (some c) = 0 := by
      rw [PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      have hpc0 : poissonCounts N₀ lam h0 x (some c) = 0 := by
        rw [poissonCounts, PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun m ↦ ?_
        by_cases hm : m ≤ N₀
        · simp only [hm, ↓reduceDIte]
          by_cases hEq : some c =
              some (finCounts fun t : Fin m ↦ x ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩)
          · have hle : ∑ i : Fin k, c i ≤ N₀ := by
              have hceq := Option.some.inj hEq
              rw [hceq, sum_finCounts]
              exact hm
            exact absurd hle hc
          · simp [hEq]
        · simp [hm]
      rw [hpc0, mul_zero]
    rw [hzero]
    exact bot_le

end PoissonizationCoupling

end

end Papers.arxiv_2508_03826
