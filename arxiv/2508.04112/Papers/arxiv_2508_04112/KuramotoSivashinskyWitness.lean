module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2508_04112.PeriodicWaveWitnesses

/-!
# Periodic Steady Wave Witness for the Kuramoto–Sivashinsky Equation

This module constructs a genuine non-constant, smooth ($C^\infty$), real-analytic $L$-periodic
steady solution of the Kuramoto–Sivashinsky equation
$$\partial_x \left(\frac{u^2}{2}\right) + \partial_x^2 u + \partial_x^4 u = 0$$
via Banach's contraction mapping theorem (`ContractingWith.fixedPoint_isFixedPt`) on the closed
ball `waveBall` in `ℓ¹({n : ℕ // 2 ≤ n}, ℝ)` imported from
`Papers.«arxiv-2508.04112».PeriodicWaveWitnesses`.

## Main declarations

* `Papers.«arxiv-2508.04112».WaveWitnesses.exists_steady_ks_wave`: existence of a period
  $L > 0$ and a non-constant $L$-periodic $C^\infty$ steady solution of the Kuramoto–Sivashinsky
  equation with strictly positive $L^2(0, L)$ norm of $\partial_x \phi$.

## Source correspondence

* Section 3.5 (Eq. (3.79)): steady $L$-periodic smooth solution witness for the
  Kuramoto–Sivashinsky equation with quadratic flux $f(u) = u^2 / 2$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_04112.WaveWitnesses

open Filter MeasureTheory Set
open scoped NNReal

/-! ### Kuramoto–Sivashinsky contraction mapping on `waveBall` -/

private def ksNum (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * shiftSum x y n - (1 / 4 : ℝ) * convSum x y n

private lemma ksNum_diff_eq {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) (n : ℕ) :
    ksNum x x n - ksNum y y n = ksNum (x - y) x n + ksNum y (x - y) n := by
  have hs : shiftSum x x n - shiftSum y y n = shiftSum (x - y) x n + shiftSum y (x - y) n := by
    rw [shiftSum_sub_left hx hy hx, shiftSum_sub_right hy hx hy]; ring
  have hc : convSum x x n - convSum y y n = convSum (x - y) x n + convSum y (x - y) n := by
    rw [convSum_sub_left, convSum_sub_right]; ring
  simp only [ksNum]
  linarith

private lemma summable_abs_ksNum {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) : Summable fun n : ℕ ↦ |ksNum x y n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (((summable_abs_shiftSum hx hy).mul_left (1 / 2 : ℝ)).add
      ((summable_abs_convSum hx hy).mul_left (1 / 4 : ℝ)))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]

private lemma tsum_abs_ksNum_le {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) :
    ∑' n : ℕ, |ksNum x y n| ≤ (3 / 8 : ℝ) * ((∑' n : ℕ, |x n|) * ∑' n : ℕ, |y n|) := by
  have hs := summable_abs_shiftSum hx hy
  have hc := summable_abs_convSum hx hy
  have hterm : ∀ n : ℕ,
      |ksNum x y n| ≤ (1 / 2 : ℝ) * |shiftSum x y n| + (1 / 4 : ℝ) * |convSum x y n| := by
    intro n
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  calc
    ∑' n : ℕ, |ksNum x y n|
      ≤ ∑' n : ℕ, ((1 / 2 : ℝ) * |shiftSum x y n| + (1 / 4 : ℝ) * |convSum x y n|) :=
          (summable_abs_ksNum hx hy).tsum_le_tsum hterm ((hs.mul_left _).add (hc.mul_left _))
    _ = (1 / 2 : ℝ) * (∑' n : ℕ, |shiftSum x y n|) +
          (1 / 4 : ℝ) * ∑' n : ℕ, |convSum x y n| := by
        rw [(hs.mul_left _).tsum_add (hc.mul_left _), tsum_mul_left, tsum_mul_left]
    _ ≤ (3 / 8 : ℝ) * ((∑' n : ℕ, |x n|) * ∑' n : ℕ, |y n|) := by
        linarith [tsum_abs_shiftSum_le hx hy, tsum_abs_convSum_le hx hy]

private def ksMu (w : SeqSpace) : ℝ :=
  1 + modeShiftRatio w

private lemma ksMu_bounds {w : SeqSpace} (hw : w ∈ waveBall) :
    9 / 10 < ksMu w ∧ ksMu w < 11 / 10 := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp (abs_modeShiftRatio_lt hw)
  exact ⟨by unfold ksMu; linarith, by unfold ksMu; linarith⟩

private lemma ksMu_sub_le {w w' : SeqSpace} (hw : w ∈ waveBall) (hw' : w' ∈ waveBall) :
    |ksMu w - ksMu w'| ≤ (41 / 160 : ℝ) * ‖w - w'‖ := by
  have hdiff : ksMu w - ksMu w' = modeShiftRatio w - modeShiftRatio w' := by
    simp only [ksMu]; ring
  rw [hdiff]
  exact abs_modeShiftRatio_sub_le hw hw'

private lemma ksDenom_gt {w : SeqSpace} (hw : w ∈ waveBall) {n : ℕ} (hn : 2 ≤ n) :
    5 < (n : ℝ) * ((n : ℝ) ^ 2 * ksMu w - 1) ∧ (n : ℝ) < (n : ℝ) ^ 2 * ksMu w - 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmu := (ksMu_bounds hw).1
  have hsq : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hquad : (n : ℝ) ^ 2 * ksMu w - 1 > 2 * (n : ℝ) * (9 / 10) - 1 := by nlinarith
  have h1 : (n : ℝ) < (n : ℝ) ^ 2 * ksMu w - 1 := by linarith
  have h2 : 5 < (n : ℝ) * ((n : ℝ) ^ 2 * ksMu w - 1) := by
    have hlow : (26 / 10 : ℝ) < (n : ℝ) ^ 2 * ksMu w - 1 := by linarith
    nlinarith
  exact ⟨h2, h1⟩

private def ksStep (w : ↥waveBall) (i : TailIdx) : ℝ :=
  ksNum (extWeight w.1) (extWeight w.1) i.1 /
    ((i.1 : ℝ) * ((i.1 : ℝ) ^ 2 * ksMu w.1 - 1))

private lemma abs_ksStep_le (w : ↥waveBall) (i : TailIdx) :
    |ksStep w i| ≤ (1 / 5 : ℝ) * |ksNum (extWeight w.1) (extWeight w.1) i.1| := by
  have hd : 5 < (i.1 : ℝ) * ((i.1 : ℝ) ^ 2 * ksMu w.1 - 1) := (ksDenom_gt w.2 i.2).1
  have hd_pos : 0 < (i.1 : ℝ) * ((i.1 : ℝ) ^ 2 * ksMu w.1 - 1) := by linarith
  rw [ksStep, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  nlinarith [abs_nonneg (ksNum (extWeight w.1) (extWeight w.1) i.1), hd]

private lemma ksStep_summable (w : ↥waveBall) :
    Summable fun i : TailIdx ↦ |ksStep w i| := by
  have hq : Summable fun i : TailIdx ↦ |ksNum (extWeight w.1) (extWeight w.1) i.1| :=
    (summable_abs_ksNum (summable_abs_extWeight w.1) (summable_abs_extWeight w.1)).comp_injective
      Subtype.coe_injective
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_ksStep_le w)
    (hq.mul_left (1 / 5 : ℝ))

private def ksMap (w : ↥waveBall) : ↥waveBall :=
  ⟨mkSeqSpace (ksStep w) (ksStep_summable w), by
    rw [mem_waveBall_iff]
    refine norm_mkSeqSpace_le _ ?_
    have hx := summable_abs_extWeight w.1
    have hq_nat := summable_abs_ksNum hx hx
    have hq_sub : Summable fun i : TailIdx ↦ |ksNum (extWeight w.1) (extWeight w.1) i.1| :=
      hq_nat.comp_injective Subtype.coe_injective
    have hsum1 : ∑' i : TailIdx, |ksStep w i| ≤
        (1 / 5 : ℝ) * ∑' i : TailIdx, |ksNum (extWeight w.1) (extWeight w.1) i.1| := by
      rw [← tsum_mul_left]
      exact (ksStep_summable w).tsum_le_tsum (abs_ksStep_le w) (hq_sub.mul_left _)
    have hsum2 : ∑' i : TailIdx, |ksNum (extWeight w.1) (extWeight w.1) i.1| ≤
        ∑' n : ℕ, |ksNum (extWeight w.1) (extWeight w.1) n| :=
      hq_sub.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective (fun _ _ ↦ abs_nonneg _)
        (fun _ ↦ le_rfl) hq_nat
    have hsum3 : ∑' n : ℕ, |ksNum (extWeight w.1) (extWeight w.1) n| ≤
        (3 / 8 : ℝ) * (41 / 400 : ℝ) ^ 2 := by
      refine (tsum_abs_ksNum_le hx hx).trans ?_
      have hx_le := tsum_abs_extWeight_le_of_mem w.2
      have hx_nn : 0 ≤ ∑' n : ℕ, |extWeight w.1 n| := tsum_nonneg fun _ ↦ abs_nonneg _
      nlinarith
    calc
      ∑' i : TailIdx, |ksStep w i|
        ≤ (1 / 5 : ℝ) * ((3 / 8 : ℝ) * (41 / 400 : ℝ) ^ 2) :=
            hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans hsum3) (by norm_num))
      _ ≤ waveBallRadius := by norm_num [waveBallRadius_def, waveAmplitude_def]⟩

private lemma ksMap_contracting : ContractingWith (1 / 2 : ℝ≥0) ksMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' ↦ ?_⟩
  simp only [Subtype.dist_eq, dist_eq_norm, ksMap]
  have hx := summable_abs_extWeight w.1
  have hx' := summable_abs_extWeight w'.1
  have hxx' : Summable fun n : ℕ ↦ |(extWeight w.1 - extWeight w'.1) n| :=
    summable_abs_extWeight_sub w.1 w'.1
  have hx_le := tsum_abs_extWeight_le_of_mem w.2
  have hx'_le := tsum_abs_extWeight_le_of_mem w'.2
  have hdiff_sum : Summable fun n : ℕ ↦
      |ksNum (extWeight w.1) (extWeight w.1) n -
        ksNum (extWeight w'.1) (extWeight w'.1) n| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      ((summable_abs_ksNum hxx' hx).add (summable_abs_ksNum hx' hxx'))
    rw [ksNum_diff_eq hx hx' n]
    exact abs_add_le _ _
  have hdiff_tsum : ∑' n : ℕ, |ksNum (extWeight w.1) (extWeight w.1) n -
      ksNum (extWeight w'.1) (extWeight w'.1) n| ≤
      (41 / 200 : ℝ) * (3 / 8 : ℝ) * ‖w.1 - w'.1‖ := by
    have hq1 := tsum_abs_ksNum_le hxx' hx
    have hq2 := tsum_abs_ksNum_le hx' hxx'
    have hsub_norm : (∑' n : ℕ, |(extWeight w.1 - extWeight w'.1) n|) = ‖w.1 - w'.1‖ :=
      tsum_abs_extWeight_sub w.1 w'.1
    rw [hsub_norm] at hq1 hq2
    have hsub1 := summable_abs_ksNum hxx' hx
    have hsub2 := summable_abs_ksNum hx' hxx'
    have hsplit : ∑' n : ℕ, |ksNum (extWeight w.1) (extWeight w.1) n -
        ksNum (extWeight w'.1) (extWeight w'.1) n| ≤
        (∑' n : ℕ, |ksNum (extWeight w.1 - extWeight w'.1) (extWeight w.1) n|) +
          ∑' n : ℕ, |ksNum (extWeight w'.1) (extWeight w.1 - extWeight w'.1) n| := by
      rw [← hsub1.tsum_add hsub2]
      exact hdiff_sum.tsum_le_tsum
        (fun n ↦ by rw [ksNum_diff_eq hx hx' n]; exact abs_add_le _ _) (hsub1.add hsub2)
    have hnn : 0 ≤ ‖w.1 - w'.1‖ := norm_nonneg _
    nlinarith
  have hq'_nat := summable_abs_ksNum hx' hx'
  have hq'_tsum : ∑' n : ℕ, |ksNum (extWeight w'.1) (extWeight w'.1) n| ≤ 1 / 200 := by
    refine (tsum_abs_ksNum_le hx' hx').trans ?_
    have h0 : 0 ≤ ∑' n : ℕ, |extWeight w'.1 n| := tsum_nonneg fun _ ↦ abs_nonneg _
    have hnum : (3 / 8 : ℝ) * (41 / 400 : ℝ) ^ 2 ≤ 1 / 200 := by norm_num
    nlinarith
  have hterm : ∀ i : TailIdx,
      |ksStep w i - ksStep w' i| ≤
        (1 / 5 : ℝ) * |ksNum (extWeight w.1) (extWeight w.1) i.1 -
            ksNum (extWeight w'.1) (extWeight w'.1) i.1| +
          ((41 / 320 : ℝ) * ‖w.1 - w'.1‖) *
            |ksNum (extWeight w'.1) (extWeight w'.1) i.1| := by
    intro i
    set n : ℝ := (i.1 : ℝ)
    set A : ℝ := n ^ 2 * ksMu w.1 - 1
    set A' : ℝ := n ^ 2 * ksMu w'.1 - 1
    have hn_ge : 2 ≤ n := by dsimp only [n]; exact_mod_cast i.2
    have hA_gt : n < A := (ksDenom_gt w.2 i.2).2
    have hA'_gt : n < A' := (ksDenom_gt w'.2 i.2).2
    have hnA : 5 < n * A := (ksDenom_gt w.2 i.2).1
    have hsub_eq : ksStep w i - ksStep w' i =
        (ksNum (extWeight w.1) (extWeight w.1) i.1 -
            ksNum (extWeight w'.1) (extWeight w'.1) i.1) / (n * A) +
          ksNum (extWeight w'.1) (extWeight w'.1) i.1 *
            (n * (ksMu w'.1 - ksMu w.1)) / (A * A') := by
      change ksNum (extWeight w.1) (extWeight w.1) i.1 / (n * A) -
          ksNum (extWeight w'.1) (extWeight w'.1) i.1 / (n * A') = _
      have hn0 : n ≠ 0 := by linarith
      have hA0 : A ≠ 0 := by linarith
      have hA'0 : A' ≠ 0 := by linarith
      have hAA' : A' = A + n ^ 2 * (ksMu w'.1 - ksMu w.1) := by simp only [A, A']; ring
      field_simp
      rw [hAA']; ring
    rw [hsub_eq]
    refine (abs_add_le _ _).trans ?_
    have ht1 : |(ksNum (extWeight w.1) (extWeight w.1) i.1 -
          ksNum (extWeight w'.1) (extWeight w'.1) i.1) / (n * A)| ≤
        (1 / 5 : ℝ) * |ksNum (extWeight w.1) (extWeight w.1) i.1 -
          ksNum (extWeight w'.1) (extWeight w'.1) i.1| := by
      have hnA_pos : 0 < n * A := by linarith
      rw [abs_div, abs_of_pos hnA_pos, div_le_iff₀ hnA_pos]
      nlinarith [abs_nonneg (ksNum (extWeight w.1) (extWeight w.1) i.1 -
        ksNum (extWeight w'.1) (extWeight w'.1) i.1), hnA]
    have ht2 : |ksNum (extWeight w'.1) (extWeight w'.1) i.1 *
          (n * (ksMu w'.1 - ksMu w.1)) / (A * A')| ≤
        ((41 / 320 : ℝ) * ‖w.1 - w'.1‖) *
          |ksNum (extWeight w'.1) (extWeight w'.1) i.1| := by
      have hA_pos : 0 < A := by linarith
      have hA'_pos : 0 < A' := by linarith
      have hAA'_ge : 2 * n ≤ A * A' := by nlinarith
      have hAA'_pos : 0 < A * A' := mul_pos hA_pos hA'_pos
      have hn_pos : 0 < n := by linarith
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hAA'_pos, abs_of_pos hn_pos, abs_sub_comm]
      have hmu := ksMu_sub_le w.2 w'.2
      calc
        |ksNum (extWeight w'.1) (extWeight w'.1) i.1| * (n * |ksMu w.1 - ksMu w'.1|) / (A * A')
          ≤ |ksNum (extWeight w'.1) (extWeight w'.1) i.1| *
              (n * ((41 / 160 : ℝ) * ‖w.1 - w'.1‖)) / (2 * n) := by gcongr
        _ = ((41 / 320 : ℝ) * ‖w.1 - w'.1‖) *
              |ksNum (extWeight w'.1) (extWeight w'.1) i.1| := by
            have hn0 : n ≠ 0 := hn_pos.ne'
            field_simp; ring
    exact add_le_add ht1 ht2
  have hmain := norm_mkSeqSpace_sub_le (ksStep_summable w) (ksStep_summable w')
    hdiff_sum hq'_nat (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (by norm_num) (by positivity) hterm
  have hnorm_nn : 0 ≤ ‖w.1 - w'.1‖ := norm_nonneg _
  refine hmain.trans ?_
  have hcomb : (1 / 5 : ℝ) * ((41 / 200 : ℝ) * (3 / 8 : ℝ) * ‖w.1 - w'.1‖) +
      ((41 / 320 : ℝ) * ‖w.1 - w'.1‖) * (1 / 200 : ℝ) ≤ (1 / 2 : ℝ) * ‖w.1 - w'.1‖ := by
    nlinarith
  calc
    (1 / 5 : ℝ) * (∑' n : ℕ, |ksNum (extWeight w.1) (extWeight w.1) n -
          ksNum (extWeight w'.1) (extWeight w'.1) n|) +
        ((41 / 320 : ℝ) * ‖w.1 - w'.1‖) *
          ∑' n : ℕ, |ksNum (extWeight w'.1) (extWeight w'.1) n|
      ≤ (1 / 5 : ℝ) * ((41 / 200 : ℝ) * (3 / 8 : ℝ) * ‖w.1 - w'.1‖) +
          ((41 / 320 : ℝ) * ‖w.1 - w'.1‖) * (1 / 200 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff_tsum (by norm_num))
            (mul_le_mul_of_nonneg_left hq'_tsum (by positivity))
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖w.1 - w'.1‖ := by simpa using hcomb

/-! ### Sine-series square identity and Kuramoto–Sivashinsky witness -/

private lemma half_sq_tsum_sin_eq {b : ℕ → ℝ} (hb : Summable fun n ↦ |b n|) (hb0 : b 0 = 0)
    (y : ℝ) :
    (1 / 2 : ℝ) * (∑' n : ℕ, b n * Real.sin ((n : ℝ) * y)) ^ 2 =
      (1 / 4 : ℝ) * (∑' m : ℕ, b m ^ 2) +
        ∑' n : ℕ, ((1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) -
            (1 / 4 : ℝ) * convSum b b (n + 1)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * y) := by
  have hs : Summable fun n : ℕ ↦ ‖b n * Real.sin ((n : ℝ) * y)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hb
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [sq, tsum_mul_tsum_of_summable_norm hs hs, ← tsum_mul_left]
  have hsin_id : ∀ p : ℕ × ℕ,
      (1 / 2 : ℝ) * ((b p.1 * Real.sin ((p.1 : ℝ) * y)) * (b p.2 * Real.sin ((p.2 : ℝ) * y))) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (b p.1 * b p.2) * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * y)) -
          (1 / 2 : ℝ) *
            ((1 / 2 : ℝ) * (b p.1 * b p.2) * Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * y)) := by
    intro p
    rw [show ((p.1 : ℝ) - (p.2 : ℝ)) * y = (p.1 : ℝ) * y - (p.2 : ℝ) * y by ring,
      show ((p.1 : ℝ) + (p.2 : ℝ)) * y = (p.1 : ℝ) * y + (p.2 : ℝ) * y by ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hsub_sum : Summable fun p : ℕ × ℕ ↦
      (1 / 2 : ℝ) * (b p.1 * b p.2) * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * y) :=
    ((summable_prod_mul hb (fun p ↦ Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * y))
      (fun _ ↦ Real.abs_cos_le_one _)).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  have hadd_sum : Summable fun p : ℕ × ℕ ↦
      (1 / 2 : ℝ) * (b p.1 * b p.2) * Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * y) :=
    ((summable_prod_mul hb (fun p ↦ Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * y))
      (fun _ ↦ Real.abs_cos_le_one _)).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  rw [tsum_congr hsin_id, (hsub_sum.mul_left _).tsum_sub (hadd_sum.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_prod_cos_sub hb hb0 y, tsum_prod_cos_add hb y]
  have hs_conv := summable_conv_cos hb (1 / 2 : ℝ) y
  rw [hs_conv.tsum_eq_zero_add,
    show ((1 / 2 : ℝ) * convSum b b 0) * Real.cos (((0 : ℕ) : ℝ) * y) = 0 by simp [hb0], zero_add]
  have hs_shift_tail := summable_shift_cos hb (1 / 2 : ℝ) y
  have hs_conv_tail : Summable fun n : ℕ ↦
      ((1 / 4 : ℝ) * convSum b b (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) :=
    (((summable_nat_add_iff 1).mpr hs_conv).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  rw [mul_add, ← mul_assoc, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
  have hdist1 : (1 / 2 : ℝ) * (∑' n : ℕ, (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * y)) =
      ∑' n : ℕ, ((1 / 2 : ℝ) * ∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * y) := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hdist2 : (1 / 2 : ℝ) * (∑' n : ℕ, ((1 / 2 : ℝ) * convSum b b (n + 1)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * y)) =
      ∑' n : ℕ, ((1 / 4 : ℝ) * convSum b b (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  rw [hdist1, hdist2, add_sub_assoc, ← hs_shift_tail.tsum_sub hs_conv_tail]
  congr 1; refine tsum_congr fun _ ↦ ?_; ring

private lemma nat_le_pow_two (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ']; omega

private lemma ks_integrated_identity {b : ℕ → ℝ} {μ : ℝ} {ψ : ℝ → ℝ}
    (hb_sum : Summable fun n : ℕ ↦ |b n|) (hb0 : b 0 = 0)
    (hb_decay : ∀ n : ℕ, |b n| ≤ 1 * (1 / 2 : ℝ) ^ n)
    (hψ_def : ∀ y : ℝ, ψ y = ∑' n : ℕ, b n * Real.sin ((n : ℝ) * y))
    (hd1_ψ : ∀ y : ℝ, deriv ψ y = ∑' n : ℕ, b n * (n : ℝ) * Real.cos ((n : ℝ) * y))
    (hd3_ψ : ∀ y : ℝ, iteratedDeriv 3 ψ y =
      -∑' n : ℕ, b n * (n : ℝ) ^ 3 * Real.cos ((n : ℝ) * y))
    (hmode : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ((n : ℝ) ^ 2 * μ - 1) * b n =
        (1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + n)) - (1 / 4 : ℝ) * convSum b b n)
    (y : ℝ) :
    (1 / 2 : ℝ) * ψ y ^ 2 + deriv ψ y + μ * iteratedDeriv 3 ψ y =
      (1 / 4 : ℝ) * ∑' m : ℕ, b m ^ 2 := by
  let gammaKS : ℝ := (1 / 4 : ℝ) * ∑' m : ℕ, b m ^ 2
  have hs_d1 : Summable fun n : ℕ ↦ b n * (n : ℝ) * Real.cos ((n : ℝ) * y) :=
    (summable_trig_mul_cos hb_decay 1 y).congr fun _ ↦ by ring
  have hs_d3 := summable_trig_mul_cos hb_decay 3 y
  have hs_quad : Summable fun n : ℕ ↦
      ((1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) -
          (1 / 4 : ℝ) * convSum b b (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) :=
    ((summable_shift_cos hb_sum (1 / 2 : ℝ) y).sub
      (((summable_nat_add_iff 1).mpr (summable_conv_cos hb_sum (1 / 2 : ℝ) y)).mul_left
        (1 / 2 : ℝ))).congr fun _ ↦ by ring
  have hs_d1t : Summable fun n : ℕ ↦
      (b (n + 1) * ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) :=
    (summable_nat_add_iff 1).mpr hs_d1
  have hs_d3t : Summable fun n : ℕ ↦
      (μ * (b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) :=
    (((summable_nat_add_iff 1).mpr hs_d3).mul_left μ).congr fun _ ↦ by ring
  set Q := ∑' n : ℕ, ((1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) -
      (1 / 4 : ℝ) * convSum b b (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * y)
  set D₁ := ∑' n : ℕ, (b (n + 1) * ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * y)
  set D₃ := ∑' n : ℕ, (μ * (b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3)) *
      Real.cos (((n + 1 : ℕ) : ℝ) * y)
  have hS_zero : Q + D₁ - D₃ = 0 := by
    rw [show Q + D₁ - D₃ = ∑' n : ℕ,
        (((1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) -
            (1 / 4 : ℝ) * convSum b b (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) +
          (b (n + 1) * ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) -
          (μ * (b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3)) * Real.cos (((n + 1 : ℕ) : ℝ) * y)) by
      rw [(hs_quad.add hs_d1t).tsum_sub hs_d3t, hs_quad.tsum_add hs_d1t]]
    have hterm0 : ∀ n : ℕ,
        ((1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) -
            (1 / 4 : ℝ) * convSum b b (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) +
          (b (n + 1) * ((n + 1 : ℕ) : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) -
          (μ * (b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3)) * Real.cos (((n + 1 : ℕ) : ℝ) * y) = 0 := by
      intro n
      have hm := hmode (n + 1) (by omega)
      have hcoeff : ((1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) -
          (1 / 4 : ℝ) * convSum b b (n + 1)) +
          b (n + 1) * ((n + 1 : ℕ) : ℝ) - μ * (b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3) = 0 := by
        linarith [hm]
      calc
        _ = (((1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + (n + 1))) -
              (1 / 4 : ℝ) * convSum b b (n + 1)) +
              b (n + 1) * ((n + 1 : ℕ) : ℝ) - μ * (b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3)) *
            Real.cos (((n + 1 : ℕ) : ℝ) * y) := by ring
        _ = 0 := by rw [hcoeff, zero_mul]
    rw [tsum_congr hterm0, tsum_zero]
  rw [hψ_def y, half_sq_tsum_sin_eq hb_sum hb0 y, hd1_ψ y, hd3_ψ y, hs_d1.tsum_eq_zero_add,
    hs_d3.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  have hD3_eq : μ * -(∑' n : ℕ, b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3 *
      Real.cos (((n + 1 : ℕ) : ℝ) * y)) = -D₃ := by
    rw [mul_neg, ← tsum_mul_left]
    congr 1; exact tsum_congr fun _ ↦ by ring
  change gammaKS + Q + D₁ + μ * -(∑' n : ℕ, b (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 3 *
      Real.cos (((n + 1 : ℕ) : ℝ) * y)) = gammaKS
  rw [hD3_eq]
  linarith [hS_zero]

private lemma ks_nonconst_and_d1_ne (w₀ : ↥waveBall) {b : ℕ → ℝ} {κ : ℝ} {ψ ϕ : ℝ → ℝ}
    (hκ_pos : 0 < κ) (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hb_def : ∀ n : ℕ, b n = (1 / 2 : ℝ) ^ n * extWeight w₀.1 n)
    (hb_decay : ∀ n : ℕ, |b n| ≤ 1 * (1 / 2 : ℝ) ^ n)
    (hψ_def : ∀ y : ℝ, ψ y = ∑' n : ℕ, b n * Real.sin ((n : ℝ) * y))
    (hϕ_def : ϕ = fun t ↦ κ * ψ (κ * t))
    (hd1_ψ : ∀ y : ℝ, deriv ψ y = ∑' n : ℕ, b n * (n : ℝ) * Real.cos ((n : ℝ) * y)) :
    (∃ t : ℝ, ϕ t ≠ ϕ 0) ∧ deriv ϕ 0 ≠ 0 := by
  have hb_sum : Summable fun n : ℕ ↦ |b n| :=
    (summable_half_pow_mul (summable_abs_extWeight w₀.1)).congr fun n ↦ by rw [← hb_def n]
  have hb0 : b 0 = 0 := by rw [hb_def 0, extWeight_zero, mul_zero]
  have hb1 : b 1 = waveAmplitude := by rw [hb_def 1, extWeight_one]; ring
  refine ⟨⟨(Real.pi / 2) / κ, ?_⟩, ?_⟩
  · have h0 : ϕ 0 = 0 := by simp [hϕ_def, hψ_def]
    have harg : κ * ((Real.pi / 2) / κ) = Real.pi / 2 := by
      have hκ0 : κ ≠ 0 := hκ_pos.ne'; field_simp
    have hψ_pi2 : 0 < ψ (Real.pi / 2) := by
      have hs_pi2 : Summable fun n : ℕ ↦ b n * Real.sin ((n : ℝ) * (Real.pi / 2)) :=
        Summable.of_norm_bounded hb_sum fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have hsplit : ψ (Real.pi / 2) =
          waveAmplitude + ∑' m : ℕ, b (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * (Real.pi / 2)) := by
        rw [hψ_def (Real.pi / 2), ← hs_pi2.sum_add_tsum_nat_add 2, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp [hb0, hb1]
      have htail_bnd := abs_tsum_tail_le w₀
        (f := fun m ↦ b (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * (Real.pi / 2)))
        (by norm_num : (0 : ℝ) ≤ 1 / 4) fun m ↦ by
          rw [hb_def (m + 2), extWeight_add_two, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
          have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 4 := by
            rw [show (1 / 2 : ℝ) ^ (m + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m by ring]
            exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
          exact (mul_le_mul (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hab := (abs_le.mp htail_bnd).1
      rw [hsplit]
      linarith [show 0 < waveAmplitude - (1 / 4 : ℝ) * waveBallRadius by
        norm_num [waveAmplitude_def, waveBallRadius_def]]
    rw [h0, hϕ_def]; dsimp only; rw [harg]; exact (mul_pos hκ_pos hψ_pi2).ne'
  · have hd1 : deriv ϕ 0 = κ ^ 2 * deriv ψ 0 := by
      have h := congrFun (iteratedDeriv_comp_const_mul (n := 1)
        (hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) κ) 0
      rw [← iteratedDeriv_one, hϕ_def, iteratedDeriv_const_mul_field, h]
      simp only [iteratedDeriv_one, mul_zero]; ring
    have hψ_d1 : 0 < deriv ψ 0 := by
      rw [hd1_ψ 0]
      have hs_d1 : Summable fun n : ℕ ↦ b n * (n : ℝ) * Real.cos ((n : ℝ) * 0) :=
        (summable_trig_mul_cos hb_decay 1 0).congr fun _ ↦ by ring
      rw [← hs_d1.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, mul_zero, Real.cos_zero, zero_add, Nat.cast_one, mul_one, hb1]
      have htail_bnd := abs_tsum_tail_le w₀
        (f := fun m ↦ b (m + 2) * ((m + 2 : ℕ) : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1) fun m ↦ by
          have hpow : (1 / 2 : ℝ) ^ (m + 2) * ((m + 2 : ℕ) : ℝ) ≤ 1 := by
            have hn : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
              exact_mod_cast nat_le_pow_two (m + 2)
            rw [show (1 / 2 : ℝ) ^ (m + 2) = ((2 : ℝ) ^ (m + 2))⁻¹ by simp, ← div_eq_inv_mul,
              div_le_one (by positivity)]
            exact hn
          rw [hb_def (m + 2), extWeight_add_two, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 2))]
          calc (1 / 2 : ℝ) ^ (m + 2) * |w₀.1 ⟨m + 2, by omega⟩| * ((m + 2 : ℕ) : ℝ)
            _ = ((1 / 2 : ℝ) ^ (m + 2) * ((m + 2 : ℕ) : ℝ)) * |w₀.1 ⟨m + 2, by omega⟩| := by ring
            _ ≤ 1 * |w₀.1 ⟨m + 2, by omega⟩| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      have hab := (abs_le.mp htail_bnd).1
      linarith [show 0 < waveAmplitude - 1 * waveBallRadius by
        norm_num [waveAmplitude_def, waveBallRadius_def]]
    rw [hd1]; exact (mul_pos (pow_pos hκ_pos 2) hψ_d1).ne'

/-- Existence of a period $L > 0$ and a genuine non-constant, $L$-periodic, $C^\infty$ steady
solution of the Kuramoto–Sivashinsky equation $\phi \phi' + \phi'' + \phi^{(4)} = 0$ with
strictly positive $L^2(0, L)$ norm of $\phi'$. -/
theorem exists_steady_ks_wave :
    ∃ L > 0, ∃ ϕ : ℝ → ℝ,
      Function.Periodic ϕ L ∧
      ContDiff ℝ (⊤ : ℕ∞) ϕ ∧
      (∀ x : ℝ, ϕ x * deriv ϕ x + iteratedDeriv 2 ϕ x + iteratedDeriv 4 ϕ x = 0) ∧
      (∃ x : ℝ, ϕ x ≠ ϕ 0) ∧
      0 < ∫ x in (0 : ℝ)..L, (deriv ϕ x) ^ 2 := by
  let w₀ : ↥waveBall := ksMap_contracting.fixedPoint ksMap
  have hw₀_fix : ksMap w₀ = w₀ := ksMap_contracting.fixedPoint_isFixedPt
  let x : ℕ → ℝ := extWeight w₀.1
  let μ : ℝ := ksMu w₀.1
  have hμ_pos : 0 < μ := by linarith [(ksMu_bounds w₀.2).1]
  let κ : ℝ := Real.sqrt μ
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hμ_pos
  have hκ_sq : κ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  let L : ℝ := 2 * Real.pi / κ
  have hL_pos : 0 < L := div_pos (by positivity [Real.pi_pos]) hκ_pos
  let b : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * x n
  let ψ : ℝ → ℝ := fun y ↦ ∑' n : ℕ, b n * Real.sin ((n : ℝ) * y)
  let ϕ : ℝ → ℝ := fun t ↦ κ * ψ (κ * t)
  have hb_sum : Summable fun n : ℕ ↦ |b n| := summable_half_pow_mul (summable_abs_extWeight w₀.1)
  have hb0 : b 0 = 0 := by simp [b, x]
  have hb1 : b 1 = waveAmplitude := by
    change (1 / 2 : ℝ) ^ 1 * extWeight w₀.1 1 = waveAmplitude; rw [extWeight_one]; ring
  have hb_decay : ∀ n : ℕ, |b n| ≤ 1 * (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [one_mul]; change |(1 / 2 : ℝ) ^ n * x n| ≤ (1 / 2 : ℝ) ^ n
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ((extWeight_elem_le w₀.2 n).trans (by norm_num))
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_trig_series hb_decay Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
  have hϕ_smooth : ContDiff ℝ (⊤ : ℕ∞) ϕ :=
    contDiff_const.mul (hψ_smooth.comp (contDiff_const.mul contDiff_id))
  have hϕ_per : Function.Periodic ϕ L := fun t ↦ by
    simp only [ϕ]; congr 1; refine tsum_congr fun n ↦ ?_; congr 1
    have harg : (n : ℝ) * (κ * (t + L)) = (n : ℝ) * (κ * t) + n * (2 * Real.pi) := by
      have hκ0 : κ ≠ 0 := hκ_pos.ne'; simp only [L]; field_simp
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hmode : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ((n : ℝ) ^ 2 * μ - 1) * b n =
        (1 / 2 : ℝ) * (∑' m : ℕ, b (m + 1) * b (m + 1 + n)) - (1 / 4 : ℝ) * convSum b b n := by
    intro n hn
    have hscal := quadCoeff_scaling x n
    dsimp only at hscal
    change convSum b b n = (1 / 2 : ℝ) ^ n * convSum x x n ∧
        (∑' m : ℕ, b (m + 1) * b (m + 1 + n)) = (1 / 2 : ℝ) ^ n * shiftSum x x n at hscal
    rw [hscal.1, hscal.2]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [hb1, convSum_one_of_zero (extWeight_zero w₀.1) (extWeight_zero w₀.1)]
      simp only [μ, ksMu, modeShiftRatio_def, x, Nat.cast_one, one_pow, one_mul, mul_zero,
        sub_zero]
      have hamp0 : waveAmplitude ≠ 0 := waveAmplitude_pos.ne'
      field_simp; ring
    · have hfix_i : ksStep w₀ ⟨n, hn2⟩ = w₀.1 ⟨n, hn2⟩ := by
        simpa only [ksMap, mkSeqSpace_apply] using
          congrArg (fun z : ↥waveBall ↦ z.1 ⟨n, hn2⟩) hw₀_fix
      have hfix' : x n = ksNum x x n / ((n : ℝ) * ((n : ℝ) ^ 2 * μ - 1)) := by
        change extWeight w₀.1 n = _; rw [extWeight_of_le hn2 w₀.1, ← hfix_i]; rfl
      have hd0 : (n : ℝ) * ((n : ℝ) ^ 2 * μ - 1) ≠ 0 := by linarith [(ksDenom_gt w₀.2 hn2).1]
      rw [eq_div_iff hd0] at hfix'
      have hmul : (n : ℝ) * ((n : ℝ) ^ 2 * μ - 1) * x n = ksNum x x n := by linarith
      calc (n : ℝ) * ((n : ℝ) ^ 2 * μ - 1) * b n
        _ = (1 / 2 : ℝ) ^ n * ((n : ℝ) * ((n : ℝ) ^ 2 * μ - 1) * x n) := by simp only [b]; ring
        _ = (1 / 2 : ℝ) ^ n * ksNum x x n := by rw [hmul]
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * shiftSum x x n) -
              (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n * convSum x x n) := by simp only [ksNum]; ring
  have hd1_ψ : ∀ y : ℝ, deriv ψ y = ∑' n : ℕ, b n * (n : ℝ) * Real.cos ((n : ℝ) * y) := fun y ↦ by
    rw [← iteratedDeriv_one,
      iteratedDeriv_trig_series hb_decay Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one 1 y]
    have h1 : iteratedDeriv 1 Real.sin = Real.cos := by simp
    rw [h1]; exact tsum_congr fun _ ↦ by ring
  have hd3_ψ : ∀ y : ℝ,
      iteratedDeriv 3 ψ y = -∑' n : ℕ, b n * (n : ℝ) ^ 3 * Real.cos ((n : ℝ) * y) := fun y ↦ by
    rw [iteratedDeriv_trig_series hb_decay Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one 3 y]
    have h3 : iteratedDeriv 3 Real.sin = -Real.cos := by simp
    rw [h3, ← tsum_neg]; exact tsum_congr fun _ ↦ by simp only [Pi.neg_apply]; ring
  have hintegrated_ψ := ks_integrated_identity (ψ := ψ) hb_sum hb0 hb_decay (fun _ ↦ rfl)
    hd1_ψ hd3_ψ hmode
  have hode_ψ : ∀ y : ℝ, ψ y * deriv ψ y + iteratedDeriv 2 ψ y + μ * iteratedDeriv 4 ψ y = 0 :=
    fun y ↦ by
      have hd_ψ : HasDerivAt ψ (deriv ψ y) y :=
        (hψ_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd_sq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ψ s ^ 2) (ψ y * deriv ψ y) y := by
        simpa [mul_comm, mul_assoc] using (hd_ψ.pow 2).const_mul (1 / 2 : ℝ)
      have hd_1 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ y) y := by
        rw [show iteratedDeriv 2 ψ y = deriv (deriv ψ) y by
          simpa [iteratedDeriv_one] using congrFun (iteratedDeriv_succ (n := 1) (f := ψ)) y]
        have h1d : Differentiable ℝ (deriv ψ) := by
          simpa [iteratedDeriv_one] using hψ_smooth.differentiable_iteratedDeriv 1
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 1))
        exact h1d.differentiableAt.hasDerivAt
      have hd_3 : HasDerivAt (fun s ↦ μ * iteratedDeriv 3 ψ s) (μ * iteratedDeriv 4 ψ y) y := by
        rw [iteratedDeriv_succ (n := 3)]
        exact ((hψ_smooth.differentiable_iteratedDeriv 3
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 3))).differentiableAt.hasDerivAt).const_mul μ
      exact ((hd_sq.add hd_1).add hd_3).unique
        ((hasDerivAt_const y _).congr_of_eventuallyEq (Eventually.of_forall hintegrated_ψ))
  have hode : ∀ t : ℝ, ϕ t * deriv ϕ t + iteratedDeriv 2 ϕ t + iteratedDeriv 4 ϕ t = 0 := fun t ↦ by
    have hd1 : deriv ϕ t = κ ^ 2 * deriv ψ (κ * t) := by
      have h := congrFun (iteratedDeriv_comp_const_mul (n := 1)
        (hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) κ) t
      rw [← iteratedDeriv_one, show ϕ = fun x ↦ κ * ψ (κ * x) from rfl,
        iteratedDeriv_const_mul_field, h]
      simp only [iteratedDeriv_one]; ring
    have hd2 : iteratedDeriv 2 ϕ t = κ ^ 3 * iteratedDeriv 2 ψ (κ * t) := by
      have h := congrFun (iteratedDeriv_comp_const_mul (n := 2)
        (hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) κ) t
      rw [show ϕ = fun x ↦ κ * ψ (κ * x) from rfl, iteratedDeriv_const_mul_field, h]; ring
    have hd4 : iteratedDeriv 4 ϕ t = κ ^ 5 * iteratedDeriv 4 ψ (κ * t) := by
      have h := congrFun (iteratedDeriv_comp_const_mul (n := 4)
        (hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) κ) t
      rw [show ϕ = fun x ↦ κ * ψ (κ * x) from rfl, iteratedDeriv_const_mul_field, h]; ring
    rw [hd1, hd2, hd4]
    calc (κ * ψ (κ * t)) * (κ ^ 2 * deriv ψ (κ * t)) + κ ^ 3 * iteratedDeriv 2 ψ (κ * t) +
          κ ^ 5 * iteratedDeriv 4 ψ (κ * t)
      _ = κ ^ 3 * (ψ (κ * t) * deriv ψ (κ * t) + iteratedDeriv 2 ψ (κ * t) +
            κ ^ 2 * iteratedDeriv 4 ψ (κ * t)) := by ring
      _ = κ ^ 3 * (ψ (κ * t) * deriv ψ (κ * t) + iteratedDeriv 2 ψ (κ * t) +
            μ * iteratedDeriv 4 ψ (κ * t)) := by rw [hκ_sq]
      _ = 0 := by rw [hode_ψ (κ * t), mul_zero]
  obtain ⟨hnonconst, hd1_zero⟩ := ks_nonconst_and_d1_ne (b := b) (ϕ := ϕ) w₀ hκ_pos hψ_smooth
    (fun _ ↦ rfl) hb_decay (fun _ ↦ rfl) rfl hd1_ψ
  have hL2_pos : 0 < ∫ t in (0 : ℝ)..L, (deriv ϕ t) ^ 2 :=
    intervalIntegral.integral_pos hL_pos
      ((hϕ_smooth.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, hL_pos.le⟩, sq_pos_iff.mpr hd1_zero⟩
  exact ⟨L, hL_pos, ϕ, hϕ_per, hϕ_smooth, hode, hnonconst, hL2_pos⟩

end Papers.arxiv_2508_04112.WaveWitnesses
