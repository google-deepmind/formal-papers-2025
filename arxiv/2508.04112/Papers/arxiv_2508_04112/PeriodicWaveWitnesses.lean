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
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Periodic Steady Wave Infrastructure and Kawahara Wave Witness

This module develops weighted `ℓ¹` sequence-space, discrete convolution, and smooth trigonometric
series infrastructure for periodic steady waves, and constructs a non-constant $2\pi$-periodic
$C^\infty$ steady solution of the Kawahara equation $\phi \phi' + \phi''' - \phi^{(5)} = 0$ via
Banach's contraction mapping theorem on a closed ball in `ℓ¹({n : ℕ // 2 ≤ n}, ℝ)`.

## Main declarations

* `Papers.«arxiv-2508.04112».WaveWitnesses.SeqSpace`,
  `Papers.«arxiv-2508.04112».WaveWitnesses.waveBall`,
  `Papers.«arxiv-2508.04112».WaveWitnesses.extWeight`: weighted `ℓ¹` tail sequence space,
  closed contraction ball, and full mode sequence extension.
* `Papers.«arxiv-2508.04112».WaveWitnesses.convSum`,
  `Papers.«arxiv-2508.04112».WaveWitnesses.shiftSum`: finite Cauchy convolution and shifted
  correlation operators governing quadratic trigonometric mode interactions.
* `Papers.«arxiv-2508.04112».WaveWitnesses.contDiff_trig_series`,
  `Papers.«arxiv-2508.04112».WaveWitnesses.iteratedDeriv_trig_series`: $C^\infty$ regularity
  and termwise higher derivatives of exponentially decaying trigonometric series.
* `Papers.«arxiv-2508.04112».WaveWitnesses.exists_steady_kawahara_wave`: existence of a
  non-constant $2\pi$-periodic $C^\infty$ steady Kawahara wave with `c 1 = 1 / 20`, positive
  $L^2(0, 2\pi)$ norm of $\phi''$, and nonzero first cosine Fourier mode of $\phi''$.

## Source correspondence

* Section 3.2 (Eq. (3.31)): steady $2\pi$-periodic smooth solution
  witness for the Kawahara equation with quadratic flux $f(u) = u^2 / 2$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_04112.WaveWitnesses

open Filter MeasureTheory Set
open scoped NNReal ENNReal lp

/-! ### Weighted `ℓ¹` sequence space and quadratic mode bounds -/

/-- Index subtype `{n : ℕ // 2 ≤ n}` of higher Fourier modes solved by contraction. -/
abbrev TailIdx : Type := {n : ℕ // 2 ≤ n}

/-- Banach space `ℓ¹(TailIdx, ℝ)` of absolutely summable higher-mode weights. -/
abbrev SeqSpace : Type := ℓ¹(TailIdx, ℝ)

/-- Fundamental mode amplitude parameter `1 / 20` for small-amplitude periodic steady waves. -/
def waveAmplitude : ℝ := 1 / 20

/-- Explicit rational value of `waveAmplitude`. -/
lemma waveAmplitude_def : waveAmplitude = 1 / 20 := by rfl

/-- Strict positivity of `waveAmplitude`. -/
lemma waveAmplitude_pos : 0 < waveAmplitude := by norm_num [waveAmplitude_def]

/-- Radius `waveAmplitude ^ 2` of the closed contraction ball in `SeqSpace`. -/
def waveBallRadius : ℝ := waveAmplitude ^ 2

/-- Defining formula for `waveBallRadius` in terms of `waveAmplitude`. -/
lemma waveBallRadius_def : waveBallRadius = waveAmplitude ^ 2 := by rfl

/-- Nonnegativity of `waveBallRadius`. -/
lemma waveBallRadius_nonneg : 0 ≤ waveBallRadius := by
  norm_num [waveBallRadius_def, waveAmplitude_def]

/-- Closed ball of radius `waveBallRadius` centered at `0` in `SeqSpace`. -/
def waveBall : Set SeqSpace := Metric.closedBall 0 waveBallRadius

/-- Membership in `waveBall` is equivalent to the norm bound `‖w‖ ≤ waveBallRadius`. -/
lemma mem_waveBall_iff {w : SeqSpace} : w ∈ waveBall ↔ ‖w‖ ≤ waveBallRadius := by
  rw [waveBall, Metric.mem_closedBall, dist_zero_right]

/-- `waveBall` is nonempty since `0` lies in the closed ball of radius `waveBallRadius`. -/
instance instNonemptyWaveBall : Nonempty ↥waveBall :=
  ⟨⟨0, Metric.mem_closedBall_self waveBallRadius_nonneg⟩⟩

/-- `waveBall` is a complete metric space as a closed subset of the Banach space `SeqSpace`. -/
instance instCompleteSpaceWaveBall : CompleteSpace ↥waveBall :=
  Metric.isClosed_closedBall.completeSpace_coe

private def tailEquivNat : TailIdx ≃ ℕ where
  toFun i := i.1 - 2
  invFun m := ⟨m + 2, by omega⟩
  left_inv i := by ext; exact Nat.sub_add_cancel i.2
  right_inv m := by simp

private lemma summable_abs_lp (w : SeqSpace) : Summable fun i : TailIdx ↦ |w i| := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp only [ENNReal.toReal_one, zero_lt_one]
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using (lp.memℓp w).summable hp

private lemma norm_lp_eq_tsum_abs (w : SeqSpace) : ‖w‖ = ∑' i : TailIdx, |w i| := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp only [ENNReal.toReal_one, zero_lt_one]
  simpa only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs] using
    lp.norm_eq_tsum_rpow hp w

/-- Constructs an element of `SeqSpace` from an absolutely summable tail sequence. -/
def mkSeqSpace (g : TailIdx → ℝ) (hg : Summable fun i : TailIdx ↦ |g i|) : SeqSpace :=
  ⟨g, memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hg)⟩

/-- Pointwise evaluation of `mkSeqSpace` on a tail mode index. -/
lemma mkSeqSpace_apply (g : TailIdx → ℝ) (hg : Summable fun i : TailIdx ↦ |g i|) (i : TailIdx) :
    mkSeqSpace g hg i = g i := by rfl

/-- Norm upper bound for `mkSeqSpace g hg` from an upper bound on `∑' i, |g i|`. -/
lemma norm_mkSeqSpace_le {g : TailIdx → ℝ} (hg : Summable fun i : TailIdx ↦ |g i|)
    {C : ℝ} (hC : ∑' i : TailIdx, |g i| ≤ C) :
    ‖mkSeqSpace g hg‖ ≤ C := by
  rw [norm_lp_eq_tsum_abs]; exact hC

/-- `ℓ¹` difference bound for `mkSeqSpace` under a two-term pointwise majorant. -/
lemma norm_mkSeqSpace_sub_le {g₁ g₂ : TailIdx → ℝ}
    (hg₁ : Summable fun i : TailIdx ↦ |g₁ i|) (hg₂ : Summable fun i : TailIdx ↦ |g₂ i|)
    {d₁ d₂ : ℕ → ℝ} (hd₁ : Summable d₁) (hd₂ : Summable d₂)
    (hd₁_nn : ∀ n, 0 ≤ d₁ n) (hd₂_nn : ∀ n, 0 ≤ d₂ n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ i : TailIdx, |g₁ i - g₂ i| ≤ a * d₁ i.1 + b * d₂ i.1) :
    ‖mkSeqSpace g₁ hg₁ - mkSeqSpace g₂ hg₂‖ ≤ a * (∑' n : ℕ, d₁ n) + b * ∑' n : ℕ, d₂ n := by
  rw [norm_lp_eq_tsum_abs]
  have hd₁_i : Summable fun i : TailIdx ↦ d₁ i.1 := hd₁.comp_injective Subtype.coe_injective
  have hd₂_i : Summable fun i : TailIdx ↦ d₂ i.1 := hd₂.comp_injective Subtype.coe_injective
  have hlhs := summable_abs_lp (mkSeqSpace g₁ hg₁ - mkSeqSpace g₂ hg₂)
  have hsum_i : ∑' i : TailIdx, |(mkSeqSpace g₁ hg₁ - mkSeqSpace g₂ hg₂) i| ≤
      a * (∑' i : TailIdx, d₁ i.1) + b * ∑' i : TailIdx, d₂ i.1 := by
    calc
      ∑' i : TailIdx, |(mkSeqSpace g₁ hg₁ - mkSeqSpace g₂ hg₂) i|
        ≤ ∑' i : TailIdx, (a * d₁ i.1 + b * d₂ i.1) :=
          hlhs.tsum_le_tsum hle ((hd₁_i.mul_left a).add (hd₂_i.mul_left b))
      _ = _ := by
        rw [(hd₁_i.mul_left a).tsum_add (hd₂_i.mul_left b), tsum_mul_left, tsum_mul_left]
  have hi₁ := hd₁_i.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
    (fun n _ ↦ hd₁_nn n) (fun _ ↦ le_rfl) hd₁
  have hi₂ := hd₂_i.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
    (fun n _ ↦ hd₂_nn n) (fun _ ↦ le_rfl) hd₂
  exact hsum_i.trans (add_le_add (mul_le_mul_of_nonneg_left hi₁ ha)
    (mul_le_mul_of_nonneg_left hi₂ hb))

/-- Extension of `w : SeqSpace` to `ℕ` with mode `0` equal to `0` and mode `1` equal to
`2 * waveAmplitude`. -/
def extWeight (w : SeqSpace) : ℕ → ℝ
  | 0 => 0
  | 1 => 2 * waveAmplitude
  | n + 2 => w ⟨n + 2, by omega⟩

/-- Mode `0` of `extWeight w` vanishes. -/
@[simp] lemma extWeight_zero (w : SeqSpace) : extWeight w 0 = 0 := by rfl

/-- Mode `1` of `extWeight w` equals `2 * waveAmplitude`. -/
@[simp] lemma extWeight_one (w : SeqSpace) : extWeight w 1 = 2 * waveAmplitude := by rfl

/-- Higher modes `n + 2` of `extWeight w` agree with `w`. -/
@[simp]
lemma extWeight_add_two (w : SeqSpace) (n : ℕ) : extWeight w (n + 2) = w ⟨n + 2, by omega⟩ := by
  rfl

/-- Evaluation of `extWeight w n` for any index `n ≥ 2`. -/
lemma extWeight_of_le {n : ℕ} (hn : 2 ≤ n) (w : SeqSpace) : extWeight w n = w ⟨n, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Absolute summability of `extWeight w` for any `w : SeqSpace`. -/
lemma summable_abs_extWeight (w : SeqSpace) : Summable fun n : ℕ ↦ |extWeight w n| := by
  rw [← summable_nat_add_iff 2]
  exact (tailEquivNat.symm.summable_iff).mpr (summable_abs_lp w)

private lemma tsum_abs_extWeight (w : SeqSpace) :
    ∑' n : ℕ, |extWeight w n| = 2 * waveAmplitude + ‖w‖ := by
  rw [← (summable_abs_extWeight w).sum_add_tsum_nat_add 2, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : |extWeight w 1| = 2 * waveAmplitude := by
    rw [extWeight_one, abs_of_pos (by linarith [waveAmplitude_pos])]
  have htail : (∑' m : ℕ, |extWeight w (m + 2)|) = ‖w‖ := by
    rw [norm_lp_eq_tsum_abs]
    exact tailEquivNat.symm.tsum_eq fun i : TailIdx ↦ |w i|
  simp only [extWeight_zero, abs_zero, zero_add, h1, htail]

/-- Total `ℓ¹` norm bound `∑' n, |extWeight w n| ≤ 41 / 400` for `w ∈ waveBall`. -/
lemma tsum_abs_extWeight_le_of_mem {w : SeqSpace} (hw : w ∈ waveBall) :
    ∑' n : ℕ, |extWeight w n| ≤ 41 / 400 := by
  rw [tsum_abs_extWeight]
  have hw_norm := mem_waveBall_iff.mp hw
  linarith [show 2 * waveAmplitude + waveBallRadius = 41 / 400 by
    norm_num [waveAmplitude_def, waveBallRadius_def]]

/-- Absolute summability of the difference `extWeight w - extWeight w'`. -/
lemma summable_abs_extWeight_sub (w w' : SeqSpace) :
    Summable fun n : ℕ ↦ |extWeight w n - extWeight w' n| := by
  rw [← summable_nat_add_iff 2]
  exact (tailEquivNat.symm.summable_iff).mpr (summable_abs_lp (w - w'))

/-- Exact `ℓ¹` identity `∑' n, |extWeight w n - extWeight w' n| = ‖w - w'‖`. -/
lemma tsum_abs_extWeight_sub (w w' : SeqSpace) :
    ∑' n : ℕ, |extWeight w n - extWeight w' n| = ‖w - w'‖ := by
  rw [← (summable_abs_extWeight_sub w w').sum_add_tsum_nat_add 2, Finset.sum_range_succ,
    Finset.sum_range_one]
  have htail : (∑' m : ℕ, |extWeight w (m + 2) - extWeight w' (m + 2)|) = ‖w - w'‖ := by
    rw [norm_lp_eq_tsum_abs]
    exact tailEquivNat.symm.tsum_eq fun i : TailIdx ↦ |(w - w') i|
  simp only [extWeight_zero, extWeight_one, sub_self, abs_zero, add_zero, zero_add, htail]

/-- Uniform pointwise bound `|extWeight w n| ≤ 1 / 10` for `w ∈ waveBall`. -/
lemma extWeight_elem_le {w : SeqSpace} (hw : w ∈ waveBall) (n : ℕ) :
    |extWeight w n| ≤ 1 / 10 := by
  have hw_norm := mem_waveBall_iff.mp hw
  rcases n with _ | _ | k
  · simp
  · norm_num [extWeight_one, waveAmplitude_def]
  · have hi : |w ⟨k + 2, by omega⟩| ≤ ‖w‖ := by
      rw [norm_lp_eq_tsum_abs]
      exact (summable_abs_lp w).le_tsum ⟨k + 2, by omega⟩ fun _ _ ↦ abs_nonneg _
    have hk : |extWeight w (k + 2)| ≤ waveBallRadius := by
      simpa only [extWeight_add_two] using hi.trans hw_norm
    linarith [show waveBallRadius ≤ 1 / 10 by norm_num [waveBallRadius_def, waveAmplitude_def]]

/-- Tail series bound `|∑' m, f m| ≤ C * waveBallRadius` when `|f m| ≤ C * |w ⟨m + 2, _⟩|` for
`w ∈ waveBall`. -/
lemma abs_tsum_tail_le (w : ↥waveBall) {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ m : ℕ, |f m| ≤ C * |w.1 ⟨m + 2, by omega⟩|) :
    |∑' m : ℕ, f m| ≤ C * waveBallRadius := by
  have ht : Summable fun m : ℕ ↦ |w.1 ⟨m + 2, by omega⟩| :=
    (tailEquivNat.symm.summable_iff).mpr (summable_abs_lp w.1)
  have hs_abs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hf (ht.mul_left C)
  have hnorm : |∑' m : ℕ, f m| ≤ ∑' m : ℕ, |f m| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (hs_abs.congr fun _ ↦ (Real.norm_eq_abs _).symm)
  have hsum_le : ∑' m : ℕ, |f m| ≤ C * ‖w.1‖ := by
    rw [norm_lp_eq_tsum_abs, ← tailEquivNat.symm.tsum_eq (fun i : TailIdx ↦ |w.1 i|),
      ← tsum_mul_left]
    exact hs_abs.tsum_le_tsum hf (ht.mul_left C)
  exact hnorm.trans (hsum_le.trans (mul_le_mul_of_nonneg_left (mem_waveBall_iff.mp w.2) hC))

/-- Finite Cauchy convolution `∑ j ∈ range (n + 1), x j * y (n - j)` of two sequences on `ℕ`. -/
def convSum (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), x j * y (n - j)

/-- Evaluation of `convSum` at mode `0`. -/
@[simp] lemma convSum_zero (x y : ℕ → ℝ) : convSum x y 0 = x 0 * y 0 := by simp [convSum]

/-- Linearity of `convSum` in its first argument with respect to subtraction. -/
lemma convSum_sub_left (x₁ x₂ y : ℕ → ℝ) (n : ℕ) :
    convSum (x₁ - x₂) y n = convSum x₁ y n - convSum x₂ y n := by
  simp only [convSum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `convSum` in its second argument with respect to subtraction. -/
lemma convSum_sub_right (x y₁ y₂ : ℕ → ℝ) (n : ℕ) :
    convSum x (y₁ - y₂) n = convSum x y₁ n - convSum x y₂ n := by
  simp only [convSum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Vanishing of `convSum x y 1` whenever both sequences vanish at `0`. -/
lemma convSum_one_of_zero {x y : ℕ → ℝ} (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    convSum x y 1 = 0 := by
  simp [convSum, Finset.sum_range_succ, hx0, hy0]

/-- Absolute summability of `convSum x y` for absolutely summable sequences `x` and `y`. -/
lemma summable_abs_convSum {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) : Summable fun n : ℕ ↦ |convSum x y n| := by
  simpa only [Real.norm_eq_abs, convSum] using
    summable_norm_sum_mul_range_of_summable_norm (R := ℝ)
      (by simpa only [Real.norm_eq_abs] using hx) (by simpa only [Real.norm_eq_abs] using hy)

/-- Submultiplicativity of the `ℓ¹` norm under `convSum`. -/
lemma tsum_abs_convSum_le {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) :
    ∑' n : ℕ, |convSum x y n| ≤ (∑' n : ℕ, |x n|) * ∑' n : ℕ, |y n| := by
  have h1 : ∀ n : ℕ, |convSum x y n| ≤ ∑ j ∈ Finset.range (n + 1), |x j| * |y (n - j)| := fun n ↦
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
  have hx' : Summable fun n ↦ ‖|x n|‖ := by simpa only [Real.norm_eq_abs, abs_abs] using hx
  have hy' : Summable fun n ↦ ‖|y n|‖ := by simpa only [Real.norm_eq_abs, abs_abs] using hy
  have hs_rhs : Summable fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), |x j| * |y (n - j)| :=
    (summable_norm_sum_mul_range_of_summable_norm hx' hy').congr fun _ ↦ by
      simp only [Real.norm_eq_abs]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact ((summable_abs_convSum hx hy).tsum_le_tsum h1 hs_rhs).trans_eq
    (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hx' hy').symm

/-- Geometrically weighted shifted correlation of two sequences on `ℕ` with ratio `1 / 4`. -/
def shiftSum (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))

private lemma shiftProd_summable_prod {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) :
    Summable fun p : ℕ × ℕ ↦
      |(1 / 4 : ℝ) ^ (p.1 + 1) * (x (p.1 + 1) * y (p.1 + 1 + p.2))| := by
  have hprod := hx.mul_of_nonneg hy (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.1 + 1 + p.2)) := by
    intro p q hpq; simp only [Prod.mk.injEq] at hpq; ext <;> omega
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
    ((hprod.comp_injective hinj).mul_left (1 / 4 : ℝ))
  dsimp only [Function.comp_def]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
  have hpow : (1 / 4 : ℝ) ^ (p.1 + 1) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) ^ (p.1 + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ p.1 by ring]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma summable_shiftTerm {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) (n : ℕ) :
    Summable fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n)) :=
  ((shiftProd_summable_prod hx hy).comp_injective
    (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective (fun m : ℕ ↦ (m, n)))).of_abs

/-- Linearity of `shiftSum` in its first argument for absolutely summable sequences. -/
lemma shiftSum_sub_left {x₁ x₂ y : ℕ → ℝ} (hx₁ : Summable fun n ↦ |x₁ n|)
    (hx₂ : Summable fun n ↦ |x₂ n|) (hy : Summable fun n ↦ |y n|) (n : ℕ) :
    shiftSum (x₁ - x₂) y n = shiftSum x₁ y n - shiftSum x₂ y n := by
  simp only [shiftSum, ← (summable_shiftTerm hx₁ hy n).tsum_sub (summable_shiftTerm hx₂ hy n)]
  exact tsum_congr fun _ ↦ by simp only [Pi.sub_apply]; ring

/-- Linearity of `shiftSum` in its second argument for absolutely summable sequences. -/
lemma shiftSum_sub_right {x y₁ y₂ : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy₁ : Summable fun n ↦ |y₁ n|) (hy₂ : Summable fun n ↦ |y₂ n|) (n : ℕ) :
    shiftSum x (y₁ - y₂) n = shiftSum x y₁ n - shiftSum x y₂ n := by
  simp only [shiftSum, ← (summable_shiftTerm hx hy₁ n).tsum_sub (summable_shiftTerm hx hy₂ n)]
  exact tsum_congr fun _ ↦ by simp only [Pi.sub_apply]; ring

private lemma abs_shiftSum_le_tsum {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) (n : ℕ) :
    |shiftSum x y n| ≤ ∑' m : ℕ, |(1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))| := by
  have hs := ((shiftProd_summable_prod hx hy).comp_injective
    (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective (fun m : ℕ ↦ (m, n)))).congr
    fun m ↦ (Real.norm_eq_abs ((1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n)))).symm
  simpa only [Real.norm_eq_abs, shiftSum] using norm_tsum_le_tsum_norm hs

/-- Absolute summability of `shiftSum x y` for absolutely summable sequences `x` and `y`. -/
lemma summable_abs_shiftSum {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) : Summable fun n : ℕ ↦ |shiftSum x y n| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_shiftSum_le_tsum hx hy)
    (shiftProd_summable_prod hx hy).prod_symm.prod

/-- `ℓ¹` bound on `shiftSum x y` with geometric prefactor `1 / 4`. -/
lemma tsum_abs_shiftSum_le {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) :
    ∑' n : ℕ, |shiftSum x y n| ≤ (1 / 4 : ℝ) * ((∑' n : ℕ, |x n|) * ∑' n : ℕ, |y n|) := by
  have hprod := shiftProd_summable_prod hx hy
  have h2 := (summable_abs_shiftSum hx hy).tsum_le_tsum (abs_shiftSum_le_tsum hx hy)
    hprod.prod_symm.prod
  have h4 : ∀ m : ℕ,
      (∑' n : ℕ, |(1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))|) ≤
        (1 / 4 : ℝ) * (|x (m + 1)| * ∑' k : ℕ, |y k|) := by
    intro m
    have hy_shift : Summable fun n : ℕ ↦ |y (m + 1 + n)| := by
      simpa only [add_comm (m + 1)] using (summable_nat_add_iff (m + 1)).mpr hy
    have hpow : (1 / 4 : ℝ) ^ (m + 1) ≤ 1 / 4 := by
      rw [show (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m by ring]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hterm : ∀ n : ℕ, |(1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))| ≤
        ((1 / 4 : ℝ) * |x (m + 1)|) * |y (m + 1 + n)| := fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)) (abs_nonneg _)
    have hle_sum : (∑' n : ℕ, |(1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))|) ≤
        ((1 / 4 : ℝ) * |x (m + 1)|) * ∑' n : ℕ, |y (m + 1 + n)| := by
      rw [← tsum_mul_left]
      exact (hprod.prod_factor m).tsum_le_tsum hterm (hy_shift.mul_left _)
    have htail : (∑' n : ℕ, |y (m + 1 + n)|) ≤ ∑' k : ℕ, |y k| := by
      rw [show (∑' n : ℕ, |y (m + 1 + n)|) = ∑' n : ℕ, |y (n + (m + 1))| from
        tsum_congr fun _ ↦ by rw [add_comm], ← hy.sum_add_tsum_nat_add (m + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact hle_sum.trans ((mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq (by ring))
  have hx_shift : Summable fun m : ℕ ↦ |x (m + 1)| := (summable_nat_add_iff 1).mpr hx
  have h5 : (∑' m : ℕ, (1 / 4 : ℝ) * (|x (m + 1)| * ∑' k : ℕ, |y k|)) ≤
      (1 / 4 : ℝ) * ((∑' n : ℕ, |x n|) * ∑' k : ℕ, |y k|) := by
    rw [tsum_mul_left, tsum_mul_right]
    have htail_x : (∑' m : ℕ, |x (m + 1)|) ≤ ∑' n : ℕ, |x n| := by
      rw [← hx.sum_add_tsum_nat_add 1]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right htail_x (tsum_nonneg fun _ ↦ abs_nonneg _)) (by norm_num)
  have h3 : (∑' n : ℕ, ∑' m : ℕ, |(1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))|) =
      ∑' m : ℕ, ∑' n : ℕ, |(1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))| :=
    Summable.tsum_comm
      (f := fun m n ↦ |(1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * y (m + 1 + n))|) hprod
  exact h2.trans (h3.le.trans
    ((hprod.prod.tsum_le_tsum h4 ((hx_shift.mul_right _).mul_left _)).trans h5))

/-- Pointwise bound on `shiftSum x y n` by `(1 / 4) * (∑' m, |x m|) * (∑' m, |y m|)`. -/
lemma abs_shiftSum_le {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) (n : ℕ) :
    |shiftSum x y n| ≤ (1 / 4 : ℝ) * ((∑' m : ℕ, |x m|) * ∑' m : ℕ, |y m|) :=
  ((summable_abs_shiftSum hx hy).le_tsum n fun _ _ ↦ abs_nonneg _).trans
    (tsum_abs_shiftSum_le hx hy)

/-- First-mode nonlinear shift ratio `shiftSum (extWeight w) (extWeight w) 1 / (4 * waveAmplitude)`
governing bifurcation parameter shifts on `waveBall`. -/
def modeShiftRatio (w : SeqSpace) : ℝ :=
  shiftSum (extWeight w) (extWeight w) 1 / (4 * waveAmplitude)

/-- Defining formula for `modeShiftRatio`. -/
lemma modeShiftRatio_def (w : SeqSpace) :
    modeShiftRatio w = shiftSum (extWeight w) (extWeight w) 1 / (4 * waveAmplitude) := by rfl

/-- Strict bound `|modeShiftRatio w| < 1 / 10` for every `w ∈ waveBall`. -/
lemma abs_modeShiftRatio_lt {w : SeqSpace} (hw : w ∈ waveBall) :
    |modeShiftRatio w| < 1 / 10 := by
  have hx := summable_abs_extWeight w
  have hx_le := tsum_abs_extWeight_le_of_mem hw
  have hx_nn : 0 ≤ ∑' n : ℕ, |extWeight w n| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hs1 : |shiftSum (extWeight w) (extWeight w) 1| ≤ (1 / 4 : ℝ) * (41 / 400) ^ 2 :=
    (abs_shiftSum_le hx hx 1).trans (by nlinarith)
  have h4pos : 0 < 4 * waveAmplitude := by linarith [waveAmplitude_pos]
  rw [modeShiftRatio_def, abs_div, abs_of_pos h4pos, div_lt_iff₀ h4pos]
  linarith [show (1 / 4 : ℝ) * (41 / 400 : ℝ) ^ 2 < 1 / 10 * (4 * waveAmplitude) by
    norm_num [waveAmplitude_def]]

/-- Lipschitz bound `|modeShiftRatio w - modeShiftRatio w'| ≤ (41 / 160) * ‖w - w'‖` on
`waveBall`. -/
lemma abs_modeShiftRatio_sub_le {w w' : SeqSpace} (hw : w ∈ waveBall) (hw' : w' ∈ waveBall) :
    |modeShiftRatio w - modeShiftRatio w'| ≤ (41 / 160 : ℝ) * ‖w - w'‖ := by
  have hx := summable_abs_extWeight w
  have hx' := summable_abs_extWeight w'
  have hxx' : Summable fun n : ℕ ↦ |(extWeight w - extWeight w') n| :=
    summable_abs_extWeight_sub w w'
  have hdiff : shiftSum (extWeight w) (extWeight w) 1 - shiftSum (extWeight w') (extWeight w') 1 =
      shiftSum (extWeight w - extWeight w') (extWeight w) 1 +
        shiftSum (extWeight w') (extWeight w - extWeight w') 1 := by
    rw [shiftSum_sub_left hx hx' hx, shiftSum_sub_right hx' hx hx']; ring
  have hb1 := abs_shiftSum_le hxx' hx 1
  have hb2 := abs_shiftSum_le hx' hxx' 1
  have hsub_norm : (∑' m : ℕ, |(extWeight w - extWeight w') m|) = ‖w - w'‖ :=
    tsum_abs_extWeight_sub w w'
  rw [hsub_norm] at hb1 hb2
  have hx_le := tsum_abs_extWeight_le_of_mem hw
  have hx'_le := tsum_abs_extWeight_le_of_mem hw'
  have hnorm_nn : 0 ≤ ‖w - w'‖ := norm_nonneg _
  have hbound : |shiftSum (extWeight w) (extWeight w) 1 -
      shiftSum (extWeight w') (extWeight w') 1| ≤ (41 / 800 : ℝ) * ‖w - w'‖ :=
    hdiff ▸ (abs_add_le _ _).trans (by nlinarith)
  have h4pos : 0 < 4 * waveAmplitude := by linarith [waveAmplitude_pos]
  have hratio_sub : modeShiftRatio w - modeShiftRatio w' =
      (shiftSum (extWeight w) (extWeight w) 1 -
        shiftSum (extWeight w') (extWeight w') 1) / (4 * waveAmplitude) := by
    simp only [modeShiftRatio_def]; ring
  rw [hratio_sub, abs_div, abs_of_pos h4pos, div_le_iff₀ h4pos,
    show 4 * waveAmplitude = (1 / 5 : ℝ) by norm_num [waveAmplitude_def]]
  linarith

/-- Dyadic weight scaling identities relating `convSum` and shifted series of
`fun k ↦ (1 / 2) ^ k * x k` to `(1 / 2) ^ n * convSum x x n` and `(1 / 2) ^ n * shiftSum x x n`. -/
lemma quadCoeff_scaling (x : ℕ → ℝ) (n : ℕ) :
    let a : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * x k
    convSum a a n = (1 / 2 : ℝ) ^ n * convSum x x n ∧
      (∑' m : ℕ, a (m + 1) * a (m + 1 + n)) = (1 / 2 : ℝ) ^ n * shiftSum x x n := by
  intro a
  refine ⟨?_, ?_⟩
  · simp only [convSum, a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (n - j) = (1 / 2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [show (1 / 2 : ℝ) ^ j * x j * ((1 / 2 : ℝ) ^ (n - j) * x (n - j)) =
      ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (n - j)) * (x j * x (n - j)) by ring, hpow]
  · simp only [shiftSum, a, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have h4 : (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    have hpow1 : (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1 + n) =
        (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) ^ (m + 1) := by
      rw [pow_add (1 / 2 : ℝ) (m + 1) n]
      calc (1 / 2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n)
        _ = (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1)) := by ring
        _ = (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) ^ (m + 1) := by rw [h4]
    calc (1 / 2 : ℝ) ^ (m + 1) * x (m + 1) * ((1 / 2 : ℝ) ^ (m + 1 + n) * x (m + 1 + n))
      _ = ((1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1 + n)) * (x (m + 1) * x (m + 1 + n)) := by
          ring
      _ = (1 / 2 : ℝ) ^ n * ((1 / 4 : ℝ) ^ (m + 1) * (x (m + 1) * x (m + 1 + n))) := by
          rw [hpow1]; ring

/-- Absolute summability of `(1 / 2) ^ n * x n` from absolute summability of `x`. -/
lemma summable_half_pow_mul {x : ℕ → ℝ} (hx : Summable fun n ↦ |x n|) :
    Summable fun n : ℕ ↦ |(1 / 2 : ℝ) ^ n * x n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hx
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

/-! ### Smoothness, termwise differentiation, and trigonometric products -/

private lemma summable_pow_mul_decay {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) (k : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * |c n| := by
  have hgeom : Summable fun n : ℕ ↦ M * ((n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one k (r := (1 / 2 : ℝ)) (by norm_num)).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  exact (mul_le_mul_of_nonneg_left (hc n) (by positivity)).trans_eq (by ring)

private lemma trig_term_iteratedDeriv (c : ℕ → ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (k n : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ c n * g ((n : ℝ) * y)) x =
      c n * ((n : ℝ) ^ k * iteratedDeriv k g ((n : ℝ) * x)) := by
  rw [iteratedDeriv_const_mul_field]
  congr 1
  exact congrFun (iteratedDeriv_comp_const_mul (n := k) (hg.of_le (WithTop.coe_le_coe.mpr le_top))
    (n : ℝ)) x

private lemma norm_trig_term_iteratedFDeriv_le {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgb : ∀ k z, |iteratedDeriv k g z| ≤ 1) (k n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ ↦ c n * g ((n : ℝ) * y)) x‖ ≤
      M * ((n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, trig_term_iteratedDeriv c hg, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k)]
  exact (mul_le_mul (hc n) (mul_le_mul_of_nonneg_left (hgb k _) (by positivity)) (by positivity)
    ((abs_nonneg (c n)).trans (hc n))).trans_eq (by ring)

/-- Smoothness ($C^\infty$) of a harmonic series `∑' n, c n * g (n * x)` with geometrically
decaying coefficients `|c n| ≤ M * (1 / 2) ^ n` and uniformly bounded derivatives of `g`. -/
lemma contDiff_trig_series {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgb : ∀ k z, |iteratedDeriv k g z| ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ ∑' n : ℕ, c n * g ((n : ℝ) * x) :=
  contDiff_tsum (v := fun (k n : ℕ) ↦ M * ((n : ℝ) ^ k * (1 / 2 : ℝ) ^ n))
    (fun _ ↦ contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id)))
    (fun k _ ↦
      (summable_pow_mul_geometric_of_norm_lt_one k (r := (1 / 2 : ℝ)) (by norm_num)).mul_left M)
    (fun k n x _ ↦ norm_trig_term_iteratedFDeriv_le hc hg hgb k n x)

/-- Termwise `k`-th derivative formula for a harmonic series `∑' n, c n * g (n * y)` with
geometrically decaying coefficients `|c n| ≤ M * (1 / 2) ^ n` and uniformly bounded derivatives
of `g`. -/
lemma iteratedDeriv_trig_series {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgb : ∀ k z, |iteratedDeriv k g z| ≤ 1) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ ∑' n : ℕ, c n * g ((n : ℝ) * y)) x =
      ∑' n : ℕ, c n * ((n : ℝ) ^ k * iteratedDeriv k g ((n : ℝ) * x)) := by
  have hv : ∀ m : ℕ, (m : ℕ∞) ≤ (⊤ : ℕ∞) →
      Summable fun n : ℕ ↦ M * ((n : ℝ) ^ m * (1 / 2 : ℝ) ^ n) := fun m _ ↦
    (summable_pow_mul_geometric_of_norm_lt_one m (r := (1 / 2 : ℝ)) (by norm_num)).mul_left M
  have hf_diff : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun y : ℝ ↦ c n * g ((n : ℝ) * y) := fun _ ↦
    contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hF := iteratedFDeriv_tsum_apply hf_diff hv
    (fun m n y _ ↦ norm_trig_term_iteratedFDeriv_le hc hg hgb m n y) (le_top : (k : ℕ∞) ≤ ⊤) x
  have hsum := Summable.of_norm_bounded (hv k le_top) fun n ↦
    norm_trig_term_iteratedFDeriv_le hc hg hgb k n x
  rw [iteratedDeriv_eq_iteratedFDeriv, hF, ContinuousMultilinearMap.tsum_eval hsum]
  exact tsum_congr fun n ↦ by
    rw [← iteratedDeriv_eq_iteratedFDeriv]; exact trig_term_iteratedDeriv c hg k n x

/-- Summability of `fun n ↦ c n * n ^ k * cos (n * x)` under geometric decay
`|c n| ≤ M * (1 / 2) ^ n`. -/
lemma summable_trig_mul_cos {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) (k : ℕ) (x : ℝ) :
    Summable fun n : ℕ ↦ c n * (n : ℝ) ^ k * Real.cos ((n : ℝ) * x) := by
  refine Summable.of_norm_bounded (summable_pow_mul_decay hc k) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (by ring)

private def diagDiffEquiv : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | .inl m => (m, m)
    | .inr (.inl (m, n)) => (m + (n + 1), m)
    | .inr (.inr (m, n)) => (m, m + (n + 1))
  invFun p :=
    if p.1 = p.2 then .inl p.1
    else if p.2 < p.1 then .inr (.inl (p.2, p.1 - p.2 - 1))
    else .inr (.inr (p.1, p.2 - p.1 - 1))
  left_inv
    | .inl m => by simp only [↓reduceIte]
    | .inr (.inl (m, n)) => by
      simp only [show m + (n + 1) ≠ m by omega, show m < m + (n + 1) by omega,
        show m + (n + 1) - m - 1 = n by omega, ↓reduceIte]
    | .inr (.inr (m, n)) => by
      simp only [show m ≠ m + (n + 1) by omega, show ¬ m + (n + 1) < m by omega,
        show m + (n + 1) - m - 1 = n by omega, ↓reduceIte]
  right_inv p := by
    rcases p with ⟨j, k⟩
    by_cases h1 : j = k
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : k < j
      · simp only [h1, h2, ↓reduceIte, show k + (j - k - 1 + 1) = j by omega]
      · simp only [h1, h2, ↓reduceIte, show j + (k - j - 1 + 1) = k by omega]

private lemma tsum_diagDiffEquiv {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) =
      (∑' m : ℕ, f (m, m)) +
        ((∑' p : ℕ × ℕ, f (p.1 + (p.2 + 1), p.1)) +
          ∑' p : ℕ × ℕ, f (p.1, p.1 + (p.2 + 1))) := by
  let g : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ := f ∘ diagDiffEquiv
  have hg : Summable g := diagDiffEquiv.summable_iff.mpr hf
  have htail : Summable (g ∘ Sum.inr) := hg.comp_injective Sum.inr_injective
  have h2 := (htail.comp_injective Sum.inl_injective).tsum_sum
    (htail.comp_injective Sum.inr_injective)
  rw [← diagDiffEquiv.tsum_eq f]
  change (∑' s : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ), g s) = _
  rw [(hg.comp_injective Sum.inl_injective).tsum_sum htail]
  exact congrArg₂ (· + ·) rfl h2

/-- Summability over `ℕ × ℕ` of `(a p.1 * a p.2) * φ p` for absolutely summable `a` and bounded
`φ` (`|φ p| ≤ 1`). -/
lemma summable_prod_mul {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (φ : ℕ × ℕ → ℝ)
    (hφ : ∀ p, |φ p| ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ (a p.1 * a p.2) * φ p := by
  refine Summable.of_norm_bounded
    (ha.mul_of_nonneg ha (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hφ p)

/-- Antidiagonal rearrangement of `∑' p : ℕ × ℕ, (1 / 2) * (a p.1 * a p.2) * cos ((p.1 + p.2) * x)`
into a single cosine series with `convSum a a` coefficients. -/
lemma tsum_prod_cos_add {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (x : ℝ) :
    (∑' p : ℕ × ℕ, (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * x)) =
      ∑' n : ℕ, ((1 / 2 : ℝ) * convSum a a n) * Real.cos ((n : ℝ) * x) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * x)
  have hprod : Summable F :=
    ((summable_prod_mul ha (fun p ↦ Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * x))
      (fun _ ↦ Real.abs_cos_le_one _)).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsig : Summable fun s : Σ n : ℕ, Finset.antidiagonal n ↦ F (e s) :=
    e.summable_iff.mpr hprod
  change (∑' p : ℕ × ℕ, F p) = _
  rw [← e.tsum_eq F, hsig.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  have he_coe : (∑ b : Finset.antidiagonal n, F (e ⟨n, b⟩)) =
      ∑ b : Finset.antidiagonal n, F ↑b := rfl
  rw [he_coe, Finset.sum_coe_sort (Finset.antidiagonal n)]
  have hcongr : ∀ kl ∈ Finset.antidiagonal n,
      F kl = ((1 / 2 : ℝ) * (a kl.1 * a kl.2)) * Real.cos ((n : ℝ) * x) := by
    intro kl hkl
    simp only [F]
    rw [show (kl.1 : ℝ) + (kl.2 : ℝ) = (n : ℝ) by exact_mod_cast Finset.mem_antidiagonal.mp hkl]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ a j * a k)]
  rfl

/-- Diagonal-and-off-diagonal rearrangement of
`∑' p : ℕ × ℕ, (1 / 2) * (a p.1 * a p.2) * cos ((p.1 - p.2) * x)` when `a 0 = 0`. -/
lemma tsum_prod_cos_sub {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (ha0 : a 0 = 0) (x : ℝ) :
    (∑' p : ℕ × ℕ, (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x)) =
      (1 / 2 : ℝ) * (∑' m : ℕ, a m ^ 2) +
        ∑' n : ℕ, (∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) *
          Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
  have hprod : Summable fun p : ℕ × ℕ ↦
      (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x) :=
    ((summable_prod_mul ha (fun p ↦ Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x))
      (fun _ ↦ Real.abs_cos_le_one _)).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  rw [tsum_diagDiffEquiv hprod]
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.1 + (p.2 + 1))) := by
    intro p q hpq; simp only [Prod.mk.injEq] at hpq; ext <;> omega
  have hpair_prod : Summable fun p : ℕ × ℕ ↦ a p.1 * a (p.1 + (p.2 + 1)) :=
    (((ha.mul_of_nonneg ha (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).comp_injective
      hinj).congr fun _ ↦ (abs_mul _ _).symm).of_abs
  have hps : Summable fun p : ℕ × ℕ ↦
      (1 / 2 : ℝ) * (a p.1 * a (p.1 + (p.2 + 1))) * Real.cos (((p.2 + 1 : ℕ) : ℝ) * x) := by
    refine (((summable_prod_mul ha (fun p ↦ Real.cos (((p.2 : ℝ) - (p.1 : ℝ)) * x))
      (fun _ ↦ Real.abs_cos_le_one _)).mul_left (1 / 2 : ℝ)).comp_injective hinj).congr fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [show ((p.1 + (p.2 + 1) : ℕ) : ℝ) - (p.1 : ℝ) = ((p.2 + 1 : ℕ) : ℝ) by push_cast; ring]
    ring
  have hpair_eq : (∑' p : ℕ × ℕ, (1 / 2 : ℝ) * (a p.1 * a (p.1 + (p.2 + 1))) *
        Real.cos (((p.2 + 1 : ℕ) : ℝ) * x)) =
      ∑' n : ℕ, ((1 / 2 : ℝ) * ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    rw [hps.tsum_prod, ← hps.tsum_comm]
    refine tsum_congr fun n ↦ ?_
    dsimp only
    have hcol : Summable fun m : ℕ ↦ a m * a (m + (n + 1)) :=
      hpair_prod.comp_injective
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun m : ℕ ↦ (m, n))
    rw [tsum_mul_right, tsum_mul_left, hcol.tsum_eq_zero_add,
      show a 0 * a (0 + (n + 1)) = 0 by simp only [ha0, zero_mul], zero_add]
  have hdiag_eq : (∑' m : ℕ, (1 / 2 : ℝ) * (a m * a m) * Real.cos (((m : ℝ) - (m : ℝ)) * x)) =
      (1 / 2 : ℝ) * ∑' m : ℕ, a m ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [sub_self, zero_mul, Real.cos_zero]; ring
  have hsum_hi : (∑' p : ℕ × ℕ, (1 / 2 : ℝ) * (a (p.1 + (p.2 + 1)) * a p.1) *
        Real.cos ((((p.1 + (p.2 + 1) : ℕ) : ℝ) - (p.1 : ℝ)) * x)) =
      ∑' n : ℕ, ((1 / 2 : ℝ) * ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    rw [← hpair_eq]; refine tsum_congr fun p ↦ ?_
    rw [show (((p.1 + (p.2 + 1) : ℕ) : ℝ) - (p.1 : ℝ)) * x = ((p.2 + 1 : ℕ) : ℝ) * x by
      push_cast; ring]; ring
  have hsum_lo : (∑' p : ℕ × ℕ, (1 / 2 : ℝ) * (a p.1 * a (p.1 + (p.2 + 1))) *
        Real.cos (((p.1 : ℝ) - ((p.1 + (p.2 + 1) : ℕ) : ℝ)) * x)) =
      ∑' n : ℕ, ((1 / 2 : ℝ) * ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    rw [← hpair_eq]; refine tsum_congr fun p ↦ ?_
    rw [show ((p.1 : ℝ) - ((p.1 + (p.2 + 1) : ℕ) : ℝ)) * x = -(((p.2 + 1 : ℕ) : ℝ) * x) by
      push_cast; ring, Real.cos_neg]
  have hrow_sum : Summable fun n : ℕ ↦
      ((1 / 2 : ℝ) * ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
    hps.prod_symm.prod.congr fun n ↦ by
      have hcol : Summable fun m : ℕ ↦ a m * a (m + (n + 1)) :=
        hpair_prod.comp_injective
          (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun m : ℕ ↦ (m, n))
      have hsw : (∑' c : ℕ, (1 / 2 : ℝ) *
            (a (n, c).swap.1 * a ((n, c).swap.1 + ((n, c).swap.2 + 1))) *
            Real.cos ((((n, c).swap.2 + 1 : ℕ) : ℝ) * x)) =
          ∑' m : ℕ, ((1 / 2 : ℝ) * (a m * a (m + (n + 1)))) * Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
        tsum_congr fun _ ↦ rfl
      rw [hsw, tsum_mul_right, tsum_mul_left, hcol.tsum_eq_zero_add,
        show a 0 * a (0 + (n + 1)) = 0 by simp only [ha0, zero_mul], zero_add]
  rw [hdiag_eq, hsum_hi, hsum_lo, ← hrow_sum.tsum_add hrow_sum]
  congr 1; exact tsum_congr fun _ ↦ by ring

private lemma summable_shiftPair_abs {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) :
    Summable fun p : ℕ × ℕ ↦ |a (p.1 + 1) * a (p.1 + 1 + (p.2 + 1))| := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.1 + 1 + (p.2 + 1))) := by
    intro p q hpq; simp only [Prod.mk.injEq] at hpq; ext <;> omega
  exact ((ha.mul_of_nonneg ha (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).comp_injective
    hinj).congr fun _ ↦ (abs_mul _ _).symm

/-- Summability of `fun n ↦ (c * convSum a a n) * cos (n * x)` for absolutely summable `a`. -/
lemma summable_conv_cos {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (c : ℝ) (x : ℝ) :
    Summable fun n : ℕ ↦ (c * convSum a a n) * Real.cos ((n : ℝ) * x) := by
  refine Summable.of_norm_bounded ((summable_abs_convSum ha ha).mul_left |c|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_cos_le_one _)

/-- Summability of the cosine series weighted by shifted correlations
`∑' m, a (m + 1) * a (m + 1 + (n + 1))` for absolutely summable `a`. -/
lemma summable_shift_cos {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (c : ℝ) (x : ℝ) :
    Summable fun n : ℕ ↦
      (c * ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
  have hsh := summable_shiftPair_abs ha
  refine Summable.of_norm_bounded (hsh.prod_symm.prod.mul_left |c|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hrow : Summable fun m : ℕ ↦ ‖a (m + 1) * a (m + 1 + (n + 1))‖ :=
    (hsh.comp_injective
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun m : ℕ ↦ (m, n))).congr
      fun m ↦ (Real.norm_eq_abs (a (m + 1) * a (m + 1 + (n + 1)))).symm
  have hts0 : |∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))| ≤
      ∑' m : ℕ, |a (m + 1) * a (m + 1 + (n + 1))| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hrow
  have hts : |∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))| ≤
      ∑' m : ℕ, |a ((n, m).swap.1 + 1) * a ((n, m).swap.1 + 1 + ((n, m).swap.2 + 1))| :=
    hts0.trans_eq (tsum_congr fun _ ↦ rfl)
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (mul_le_mul_of_nonneg_left hts (abs_nonneg _))

/-! ### Kawahara contraction mapping on `waveBall` -/

private def quadNum (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * convSum x y n + shiftSum x y n

private lemma quadNum_diff_eq {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) (n : ℕ) :
    quadNum x x n - quadNum y y n = quadNum (x - y) x n + quadNum y (x - y) n := by
  have hc : convSum x x n - convSum y y n = convSum (x - y) x n + convSum y (x - y) n := by
    rw [convSum_sub_left, convSum_sub_right]; ring
  have hs : shiftSum x x n - shiftSum y y n = shiftSum (x - y) x n + shiftSum y (x - y) n := by
    rw [shiftSum_sub_left hx hy hx, shiftSum_sub_right hy hx hy]; ring
  simp only [quadNum]; linarith

private lemma summable_abs_quadNum {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) : Summable fun n : ℕ ↦ |quadNum x y n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦ ?_)
    (((summable_abs_convSum hx hy).mul_left (1 / 2 : ℝ)).add (summable_abs_shiftSum hx hy))
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])

private lemma tsum_abs_quadNum_le {x y : ℕ → ℝ} (hx : Summable fun n ↦ |x n|)
    (hy : Summable fun n ↦ |y n|) :
    ∑' n : ℕ, |quadNum x y n| ≤ (3 / 4 : ℝ) * ((∑' n : ℕ, |x n|) * ∑' n : ℕ, |y n|) := by
  have hc := summable_abs_convSum hx hy
  have hs := summable_abs_shiftSum hx hy
  have hterm : ∀ n : ℕ, |quadNum x y n| ≤ (1 / 2 : ℝ) * |convSum x y n| + |shiftSum x y n| :=
    fun _ ↦ (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have hle := (summable_abs_quadNum hx hy).tsum_le_tsum hterm ((hc.mul_left _).add hs)
  rw [(hc.mul_left _).tsum_add hs, tsum_mul_left] at hle
  linarith [tsum_abs_convSum_le hx hy, tsum_abs_shiftSum_le hx hy]

private def kawaharaC0 (w : SeqSpace) : ℝ := 2 - modeShiftRatio w

private lemma kawaharaC0_bounds {w : SeqSpace} (hw : w ∈ waveBall) :
    19 / 10 < kawaharaC0 w ∧ kawaharaC0 w < 21 / 10 := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp (abs_modeShiftRatio_lt hw)
  exact ⟨by unfold kawaharaC0; linarith, by unfold kawaharaC0; linarith⟩

private lemma kawaharaC0_sub_le {w w' : SeqSpace} (hw : w ∈ waveBall) (hw' : w' ∈ waveBall) :
    |kawaharaC0 w - kawaharaC0 w'| ≤ (41 / 160 : ℝ) * ‖w - w'‖ := by
  rw [show kawaharaC0 w - kawaharaC0 w' = -(modeShiftRatio w - modeShiftRatio w') by
    simp only [kawaharaC0]; ring, abs_neg]
  exact abs_modeShiftRatio_sub_le hw hw'

private lemma kawaharaDenom_gt {w : SeqSpace} (hw : w ∈ waveBall) {n : ℕ} (hn : 2 ≤ n) :
    17 < (n : ℝ) ^ 4 + (n : ℝ) ^ 2 - kawaharaC0 w := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpow4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]; nlinarith
  linarith [(kawaharaC0_bounds hw).2]

private def kawaharaStep (w : ↥waveBall) (i : TailIdx) : ℝ :=
  quadNum (extWeight w.1) (extWeight w.1) i.1 /
    (2 * ((i.1 : ℝ) ^ 4 + (i.1 : ℝ) ^ 2 - kawaharaC0 w.1))

private lemma abs_kawaharaStep_le (w : ↥waveBall) (i : TailIdx) :
    |kawaharaStep w i| ≤ (1 / 34 : ℝ) * |quadNum (extWeight w.1) (extWeight w.1) i.1| := by
  have hd : 34 < 2 * ((i.1 : ℝ) ^ 4 + (i.1 : ℝ) ^ 2 - kawaharaC0 w.1) := by
    linarith [kawaharaDenom_gt w.2 i.2]
  have hd_pos : 0 < 2 * ((i.1 : ℝ) ^ 4 + (i.1 : ℝ) ^ 2 - kawaharaC0 w.1) := by linarith
  rw [kawaharaStep, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  nlinarith [abs_nonneg (quadNum (extWeight w.1) (extWeight w.1) i.1), hd]

private lemma kawaharaStep_summable (w : ↥waveBall) :
    Summable fun i : TailIdx ↦ |kawaharaStep w i| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_kawaharaStep_le w)
    (((summable_abs_quadNum (summable_abs_extWeight w.1)
      (summable_abs_extWeight w.1)).comp_injective Subtype.coe_injective).mul_left (1 / 34 : ℝ))

private def kawaharaMap (w : ↥waveBall) : ↥waveBall :=
  ⟨mkSeqSpace (kawaharaStep w) (kawaharaStep_summable w), by
    rw [mem_waveBall_iff]
    refine norm_mkSeqSpace_le _ ?_
    have hx := summable_abs_extWeight w.1
    have hq_nat := summable_abs_quadNum hx hx
    have hq_sub : Summable fun i : TailIdx ↦ |quadNum (extWeight w.1) (extWeight w.1) i.1| :=
      hq_nat.comp_injective Subtype.coe_injective
    have hsum1 : ∑' i : TailIdx, |kawaharaStep w i| ≤
        (1 / 34 : ℝ) * ∑' i : TailIdx, |quadNum (extWeight w.1) (extWeight w.1) i.1| := by
      rw [← tsum_mul_left]
      exact (kawaharaStep_summable w).tsum_le_tsum (abs_kawaharaStep_le w) (hq_sub.mul_left _)
    have hsum2 := hq_sub.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hq_nat
    have hx_le := tsum_abs_extWeight_le_of_mem w.2
    have hx_nn : 0 ≤ ∑' n : ℕ, |extWeight w.1 n| := tsum_nonneg fun _ ↦ abs_nonneg _
    have hsum3 : ∑' n : ℕ, |quadNum (extWeight w.1) (extWeight w.1) n| ≤
        (3 / 4 : ℝ) * (41 / 400 : ℝ) ^ 2 := (tsum_abs_quadNum_le hx hx).trans (by nlinarith)
    exact (hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans hsum3) (by norm_num))).trans
      (by norm_num [waveBallRadius_def, waveAmplitude_def])⟩

private lemma kawaharaMap_contracting : ContractingWith (1 / 2 : ℝ≥0) kawaharaMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' ↦ ?_⟩
  simp only [Subtype.dist_eq, dist_eq_norm, kawaharaMap]
  have hx := summable_abs_extWeight w.1
  have hx' := summable_abs_extWeight w'.1
  have hxx' : Summable fun n : ℕ ↦ |(extWeight w.1 - extWeight w'.1) n| :=
    summable_abs_extWeight_sub w.1 w'.1
  have hx_le := tsum_abs_extWeight_le_of_mem w.2
  have hx'_le := tsum_abs_extWeight_le_of_mem w'.2
  have hdiff_sum : Summable fun n : ℕ ↦
      |quadNum (extWeight w.1) (extWeight w.1) n -
        quadNum (extWeight w'.1) (extWeight w'.1) n| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun n ↦ by rw [quadNum_diff_eq hx hx' n]; exact abs_add_le _ _)
      ((summable_abs_quadNum hxx' hx).add (summable_abs_quadNum hx' hxx'))
  have hdiff_tsum : ∑' n : ℕ, |quadNum (extWeight w.1) (extWeight w.1) n -
      quadNum (extWeight w'.1) (extWeight w'.1) n| ≤
      (41 / 200 : ℝ) * (3 / 4 : ℝ) * ‖w.1 - w'.1‖ := by
    have hq1 := tsum_abs_quadNum_le hxx' hx
    have hq2 := tsum_abs_quadNum_le hx' hxx'
    have hsub_norm : (∑' n : ℕ, |(extWeight w.1 - extWeight w'.1) n|) = ‖w.1 - w'.1‖ :=
      tsum_abs_extWeight_sub w.1 w'.1
    rw [hsub_norm] at hq1 hq2
    have hsub1 := summable_abs_quadNum hxx' hx
    have hsub2 := summable_abs_quadNum hx' hxx'
    have hsplit := hdiff_sum.tsum_le_tsum
      (fun n ↦ by rw [quadNum_diff_eq hx hx' n]; exact abs_add_le _ _) (hsub1.add hsub2)
    rw [hsub1.tsum_add hsub2] at hsplit
    nlinarith [norm_nonneg (w.1 - w'.1)]
  have hq'_nat := summable_abs_quadNum hx' hx'
  have hq'_tsum : ∑' n : ℕ, |quadNum (extWeight w'.1) (extWeight w'.1) n| ≤ 1 / 100 := by
    have h0 : 0 ≤ ∑' n : ℕ, |extWeight w'.1 n| := tsum_nonneg fun _ ↦ abs_nonneg _
    exact (tsum_abs_quadNum_le hx' hx').trans
      (by nlinarith [show (3 / 4 : ℝ) * (41 / 400 : ℝ) ^ 2 ≤ 1 / 100 by norm_num])
  have hterm : ∀ i : TailIdx,
      |kawaharaStep w i - kawaharaStep w' i| ≤
        (1 / 34 : ℝ) * |quadNum (extWeight w.1) (extWeight w.1) i.1 -
            quadNum (extWeight w'.1) (extWeight w'.1) i.1| +
          ((41 / 160 : ℝ) / 578 * ‖w.1 - w'.1‖) *
            |quadNum (extWeight w'.1) (extWeight w'.1) i.1| := by
    intro i
    set D : ℝ := (i.1 : ℝ) ^ 4 + (i.1 : ℝ) ^ 2 - kawaharaC0 w.1
    set D' : ℝ := (i.1 : ℝ) ^ 4 + (i.1 : ℝ) ^ 2 - kawaharaC0 w'.1
    have hD : 17 < D := kawaharaDenom_gt w.2 i.2
    have hD' : 17 < D' := kawaharaDenom_gt w'.2 i.2
    have hsub_eq : kawaharaStep w i - kawaharaStep w' i =
        (quadNum (extWeight w.1) (extWeight w.1) i.1 -
            quadNum (extWeight w'.1) (extWeight w'.1) i.1) / (2 * D) +
          quadNum (extWeight w'.1) (extWeight w'.1) i.1 *
            (kawaharaC0 w.1 - kawaharaC0 w'.1) / (2 * D * D') := by
      change quadNum (extWeight w.1) (extWeight w.1) i.1 / (2 * D) -
          quadNum (extWeight w'.1) (extWeight w'.1) i.1 / (2 * D') = _
      have hD0 : D ≠ 0 := by linarith
      have hD'0 : D' ≠ 0 := by linarith
      have hDD' : D' = D + (kawaharaC0 w.1 - kawaharaC0 w'.1) := by simp only [D, D']; ring
      field_simp; rw [hDD']; ring
    rw [hsub_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have h2D_pos : 0 < 2 * D := by linarith
      rw [abs_div, abs_of_pos h2D_pos, div_le_iff₀ h2D_pos]
      nlinarith [abs_nonneg (quadNum (extWeight w.1) (extWeight w.1) i.1 -
        quadNum (extWeight w'.1) (extWeight w'.1) i.1), hD]
    · have hDD' : 578 ≤ 2 * D * D' := by nlinarith
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * D * D')]
      have hc0 := kawaharaC0_sub_le w.2 w'.2
      exact (by gcongr : _ ≤ |quadNum (extWeight w'.1) (extWeight w'.1) i.1| *
        ((41 / 160 : ℝ) * ‖w.1 - w'.1‖) / 578).trans_eq (by ring)
  have hmain := norm_mkSeqSpace_sub_le (kawaharaStep_summable w) (kawaharaStep_summable w')
    hdiff_sum hq'_nat (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (by norm_num) (by positivity) hterm
  have h1 := mul_le_mul_of_nonneg_left hdiff_tsum (by norm_num : (0 : ℝ) ≤ 1 / 34)
  have h2 := mul_le_mul_of_nonneg_left hq'_tsum
    (by positivity : 0 ≤ (41 / 160 : ℝ) / 578 * ‖w.1 - w'.1‖)
  refine hmain.trans ((add_le_add h1 h2).trans ?_)
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  nlinarith [norm_nonneg (w.1 - w'.1)]

/-! ### Cosine-series square, Fourier mode orthogonality, and Kawahara witness -/

private lemma summable_mul_cos {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (x : ℝ) :
    Summable fun n : ℕ ↦ a n * Real.cos ((n : ℝ) * x) :=
  Summable.of_norm_bounded ha fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma sq_tsum_cos_eq {a : ℕ → ℝ} (ha : Summable fun n ↦ |a n|) (ha0 : a 0 = 0)
    (x : ℝ) :
    (∑' n : ℕ, a n * Real.cos ((n : ℝ) * x)) ^ 2 =
      (1 / 2 : ℝ) * (∑' m : ℕ, a m ^ 2) +
        ∑' n : ℕ, ((1 / 2 : ℝ) * convSum a a (n + 1) +
            ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) *
          Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
  have hs : Summable fun n : ℕ ↦ ‖a n * Real.cos ((n : ℝ) * x)‖ :=
    (summable_mul_cos ha x).norm
  rw [sq, tsum_mul_tsum_of_summable_norm hs hs]
  have hcos_id : ∀ p : ℕ × ℕ,
      (a p.1 * Real.cos ((p.1 : ℝ) * x)) * (a p.2 * Real.cos ((p.2 : ℝ) * x)) =
        (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * x) +
          (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x) := by
    intro p
    rw [show ((p.1 : ℝ) + (p.2 : ℝ)) * x = (p.1 : ℝ) * x + (p.2 : ℝ) * x by ring,
      show ((p.1 : ℝ) - (p.2 : ℝ)) * x = (p.1 : ℝ) * x - (p.2 : ℝ) * x by ring,
      Real.cos_add, Real.cos_sub]
    ring
  have h1 : Summable fun p : ℕ × ℕ ↦
      (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * x) :=
    ((summable_prod_mul ha (fun p ↦ Real.cos (((p.1 : ℝ) + (p.2 : ℝ)) * x))
      (fun _ ↦ Real.abs_cos_le_one _)).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  have h2 : Summable fun p : ℕ × ℕ ↦
      (1 / 2 : ℝ) * (a p.1 * a p.2) * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x) :=
    ((summable_prod_mul ha (fun p ↦ Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x))
      (fun _ ↦ Real.abs_cos_le_one _)).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  rw [tsum_congr hcos_id, h1.tsum_add h2, tsum_prod_cos_add ha x, tsum_prod_cos_sub ha ha0 x]
  have hs_conv := summable_conv_cos ha (1 / 2 : ℝ) x
  have hs_conv_tail : Summable fun n : ℕ ↦
      ((1 / 2 : ℝ) * convSum a a (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
    (summable_nat_add_iff 1).mpr hs_conv
  have hs_shift_tail : Summable fun n : ℕ ↦
      (∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) * Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
    (summable_shift_cos ha 1 x).congr fun _ ↦ by rw [one_mul]
  rw [hs_conv.tsum_eq_zero_add,
    show ((1 / 2 : ℝ) * convSum a a 0) * Real.cos (((0 : ℕ) : ℝ) * x) = 0 by simp [ha0], zero_add,
    ← add_assoc, add_comm (∑' n : ℕ, ((1 / 2 : ℝ) * convSum a a (n + 1)) * _), add_assoc,
    ← hs_conv_tail.tsum_add hs_shift_tail]
  congr 1; exact tsum_congr fun _ ↦ by ring

private lemma nat_sq_le_two_mul_pow (n : ℕ) : n ^ 2 ≤ 2 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases le_or_gt k 3 with hk | hk
    · interval_cases k <;> decide
    · have hk2 : 2 * k + 1 ≤ 2 * 2 ^ k := by
        clear ih
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m _ ihm =>
          have := Nat.one_le_pow m 2 (by decide); rw [pow_succ']; omega
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ 2 * 2 ^ k + 2 * 2 ^ k := add_le_add ih hk2
        _ = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma integral_cos_nat_mul_two_pi {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hk0, mul_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.sin)
      (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)]
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 k
  rw [hsin, Real.sin_zero, sub_zero, smul_zero]

private lemma integral_cos_mul_cos_two_pi (n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * Real.cos x =
      if n = 1 then Real.pi else 0 := by
  rcases n with _ | _ | m
  · rw [ite_eq_right_iff.mpr nofun]
    have h0 : (fun x : ℝ ↦ Real.cos (((0 : ℕ) : ℝ) * x) * Real.cos x) =
        fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) := by ext x; simp
    rw [h0]; exact integral_cos_nat_mul_two_pi one_ne_zero
  · split_ifs with h
    · have hprod : ∀ x : ℝ, Real.cos (((1 : ℕ) : ℝ) * x) * Real.cos x =
          (1 / 2 : ℝ) * Real.cos (((2 : ℕ) : ℝ) * x) + (1 / 2 : ℝ) := fun x ↦ by
        rw [Nat.cast_one, one_mul, show ((2 : ℕ) : ℝ) * x = x + x by push_cast; ring,
          Real.cos_add]
        linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq x
      simp_rw [hprod]
      have hi1 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Real.cos (((2 : ℕ) : ℝ) * x))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_cos_nat_mul_two_pi (by omega),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    · omega
  · split_ifs with h
    · omega
    · have hprod : ∀ x : ℝ,
          Real.cos (((m + 2 : ℕ) : ℝ) * x) * Real.cos x =
            (1 / 2 : ℝ) * Real.cos (((m + 3 : ℕ) : ℝ) * x) +
              (1 / 2 : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := fun x ↦ by
        rw [show ((m + 3 : ℕ) : ℝ) * x = ((m + 2 : ℕ) : ℝ) * x + x by push_cast; ring,
          show ((m + 1 : ℕ) : ℝ) * x = ((m + 2 : ℕ) : ℝ) * x - x by push_cast; ring,
          Real.cos_add, Real.cos_sub]
        ring
      simp_rw [hprod]
      have hi1 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Real.cos (((m + 3 : ℕ) : ℝ) * x))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * x))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_nat_mul_two_pi (by omega),
        integral_cos_nat_mul_two_pi (by omega), mul_zero, add_zero]

private lemma integral_tsum_cos_sq_mode {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
        (-(∑' n : ℕ, c n * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * x))) * Real.cos x =
      -c 1 * Real.pi := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ -(c n * (n : ℝ) ^ 2) * (Real.cos ((n : ℝ) * x) * Real.cos x)
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := fun _ ↦
    (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).mul Real.continuous_cos)).aestronglyMeasurable
  have hF_le : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 (2 * Real.pi) →
      ‖F n x‖ ≤ (n : ℝ) ^ 2 * |c n| := fun n ↦ Eventually.of_forall fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
      (by positivity)).trans_eq (by ring)
  have hF_hasSum : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 (2 * Real.pi) →
      HasSum (fun n ↦ F n x)
        ((-(∑' n : ℕ, c n * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * x))) * Real.cos x) :=
    Eventually.of_forall fun x _ ↦ by
      have hs := ((summable_trig_mul_cos hc 2 x).hasSum.neg).mul_right (Real.cos x)
      rwa [show (fun n ↦ F n x) =
        fun n ↦ -(c n * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * x)) * Real.cos x by ext; simp [F]; ring]
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) (_ : ℝ) ↦ (n : ℝ) ^ 2 * |c n|) hF_meas hF_le
    (Eventually.of_forall fun _ _ ↦ summable_pow_mul_decay hc 2)
    intervalIntegrable_const hF_hasSum
  have hterm : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), F n x) = if n = 1 then -c 1 * Real.pi else 0 := fun n ↦ by
    simp only [F, intervalIntegral.integral_const_mul, integral_cos_mul_cos_two_pi]
    split_ifs with hn <;> [subst hn; skip] <;> ring
  have hsingle : HasSum (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), F n x) (-c 1 * Real.pi) := by
    simpa only [hterm] using hasSum_ite_eq (1 : ℕ) (-c 1 * Real.pi)
  exact hint.unique hsingle

private lemma kawahara_integrated_identity {c a : ℕ → ℝ} {c0 : ℝ} {ϕ : ℝ → ℝ}
    (ha_sum : Summable fun n : ℕ ↦ |a n|) (ha0 : a 0 = 0)
    (hc_succ : ∀ n : ℕ, c (n + 1) = a (n + 1))
    (hc_decay : ∀ n : ℕ, |c n| ≤ 3 * (1 / 2 : ℝ) ^ n)
    (hϕ_split : ∀ t : ℝ, ϕ t = c0 + ∑' n : ℕ, a n * Real.cos ((n : ℝ) * t))
    (hd2_eq : ∀ t : ℝ, iteratedDeriv 2 ϕ t =
      -∑' n : ℕ, c n * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * t))
    (hd4_eq : ∀ t : ℝ, iteratedDeriv 4 ϕ t =
      ∑' n : ℕ, c n * (n : ℝ) ^ 4 * Real.cos ((n : ℝ) * t))
    (hmode : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 - c0) * a n =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * convSum a a n + ∑' m : ℕ, a (m + 1) * a (m + 1 + n)))
    (t : ℝ) :
    (1 / 2 : ℝ) * ϕ t ^ 2 + iteratedDeriv 2 ϕ t - iteratedDeriv 4 ϕ t =
      (1 / 2 : ℝ) * (c0 ^ 2 + (1 / 2 : ℝ) * ∑' m : ℕ, a m ^ 2) := by
  let gamma : ℝ := (1 / 2 : ℝ) * (c0 ^ 2 + (1 / 2 : ℝ) * ∑' m : ℕ, a m ^ 2)
  have hs_u := summable_mul_cos ha_sum t
  have hs_d2 := summable_trig_mul_cos hc_decay 2 t
  have hs_d4 := summable_trig_mul_cos hc_decay 4 t
  let f₁ : ℕ → ℝ := fun n ↦ (c0 * a (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * t)
  let f₂ : ℕ → ℝ := fun n ↦ ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * convSum a a (n + 1) +
      ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1)))) * Real.cos (((n + 1 : ℕ) : ℝ) * t)
  let f₃ : ℕ → ℝ := fun n ↦ (a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * t)
  let f₄ : ℕ → ℝ := fun n ↦ (a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 4) * Real.cos (((n + 1 : ℕ) : ℝ) * t)
  have hs₁ : Summable f₁ := (((summable_nat_add_iff 1).mpr hs_u).mul_left c0).congr fun _ ↦ by ring
  have hs₂ : Summable f₂ :=
    ((((summable_nat_add_iff 1).mpr (summable_conv_cos ha_sum (1 / 2 : ℝ) t)).mul_left
      (1 / 2 : ℝ)).add ((summable_shift_cos ha_sum 1 t).mul_left (1 / 2 : ℝ))).congr fun _ ↦ by
        ring
  have hs₃ : Summable f₃ := ((summable_nat_add_iff 1).mpr hs_d2).congr fun n ↦ by rw [hc_succ n]
  have hs₄ : Summable f₄ := ((summable_nat_add_iff 1).mpr hs_d4).congr fun n ↦ by rw [hc_succ n]
  have hS_zero : (∑' n, f₁ n) + (∑' n, f₂ n) - (∑' n, f₃ n) - (∑' n, f₄ n) = 0 := by
    rw [← hs₁.tsum_add hs₂, ← (hs₁.add hs₂).tsum_sub hs₃, ← ((hs₁.add hs₂).sub hs₃).tsum_sub hs₄]
    have hterm0 : ∀ n : ℕ, f₁ n + f₂ n - f₃ n - f₄ n = 0 := fun n ↦ by
      simp only [f₁, f₂, f₃, f₄]
      have hm := hmode (n + 1) (by omega)
      have hcoeff : c0 * a (n + 1) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * convSum a a (n + 1) +
          ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) -
          a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2 - a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 4 = 0 := by linarith
      calc _ = (c0 * a (n + 1) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * convSum a a (n + 1) +
              ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) -
              a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2 - a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 4) *
            Real.cos (((n + 1 : ℕ) : ℝ) * t) := by ring
        _ = 0 := by rw [hcoeff, zero_mul]
    rw [tsum_congr hterm0, tsum_zero]
  rw [hϕ_split t, hd2_eq t, hd4_eq t, add_sq, sq_tsum_cos_eq ha_sum ha0 t,
    hs_u.tsum_eq_zero_add, hs_d2.tsum_eq_zero_add, hs_d4.tsum_eq_zero_add]
  simp only [ha0, zero_mul, zero_add, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  have hc3 : (∑' n : ℕ, c (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.cos (((n + 1 : ℕ) : ℝ) * t)) =
      ∑' n, f₃ n := tsum_congr fun n ↦ by rw [hc_succ n]
  have hc4 : (∑' n : ℕ, c (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 4 * Real.cos (((n + 1 : ℕ) : ℝ) * t)) =
      ∑' n, f₄ n := tsum_congr fun n ↦ by rw [hc_succ n]
  have hT1 : (1 / 2 : ℝ) * (2 * c0 * ∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)) =
      ∑' n, f₁ n := by rw [← mul_assoc, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hT2 : (1 / 2 : ℝ) * (∑' n : ℕ, ((1 / 2 : ℝ) * convSum a a (n + 1) +
        ∑' m : ℕ, a (m + 1) * a (m + 1 + (n + 1))) * Real.cos (((n + 1 : ℕ) : ℝ) * t)) =
      ∑' n, f₂ n := by rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  rw [hc3, hc4]
  linarith [hT1, hT2, hS_zero]

private lemma kawahara_nonconst_and_d2_ne (w₀ : ↥waveBall) {c a : ℕ → ℝ} {c0 : ℝ} {ϕ : ℝ → ℝ}
    (ha_def : ∀ n : ℕ, a n = (1 / 2 : ℝ) ^ n * extWeight w₀.1 n)
    (hc_decay : ∀ n : ℕ, |c n| ≤ 3 * (1 / 2 : ℝ) ^ n)
    (hc_succ : ∀ n : ℕ, c (n + 1) = a (n + 1))
    (hϕ_split : ∀ t : ℝ, ϕ t = c0 + ∑' n : ℕ, a n * Real.cos ((n : ℝ) * t))
    (hd2_eq : ∀ t : ℝ, iteratedDeriv 2 ϕ t =
      -∑' n : ℕ, c n * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * t)) :
    (∃ t : ℝ, ϕ t ≠ ϕ 0) ∧ iteratedDeriv 2 ϕ 0 ≠ 0 := by
  have ha_sum : Summable fun n : ℕ ↦ |a n| :=
    (summable_half_pow_mul (summable_abs_extWeight w₀.1)).congr fun n ↦ by rw [← ha_def n]
  have ha0 : a 0 = 0 := by rw [ha_def 0, extWeight_zero, mul_zero]
  have ha1 : a 1 = waveAmplitude := by rw [ha_def 1, extWeight_one]; ring
  refine ⟨⟨Real.pi, fun heq ↦ ?_⟩, ?_⟩
  · have hs_u0 := summable_mul_cos ha_sum 0
    have hs_upi := summable_mul_cos ha_sum Real.pi
    have hdiff : ϕ 0 - ϕ Real.pi = 2 * waveAmplitude +
        ∑' m : ℕ, a (m + 2) * (1 - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi)) := by
      rw [hϕ_split 0, hϕ_split Real.pi, add_sub_add_left_eq_sub, ← hs_u0.tsum_sub hs_upi,
        ← (hs_u0.sub hs_upi).sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
      have hts : (∑' m : ℕ, (a (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * 0) -
            a (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi))) =
          ∑' m : ℕ, a (m + 2) * (1 - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi)) :=
        tsum_congr fun _ ↦ by rw [mul_zero, Real.cos_zero, mul_one]; ring
      rw [hts]
      simp only [ha0, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul,
        Real.cos_zero, Real.cos_pi, mul_one, mul_neg, ha1]
      ring
    have htail_bnd := abs_tsum_tail_le w₀
      (f := fun m ↦ a (m + 2) * (1 - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) fun m ↦ by
        have ha_m : |a (m + 2)| ≤ (1 / 4 : ℝ) * |w₀.1 ⟨m + 2, by omega⟩| := by
          rw [ha_def (m + 2), extWeight_add_two, abs_mul, abs_of_nonneg (by positivity)]
          have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 4 := by
            rw [show (1 / 2 : ℝ) ^ (m + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m by ring]
            exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
          exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        have hc_m : |1 - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi)| ≤ 2 := by
          linarith [abs_sub (1 : ℝ) (Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi)),
            show |(1 : ℝ)| = 1 by norm_num, Real.abs_cos_le_one (((m + 2 : ℕ) : ℝ) * Real.pi)]
        rw [abs_mul]
        exact (mul_le_mul ha_m hc_m (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hab := (abs_le.mp htail_bnd).1
    have hpos : 0 < ϕ 0 - ϕ Real.pi := by
      rw [hdiff]
      linarith [show 0 < 2 * waveAmplitude - (1 / 2 : ℝ) * waveBallRadius by
        norm_num [waveAmplitude_def, waveBallRadius_def]]
    linarith [heq]
  · rw [hd2_eq 0, ← (summable_trig_mul_cos hc_decay 2 0).sum_add_tsum_nat_add 2,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.cos_zero, zero_add, Nat.cast_one, one_pow, mul_one, hc_succ]
    have htail_bnd := abs_tsum_tail_le w₀
      (f := fun m ↦ a (m + 2) * ((m + 2 : ℕ) : ℝ) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 2) fun m ↦ by
        have hnsq : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ (m + 2) := by
          exact_mod_cast nat_sq_le_two_mul_pow (m + 2)
        have hpow : (1 / 2 : ℝ) ^ (m + 2) * ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 2 := by
          rw [show (1 / 2 : ℝ) ^ (m + 2) = ((2 : ℝ) ^ (m + 2))⁻¹ by simp, ← div_eq_inv_mul,
            div_le_iff₀ (by positivity)]
          exact hnsq
        rw [ha_def (m + 2), extWeight_add_two, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _),
          abs_of_nonneg (sq_nonneg ((m + 2 : ℕ) : ℝ))]
        calc (1 / 2 : ℝ) ^ (m + 2) * |w₀.1 ⟨m + 2, by omega⟩| * ((m + 2 : ℕ) : ℝ) ^ 2
          _ = ((1 / 2 : ℝ) ^ (m + 2) * ((m + 2 : ℕ) : ℝ) ^ 2) * |w₀.1 ⟨m + 2, by omega⟩| := by
              ring
          _ ≤ 2 * |w₀.1 ⟨m + 2, by omega⟩| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    have hab := (abs_le.mp htail_bnd).1
    rw [ha1]
    linarith [show 0 < waveAmplitude - 2 * waveBallRadius by
      norm_num [waveAmplitude_def, waveBallRadius_def]]

/-- Existence of a genuine non-constant, $2\pi$-periodic, $C^\infty$ steady solution of the
Kawahara equation $\phi \phi' + \phi''' - \phi^{(5)} = 0$, represented by an exponentially
decaying Fourier cosine series with $c_1 = 1 / 20$, strictly positive $L^2(0, 2\pi)$ norm of
$\phi''$, and nonzero first cosine Fourier mode of $\phi''$. -/
theorem exists_steady_kawahara_wave :
    ∃ ϕ : ℝ → ℝ, ∃ c : ℕ → ℝ,
      Function.Periodic ϕ (2 * Real.pi) ∧
      ContDiff ℝ (⊤ : ℕ∞) ϕ ∧
      (∀ x : ℝ, ϕ x * deriv ϕ x + iteratedDeriv 3 ϕ x - iteratedDeriv 5 ϕ x = 0) ∧
      c 1 = 1 / 20 ∧
      (∃ M > 0, (∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) ∧
        ∀ x : ℝ, ϕ x = ∑' n : ℕ, c n * Real.cos ((n : ℝ) * x)) ∧
      (∃ x : ℝ, ϕ x ≠ ϕ 0) ∧
      0 < ∫ x in (0 : ℝ)..(2 * Real.pi), (iteratedDeriv 2 ϕ x) ^ 2 ∧
      ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 ϕ x * Real.cos x ≠ 0 := by
  let w₀ : ↥waveBall := kawaharaMap_contracting.fixedPoint kawaharaMap
  have hw₀_fix : kawaharaMap w₀ = w₀ := kawaharaMap_contracting.fixedPoint_isFixedPt
  let x : ℕ → ℝ := extWeight w₀.1
  let c0 : ℝ := kawaharaC0 w₀.1
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * x n
  let c : ℕ → ℝ
    | 0 => c0
    | n + 1 => a (n + 1)
  let ϕ : ℝ → ℝ := fun t ↦ ∑' n : ℕ, c n * Real.cos ((n : ℝ) * t)
  have ha_sum : Summable fun n : ℕ ↦ |a n| := summable_half_pow_mul (summable_abs_extWeight w₀.1)
  have ha0 : a 0 = 0 := by simp [a, x]
  have ha1 : a 1 = waveAmplitude := by
    change (1 / 2 : ℝ) ^ 1 * extWeight w₀.1 1 = waveAmplitude; rw [extWeight_one]; ring
  have hc1 : c 1 = 1 / 20 := by change a 1 = 1 / 20; rw [ha1, waveAmplitude_def]
  have hc0_bnd := kawaharaC0_bounds w₀.2
  have hc_decay : ∀ n : ℕ, |c n| ≤ 3 * (1 / 2 : ℝ) ^ n := by
    rintro (_ | k)
    · change |c0| ≤ 3 * (1 / 2 : ℝ) ^ 0
      rw [abs_of_pos (by linarith [hc0_bnd.1])]; linarith [hc0_bnd.2]
    · change |(1 / 2 : ℝ) ^ (k + 1) * x (k + 1)| ≤ 3 * (1 / 2 : ℝ) ^ (k + 1)
      rw [abs_mul, abs_of_nonneg (by positivity), mul_comm ((1 / 2 : ℝ) ^ (k + 1))]
      exact mul_le_mul_of_nonneg_right ((extWeight_elem_le w₀.2 (k + 1)).trans (by norm_num))
        (by positivity)
  have hϕ_smooth : ContDiff ℝ (⊤ : ℕ∞) ϕ :=
    contDiff_trig_series hc_decay Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
  have hϕ_per : Function.Periodic ϕ (2 * Real.pi) := fun t ↦
    tsum_congr fun n ↦ by rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hϕ_split : ∀ t : ℝ, ϕ t = c0 + ∑' n : ℕ, a n * Real.cos ((n : ℝ) * t) := fun t ↦ by
    have hsum_c : Summable fun n : ℕ ↦ c n * Real.cos ((n : ℝ) * t) :=
      (summable_trig_mul_cos hc_decay 0 t).congr fun _ ↦ by ring
    rw [show ϕ t = ∑' n : ℕ, c n * Real.cos ((n : ℝ) * t) from rfl, hsum_c.tsum_eq_zero_add,
      (summable_mul_cos ha_sum t).tsum_eq_zero_add]
    simp [c, ha0]
  have hmode : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 - c0) * a n =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * convSum a a n + ∑' m : ℕ, a (m + 1) * a (m + 1 + n)) := by
    intro n hn
    have hscal := quadCoeff_scaling x n
    dsimp only at hscal
    change convSum a a n = (1 / 2 : ℝ) ^ n * convSum x x n ∧
        (∑' m : ℕ, a (m + 1) * a (m + 1 + n)) = (1 / 2 : ℝ) ^ n * shiftSum x x n at hscal
    rw [hscal.1, hscal.2]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [ha1, convSum_one_of_zero (extWeight_zero w₀.1) (extWeight_zero w₀.1)]
      simp only [c0, kawaharaC0, modeShiftRatio_def, x, Nat.cast_one, one_pow, mul_zero, zero_add]
      have hamp0 : waveAmplitude ≠ 0 := waveAmplitude_pos.ne'
      field_simp; ring
    · have hfix_i : kawaharaStep w₀ ⟨n, hn2⟩ = w₀.1 ⟨n, hn2⟩ := by
        simpa only [kawaharaMap, mkSeqSpace_apply] using
          congrArg (fun z : ↥waveBall ↦ z.1 ⟨n, hn2⟩) hw₀_fix
      have hfix' : x n = quadNum x x n / (2 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 - c0)) := by
        change extWeight w₀.1 n = _; rw [extWeight_of_le hn2 w₀.1, ← hfix_i]; rfl
      have h2d0 : 2 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 - c0) ≠ 0 := by
        linarith [kawaharaDenom_gt w₀.2 hn2]
      rw [eq_div_iff h2d0] at hfix'
      have hmul : ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 - c0) * x n = (1 / 2 : ℝ) * quadNum x x n := by
        linarith
      calc ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 - c0) * a n
        _ = (1 / 2 : ℝ) ^ n * (((n : ℝ) ^ 4 + (n : ℝ) ^ 2 - c0) * x n) := by simp only [a]; ring
        _ = (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * quadNum x x n) := by rw [hmul]
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * convSum x x n) +
              (1 / 2 : ℝ) ^ n * shiftSum x x n) := by simp only [quadNum]; ring
  have hd2_eq : ∀ t : ℝ, iteratedDeriv 2 ϕ t =
      -∑' n : ℕ, c n * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * t) := fun t ↦ by
    rw [iteratedDeriv_trig_series hc_decay Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one 2 t]
    have h2 : iteratedDeriv 2 Real.cos = -Real.cos := by simp
    rw [h2, ← tsum_neg]; exact tsum_congr fun _ ↦ by simp only [Pi.neg_apply]; ring
  have hd4_eq : ∀ t : ℝ, iteratedDeriv 4 ϕ t =
      ∑' n : ℕ, c n * (n : ℝ) ^ 4 * Real.cos ((n : ℝ) * t) := fun t ↦ by
    rw [iteratedDeriv_trig_series hc_decay Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one 4 t]
    have h4 : iteratedDeriv 4 Real.cos = Real.cos := by simp
    rw [h4]; exact tsum_congr fun _ ↦ by ring
  have hintegrated := kawahara_integrated_identity (c := c) ha_sum ha0 (fun _ ↦ rfl) hc_decay
    hϕ_split hd2_eq hd4_eq hmode
  have hode : ∀ t : ℝ, ϕ t * deriv ϕ t + iteratedDeriv 3 ϕ t - iteratedDeriv 5 ϕ t = 0 := fun t ↦ by
    have hd_phi : HasDerivAt ϕ (deriv ϕ t) t :=
      (hϕ_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd_sq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ϕ s ^ 2) (ϕ t * deriv ϕ t) t := by
      simpa [mul_comm, mul_assoc] using (hd_phi.pow 2).const_mul (1 / 2 : ℝ)
    have hd_2 : HasDerivAt (iteratedDeriv 2 ϕ) (iteratedDeriv 3 ϕ t) t := by
      rw [iteratedDeriv_succ (n := 2)]
      exact (hϕ_smooth.differentiable_iteratedDeriv 2
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 2))).differentiableAt.hasDerivAt
    have hd_4 : HasDerivAt (iteratedDeriv 4 ϕ) (iteratedDeriv 5 ϕ t) t := by
      rw [iteratedDeriv_succ (n := 4)]
      exact (hϕ_smooth.differentiable_iteratedDeriv 4
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 4))).differentiableAt.hasDerivAt
    exact ((hd_sq.add hd_2).sub hd_4).unique
      ((hasDerivAt_const t _).congr_of_eventuallyEq (Eventually.of_forall hintegrated))
  obtain ⟨hnonconst, hd2_zero⟩ := kawahara_nonconst_and_d2_ne (c := c) w₀ (fun _ ↦ rfl) hc_decay
    (fun _ ↦ rfl) hϕ_split hd2_eq
  have hL2_pos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), (iteratedDeriv 2 ϕ t) ^ 2 :=
    intervalIntegral.integral_pos (by positivity [Real.pi_pos])
      ((hϕ_smooth.continuous_iteratedDeriv 2
        (WithTop.coe_le_coe.mpr le_top)).pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, (by positivity [Real.pi_pos])⟩, sq_pos_iff.mpr hd2_zero⟩
  have hmode1_ne : ∫ t in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 ϕ t * Real.cos t ≠ 0 := by
    have heq_int : (∫ t in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 ϕ t * Real.cos t) =
        -c 1 * Real.pi := by simp_rw [hd2_eq]; exact integral_tsum_cos_sq_mode hc_decay
    rw [heq_int, hc1]; linarith [Real.pi_pos]
  exact ⟨ϕ, c, hϕ_per, hϕ_smooth, hode, hc1, ⟨3, by norm_num, hc_decay, fun _ ↦ rfl⟩, hnonconst,
    hL2_pos, hmode1_ne⟩

end Papers.arxiv_2508_04112.WaveWitnesses
