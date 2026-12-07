module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natália Bátorová, Stevan Gajović,
   "Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
   $q\equiv5\pmod{8}$", arXiv:2501.00577, https://arxiv.org/abs/2501.00577v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Real Arithmetic-Geometric Mean Sequences and Elliptic Integral Applications

This module formalizes the real arithmetic-geometric mean (AGM) sequence and its classical
applications to elliptic integrals, the lemniscate constant, and inverse tangent evaluation from
the introductory applications section of Bátorová and Gajović, *Arithmetic-geometric mean
sequences over finite fields $\mathbb{F}_q$, where $q\equiv5\pmod{8}$* (`arXiv:2501.00577`), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_00577.realAgmSeq`: the real AGM iteration $(a_n, b_n)_{n \ge 0}$ starting at
  $(a_0, b_0) = (a, b)$ with $a_{n+1} = (a_n + b_n) / 2$ and $b_{n+1} = \sqrt{a_n b_n}$.
* `Papers.arxiv_2501_00577.realAgm`: the common limit $M(a, b) = \lim_{n \to \infty} a_n =
  \lim_{n \to \infty} b_n$ for positive real arguments, together with positivity, AM-GM ordering,
  quadratic-style halving contraction, and step invariance (`tendsto_fst_realAgmSeq`,
  `tendsto_snd_realAgmSeq`, `realAgm_pos`, `realAgm_step`).
* `Papers.arxiv_2501_00577.ellipticIntegralT`: the normalized elliptic integral of the first kind
  $T(a, b) = \frac{2}{\pi} \int_0^{\pi/2} \frac{d\theta}{\sqrt{a^2 \cos^2 \theta +
  b^2 \sin^2 \theta}}$, proved invariant along the AGM sequence (`ellipticIntegralT_step`,
  `ellipticIntegralT_realAgmSeq`) and equal to $1 / M(a, b)$
  (`one_div_realAgm_eq_ellipticIntegralT`, Gauss's identity).
* `Papers.arxiv_2501_00577.one_div_realAgm_one_sqrt_two_eq_sin_integral` and
  `Papers.arxiv_2501_00577.one_div_realAgm_one_sqrt_two_eq_lemniscate_integral`: the special-value
  identities relating $1 / M(1, \sqrt{2})$ to $\frac{2}{\pi} \int_0^{\pi/2}
  \frac{d\theta}{\sqrt{1 + \sin^2 \theta}}$ and the lemniscate integral
  $\frac{2}{\pi} \int_0^1 \frac{dx}{\sqrt{1 - x^4}}$.
* `Papers.arxiv_2501_00577.borchardtSeq` and
  `Papers.arxiv_2501_00577.tendsto_arctan_borchardtSeq`: Borchardt's modified AGM iteration
  $a_{n+1} = (a_n + b_n) / 2$, $b_{n+1} = \sqrt{a_{n+1} b_n}$ and Acton's convergence formula
  $\lim_{n \to \infty} \frac{x}{a_n \sqrt{1 + x^2}} = \arctan x$ for all $x \in \mathbb{R}$ when
  $(a_0, b_0) = (1 / \sqrt{1 + x^2}, 1)$.

## Source correspondence

* `\label{sec:applications}`: real AGM convergence, elliptic integral invariance $T(a, b) =
  T(a_n, b_n)$, Gauss's identity $1 / M(a, b) = T(a, b)$, lemniscate constant identities for
  $M(1, \sqrt{2})$, and inverse tangent iteration.
* `\label{defAGM_R}`: `realAgmSeq`, `realAgm`.

## Formalization Notes

Two expository display formulas in `\label{sec:applications}` contain minor transcription slips that
do not affect the finite-field results in later sections:

1. In the displayed identity for $1 / M(1, \sqrt{2})$ (line 189 of `main.tex`), the middle integral
   is printed with denominator $\sqrt{1 - x^2}$ rather than the lemniscate integrand
   $\sqrt{1 - x^4}$. Since $\frac{2}{\pi} \int_0^1 \frac{dx}{\sqrt{1 - x^2}} = 1$ whereas
   $M(1, \sqrt{2}) > 1$, the printed middle equality does not hold
   (`one_div_realAgm_one_sqrt_two_ne_arcsin_integral`); replacing $1 - x^2$ by $1 - x^4$ restores
   the intended Gauss lemniscate formula (`one_div_realAgm_one_sqrt_two_eq_lemniscate_integral`),
   and the right-hand trigonometric integral holds as printed
   (`one_div_realAgm_one_sqrt_two_eq_sin_integral`).
2. In the displayed limit for $\tan^{-1} x$ (line 200 of `main.tex`, citing Acton 1990, pp. 6–10),
   the sequence $(a_n, b_n)$ is written as $\mathrm{AGM}_{\mathbb{R}}(1 / \sqrt{1 + x^2}, 1)$
   instead of Borchardt's sequence with $b_{n+1} = \sqrt{a_{n+1} b_n}$. Evaluating the printed
   standard AGM limit at $x = \sqrt{3}$ gives $\frac{\sqrt{3}}{2 M(1/2, 1)} > \frac{\pi}{3} =
   \arctan \sqrt{3}$ (`not_tendsto_arctan_realAgmSeq_sqrt_three`), while using Borchardt's
   recurrence recovers $\arctan x$ for every $x \in \mathbb{R}$ (`tendsto_arctan_borchardtSeq`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real Interval

namespace Papers.arxiv_2501_00577

/-! ### Part 1: Real AGM sequence and common limit -/

/-- The real arithmetic-geometric mean (AGM) sequence starting from $(a, b) \in \mathbb{R}^2$,
defined recursively by $(a_0, b_0) = (a, b)$ and
$(a_{n+1}, b_{n+1}) = ((a_n + b_n) / 2, \sqrt{a_n b_n})$. -/
noncomputable def realAgmSeq (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    (((realAgmSeq a b n).1 + (realAgmSeq a b n).2) / 2,
      √((realAgmSeq a b n).1 * (realAgmSeq a b n).2))

@[simp] theorem realAgmSeq_zero (a b : ℝ) : realAgmSeq a b 0 = (a, b) := by rfl

@[simp]
theorem realAgmSeq_succ (a b : ℝ) (n : ℕ) :
    realAgmSeq a b (n + 1) =
      (((realAgmSeq a b n).1 + (realAgmSeq a b n).2) / 2,
        √((realAgmSeq a b n).1 * (realAgmSeq a b n).2)) := by rfl

/-- Initial arithmetic-mean coordinate of `realAgmSeq`. -/
theorem realAgmSeq_fst_zero (a b : ℝ) : (realAgmSeq a b 0).1 = a := by rfl

/-- Initial geometric-mean coordinate of `realAgmSeq`. -/
theorem realAgmSeq_snd_zero (a b : ℝ) : (realAgmSeq a b 0).2 = b := by rfl

/-- Step recurrence for the arithmetic-mean coordinate of `realAgmSeq`. -/
theorem realAgmSeq_fst_succ (a b : ℝ) (n : ℕ) :
    (realAgmSeq a b (n + 1)).1 = ((realAgmSeq a b n).1 + (realAgmSeq a b n).2) / 2 := by rfl

/-- Step recurrence for the geometric-mean coordinate of `realAgmSeq`. -/
theorem realAgmSeq_snd_succ (a b : ℝ) (n : ℕ) :
    (realAgmSeq a b (n + 1)).2 = √((realAgmSeq a b n).1 * (realAgmSeq a b n).2) := by rfl

/-- Shifting the real AGM sequence by one step corresponds to starting at the first AGM pair
$((a + b) / 2, \sqrt{ab})$. -/
theorem realAgmSeq_shift (a b : ℝ) (n : ℕ) :
    realAgmSeq ((a + b) / 2) (√(a * b)) n = realAgmSeq a b (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp]
theorem realAgmSeq_same {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : realAgmSeq a a n = (a, a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [realAgmSeq_succ, ih]; ext <;> simp [Real.sqrt_mul_self ha]

/-- Both coordinates of `realAgmSeq a b n` remain strictly positive when $0 < a$ and $0 < b$. -/
theorem realAgmSeq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < (realAgmSeq a b n).1 ∧ 0 < (realAgmSeq a b n).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    exact ⟨by simp; linarith, by rw [realAgmSeq_snd_succ]; exact Real.sqrt_pos.mpr (mul_pos h1 h2)⟩

/-- The first coordinate of `realAgmSeq a b n` is strictly positive for $0 < a$ and $0 < b$. -/
theorem realAgmSeq_fst_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < (realAgmSeq a b n).1 := (realAgmSeq_pos ha hb n).1

/-- The second coordinate of `realAgmSeq a b n` is strictly positive for $0 < a$ and $0 < b$. -/
theorem realAgmSeq_snd_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < (realAgmSeq a b n).2 := (realAgmSeq_pos ha hb n).2

/-- AM-GM ordering on the real AGM sequence: from step $n + 1$ onward, the geometric mean is at
most the arithmetic mean whenever $0 < a$ and $0 < b$. -/
theorem realAgmSeq_snd_le_fst_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (realAgmSeq a b (n + 1)).2 ≤ (realAgmSeq a b (n + 1)).1 := by
  have h1 := (realAgmSeq_fst_pos ha hb n).le
  have h2 := (realAgmSeq_snd_pos ha hb n).le
  simp only [realAgmSeq_snd_succ, realAgmSeq_fst_succ]
  have hsq : 0 ≤ (√(realAgmSeq a b n).1 - √(realAgmSeq a b n).2) ^ 2 := sq_nonneg _
  have hexp :
      (√(realAgmSeq a b n).1 - √(realAgmSeq a b n).2) ^ 2 =
        (realAgmSeq a b n).1 + (realAgmSeq a b n).2 -
          2 * √((realAgmSeq a b n).1 * (realAgmSeq a b n).2) := by
    rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sqrt_mul h1]; ring
  linarith

/-- One-step decrease of the arithmetic mean coordinate from $n + 1$ to $n + 2$. -/
theorem realAgmSeq_fst_succ_succ_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (realAgmSeq a b (n + 2)).1 ≤ (realAgmSeq a b (n + 1)).1 := by
  have hle := realAgmSeq_snd_le_fst_succ ha hb n
  rw [realAgmSeq_fst_succ a b (n + 1)]; linarith

/-- One-step increase of the geometric mean coordinate from $n + 1$ to $n + 2$. -/
theorem realAgmSeq_snd_le_snd_succ_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (realAgmSeq a b (n + 1)).2 ≤ (realAgmSeq a b (n + 2)).2 := by
  have hle := realAgmSeq_snd_le_fst_succ ha hb n
  have hbpos := (realAgmSeq_snd_pos ha hb (n + 1)).le
  calc
    (realAgmSeq a b (n + 1)).2 = √((realAgmSeq a b (n + 1)).2 ^ 2) := (Real.sqrt_sq hbpos).symm
    _ ≤ √((realAgmSeq a b (n + 1)).1 * (realAgmSeq a b (n + 1)).2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    _ = (realAgmSeq a b (n + 2)).2 := (realAgmSeq_snd_succ a b (n + 1)).symm

/-- Antitonicity of the arithmetic mean coordinate $n \mapsto a_{n+1}$ for $0 < a$ and $0 < b$. -/
theorem antitone_fst_realAgmSeq_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Antitone (fun n ↦ (realAgmSeq a b (n + 1)).1) :=
  antitone_nat_of_succ_le (realAgmSeq_fst_succ_succ_le ha hb)

/-- Monotonicity of the geometric mean coordinate $n \mapsto b_{n+1}$ for $0 < a$ and $0 < b$. -/
theorem monotone_snd_realAgmSeq_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Monotone (fun n ↦ (realAgmSeq a b (n + 1)).2) :=
  monotone_nat_of_le_succ (realAgmSeq_snd_le_snd_succ_succ ha hb)

/-- Halving contraction of the gap $a_k - b_k$ from step $n + 1$ onward. -/
theorem realAgmSeq_sub_succ_succ_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (realAgmSeq a b (n + 2)).1 - (realAgmSeq a b (n + 2)).2 ≤
      ((realAgmSeq a b (n + 1)).1 - (realAgmSeq a b (n + 1)).2) / 2 := by
  linarith [realAgmSeq_snd_le_snd_succ_succ ha hb n, realAgmSeq_fst_succ a b (n + 1)]

private lemma realAgmSeq_sub_le_div_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (realAgmSeq a b (n + 1)).1 - (realAgmSeq a b (n + 1)).2 ≤
      ((realAgmSeq a b 1).1 - (realAgmSeq a b 1).2) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (realAgmSeq a b (n + 2)).1 - (realAgmSeq a b (n + 2)).2
        ≤ ((realAgmSeq a b (n + 1)).1 - (realAgmSeq a b (n + 1)).2) / 2 :=
          realAgmSeq_sub_succ_succ_le ha hb n
      _ ≤ (((realAgmSeq a b 1).1 - (realAgmSeq a b 1).2) / 2 ^ n) / 2 := by linarith
      _ = ((realAgmSeq a b 1).1 - (realAgmSeq a b 1).2) / 2 ^ (n + 1) := by rw [div_div, pow_succ]

/-- The real arithmetic-geometric mean $M(a, b)$, defined as the limit of the arithmetic mean
coordinates of `realAgmSeq a b`. -/
noncomputable def realAgm (a b : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (realAgmSeq a b n).1)

/-- Explicit definition of `realAgm` as the limit of first coordinates of `realAgmSeq`. -/
theorem realAgm_def (a b : ℝ) : realAgm a b = limUnder atTop (fun n ↦ (realAgmSeq a b n).1) := by
  rfl

/-- For positive real numbers $a, b$, the arithmetic mean coordinates $a_n$ converge to
`realAgm a b`. -/
theorem tendsto_fst_realAgmSeq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n ↦ (realAgmSeq a b n).1) atTop (𝓝 (realAgm a b)) := by
  have hbdd : BddBelow (range (fun n ↦ (realAgmSeq a b (n + 1)).1)) := by
    refine ⟨(realAgmSeq a b 1).2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (monotone_snd_realAgmSeq_succ ha hb (Nat.zero_le n)).trans
      (realAgmSeq_snd_le_fst_succ ha hb n)
  have hL : Tendsto (fun n ↦ (realAgmSeq a b (n + 1)).1) atTop
      (𝓝 (⨅ n, (realAgmSeq a b (n + 1)).1)) :=
    tendsto_atTop_ciInf (antitone_fst_realAgmSeq_succ ha hb) hbdd
  have hL0 : Tendsto (fun n ↦ (realAgmSeq a b n).1) atTop
      (𝓝 (⨅ n, (realAgmSeq a b (n + 1)).1)) :=
    (tendsto_add_atTop_iff_nat 1).mp hL
  rw [realAgm, hL0.limUnder_eq]
  exact hL0

/-- The gap $a_n - b_n$ between the arithmetic and geometric mean coordinates converges to $0$ for
$0 < a$ and $0 < b$. -/
theorem tendsto_sub_realAgmSeq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n ↦ (realAgmSeq a b n).1 - (realAgmSeq a b n).2) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun n ↦ sub_nonneg.mpr (realAgmSeq_snd_le_fst_succ ha hb n))
    (realAgmSeq_sub_le_div_pow ha hb) ?_
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul
      ((realAgmSeq a b 1).1 - (realAgmSeq a b 1).2)

/-- For positive real numbers $a, b$, the geometric mean coordinates $b_n$ converge to the same
limit `realAgm a b` as the arithmetic mean coordinates. -/
theorem tendsto_snd_realAgmSeq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n ↦ (realAgmSeq a b n).2) atTop (𝓝 (realAgm a b)) := by
  have h : (fun n ↦ (realAgmSeq a b n).2) =
      fun n ↦ (realAgmSeq a b n).1 - ((realAgmSeq a b n).1 - (realAgmSeq a b n).2) := by
    ext n; ring
  rw [h, ← sub_zero (realAgm a b)]
  exact (tendsto_fst_realAgmSeq ha hb).sub (tendsto_sub_realAgmSeq ha hb)

/-- Every geometric mean iterate $b_{n+1}$ is a lower bound for $M(a, b)$, and every arithmetic
mean iterate $a_{n+1}$ is an upper bound for $M(a, b)$. -/
theorem realAgm_bounds_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (realAgmSeq a b (n + 1)).2 ≤ realAgm a b ∧ realAgm a b ≤ (realAgmSeq a b (n + 1)).1 := by
  have hfst : Tendsto (fun k ↦ (realAgmSeq a b (k + 1)).1) atTop (𝓝 (realAgm a b)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_fst_realAgmSeq ha hb)
  have hsnd : Tendsto (fun k ↦ (realAgmSeq a b (k + 1)).2) atTop (𝓝 (realAgm a b)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_snd_realAgmSeq ha hb)
  refine ⟨ge_of_tendsto hsnd ?_, le_of_tendsto hfst ?_⟩
  · filter_upwards [eventually_ge_atTop n] with k hk
    exact monotone_snd_realAgmSeq_succ ha hb hk
  · filter_upwards [eventually_ge_atTop n] with k hk
    exact antitone_fst_realAgmSeq_succ ha hb hk

/-- The arithmetic-geometric mean $M(a, b)$ of two positive real numbers is strictly positive. -/
theorem realAgm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < realAgm a b :=
  lt_of_lt_of_le (realAgmSeq_snd_pos ha hb 1) (realAgm_bounds_succ ha hb 0).1

/-- Step invariance of the real AGM: $M((a + b) / 2, \sqrt{ab}) = M(a, b)$ for all
$a, b \in \mathbb{R}$. -/
theorem realAgm_step (a b : ℝ) :
    realAgm ((a + b) / 2) (√(a * b)) = realAgm a b := by
  simp only [realAgm, realAgmSeq_shift]
  by_cases h : ∃ L, Tendsto (fun n ↦ (realAgmSeq a b n).1) atTop (𝓝 L)
  · rcases h with ⟨L, hL⟩
    have hL' : Tendsto (fun n ↦ (realAgmSeq a b (n + 1)).1) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    rw [hL.limUnder_eq, hL'.limUnder_eq]
  · have h' : ¬∃ L, Tendsto (fun n ↦ (realAgmSeq a b (n + 1)).1) atTop (𝓝 L) := by
      rintro ⟨L, hL'⟩
      exact h ⟨L, (tendsto_add_atTop_iff_nat 1).mp hL'⟩
    rw [limUnder_of_not_tendsto h, limUnder_of_not_tendsto h']

/-- Invariance of `realAgm` along the entire sequence `realAgmSeq`. -/
theorem realAgm_realAgmSeq (a b : ℝ) (n : ℕ) :
    realAgm (realAgmSeq a b n).1 (realAgmSeq a b n).2 = realAgm a b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (realAgm_step _ _).trans ih

@[simp]
theorem realAgm_same {a : ℝ} (ha : 0 ≤ a) : realAgm a a = a := by
  simp only [realAgm, realAgmSeq_same ha]
  exact tendsto_const_nhds.limUnder_eq

/-! ### Part 2: Elliptic integral invariance, Gauss's identity, and the lemniscate integral -/

/-- The normalized elliptic integral of the first kind
$T(a, b) = \frac{2}{\pi} \int_0^{\pi/2} \frac{d\theta}{\sqrt{a^2 \cos^2 \theta +
b^2 \sin^2 \theta}}$. -/
noncomputable def ellipticIntegralT (a b : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    1 / √(a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2)

/-- Explicit definition of `ellipticIntegralT`. -/
theorem ellipticIntegralT_def (a b : ℝ) :
    ellipticIntegralT a b =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        1 / √(a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
  rfl

private noncomputable def ellipticKer (a b t : ℝ) : ℝ :=
  1 / √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))

private lemma ellipticKer_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < ellipticKer a b t := by
  unfold ellipticKer
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity)))

private lemma continuous_ellipticKer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (ellipticKer a b) := by
  unfold ellipticKer
  exact Continuous.div continuous_const (Real.continuous_sqrt.comp (by fun_prop)) fun _ ↦
    (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))).ne'

private lemma ellipticKer_abs (a b t : ℝ) : ellipticKer a b |t| = ellipticKer a b t := by
  simp [ellipticKer]

private lemma ellipticKer_le_inv_add_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ellipticKer a b t ≤ (min a b)⁻¹ ^ 2 * (1 + ((min a b)⁻¹ * t) ^ 2)⁻¹ := by
  set m := min a b
  have hm : 0 < m := lt_min ha hb
  have hm2a : m ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [min_le_left a b]) (min_le_left a b)
  have hm2b : m ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [min_le_right a b]) (min_le_right a b)
  have hsqrt : t ^ 2 + m ^ 2 ≤ √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ t ^ 2 + m ^ 2), sq]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  unfold ellipticKer
  refine (one_div_le_one_div_of_le (by positivity) hsqrt).trans_eq ?_
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp; ring

private lemma integrable_ellipticKer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (ellipticKer a b) := by
  have hm : 0 < min a b := lt_min ha hb
  have h_maj : Integrable (fun t : ℝ ↦ (min a b)⁻¹ ^ 2 * (1 + ((min a b)⁻¹ * t) ^ 2)⁻¹) :=
    (integrable_inv_one_add_mul_sq (inv_ne_zero hm.ne')).const_mul ((min a b)⁻¹ ^ 2)
  refine h_maj.mono' (continuous_ellipticKer ha hb).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (ellipticKer_pos ha hb t).le]
  exact ellipticKer_le_inv_add_sq ha hb t

private noncomputable def ellipticTrigIntegrand (a b θ : ℝ) : ℝ :=
  1 / √(a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2)

private lemma ellipticTrig_denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
  rcases eq_or_ne (Real.cos θ) 0 with hcos | hcos
  · have hsin2 : Real.sin θ ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq θ, sq_eq_zero_iff.mpr hcos]
    rw [hcos, hsin2]; positivity
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hcos))
      (by positivity)

private lemma continuousOn_ellipticTrigIntegrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (ellipticTrigIntegrand a b) (Icc 0 (Real.pi / 2)) := by
  unfold ellipticTrigIntegrand
  exact ContinuousOn.div continuousOn_const
    (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    fun θ _ ↦ (Real.sqrt_pos.mpr (ellipticTrig_denom_pos ha hb θ)).ne'

/-- Expressing the elliptic integral on $[0, \pi/2]$ as an improper integral over $(0, \infty)$ via
the tangent substitution $\theta = \arctan(t / b)$. -/
private lemma elliptic_trig_integral_eq_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), ellipticTrigIntegrand a b θ) =
      ∫ t in Ioi (0 : ℝ), ellipticKer a b t := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan (t / b)
  let f' : ℝ → ℝ := fun t ↦ (1 / (1 + (t / b) ^ 2)) * (1 / b)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t; exact (Real.hasDerivAt_arctan (t / b)).comp t ((hasDerivAt_id t).div_const b)
  have hf'_cont : Continuous f' :=
    (Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity).mul continuous_const
  have h_ident : ∀ t ≥ (0 : ℝ), ellipticTrigIntegrand a b (f t) * f' t = ellipticKer a b t := by
    intro t _
    unfold ellipticTrigIntegrand ellipticKer f f'
    rw [Real.cos_sq_arctan, Real.sin_sq_arctan]
    have hden_pos : 0 < 1 + (t / b) ^ 2 := by positivity
    have hb_ne : b ≠ 0 := hb.ne'
    have hcomb :
        a ^ 2 * (1 / (1 + (t / b) ^ 2)) + b ^ 2 * ((t / b) ^ 2 / (1 + (t / b) ^ 2)) =
          (t ^ 2 + a ^ 2) / (1 + (t / b) ^ 2) := by field_simp; ring
    set s := √(1 + (t / b) ^ 2)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hs_sq : s ^ 2 = 1 + (t / b) ^ 2 := Real.sq_sqrt hden_pos.le
    have hsqb : √(t ^ 2 + b ^ 2) = b * s := by
      have hmul : t ^ 2 + b ^ 2 = b ^ 2 * (1 + (t / b) ^ 2) := by field_simp; ring
      rw [hmul, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    rw [hcomb, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), hsqb]
    change 1 / (√(t ^ 2 + a ^ 2) / s) * (1 / (1 + (t / b) ^ 2) * (1 / b)) =
      1 / (√(t ^ 2 + a ^ 2) * (b * s))
    rw [← hs_sq]
    have hsq1 : √(t ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  have h_ivl : ∀ R : ℝ, 0 ≤ R →
      (∫ t in (0 : ℝ)..R, ellipticKer a b t) =
        ∫ θ in (0 : ℝ)..f R, ellipticTrigIntegrand a b θ := by
    intro R hR
    have hsub :
        (∫ t in (0 : ℝ)..R, ellipticTrigIntegrand a b (f t) * f' t) =
          ∫ θ in f 0..f R, ellipticTrigIntegrand a b θ := by
      refine intervalIntegral.integral_comp_mul_deriv' (fun t _ ↦ hf_deriv t)
        hf'_cont.continuousOn ((continuousOn_ellipticTrigIntegrand ha hb).mono ?_)
      rintro _ ⟨t, ht, rfl⟩
      rw [uIcc_of_le hR] at ht
      exact ⟨Real.arctan_nonneg.mpr (div_nonneg ht.1 hb.le), (Real.arctan_lt_pi_div_two _).le⟩
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hR] at ht
    exact (h_ident t ht.1).symm
  have ht_ker :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrable_ellipticKer ha hb).integrableOn tendsto_id
  have hf_top : Tendsto f atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Filter.Tendsto.atTop_div_const hb tendsto_id)
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt (half_pos Real.pi_pos)
  have htrig_int : IntervalIntegrable (ellipticTrigIntegrand a b) volume 0 (Real.pi / 2) :=
    (continuousOn_ellipticTrigIntegrand ha hb).intervalIntegrable_of_Icc hpi2
  have ht_trig : Tendsto (fun R ↦ ∫ θ in (0 : ℝ)..f R, ellipticTrigIntegrand a b θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), ellipticTrigIntegrand a b θ)) := by
    have hcont_int : ContinuousOn (fun u ↦ ∫ θ in (0 : ℝ)..u, ellipticTrigIntegrand a b θ)
        (Icc 0 (Real.pi / 2)) :=
      intervalIntegral.continuousOn_primitive_interval' htrig_int left_mem_uIcc
        |> fun hc ↦ by rwa [uIcc_of_le hpi2] at hc
    refine (hcont_int (Real.pi / 2) ⟨hpi2, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hf_top, ?_⟩)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact ⟨Real.arctan_nonneg.mpr (div_nonneg hR hb.le), (Real.arctan_lt_pi_div_two _).le⟩
  exact tendsto_nhds_unique_of_eventuallyEq ht_trig ht_ker
    (eventuallyEq_of_mem (Ici_mem_atTop 0) fun R hR ↦ (h_ivl R hR).symm)

/-- Newman's substitution showing invariance of the improper elliptic integral on $(0, \infty)$
under one AGM step. -/
private lemma integral_Ioi_ellipticKer_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), ellipticKer ((a + b) / 2) (√(a * b)) u) =
      ∫ t in Ioi (0 : ℝ), ellipticKer a b t := by
  let a₁ := (a + b) / 2
  let b₁ := √(a * b)
  let u : ℝ → ℝ := fun t ↦ (t - a * b / t) / 2
  let u' : ℝ → ℝ := fun t ↦ (t ^ 2 + a * b) / (2 * t ^ 2)
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt u (u' t) (Ioi 0) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ht.out.ne'
    have hd2 : HasDerivAt (fun x : ℝ ↦ a * b / x) (-(a * b) / t ^ 2) t := by
      simpa [div_eq_mul_inv, neg_div, sq] using (hasDerivAt_inv ht_ne).const_mul (a * b)
    refine (((hasDerivAt_id t).sub hd2).div_const 2 |>.congr_deriv ?_).hasDerivWithinAt
    unfold u'; field_simp; ring
  have hu_inj : InjOn u (Ioi 0) := by
    intro x hx y hy hxy
    have hx_ne : x ≠ 0 := hx.out.ne'
    have hy_ne : y ≠ 0 := hy.out.ne'
    have hdiff : (x - y) * (x * y + a * b) = 0 := by
      unfold u at hxy
      have h1 : x - a * b / x = y - a * b / y := by linarith
      field_simp at h1; nlinarith
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · exfalso; linarith [mul_pos hx.out hy.out, mul_pos ha hb]
  have hu_img : u '' Ioi (0 : ℝ) = univ := by
    ext y
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    set t := y + √(y ^ 2 + a * b)
    have ht_pos : 0 < t := by
      have hgt : √(y ^ 2) < √(y ^ 2 + a * b) :=
        Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith [mul_pos ha hb])
      rw [Real.sqrt_sq_eq_abs] at hgt
      linarith [neg_abs_le y]
    refine ⟨t, ht_pos, ?_⟩
    have ht_sq : (t - y) ^ 2 = y ^ 2 + a * b := by
      rw [show t - y = √(y ^ 2 + a * b) by ring, Real.sq_sqrt (by positivity)]
    unfold u
    have ht_ne : t ≠ 0 := ht_pos.ne'
    field_simp; linarith
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hu_deriv hu_inj
    (ellipticKer a₁ b₁)
  rw [hu_img, setIntegral_univ] at hjac
  have h_even : (∫ v : ℝ, ellipticKer a₁ b₁ v) = 2 * ∫ v in Ioi (0 : ℝ), ellipticKer a₁ b₁ v := by
    rw [show (∫ v : ℝ, ellipticKer a₁ b₁ v) = ∫ v : ℝ, ellipticKer a₁ b₁ |v| by
      simp_rw [ellipticKer_abs], integral_comp_abs]
  have h_pullback :
      ∀ t ∈ Ioi (0 : ℝ), |u' t| • ellipticKer a₁ b₁ (u t) = 2 * ellipticKer a b t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hu'_pos : 0 < u' t := by unfold u'; positivity
    rw [smul_eq_mul, abs_of_pos hu'_pos]
    unfold ellipticKer u u' a₁ b₁
    have h_id1 :
        ((t - a * b / t) / 2) ^ 2 + ((a + b) / 2) ^ 2 =
          (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) := by field_simp; ring
    have h_id2 :
        ((t - a * b / t) / 2) ^ 2 + √(a * b) ^ 2 =
          (t ^ 2 + a * b) ^ 2 / (4 * t ^ 2) := by
      rw [Real.sq_sqrt (mul_pos ha hb).le]; field_simp; ring
    have h_prod :
        ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2)) *
            ((t ^ 2 + a * b) ^ 2 / (4 * t ^ 2)) =
          ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) *
            ((t ^ 2 + a * b) / (4 * t ^ 2)) ^ 2 := by field_simp
    rw [h_id1, h_id2, h_prod, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity : 0 ≤ (t ^ 2 + a * b) / (4 * t ^ 2))]
    have hsq_ne : √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum_ne : t ^ 2 + a * b ≠ 0 := by positivity
    field_simp; ring
  have hrhs :
      (∫ t in Ioi (0 : ℝ), |u' t| • ellipticKer a₁ b₁ (u t)) =
        2 * ∫ t in Ioi (0 : ℝ), ellipticKer a b t := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_pullback, integral_const_mul]
  linarith

/-- One-step AGM invariance of the normalized elliptic integral $T(a, b)$ for $0 < a$ and
$0 < b$. -/
theorem ellipticIntegralT_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipticIntegralT ((a + b) / 2) (√(a * b)) = ellipticIntegralT a b := by
  have ha₁ : 0 < (a + b) / 2 := by positivity
  have hb₁ : 0 < √(a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  unfold ellipticIntegralT
  change (2 / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
      ellipticTrigIntegrand ((a + b) / 2) (√(a * b)) θ) =
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), ellipticTrigIntegrand a b θ
  rw [elliptic_trig_integral_eq_Ioi ha₁ hb₁, elliptic_trig_integral_eq_Ioi ha hb,
    integral_Ioi_ellipticKer_step ha hb]

/-- Invariance of the elliptic integral $T(a, b)$ along the entire AGM sequence `realAgmSeq a b`
for positive real numbers $a, b$. -/
theorem ellipticIntegralT_realAgmSeq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ellipticIntegralT (realAgmSeq a b n).1 (realAgmSeq a b n).2 = ellipticIntegralT a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [realAgmSeq_fst_succ, realAgmSeq_snd_succ,
      ellipticIntegralT_step (realAgmSeq_fst_pos ha hb n) (realAgmSeq_snd_pos ha hb n), ih]

/-- Diagonal evaluation $T(a, a) = 1 / a$ for $0 < a$. -/
@[simp]
theorem ellipticIntegralT_same {a : ℝ} (ha : 0 < a) :
    ellipticIntegralT a a = 1 / a := by
  unfold ellipticIntegralT
  have hcongr :
      ∀ θ : ℝ, 1 / √(a ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2) = 1 / a := by
    intro θ
    have htrig : a ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2 = a ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      nlinarith
    rw [htrig, Real.sqrt_sq ha.le]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp

private lemma ellipticIntegralT_bounds_of_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    1 / a ≤ ellipticIntegralT a b ∧ ellipticIntegralT a b ≤ 1 / b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt (half_pos Real.pi_pos)
  have hint_ab := (continuousOn_ellipticTrigIntegrand ha hb).intervalIntegrable_of_Icc
    (μ := volume) hpi2
  have hint_aa := (continuousOn_ellipticTrigIntegrand ha ha).intervalIntegrable_of_Icc
    (μ := volume) hpi2
  have hint_bb := (continuousOn_ellipticTrigIntegrand hb hb).intervalIntegrable_of_Icc
    (μ := volume) hpi2
  have hb2a2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
  have hlow : ellipticIntegralT a a ≤ ellipticIntegralT a b := by
    unfold ellipticIntegralT
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hpi2 hint_aa hint_ab fun θ _ ↦ ?_) (by positivity)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (ellipticTrig_denom_pos ha hb θ))
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin θ)]))
  have hhigh : ellipticIntegralT a b ≤ ellipticIntegralT b b := by
    unfold ellipticIntegralT
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hpi2 hint_ab hint_bb fun θ _ ↦ ?_) (by positivity)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (ellipticTrig_denom_pos hb hb θ))
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.cos θ)]))
  rw [ellipticIntegralT_same ha] at hlow
  rw [ellipticIntegralT_same hb] at hhigh
  exact ⟨hlow, hhigh⟩

/-- Gauss's AGM–elliptic integral identity: for all positive real numbers $a, b$,
$1 / M(a, b) = T(a, b)$. -/
theorem one_div_realAgm_eq_ellipticIntegralT {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / realAgm a b = ellipticIntegralT a b := by
  have hm_ne : realAgm a b ≠ 0 := (realAgm_pos ha hb).ne'
  have ht_a : Tendsto (fun n ↦ 1 / (realAgmSeq a b (n + 1)).1) atTop (𝓝 (1 / realAgm a b)) :=
    tendsto_const_nhds.div ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_fst_realAgmSeq ha hb)) hm_ne
  have ht_b : Tendsto (fun n ↦ 1 / (realAgmSeq a b (n + 1)).2) atTop (𝓝 (1 / realAgm a b)) :=
    tendsto_const_nhds.div ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_snd_realAgmSeq ha hb)) hm_ne
  have ht_T : Tendsto (fun _ : ℕ ↦ ellipticIntegralT a b) atTop (𝓝 (1 / realAgm a b)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht_a ht_b (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [← ellipticIntegralT_realAgmSeq ha hb (n + 1)]
      exact (ellipticIntegralT_bounds_of_le (realAgmSeq_snd_pos ha hb (n + 1))
        (realAgmSeq_snd_le_fst_succ ha hb n)).1
    · rw [← ellipticIntegralT_realAgmSeq ha hb (n + 1)]
      exact (ellipticIntegralT_bounds_of_le (realAgmSeq_snd_pos ha hb (n + 1))
        (realAgmSeq_snd_le_fst_succ ha hb n)).2
  exact tendsto_nhds_unique tendsto_const_nhds ht_T |>.symm

/-- Trigonometric elliptic integral formula for $1 / M(1, \sqrt{2})$:
$\frac{1}{M(1, \sqrt{2})} = \frac{2}{\pi} \int_0^{\pi/2}
\frac{d\theta}{\sqrt{1 + \sin^2 \theta}}$. -/
theorem one_div_realAgm_one_sqrt_two_eq_sin_integral :
    1 / realAgm 1 (√2) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / √(1 + Real.sin θ ^ 2) := by
  rw [one_div_realAgm_eq_ellipticIntegralT zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
  unfold ellipticIntegralT
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h : 1 ^ 2 * Real.cos θ ^ 2 + (√2) ^ 2 * Real.sin θ ^ 2 = 1 + Real.sin θ ^ 2 := by
    rw [Real.sq_sqrt zero_le_two]
    linarith [Real.cos_sq_add_sin_sq θ]
  rw [h]

/-- Gauss's lemniscate integral identity:
$\frac{1}{M(1, \sqrt{2})} = \frac{2}{\pi} \int_0^1 \frac{dx}{\sqrt{1 - x^4}}$. -/
theorem one_div_realAgm_one_sqrt_two_eq_lemniscate_integral :
    1 / realAgm 1 (√2) =
      (2 / Real.pi) * ∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 4) := by
  rw [one_div_realAgm_one_sqrt_two_eq_sin_integral]
  congr 1
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt (half_pos Real.pi_pos)
  have h_sub :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 / √(1 - Real.sin θ ^ 4)) * Real.cos θ) =
        ∫ x in Real.sin 0..Real.sin (Real.pi / 2), 1 / √(1 - x ^ 4) := by
    refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := fun x ↦ 1 / √(1 - x ^ 4))
      Real.continuous_sin.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_sin θ)
      (fun θ hθ ↦ ?_)
    rw [min_eq_left hpi2, max_eq_right hpi2] at hθ
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2.le⟩
  rw [Real.sin_zero, Real.sin_pi_div_two] at h_sub
  rw [← h_sub]
  have h_diff : ({Real.pi / 2} : Set ℝ).Countable := countable_singleton _
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h_diff.ae_notMem volume] with θ hθ_ne hθ_mem
  rw [uIoc_of_le hpi2] at hθ_mem
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1], lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
  have h1_sub_sin4 : 1 - Real.sin θ ^ 4 = Real.cos θ ^ 2 * (1 + Real.sin θ ^ 2) := by
    have hcos2 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    calc
      1 - Real.sin θ ^ 4 = (1 - Real.sin θ ^ 2) * (1 + Real.sin θ ^ 2) := by ring
      _ = Real.cos θ ^ 2 * (1 + Real.sin θ ^ 2) := by rw [hcos2]
  rw [h1_sub_sin4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos_pos.le]
  have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
  have hsq_ne : √(1 + Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma two_div_pi_mul_integral_inv_sqrt_one_sub_sq :
    (2 / Real.pi) * (∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 2)) = 1 := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt (half_pos Real.pi_pos)
  have h_sub :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 / √(1 - Real.sin θ ^ 2)) * Real.cos θ) =
        ∫ x in Real.sin 0..Real.sin (Real.pi / 2), 1 / √(1 - x ^ 2) := by
    refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := fun x ↦ 1 / √(1 - x ^ 2))
      Real.continuous_sin.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_sin θ)
      (fun θ hθ ↦ ?_)
    rw [min_eq_left hpi2, max_eq_right hpi2] at hθ
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2.le⟩
  rw [Real.sin_zero, Real.sin_pi_div_two] at h_sub
  rw [← h_sub]
  have h_diff : ({Real.pi / 2} : Set ℝ).Countable := countable_singleton _
  have hcongr :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), (1 / √(1 - Real.sin θ ^ 2)) * Real.cos θ) =
        ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_diff.ae_notMem volume] with θ hθ_ne hθ_mem
    rw [uIoc_of_le hpi2] at hθ_mem
    have hlt : θ < Real.pi / 2 := lt_of_le_of_ne hθ_mem.2 hθ_ne
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1], hlt⟩
    rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [hθ_mem.1]) hlt.le]
    have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
    field_simp
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- Strict lower bound $1 < M(1, \sqrt{2})$. -/
theorem one_lt_realAgm_one_sqrt_two : 1 < realAgm 1 (√2) := by
  have hsqrt2_gt_one : 1 < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hb1_gt_one : 1 < (realAgmSeq 1 (√2) 1).2 := by
    rw [realAgmSeq_snd_succ, realAgmSeq_fst_zero, realAgmSeq_snd_zero, one_mul, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hsqrt2_gt_one
  exact lt_of_lt_of_le hb1_gt_one
    (realAgm_bounds_succ zero_lt_one (Real.sqrt_pos.mpr zero_lt_two) 0).1

/-- Inequality between $1 / M(1, \sqrt{2})$ and the normalized arcsine integral:
$\frac{1}{M(1, \sqrt{2})} \ne \frac{2}{\pi} \int_0^1 \frac{dx}{\sqrt{1 - x^2}}$. -/
theorem one_div_realAgm_one_sqrt_two_ne_arcsin_integral :
    1 / realAgm 1 (√2) ≠
      (2 / Real.pi) * ∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 2) := by
  rw [two_div_pi_mul_integral_inv_sqrt_one_sub_sq]
  have hlt : 1 / realAgm 1 (√2) < 1 :=
    (div_lt_one (zero_lt_one.trans one_lt_realAgm_one_sqrt_two)).mpr one_lt_realAgm_one_sqrt_two
  exact hlt.ne

/-! ### Part 3: Borchardt's inverse tangent iteration and the standard-AGM counterexample -/

/-- Borchardt's modified arithmetic-geometric mean sequence starting from $(a, b) \in \mathbb{R}^2$,
defined recursively by $(a_0, b_0) = (a, b)$ and
$a_{n+1} = (a_n + b_n) / 2$, $b_{n+1} = \sqrt{a_{n+1} b_n}$ (Acton 1990, pp. 6–10). -/
noncomputable def borchardtSeq (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    let p := borchardtSeq a b n
    let a' := (p.1 + p.2) / 2
    (a', √(a' * p.2))

@[simp] theorem borchardtSeq_zero (a b : ℝ) : borchardtSeq a b 0 = (a, b) := by rfl

@[simp]
theorem borchardtSeq_succ (a b : ℝ) (n : ℕ) :
    borchardtSeq a b (n + 1) =
      let p := borchardtSeq a b n
      let a' := (p.1 + p.2) / 2
      (a', √(a' * p.2)) := by rfl

private lemma cos_div_two_pow_pos {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (m : ℕ) : 0 < Real.cos (φ / 2 ^ m) := by
  apply Real.cos_pos_of_mem_Ioo
  have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hm_pos : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨(lt_div_iff₀ hm_pos).mpr (by nlinarith [hφ.1, Real.pi_pos]),
    (div_lt_iff₀ hm_pos).mpr (by nlinarith [hφ.2, Real.pi_pos])⟩

private lemma borchardtSeq_cos_closed_form {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (n : ℕ) :
    (borchardtSeq (Real.cos φ) 1 n).1 =
      (∏ k ∈ Finset.range n, Real.cos (φ / 2 ^ (k + 1))) * Real.cos (φ / 2 ^ n) ∧
    (borchardtSeq (Real.cos φ) 1 n).2 =
      ∏ k ∈ Finset.range n, Real.cos (φ / 2 ^ (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ha_n, hb_n⟩
    set P : ℝ := ∏ k ∈ Finset.range n, Real.cos (φ / 2 ^ (k + 1))
    have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ cos_div_two_pow_pos hφ (k + 1)
    have hhalf_sq : (1 + Real.cos (φ / 2 ^ n)) / 2 = Real.cos (φ / 2 ^ (n + 1)) ^ 2 := by
      have harg : φ / 2 ^ n = 2 * (φ / 2 ^ (n + 1)) := by rw [pow_succ]; ring
      rw [Real.cos_sq, ← harg]; ring
    have ha_succ :
        ((borchardtSeq (Real.cos φ) 1 n).1 + (borchardtSeq (Real.cos φ) 1 n).2) / 2 =
          P * Real.cos (φ / 2 ^ (n + 1)) ^ 2 := by
      rw [ha_n, hb_n]
      calc
        (P * Real.cos (φ / 2 ^ n) + P) / 2 = P * ((1 + Real.cos (φ / 2 ^ n)) / 2) := by ring
        _ = P * Real.cos (φ / 2 ^ (n + 1)) ^ 2 := by rw [hhalf_sq]
    rw [borchardtSeq_succ]
    dsimp only
    rw [ha_succ, hb_n, Finset.prod_range_succ]
    refine ⟨by ring, ?_⟩
    have hprod : P * Real.cos (φ / 2 ^ (n + 1)) ^ 2 * P = (P * Real.cos (φ / 2 ^ (n + 1))) ^ 2 := by
      ring
    rw [hprod, Real.sqrt_sq (mul_pos hP_pos (cos_div_two_pow_pos hφ (n + 1))).le]

private lemma prod_cos_half_powers_mul_sin (φ : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n * Real.sin (φ / 2 ^ n) *
        (∏ k ∈ Finset.range n, Real.cos (φ / 2 ^ (k + 1))) =
      Real.sin φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    have hdouble :
        (2 : ℝ) ^ (n + 1) * Real.sin (φ / 2 ^ (n + 1)) *
            (∏ k ∈ Finset.range n, Real.cos (φ / 2 ^ (k + 1))) *
            Real.cos (φ / 2 ^ (n + 1)) =
          (2 : ℝ) ^ n * (2 * Real.sin (φ / 2 ^ (n + 1)) * Real.cos (φ / 2 ^ (n + 1))) *
            (∏ k ∈ Finset.range n, Real.cos (φ / 2 ^ (k + 1))) := by
      rw [pow_succ]; ring
    have harg : 2 * (φ / 2 ^ (n + 1)) = φ / 2 ^ n := by rw [pow_succ]; ring
    rw [hdouble, ← Real.sin_two_mul, harg, ih]

/-- Acton's inverse tangent evaluation via Borchardt's sequence: for every $x \in \mathbb{R}$,
starting Borchardt's iteration at $(a_0, b_0) = (1 / \sqrt{1 + x^2}, 1)$ yields
$\lim_{n \to \infty} \frac{x}{a_n \sqrt{1 + x^2}} = \arctan x$. -/
theorem tendsto_arctan_borchardtSeq (x : ℝ) :
    Tendsto
      (fun n ↦ x / ((borchardtSeq (1 / √(1 + x ^ 2)) 1 n).1 * √(1 + x ^ 2)))
      atTop (𝓝 (Real.arctan x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.arctan_zero]
  · set φ := Real.arctan x
    have hφ_mem : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo x
    have hφ_ne : φ ≠ 0 := by rwa [ne_eq, Real.arctan_eq_zero_iff]
    have h_term :
        ∀ n : ℕ,
          x / ((borchardtSeq (1 / √(1 + x ^ 2)) 1 n).1 * √(1 + x ^ 2)) =
            (Real.sinc (φ / 2 ^ n) / Real.cos (φ / 2 ^ n)) * φ := by
      intro n
      rw [← Real.cos_arctan x, (borchardtSeq_cos_closed_form hφ_mem n).1]
      have htel := prod_cos_half_powers_mul_sin φ n
      set P : ℝ := ∏ k ∈ Finset.range n, Real.cos (φ / 2 ^ (k + 1))
      have htelP : (2 : ℝ) ^ n * Real.sin (φ / 2 ^ n) * P = Real.sin φ := htel
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have harg_ne : φ / 2 ^ n ≠ 0 := div_ne_zero hφ_ne h2n_ne
      rw [Real.sinc_of_ne_zero harg_ne]
      have hsq_ne : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hx_eq : x = ((2 : ℝ) ^ n * Real.sin (φ / 2 ^ n) * P) * √(1 + x ^ 2) := by
        rw [htelP, Real.sin_arctan x]
        field_simp
      have hsin_φ_ne : Real.sin φ ≠ 0 := by rwa [ne_eq, Real.sin_arctan_eq_zero]
      have hP_ne : P ≠ 0 := fun h0 ↦ hsin_φ_ne (by rw [← htelP, h0, mul_zero])
      have hcos_n_ne : Real.cos (φ / 2 ^ n) ≠ 0 := (cos_div_two_pow_pos hφ_mem n).ne'
      calc
        x / ((P * Real.cos (φ / 2 ^ n)) * √(1 + x ^ 2))
          = (((2 : ℝ) ^ n * Real.sin (φ / 2 ^ n) * P) * √(1 + x ^ 2)) /
              ((P * Real.cos (φ / 2 ^ n)) * √(1 + x ^ 2)) := by rw [← hx_eq]
        _ = (Real.sin (φ / 2 ^ n) / (φ / 2 ^ n) / Real.cos (φ / 2 ^ n)) * φ := by
          field_simp
    simp_rw [h_term]
    have ht_zero : Tendsto (fun n : ℕ ↦ φ / 2 ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul φ
    have ht_sinc : Tendsto (fun n : ℕ ↦ Real.sinc (φ / 2 ^ n)) atTop (𝓝 1) := by
      rw [← Real.sinc_zero]
      exact (Real.continuous_sinc.tendsto 0).comp ht_zero
    have ht_cos : Tendsto (fun n : ℕ ↦ Real.cos (φ / 2 ^ n)) atTop (𝓝 1) := by
      rw [← Real.cos_zero]
      exact (Real.continuous_cos.tendsto 0).comp ht_zero
    have ht_quot :
        Tendsto (fun n : ℕ ↦ Real.sinc (φ / 2 ^ n) / Real.cos (φ / 2 ^ n)) atTop (𝓝 1) := by
      have hq := Tendsto.div ht_sinc ht_cos one_ne_zero
      rwa [div_one] at hq
    have ht_mul := ht_quot.mul_const φ
    rwa [one_mul] at ht_mul

/-- When the standard AGM sequence `realAgmSeq` is substituted for Borchardt's sequence at
$x = \sqrt{3}$, the sequence $\frac{\sqrt{3}}{a_n \sqrt{1 + (\sqrt{3})^2}}$ for
$(a_n, b_n) = \mathrm{AGM}_{\mathbb{R}}(1 / \sqrt{1 + (\sqrt{3})^2}, 1)$ does not converge to
$\arctan \sqrt{3}$. -/
theorem not_tendsto_arctan_realAgmSeq_sqrt_three :
    ¬Tendsto
      (fun n ↦ √3 / ((realAgmSeq (1 / √(1 + (√3) ^ 2)) 1 n).1 * √(1 + (√3) ^ 2)))
      atTop (𝓝 (Real.arctan (√3))) := by
  intro h_tendsto
  have hsq3 : √(1 + (√3) ^ 2) = 2 := by
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
    have h4 : (1 + 3 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq zero_le_two]
  rw [hsq3, Real.arctan_sqrt_three] at h_tendsto
  have hm_pos : 0 < realAgm (1 / 2) 1 := realAgm_pos (by norm_num) zero_lt_one
  have hm_le : realAgm (1 / 2) 1 ≤ 3 / 4 := by
    have hb := (realAgm_bounds_succ (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one 0).2
    rw [realAgmSeq_fst_succ, realAgmSeq_fst_zero, realAgmSeq_snd_zero] at hb
    linarith
  have h_actual :
      Tendsto (fun n ↦ √3 / ((realAgmSeq (1 / 2) 1 n).1 * 2))
        atTop (𝓝 (√3 / (realAgm (1 / 2) 1 * 2))) := by
    refine tendsto_const_nhds.div ?_ (mul_ne_zero hm_pos.ne' two_ne_zero)
    exact (tendsto_fst_realAgmSeq (by norm_num) zero_lt_one).mul_const 2
  have heq : √3 / (realAgm (1 / 2) 1 * 2) = Real.pi / 3 :=
    tendsto_nhds_unique h_actual h_tendsto
  have hlow : 2 * √3 / 3 ≤ √3 / (realAgm (1 / 2) 1 * 2) := by
    have h1 : √3 / (3 / 2 : ℝ) ≤ √3 / (realAgm (1 / 2) 1 * 2) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (by positivity) (by linarith)
    linarith
  have hsqrt3_gt : (17 / 10 : ℝ) < √3 := by
    have hsq : (17 / 10 : ℝ) ^ 2 < 3 := by norm_num
    have h17 : (17 / 10 : ℝ) = √((17 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [h17]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hpi_lt : Real.pi / 3 < 2 * √3 / 3 := by linarith [Real.pi_lt_d2]
  linarith

end Papers.arxiv_2501_00577
