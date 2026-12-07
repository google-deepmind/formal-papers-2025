module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators

/-!
# Core Definitions for Monochromatic $\{x+y, xy\}$ Bounds

This module introduces the basic intervals, averages, difference operators, local $U^1$-norms,
and coprimality defect used throughout the formalization of Green and Sawhney's double-exponential
bound for monochromatic configurations $\{x+y, xy\}$.

## Main declarations

* `intervalIcc`, `dyadicInterval`: finite intervals $[N] = \{1, \dots, N\}$ and $[X, 2X) \cap \N$.
* `IsOneBounded`, `IsNonnegOneBounded`: $1$-boundedness and non-negative $1$-boundedness.
* `unifAvg`, `logAvg`, `harmonicSum`: uniform averages, logarithmic averages, and harmonic sums.
* `diffOp`, `diffOpScaled`: multiplicative difference operators $\Delta_{(h,h')}$ and
  $\Delta_{\lambda(h,h')}$.
* `u1LogNormSq`, `u1LogNorm`, `u1NormSq`, `u1Norm`: logarithmic and uniform local $U^1$ norms
  along progressions.
* `coprimeDefect`: pairwise coprimality defect $\gamma(\mathcal{N})$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Section 1.2 & Section 1.4: `intervalIcc`, `dyadicInterval`,
  `IsOneBounded`, `IsNonnegOneBounded`, `unifAvg`, `logAvg`, `diffOp`, `diffOpScaled`.
* Section 2: `u1LogNormSq`, `u1LogNorm`, `u1NormSq`, `u1Norm`, together
  with the difference-operator identities `\label{log-u1-def}` and `\label{non-log-u1-def}`.
* Section 5.1: `coprimeDefect` ($\gamma(\mathcal{N})$).
* Appendix A: `harmonicSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Intervals, Boundedness, and Harmonic Sums -/

/-- The discrete integer interval $[N] = \{1, \dots, N\}$. -/
def intervalIcc (N : ℕ) : Finset ℕ := Finset.Icc 1 N

/-- Definitional equality for `intervalIcc`. -/
theorem intervalIcc_def (N : ℕ) : intervalIcc N = Finset.Icc 1 N := rfl

/-- Membership characterization for `intervalIcc`. -/
@[simp, grind =]
theorem mem_intervalIcc {N n : ℕ} : n ∈ intervalIcc N ↔ 1 ≤ n ∧ n ≤ N :=
  Finset.mem_Icc

/-- Cardinality of `intervalIcc N`. -/
@[simp]
theorem card_intervalIcc (N : ℕ) : (intervalIcc N).card = N := by
  simp [intervalIcc]

/-- `intervalIcc N` is nonempty iff `1 ≤ N`. -/
theorem intervalIcc_nonempty_iff {N : ℕ} : (intervalIcc N).Nonempty ↔ 1 ≤ N := by
  simp [intervalIcc, Finset.nonempty_Icc]

/-- The dyadic natural-number interval $\{n \in \mathbb{N} : X \le n < 2X\}$. -/
noncomputable def dyadicInterval (X : ℝ) : Finset ℕ := Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊

/-- Definitional equality for `dyadicInterval`. -/
theorem dyadicInterval_def (X : ℝ) : dyadicInterval X = Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊ := rfl

/-- Membership characterization for `dyadicInterval`. -/
theorem mem_dyadicInterval {X : ℝ} {n : ℕ} :
    n ∈ dyadicInterval X ↔ X ≤ (n : ℝ) ∧ (n : ℝ) < 2 * X := by
  rw [dyadicInterval_def, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

/-- A function $f : \mathbb{Z} \to \mathbb{C}$ is $1$-bounded if $\|f(n)\| \le 1$ for all $n$. -/
def IsOneBounded (f : ℤ → ℂ) : Prop := ∀ n : ℤ, ‖f n‖ ≤ 1

/-- Unfolding lemma for `IsOneBounded`. -/
@[simp, grind =]
theorem isOneBounded_iff {f : ℤ → ℂ} : IsOneBounded f ↔ ∀ n : ℤ, ‖f n‖ ≤ 1 := Iff.rfl

/-- A function $f : \mathbb{Z} \to \mathbb{C}$ is non-negative $1$-bounded if $f(n) \in [0, 1]$
for every $n \in \mathbb{Z}$. -/
def IsNonnegOneBounded (f : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, (f n).im = 0 ∧ 0 ≤ (f n).re ∧ (f n).re ≤ 1

/-- Unfolding lemma for `IsNonnegOneBounded`. -/
@[simp, grind =]
theorem isNonnegOneBounded_iff {f : ℤ → ℂ} :
    IsNonnegOneBounded f ↔ ∀ n : ℤ, (f n).im = 0 ∧ 0 ≤ (f n).re ∧ (f n).re ≤ 1 := Iff.rfl

/-- Non-negative $1$-bounded functions are $1$-bounded. -/
theorem IsNonnegOneBounded.isOneBounded {f : ℤ → ℂ} (hf : IsNonnegOneBounded f) :
    IsOneBounded f := by
  intro n
  obtain ⟨him, hlo, hhi⟩ := hf n
  have hnorm : ‖f n‖ = (f n).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hlo]
  linarith

/-- Indicator of a subset $A \subseteq \mathbb{N}$ viewed on $\mathbb{Z}$ (vanishing on
$n \le 0$). -/
def posIndicator (A : ℕ → Prop) [DecidablePred A] (n : ℤ) : ℂ :=
  if 1 ≤ n ∧ A n.toNat then 1 else 0

/-- Evaluation of `posIndicator` on a positive integer cast. -/
@[simp]
theorem posIndicator_natCast {A : ℕ → Prop} [DecidablePred A] {n : ℕ} (hn : 1 ≤ n) :
    posIndicator A (n : ℤ) = if A n then 1 else 0 := by
  simp [posIndicator, hn]

/-- `posIndicator` is non-negative $1$-bounded. -/
theorem isNonnegOneBounded_posIndicator (A : ℕ → Prop) [DecidablePred A] :
    IsNonnegOneBounded (posIndicator A) := by
  intro n
  unfold posIndicator
  split_ifs <;> simp

/-- Shifted $1$-bounded functions remain $1$-bounded. -/
theorem IsOneBounded.shift {f : ℤ → ℂ} (hf : IsOneBounded f) (a : ℤ) :
    IsOneBounded (fun n ↦ f (n + a)) := fun n ↦ hf (n + a)

/-- Scaled $1$-bounded functions remain $1$-bounded. -/
theorem IsOneBounded.comp_mul {f : ℤ → ℂ} (hf : IsOneBounded f) (b : ℤ) :
    IsOneBounded (fun n ↦ f (b * n)) := fun n ↦ hf (b * n)

/-- Conjugate of a $1$-bounded function is $1$-bounded. -/
theorem IsOneBounded.conj {f : ℤ → ℂ} (hf : IsOneBounded f) :
    IsOneBounded (fun n ↦ starRingEnd ℂ (f n)) := fun n ↦ by
  simpa using hf n

/-- Product of two $1$-bounded functions is $1$-bounded. -/
theorem IsOneBounded.mul {f g : ℤ → ℂ} (hf : IsOneBounded f) (hg : IsOneBounded g) :
    IsOneBounded (fun n ↦ f n * g n) := fun n ↦ by
  rw [norm_mul]
  calc ‖f n‖ * ‖g n‖ ≤ 1 * ‖g n‖ := mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _)
    _ ≤ 1 := by simpa using hg n

/-- The harmonic sum $H_m = \sum_{1 \le n \le m} 1/n$ for $m \in \mathbb{R}$. -/
noncomputable def harmonicSum (m : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊m⌋₊, ((n : ℝ)⁻¹)

/-- Definitional equality for `harmonicSum`. -/
theorem harmonicSum_def (m : ℝ) :
    harmonicSum m = ∑ n ∈ Finset.Icc 1 ⌊m⌋₊, ((n : ℝ)⁻¹) := rfl

/-- `harmonicSum` is non-negative. -/
theorem harmonicSum_nonneg (m : ℝ) : 0 ≤ harmonicSum m :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `harmonicSum` is monotone on $\mathbb{R}$. -/
theorem harmonicSum_mono {a b : ℝ} (hab : a ≤ b) : harmonicSum a ≤ harmonicSum b := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hab)

/-- `harmonicSum` is strictly positive for $m \ge 1$. -/
theorem harmonicSum_pos {m : ℝ} (hm : 1 ≤ m) : 0 < harmonicSum m := by
  refine Finset.sum_pos (fun n hn ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hm⟩⟩
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  positivity

/-! ### 2. Uniform and Logarithmic Averages -/

/-- The uniform average $\mathbb{E}_{x \in S} f(x) = \frac{1}{|S|} \sum_{x \in S} f(x)$. -/
noncomputable def unifAvg {α : Type*} (S : Finset α) (f : α → ℂ) : ℂ :=
  ((S.card : ℂ)⁻¹) * ∑ x ∈ S, f x

/-- Definitional equality for `unifAvg`. -/
theorem unifAvg_def {α : Type*} (S : Finset α) (f : α → ℂ) :
    unifAvg S f = ((S.card : ℂ)⁻¹) * ∑ x ∈ S, f x := rfl

/-- Pointwise evaluation of `unifAvg` over an empty finset. -/
@[simp]
theorem unifAvg_empty {α : Type*} (f : α → ℂ) : unifAvg (∅ : Finset α) f = 0 := by
  simp [unifAvg]

/-- Norm bound for `unifAvg`: if $\|f(x)\| \le C$ for $x \in S$, then
$\|\mathbb{E}_{x \in S} f(x)\| \le C$ (for $C \ge 0$). -/
theorem norm_unifAvg_le {α : Type*} (S : Finset α) (f : α → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ C) : ‖unifAvg S f‖ ≤ C := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero] at hS
    simpa [hS] using hC
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  rw [unifAvg_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (S.card : ℝ)⁻¹ * ‖∑ x ∈ S, f x‖
        ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ := by
          gcongr; exact norm_sum_le _ _
    _ ≤ (S.card : ℝ)⁻¹ * ∑ _x ∈ S, C := by
          gcongr with x hx; exact hf x hx
    _ = C := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]

/-- Real part of the uniform average of a real-valued function coerced to `ℂ`. -/
theorem unifAvg_ofReal_re {α : Type*} (S : Finset α) (f : α → ℝ) :
    (unifAvg S (fun x ↦ (f x : ℂ))).re = (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x := by
  rw [unifAvg_def]
  have h : ((S.card : ℂ)⁻¹) * ∑ x ∈ S, (f x : ℂ) =
      (((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- Pulling out a scalar multiplier from `unifAvg`. -/
theorem unifAvg_const_mul {α : Type*} (S : Finset α) (c : ℂ) (g : α → ℂ) :
    unifAvg S (fun x ↦ c * g x) = c * unifAvg S g := by
  rw [unifAvg_def, unifAvg_def, ← Finset.mul_sum]; ring

/-- The logarithmic average
$\mathbb{E}_{n \in \mathcal{N}}^{\log} f(n) = \frac{\sum_{n \in \mathcal{N}} f(n)/n}
{\sum_{n \in \mathcal{N}} 1/n}$. -/
noncomputable def logAvg (S : Finset ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ S, f n / (n : ℂ)) / (∑ n ∈ S, ((n : ℂ)⁻¹))

/-- Definitional equality for `logAvg`. -/
theorem logAvg_def (S : Finset ℕ) (f : ℕ → ℂ) :
    logAvg S f = (∑ n ∈ S, f n / (n : ℂ)) / (∑ n ∈ S, ((n : ℂ)⁻¹)) := rfl

/-- Logarithmic average of an empty finset is `0`. -/
@[simp]
theorem logAvg_empty (f : ℕ → ℂ) : logAvg ∅ f = 0 := by
  simp [logAvg]

/-- Norm bound for `logAvg` on positive integer finsets. -/
theorem norm_logAvg_le (S : Finset ℕ) (hSpos : ∀ n ∈ S, 1 ≤ n) (f : ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n ∈ S, ‖f n‖ ≤ C) : ‖logAvg S f‖ ≤ C := by
  by_cases hS : S = ∅
  · simpa [hS] using hC
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  set D : ℝ := ∑ n ∈ S, ((n : ℝ)⁻¹)
  have hD_pos : 0 < D := by
    refine Finset.sum_pos (fun n hn ↦ ?_) hne
    have hn1 : 1 ≤ n := hSpos n hn
    positivity
  have hden : ∑ n ∈ S, ((n : ℂ)⁻¹) = (D : ℂ) := by
    dsimp [D]; push_cast; rfl
  rw [logAvg_def, hden, norm_div, Complex.norm_real, Real.norm_of_nonneg hD_pos.le,
    div_le_iff₀ hD_pos]
  calc
    ‖∑ n ∈ S, f n / (n : ℂ)‖
        ≤ ∑ n ∈ S, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ S, ‖f n‖ / (n : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_div, Complex.norm_natCast]
    _ ≤ ∑ n ∈ S, C / (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact div_le_div_of_nonneg_right (hf n hn) (Nat.cast_nonneg n)
    _ = C * D := by
          dsimp [D]; simp_rw [div_eq_mul_inv, Finset.mul_sum]

/-- Linearity of `logAvg` in the function argument. -/
theorem logAvg_add (S : Finset ℕ) (f g : ℕ → ℂ) :
    logAvg S (fun n ↦ f n + g n) = logAvg S f + logAvg S g := by
  simp only [logAvg_def, add_div, Finset.sum_add_distrib]

/-- Linearity of `logAvg` under subtraction. -/
theorem logAvg_sub (S : Finset ℕ) (f g : ℕ → ℂ) :
    logAvg S (fun n ↦ f n - g n) = logAvg S f - logAvg S g := by
  simp only [logAvg_def, sub_div, Finset.sum_sub_distrib]

/-- Pulling out a scalar multiplier from `logAvg`. -/
theorem logAvg_const_mul (S : Finset ℕ) (c : ℂ) (f : ℕ → ℂ) :
    logAvg S (fun n ↦ c * f n) = c * logAvg S f := by
  simp only [logAvg_def, mul_div_assoc, ← Finset.mul_sum]

/-- Constant functions have `logAvg` equal to the constant on nonempty positive finsets. -/
theorem logAvg_const {S : Finset ℕ} (hSne : S.Nonempty) (hSpos : ∀ n ∈ S, 1 ≤ n) (c : ℂ) :
    logAvg S (fun _ ↦ c) = c := by
  have hD : ∑ n ∈ S, ((n : ℝ)⁻¹) ≠ 0 := by
    refine ne_of_gt (Finset.sum_pos (fun n hn ↦ ?_) hSne)
    have hn1 : 1 ≤ n := hSpos n hn
    positivity
  have hDC : (∑ n ∈ S, ((n : ℂ)⁻¹)) ≠ 0 := by
    have : (∑ n ∈ S, ((n : ℂ)⁻¹)) = ((∑ n ∈ S, ((n : ℝ)⁻¹) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hD
  rw [logAvg_def]
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  rw [mul_inv_cancel_right₀ hDC]

/-- Real part of `logAvg` of a real-valued function on a positive finset. -/
theorem logAvg_ofReal (S : Finset ℕ) (f : ℕ → ℝ) :
    logAvg S (fun n ↦ (f n : ℂ)) =
      (((∑ n ∈ S, f n / (n : ℝ)) / (∑ n ∈ S, ((n : ℝ)⁻¹)) : ℝ) : ℂ) := by
  rw [logAvg_def]
  push_cast
  rfl

/-- Non-negativity of `logAvg` of a non-negative real function. -/
theorem logAvg_ofReal_re_nonneg (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ S, 0 ≤ f n) :
    0 ≤ (logAvg S (fun n ↦ (f n : ℂ))).re := by
  rw [logAvg_ofReal, Complex.ofReal_re]
  refine div_nonneg (Finset.sum_nonneg fun n hn ↦ div_nonneg (hf n hn) (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun n _ ↦ by positivity)

/-- Interchange of two logarithmic averages. -/
theorem logAvg_comm (S T : Finset ℕ) (g : ℕ → ℕ → ℂ) :
    logAvg S (fun p ↦ logAvg T (fun q ↦ g p q)) =
      logAvg T (fun q ↦ logAvg S (fun p ↦ g p q)) := by
  simp only [logAvg_def, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Cauchy--Schwarz inequality for `logAvg`:
$|\mathbb{E}_{n \in S}^{\log} f(n) g(n)|^2 \le
(\mathbb{E}_{n \in S}^{\log} |f(n)|^2)(\mathbb{E}_{n \in S}^{\log} |g(n)|^2)$. -/
theorem norm_logAvg_mul_sq_le (S : Finset ℕ) (hSpos : ∀ n ∈ S, 1 ≤ n) (f g : ℕ → ℂ) :
    ‖logAvg S (fun n ↦ f n * g n)‖ ^ 2 ≤
      (logAvg S (fun n ↦ ((‖f n‖ ^ 2 : ℝ) : ℂ))).re *
        (logAvg S (fun n ↦ ((‖g n‖ ^ 2 : ℝ) : ℂ))).re := by
  by_cases hS : S = ∅
  · simp [hS]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  set D : ℝ := ∑ n ∈ S, ((n : ℝ)⁻¹)
  have hD : 0 < D := Finset.sum_pos (fun n hn ↦ by have := hSpos n hn; positivity) hne
  have hden : ∑ n ∈ S, ((n : ℂ)⁻¹) = (D : ℂ) := by dsimp [D]; push_cast; rfl
  have hL : ‖logAvg S (fun n ↦ f n * g n)‖ ^ 2 ≤
      (∑ n ∈ S, ‖f n‖ * ‖g n‖ / (n : ℝ)) ^ 2 / D ^ 2 := by
    rw [logAvg_def, hden, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le, div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
    have htri : ‖∑ n ∈ S, f n * g n / (n : ℂ)‖ ≤ ∑ n ∈ S, ‖f n‖ * ‖g n‖ / (n : ℝ) := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [norm_div, norm_mul, Complex.norm_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ n ∈ S, ‖f n‖ * ‖g n‖ / (n : ℝ)) ^ 2 ≤
      (∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ)) * (∑ n ∈ S, ‖g n‖ ^ 2 / (n : ℝ)) := by
    have hrewrite : (∑ n ∈ S, ‖f n‖ * ‖g n‖ / (n : ℝ)) =
        ∑ n ∈ S, (‖f n‖ / Real.sqrt (n : ℝ)) * (‖g n‖ / Real.sqrt (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have hsq1 : (∑ n ∈ S, (‖f n‖ / Real.sqrt (n : ℝ)) ^ 2) =
        ∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hsq2 : (∑ n ∈ S, (‖g n‖ / Real.sqrt (n : ℝ)) ^ 2) =
        ∑ n ∈ S, ‖g n‖ ^ 2 / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hrewrite, ← hsq1, ← hsq2]
    exact Finset.sum_mul_sq_le_sq_mul_sq S (fun n ↦ ‖f n‖ / Real.sqrt (n : ℝ))
      (fun n ↦ ‖g n‖ / Real.sqrt (n : ℝ))
  calc
    ‖logAvg S (fun n ↦ f n * g n)‖ ^ 2
        ≤ (∑ n ∈ S, ‖f n‖ * ‖g n‖ / (n : ℝ)) ^ 2 / D ^ 2 := hL
    _ ≤ ((∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ)) * (∑ n ∈ S, ‖g n‖ ^ 2 / (n : ℝ))) / D ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg D)
    _ = ((∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ)) / D) * ((∑ n ∈ S, ‖g n‖ ^ 2 / (n : ℝ)) / D) := by ring
    _ = (logAvg S (fun n ↦ ((‖f n‖ ^ 2 : ℝ) : ℂ))).re *
          (logAvg S (fun n ↦ ((‖g n‖ ^ 2 : ℝ) : ℂ))).re := by
          rw [logAvg_ofReal, logAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re]

/-- Cauchy--Schwarz inequality for `unifAvg`:
$|\mathbb{E}_{x \in S} f(x) g(x)|^2 \le
(\mathbb{E}_{x \in S} |f(x)|^2)(\mathbb{E}_{x \in S} |g(x)|^2)$. -/
theorem norm_unifAvg_mul_sq_le {α : Type*} (S : Finset α) (f g : α → ℂ) :
    ‖unifAvg S (fun x ↦ f x * g x)‖ ^ 2 ≤
      (unifAvg S (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ))).re *
        (unifAvg S (fun x ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ))).re := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero] at hS
    simp [hS]
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have htri : ‖unifAvg S (fun x ↦ f x * g x)‖ ^ 2 ≤
      ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ * ‖g x‖) ^ 2 := by
    rw [unifAvg_def, norm_mul, norm_inv, Complex.norm_natCast]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    gcongr
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun x _ ↦ norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖)
  have hre : ∀ h : α → ℝ,
      (unifAvg S (fun x ↦ (h x : ℂ))).re = (S.card : ℝ)⁻¹ * ∑ x ∈ S, h x := fun h ↦ by
    rw [unifAvg_def]
    have : ((S.card : ℂ)⁻¹) * ∑ x ∈ S, (h x : ℂ) =
        (((S.card : ℝ)⁻¹ * ∑ x ∈ S, h x : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre, hre]
  calc
    ‖unifAvg S (fun x ↦ f x * g x)‖ ^ 2
        ≤ ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ * ‖g x‖) ^ 2 := htri
    _ = ((S.card : ℝ)⁻¹) ^ 2 * (∑ x ∈ S, ‖f x‖ * ‖g x‖) ^ 2 := mul_pow _ _ _
    _ ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((∑ x ∈ S, ‖f x‖ ^ 2) * ∑ x ∈ S, ‖g x‖ ^ 2) := by gcongr
    _ = ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ ^ 2) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖g x‖ ^ 2) := by
          ring

/-- Uniform Fubini interchange for `unifAvg` over a product finset. -/
theorem unifAvg_product {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℂ) :
    unifAvg (S ×ˢ T) (fun p ↦ f p.1 p.2) = unifAvg S (fun a ↦ unifAvg T (fun b ↦ f a b)) := by
  simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, mul_inv,
    Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-! ### 3. Difference Operators and Local $U^1$-Norms -/

/-- Multiplicative difference operator $\Delta_{(h,h')} f(x) = f(x+h)\overline{f(x+h')}$. -/
def diffOp (h h' : ℤ) (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  f (x + h) * starRingEnd ℂ (f (x + h'))

/-- Definitional equality for `diffOp`. -/
theorem diffOp_def (h h' : ℤ) (f : ℤ → ℂ) (x : ℤ) :
    diffOp h h' f x = f (x + h) * starRingEnd ℂ (f (x + h')) := rfl

/-- Scaled difference operator $\Delta_{\lambda(h,h')} f = \Delta_{(\lambda h, \lambda h')} f$. -/
def diffOpScaled (lam h h' : ℤ) (f : ℤ → ℂ) : ℤ → ℂ :=
  diffOp (lam * h) (lam * h') f

/-- Pointwise evaluation of `diffOpScaled`. -/
@[simp]
theorem diffOpScaled_apply (lam h h' : ℤ) (f : ℤ → ℂ) (x : ℤ) :
    diffOpScaled lam h h' f x = f (x + lam * h) * starRingEnd ℂ (f (x + lam * h')) := rfl

/-- Difference operators preserve $1$-boundedness. -/
theorem IsOneBounded.diffOp {f : ℤ → ℂ} (hf : IsOneBounded f) (h h' : ℤ) :
    IsOneBounded (diffOp h h' f) :=
  (hf.shift h).mul ((hf.shift h').conj)

/-- Scaled difference operators preserve $1$-boundedness. -/
theorem IsOneBounded.diffOpScaled {f : ℤ → ℂ} (hf : IsOneBounded f) (lam h h' : ℤ) :
    IsOneBounded (diffOpScaled lam h h' f) :=
  hf.diffOp (lam * h) (lam * h')

/-- The squared logarithmic local norm
$\|f\|_{U^1_{\log}[N; q, H]}^2 = \mathbb{E}_{n \in [N]}^{\log}
\bigl|\mathbb{E}_{h \in [H]} f(n + hq)\bigr|^2$. -/
noncomputable def u1LogNormSq (N q H : ℕ) (f : ℤ → ℂ) : ℝ :=
  (logAvg (intervalIcc N) (fun n ↦
    ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))).re

/-- Definitional equality for `u1LogNormSq`. -/
theorem u1LogNormSq_def (N q H : ℕ) (f : ℤ → ℂ) :
    u1LogNormSq N q H f =
      (logAvg (intervalIcc N) (fun n ↦
        ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))).re := rfl

/-- The logarithmic local norm $\|f\|_{U^1_{\log}[N; q, H]}$. -/
noncomputable def u1LogNorm (N q H : ℕ) (f : ℤ → ℂ) : ℝ :=
  Real.sqrt (u1LogNormSq N q H f)

/-- Definitional equality for `u1LogNorm`. -/
theorem u1LogNorm_def (N q H : ℕ) (f : ℤ → ℂ) :
    u1LogNorm N q H f = Real.sqrt (u1LogNormSq N q H f) := rfl

/-- `u1LogNormSq` is non-negative. -/
theorem u1LogNormSq_nonneg (N q H : ℕ) (f : ℤ → ℂ) : 0 ≤ u1LogNormSq N q H f :=
  logAvg_ofReal_re_nonneg _ _ fun _ _ ↦ sq_nonneg _

/-- `u1LogNorm` is non-negative. -/
theorem u1LogNorm_nonneg (N q H : ℕ) (f : ℤ → ℂ) : 0 ≤ u1LogNorm N q H f :=
  Real.sqrt_nonneg _

/-- Squaring `u1LogNorm` recovers `u1LogNormSq`. -/
@[simp]
theorem u1LogNorm_sq (N q H : ℕ) (f : ℤ → ℂ) :
    u1LogNorm N q H f ^ 2 = u1LogNormSq N q H f :=
  Real.sq_sqrt (u1LogNormSq_nonneg N q H f)

/-- `u1LogNorm` of a $1$-bounded function is at most $1$. -/
theorem u1LogNorm_le_one {f : ℤ → ℂ} (hf : IsOneBounded f) (N q H : ℕ) :
    u1LogNorm N q H f ≤ 1 := by
  rw [u1LogNorm_def, Real.sqrt_le_one, u1LogNormSq_def]
  have h1 : ∀ n ∈ intervalIcc N,
      ‖((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    intro n _
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have havg : ‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ≤ 1 :=
      norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ hf _
    nlinarith [norm_nonneg (unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h)))]
  have hlog : ‖logAvg (intervalIcc N) (fun n ↦
      ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 :=
    norm_logAvg_le _ (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one h1
  exact (Complex.re_le_norm _).trans hlog

/-- Expansion of `u1LogNormSq` in terms of `diffOpScaled`:
$\|f\|_{U^1_{\log}[N; q, H]}^2 = \mathbb{E}_{n \in [N]}^{\log} \mathbb{E}_{h,h' \in [H]}
\Delta_{q(h,h')} f(n)$. -/
theorem u1LogNormSq_eq_diffOp (N q H : ℕ) (f : ℤ → ℂ) :
    (u1LogNormSq N q H f : ℂ) =
      logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦ diffOpScaled q p.1 p.2 f n)) := by
  have hpt : ∀ n : ℤ,
      ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ) =
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦ diffOpScaled q p.1 p.2 f n) := by
    intro n
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, map_mul, map_inv₀,
      Complex.conj_natCast, map_sum, Finset.sum_product, mul_inv]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    simp only [diffOpScaled_apply]
  have heq : logAvg (intervalIcc N) (fun n ↦
      ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ)) =
      logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦ diffOpScaled q p.1 p.2 f n)) :=
    congrArg (logAvg (intervalIcc N)) (funext fun n ↦ hpt n)
  rw [u1LogNormSq_def, ← heq, logAvg_ofReal, Complex.ofReal_re]

/-- Triangle inequality for `u1LogNorm`. -/
theorem u1LogNorm_add_le (N q H : ℕ) (f g : ℤ → ℂ) :
    u1LogNorm N q H (fun n ↦ f n + g n) ≤ u1LogNorm N q H f + u1LogNorm N q H g := by
  by_cases hN : N = 0
  · simp [u1LogNorm, u1LogNormSq, intervalIcc, hN]
  have hF_sq : ∀ n : ℤ,
      ‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h) + g (n + (q : ℤ) * h))‖ ≤
        ‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ +
          ‖unifAvg (intervalIcc H) (fun h ↦ g (n + (q : ℤ) * h))‖ := by
    intro n
    have hsplit :
        unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h) + g (n + (q : ℤ) * h)) =
          unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h)) +
            unifAvg (intervalIcc H) (fun h ↦ g (n + (q : ℤ) * h)) := by
      simp [unifAvg_def, Finset.sum_add_distrib, mul_add]
    rw [hsplit]
    exact norm_add_le _ _
  let A : ℕ → ℝ := fun n ↦ ‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖
  let B : ℕ → ℝ := fun n ↦ ‖unifAvg (intervalIcc H) (fun h ↦ g (n + (q : ℤ) * h))‖
  have hmono : u1LogNormSq N q H (fun n ↦ f n + g n) ≤
      (logAvg (intervalIcc N) (fun n ↦ (((A n + B n) ^ 2 : ℝ) : ℂ))).re := by
    rw [u1LogNormSq_def, logAvg_ofReal, logAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact pow_le_pow_left₀ (norm_nonneg _) (hF_sq (n : ℤ)) 2
  have hexp : (logAvg (intervalIcc N) (fun n ↦ (((A n + B n) ^ 2 : ℝ) : ℂ))).re =
      u1LogNorm N q H f ^ 2 + 2 * (logAvg (intervalIcc N) (fun n ↦ ((A n * B n : ℝ) : ℂ))).re +
        u1LogNorm N q H g ^ 2 := by
    simp only [u1LogNorm_sq, u1LogNormSq_def, logAvg_ofReal, Complex.ofReal_re, A, B]
    have hsum : ∑ n ∈ intervalIcc N, (‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ +
        ‖unifAvg (intervalIcc H) (fun h ↦ g (n + (q : ℤ) * h))‖) ^ 2 / (n : ℝ) =
        ∑ n ∈ intervalIcc N, ‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 / (n : ℝ) +
          2 * ∑ n ∈ intervalIcc N, (‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ *
            ‖unifAvg (intervalIcc H) (fun h ↦ g (n + (q : ℤ) * h))‖) / (n : ℝ) +
          ∑ n ∈ intervalIcc N,
            ‖unifAvg (intervalIcc H) (fun h ↦ g (n + (q : ℤ) * h))‖ ^ 2 / (n : ℝ) := by
      simp_rw [add_sq, add_div, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum]
    ring
  have hcs_raw := norm_logAvg_mul_sq_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
    (fun n ↦ (A n : ℂ)) (fun n ↦ (B n : ℂ))
  have hcs : (logAvg (intervalIcc N) (fun n ↦ ((A n * B n : ℝ) : ℂ))).re ≤
      u1LogNorm N q H f * u1LogNorm N q H g := by
    have hre1 : (logAvg (intervalIcc N) (fun n ↦ ((‖(A n : ℂ)‖ ^ 2 : ℝ) : ℂ))).re =
        u1LogNormSq N q H f := by
      refine congrArg Complex.re (congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_))
      simp [A]
    have hre2 : (logAvg (intervalIcc N) (fun n ↦ ((‖(B n : ℂ)‖ ^ 2 : ℝ) : ℂ))).re =
        u1LogNormSq N q H g := by
      refine congrArg Complex.re (congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_))
      simp [B]
    have hnorm : ‖logAvg (intervalIcc N) (fun n ↦ (A n : ℂ) * (B n : ℂ))‖ ^ 2 =
        ((logAvg (intervalIcc N) (fun n ↦ ((A n * B n : ℝ) : ℂ))).re) ^ 2 := by
      have hmul : (fun n ↦ (A n : ℂ) * (B n : ℂ)) = fun n ↦ ((A n * B n : ℝ) : ℂ) := by
        ext n; rw [Complex.ofReal_mul]
      rw [hmul, logAvg_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm, hre1, hre2, ← u1LogNorm_sq N q H f, ← u1LogNorm_sq N q H g] at hcs_raw
    have hAB_nn : 0 ≤ (logAvg (intervalIcc N) (fun n ↦ ((A n * B n : ℝ) : ℂ))).re :=
      logAvg_ofReal_re_nonneg _ _ fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq_le : ((logAvg (intervalIcc N) (fun n ↦ ((A n * B n : ℝ) : ℂ))).re) ^ 2 ≤
        (u1LogNorm N q H f * u1LogNorm N q H g) ^ 2 := by
      nlinarith
    exact le_of_sq_le_sq hsq_le (mul_nonneg (u1LogNorm_nonneg _ _ _ _) (u1LogNorm_nonneg _ _ _ _))
  have hsq : u1LogNorm N q H (fun n ↦ f n + g n) ^ 2 ≤
      (u1LogNorm N q H f + u1LogNorm N q H g) ^ 2 := by
    rw [u1LogNorm_sq]
    nlinarith [hmono, hexp, hcs]
  exact le_of_sq_le_sq hsq (add_nonneg (u1LogNorm_nonneg _ _ _ _) (u1LogNorm_nonneg _ _ _ _))

/-- Reverse triangle inequality for `u1LogNorm`:
$|\|f\|_{U^1_{\log}} - \|g\|_{U^1_{\log}}| \le \|f - g\|_{U^1_{\log}}$. -/
theorem u1LogNorm_sub_ge_sub (N q H : ℕ) (f g : ℤ → ℂ) :
    u1LogNorm N q H f - u1LogNorm N q H g ≤ u1LogNorm N q H (fun n ↦ f n - g n) := by
  have h := u1LogNorm_add_le N q H (fun n ↦ f n - g n) g
  have hfun : (fun n ↦ (f n - g n) + g n) = f := funext fun n ↦ sub_add_cancel _ _
  rw [hfun] at h
  linarith

/-- The squared uniform local norm
$\|f\|_{U^1[N; q, H]}^2 = \mathbb{E}_{n \in [N]}
\bigl|\mathbb{E}_{h \in [H]} f(n + hq)\bigr|^2$. -/
noncomputable def u1NormSq (N q H : ℕ) (f : ℤ → ℂ) : ℝ :=
  (unifAvg (intervalIcc N) (fun n ↦
    ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))).re

/-- Definitional equality for `u1NormSq`. -/
theorem u1NormSq_def (N q H : ℕ) (f : ℤ → ℂ) :
    u1NormSq N q H f =
      (unifAvg (intervalIcc N) (fun n ↦
        ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))).re := rfl

/-- The uniform local norm $\|f\|_{U^1[N; q, H]}$. -/
noncomputable def u1Norm (N q H : ℕ) (f : ℤ → ℂ) : ℝ :=
  Real.sqrt (u1NormSq N q H f)

/-- Definitional equality for `u1Norm`. -/
theorem u1Norm_def (N q H : ℕ) (f : ℤ → ℂ) :
    u1Norm N q H f = Real.sqrt (u1NormSq N q H f) := rfl

/-- `u1NormSq` is non-negative. -/
theorem u1NormSq_nonneg (N q H : ℕ) (f : ℤ → ℂ) : 0 ≤ u1NormSq N q H f := by
  rw [u1NormSq_def, unifAvg_def]
  have hre : ((intervalIcc N).card : ℂ)⁻¹ * ∑ n ∈ intervalIcc N,
      ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ) =
      ((((intervalIcc N).card : ℝ)⁻¹ * ∑ n ∈ intervalIcc N,
        ‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hre, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `u1Norm` is non-negative. -/
theorem u1Norm_nonneg (N q H : ℕ) (f : ℤ → ℂ) : 0 ≤ u1Norm N q H f :=
  Real.sqrt_nonneg _

/-- Squaring `u1Norm` recovers `u1NormSq`. -/
@[simp]
theorem u1Norm_sq (N q H : ℕ) (f : ℤ → ℂ) :
    u1Norm N q H f ^ 2 = u1NormSq N q H f :=
  Real.sq_sqrt (u1NormSq_nonneg N q H f)

/-- Expansion of `u1NormSq` in terms of `diffOpScaled`:
$\|f\|_{U^1[N; q, H]}^2 = \mathbb{E}_{n \in [N]} \mathbb{E}_{h,h' \in [H]}
\Delta_{q(h,h')} f(n)$. -/
theorem u1NormSq_eq_diffOp (N q H : ℕ) (f : ℤ → ℂ) :
    (u1NormSq N q H f : ℂ) =
      unifAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦ diffOpScaled q p.1 p.2 f n)) := by
  have hpt : ∀ n : ℤ,
      ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ) =
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦ diffOpScaled q p.1 p.2 f n) := by
    intro n
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, map_mul, map_inv₀,
      Complex.conj_natCast, map_sum, Finset.sum_product, mul_inv]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    simp only [diffOpScaled_apply]
  have heq : unifAvg (intervalIcc N) (fun n ↦
      ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ)) =
      unifAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦ diffOpScaled q p.1 p.2 f n)) :=
    congrArg (unifAvg (intervalIcc N)) (funext fun n ↦ hpt n)
  have hre : unifAvg (intervalIcc N) (fun n ↦
      ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ)) =
      ((((intervalIcc N).card : ℝ)⁻¹ * ∑ n ∈ intervalIcc N,
        ‖unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ) := by
    rw [unifAvg_def]; push_cast; rfl
  rw [u1NormSq_def, ← heq, hre, Complex.ofReal_re]

/-- Pairwise coprimality defect $\gamma(\mathcal{N}) = \mathbb{E}_{n, n' \in \mathcal{N}}^{\log}
((n, n') - 1)$. -/
noncomputable def coprimeDefect (S : Finset ℕ) : ℝ :=
  (logAvg S (fun n ↦ logAvg S (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ)))).re

/-- Definitional equality for `coprimeDefect`. -/
theorem coprimeDefect_def (S : Finset ℕ) :
    coprimeDefect S =
      (logAvg S (fun n ↦ logAvg S (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ)))).re := rfl

/-- Non-negativity of `coprimeDefect` on sets of positive integers. -/
theorem coprimeDefect_nonneg {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) : 0 ≤ coprimeDefect S := by
  have hinner : ∀ n ∈ S,
      (logAvg S (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ))).re =
        (∑ n' ∈ S, ((Nat.gcd n n' : ℝ) - 1) / (n' : ℝ)) / (∑ n' ∈ S, ((n' : ℝ)⁻¹)) ∧
      0 ≤ (logAvg S (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ))).re := by
    intro n hn
    have heq := logAvg_ofReal S (fun n' ↦ (Nat.gcd n n' : ℝ) - 1)
    have hre : (logAvg S (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ))).re =
        (∑ n' ∈ S, ((Nat.gcd n n' : ℝ) - 1) / (n' : ℝ)) / (∑ n' ∈ S, ((n' : ℝ)⁻¹)) := by
      rw [heq, Complex.ofReal_re]
    refine ⟨hre, ?_⟩
    rw [hre]
    refine div_nonneg (Finset.sum_nonneg fun n' hn' ↦ div_nonneg ?_ (Nat.cast_nonneg n'))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hg : 1 ≤ Nat.gcd n n' := Nat.gcd_pos_of_pos_left n' (hS n hn)
    have : (1 : ℝ) ≤ (Nat.gcd n n' : ℝ) := by exact_mod_cast hg
    linarith
  rw [coprimeDefect_def]
  have hrew : logAvg S (fun n ↦ logAvg S (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ))) =
      logAvg S (fun n ↦
        (((logAvg S (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ))).re : ℝ) : ℂ)) := by
    refine congrArg (logAvg S) (funext fun n ↦ ?_)
    have heq := logAvg_ofReal S (fun n' ↦ (Nat.gcd n n' : ℝ) - 1)
    rw [heq, Complex.ofReal_re]
  rw [hrew]
  exact logAvg_ofReal_re_nonneg S _ fun n hn ↦ (hinner n hn).2

end Papers.arxiv_2511_09365
