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

public import Papers.arxiv_2511_09365.U1NormComparisons

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Averaging Projections and Approximate Orthogonality

This module formalizes Section 6 of Green and Sawhney (`arXiv:2511.09365v2`) under standard Lean
axioms, introducing the averaging projection operators $\Pi_{q,H}$ along arithmetic progressions
and proving their almost-periodicity, preservation of logarithmic local $U^1$-norms, approximate
Pythagoras relation across scales, and maximal-function correlation lower bounds.

## Main declarations

* `proj`: averaging projection $\Pi_{q,H} f(n) = \mathbb{E}_{h,h' \in [H]} f(n + q(h - h'))$,
  with `proj_def`, `proj_apply`, `proj_eq_iter_unifAvg`, `proj_sub`, `IsOneBounded.proj`,
  `IsNonnegOneBounded.proj`, and `proj_re_mono`.
* `almost_per_proj`: almost-periodicity $\|\Pi_{q,H} f(n + qh) - \Pi_{q,H} f(n)\| \le 2|h|/H$.
* `u1LogNorm_proj_sub_le`, `u1LogNorm_sub_proj_le`: $U^1_{\log}$-norm preservation under
  $\Pi_{q,H'}$ for $1 \le H' \le H$.
* `tel_help`: approximate Pythagoras inequality relating $\Pi_{q',H'} f$ and $\Pi_{q,H} f$ when
  $q \mid q'$ and $H' \le H$.
* `maximal`, `avg_max`: maximal-function correlation bound for $\Pi_{q,H} f \cdot g$ and its
  linearized averaging corollary.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 6:
* `\label{proj-def}`: `proj`, `proj_def`, `proj_apply`, `proj_eq_iter_unifAvg`.
* `\label{almost-per-proj}`: `almost_per_proj`.
* `\label{lem:proj-check}`: `u1LogNorm_proj_sub_le`, `u1LogNorm_sub_proj_le`.
* `\label{lem:tel-help}`: `tel_help`.
* `\label{maximal}`: `maximal`.
* `\label{avg-max}`: `avg_max`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 0. Internal Helpers for Uniform and Logarithmic Averages -/

private lemma unifAvg_sub {α : Type*} (S : Finset α) (f g : α → ℂ) :
    unifAvg S (fun x ↦ f x - g x) = unifAvg S f - unifAvg S g := by
  simp only [unifAvg_def, Finset.sum_sub_distrib, mul_sub]

private lemma unifAvg_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (c : ℂ) :
    unifAvg S (fun _ ↦ c) = c := by
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [unifAvg_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

private lemma unifAvg_comm {α β : Type*} (S : Finset α) (T : Finset β) (g : α → β → ℂ) :
    unifAvg S (fun a ↦ unifAvg T (fun b ↦ g a b)) =
      unifAvg T (fun b ↦ unifAvg S (fun a ↦ g a b)) := by
  simp only [unifAvg_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma unifAvg_re {α : Type*} (S : Finset α) (f : α → ℂ) :
    (unifAvg S f).re = (S.card : ℝ)⁻¹ * ∑ x ∈ S, (f x).re := by
  have hcast : ((S.card : ℂ)⁻¹) = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [unifAvg_def, hcast, Complex.re_ofReal_mul, Complex.re_sum]

private lemma unifAvg_im {α : Type*} (S : Finset α) (f : α → ℂ) :
    (unifAvg S f).im = (S.card : ℝ)⁻¹ * ∑ x ∈ S, (f x).im := by
  have hcast : ((S.card : ℂ)⁻¹) = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [unifAvg_def, hcast, Complex.im_ofReal_mul, Complex.im_sum]

private lemma logAvg_re (S : Finset ℕ) (f : ℕ → ℂ) :
    (logAvg S f).re = (∑ n ∈ S, (f n).re / (n : ℝ)) / (∑ n ∈ S, ((n : ℝ)⁻¹)) := by
  set D : ℝ := ∑ n ∈ S, ((n : ℝ)⁻¹)
  have hden : ∑ n ∈ S, ((n : ℂ)⁻¹) = (D : ℂ) := by dsimp [D]; push_cast; rfl
  have hdiv : ∀ z : ℂ, ∀ r : ℝ, (z / (r : ℂ)).re = z.re / r := fun z r ↦ by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, mul_comm,
      div_eq_mul_inv]
  rw [logAvg_def, hden, hdiv, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ hdiv (f n) (n : ℝ)

private lemma logAvg_re_mono (S : Finset ℕ) {f g : ℕ → ℂ}
    (hle : ∀ n ∈ S, (f n).re ≤ (g n).re) :
    (logAvg S f).re ≤ (logAvg S g).re := by
  rw [logAvg_re, logAvg_re]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact div_le_div_of_nonneg_right (hle n hn) (Nat.cast_nonneg n)

private lemma logAvg_re_nonneg (S : Finset ℕ) {f : ℕ → ℂ} (hf : ∀ n ∈ S, 0 ≤ (f n).re) :
    0 ≤ (logAvg S f).re := by
  rw [logAvg_re]
  exact div_nonneg (Finset.sum_nonneg fun n hn ↦ div_nonneg (hf n hn) (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma unifAvg_re_le {α : Type*} {S : Finset α} (hS : S.Nonempty) {f : α → ℂ} {B : ℝ}
    (hle : ∀ x ∈ S, (f x).re ≤ B) : (unifAvg S f).re ≤ B := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [unifAvg_re]
  calc (S.card : ℝ)⁻¹ * ∑ x ∈ S, (f x).re
      ≤ (S.card : ℝ)⁻¹ * ∑ _x ∈ S, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

private lemma norm_sq_le_add_two_mul_norm_sub {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 + 2 * ‖z - w‖ := by
  have hdiff : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le _ _
  have hsum : ‖z‖ + ‖w‖ ≤ 2 := by linarith
  have hprod : (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) ≤ 2 * ‖z - w‖ := by
    rcases le_total 0 (‖z‖ - ‖w‖) with hnn | hneg
    · exact mul_le_mul hsum hdiff hnn (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by positivity)
  nlinarith

private lemma exists_logAvg_shift_bound :
    ∃ C₀ > 0, ∀ {N M : ℕ}, 2 ≤ N → 2 ≤ M → ∀ {g : ℤ → ℂ}, IsOneBounded g →
      ∀ {s : ℤ}, s.natAbs ≤ M →
        ‖logAvg (intervalIcc N) (fun n ↦ g (n : ℤ)) -
            logAvg (intervalIcc N) (fun n ↦ g ((n : ℤ) + s))‖ ≤
          C₀ * Real.log (M : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨C_shift, hC_pos, hshift⟩ := log_avg_shift
  refine ⟨3 * C_shift, by positivity, fun {N M} hN hM {g} hg {s} hs ↦ ?_⟩
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : Real.log 2 ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  by_cases hs0 : s = 0
  · subst hs0
    simp only [add_zero, sub_self, norm_zero]
    have hM_nn : 0 ≤ Real.log (M : ℝ) := hlog2.le.trans hlogM
    positivity
  · have hs_pos : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs0
    have h1_lt : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_s : Real.log (s.natAbs : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hs_pos) (by exact_mod_cast hs)
    have h1add : 1 + Real.log (s.natAbs : ℝ) ≤ 3 * Real.log (M : ℝ) := by linarith
    refine (hshift hN hg hs0).trans ?_
    have hmul : C_shift * (1 + Real.log (s.natAbs : ℝ)) ≤ 3 * C_shift * Real.log (M : ℝ) := by
      nlinarith
    exact div_le_div_of_nonneg_right hmul hlogN.le

/-! ### 1. Averaging Projection Operator and Basic Properties -/

/-- Averaging projection operator
$\Pi_{q,H} f(n) = \mathbb{E}_{h,h' \in [H]} f(n + q(h - h'))$. -/
noncomputable def proj (q H : ℕ) (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  unifAvg (intervalIcc H ×ˢ intervalIcc H)
    (fun p ↦ f (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ))))

/-- Unapplied definitional equality for `proj`. -/
theorem proj_def (q H : ℕ) (f : ℤ → ℂ) :
    proj q H f = fun n ↦
      unifAvg (intervalIcc H ×ˢ intervalIcc H)
        (fun p ↦ f (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) := by
  rfl

/-- Pointwise evaluation of `proj`. -/
@[simp, grind =]
theorem proj_apply (q H : ℕ) (f : ℤ → ℂ) (n : ℤ) :
    proj q H f n =
      unifAvg (intervalIcc H ×ˢ intervalIcc H)
        (fun p ↦ f (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) := by
  rfl

/-- Iterated uniform-average representation of `proj`:
$\Pi_{q,H} f(n) = \mathbb{E}_{h \in [H]} \mathbb{E}_{h' \in [H]} f(n + q(h - h'))$. -/
theorem proj_eq_iter_unifAvg (q H : ℕ) (f : ℤ → ℂ) (n : ℤ) :
    proj q H f n =
      unifAvg (intervalIcc H) (fun h ↦
        unifAvg (intervalIcc H) (fun h' ↦ f (n + (q : ℤ) * ((h : ℤ) - (h' : ℤ))))) := by
  rw [proj_apply]
  exact unifAvg_product (intervalIcc H) (intervalIcc H)
    (fun h h' ↦ f (n + (q : ℤ) * ((h : ℤ) - (h' : ℤ))))

private lemma proj_one_right (q : ℕ) (f : ℤ → ℂ) (n : ℤ) : proj q 1 f n = f n := by
  have hIcc : intervalIcc 1 = ({1} : Finset ℕ) := by
    rw [intervalIcc_def]; rfl
  rw [proj_eq_iter_unifAvg, hIcc, unifAvg_def, Finset.card_singleton, Finset.sum_singleton,
    unifAvg_def, Finset.card_singleton, Finset.sum_singleton]
  simp

/-- Linearity of `proj` under subtraction. -/
theorem proj_sub (q H : ℕ) (f g : ℤ → ℂ) (n : ℤ) :
    proj q H (fun x ↦ f x - g x) n = proj q H f n - proj q H g n := by
  rw [proj_apply, proj_apply, proj_apply, unifAvg_sub]

/-- Averaging projections preserve $1$-boundedness. -/
theorem IsOneBounded.proj {f : ℤ → ℂ} (hf : IsOneBounded f) (q H : ℕ) :
    IsOneBounded (proj q H f) :=
  isOneBounded_iff.mpr fun n ↦ by
    rw [proj_apply]
    exact norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ isOneBounded_iff.mp hf _

/-- Averaging projections preserve non-negative $1$-boundedness. -/
theorem IsNonnegOneBounded.proj {f : ℤ → ℂ} (hf : IsNonnegOneBounded f) (q H : ℕ) :
    IsNonnegOneBounded (proj q H f) :=
  isNonnegOneBounded_iff.mpr fun n ↦ by
    have hf' := isNonnegOneBounded_iff.mp hf
    refine ⟨?_, ?_, ?_⟩
    · rw [proj_apply, unifAvg_im]
      have hzero : ∑ p ∈ intervalIcc H ×ˢ intervalIcc H,
          (f (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))).im = 0 :=
        Finset.sum_eq_zero fun p _ ↦ (hf' _).1
      rw [hzero, mul_zero]
    · rw [proj_apply, unifAvg_re]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ (hf' _).2.1)
    · exact (Complex.re_le_norm _).trans (isOneBounded_iff.mp (hf.isOneBounded.proj q H) n)

/-- Pointwise monotonicity of the real part of `proj` on real-valued functions. -/
theorem proj_re_mono {f g : ℤ → ℂ} (q H : ℕ) (hf : ∀ x, (f x).im = 0)
    (hg : ∀ x, (g x).im = 0) (hle : ∀ x, (f x).re ≤ (g x).re) (n : ℤ) :
    (proj q H f n).re ≤ (proj q H g n).re := by
  have hf_eq : (fun p : ℕ × ℕ ↦ f (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) =
      fun p ↦ (((f (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))).re : ℝ) : ℂ) := by
    ext p
    exact Complex.ext rfl (by simp [hf])
  have hg_eq : (fun p : ℕ × ℕ ↦ g (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) =
      fun p ↦ (((g (n + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))).re : ℝ) : ℂ) := by
    ext p
    exact Complex.ext rfl (by simp [hg])
  rw [proj_apply, proj_apply, hf_eq, hg_eq, unifAvg_ofReal, unifAvg_ofReal,
    Complex.ofReal_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hle _) (by positivity)

/-! ### 2. Almost-Periodicity and $U^1_{\log}$-Norm Preservation -/

/-- Almost-periodicity of averaging projections along progressions of step $q$:
for $1$-bounded $f$ and $H \ge 1$, $\|\Pi_{q,H} f(n + qh) - \Pi_{q,H} f(n)\| \le 2|h|/H$. -/
theorem almost_per_proj {q H : ℕ} (hH : 1 ≤ H) {f : ℤ → ℂ} (hf : IsOneBounded f) (n h : ℤ) :
    ‖proj q H f (n + (q : ℤ) * h) - proj q H f n‖ ≤ 2 * (h.natAbs : ℝ) / (H : ℝ) := by
  rw [proj_eq_iter_unifAvg, proj_eq_iter_unifAvg, ← unifAvg_sub]
  refine norm_unifAvg_le _ _ (by positivity) fun h₁ _ ↦ ?_
  let g : ℤ → ℂ := fun x ↦ f (n + (q : ℤ) * ((h₁ : ℤ) - x))
  have hg : IsOneBounded g := isOneBounded_iff.mpr fun _ ↦ isOneBounded_iff.mp hf _
  have hshift := ord_avg_shift hH hg (-h)
  have hrew : (fun h₂ : ℕ ↦ g ((h₂ : ℤ) + -h)) =
      fun h₂ : ℕ ↦ f (n + (q : ℤ) * h + (q : ℤ) * ((h₁ : ℤ) - (h₂ : ℤ))) := by
    ext h₂; dsimp [g]; congr 1; ring
  rw [hrew, Int.natAbs_neg, norm_sub_rev] at hshift
  exact hshift

private lemma u1LogNorm_le_of_forall_norm_unifAvg_le {N q H : ℕ} {g : ℤ → ℂ} {B : ℝ}
    (hB : 0 ≤ B)
    (hpt : ∀ n : ℤ, ‖unifAvg (intervalIcc H) (fun h ↦ g (n + (q : ℤ) * h))‖ ≤ B) :
    u1LogNorm N q H g ≤ B := by
  rw [u1LogNorm_def, Real.sqrt_le_iff]
  refine ⟨hB, ?_⟩
  rw [u1LogNormSq_def]
  refine (Complex.re_le_norm _).trans ?_
  refine norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _
    (sq_nonneg B) fun n _ ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hpt (n : ℤ)) 2

private lemma u1LogNorm_neg (N q H : ℕ) (g : ℤ → ℂ) :
    u1LogNorm N q H (fun n ↦ -g n) = u1LogNorm N q H g := by
  rw [u1LogNorm_def, u1LogNorm_def, u1LogNormSq_def, u1LogNormSq_def]
  congr 2
  refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
  have hneg : unifAvg (intervalIcc H) (fun h ↦ -g ((n : ℤ) + (q : ℤ) * h)) =
      -unifAvg (intervalIcc H) (fun h ↦ g ((n : ℤ) + (q : ℤ) * h)) := by
    simp only [unifAvg_def, Finset.sum_neg_distrib, mul_neg]
  rw [hneg, norm_neg]

/-- Preservation of local $U^1_{\log}$-norms under averaging projections:
for $1 \le H' \le H$ and $1$-bounded $f$,
$\|\Pi_{q,H'} f - f\|_{U^1_{\log}[N; q, H]} \le 4 H' / H$. -/
theorem u1LogNorm_proj_sub_le {N q H H' : ℕ} (hH' : 1 ≤ H') (hle : H' ≤ H)
    {f : ℤ → ℂ} (hf : IsOneBounded f) :
    u1LogNorm N q H (fun n ↦ proj q H' f n - f n) ≤ 4 * (H' : ℝ) / (H : ℝ) := by
  have hH : 1 ≤ H := hH'.trans hle
  refine u1LogNorm_le_of_forall_norm_unifAvg_le (by positivity) fun n ↦ ?_
  let T : Finset (ℕ × ℕ) := intervalIcc H' ×ˢ intervalIcc H'
  have hT_ne : T.Nonempty :=
    (intervalIcc_nonempty_iff.mpr hH').product (intervalIcc_nonempty_iff.mpr hH')
  have hrew : unifAvg (intervalIcc H)
        (fun h ↦ proj q H' f (n + (q : ℤ) * h) - f (n + (q : ℤ) * h)) =
      unifAvg T (fun p ↦
        unifAvg (intervalIcc H)
          (fun h ↦ f (n + (q : ℤ) * ((h : ℤ) + ((p.1 : ℤ) - (p.2 : ℤ))))) -
          unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * (h : ℤ)))) := by
    have hpt : ∀ h : ℕ, proj q H' f (n + (q : ℤ) * h) - f (n + (q : ℤ) * h) =
        unifAvg T (fun p ↦ f (n + (q : ℤ) * ((h : ℤ) + ((p.1 : ℤ) - (p.2 : ℤ)))) -
          f (n + (q : ℤ) * (h : ℤ))) := fun h ↦ by
      calc proj q H' f (n + (q : ℤ) * h) - f (n + (q : ℤ) * h)
          = unifAvg T (fun p ↦ f (n + (q : ℤ) * h + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) -
              unifAvg T (fun _ ↦ f (n + (q : ℤ) * h)) := by
            rw [proj_apply, unifAvg_const hT_ne]
        _ = unifAvg T (fun p ↦ f (n + (q : ℤ) * ((h : ℤ) + ((p.1 : ℤ) - (p.2 : ℤ)))) -
              f (n + (q : ℤ) * (h : ℤ))) := by
            rw [← unifAvg_sub]
            refine congrArg (unifAvg T) (funext fun p ↦ ?_)
            congr 1; congr 1; ring
    simp_rw [hpt]
    rw [unifAvg_comm]
    refine congrArg (unifAvg T) (funext fun p ↦ unifAvg_sub _ _ _)
  rw [hrew]
  refine (norm_unifAvg_le T _ (C := 2 * (H' : ℝ) / (H : ℝ)) (by positivity)
    fun p hp ↦ ?_).trans ?_
  · have hp1 := mem_intervalIcc.mp (Finset.mem_product.mp hp).1
    have hp2 := mem_intervalIcc.mp (Finset.mem_product.mp hp).2
    have g_bd : IsOneBounded (fun x : ℤ ↦ f (n + (q : ℤ) * x)) :=
      isOneBounded_iff.mpr fun _ ↦ isOneBounded_iff.mp hf _
    have hs := ord_avg_shift hH g_bd ((p.1 : ℤ) - (p.2 : ℤ))
    rw [norm_sub_rev] at hs
    refine hs.trans ?_
    have habs : ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ≤ H' := by omega
    have habsR : (((p.1 : ℤ) - (p.2 : ℤ)).natAbs : ℝ) ≤ (H' : ℝ) := by exact_mod_cast habs
    gcongr
  · have hH_pos : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    have hH'_nn : (0 : ℝ) ≤ (H' : ℝ) := Nat.cast_nonneg H'
    exact div_le_div_of_nonneg_right (by linarith) hH_pos

/-- Symmetric form of $U^1_{\log}$-norm preservation under averaging projections:
for $1 \le H' \le H$ and $1$-bounded $f$,
$\|f - \Pi_{q,H'} f\|_{U^1_{\log}[N; q, H]} \le 4 H' / H$. -/
theorem u1LogNorm_sub_proj_le {N q H H' : ℕ} (hH' : 1 ≤ H') (hle : H' ≤ H)
    {f : ℤ → ℂ} (hf : IsOneBounded f) :
    u1LogNorm N q H (fun n ↦ f n - proj q H' f n) ≤ 4 * (H' : ℝ) / (H : ℝ) := by
  have heq : (fun n : ℤ ↦ f n - proj q H' f n) = fun n : ℤ ↦ -(proj q H' f n - f n) := by
    ext n; ring
  rw [heq, u1LogNorm_neg]
  exact u1LogNorm_proj_sub_le hH' hle hf

/-! ### 3. Approximate Pythagoras Relation -/

private lemma norm_sub_sq_eq_add_sub_two_re (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * starRingEnd ℂ w).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma proj_norm_sq_le_u1LogNormSq {C₀ : ℝ}
    (hshift₀ : ∀ {N M : ℕ}, 2 ≤ N → 2 ≤ M → ∀ {g : ℤ → ℂ}, IsOneBounded g →
      ∀ {s : ℤ}, s.natAbs ≤ M →
        ‖logAvg (intervalIcc N) (fun n ↦ g (n : ℤ)) -
            logAvg (intervalIcc N) (fun n ↦ g ((n : ℤ) + s))‖ ≤
          C₀ * Real.log (M : ℝ) / Real.log (N : ℝ))
    {N q H M : ℕ} (hN : 2 ≤ N) (hH : 1 ≤ H) (hM : 2 ≤ M) (hqH : q * H ≤ M)
    {f : ℤ → ℂ} (hf : IsOneBounded f) :
    (logAvg (intervalIcc N) (fun n ↦ ((‖proj q H f n‖ ^ 2 : ℝ) : ℂ))).re ≤
      u1LogNormSq N q H f + C₀ * Real.log (M : ℝ) / Real.log (N : ℝ) := by
  let A : ℤ → ℂ := fun n ↦ unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))
  let U : ℤ → ℂ := fun x ↦ ((‖A x‖ ^ 2 : ℝ) : ℂ)
  have hU_bd : IsOneBounded U := isOneBounded_iff.mpr fun x ↦ by
    dsimp [U]; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _)
      (norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ isOneBounded_iff.mp hf _)
  have hproj_cs : ∀ n : ℤ, ‖proj q H f n‖ ^ 2 ≤
      (unifAvg (intervalIcc H) (fun h' ↦ U (n - (q : ℤ) * (h' : ℤ)))).re := fun n ↦ by
    have hproj_A : proj q H f n =
        unifAvg (intervalIcc H) (fun h' ↦ A (n - (q : ℤ) * (h' : ℤ))) := by
      rw [proj_eq_iter_unifAvg, unifAvg_comm]
      refine congrArg (unifAvg (intervalIcc H)) (funext fun h' ↦ ?_)
      exact congrArg (unifAvg (intervalIcc H)) (funext fun h ↦ by congr 1; ring)
    rw [hproj_A]
    have hcs := norm_unifAvg_mul_sq_le (intervalIcc H) (fun _ ↦ (1 : ℂ))
      (fun h' ↦ A (n - (q : ℤ) * (h' : ℤ)))
    have h1_avg : (unifAvg (intervalIcc H) (fun _ ↦ ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ))).re = 1 := by
      rw [unifAvg_const (intervalIcc_nonempty_iff.mpr hH)]; simp
    simp only [one_mul] at hcs
    rwa [h1_avg, one_mul] at hcs
  have hN2_le_avg : (logAvg (intervalIcc N) (fun n ↦ ((‖proj q H f n‖ ^ 2 : ℝ) : ℂ))).re ≤
      (unifAvg (intervalIcc H) (fun h' ↦
        logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) - (q : ℤ) * (h' : ℤ))))).re := by
    rw [← logAvg_unifAvg_comm]
    exact logAvg_re_mono (intervalIcc N) fun n _ ↦ by rw [Complex.ofReal_re]; exact hproj_cs n
  refine hN2_le_avg.trans (unifAvg_re_le (intervalIcc_nonempty_iff.mpr hH) fun h' hh' ↦ ?_)
  let s : ℤ := -((q : ℤ) * (h' : ℤ))
  have hs_le : s.natAbs ≤ M := by
    dsimp [s]; rw [Int.natAbs_neg, ← Nat.cast_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left q (mem_intervalIcc.mp hh').2).trans hqH
  have hs_bd := hshift₀ hN hM hU_bd hs_le
  have hdiff_re : (logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + s))).re -
        (logAvg (intervalIcc N) (fun n ↦ U (n : ℤ))).re ≤
      ‖logAvg (intervalIcc N) (fun n ↦ U (n : ℤ)) -
        logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + s))‖ := by
    rw [norm_sub_rev, ← Complex.sub_re]; exact Complex.re_le_norm _
  have hsub_eq : (fun n : ℕ ↦ U ((n : ℤ) - (q : ℤ) * (h' : ℤ))) =
      fun n : ℕ ↦ U ((n : ℤ) + s) := by ext n; dsimp [s]; ring_nf
  have hu1 : (logAvg (intervalIcc N) (fun n ↦ U (n : ℤ))).re = u1LogNormSq N q H f :=
    u1LogNormSq_def N q H f
  rw [hsub_eq]; linarith

/-- Approximate Pythagoras inequality for averaging projections:
when $2 \le N$, $1 \le q \mid q'$, $1 \le H' \le H$, and $f$ is $1$-bounded,
$\mathbb{E}_{n \in [N]}^{\log} |\Pi_{q',H'} f(n) - \Pi_{q,H} f(n)|^2 \le
\mathbb{E}_{n \in [N]}^{\log} |\Pi_{q',H'} f(n)|^2 -
\mathbb{E}_{n \in [N]}^{\log} |\Pi_{q,H} f(n)|^2 +
O\bigl(\frac{\log(q'H)}{\log N} + \frac{q'H'}{qH}\bigr)$. -/
theorem tel_help :
    ∃ C > 0, ∀ {N q q' H H' : ℕ}, 2 ≤ N → 1 ≤ q → 1 ≤ q' → 1 ≤ H' → H' ≤ H →
      q ∣ q' → ∀ {f : ℤ → ℂ}, IsOneBounded f →
        (logAvg (intervalIcc N) (fun n ↦ ((‖proj q' H' f n - proj q H f n‖ ^ 2 : ℝ) : ℂ))).re ≤
          (logAvg (intervalIcc N) (fun n ↦ ((‖proj q' H' f n‖ ^ 2 : ℝ) : ℂ))).re -
            (logAvg (intervalIcc N) (fun n ↦ ((‖proj q H f n‖ ^ 2 : ℝ) : ℂ))).re +
            C * (Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ) +
              ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hshift₀⟩ := exists_logAvg_shift_bound
  refine ⟨max (4 * C₀) 8, by positivity,
    fun {N q q' H H'} hN hq hq' hH' hle hdvd {f} hf ↦ ?_⟩
  have hH : 1 ≤ H := hH'.trans hle
  have hq_le_q' : q ≤ q' := Nat.le_of_dvd hq' hdvd
  by_cases hq'H_lt : q' * H < 2
  · have hq'1 : q' = 1 := by nlinarith
    have hH1 : H = 1 := by nlinarith
    have hq1 : q = 1 := by omega
    have hH'1 : H' = 1 := by omega
    subst hq'1 hH1 hq1 hH'1
    have hlhs : (logAvg (intervalIcc N)
        (fun n ↦ ((‖proj 1 1 f n - proj 1 1 f n‖ ^ 2 : ℝ) : ℂ))).re = 0 := by simp [logAvg_def]
    have h1 : Real.log ((1 * 1 : ℕ) : ℝ) / Real.log (N : ℝ) +
        ((1 * 1 : ℕ) : ℝ) / ((1 * 1 : ℕ) : ℝ) = 1 := by simp
    rw [hlhs, sub_self, zero_add, h1, mul_one]; positivity
  push Not at hq'H_lt
  let N1 : ℝ := (logAvg (intervalIcc N) (fun n ↦ ((‖proj q' H' f n‖ ^ 2 : ℝ) : ℂ))).re
  let N2 : ℝ := (logAvg (intervalIcc N) (fun n ↦ ((‖proj q H f n‖ ^ 2 : ℝ) : ℂ))).re
  let IP : ℝ :=
    (logAvg (intervalIcc N) (fun n ↦ proj q' H' f n * starRingEnd ℂ (proj q H f n))).re
  have hlhs_exp : (logAvg (intervalIcc N)
      (fun n ↦ ((‖proj q' H' f n - proj q H f n‖ ^ 2 : ℝ) : ℂ))).re = N1 + N2 - 2 * IP := by
    dsimp [N1, N2, IP]; rw [logAvg_re, logAvg_re, logAvg_re, logAvg_re]
    simp only [Complex.ofReal_re]
    have hnum : ∑ n ∈ intervalIcc N, ‖proj q' H' f n - proj q H f n‖ ^ 2 / (n : ℝ) =
        ∑ n ∈ intervalIcc N, ‖proj q' H' f n‖ ^ 2 / (n : ℝ) +
          ∑ n ∈ intervalIcc N, ‖proj q H f n‖ ^ 2 / (n : ℝ) -
          2 * ∑ n ∈ intervalIcc N,
            (proj q' H' f n * starRingEnd ℂ (proj q H f n)).re / (n : ℝ) := by
      simp_rw [norm_sub_sq_eq_add_sub_two_re]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnum]; ring
  let T' : Finset (ℕ × ℕ) := intervalIcc H' ×ˢ intervalIcc H'
  let T : Finset (ℕ × ℕ) := intervalIcc H ×ˢ intervalIcc H
  let M : ℤ → ℂ := fun n ↦
    unifAvg (intervalIcc H ×ˢ intervalIcc H')
      (fun p ↦ f (n + (q : ℤ) * (p.1 : ℤ) - (q' : ℤ) * (p.2 : ℤ)))
  have hM_sq_eq : ∀ n : ℤ, ((‖M n‖ ^ 2 : ℝ) : ℂ) = unifAvg (T' ×ˢ T) (fun P ↦
      f (n + (q : ℤ) * (P.2.2 : ℤ) - (q' : ℤ) * (P.1.2 : ℤ)) *
        starRingEnd ℂ (f (n + (q : ℤ) * (P.2.1 : ℤ) - (q' : ℤ) * (P.1.1 : ℤ)))) := fun n ↦ by
    dsimp [M, T', T]; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, map_mul, map_inv₀,
      Complex.conj_natCast, map_sum, Finset.sum_product, mul_inv]
    rw [mul_mul_mul_comm]; congr 1
    · ring
    · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      have hmid : (∑ h₂' ∈ intervalIcc H', ∑ h₂ ∈ intervalIcc H, ∑ h₁ ∈ intervalIcc H,
          ∑ h₁' ∈ intervalIcc H', f (n + (q : ℤ) * (h₂ : ℤ) - (q' : ℤ) * (h₂' : ℤ)) *
            starRingEnd ℂ (f (n + (q : ℤ) * (h₁ : ℤ) - (q' : ℤ) * (h₁' : ℤ)))) =
          ∑ h₂' ∈ intervalIcc H', ∑ h₁' ∈ intervalIcc H', ∑ h₁ ∈ intervalIcc H,
            ∑ h₂ ∈ intervalIcc H, f (n + (q : ℤ) * (h₂ : ℤ) - (q' : ℤ) * (h₂' : ℤ)) *
              starRingEnd ℂ (f (n + (q : ℤ) * (h₁ : ℤ) - (q' : ℤ) * (h₁' : ℤ))) := by
        refine Finset.sum_congr rfl fun h₂' _ ↦ ?_
        rw [Finset.sum_comm]
        have hinner : (∑ h₁ ∈ intervalIcc H, ∑ h₂ ∈ intervalIcc H, ∑ h₁' ∈ intervalIcc H',
            f (n + (q : ℤ) * (h₂ : ℤ) - (q' : ℤ) * (h₂' : ℤ)) *
              starRingEnd ℂ (f (n + (q : ℤ) * (h₁ : ℤ) - (q' : ℤ) * (h₁' : ℤ)))) =
            ∑ h₁ ∈ intervalIcc H, ∑ h₁' ∈ intervalIcc H', ∑ h₂ ∈ intervalIcc H,
              f (n + (q : ℤ) * (h₂ : ℤ) - (q' : ℤ) * (h₂' : ℤ)) *
                starRingEnd ℂ (f (n + (q : ℤ) * (h₁ : ℤ) - (q' : ℤ) * (h₁' : ℤ))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hinner, Finset.sum_comm]
      rw [hmid, Finset.sum_comm]
  have hIP_prod : ∀ n : ℤ, proj q' H' f n * starRingEnd ℂ (proj q H f n) =
      unifAvg (T' ×ˢ T) (fun P ↦ f (n + (q' : ℤ) * ((P.1.1 : ℤ) - (P.1.2 : ℤ))) *
        starRingEnd ℂ (f (n + (q : ℤ) * ((P.2.1 : ℤ) - (P.2.2 : ℤ))))) := fun n ↦ by
    dsimp [T', T]; rw [proj_apply, proj_apply]
    simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, map_mul, map_inv₀,
      Complex.conj_natCast, map_sum, Finset.sum_product, mul_inv]
    rw [mul_mul_mul_comm]; congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hstep1 : (logAvg (intervalIcc N) (fun n ↦ ((‖M n‖ ^ 2 : ℝ) : ℂ))).re ≤
      IP + C₀ * Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ) := by
    have hdiff : (logAvg (intervalIcc N) (fun n ↦ ((‖M n‖ ^ 2 : ℝ) : ℂ))).re - IP ≤
        ‖logAvg (intervalIcc N) (fun n ↦ ((‖M n‖ ^ 2 : ℝ) : ℂ)) -
          logAvg (intervalIcc N) (fun n ↦ proj q' H' f n * starRingEnd ℂ (proj q H f n))‖ := by
      dsimp [IP]; rw [← Complex.sub_re]; exact Complex.re_le_norm _
    have hcomm : logAvg (intervalIcc N) (fun n ↦ ((‖M n‖ ^ 2 : ℝ) : ℂ)) -
          logAvg (intervalIcc N) (fun n ↦ proj q' H' f n * starRingEnd ℂ (proj q H f n)) =
        unifAvg (T' ×ˢ T) (fun P ↦
          logAvg (intervalIcc N) (fun n ↦
            f ((n : ℤ) + (q : ℤ) * (P.2.2 : ℤ) - (q' : ℤ) * (P.1.2 : ℤ)) *
              starRingEnd ℂ (f ((n : ℤ) + (q : ℤ) * (P.2.1 : ℤ) - (q' : ℤ) * (P.1.1 : ℤ)))) -
          logAvg (intervalIcc N) (fun n ↦
            f ((n : ℤ) + (q' : ℤ) * ((P.1.1 : ℤ) - (P.1.2 : ℤ))) *
              starRingEnd ℂ (f ((n : ℤ) + (q : ℤ) * ((P.2.1 : ℤ) - (P.2.2 : ℤ)))))) := by
      simp_rw [hM_sq_eq, hIP_prod]; rw [logAvg_unifAvg_comm, logAvg_unifAvg_comm, ← unifAvg_sub]
    have hnorm_le : ‖logAvg (intervalIcc N) (fun n ↦ ((‖M n‖ ^ 2 : ℝ) : ℂ)) -
        logAvg (intervalIcc N) (fun n ↦ proj q' H' f n * starRingEnd ℂ (proj q H f n))‖ ≤
        C₀ * Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ) := by
      rw [hcomm]
      refine norm_unifAvg_le _ _ (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (q' * H : ℕ) by
          exact_mod_cast (by omega : 1 ≤ q' * H))
        positivity) fun P hP ↦ ?_
      have hh₁' := mem_intervalIcc.mp (Finset.mem_product.mp (Finset.mem_product.mp hP).1).1
      have hh₂ := mem_intervalIcc.mp (Finset.mem_product.mp (Finset.mem_product.mp hP).2).2
      let G : ℤ → ℂ := fun x ↦ f (x + (q' : ℤ) * ((P.1.1 : ℤ) - (P.1.2 : ℤ))) *
        starRingEnd ℂ (f (x + (q : ℤ) * ((P.2.1 : ℤ) - (P.2.2 : ℤ))))
      let s : ℤ := (q : ℤ) * (P.2.2 : ℤ) - (q' : ℤ) * (P.1.1 : ℤ)
      have hs_le : s.natAbs ≤ q' * H := by
        have hA : 0 ≤ (q : ℤ) * (P.2.2 : ℤ) := by positivity
        have hA_hi : (q : ℤ) * (P.2.2 : ℤ) ≤ (q' : ℤ) * (H : ℤ) := by
          exact_mod_cast Nat.mul_le_mul hq_le_q' hh₂.2
        have hB : 0 ≤ (q' : ℤ) * (P.1.1 : ℤ) := by positivity
        have hB_hi : (q' : ℤ) * (P.1.1 : ℤ) ≤ (q' : ℤ) * (H : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_left q' (hh₁'.2.trans hle)
        dsimp [s]; omega
      have hG_shift : (fun n : ℕ ↦ G ((n : ℤ) + s)) = fun n : ℕ ↦
          f ((n : ℤ) + (q : ℤ) * (P.2.2 : ℤ) - (q' : ℤ) * (P.1.2 : ℤ)) *
            starRingEnd ℂ (f ((n : ℤ) + (q : ℤ) * (P.2.1 : ℤ) - (q' : ℤ) * (P.1.1 : ℤ))) := by
        ext n; dsimp [G, s]; congr 1
        · congr 1; ring
        · congr 2; ring
      rw [← hG_shift, norm_sub_rev]
      exact hshift₀ hN hq'H_lt ((hf.shift _).mul ((hf.shift _).conj)) hs_le
    linarith
  obtain ⟨m, hqm⟩ := hdvd
  let A : ℤ → ℂ := fun n ↦ unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))
  have hAM_diff : ∀ n : ℤ, ‖A n - M n‖ ≤
      2 * ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ) := fun n ↦ by
    have hM_iter : M n = unifAvg (intervalIcc H') (fun h' ↦
        unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * (h : ℤ) - (q' : ℤ) * (h' : ℤ)))) := by
      dsimp [M]
      rw [unifAvg_product (intervalIcc H) (intervalIcc H')
        (fun h h' ↦ f (n + (q : ℤ) * (h : ℤ) - (q' : ℤ) * (h' : ℤ))), unifAvg_comm]
    rw [← unifAvg_const (intervalIcc_nonempty_iff.mpr hH') (A n), hM_iter, ← unifAvg_sub]
    refine norm_unifAvg_le _ _ (by positivity) fun h' hh' ↦ ?_
    have hs := ord_avg_shift hH
      (isOneBounded_iff.mpr fun x : ℤ ↦ isOneBounded_iff.mp hf (n + (q : ℤ) * x))
      (-(m : ℤ) * (h' : ℤ))
    have hrew : (fun h : ℕ ↦ f (n + (q : ℤ) * ((h : ℤ) + -(m : ℤ) * (h' : ℤ)))) =
        fun h : ℕ ↦ f (n + (q : ℤ) * (h : ℤ) - (q' : ℤ) * (h' : ℤ)) := by
      ext h; rw [hqm]; push_cast; congr 1; ring
    rw [hrew] at hs
    refine hs.trans ?_
    have habs : (-(m : ℤ) * (h' : ℤ)).natAbs = m * h' := by
      rw [neg_mul, Int.natAbs_neg, ← Nat.cast_mul, Int.natAbs_natCast]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hqm_eq : 2 * ((m * h' : ℕ) : ℝ) / (H : ℝ) =
        2 * (((q * m) * h' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ) := by
      push_cast; field_simp [hq_pos.ne', hH_pos.ne']
    rw [habs, hqm_eq, ← hqm]
    have hnum_le : ((q' * h' : ℕ) : ℝ) ≤ ((q' * H' : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left q' (mem_intervalIcc.mp hh').2
    gcongr
  have hstep2 : u1LogNormSq N q H f ≤
      (logAvg (intervalIcc N) (fun n ↦ ((‖M n‖ ^ 2 : ℝ) : ℂ))).re +
        4 * ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ) := by
    set err : ℝ := 4 * ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ)
    have herr_const : err = (logAvg (intervalIcc N) (fun _ ↦ (err : ℂ))).re := by
      rw [logAvg_const (intervalIcc_nonempty_iff.mpr (by omega))
        (fun _ hn ↦ (mem_intervalIcc.mp hn).1), Complex.ofReal_re]
    rw [u1LogNormSq_def, herr_const, ← Complex.add_re, ← logAvg_add]
    refine logAvg_re_mono (intervalIcc N) fun n _ ↦ ?_
    simp only [Complex.add_re, Complex.ofReal_re]
    have hsq := norm_sq_le_add_two_mul_norm_sub (z := A n) (w := M n)
      (norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ isOneBounded_iff.mp hf _)
      (norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ isOneBounded_iff.mp hf _)
    have hbd := hAM_diff n
    have h2 : 2 * (2 * ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ)) = err := by dsimp [err]; ring
    change ‖A n‖ ^ 2 ≤ ‖M n‖ ^ 2 + err; linarith
  have hstep3 : N2 ≤ u1LogNormSq N q H f +
      C₀ * Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ) :=
    proj_norm_sq_le_u1LogNormSq hshift₀ hN hH hq'H_lt (Nat.mul_le_mul_right H hq_le_q') hf
  have hlog_nn : 0 ≤ Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (q' * H : ℕ) by exact_mod_cast (by omega : 1 ≤ q' * H))
    have := Real.log_pos (show (1 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 1 < N))
    positivity
  have hrat_nn : 0 ≤ ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ) := by positivity
  have hc1 : 4 * C₀ ≤ max (4 * C₀) 8 := le_max_left _ _
  have hc2 : 8 ≤ max (4 * C₀) 8 := le_max_right _ _
  rw [hlhs_exp]
  calc N1 + N2 - 2 * IP
      ≤ N1 - N2 + (4 * C₀ * (Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ)) +
          8 * (((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ))) := by
        have hlin : N1 + N2 - 2 * IP ≤ N1 - N2 +
            4 * (C₀ * Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ)) +
            2 * (4 * ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ)) := by
          linarith [hstep1, hstep2, hstep3]
        exact hlin.trans_eq (by ring)
    _ ≤ N1 - N2 + (max (4 * C₀) 8 * (Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ)) +
          max (4 * C₀) 8 * (((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ))) := by gcongr
    _ = N1 - N2 + max (4 * C₀) 8 * (Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ) +
          ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ)) := by ring

/-! ### 4. Maximal-Function Lemma and Averaging Corollary -/

private lemma nonnegOneBounded_mul_re_im {u v : ℤ → ℂ} (hu : IsNonnegOneBounded u)
    (hv : IsNonnegOneBounded v) (n : ℤ) :
    (u n * v n).re = (u n).re * (v n).re ∧ (u n * v n).im = 0 ∧ 0 ≤ (u n * v n).re := by
  obtain ⟨hu_im, hu_lo, _⟩ := isNonnegOneBounded_iff.mp hu n
  obtain ⟨hv_im, hv_lo, _⟩ := isNonnegOneBounded_iff.mp hv n
  refine ⟨?_, ?_, ?_⟩
  · simp [Complex.mul_re, hu_im, hv_im]
  · simp [Complex.mul_im, hu_im, hv_im]
  · simp only [Complex.mul_re, hu_im, hv_im, mul_zero, sub_zero]
    exact mul_nonneg hu_lo hv_lo

private lemma maximal_sublevel_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hshift₀ : ∀ {N M : ℕ}, 2 ≤ N → 2 ≤ M → ∀ {g : ℤ → ℂ}, IsOneBounded g →
      ∀ {s : ℤ}, s.natAbs ≤ M →
        ‖logAvg (intervalIcc N) (fun n ↦ g (n : ℤ)) -
            logAvg (intervalIcc N) (fun n ↦ g ((n : ℤ) + s))‖ ≤
          C₀ * Real.log (M : ℝ) / Real.log (N : ℝ))
    {N q H : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hH : 1 ≤ H) (hHq : 2 ≤ H * q) (hε : 0 < ε)
    (h3E : 3 * (C₀ * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)) < ε ^ 2)
    {F : ℤ → ℂ} (hF_nn : IsNonnegOneBounded F)
    (hF_prod : ∀ n : ℤ, (F n * proj q H F n).re ≤ ε * (F n).re) :
    (logAvg (intervalIcc N) (fun n ↦ F n)).re ≤ 2 * ε := by
  have hF_bd : IsOneBounded F := hF_nn.isOneBounded
  let x : ℝ := (logAvg (intervalIcc N) (fun n ↦ F n)).re
  have hx_nn : 0 ≤ x :=
    logAvg_re_nonneg (intervalIcc N) fun n _ ↦ (isNonnegOneBounded_iff.mp hF_nn n).2.1
  have hx_norm : ‖logAvg (intervalIcc N) (fun n ↦ F n)‖ = x := by
    have hF_real : (fun n : ℕ ↦ F n) = fun n : ℕ ↦ ((F n).re : ℂ) :=
      funext fun n ↦ Complex.ext rfl (by simp [(isNonnegOneBounded_iff.mp hF_nn n).1])
    dsimp [x]
    rw [hF_real, logAvg_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg
      (Finset.sum_nonneg fun n _ ↦
        div_nonneg (isNonnegOneBounded_iff.mp hF_nn n).2.1 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let E : ℝ := C₀ * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)
  have hE_nn : 0 ≤ E := by
    dsimp [E]
    have := Real.log_pos (show (1 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 1 < N))
    have := Real.log_nonneg (show (1 : ℝ) ≤ (H * q : ℕ) by exact_mod_cast (by omega : 1 ≤ H * q))
    positivity
  let Y : ℂ :=
    logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc H) (fun h ↦ F ((n : ℤ) + (q : ℤ) * h)))
  have hY_bd : ‖Y‖ ≤ 1 :=
    norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one
      fun _ _ ↦ norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ isOneBounded_iff.mp hF_bd _
  have hF_avg_bd : ‖logAvg (intervalIcc N) (fun n ↦ F n)‖ ≤ 1 :=
    norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one
      fun _ _ ↦ isOneBounded_iff.mp hF_bd _
  have hXY_diff : ‖logAvg (intervalIcc N) (fun n ↦ F n) - Y‖ ≤ E := by
    dsimp [Y]
    rw [logAvg_unifAvg_comm,
      ← unifAvg_const (intervalIcc_nonempty_iff.mpr hH) (logAvg (intervalIcc N) (fun n ↦ F n)),
      ← unifAvg_sub]
    refine norm_unifAvg_le _ _ hE_nn fun h hh ↦ ?_
    have hh_le : h ≤ H := (mem_intervalIcc.mp hh).2
    have hs_le : ((q : ℤ) * (h : ℤ)).natAbs ≤ H * q := by
      rw [← Nat.cast_mul, Int.natAbs_natCast]; nlinarith
    exact hshift₀ hN hHq hF_bd hs_le
  have hx2_le_Y : x ^ 2 ≤ ‖Y‖ ^ 2 + 2 * E := by
    rw [← hx_norm]
    linarith [norm_sq_le_add_two_mul_norm_sub hF_avg_bd hY_bd, hXY_diff]
  have hY_cs : ‖Y‖ ^ 2 ≤ u1LogNormSq N q H F := by
    dsimp [Y]
    have hcs := norm_logAvg_mul_sq_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
      (fun _ ↦ (1 : ℂ)) (fun n ↦ unifAvg (intervalIcc H) (fun h ↦ F ((n : ℤ) + (q : ℤ) * h)))
    have h1_avg : (logAvg (intervalIcc N) (fun _ ↦ ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ))).re = 1 := by
      rw [logAvg_const (intervalIcc_nonempty_iff.mpr (by omega))
        (fun _ hn ↦ (mem_intervalIcc.mp hn).1)]; simp
    simp only [one_mul] at hcs
    rwa [h1_avg, one_mul, ← u1LogNormSq_def] at hcs
  have hu1_le_proj : u1LogNormSq N q H F ≤
      (logAvg (intervalIcc N) (fun n ↦ F n * proj q H F n)).re + E := by
    have hdiff_eq : u1LogNormSq N q H F -
          (logAvg (intervalIcc N) (fun n ↦ F n * proj q H F n)).re =
        (unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦
          logAvg (intervalIcc N) (fun n ↦ diffOpScaled q p.1 p.2 F n) -
            logAvg (intervalIcc N)
              (fun n ↦ F n * F ((n : ℤ) + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))))).re := by
      have hu1_c := congrArg Complex.re (u1LogNormSq_eq_diffOp N q H F)
      rw [Complex.ofReal_re, logAvg_unifAvg_comm] at hu1_c
      have hF_proj : (fun n : ℕ ↦ F n * proj q H F n) = fun n : ℕ ↦
          unifAvg (intervalIcc H ×ˢ intervalIcc H)
            (fun p ↦ F n * F ((n : ℤ) + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) :=
        funext fun n ↦ by
          rw [proj_apply, unifAvg_def, unifAvg_def, mul_left_comm (F n), Finset.mul_sum]
      rw [hu1_c, hF_proj, logAvg_unifAvg_comm, ← Complex.sub_re, ← unifAvg_sub]
    have hnorm_bd : ‖unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun p ↦
        logAvg (intervalIcc N) (fun n ↦ diffOpScaled q p.1 p.2 F n) -
          logAvg (intervalIcc N)
            (fun n ↦ F n * F ((n : ℤ) + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))))‖ ≤ E := by
      refine norm_unifAvg_le _ _ hE_nn fun p hp ↦ ?_
      have hp2 := mem_intervalIcc.mp (Finset.mem_product.mp hp).2
      let G : ℤ → ℂ := fun m ↦ F (m + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ))) * F m
      have hconj_F : ∀ m : ℤ, starRingEnd ℂ (F m) = F m := fun m ↦
        Complex.ext rfl (by simp [(isNonnegOneBounded_iff.mp hF_nn m).1])
      have hdiff_G : (fun n : ℕ ↦ diffOpScaled q p.1 p.2 F n) =
          fun n : ℕ ↦ G ((n : ℤ) + (q : ℤ) * (p.2 : ℤ)) := by
        ext n; rw [diffOpScaled_apply, hconj_F]; dsimp [G]; congr 2; ring
      have hG_comm : (fun n : ℕ ↦ F n * F ((n : ℤ) + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) =
          fun n : ℕ ↦ G (n : ℤ) := by ext n; dsimp [G]; ring
      rw [hdiff_G, hG_comm, norm_sub_rev]
      have hs_le : ((q : ℤ) * (p.2 : ℤ)).natAbs ≤ H * q := by
        rw [← Nat.cast_mul, Int.natAbs_natCast]; nlinarith [hp2.2]
      exact hshift₀ hN hHq ((hF_bd.shift _).mul hF_bd) hs_le
    linarith [(Complex.re_le_norm _).trans hnorm_bd]
  have hprod_avg_le : (logAvg (intervalIcc N) (fun n ↦ F n * proj q H F n)).re ≤ ε * x := by
    have hrhs : ε * x = (logAvg (intervalIcc N) (fun n ↦ (ε : ℂ) * F n)).re := by
      dsimp [x]; rw [logAvg_const_mul, Complex.re_ofReal_mul]
    rw [hrhs]
    exact logAvg_re_mono (intervalIcc N) fun n _ ↦ by
      rw [Complex.re_ofReal_mul]; exact hF_prod n
  have hx2_le : x ^ 2 ≤ ε * x + ε ^ 2 := by
    dsimp [E] at hx2_le_Y hu1_le_proj
    linarith [hx2_le_Y, hY_cs, hu1_le_proj, hprod_avg_le, h3E]
  by_contra hgt
  push Not at hgt
  have : (x - 2 * ε) * (x + ε) > 0 := mul_pos (by linarith) (by linarith)
  nlinarith [sq_pos_of_pos hε]

/-- Maximal-function correlation bound for averaging projections:
for non-negative $1$-bounded functions $f, g : \mathbb{Z} \to \mathbb{C}$, $N \ge 2$,
$q, H \ge 1$, and $\delta > 0$ with $\frac{\log(Hq)}{\log N} < c \delta^2$, if
$\mathbb{E}_{n \in [N]}^{\log} f(n) g(n) \ge \delta$, then
$\mathbb{E}_{n \in [N]}^{\log} (\Pi_{q,H} f)(n) g(n) \ge \delta^2 / 8$. -/
theorem maximal :
    ∃ c > 0, ∀ {N q H : ℕ} {δ : ℝ}, 2 ≤ N → 1 ≤ q → 1 ≤ H → 0 < δ →
      Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) < c * δ ^ 2 →
      ∀ {f g : ℤ → ℂ}, IsNonnegOneBounded f → IsNonnegOneBounded g →
        δ ≤ (logAvg (intervalIcc N) (fun n ↦ f n * g n)).re →
        δ ^ 2 / 8 ≤ (logAvg (intervalIcc N) (fun n ↦ proj q H f n * g n)).re := by
  obtain ⟨C₀, hC₀_pos, hshift₀⟩ := exists_logAvg_shift_bound
  refine ⟨1 / (48 * C₀), by positivity,
    fun {N q H δ} hN hq hH hδ hlog {f g} hf hg hfg ↦ ?_⟩
  classical
  by_cases hHq_lt : H * q < 2
  · have hH1 : H = 1 := by nlinarith
    have hq1 : q = 1 := by nlinarith
    subst hH1 hq1
    have hproj_eq : (fun n : ℕ ↦ proj 1 1 f n * g n) = fun n : ℕ ↦ f n * g n :=
      funext fun n ↦ by rw [proj_one_right]
    rw [hproj_eq]
    have hfg_le_one : (logAvg (intervalIcc N) (fun n ↦ f n * g n)).re ≤ 1 :=
      (Complex.re_le_norm _).trans <| norm_logAvg_le (intervalIcc N)
        (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one
        fun _ _ ↦ isOneBounded_iff.mp (hf.isOneBounded.mul hg.isOneBounded) _
    have hδ_le_one : δ ≤ 1 := hfg.trans hfg_le_one
    exact (show δ ^ 2 / 8 ≤ δ by nlinarith).trans hfg
  push Not at hHq_lt
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let F : ℤ → ℂ := fun n ↦ if (proj q H f n).re ≤ ε then f n else 0
  let Fhigh : ℤ → ℂ := fun n ↦ if (proj q H f n).re ≤ ε then 0 else f n
  have hf_all := isNonnegOneBounded_iff.mp hf
  have hg_all := isNonnegOneBounded_iff.mp hg
  have hF_nn : IsNonnegOneBounded F := isNonnegOneBounded_iff.mpr fun n ↦ by
    dsimp [F]; split_ifs
    · exact hf_all n
    · simp
  have hF_le_f : ∀ n : ℤ, (F n).re ≤ (f n).re := fun n ↦ by
    dsimp [F]; split_ifs
    · exact le_rfl
    · simpa using (hf_all n).2.1
  have hprojF_le : ∀ n : ℤ, (proj q H F n).re ≤ (proj q H f n).re := fun n ↦
    proj_re_mono q H (fun x ↦ (isNonnegOneBounded_iff.mp hF_nn x).1)
      (fun x ↦ (hf_all x).1) hF_le_f n
  have hF_prod_le : ∀ n : ℤ, (F n * proj q H F n).re ≤ ε * (F n).re := fun n ↦ by
    rw [(nonnegOneBounded_mul_re_im hF_nn (hF_nn.proj q H) n).1]
    dsimp [F]; split_ifs with hcond
    · have hp_le : (proj q H F n).re ≤ ε := (hprojF_le n).trans hcond
      nlinarith [(hf_all n).2.1]
    · simp
  have h3E_lt : 3 * (C₀ * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)) < ε ^ 2 := by
    dsimp [ε]
    have h3E_eq : 3 * (C₀ * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)) =
        3 * C₀ * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)) := by ring
    have hmul : 3 * C₀ * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)) <
        3 * C₀ * (1 / (48 * C₀) * δ ^ 2) := mul_lt_mul_of_pos_left hlog (by positivity)
    have hsimp : 3 * C₀ * (1 / (48 * C₀) * δ ^ 2) = (δ / 4) ^ 2 := by
      field_simp [hC₀_pos.ne']; ring
    linarith
  have hx_le : (logAvg (intervalIcc N) (fun n ↦ F n)).re ≤ δ / 2 := by
    have hx_2ε := maximal_sublevel_le hC₀_pos hshift₀ hN hH hHq_lt hε_pos h3E_lt hF_nn hF_prod_le
    dsimp [ε] at hx_2ε; linarith
  have hsplit : (logAvg (intervalIcc N) (fun n ↦ f n * g n)).re =
      (logAvg (intervalIcc N) (fun n ↦ F n * g n)).re +
        (logAvg (intervalIcc N) (fun n ↦ Fhigh n * g n)).re := by
    rw [← Complex.add_re, ← logAvg_add]
    refine congrArg Complex.re (congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_))
    dsimp [F, Fhigh]; split_ifs <;> ring
  have hFg_le_x : (logAvg (intervalIcc N) (fun n ↦ F n * g n)).re ≤
      (logAvg (intervalIcc N) (fun n ↦ F n)).re :=
    logAvg_re_mono (intervalIcc N) fun n _ ↦ by
      rw [(nonnegOneBounded_mul_re_im hF_nn hg n).1]
      nlinarith [(isNonnegOneBounded_iff.mp hF_nn n).2.1, (hg_all n).2.2]
  have hFhigh_ge : δ / 2 ≤ (logAvg (intervalIcc N) (fun n ↦ Fhigh n * g n)).re := by
    linarith [hfg, hsplit, hFg_le_x, hx_le]
  have hFhigh_nn : IsNonnegOneBounded Fhigh := isNonnegOneBounded_iff.mpr fun n ↦ by
    dsimp [Fhigh]; split_ifs
    · simp
    · exact hf_all n
  have hproj_ge_pt : ∀ n : ℤ,
      ((ε : ℂ) * (Fhigh n * g n)).re ≤ (proj q H f n * g n).re := fun n ↦ by
    rw [Complex.re_ofReal_mul, (nonnegOneBounded_mul_re_im hFhigh_nn hg n).1,
      (nonnegOneBounded_mul_re_im (hf.proj q H) hg n).1]
    dsimp [Fhigh]; split_ifs with hcond
    · simp only [Complex.zero_re, zero_mul, mul_zero]
      exact mul_nonneg ((isNonnegOneBounded_iff.mp (hf.proj q H) n).2.1) (hg_all n).2.1
    · push Not at hcond
      have h1 : ε * ((f n).re * (g n).re) ≤ ε * (1 * (g n).re) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hf_all n).2.2 (hg_all n).2.1) hε_pos.le
      have h2 : ε * (g n).re ≤ (proj q H f n).re * (g n).re :=
        mul_le_mul_of_nonneg_right hcond.le (hg_all n).2.1
      linarith
  have hproj_ge_avg : ε * (logAvg (intervalIcc N) (fun n ↦ Fhigh n * g n)).re ≤
      (logAvg (intervalIcc N) (fun n ↦ proj q H f n * g n)).re := by
    rw [← Complex.re_ofReal_mul, ← logAvg_const_mul]
    exact logAvg_re_mono (intervalIcc N) fun n _ ↦ hproj_ge_pt n
  have hfinal : δ ^ 2 / 8 ≤ ε * (logAvg (intervalIcc N) (fun n ↦ Fhigh n * g n)).re := by
    dsimp [ε]; nlinarith [hFhigh_ge, hδ]
  exact hfinal.trans hproj_ge_avg

/-- Linearized averaging corollary of `maximal`:
for non-negative $1$-bounded functions $f, g : \mathbb{Z} \to \mathbb{C}$, $N \ge 2$,
$q, H \ge 1$, and $\eta > 0$ with $\frac{\log(Hq)}{\log N} < c \eta^2$,
$\mathbb{E}_{n \in [N]}^{\log} (\Pi_{q,H} f)(n) g(n) \ge
\frac{\eta}{8} \mathbb{E}_{n \in [N]}^{\log} f(n) g(n) - \frac{\eta^2}{8}$. -/
theorem avg_max :
    ∃ c > 0, ∀ {N q H : ℕ} {η : ℝ}, 2 ≤ N → 1 ≤ q → 1 ≤ H → 0 < η →
      Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) < c * η ^ 2 →
      ∀ {f g : ℤ → ℂ}, IsNonnegOneBounded f → IsNonnegOneBounded g →
        (η / 8) * (logAvg (intervalIcc N) (fun n ↦ f n * g n)).re - η ^ 2 / 8 ≤
          (logAvg (intervalIcc N) (fun n ↦ proj q H f n * g n)).re := by
  obtain ⟨c, hc_pos, hmax⟩ := maximal
  refine ⟨c, hc_pos, fun {N q H η} hN hq hH hη hlog {f g} hf hg ↦ ?_⟩
  let δ : ℝ := (logAvg (intervalIcc N) (fun n ↦ f n * g n)).re
  have hrhs_nn : 0 ≤ (logAvg (intervalIcc N) (fun n ↦ proj q H f n * g n)).re :=
    logAvg_re_nonneg (intervalIcc N) fun n _ ↦
      (nonnegOneBounded_mul_re_im (hf.proj q H) hg n).2.2
  by_cases hlt : δ < η
  · have hlhs_nonpos : (η / 8) * δ - η ^ 2 / 8 ≤ 0 := by nlinarith
    exact hlhs_nonpos.trans hrhs_nn
  · push Not at hlt
    have hδ_pos : 0 < δ := hη.trans_le hlt
    have hlog_δ : Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) < c * δ ^ 2 :=
      hlog.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hlt 2) hc_pos.le)
    have hmax_δ := hmax hN hq hH hδ_pos hlog_δ hf hg le_rfl
    have hlin : (η / 8) * δ - η ^ 2 / 8 ≤ δ ^ 2 / 8 := by nlinarith
    exact hlin.trans hmax_δ

end Papers.arxiv_2511_09365
