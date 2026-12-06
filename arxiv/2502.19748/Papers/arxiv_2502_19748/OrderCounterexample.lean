module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19748.EulerConvergence
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to `O(h)` Forward-Euler Convergence Without Piecewise Smoothness

This module constructs an explicit lacunary continuous, strictly positive, bounded base mortality
rate `lacunaryMuB` and proves `thm1_counterexample_non_oh_continuous_muB`, demonstrating that the
uniform `O(h)` Forward-Euler error bound in Theorem 1 (`arXiv:2502.19748v2`)
fails under continuity of `B_tilde` and `μ_B` alone when `IsPiecewiseSmoothOn` is omitted, both in
the full-horizon norm (`N₂ * h = maxAge τ_0max T`) and on every dyadic sub-horizon (`N₂ * h =
maxAge τ_0max T₁`). Proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Topology

/-! ## Lacunary Continuous Base Mortality Rate `lacunaryMuB` -/

private noncomputable def lacunaryTerm (m : ℕ) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ m * Real.cos (2 ^ (6 * m + 1) * Real.pi * τ)

/-- Continuous, strictly positive, bounded lacunary oscillatory base mortality rate. -/
@[nolint defsWithUnderscore]
noncomputable def lacunaryMuB (τ : ℝ) : ℝ :=
  3 + ∑' m : ℕ, (1 / 2 : ℝ) ^ m * Real.cos (2 ^ (6 * m + 1) * Real.pi * τ)

/-- Function-level unfolding of `lacunaryMuB`. -/
theorem lacunaryMuB_def :
    lacunaryMuB = fun τ ↦
      3 + ∑' m : ℕ, (1 / 2 : ℝ) ^ m * Real.cos (2 ^ (6 * m + 1) * Real.pi * τ) := by rfl

/-- Explicit series representation of `lacunaryMuB`. -/
theorem lacunaryMuB_apply (τ : ℝ) :
    lacunaryMuB τ =
      3 + ∑' m : ℕ, (1 / 2 : ℝ) ^ m * Real.cos (2 ^ (6 * m + 1) * Real.pi * τ) := by rfl

private lemma abs_lacunaryTerm_le (m : ℕ) (τ : ℝ) :
    |lacunaryTerm m τ| ≤ (1 / 2 : ℝ) ^ m := by
  rw [lacunaryTerm, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma summable_lacunaryTerm (τ : ℝ) : Summable (fun m ↦ lacunaryTerm m τ) :=
  Summable.of_norm_bounded summable_geometric_two fun m ↦ by
    simpa [Real.norm_eq_abs] using abs_lacunaryTerm_le m τ

/-- The lacunary base mortality rate `lacunaryMuB` is continuous on `ℝ`. -/
theorem continuous_lacunaryMuB : Continuous lacunaryMuB := by
  rw [lacunaryMuB_def]
  refine continuous_const.add (continuous_tsum (f := lacunaryTerm) (fun m ↦ by
    unfold lacunaryTerm; fun_prop) summable_geometric_two fun m τ ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_lacunaryTerm_le m τ

private lemma abs_tsum_lacunaryTerm_le (τ : ℝ) : |∑' m : ℕ, lacunaryTerm m τ| ≤ 2 := by
  have hhas : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    have h2 := summable_geometric_two.hasSum
    rw [tsum_geometric_two] at h2
    exact h2
  simpa [Real.norm_eq_abs] using
    tsum_of_norm_bounded (f := fun m ↦ lacunaryTerm m τ) hhas fun m ↦ by
      simpa [Real.norm_eq_abs] using abs_lacunaryTerm_le m τ

/-- Uniform positive lower bound `1 ≤ lacunaryMuB τ`. -/
theorem lacunaryMuB_ge_one (τ : ℝ) : 1 ≤ lacunaryMuB τ := by
  rw [lacunaryMuB_apply]
  have h := (abs_le.mp (abs_tsum_lacunaryTerm_le τ)).1
  dsimp only [lacunaryTerm] at h
  linarith

/-- Uniform upper bound `lacunaryMuB τ ≤ 5`. -/
theorem lacunaryMuB_le_five (τ : ℝ) : lacunaryMuB τ ≤ 5 := by
  rw [lacunaryMuB_apply]
  have h := (abs_le.mp (abs_tsum_lacunaryTerm_le τ)).2
  dsimp only [lacunaryTerm] at h
  linarith

/-! ## Grid Aliasing, Quadrature, and Exponential Comparison Helpers -/

private noncomputable def lacunaryHead (K : ℕ) (τ : ℝ) : ℝ :=
  3 + ∑ m ∈ Finset.range K, lacunaryTerm m τ

private noncomputable def lacunaryTail (K : ℕ) (τ : ℝ) : ℝ :=
  ∑' k : ℕ, lacunaryTerm (K + k) τ

private lemma lacunaryMuB_eq_head_add_tail (K : ℕ) (τ : ℝ) :
    lacunaryMuB τ = lacunaryHead K τ + lacunaryTail K τ := by
  have hs := (summable_lacunaryTerm τ).sum_add_tsum_nat_add K
  have hts : (∑' k : ℕ, lacunaryTerm (k + K) τ) = lacunaryTail K τ :=
    tsum_congr fun k ↦ by rw [add_comm]
  rw [show lacunaryMuB τ = 3 + ∑' m : ℕ, lacunaryTerm m τ from rfl, ← hs, hts, lacunaryHead]
  ring

private lemma continuous_lacunaryHead (K : ℕ) : Continuous (lacunaryHead K) := by
  unfold lacunaryHead
  refine continuous_const.add ?_
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact continuous_const
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (by unfold lacunaryTerm; fun_prop)

private lemma continuous_lacunaryTail (K : ℕ) : Continuous (lacunaryTail K) := by
  have h : lacunaryTail K = fun τ ↦ lacunaryMuB τ - lacunaryHead K τ :=
    funext fun τ ↦ eq_sub_of_add_eq' (lacunaryMuB_eq_head_add_tail K τ).symm
  rw [h]; exact continuous_lacunaryMuB.sub (continuous_lacunaryHead K)

private lemma lacunaryTerm_grid_eq (K m l : ℕ) :
    lacunaryTerm (K + m) ((l : ℝ) * (1 / 2 : ℝ) ^ (6 * K)) = (1 / 2 : ℝ) ^ (K + m) := by
  rw [lacunaryTerm]
  have hpow : (2 : ℝ) ^ (6 * (K + m) + 1) * (1 / 2 : ℝ) ^ (6 * K) =
      2 * ((2 : ℝ) ^ (6 * m)) := by
    rw [show 6 * (K + m) + 1 = 6 * K + (6 * m + 1) by ring, pow_add, pow_add, pow_one]
    have hinv : (2 : ℝ) ^ (6 * K) * (1 / 2 : ℝ) ^ (6 * K) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ((2 : ℝ) ^ (6 * m) * 2) * hinv
  have harg : (2 : ℝ) ^ (6 * (K + m) + 1) * Real.pi * ((l : ℝ) * (1 / 2 : ℝ) ^ (6 * K)) =
      ((l * 2 ^ (6 * m) : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linear_combination (l : ℝ) * Real.pi * hpow
  rw [harg, Real.cos_nat_mul_two_pi, mul_one]

private lemma lacunaryTail_grid_eq (K l : ℕ) :
    lacunaryTail K ((l : ℝ) * (1 / 2 : ℝ) ^ (6 * K)) = 2 * (1 / 2 : ℝ) ^ K := by
  rw [lacunaryTail]
  have heq : (fun k : ℕ ↦ lacunaryTerm (K + k) ((l : ℝ) * (1 / 2 : ℝ) ^ (6 * K))) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k :=
    funext fun k ↦ (lacunaryTerm_grid_eq K k l).trans (pow_add _ K k)
  rw [heq, tsum_mul_left, tsum_geometric_two]; ring

private lemma sum_range_intervalIntegral {f : ℝ → ℝ} (h : ℝ) (hf : Continuous f) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫ s in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f s =
      ∫ s in (0 : ℝ)..((n : ℝ) * h), f s := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

private lemma abs_lacunaryHead_sub_le (K : ℕ) (τ₁ τ₂ : ℝ) :
    |lacunaryHead K τ₁ - lacunaryHead K τ₂| ≤ (8 / 31 : ℝ) * 32 ^ K * |τ₁ - τ₂| := by
  let d : ℕ → ℝ → ℝ := fun m τ ↦
    -(1 / 2 : ℝ) ^ m * (2 ^ (6 * m + 1) * Real.pi) * Real.sin (2 ^ (6 * m + 1) * Real.pi * τ)
  have hderiv : ∀ τ : ℝ, HasDerivAt (lacunaryHead K) (∑ m ∈ Finset.range K, d m τ) τ := by
    intro τ; unfold lacunaryHead
    refine ((hasDerivAt_const τ 3).add (HasDerivAt.fun_sum fun m _ ↦ ?_)).congr_deriv
      (by ring)
    have hcos := (Real.hasDerivAt_cos (2 ^ (6 * m + 1) * Real.pi * τ)).comp τ
      (((hasDerivAt_id τ).const_mul (2 ^ (6 * m + 1) * Real.pi)).congr_deriv (mul_one _))
    exact (hcos.const_mul ((1 / 2 : ℝ) ^ m)).congr_deriv (by dsimp [d]; ring)
  have hbound : ∀ τ : ℝ, ‖∑ m ∈ Finset.range K, d m τ‖ ≤ (8 / 31 : ℝ) * 32 ^ K := fun τ ↦ by
    rw [Real.norm_eq_abs]
    have hsum : |∑ m ∈ Finset.range K, d m τ| ≤
        2 * Real.pi * ∑ m ∈ Finset.range K, (32 : ℝ) ^ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      dsimp [d]; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      have h32 : (1 / 2 : ℝ) ^ m * (2 ^ (6 * m + 1) * Real.pi) = 2 * Real.pi * (32 : ℝ) ^ m := by
        rw [pow_succ, show (6 * m : ℕ) = m + 5 * m by ring, pow_add]
        have h2 : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        have h32' : (2 : ℝ) ^ (5 * m) = (32 : ℝ) ^ m := by rw [pow_mul]; norm_num
        linear_combination (2 * Real.pi * (2 : ℝ) ^ (5 * m)) * h2 +
          (2 * Real.pi) * h32'
      calc (1 / 2 : ℝ) ^ m * (2 ^ (6 * m + 1) * Real.pi) * |Real.sin _|
          ≤ (1 / 2 : ℝ) ^ m * (2 ^ (6 * m + 1) * Real.pi) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 2 * Real.pi * (32 : ℝ) ^ m := by rw [mul_one, h32]
    have hgeom : ∑ m ∈ Finset.range K, (32 : ℝ) ^ m ≤ (32 : ℝ) ^ K / 31 := by
      rw [geom_sum_eq (by norm_num : (32 : ℝ) ≠ 1) K]
      have : (32 : ℝ) ^ K - 1 ≤ (32 : ℝ) ^ K := by linarith
      linarith
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range K, (32 : ℝ) ^ m :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc |∑ m ∈ Finset.range K, d m τ|
        ≤ 2 * Real.pi * ∑ m ∈ Finset.range K, (32 : ℝ) ^ m := hsum
      _ ≤ 8 * ((32 : ℝ) ^ K / 31) := mul_le_mul hpi hgeom hsum_nn (by norm_num)
      _ = (8 / 31 : ℝ) * 32 ^ K := by ring
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ ↦ (hderiv τ).hasDerivWithinAt) (fun τ _ ↦ hbound τ) trivial trivial

private lemma abs_lacunaryHead_riemann_sub_integral_le (K n j : ℕ) {h T₁ : ℝ}
    (hh : h = (1 / 2 : ℝ) ^ (6 * K)) (hT₁ : (n : ℝ) * h = T₁) :
    |h * ∑ i ∈ Finset.range n, lacunaryHead K (((i + j : ℕ) : ℝ) * h) -
      ∫ s in (0 : ℝ)..T₁, lacunaryHead K (s + (j : ℝ) * h)| ≤
      (8 / 31 : ℝ) * T₁ * (1 / 2 : ℝ) ^ K := by
  have hh_nn : 0 ≤ h := by rw [hh]; positivity
  have hcomp : Continuous (fun s ↦ lacunaryHead K (s + (j : ℝ) * h)) :=
    (continuous_lacunaryHead K).comp (continuous_id.add continuous_const)
  rw [← hT₁, ← sum_range_intervalIntegral h hcomp n, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpanel : ∀ i ∈ Finset.range n,
      |h * lacunaryHead K (((i + j : ℕ) : ℝ) * h) -
        ∫ s in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), lacunaryHead K (s + (j : ℝ) * h)| ≤
        (8 / 31 : ℝ) * 32 ^ K * h * h := fun i _ ↦ by
    set a := (i : ℝ) * h
    set b := ((i + 1 : ℕ) : ℝ) * h
    have hab : a ≤ b := by dsimp [a, b]; gcongr; exact i.le_succ
    have hba : b - a = h := by dsimp [a, b]; push_cast; ring
    have hconst : h * lacunaryHead K (((i + j : ℕ) : ℝ) * h) =
        ∫ _ in a..b, lacunaryHead K (((i + j : ℕ) : ℝ) * h) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hcomp.intervalIntegrable a b)]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab (intervalIntegrable_const.sub
      (hcomp.intervalIntegrable a b)).abs
      (intervalIntegrable_const (c := (8 / 31 : ℝ) * 32 ^ K * h)) fun s hs ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, hba]; ring)
    have hdist : |(((i + j : ℕ) : ℝ) * h) - (s + (j : ℝ) * h)| ≤ h := by
      rw [show (((i + j : ℕ) : ℝ) * h) - (s + (j : ℝ) * h) = a - s by dsimp [a]; push_cast; ring,
        abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
      linarith [hs.2, hba]
    exact (abs_lacunaryHead_sub_le K _ _).trans
      (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ (8 / 31 : ℝ) * 32 ^ K))
  have hpow32 : (32 : ℝ) ^ K * h = (1 / 2 : ℝ) ^ K := by
    rw [hh, show 6 * K = 5 * K + K by ring, pow_add, ← mul_assoc]
    have h1 : (32 : ℝ) ^ K * (1 / 2 : ℝ) ^ (5 * K) = 1 := by
      rw [pow_mul, ← mul_pow]; norm_num
    rw [h1, one_mul]
  calc ∑ i ∈ Finset.range n, |h * lacunaryHead K (((i + j : ℕ) : ℝ) * h) -
        ∫ s in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), lacunaryHead K (s + (j : ℝ) * h)|
      ≤ ∑ _ ∈ Finset.range n, (8 / 31 : ℝ) * 32 ^ K * h * h :=
        Finset.sum_le_sum hpanel
    _ = ((n : ℝ) * h) * ((8 / 31 : ℝ) * ((32 : ℝ) ^ K * h)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = (8 / 31 : ℝ) * ((n : ℝ) * h) * (1 / 2 : ℝ) ^ K := by rw [hpow32]; ring

private lemma abs_lacunaryTail_integral_le (K : ℕ) {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (τ₀ : ℝ) :
    |∫ s in (0 : ℝ)..T₁, lacunaryTail K (s + τ₀)| ≤ (1 / 2 : ℝ) ^ (7 * K) := by
  have hterm_int : ∀ m : ℕ, |∫ s in (0 : ℝ)..T₁, lacunaryTerm m (s + τ₀)| ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (7 * m) := fun m ↦ by
    let F : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) ^ m / (2 ^ (6 * m + 1) * Real.pi) *
        Real.sin (2 ^ (6 * m + 1) * Real.pi * (s + τ₀))
    have hF : ∀ s ∈ uIcc (0 : ℝ) T₁, HasDerivAt F (lacunaryTerm m (s + τ₀)) s := fun s _ ↦ by
      have harg : HasDerivAt (fun t ↦ 2 ^ (6 * m + 1) * Real.pi * (t + τ₀))
          (2 ^ (6 * m + 1) * Real.pi) s := by
        simpa using ((hasDerivAt_id s).add_const τ₀).const_mul (2 ^ (6 * m + 1) * Real.pi)
      have hsin := (Real.hasDerivAt_sin _).comp s harg
      refine (hsin.const_mul ((1 / 2 : ℝ) ^ m / (2 ^ (6 * m + 1) * Real.pi))).congr_deriv ?_
      rw [lacunaryTerm]
      have hne : (2 : ℝ) ^ (6 * m + 1) * Real.pi ≠ 0 :=
        mul_ne_zero (by positivity) Real.pi_ne_zero
      field_simp
    have hftc : ∫ s in (0 : ℝ)..T₁, lacunaryTerm m (s + τ₀) = F T₁ - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by dsimp [lacunaryTerm]; fun_prop) _ _)
    rw [hftc]
    have hcoeff : |(1 / 2 : ℝ) ^ m / (2 ^ (6 * m + 1) * Real.pi)| * 2 =
        (1 / Real.pi) * (1 / 2 : ℝ) ^ (7 * m) := by
      rw [abs_of_nonneg (by positivity), show 6 * m + 1 = 1 + 6 * m by ring, pow_add, pow_one,
        show 7 * m = m + 6 * m by ring, pow_add]
      have hinv : (1 / 2 : ℝ) ^ (6 * m) = ((2 : ℝ) ^ (6 * m))⁻¹ := by
        rw [one_div, inv_pow]
      rw [hinv]; field_simp
    have hsin1 := Real.abs_sin_le_one (2 ^ (6 * m + 1) * Real.pi * (T₁ + τ₀))
    have hsin0 := Real.abs_sin_le_one (2 ^ (6 * m + 1) * Real.pi * (0 + τ₀))
    have hsin2 : |Real.sin (2 ^ (6 * m + 1) * Real.pi * (T₁ + τ₀)) -
        Real.sin (2 ^ (6 * m + 1) * Real.pi * (0 + τ₀))| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hsin1, hsin0])
    have hpi : 1 / Real.pi ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    calc |F T₁ - F 0|
        = |(1 / 2 : ℝ) ^ m / (2 ^ (6 * m + 1) * Real.pi)| *
            |Real.sin (2 ^ (6 * m + 1) * Real.pi * (T₁ + τ₀)) -
              Real.sin (2 ^ (6 * m + 1) * Real.pi * (0 + τ₀))| := by
          dsimp [F]; rw [← mul_sub, abs_mul]
      _ ≤ |(1 / 2 : ℝ) ^ m / (2 ^ (6 * m + 1) * Real.pi)| * 2 :=
          mul_le_mul_of_nonneg_left hsin2 (abs_nonneg _)
      _ = (1 / Real.pi) * (1 / 2 : ℝ) ^ (7 * m) := hcoeff
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (7 * m) :=
          mul_le_mul_of_nonneg_right hpi (by positivity)
  let μIoc : Measure ℝ := volume.restrict (Ioc 0 T₁)
  have hI_int : ∀ k : ℕ, Integrable (fun s ↦ lacunaryTerm (K + k) (s + τ₀)) μIoc := fun k ↦
    ((show Continuous (fun s ↦ lacunaryTerm (K + k) (s + τ₀)) by
      dsimp [lacunaryTerm]; fun_prop).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hI_norm : ∀ k : ℕ, ∫ s, ‖lacunaryTerm (K + k) (s + τ₀)‖ ∂μIoc ≤
      T₁ * (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hle : ∫ s in Ioc 0 T₁, |lacunaryTerm (K + k) (s + τ₀)| ≤
        ∫ _ in Ioc 0 T₁, (1 / 2 : ℝ) ^ (K + k) :=
      setIntegral_mono_on (hI_int k).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun s _ ↦ abs_lacunaryTerm_le (K + k) (s + τ₀)
    simpa [μIoc, Real.norm_eq_abs, setIntegral_const, Real.volume_real_Ioc_of_le hT₁, pow_add,
      mul_assoc] using hle
  have hsum_norm : Summable fun k : ℕ ↦ ∫ s, ‖lacunaryTerm (K + k) (s + τ₀)‖ ∂μIoc :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hI_norm
      (summable_geometric_two.mul_left _)
  have hcomm : ∫ s in (0 : ℝ)..T₁, lacunaryTail K (s + τ₀) =
      ∑' k : ℕ, ∫ s in (0 : ℝ)..T₁, lacunaryTerm (K + k) (s + τ₀) := by
    simp only [intervalIntegral.integral_of_le hT₁, lacunaryTail]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hI_int hsum_norm).symm
  rw [hcomm]
  have hhas : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (7 * K) * (1 / 2 : ℝ) ^ k)
      ((1 / 2 : ℝ) ^ (7 * K)) := by
    have h1 := (summable_geometric_two.hasSum).mul_left ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (7 * K))
    rw [tsum_geometric_two,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (7 * K) * 2 = (1 / 2 : ℝ) ^ (7 * K) by ring] at h1
    exact h1
  have htsum := tsum_of_norm_bounded
    (f := fun k : ℕ ↦ ∫ s in (0 : ℝ)..T₁, lacunaryTerm (K + k) (s + τ₀)) hhas fun k ↦ by
    rw [Real.norm_eq_abs]
    refine (hterm_int (K + k)).trans ?_
    rw [show 7 * (K + k) = 7 * K + 7 * k by ring, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  simpa [Real.norm_eq_abs] using htsum

private lemma lacunary_riemann_sub_integral_ge (K n j : ℕ) {h T₁ : ℝ}
    (hh : h = (1 / 2 : ℝ) ^ (6 * K)) (hT₁ : (n : ℝ) * h = T₁) (hT₁_pos : 0 < T₁)
    (hh_small : h ≤ T₁ / 5) :
    (3 / 2 : ℝ) * T₁ * (1 / 2 : ℝ) ^ K ≤
      h * ∑ i ∈ Finset.range n, lacunaryMuB (((i + j : ℕ) : ℝ) * h) -
        ∫ s in (0 : ℝ)..T₁, lacunaryMuB (s + (j : ℝ) * h) := by
  have hsum_split :
      h * ∑ i ∈ Finset.range n, lacunaryMuB (((i + j : ℕ) : ℝ) * h) =
        h * ∑ i ∈ Finset.range n, lacunaryHead K (((i + j : ℕ) : ℝ) * h) +
          h * ∑ i ∈ Finset.range n, lacunaryTail K (((i + j : ℕ) : ℝ) * h) := by
    simp only [lacunaryMuB_eq_head_add_tail K, Finset.sum_add_distrib, mul_add]
  have hint_split :
      ∫ s in (0 : ℝ)..T₁, lacunaryMuB (s + (j : ℝ) * h) =
        (∫ s in (0 : ℝ)..T₁, lacunaryHead K (s + (j : ℝ) * h)) +
          ∫ s in (0 : ℝ)..T₁, lacunaryTail K (s + (j : ℝ) * h) := by
    have hch : Continuous (fun s ↦ lacunaryHead K (s + (j : ℝ) * h)) :=
      (continuous_lacunaryHead K).comp (continuous_id.add continuous_const)
    have hct : Continuous (fun s ↦ lacunaryTail K (s + (j : ℝ) * h)) :=
      (continuous_lacunaryTail K).comp (continuous_id.add continuous_const)
    rw [← intervalIntegral.integral_add (hch.intervalIntegrable _ _) (hct.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ ↦ lacunaryMuB_eq_head_add_tail K _
  have htail_sum :
      h * ∑ i ∈ Finset.range n, lacunaryTail K (((i + j : ℕ) : ℝ) * h) =
        2 * T₁ * (1 / 2 : ℝ) ^ K := by
    have hconst : ∑ i ∈ Finset.range n, lacunaryTail K (((i + j : ℕ) : ℝ) * h) =
        (n : ℝ) * (2 * (1 / 2 : ℝ) ^ K) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hh ▸ lacunaryTail_grid_eq K (i + j), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hconst, ← mul_assoc, mul_comm h (n : ℝ), hT₁]; ring
  have hhead := (abs_le.mp (abs_lacunaryHead_riemann_sub_integral_le K n j hh hT₁)).1
  have htail_int := (abs_le.mp (abs_lacunaryTail_integral_le K hT₁_pos.le ((j : ℝ) * h))).2
  have hpow7 : (1 / 2 : ℝ) ^ (7 * K) = h * (1 / 2 : ℝ) ^ K := by
    rw [hh, show 7 * K = 6 * K + K by ring, pow_add]
  have hh_pow : (1 / 2 : ℝ) ^ (7 * K) ≤ (1 / 5 : ℝ) * (T₁ * (1 / 2) ^ K) := by
    rw [hpow7]
    exact (mul_le_mul_of_nonneg_right hh_small (by positivity)).trans_eq (by ring)
  set Xv : ℝ := T₁ * (1 / 2) ^ K
  have hXv_nn : 0 ≤ Xv := mul_nonneg hT₁_pos.le (by positivity)
  have hhead' : -(8 / 31 * Xv) ≤
      h * ∑ i ∈ Finset.range n, lacunaryHead K (((i + j : ℕ) : ℝ) * h) -
        ∫ s in (0 : ℝ)..T₁, lacunaryHead K (s + (j : ℝ) * h) := by
    simpa [Xv, mul_assoc] using hhead
  have htail' : ∫ s in (0 : ℝ)..T₁, lacunaryTail K (s + (j : ℝ) * h) ≤ 1 / 5 * Xv := by
    simpa [Xv] using htail_int.trans hh_pow
  have hnum : (3 / 2 : ℝ) * Xv ≤ 2 * Xv - 8 / 31 * Xv - 1 / 5 * Xv := by
    calc (3 / 2 : ℝ) * Xv ≤ (2 - 8 / 31 - 1 / 5 : ℝ) * Xv :=
          mul_le_mul_of_nonneg_right (by norm_num) hXv_nn
      _ = 2 * Xv - 8 / 31 * Xv - 1 / 5 * Xv := by ring
  rw [hsum_split, hint_split, htail_sum, mul_assoc (3 / 2 : ℝ), mul_assoc (2 : ℝ)]
  change (3 / 2 : ℝ) * Xv ≤ _ + 2 * Xv - _
  linarith [hhead', htail', hnum]

private lemma lacunary_shift_integral_diff_le (T₁ σ₁ σ₂ : ℝ) :
    |(∫ s in (0 : ℝ)..T₁, lacunaryMuB (s + σ₁)) -
      ∫ s in (0 : ℝ)..T₁, lacunaryMuB (s + σ₂)| ≤ 10 * |σ₁ - σ₂| := by
  have hcum : ∀ a b : ℝ,
      |cumulativeMortality lacunaryMuB a - cumulativeMortality lacunaryMuB b| ≤ 5 * |a - b| := by
    intro a b
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm (cumulativeMortality _ _), abs_sub_comm a]
      exact this b a (le_of_not_ge hab)
    rw [cumulativeMortality_apply, cumulativeMortality_apply,
      ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_lacunaryMuB.intervalIntegrable 0 a)
        (continuous_lacunaryMuB.intervalIntegrable a b),
      show (∫ s in 0..a, lacunaryMuB s) -
        ((∫ s in 0..a, lacunaryMuB s) + ∫ s in a..b, lacunaryMuB s) =
        -(∫ s in a..b, lacunaryMuB s) by ring,
      abs_neg, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab
      (continuous_lacunaryMuB.abs.intervalIntegrable a b) intervalIntegrable_const fun s _ ↦ ?_
      ).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    rw [abs_of_nonneg (by linarith [lacunaryMuB_ge_one s])]
    exact lacunaryMuB_le_five s
  rw [integral_comp_add_right_eq_cumulativeMortality_sub continuous_lacunaryMuB T₁ σ₁,
    integral_comp_add_right_eq_cumulativeMortality_sub continuous_lacunaryMuB T₁ σ₂,
    show (cumulativeMortality lacunaryMuB (T₁ + σ₁) - cumulativeMortality lacunaryMuB σ₁) -
      (cumulativeMortality lacunaryMuB (T₁ + σ₂) - cumulativeMortality lacunaryMuB σ₂) =
      (cumulativeMortality lacunaryMuB (T₁ + σ₁) - cumulativeMortality lacunaryMuB (T₁ + σ₂)) -
        (cumulativeMortality lacunaryMuB σ₁ - cumulativeMortality lacunaryMuB σ₂) by ring]
  have h1 := hcum (T₁ + σ₁) (T₁ + σ₂)
  have h2 := hcum σ₁ σ₂
  rw [show (T₁ + σ₁) - (T₁ + σ₂) = σ₁ - σ₂ by ring] at h1
  exact (abs_sub _ _).trans (by linarith)

private lemma isPiecewiseSmoothOn_unitIndicator :
    IsPiecewiseSmoothOn ((Icc 0 (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) 0 1 := by
  classical
  rw [isPiecewiseSmoothOn_iff]; intro _
  refine ⟨⟨1, fun x hx ↦ by simp [Set.indicator_of_mem hx]⟩,
    {0, 1}, by simp, by simp, fun p hp ↦ ?_, fun u hu v hv huv _ ↦ ?_⟩
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_singleton.mp hp with rfl; exact ⟨zero_le_one, le_rfl⟩
  · have hu' : u = 0 ∨ u = 1 := by simpa using hu
    have hv' : v = 0 ∨ v = 1 := by simpa using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd huv (lt_irrefl _)
    · exact ⟨fun _ ↦ 1, contDiffOn_const, fun x hx ↦
        Set.indicator_of_mem (Ioo_subset_Icc_self hx) _⟩
    · exact absurd (lt_of_le_of_lt zero_le_one huv) (lt_irrefl _)
    · exact absurd huv (lt_irrefl _)

private lemma deathRate_counterexample (w τ : ℝ) :
    deathRate 0 1 1 1 1 lacunaryMuB w τ = lacunaryMuB τ + Real.exp (-w) := by
  rw [deathRate_apply]; ring

private lemma exact_initCohort_counterexample {T_star T₁ : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT1 : T₁ ∈ Icc 0 T_star)
    (hsol : IsCharacteristicSolution 1 1 1 1 0 0 1 1 1 1 1 1 T_star
      (fun _ ↦ 1) lacunaryMuB ((Icc 0 (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) x u)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc 0 (1 : ℝ)) :
    u T₁ (T₁ + τ₀) = Real.exp (-∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + τ₀) + Real.exp (-x s))) := by
  rw [initialCohort_eq_exp hsol continuous_lacunaryMuB.continuousOn hτ₀.1 hT1,
    Set.indicator_of_mem hτ₀, one_mul]
  congr 2
  exact intervalIntegral.integral_congr fun s _ ↦ deathRate_counterexample (x s) (s + τ₀)

private lemma eulerPredator_initCohort_eq (h : ℝ) {N₁ N₂ : ℕ} (u₀ : ℝ → ℝ)
    {n j : ℕ} (hnj : n + j ≤ N₂) :
    eulerPredator 1 1 1 1 0 0 1 1 1 1 1 (fun _ ↦ 1) lacunaryMuB h N₁ N₂ 1 u₀ n (n + j) =
      u₀ ((j : ℝ) * h) * ∏ i ∈ Finset.range n,
        (1 - h * (lacunaryMuB (((i + j : ℕ) : ℝ) * h) +
          Real.exp (-eulerPrey 1 1 1 1 0 0 1 1 1 1 1 (fun _ ↦ 1) lacunaryMuB h N₁ N₂ 1 u₀ i))) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, eulerPredator_zero, eulerInitPredator_of_le h (Nat.zero_add j ▸ hnj),
      Finset.range_zero, Finset.prod_empty, mul_one]
  | succ k ih =>
    have hk_le : k + j + 1 ≤ N₂ := by omega
    rw [show k + 1 + j = k + j + 1 by omega, eulerPredator_succ,
      eulerPredatorStep_succ_of_le _ _ _ _ _ _ _ _ _ h hk_le, ih (by omega),
      deathRate_counterexample, Finset.prod_range_succ]
    ring

private lemma one_sub_exp_neg_ge_half {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / 2 ≤ 1 - Real.exp (-y) := by
  have hexp : Real.exp (-y) ≤ (1 + y)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])
  have h1y : 0 < 1 + y := by linarith
  have hdiv : y / 2 ≤ 1 - (1 + y)⁻¹ := by
    rw [show 1 - (1 + y)⁻¹ = y / (1 + y) by field_simp; ring]
    exact div_le_div_of_nonneg_left hy0 h1y (by linarith)
  linarith

private lemma not_oh_bound_of_dyadic_pair
    {T_star T₁ T_dom : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hTstar : T_star ∈ Ioc (0 : ℝ) 1)
    (hT1 : T₁ ∈ Ioc (0 : ℝ) T_star)
    (hTdom : T_dom ∈ Icc T₁ 1)
    (hT1_dyad : ∃ m_num m_pow : ℕ, 0 < m_num ∧ T₁ = (m_num : ℝ) / 2 ^ m_pow)
    (hTdom_dyad : ∃ d_num d_pow : ℕ, 0 < d_num ∧ T_dom = (d_num : ℝ) / 2 ^ d_pow)
    (hsol : IsCharacteristicSolution 1 1 1 1 0 0 1 1 1 1 1 1 T_star
      (fun _ ↦ 1) lacunaryMuB ((Icc 0 (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) x u) :
    ¬ ∃ h_max A : ℝ, 0 < h_max ∧ 0 ≤ A ∧
      ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ → N₁ ≤ N₂ →
        (N₁ : ℝ) * h = 1 → (N₂ : ℝ) * h = maxAge 1 T_dom →
        ∀ n : ℕ, (n : ℝ) * h ≤ T₁ →
          ‖eulerTrajectoryLp 1 1 1 1 0 0 1 1 1 1 1 (fun _ ↦ 1) lacunaryMuB
            h N₁ N₂ 1 ((Icc 0 (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) n -
            exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h := by
  rintro ⟨h_max, A, hhmax_pos, hA_nn, hbound⟩
  let u₀ : ℝ → ℝ := (Icc 0 (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨m_num, m_pow, _, hT1_eq⟩ := hT1_dyad
  obtain ⟨d_num, d_pow, _, hTdom_eq⟩ := hTdom_dyad
  have hu₀_sm : IsPiecewiseSmoothOn u₀ 0 1 := isPiecewiseSmoothOn_unitIndicator
  have hu₀_supp : ∀ τ, 1 < τ → u₀ τ = 0 :=
    fun τ hτ ↦ Set.indicator_of_notMem (fun h ↦ by linarith [h.2]) _
  have hμB_cont : ContinuousOn lacunaryMuB (Ici 0) := continuous_lacunaryMuB.continuousOn
  have hB_meas : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ici 0)) :=
    continuous_const.aestronglyMeasurable
  have hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |(1 : ℝ)| ≤ B₀ := ⟨1, fun _ _ ↦ by norm_num⟩
  obtain ⟨R_sol, hRsol_nn, hRsol⟩ := exists_yNorm_bound_of_isCharacteristicSolution
    hsol hμB_cont hB_bdd zero_le_one hu₀_supp hTstar.1.le
  obtain ⟨L_x, hLx_nn, hx_lip⟩ := lipschitz_prey_of_isCharacteristicSolution
    hTstar.1.le zero_le_one zero_le_one hu₀_supp hμB_cont hB_bdd hsol
  have hx_cont : ContinuousOn x (Icc 0 T_star) := continuousOn_prey_of_isCharacteristicSolution hsol
  have hT1_pos : 0 < T₁ := hT1.1
  have hT1_Icc : T₁ ∈ Icc 0 T_star := ⟨hT1.1.le, hT1.2⟩
  let R_exp : ℝ := R_sol + 1
  let c_min : ℝ := Real.exp (-(5 + Real.exp R_sol))
  let C_x : ℝ := T₁ * Real.exp R_exp * (A + L_x)
  have hcmin_pos : 0 < c_min := Real.exp_pos _
  have hCx_nn : 0 ≤ C_x := by dsimp [C_x]; positivity
  let ε : ℝ := min h_max (min (1 / (5 + Real.exp R_exp)) (min (1 / (A + 1))
    (min (T₁ / 5) (min (T₁ / (2 * (C_x + 1))) (min (c_min * T₁ / 40)
      (c_min * T₁ / (8 * (A + 1))))))))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min hhmax_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (div_pos hT1.1 (by norm_num)) (lt_min (div_pos hT1.1 (by positivity))
        (lt_min (div_pos (mul_pos hcmin_pos hT1.1) (by norm_num))
          (div_pos (mul_pos hcmin_pos hT1.1) (by positivity)))))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (Iio_mem_nhds hε_pos))
  let K : ℕ := max K₀ (max (max m_pow d_pow) 1)
  have hK_ge_K₀ : K₀ ≤ K := le_max_left _ _
  have hK_mpow : m_pow ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_dpow : d_pow ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_one : 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hpowK_lt : (1 / 2 : ℝ) ^ K < ε := hK₀ K hK_ge_K₀
  let h : ℝ := (1 / 2 : ℝ) ^ (6 * K)
  let N₁ : ℕ := 2 ^ (6 * K)
  let n : ℕ := m_num * 2 ^ (6 * K - m_pow)
  let N₂ : ℕ := 2 ^ (6 * K) + d_num * 2 ^ (6 * K - d_pow)
  let J : ℕ := 2 ^ (6 * K - 1)
  have hh_pos : 0 < h := by positivity
  have hpow5_le : (1 / 2 : ℝ) ^ (5 * K) ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hh_le_powK : h ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hh_lt_ε : h < ε := hh_le_powK.trans_lt hpowK_lt
  have hh_le_hmax : h ≤ h_max := hh_lt_ε.le.trans (min_le_left _ _)
  have hN2_pos : 0 < N₂ := by dsimp [N₂]; positivity
  have hN12 : N₁ ≤ N₂ := Nat.le_add_right _ _
  have hN1τ : (N₁ : ℝ) * h = 1 := by
    dsimp [N₁, h]; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have hnT1 : (n : ℝ) * h = T₁ := by
    have hpow : (2 : ℝ) ^ (6 * K) = (2 : ℝ) ^ (6 * K - m_pow) * (2 : ℝ) ^ m_pow := by
      have hm_le : m_pow ≤ 6 * K := hK_mpow.trans (Nat.le_mul_of_pos_left K (by norm_num))
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    dsimp [n, h]
    rw [hT1_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (1 / 2 : ℝ) ^ (6 * K) = ((2 : ℝ) ^ (6 * K))⁻¹ by rw [one_div, inv_pow],
      hpow, mul_inv]
    have hp1 : (2 : ℝ) ^ (6 * K - m_pow) ≠ 0 := by positivity
    have hp2 : (2 : ℝ) ^ m_pow ≠ 0 := by positivity
    field_simp
  have hN2τ : (N₂ : ℝ) * h = maxAge 1 T_dom := by
    dsimp [N₂, h]; rw [maxAge_apply, hTdom_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, add_mul]
    have h1 : (2 : ℝ) ^ (6 * K) * (1 / 2 : ℝ) ^ (6 * K) = 1 := by rw [← mul_pow]; norm_num
    have h2 : (d_num : ℝ) * (2 : ℝ) ^ (6 * K - d_pow) * (1 / 2 : ℝ) ^ (6 * K) =
        (d_num : ℝ) / 2 ^ d_pow := by
      have hpow : (2 : ℝ) ^ (6 * K) = (2 : ℝ) ^ (6 * K - d_pow) * (2 : ℝ) ^ d_pow := by
        have hd_le : d_pow ≤ 6 * K := hK_dpow.trans (Nat.le_mul_of_pos_left K (by norm_num))
        rw [← pow_add, Nat.sub_add_cancel hd_le]
      rw [show (1 / 2 : ℝ) ^ (6 * K) = ((2 : ℝ) ^ (6 * K))⁻¹ by rw [one_div, inv_pow],
        hpow, mul_inv]
      have hp1 : (2 : ℝ) ^ (6 * K - d_pow) ≠ 0 := by positivity
      have hp2 : (2 : ℝ) ^ d_pow ≠ 0 := by positivity
      field_simp
    rw [h1, h2]
  have hJh : (J : ℝ) * h = 1 / 2 := by
    have hpow : (1 / 2 : ℝ) ^ (6 * K) = (1 / 2 : ℝ) ^ (6 * K - 1) * (1 / 2 : ℝ) := by
      have h1 : 1 ≤ 6 * K := hK_one.trans (Nat.le_mul_of_pos_left K (by norm_num))
      rw [← pow_succ, Nat.sub_add_cancel h1]
    dsimp [J, h]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow, ← mul_assoc,
      show (2 : ℝ) ^ (6 * K - 1) * (1 / 2 : ℝ) ^ (6 * K - 1) = 1 by rw [← mul_pow]; norm_num,
      one_mul]
  have hJ_pos : 0 < J := by dsimp [J]; positivity
  have hnJ_lt : n + J < N₂ := by
    have hmul : ((n + J : ℕ) : ℝ) * h < (N₂ : ℝ) * h := by
      rw [Nat.cast_add, add_mul, hnT1, hJh, hN2τ, maxAge_apply]
      linarith [hTdom.1]
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hmul hh_pos.le)
  let X := eulerPrey 1 1 1 1 0 0 1 1 1 1 1 (fun _ ↦ 1) lacunaryMuB h N₁ N₂ 1 u₀
  let U := eulerPredator 1 1 1 1 0 0 1 1 1 1 1 (fun _ ↦ 1) lacunaryMuB h N₁ N₂ 1 u₀
  have hX_err : ∀ i ≤ n, |X i - x ((i : ℝ) * h)| ≤ A * h := fun i hi ↦ by
    have hi_le : (i : ℝ) * h ≤ T₁ :=
      hnT1 ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh_pos.le
    have hbi := hbound hh_pos hh_le_hmax hN2_pos hN12 hN1τ hN2τ i hi_le
    simpa [X, u₀, eulerTrajectoryLp_apply, eulerStateLp_fst, exactStateLp_fst] using
      (abs_fst_le_norm_preyPredatorSpace ((N₂ : ℝ) * h) _).trans hbi
  have hAh_le1 : A * h ≤ 1 := by
    have hlt : h ≤ 1 / (A + 1) := hh_lt_ε.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    calc A * h ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left hlt hA_nn
      _ ≤ (A + 1) * (1 / (A + 1)) := by gcongr; linarith
      _ = 1 := mul_one_div_cancel (by positivity)
  have hX_bdd : ∀ i < n, |X i| ≤ R_exp := fun i hi ↦ by
    have hiT : (i : ℝ) * h ∈ Icc 0 T_star := ⟨by positivity,
      (hnT1 ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hh_pos.le).trans hT1.2⟩
    calc |X i| ≤ |X i - x ((i : ℝ) * h)| + |x ((i : ℝ) * h)| := by
          simpa using abs_add_le (X i - x ((i : ℝ) * h)) (x ((i : ℝ) * h))
      _ ≤ A * h + R_sol := add_le_add (hX_err i hi.le) (hRsol _ hiT).1
      _ ≤ 1 + R_sol := add_le_add hAh_le1 le_rfl
      _ = R_exp := by dsimp [R_exp]; ring
  have hprey_cmp : |h * ∑ i ∈ Finset.range n, Real.exp (-X i) -
      ∫ s in (0 : ℝ)..T₁, Real.exp (-x s)| ≤ C_x * h := by
    have hexp_lip : ∀ {w₁ w₂ : ℝ}, |w₁| ≤ R_exp → |w₂| ≤ R_exp →
        |Real.exp (-w₁) - Real.exp (-w₂)| ≤ Real.exp R_exp * |w₁ - w₂| := by
      intro w₁ w₂ hw₁ hw₂
      have h1 := abs_exp_sub_le (a := -w₁) (b := -w₂) (C := R_exp)
        ((neg_le_abs w₁).trans hw₁) ((neg_le_abs w₂).trans hw₂)
      rwa [show -w₁ - -w₂ = -(w₁ - w₂) by ring, abs_neg] at h1
    have hp1 : |h * ∑ i ∈ Finset.range n, Real.exp (-X i) -
        h * ∑ i ∈ Finset.range n, Real.exp (-x ((i : ℝ) * h))| ≤
        T₁ * Real.exp R_exp * A * h := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hh_pos]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i hi ↦ by
          have hi_lt : i < n := Finset.mem_range.mp hi
          have hiT : (i : ℝ) * h ∈ Icc 0 T_star := ⟨by positivity,
            (hnT1 ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_lt.le) hh_pos.le).trans hT1.2⟩
          exact (hexp_lip (hX_bdd i hi_lt)
            ((hRsol _ hiT).1.trans (by dsimp [R_exp]; linarith))).trans
            (mul_le_mul_of_nonneg_left (hX_err i hi_lt.le)
              (Real.exp_pos _).le))) hh_pos.le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc h * ((n : ℝ) * (Real.exp R_exp * (A * h)))
          = ((n : ℝ) * h) * Real.exp R_exp * A * h := by ring
        _ = T₁ * Real.exp R_exp * A * h := by rw [hnT1]
    have hx_ext_cont : Continuous (fun s ↦ Real.exp (-x (max 0 (min T_star s)))) :=
      Real.continuous_exp.comp (hx_cont.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hTstar.1.le (min_le_left _ _)⟩).neg
    have hint_ext : ∫ s in (0 : ℝ)..T₁, Real.exp (-x s) =
        ∫ s in (0 : ℝ)..T₁, Real.exp (-x (max 0 (min T_star s))) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT1.1.le] at hs
        rw [min_eq_right (hs.2.trans hT1.2), max_eq_right hs.1]
    have hp2 : |h * ∑ i ∈ Finset.range n, Real.exp (-x ((i : ℝ) * h)) -
        ∫ s in (0 : ℝ)..T₁, Real.exp (-x s)| ≤ T₁ * Real.exp R_exp * L_x * h := by
      rw [hint_ext, ← hnT1, ← sum_range_intervalIntegral h hx_ext_cont n, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpan : ∀ i ∈ Finset.range n,
          |h * Real.exp (-x ((i : ℝ) * h)) -
            ∫ s in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h),
              Real.exp (-x (max 0 (min T_star s)))| ≤ Real.exp R_exp * (L_x * h) * h :=
        fun i hi ↦ by
          have hi_lt : i < n := Finset.mem_range.mp hi
          set a := (i : ℝ) * h; set b := ((i + 1 : ℕ) : ℝ) * h
          have hab : a ≤ b := by dsimp [a, b]; gcongr; exact i.le_succ
          have hba : b - a = h := by dsimp [a, b]; push_cast; ring
          have hb_le : b ≤ T₁ := hnT1 ▸ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.succ_le_of_lt hi_lt)) hh_pos.le
          have hc : h * Real.exp (-x a) = ∫ _ in a..b, Real.exp (-x a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba]
          rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const
            (hx_ext_cont.intervalIntegrable a b)]
          refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
          refine (intervalIntegral.integral_mono_on hab (intervalIntegrable_const.sub
            (hx_ext_cont.intervalIntegrable a b)).abs
            (intervalIntegrable_const (c := Real.exp R_exp * (L_x * h))) fun s hs ↦ ?_).trans_eq
            (by rw [intervalIntegral.integral_const, smul_eq_mul, hba]; ring)
          have haT : a ∈ Icc 0 T_star := ⟨by positivity, (hab.trans hb_le).trans hT1.2⟩
          have hsT : s ∈ Icc 0 T_star := ⟨(by positivity : 0 ≤ a).trans hs.1,
            (hs.2.trans hb_le).trans hT1.2⟩
          rw [min_eq_right hsT.2, max_eq_right hsT.1]
          refine (hexp_lip ((hRsol _ haT).1.trans (by dsimp [R_exp]; linarith))
            ((hRsol _ hsT).1.trans (by dsimp [R_exp]; linarith))).trans ?_
          refine mul_le_mul_of_nonneg_left ((hx_lip a haT s hsT).trans ?_) (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_left ?_ hLx_nn
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]; linarith [hs.2, hba]
      calc ∑ i ∈ Finset.range n, _ ≤ ∑ _ ∈ Finset.range n, Real.exp R_exp * (L_x * h) * h :=
            Finset.sum_le_sum hpan
        _ = ((n : ℝ) * h) * Real.exp R_exp * L_x * h := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    exact (abs_sub_le _ _ _).trans ((add_le_add hp1 hp2).trans_eq (by dsimp [C_x]; ring))
  have hgrid_gap : ∀ j ≤ J,
      U n (n + j) ≤ u T₁ (T₁ + (j : ℝ) * h) - (c_min * T₁ / 2) * (1 / 2 : ℝ) ^ K := by
    intro j hj
    have hj_Icc : (j : ℝ) * h ∈ Icc 0 (1 : ℝ) := ⟨by positivity,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh_pos.le).trans (by linarith [hJh])⟩
    have hu0_j : u₀ ((j : ℝ) * h) = 1 := Set.indicator_of_mem hj_Icc _
    have hUn : U n (n + j) = ∏ i ∈ Finset.range n,
        (1 - h * (lacunaryMuB (((i + j : ℕ) : ℝ) * h) + Real.exp (-X i))) := by
      dsimp [U]
      rw [eulerPredator_initCohort_eq h u₀ ((Nat.add_le_add_left hj n).trans hnJ_lt.le),
        hu0_j, one_mul]
    have hfac_nn : ∀ i ∈ Finset.range n,
        0 ≤ 1 - h * (lacunaryMuB (((i + j : ℕ) : ℝ) * h) + Real.exp (-X i)) := fun i hi ↦ by
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hrate : lacunaryMuB (((i + j : ℕ) : ℝ) * h) + Real.exp (-X i) ≤ 5 + Real.exp R_exp :=
        add_le_add (lacunaryMuB_le_five _)
          (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hX_bdd i hi_lt)))
      have hh_bd : h ≤ 1 / (5 + Real.exp R_exp) := hh_lt_ε.le.trans ((min_le_right _ _).trans
        (min_le_left _ _))
      have hmul : h * (lacunaryMuB (((i + j : ℕ) : ℝ) * h) + Real.exp (-X i)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hrate hh_pos.le).trans
          ((mul_le_mul_of_nonneg_right hh_bd (by positivity)).trans_eq
            (one_div_mul_cancel (by positivity)))
      linarith
    have hprod_le : U n (n + j) ≤ Real.exp (-∑ i ∈ Finset.range n,
        h * (lacunaryMuB (((i + j : ℕ) : ℝ) * h) + Real.exp (-X i))) := by
      rw [hUn, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i hi ↦ hfac_nn i hi) fun i _ ↦ by
        linarith [Real.add_one_le_exp (-(h * (lacunaryMuB (((i + j : ℕ) : ℝ) * h) +
          Real.exp (-X i))))]
    have hmu_gap : (3 / 2 : ℝ) * T₁ * (1 / 2 : ℝ) ^ K ≤
        h * ∑ i ∈ Finset.range n, lacunaryMuB (((i + j : ℕ) : ℝ) * h) -
          ∫ s in (0 : ℝ)..T₁, lacunaryMuB (s + (j : ℝ) * h) :=
      lacunary_riemann_sub_integral_ge K n j rfl hnT1 hT1.1
        (hh_lt_ε.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))
    have hCx_small : C_x * h ≤ (1 / 2 : ℝ) * T₁ * (1 / 2 : ℝ) ^ K := by
      have hlt : (1 / 2 : ℝ) ^ (5 * K) ≤ T₁ / (2 * (C_x + 1)) :=
        hpow5_le.trans (hpowK_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
      have h6K : 6 * K = 5 * K + K := by ring
      rw [show h = (1 / 2 : ℝ) ^ (5 * K) * (1 / 2 : ℝ) ^ K from by
        dsimp [h]; rw [h6K, pow_add]]
      calc C_x * ((1 / 2 : ℝ) ^ (5 * K) * (1 / 2 : ℝ) ^ K)
          ≤ (C_x + 1) * ((1 / 2 : ℝ) ^ (5 * K) * (1 / 2 : ℝ) ^ K) := by
            gcongr; linarith
        _ ≤ (C_x + 1) * ((T₁ / (2 * (C_x + 1))) * (1 / 2 : ℝ) ^ K) := by
            gcongr
        _ = (1 / 2 : ℝ) * T₁ * (1 / 2 : ℝ) ^ K := by
            have : C_x + 1 ≠ 0 := by positivity
            field_simp
    have hprey_abs := (abs_le.mp hprey_cmp).1
    have hsum_ge : (∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + (j : ℝ) * h) + Real.exp (-x s))) +
        T₁ * (1 / 2 : ℝ) ^ K ≤ ∑ i ∈ Finset.range n,
          h * (lacunaryMuB (((i + j : ℕ) : ℝ) * h) + Real.exp (-X i)) := by
      have h1 : ∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + (j : ℝ) * h) + Real.exp (-x s)) =
          (∫ s in (0 : ℝ)..T₁, lacunaryMuB (s + (j : ℝ) * h)) +
            ∫ s in (0 : ℝ)..T₁, Real.exp (-x s) := by
        have hm : IntervalIntegrable (fun s ↦ lacunaryMuB (s + (j : ℝ) * h)) volume 0 T₁ :=
          (continuous_lacunaryMuB.comp (continuous_id.add continuous_const)).intervalIntegrable 0 T₁
        have hx_i : IntervalIntegrable (fun s ↦ Real.exp (-x s)) volume 0 T₁ :=
          (Real.continuous_exp.comp_continuousOn
            (hx_cont.mono (Icc_subset_Icc_right hT1.2)).neg).intervalIntegrable_of_Icc
              hT1.1.le
        exact intervalIntegral.integral_add hm hx_i
      rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      linarith
    have hexp_u : u T₁ (T₁ + (j : ℝ) * h) =
        Real.exp (-∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + (j : ℝ) * h) + Real.exp (-x s))) :=
      exact_initCohort_counterexample hT1_Icc hsol hj_Icc
    have hu_lb : c_min ≤ u T₁ (T₁ + (j : ℝ) * h) := by
      rw [hexp_u]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hint_ub : ∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + (j : ℝ) * h) + Real.exp (-x s)) ≤
          (5 + Real.exp R_sol) * T₁ := by
        have hm : IntervalIntegrable (fun s ↦ lacunaryMuB (s + (j : ℝ) * h)) volume 0 T₁ :=
          (continuous_lacunaryMuB.comp (continuous_id.add continuous_const)).intervalIntegrable 0 T₁
        have hx_i : IntervalIntegrable (fun s ↦ Real.exp (-x s)) volume 0 T₁ :=
          (Real.continuous_exp.comp_continuousOn
            (hx_cont.mono (Icc_subset_Icc_right hT1.2)).neg).intervalIntegrable_of_Icc
              hT1.1.le
        refine (intervalIntegral.integral_mono_on hT1.1.le (hm.add hx_i)
          (intervalIntegrable_const (c := 5 + Real.exp R_sol))
          fun s hs ↦ add_le_add (lacunaryMuB_le_five _) (Real.exp_le_exp.mpr ((neg_le_abs _).trans
            (hRsol _ ⟨hs.1, hs.2.trans hT1.2⟩).1))).trans_eq
            (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm])
      exact hint_ub.trans (mul_le_of_le_one_right (by positivity) (hT1.2.trans hTstar.2))
    have hprod_u : U n (n + j) ≤ u T₁ (T₁ + (j : ℝ) * h) * Real.exp (-(T₁ * (1 / 2 : ℝ) ^ K)) := by
      refine hprod_le.trans ((Real.exp_le_exp.mpr (neg_le_neg hsum_ge)).trans_eq ?_)
      rw [neg_add, Real.exp_add, hexp_u]
    have hgap1 : T₁ * (1 / 2 : ℝ) ^ K / 2 ≤ 1 - Real.exp (-(T₁ * (1 / 2 : ℝ) ^ K)) :=
      one_sub_exp_neg_ge_half (by positivity)
        ((mul_le_of_le_one_left (by positivity) (hT1.2.trans hTstar.2)).trans
          (pow_le_one₀ (by norm_num) (by norm_num)))
    have hu_pos : 0 ≤ u T₁ (T₁ + (j : ℝ) * h) := hcmin_pos.le.trans hu_lb
    have hgap2 : (c_min * T₁ / 2) * (1 / 2 : ℝ) ^ K ≤
        u T₁ (T₁ + (j : ℝ) * h) * (1 - Real.exp (-(T₁ * (1 / 2 : ℝ) ^ K))) := by
      calc (c_min * T₁ / 2) * (1 / 2 : ℝ) ^ K
          = c_min * (T₁ * (1 / 2 : ℝ) ^ K / 2) := by ring
        _ ≤ u T₁ (T₁ + (j : ℝ) * h) * (1 - Real.exp (-(T₁ * (1 / 2 : ℝ) ^ K))) :=
            mul_le_mul hu_lb hgap1 (by positivity) hu_pos
    rw [mul_one_sub] at hgap2
    linarith
  have hu_lip : ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ Icc 0 (1 : ℝ) → σ₂ ∈ Icc 0 (1 : ℝ) →
      |u T₁ (T₁ + σ₁) - u T₁ (T₁ + σ₂)| ≤ 10 * |σ₁ - σ₂| := by
    intro σ₁ σ₂ hσ₁ hσ₂
    rw [exact_initCohort_counterexample hT1_Icc hsol hσ₁,
      exact_initCohort_counterexample hT1_Icc hsol hσ₂]
    have hnonpos : ∀ σ : ℝ,
        -∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + σ) + Real.exp (-x s)) ≤ 0 := fun σ ↦
      neg_nonpos.mpr (intervalIntegral.integral_nonneg hT1.1.le fun s _ ↦
        add_nonneg (by linarith [lacunaryMuB_ge_one (s + σ)]) (Real.exp_pos _).le)
    have hexp := abs_exp_sub_le (hnonpos σ₁) (hnonpos σ₂)
    rw [Real.exp_zero, one_mul, neg_sub_neg] at hexp
    have hsplit : ∀ σ : ℝ,
        ∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + σ) + Real.exp (-x s)) =
          (∫ s in (0 : ℝ)..T₁, lacunaryMuB (s + σ)) + ∫ s in (0 : ℝ)..T₁, Real.exp (-x s) := fun σ ↦
      intervalIntegral.integral_add
        ((continuous_lacunaryMuB.comp (continuous_id.add continuous_const)).intervalIntegrable 0 T₁)
        ((Real.continuous_exp.comp_continuousOn
          (hx_cont.mono (Icc_subset_Icc_right hT1.2)).neg).intervalIntegrable_of_Icc
            hT1.1.le)
    have hdiff : |(∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + σ₂) + Real.exp (-x s))) -
        ∫ s in (0 : ℝ)..T₁, (lacunaryMuB (s + σ₁) + Real.exp (-x s))| ≤ 10 * |σ₁ - σ₂| := by
      rw [hsplit σ₁, hsplit σ₂, add_sub_add_right_eq_sub]
      exact (lacunary_shift_integral_diff_le T₁ σ₂ σ₁).trans_eq (by rw [abs_sub_comm])
    exact hexp.trans hdiff
  let δ : ℝ := (c_min * T₁ / 4) * (1 / 2 : ℝ) ^ K
  have hpt_err : ∀ τ ∈ Icc T₁ (T₁ + 1 / 2),
      δ ≤ |piecewiseLinearAge h N₂ (U n) τ - u T₁ τ| := fun τ hτ ↦ by
    obtain ⟨j, hj_lt, hτ_cell⟩ : ∃ j < J,
        τ ∈ Icc (((n + j : ℕ) : ℝ) * h) (((n + j + 1 : ℕ) : ℝ) * h) := by
      rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
      · refine ⟨J - 1, Nat.sub_lt hJ_pos Nat.zero_lt_one, ?_⟩
        have heq : n + (J - 1) + 1 = n + J := by omega
        have hleft : ((n + (J - 1) : ℕ) : ℝ) * h = T₁ + ((J - 1 : ℕ) : ℝ) * h := by
          rw [Nat.cast_add, add_mul, hnT1]
        have hright : ((n + (J - 1) + 1 : ℕ) : ℝ) * h = T₁ + 1 / 2 := by
          rw [heq, Nat.cast_add, add_mul, hnT1, hJh]
        rw [hleft, hright]
        exact ⟨by
          rw [Nat.cast_sub hJ_pos, Nat.cast_one, sub_mul, one_mul, hJh]
          linarith [hh_pos], le_rfl⟩
      · let j := ⌊(τ - T₁) / h⌋₊
        have hj0 : 0 ≤ (τ - T₁) / h := div_nonneg (sub_nonneg.mpr hτ.1) hh_pos.le
        have hj_lt_J : j < J := by
          rw [Nat.floor_lt hj0, div_lt_iff₀ hh_pos, hJh]; linarith
        refine ⟨j, hj_lt_J, ?_⟩
        have hfl := Nat.floor_le hj0
        have hlt1 := Nat.lt_floor_add_one ((τ - T₁) / h)
        rw [le_div_iff₀ hh_pos] at hfl
        rw [div_lt_iff₀ hh_pos] at hlt1
        constructor <;> push_cast <;> linarith [hnT1]
    have hθ_cell := piecewiseLinearAge_cell (U n) hh_pos
      ((Nat.add_le_add_left hj_lt.le n).trans_lt hnJ_lt) hτ_cell
    have hθ_nn : 0 ≤ (τ - ((n + j : ℕ) : ℝ) * h) / h :=
      div_nonneg (sub_nonneg.mpr hτ_cell.1) hh_pos.le
    have hθ_le : (τ - ((n + j : ℕ) : ℝ) * h) / h ≤ 1 := (div_le_one hh_pos).mpr (by
      push_cast at hτ_cell ⊢; linarith [hτ_cell.2])
    have hlin_le : piecewiseLinearAge h N₂ (U n) τ ≤ max (U n (n + j)) (U n (n + j + 1)) := by
      rw [hθ_cell]
      nlinarith [le_max_left (U n (n + j)) (U n (n + j + 1)),
        le_max_right (U n (n + j)) (U n (n + j + 1))]
    have h10h : 10 * h ≤ (c_min * T₁ / 4) * (1 / 2 : ℝ) ^ K := by
      have hlt : (1 / 2 : ℝ) ^ (5 * K) ≤ c_min * T₁ / 40 :=
        hpow5_le.trans (hpowK_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_left _ _)))))))
      have h6K : 6 * K = 5 * K + K := by ring
      rw [show h = (1 / 2 : ℝ) ^ (5 * K) * (1 / 2 : ℝ) ^ K from by
        dsimp [h]; rw [h6K, pow_add]]
      calc 10 * ((1 / 2 : ℝ) ^ (5 * K) * (1 / 2 : ℝ) ^ K)
          ≤ 10 * ((c_min * T₁ / 40) * (1 / 2 : ℝ) ^ K) := by gcongr
        _ = (c_min * T₁ / 4) * (1 / 2 : ℝ) ^ K := by ring
    have hτ_Icc : τ - T₁ ∈ Icc 0 (1 : ℝ) := ⟨sub_nonneg.mpr hτ.1, by linarith [hτ.2]⟩
    have hk_bound : ∀ k ∈ ({j, j + 1} : Finset ℕ), U n (n + k) ≤ u T₁ τ - δ := fun k hk ↦ by
      have hk_le : k ≤ J := by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hj_lt.le
        · rcases Finset.mem_singleton.mp hk' with rfl; exact hj_lt
      have hk_Icc : (k : ℝ) * h ∈ Icc 0 (1 : ℝ) := ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh_pos.le).trans (by linarith [hJh])⟩
      have hdist : |(k : ℝ) * h - (τ - T₁)| ≤ h := by
        rw [abs_le]
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · constructor <;> push_cast at hτ_cell ⊢ <;> linarith [hτ_cell.1, hτ_cell.2, hnT1]
        · rcases Finset.mem_singleton.mp hk' with rfl
          constructor <;> push_cast at hτ_cell ⊢ <;> linarith [hτ_cell.1, hτ_cell.2, hnT1]
      have hshift := (abs_le.mp ((hu_lip hk_Icc hτ_Icc).trans
        (mul_le_mul_of_nonneg_left hdist (by norm_num)))).2
      rw [show T₁ + (τ - T₁) = τ by ring] at hshift
      have hgap_k : U n (n + k) ≤ u T₁ (T₁ + (k : ℝ) * h) - 2 * δ := by
        have h2δ : (c_min * T₁ / 2) * (1 / 2 : ℝ) ^ K = 2 * δ := by dsimp [δ]; ring
        linarith [hgrid_gap k hk_le, h2δ]
      have h10h' : 10 * h ≤ δ := h10h
      linarith [hshift, hgap_k, h10h']
    have hmax_le : max (U n (n + j)) (U n (n + j + 1)) ≤ u T₁ τ - δ :=
      max_le (hk_bound j (by simp)) (show U n (n + (j + 1)) ≤ u T₁ τ - δ from
        hk_bound (j + 1) (by simp))
    have hdiff_le : piecewiseLinearAge h N₂ (U n) τ - u T₁ τ ≤ -δ := by linarith
    exact (le_neg.mpr hdiff_le).trans (neg_le_abs _)
  have hnorm_lb : (1 / 2 : ℝ) * δ ≤
      ‖eulerTrajectoryLp 1 1 1 1 0 0 1 1 1 1 1 (fun _ ↦ 1) lacunaryMuB h N₁ N₂ 1 u₀ n -
        exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ := by
    have hu_lin_int : IntegrableOn (piecewiseLinearAge h N₂ (U n)) (Icc 0 ((N₂ : ℝ) * h)) volume :=
      (continuousOn_piecewiseLinearAge h N₂ (U n)).integrableOn_Icc
    have hu_ex_int : IntegrableOn (u T₁) (Icc 0 ((N₂ : ℝ) * h)) volume :=
      (hsol.integrableOn hT1_Icc).mono_set Icc_subset_Ici_self
    have hsub_dom : Icc T₁ (T₁ + 1 / 2) ⊆ Icc 0 ((N₂ : ℝ) * h) := fun τ hτ ↦
      ⟨hT1.1.le.trans hτ.1, hτ.2.trans (by rw [hN2τ, maxAge_apply]; linarith [hTdom.1])⟩
    rw [hnT1, eulerTrajectoryLp_apply]
    change ‖eulerStateLp h N₂ (X n) (U n) - exactStateLp ((N₂ : ℝ) * h) (x T₁) (u T₁)‖ ≥ _
    rw [← exactStateLp_piecewiseLinearAge_eq h N₂ (X n) (U n),
      norm_exactStateLp_sub_eq hu_lin_int hu_ex_int]
    have hnorm_int : IntegrableOn (fun τ ↦ |piecewiseLinearAge h N₂ (U n) τ - u T₁ τ|)
        (Icc 0 ((N₂ : ℝ) * h)) volume := by
      change Integrable _ (volume.restrict _)
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hu_lin_int.sub hu_ex_int).norm
    have hint_sub : ∫ τ in Icc T₁ (T₁ + 1 / 2), δ ≤
        ∫ τ in Icc 0 ((N₂ : ℝ) * h), |piecewiseLinearAge h N₂ (U n) τ - u T₁ τ| :=
      (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hnorm_int.mono_set hsub_dom) measurableSet_Icc hpt_err).trans
        (setIntegral_mono_set hnorm_int
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub_dom))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
      show T₁ + 1 / 2 - T₁ = 1 / 2 by ring] at hint_sub
    linarith [abs_nonneg (X n - x T₁)]
  have hnorm_ub := hbound hh_pos hh_le_hmax hN2_pos hN12 hN1τ hN2τ n (hnT1 ▸ le_rfl)
  have hcontra : (1 / 2 : ℝ) * δ ≤ A * h := hnorm_lb.trans hnorm_ub
  have hAh_lt : A * (1 / 2 : ℝ) ^ (5 * K) < c_min * T₁ / 8 := by
    have hlt : (1 / 2 : ℝ) ^ (5 * K) < c_min * T₁ / (8 * (A + 1)) :=
      hpow5_le.trans_lt (hpowK_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))))))
    calc A * (1 / 2 : ℝ) ^ (5 * K)
        ≤ (A + 1) * (1 / 2 : ℝ) ^ (5 * K) := by gcongr; linarith
      _ < (A + 1) * (c_min * T₁ / (8 * (A + 1))) := by gcongr
      _ = c_min * T₁ / 8 := by
          have : A + 1 ≠ 0 := by positivity
          field_simp
  have hpowK_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
  have h6K : 6 * K = 5 * K + K := by ring
  rw [show h = (1 / 2 : ℝ) ^ (5 * K) * (1 / 2 : ℝ) ^ K from by
    dsimp [h]; rw [h6K, pow_add]] at hcontra
  have hdiv := le_of_mul_le_mul_right (show (c_min * T₁ / 8) * (1 / 2 : ℝ) ^ K ≤
      (A * (1 / 2 : ℝ) ^ (5 * K)) * (1 / 2 : ℝ) ^ K by dsimp [δ] at hcontra; linarith) hpowK_pos
  linarith

/-! ## Counterexample to Uniform `O(h)` Bound Without `IsPiecewiseSmoothOn` -/

/-- Counterexample showing that the uniform `O(h)` Forward-Euler convergence conclusion of Theorem 1
fails when `μ_B = lacunaryMuB` is continuous, strictly positive, and bounded, without
piecewise smoothness (`IsPiecewiseSmoothOn`), in both the full-horizon norm and every dyadic
sub-horizon norm. -/
theorem thm1_counterexample_non_oh_continuous_muB :
    let r : ℝ := 1; let a : ℝ := 1; let s : ℝ := 1; let b : ℝ := 1
    let μ_M : ℝ := 1; let k : ℝ := 0; let g : ℝ := 0; let ζ : ℝ := 1
    let ρ : ℝ := 1; let ν : ℝ := 1; let τ_star : ℝ := 1; let x₀ : ℝ := 1
    let T : ℝ := 1; let τ_0max : ℝ := 1
    let B_tilde : ℝ → ℝ := fun _ ↦ 1; let μ_B : ℝ → ℝ := lacunaryMuB
    let u₀ : ℝ → ℝ := (Icc 0 1).indicator (fun _ ↦ 1)
    (0 ≤ T ∧ 0 < τ_star ∧ 0 < ζ ∧ 0 < ν ∧ 0 < ρ ∧ 0 < x₀ ∧ 0 < τ_0max ∧
      IsPiecewiseSmoothOn u₀ 0 τ_0max ∧ (∀ τ, τ_0max < τ → u₀ τ = 0) ∧
      (∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) ∧ (∀ τ ∈ Ico 0 τ_0max, 0 < u₀ τ) ∧
      0 < r ∧ 0 < a ∧ 0 < s ∧ 0 < b ∧ 0 < μ_M ∧ 0 ≤ k ∧ 0 ≤ g ∧
      Continuous B_tilde ∧ (∀ τ ≥ 0, 0 < B_tilde τ) ∧ (∃ B₀, ∀ τ ≥ 0, |B_tilde τ| ≤ B₀) ∧
      Continuous μ_B ∧ (∀ τ ≥ 0, 0 < μ_B τ) ∧ (∃ M, ∀ τ ≥ 0, |μ_B τ| ≤ M)) ∧
    (∀ T_star ∈ Ioc (0 : ℝ) T, ∀ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u →
        (¬ ∃ h_max A : ℝ, 0 < h_max ∧ 0 ≤ A ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ → N₁ ≤ N₂ →
            (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T →
            ∀ n : ℕ, (n : ℝ) * h ≤ T_star →
              ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
                exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h) ∧
        (∀ T₁ ∈ Ioc (0 : ℝ) T_star, (∃ m q : ℕ, 0 < m ∧ T₁ = (m : ℝ) / 2 ^ q) →
          ¬ ∃ h_max A : ℝ, 0 < h_max ∧ 0 ≤ A ∧
            ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ → N₁ ≤ N₂ →
              (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T₁ →
              ∀ n : ℕ, (n : ℝ) * h ≤ T₁ →
                ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
                  exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h)) := by
  intro r a s b μ_M k g ζ ρ ν τ_star x₀ T τ_0max B_tilde μ_B u₀
  refine ⟨⟨zero_le_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, isPiecewiseSmoothOn_unitIndicator,
    fun τ hτ ↦ Set.indicator_of_notMem (fun h ↦ by linarith [h.2]) _,
    fun τ hτ ↦ by dsimp [u₀]; rw [Set.indicator_of_mem hτ]; exact zero_le_one,
    fun τ hτ ↦ by dsimp [u₀]; rw [Set.indicator_of_mem (Ico_subset_Icc_self hτ)]; exact zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl, le_rfl,
    continuous_const, fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ by norm_num⟩,
    continuous_lacunaryMuB, fun τ _ ↦ by linarith [lacunaryMuB_ge_one τ],
    ⟨5, fun τ _ ↦ by
      rw [abs_of_nonneg (by linarith [lacunaryMuB_ge_one τ])]
      exact lacunaryMuB_le_five τ⟩⟩,
    fun T_star hTs x u hsol ↦ ⟨?_, fun T₁ hT1 hT1_dyad ↦ ?_⟩⟩
  · obtain ⟨q, hq⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).eventually (Iio_mem_nhds hTs.1))
    have hq_pos : 0 < (1 : ℝ) / 2 ^ q := by positivity
    have hq_lt : (1 : ℝ) / 2 ^ q < T_star := by
      simpa [one_div, inv_pow] using hq q le_rfl
    have hT1 : (1 : ℝ) / 2 ^ q ∈ Ioc (0 : ℝ) T_star := ⟨hq_pos, hq_lt.le⟩
    have hTdom : (1 : ℝ) ∈ Icc ((1 : ℝ) / 2 ^ q) 1 := ⟨hq_lt.le.trans hTs.2, le_rfl⟩
    intro ⟨h_max, A, hhmax_pos, hA_nn, hbd⟩
    exact not_oh_bound_of_dyadic_pair hTs hT1 hTdom ⟨1, q, Nat.zero_lt_one, by simp⟩
      ⟨1, 0, Nat.zero_lt_one, by norm_num⟩ hsol ⟨h_max, A, hhmax_pos, hA_nn,
        fun {h N₁ N₂} hh hle hN2 hN12 hN1τ hN2τ n hn ↦
          hbd hh hle hN2 hN12 hN1τ hN2τ n (hn.trans hq_lt.le)⟩
  · exact not_oh_bound_of_dyadic_pair hTs hT1 ⟨le_rfl, hT1.2.trans hTs.2⟩ hT1_dyad hT1_dyad hsol

end Papers.arxiv_2502_19748
