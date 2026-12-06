module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Beta-Prime Calculus, Kernel Representation, and Positivity Inequalities

This module develops the Beta-prime moment calculus, the half-line admissibility predicate
`DurrmeyerAdmissible`, the repaired Fubini kernel representation separating the $j = 0$ point
evaluation at $0$ from the integral against `durrmeyerKernel`, and the fundamental linearity,
monotonicity, Cauchy-Schwarz, and concave power/Hölder inequalities for `boasBuckDurrmeyerOp`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.beta_prime_moment_zero`,
  `Papers.arxiv_2503_02243.beta_prime_moment_one`,
  `Papers.arxiv_2503_02243.beta_prime_moment_two`: normalized Beta-prime integral moments.
* `Papers.arxiv_2503_02243.DurrmeyerAdmissible`: half-line admissibility predicate capturing
  measurable functions of polynomial growth $O(1 + s^\sigma)$ with $0 \le \sigma < n + 1$,
  including all functions in `MemPolyGrowth σ` for $0 < \sigma < n + 1$.
* `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_eq_point_add_integral`: Fubini kernel
  representation separating the $j = 0$ point evaluation at $0$ from the integral against
  `durrmeyerKernel`.
* `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_add`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_const_mul`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_sub`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_nonneg`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_mono`,
  `Papers.arxiv_2503_02243.abs_boasBuckDurrmeyerOp_le`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_mul_sq_le`: algebraic positivity and
  Cauchy-Schwarz inequalities for `boasBuckDurrmeyerOp`.

## Source correspondence

* Section 1, Eq. (1.3), lines 79-85: `boasBuckDurrmeyerOp_eq_point_add_integral` (repaired kernel
  representation including the $j = 0$ point-evaluation term).
* Section 3, proof of Theorem 3.1 (lines 186-195) and Theorem 3.2 (lines 213-230):
  `boasBuckDurrmeyerOp_mul_sq_le` and `boasBuckDurrmeyerOp_rpow_le_aux`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Beta-Prime Moment Integrals and Admissibility -/

private lemma beta_prime_integrand_eq (n j : ℕ) (σ : ℝ) :
    ∀ s ∈ Ioi (0 : ℝ),
      (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ σ =
        s ^ (((j : ℝ) + 1 + σ) - 1) * (1 + s) ^ (-(((j : ℝ) + 1 + σ) + ((n : ℝ) + 1 - σ))) := by
  intro s hs
  have hs0 : 0 < s := hs
  have h1s : 0 < 1 + s := by linarith
  have hexp1 : ((j : ℝ) + 1 + σ) - 1 = (j : ℝ) + σ := by ring
  have hexp2 : -(((j : ℝ) + 1 + σ) + ((n : ℝ) + 1 - σ)) = -((n + j + 2 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hexp1, hexp2, Real.rpow_add hs0, Real.rpow_natCast, Real.rpow_neg h1s.le,
    Real.rpow_natCast]
  ring

/-- Raw Beta-prime integral identity with nonnegative real exponent `σ < n + 1` on `(0, ∞)`. -/
lemma integrableOn_beta_prime_mul_rpow {n j : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσn : σ < (n : ℝ) + 1) :
    IntegrableOn (fun s : ℝ ↦ (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ σ) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ σ =
        ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ) := by
  have ha : 0 < (j : ℝ) + 1 + σ := by positivity
  have hb : 0 < (n : ℝ) + 1 - σ := by linarith
  have hint0 := (TauCeti.integrableOn_rpow_mul_one_add_rpow_iff ha).mpr hb
  have heq : EqOn (fun s : ℝ ↦ (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ σ)
      (fun s : ℝ ↦
        s ^ (((j : ℝ) + 1 + σ) - 1) * (1 + s) ^ (-(((j : ℝ) + 1 + σ) + ((n : ℝ) + 1 - σ))))
      (Ioi 0) := beta_prime_integrand_eq n j σ
  refine ⟨hint0.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, TauCeti.integral_rpow_mul_one_add_rpow ha hb]

private lemma integrableOn_beta_prime_weight (n j : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ j / (1 + s) ^ (n + j + 2)) (Ioi 0) := by
  have h := (integrableOn_beta_prime_mul_rpow (n := n) (j := j) (σ := 0) le_rfl (by positivity)).1
  simpa using h

/-- Zeroth raw Beta-prime moment on `(0, ∞)` normalized by `B(j + 1, n + 1)`. -/
theorem beta_prime_moment_zero (n j : ℕ) :
    (1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
        ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * 1 = 1 := by
  have h := (integrableOn_beta_prime_mul_rpow (n := n) (j := j) (σ := 0) le_rfl (by positivity)).2
  simp only [Real.rpow_zero, add_zero, sub_zero] at h
  have hβ : ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by positivity) (by positivity)).ne'
  rw [h, one_div_mul_cancel hβ]

/-- First raw Beta-prime moment on `(0, ∞)` normalized by `B(j + 1, n + 1)`, valid for `1 ≤ n`. -/
theorem beta_prime_moment_one {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
        ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s = ((j : ℝ) + 1) / (n : ℝ) := by
  have hσn : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have h := (integrableOn_beta_prime_mul_rpow (n := n) (j := j) (σ := 1) zero_le_one hσn).2
  simp only [Real.rpow_one] at h
  have hratio := ProbabilityTheory.beta_add_one_sub_one_div
    (a := (j : ℝ) + 1) (b := (n : ℝ) + 1) (by positivity) (by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith)
  simp only [add_sub_cancel_right] at hratio
  rw [h, one_div_mul_eq_div, add_sub_cancel_right, hratio]

/-- Second raw Beta-prime moment on `(0, ∞)` normalized by `B(j + 1, n + 1)`, valid for `2 ≤ n`. -/
theorem beta_prime_moment_two {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    (1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
        ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ 2 =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hσn : (2 : ℝ) < (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have h := (integrableOn_beta_prime_mul_rpow (n := n) (j := j) (σ := 2) (by positivity) hσn).2
  simp only [Real.rpow_two] at h
  have hratio := ProbabilityTheory.beta_add_two_sub_two_div
    (a := (j : ℝ) + 1) (b := (n : ℝ) + 1) (by positivity) (by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith)
  have hsub1 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  have hsub2 : (n : ℝ) + 1 - 2 = (n : ℝ) - 1 := by ring
  have hadd1 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
  have hadd2 : (j : ℝ) + 1 + 2 = (j : ℝ) + 2 + 1 := by ring
  rw [h, one_div_mul_eq_div, hadd2, hsub2]
  rw [hadd2, hsub2, hsub1, hadd1] at hratio
  exact hratio

/-- Admissibility predicate on `(0, ∞)` for the $n$-th Boas-Buck-Durrmeyer operator:
`f` is `AEStronglyMeasurable` on `(0, ∞)` and bounded by `M * (1 + s ^ σ)` for some `0 ≤ σ < n + 1`
and `M > 0`. This strictly extends `MemPolyGrowth σ` (for `0 < σ < n + 1`) to piecewise-continuous
and indicator functions needed in modulus-of-smoothness and bounded-variation estimates. -/
@[expose, nolint defsWithUnderscore] def DurrmeyerAdmissible (n : ℕ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < (n : ℝ) + 1 ∧ ∃ M > 0, ∀ s : ℝ, 0 < s → |f s| ≤ M * (1 + s ^ σ)

lemma durrmeyerAdmissible_def (n : ℕ) (f : ℝ → ℝ) :
    DurrmeyerAdmissible n f =
      (AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) ∧
        ∃ σ : ℝ, 0 ≤ σ ∧ σ < (n : ℝ) + 1 ∧
          ∃ M > 0, ∀ s : ℝ, 0 < s → |f s| ≤ M * (1 + s ^ σ)) := by rfl

@[simp, grind =]
lemma durrmeyerAdmissible_iff (n : ℕ) (f : ℝ → ℝ) :
    DurrmeyerAdmissible n f ↔
      AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) ∧
        ∃ σ : ℝ, 0 ≤ σ ∧ σ < (n : ℝ) + 1 ∧
          ∃ M > 0, ∀ s : ℝ, 0 < s → |f s| ≤ M * (1 + s ^ σ) := by rfl

/-- Every function in $C_\sigma[0, \infty)$ with `0 < σ < n + 1` is `DurrmeyerAdmissible n`. -/
lemma MemPolyGrowth.durrmeyerAdmissible {n : ℕ} {σ : ℝ} {f : ℝ → ℝ} (hσ0 : 0 < σ)
    (hσn : σ < (n : ℝ) + 1) (hf : MemPolyGrowth σ f) : DurrmeyerAdmissible n f := by
  obtain ⟨hcont, M, hM, hbound⟩ := hf
  have hm : AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) :=
    (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  exact ⟨hm, σ, hσ0.le, hσn, M, hM, fun s hs ↦ hbound s hs.le⟩

lemma durrmeyerAdmissible_const (n : ℕ) (c : ℝ) : DurrmeyerAdmissible n (fun _ : ℝ ↦ c) :=
  ⟨aestronglyMeasurable_const, 0, le_rfl, by positivity, |c| + 1, by positivity, fun _ _ ↦ by
    simp only [Real.rpow_zero]
    linarith [abs_nonneg c]⟩

lemma durrmeyerAdmissible_id {n : ℕ} (hn : 1 ≤ n) : DurrmeyerAdmissible n (fun s : ℝ ↦ s) := by
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  refine ⟨continuousOn_id.aestronglyMeasurable measurableSet_Ioi, 1, zero_le_one, hn1,
    1, one_pos, fun s hs ↦ ?_⟩
  rw [Real.rpow_one, one_mul, abs_of_pos hs]
  linarith

lemma durrmeyerAdmissible_sq {n : ℕ} (hn : 2 ≤ n) :
    DurrmeyerAdmissible n (fun s : ℝ ↦ s ^ 2) := by
  have hn2 : (2 : ℝ) < (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  refine ⟨(continuous_pow 2).continuousOn.aestronglyMeasurable measurableSet_Ioi, 2,
    by positivity, hn2, 1, one_pos, fun s _ ↦ ?_⟩
  rw [Real.rpow_two, one_mul, abs_sq]
  linarith [sq_nonneg s]

lemma DurrmeyerAdmissible.add {n : ℕ} {f g : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) (hg : DurrmeyerAdmissible n g) :
    DurrmeyerAdmissible n (fun s ↦ f s + g s) := by
  rcases hf with ⟨hmf, σ₁, hσ₁0, hσ₁n, M₁, hM₁, hb₁⟩
  rcases hg with ⟨hmg, σ₂, hσ₂0, hσ₂n, M₂, hM₂, hb₂⟩
  refine ⟨hmf.add hmg, max σ₁ σ₂, le_max_of_le_left hσ₁0, max_lt hσ₁n hσ₂n,
    2 * (M₁ + M₂), by positivity, fun s hs ↦ ?_⟩
  have hs1 : 1 + s ^ σ₁ ≤ 2 * (1 + s ^ max σ₁ σ₂) := by
    rcases le_or_gt s 1 with hs_le | hs_gt
    · have h1 : s ^ σ₁ ≤ 1 := Real.rpow_le_one hs.le hs_le hσ₁0
      have h2 : 0 ≤ s ^ max σ₁ σ₂ := Real.rpow_nonneg hs.le _
      linarith
    · have h1 : s ^ σ₁ ≤ s ^ max σ₁ σ₂ :=
        Real.rpow_le_rpow_of_exponent_le hs_gt.le (le_max_left _ _)
      have h2 : 0 ≤ s ^ max σ₁ σ₂ := Real.rpow_nonneg hs.le _
      linarith
  have hs2 : 1 + s ^ σ₂ ≤ 2 * (1 + s ^ max σ₁ σ₂) := by
    rcases le_or_gt s 1 with hs_le | hs_gt
    · have h1 : s ^ σ₂ ≤ 1 := Real.rpow_le_one hs.le hs_le hσ₂0
      have h2 : 0 ≤ s ^ max σ₁ σ₂ := Real.rpow_nonneg hs.le _
      linarith
    · have h1 : s ^ σ₂ ≤ s ^ max σ₁ σ₂ :=
        Real.rpow_le_rpow_of_exponent_le hs_gt.le (le_max_right _ _)
      have h2 : 0 ≤ s ^ max σ₁ σ₂ := Real.rpow_nonneg hs.le _
      linarith
  calc |f s + g s| ≤ |f s| + |g s| := abs_add_le _ _
    _ ≤ M₁ * (1 + s ^ σ₁) + M₂ * (1 + s ^ σ₂) := add_le_add (hb₁ s hs) (hb₂ s hs)
    _ ≤ M₁ * (2 * (1 + s ^ max σ₁ σ₂)) + M₂ * (2 * (1 + s ^ max σ₁ σ₂)) := by gcongr
    _ = 2 * (M₁ + M₂) * (1 + s ^ max σ₁ σ₂) := by ring

lemma DurrmeyerAdmissible.const_mul {n : ℕ} (c : ℝ) {f : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) : DurrmeyerAdmissible n (fun s ↦ c * f s) := by
  rcases hf with ⟨hm, σ, hσ0, hσn, M, hM, hb⟩
  refine ⟨hm.const_mul c, σ, hσ0, hσn, (|c| + 1) * M, by positivity, fun s hs ↦ ?_⟩
  calc |c * f s| = |c| * |f s| := abs_mul _ _
    _ ≤ |c| * (M * (1 + s ^ σ)) := mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg c)
    _ ≤ (|c| + 1) * M * (1 + s ^ σ) := by
      have h1 : 0 ≤ M * (1 + s ^ σ) := mul_nonneg hM.le (by positivity)
      nlinarith

lemma DurrmeyerAdmissible.neg {n : ℕ} {f : ℝ → ℝ} (hf : DurrmeyerAdmissible n f) :
    DurrmeyerAdmissible n (fun s ↦ -f s) := by
  simpa using hf.const_mul (-1)

lemma DurrmeyerAdmissible.sub {n : ℕ} {f g : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) (hg : DurrmeyerAdmissible n g) :
    DurrmeyerAdmissible n (fun s ↦ f s - g s) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma DurrmeyerAdmissible.abs {n : ℕ} {f : ℝ → ℝ} (hf : DurrmeyerAdmissible n f) :
    DurrmeyerAdmissible n (fun s ↦ |f s|) := by
  rcases hf with ⟨hm, σ, hσ0, hσn, M, hM, hb⟩
  exact ⟨hm.norm, σ, hσ0, hσn, M, hM, fun s hs ↦ by simpa [abs_abs] using hb s hs⟩

lemma DurrmeyerAdmissible.of_abs_le {n : ℕ} {f g : ℝ → ℝ}
    (hm : AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)))
    (hfg : ∀ s : ℝ, 0 < s → |f s| ≤ g s) (hg : DurrmeyerAdmissible n g) :
    DurrmeyerAdmissible n f := by
  rcases hg with ⟨_, σ, hσ0, hσn, M, hM, hb⟩
  refine ⟨hm, σ, hσ0, hσn, M, hM, fun s hs ↦ ?_⟩
  exact (hfg s hs).trans ((le_abs_self (g s)).trans (hb s hs))

/-! ### Integrability, Summability, Fubini Kernel Formula, and Operator Inequalities -/

/-- Each $j$-th Beta-prime integral summand is integrable on `(0, ∞)` when
`DurrmeyerAdmissible n f`. -/
lemma integrableOn_boasBuckDurrmeyer_term {n : ℕ} {f : ℝ → ℝ} (hf : DurrmeyerAdmissible n f)
    (j : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (s ^ j / (1 + s) ^ (n + j + 2)) * f s) (Ioi 0) := by
  rcases hf with ⟨hm, σ, hσ0, hσn, M, hM, hbound⟩
  have hint0 := integrableOn_beta_prime_weight n j
  have hm_w : AEStronglyMeasurable (fun s : ℝ ↦ s ^ j / (1 + s) ^ (n + j + 2))
      (Measure.restrict volume (Ioi 0)) := by
    simpa only [mul_one] using hint0.aestronglyMeasurable
  have hintσ := (integrableOn_beta_prime_mul_rpow (n := n) (j := j) hσ0 hσn).1
  have hsum : IntegrableOn (fun s : ℝ ↦ M * ((s ^ j / (1 + s) ^ (n + j + 2)) * (1 + s ^ σ)))
      (Ioi 0) := by
    refine ((hint0.add hintσ).congr_fun ?_ measurableSet_Ioi).const_mul M
    intro s _
    dsimp only [Pi.add_apply]
    ring
  refine hsum.mono' (hm_w.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  have hw0 : 0 ≤ s ^ j / (1 + s) ^ (n + j + 2) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  calc (s ^ j / (1 + s) ^ (n + j + 2)) * |f s|
      ≤ (s ^ j / (1 + s) ^ (n + j + 2)) * (M * (1 + s ^ σ)) :=
        mul_le_mul_of_nonneg_left (hbound s hs0) hw0
    _ = M * ((s ^ j / (1 + s) ^ (n + j + 2)) * (1 + s ^ σ)) := by ring

/-- Upper bound for `B(j + 1 + σ, n + 1 - σ) / B(j + 1, n + 1)` by a polynomial in `j`,
yielding summability against `boasBuckPoly (j + 1) (n * x)`. -/
private lemma beta_ratio_le_pow {n j : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσn : σ < (n : ℝ) + 1) :
    ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ) /
        ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) ≤
      ((j : ℝ) + 2 + (Nat.ceil σ : ℝ)) ^ (Nat.ceil σ + 1) *
        (Real.Gamma ((n : ℝ) + 1 - σ) / Real.Gamma ((n : ℝ) + 1)) := by
  let k := Nat.ceil σ + 1
  have hσk : σ ≤ (Nat.ceil σ : ℝ) := Nat.le_ceil σ
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hnσ : 0 < (n : ℝ) + 1 - σ := by linarith
  have hΓj1 : 0 < Real.Gamma ((j : ℝ) + 1) := Real.Gamma_pos_of_pos hj1
  have hΓn1 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos hn1
  have hsimp_arg : (j : ℝ) + 1 + σ + ((n : ℝ) + 1 - σ) = (j : ℝ) + 1 + ((n : ℝ) + 1) := by ring
  have hβ_eq :
      ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ) /
        ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) =
      (Real.Gamma ((j : ℝ) + 1 + σ) / Real.Gamma ((j : ℝ) + 1)) *
        (Real.Gamma ((n : ℝ) + 1 - σ) / Real.Gamma ((n : ℝ) + 1)) := by
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta, hsimp_arg]
    field_simp
  rw [hβ_eq]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.Gamma_pos_of_pos hnσ).le hΓn1.le)
  have hne_σ : (j : ℝ) + 1 + σ ≠ 0 := by linarith
  have hΓ_shift : Real.Gamma ((j : ℝ) + 1 + σ) ≤
      Real.Gamma ((j : ℝ) + 1 + ((Nat.ceil σ + 1 : ℕ) : ℝ)) := by
    have h2s : (2 : ℝ) ≤ (j : ℝ) + 1 + σ + 1 := by linarith
    have h2k : (2 : ℝ) ≤ (j : ℝ) + 1 + ((Nat.ceil σ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil σ)]
    have hm := Real.Gamma_strictMonoOn_Ici.monotoneOn h2s h2k (by push_cast; linarith)
    have h1 : Real.Gamma ((j : ℝ) + 1 + σ) ≤
        Real.Gamma ((j : ℝ) + 1 + σ) * ((j : ℝ) + 1 + σ) :=
      le_mul_of_one_le_right (Real.Gamma_pos_of_pos (by linarith)).le (by linarith)
    rw [mul_comm, ← Real.Gamma_add_one hne_σ] at h1
    exact h1.trans hm
  have hΓ_k : ∀ m : ℕ, m ≤ k → Real.Gamma ((j : ℝ) + 1 + (m : ℝ)) ≤
      ((j : ℝ) + 1 + (k : ℝ)) ^ m * Real.Gamma ((j : ℝ) + 1) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hne : (j : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
      have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hm)
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, pow_succ]
      calc ((j : ℝ) + 1 + (m : ℝ)) * Real.Gamma ((j : ℝ) + 1 + (m : ℝ))
          ≤ ((j : ℝ) + 1 + (k : ℝ)) * Real.Gamma ((j : ℝ) + 1 + (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.Gamma_pos_of_pos (by positivity)).le
        _ ≤ ((j : ℝ) + 1 + (k : ℝ)) *
            (((j : ℝ) + 1 + (k : ℝ)) ^ m * Real.Gamma ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (by positivity)
        _ = ((j : ℝ) + 1 + (k : ℝ)) ^ m * ((j : ℝ) + 1 + (k : ℝ)) *
            Real.Gamma ((j : ℝ) + 1) := by ring
  have hk_cast : ((j : ℝ) + 2 + (Nat.ceil σ : ℝ)) ^ (Nat.ceil σ + 1) =
      ((j : ℝ) + 1 + (k : ℝ)) ^ k := by
    push_cast [k]; ring_nf
  rw [hk_cast]
  exact (div_le_iff₀ hΓj1).mpr (hΓ_shift.trans (hΓ_k k le_rfl))

/-- For any `k : ℕ` and `x ≥ 0`, `∑' j, (j + C)^k * B.boasBuckPoly (j + 1) x` is summable. -/
private lemma summable_add_const_pow_mul_boasBuckPoly_succ (B : BoasBuckSetup) (k : ℕ) (C : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + C) ^ k * B.boasBuckPoly (j + 1) x) := by
  have hpow : ∀ m : ℕ, Summable (fun j : ℕ ↦ (j : ℝ) ^ m * B.boasBuckPoly (j + 1) x) := by
    intro m
    have hs := B.summable_pow_mul_boasBuckPoly m hx
    rw [← summable_nat_add_iff 1] at hs
    refine Summable.of_norm_bounded hs fun j ↦ ?_
    have hnn := B.boasBuckPoly_nonneg (j := j + 1) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : (j : ℝ) ^ m ≤ ((j + 1 : ℕ) : ℝ) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg j) (by push_cast; linarith) m
    exact mul_le_mul_of_nonneg_right hle hnn
  have heq : (fun j : ℕ ↦ ((j : ℝ) + C) ^ k * B.boasBuckPoly (j + 1) x) =
      fun j : ℕ ↦ ∑ m ∈ Finset.range (k + 1),
        (C ^ (k - m) * (k.choose m : ℝ)) * ((j : ℝ) ^ m * B.boasBuckPoly (j + 1) x) := by
    ext j
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [heq]
  exact summable_sum fun m _ ↦ (hpow m).mul_left _

/-- Summability of the $j$-series in `boasBuckDurrmeyerOp` (both signed and norm-bounded) when
`DurrmeyerAdmissible n f`, for `x ≥ 0`. -/
lemma summable_boasBuckDurrmeyer_abs_series (B : BoasBuckSetup) {n : ℕ} {f : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦
      (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
        ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
        ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * |f s|) := by
  have hf_abs := hf.abs
  rcases hf with ⟨hm, σ, hσ0, hσn, M, hM, hbound⟩
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  set K : ℝ := (Nat.ceil σ : ℝ) + 2
  set C : ℝ := M * (1 + Real.Gamma ((n : ℝ) + 1 - σ) / Real.Gamma ((n : ℝ) + 1))
  have hmaj : Summable (fun j : ℕ ↦
      C * (((j : ℝ) + K) ^ (Nat.ceil σ + 1) * B.boasBuckPoly (j + 1) ((n : ℝ) * x))) :=
    (summable_add_const_pow_mul_boasBuckPoly_succ B (Nat.ceil σ + 1) K hnx).mul_left C
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hmaj
  · have hθ := B.boasBuckPoly_nonneg (j := j + 1) hnx
    have hβ := ProbabilityTheory.beta_pos (by positivity : 0 < (j : ℝ) + 1)
      (by positivity : 0 < (n : ℝ) + 1)
    have hint : 0 ≤ ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * |f s| :=
      setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
        mul_nonneg (by positivity) (abs_nonneg (f s))
    exact mul_nonneg (div_nonneg hθ hβ.le) hint
  · have hθ := B.boasBuckPoly_nonneg (j := j + 1) hnx
    have hβ := ProbabilityTheory.beta_pos (by positivity : 0 < (j : ℝ) + 1)
      (by positivity : 0 < (n : ℝ) + 1)
    have hint0 := integrableOn_beta_prime_weight n j
    have hintσ := (integrableOn_beta_prime_mul_rpow (n := n) (j := j) hσ0 hσn).1
    have hint_abs := integrableOn_boasBuckDurrmeyer_term hf_abs j
    have h0_eq : ∫ s in Ioi (0 : ℝ), s ^ j / (1 + s) ^ (n + j + 2) =
        ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) := by
      have h := (integrableOn_beta_prime_mul_rpow (n := n) (j := j) (σ := 0) le_rfl
        (by positivity)).2
      simpa using h
    have hσ_eq : ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ σ =
        ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ) :=
      (integrableOn_beta_prime_mul_rpow (n := n) (j := j) hσ0 hσn).2
    have hle_int :
        ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * |f s| ≤
          M * ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) +
            M * ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ) := by
      have hint_rhs : IntegrableOn
          (fun s : ℝ ↦ M * (s ^ j / (1 + s) ^ (n + j + 2)) +
            M * ((s ^ j / (1 + s) ^ (n + j + 2)) * s ^ σ)) (Ioi 0) :=
        (hint0.const_mul M).add (hintσ.const_mul M)
      have hmono := setIntegral_mono_on hint_abs hint_rhs measurableSet_Ioi fun s hs ↦ by
        have hpos_s : 0 < s := hs
        have hw0 : 0 ≤ s ^ j / (1 + s) ^ (n + j + 2) := by positivity
        calc (s ^ j / (1 + s) ^ (n + j + 2)) * |f s|
            ≤ (s ^ j / (1 + s) ^ (n + j + 2)) * (M * (1 + s ^ σ)) :=
              mul_le_mul_of_nonneg_left (hbound s hpos_s) hw0
          _ = M * (s ^ j / (1 + s) ^ (n + j + 2)) +
              M * ((s ^ j / (1 + s) ^ (n + j + 2)) * s ^ σ) := by ring
      rw [integral_add (hint0.const_mul M) (hintσ.const_mul M),
        integral_const_mul, integral_const_mul, h0_eq, hσ_eq] at hmono
      exact hmono
    have hbr := beta_ratio_le_pow (n := n) (j := j) hσ0 hσn
    have hk_ge1 : 1 ≤ ((j : ℝ) + K) ^ (Nat.ceil σ + 1) := by
      refine one_le_pow₀ ?_
      have : 0 ≤ (Nat.ceil σ : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith [show K = (Nat.ceil σ : ℝ) + 2 from rfl]
    have h_div_le :
        (M * ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) +
            M * ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ)) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) ≤
        C * ((j : ℝ) + K) ^ (Nat.ceil σ + 1) := by
      have hβne := hβ.ne'
      have hsplit :
          (M * ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) +
              M * ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ)) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) =
          M * (1 + ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) := by
        field_simp [hβne]
      rw [hsplit]
      have hjK : (j : ℝ) + 2 + (Nat.ceil σ : ℝ) = (j : ℝ) + K := by simp [K]; ring
      rw [hjK] at hbr
      calc M * (1 + ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ) /
              ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1))
          ≤ M * (1 + ((j : ℝ) + K) ^ (Nat.ceil σ + 1) *
              (Real.Gamma ((n : ℝ) + 1 - σ) / Real.Gamma ((n : ℝ) + 1))) := by gcongr
        _ ≤ M * (((j : ℝ) + K) ^ (Nat.ceil σ + 1) + ((j : ℝ) + K) ^ (Nat.ceil σ + 1) *
              (Real.Gamma ((n : ℝ) + 1 - σ) / Real.Gamma ((n : ℝ) + 1))) := by
            gcongr
        _ = C * ((j : ℝ) + K) ^ (Nat.ceil σ + 1) := by simp only [C]; ring
    calc (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * |f s|
        = B.boasBuckPoly (j + 1) ((n : ℝ) * x) *
            ((∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * |f s|) /
              ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) := by ring
      _ ≤ B.boasBuckPoly (j + 1) ((n : ℝ) * x) *
            ((M * ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) +
                M * ProbabilityTheory.beta ((j : ℝ) + 1 + σ) ((n : ℝ) + 1 - σ)) /
              ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) := by gcongr
      _ ≤ B.boasBuckPoly (j + 1) ((n : ℝ) * x) * (C * ((j : ℝ) + K) ^ (Nat.ceil σ + 1)) := by
            gcongr
      _ = C * (((j : ℝ) + K) ^ (Nat.ceil σ + 1) * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) := by
            ring

/-- Summability of the signed $j$-series in `boasBuckDurrmeyerOp` when
`DurrmeyerAdmissible n f` and `0 ≤ x`. -/
lemma summable_boasBuckDurrmeyer_series (B : BoasBuckSetup) {n : ℕ} {f : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦
      (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
        ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
        ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s) := by
  have habs := summable_boasBuckDurrmeyer_abs_series B hf hx
  refine Summable.of_norm_bounded habs fun j ↦ ?_
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have hθ := B.boasBuckPoly_nonneg (j := j + 1) hnx
  have hβ := ProbabilityTheory.beta_pos (by positivity : 0 < (j : ℝ) + 1)
    (by positivity : 0 < (n : ℝ) + 1)
  have hc : 0 ≤ B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
      ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) := div_nonneg hθ hβ.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc |∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s|
      = ‖∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s‖ := rfl
    _ ≤ ∫ s in Ioi (0 : ℝ), ‖(s ^ j / (1 + s) ^ (n + j + 2)) * f s‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * |f s| := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        have hw : 0 ≤ s ^ j / (1 + s) ^ (n + j + 2) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]

/-- Pointwise summability of the kernel series `durrmeyerKernel B n x s` for every `s ≥ 0`. -/
lemma summable_durrmeyerKernel_terms (B : BoasBuckSetup) (n : ℕ) {x s : ℝ} (hx : 0 ≤ x)
    (hs : 0 ≤ s) :
    Summable (fun j : ℕ ↦
      (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
        ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
        (s ^ j / (1 + s) ^ (n + j + 2))) := by
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have h1s : 0 < 1 + s := by linarith
  have h_inv_beta : ∀ j : ℕ,
      1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) ≤
        ((j : ℝ) + (n : ℝ) + 2) ^ (n + 1) := by
    intro j
    have hΓj1 : 0 < Real.Gamma ((j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hβ_eq : 1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) =
        (Real.Gamma ((j : ℝ) + 1 + ((n + 1 : ℕ) : ℝ)) / Real.Gamma ((j : ℝ) + 1)) /
          Real.Gamma ((n : ℝ) + 1) := by
      rw [ProbabilityTheory.beta]
      push_cast
      field_simp
    have hΓ_n : ∀ m : ℕ, m ≤ n + 1 →
        Real.Gamma ((j : ℝ) + 1 + (m : ℝ)) ≤
          ((j : ℝ) + (n : ℝ) + 2) ^ m * Real.Gamma ((j : ℝ) + 1) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hne : (j : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
        have hm_le : (m : ℝ) ≤ (n : ℝ) + 1 := by
          have : m ≤ n + 1 := Nat.le_of_succ_le hm
          exact_mod_cast this
        rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, pow_succ]
        calc ((j : ℝ) + 1 + (m : ℝ)) * Real.Gamma ((j : ℝ) + 1 + (m : ℝ))
            ≤ ((j : ℝ) + (n : ℝ) + 2) * Real.Gamma ((j : ℝ) + 1 + (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (Real.Gamma_pos_of_pos (by positivity)).le
          _ ≤ ((j : ℝ) + (n : ℝ) + 2) *
              (((j : ℝ) + (n : ℝ) + 2) ^ m * Real.Gamma ((j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (by positivity)
          _ = ((j : ℝ) + (n : ℝ) + 2) ^ m * ((j : ℝ) + (n : ℝ) + 2) *
              Real.Gamma ((j : ℝ) + 1) := by ring
    have hΓ_ge1 : 1 ≤ Real.Gamma ((n : ℝ) + 1) := by
      rw [Real.Gamma_nat_eq_factorial n]
      exact_mod_cast Nat.factorial_pos n
    have hdiv : Real.Gamma ((j : ℝ) + 1 + ((n + 1 : ℕ) : ℝ)) / Real.Gamma ((j : ℝ) + 1) ≤
        ((j : ℝ) + (n : ℝ) + 2) ^ (n + 1) :=
      (div_le_iff₀ hΓj1).mpr (hΓ_n (n + 1) le_rfl)
    rw [hβ_eq]
    exact (div_le_self (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le hΓj1.le) hΓ_ge1).trans
      hdiv
  have hmaj : Summable (fun j : ℕ ↦
      ((j : ℝ) + ((n : ℝ) + 2)) ^ (n + 1) * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) :=
    summable_add_const_pow_mul_boasBuckPoly_succ B (n + 1) ((n : ℝ) + 2) hnx
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hmaj
  · have hθ := B.boasBuckPoly_nonneg (j := j + 1) hnx
    have hβ := ProbabilityTheory.beta_pos (by positivity : 0 < (j : ℝ) + 1)
      (by positivity : 0 < (n : ℝ) + 1)
    exact mul_nonneg (div_nonneg hθ hβ.le) (div_nonneg (pow_nonneg hs j) (by positivity))
  · have hθ := B.boasBuckPoly_nonneg (j := j + 1) hnx
    have hw_le1 : s ^ j / (1 + s) ^ (n + j + 2) ≤ 1 := by
      rw [div_le_one (pow_pos h1s _)]
      calc s ^ j ≤ (1 + s) ^ j := pow_le_pow_left₀ hs (by linarith) j
        _ ≤ (1 + s) ^ (n + j + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have h1b := h_inv_beta j
    have hadd : (j : ℝ) + (n : ℝ) + 2 = (j : ℝ) + ((n : ℝ) + 2) := by ring
    calc (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          (s ^ j / (1 + s) ^ (n + j + 2))
        ≤ (B.boasBuckPoly (j + 1) ((n : ℝ) * x) *
            (1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1))) * 1 := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hw_le1
            (mul_nonneg hθ (one_div_nonneg.mpr (ProbabilityTheory.beta_pos
              (by positivity : 0 < (j : ℝ) + 1) (by positivity : 0 < (n : ℝ) + 1)).le))
      _ ≤ B.boasBuckPoly (j + 1) ((n : ℝ) * x) * ((j : ℝ) + (n : ℝ) + 2) ^ (n + 1) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left h1b hθ
      _ = ((j : ℝ) + ((n : ℝ) + 2)) ^ (n + 1) * B.boasBuckPoly (j + 1) ((n : ℝ) * x) := by
          rw [hadd, mul_comm]

/-- Integrability of `durrmeyerKernel B n x s * f s` on `(0, ∞)` and Fubini interchange
for `DurrmeyerAdmissible n f` (`1 ≤ n`, `0 ≤ x`), giving the repaired Eq. (1.3) representation
including the $j = 0$ point-evaluation term. -/
theorem integrableOn_durrmeyerKernel_mul_and_fubini (B : BoasBuckSetup) {n : ℕ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hf : DurrmeyerAdmissible n f) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ ↦ durrmeyerKernel B n x s * f s) (Ioi 0) ∧
      boasBuckDurrmeyerOp B n f x =
        (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * f 0 +
          ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * f s := by
  let μ : Measure ℝ := Measure.restrict volume (Ioi 0)
  have hden := B.denom_pos hn hx
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  let c : ℕ → ℝ := fun j ↦
    B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
      ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)
  have hc_nn : ∀ j : ℕ, 0 ≤ c j := fun j ↦
    div_nonneg (B.boasBuckPoly_nonneg (j := j + 1) hnx)
      (ProbabilityTheory.beta_pos (by positivity : 0 < (j : ℝ) + 1)
        (by positivity : 0 < (n : ℝ) + 1)).le
  let F : ℕ → ℝ → ℝ := fun j s ↦ c j * ((s ^ j / (1 + s) ^ (n + j + 2)) * f s)
  have hF_int : ∀ j : ℕ, Integrable (F j) μ := fun j ↦
    (integrableOn_boasBuckDurrmeyer_term hf j).const_mul (c j)
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) μ := fun j ↦ (hF_int j).aestronglyMeasurable
  have hF_sum : Summable (fun j : ℕ ↦ ∫ s, ‖F j s‖ ∂μ) := by
    refine (summable_boasBuckDurrmeyer_abs_series B hf hx).congr fun j ↦ ?_
    change c j * ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * |f s| = ∫ s, ‖F j s‖ ∂μ
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hw : 0 ≤ s ^ j / (1 + s) ^ (n + j + 2) := by positivity
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn j), abs_of_nonneg hw]
  have h_ae_summ : ∀ᵐ s ∂μ, Summable (fun j : ℕ ↦ F j s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hsumm_k := (summable_durrmeyerKernel_terms B n hx hs.le).mul_right (f s)
    refine hsumm_k.congr fun j ↦ ?_
    simp only [F, c, mul_assoc]
  have h_lint : ∑' j : ℕ, ∫⁻ s, ‖F j s‖ₑ ∂μ ≠ ⊤ := by
    let g : ℕ → ℝ≥0 := fun j ↦ Real.toNNReal (∫ s, ‖F j s‖ ∂μ)
    have hg_coe : (fun j : ℕ ↦ (g j : ℝ)) = fun j : ℕ ↦ ∫ s, ‖F j s‖ ∂μ := by
      ext j
      exact Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)
    have hg_sum : Summable g := NNReal.summable_coe.mp (hg_coe ▸ hF_sum)
    have hterm : (fun j : ℕ ↦ ∫⁻ s, ‖F j s‖ₑ ∂μ) = fun j : ℕ ↦ (g j : ENNReal) := by
      ext j
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int j)]
      rfl
    rw [hterm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hg_sum
  have h_sum_meas : AEStronglyMeasurable (fun s : ℝ ↦ ∑' j : ℕ, F j s) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun j _ ↦ hF_meas j) ?_
    filter_upwards [h_ae_summ] with s hs
    simpa only [Finset.sum_apply] using hs.tendsto_sum_tsum_nat
  have h_sum_fin : HasFiniteIntegral (fun s : ℝ ↦ ∑' j : ℕ, F j s) μ := by
    rw [hasFiniteIntegral_iff_norm]
    have h_pt : ∀ᵐ s ∂μ, ‖∑' j : ℕ, F j s‖ₑ ≤ ∑' j : ℕ, ‖F j s‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hs_abs : Summable (fun j : ℕ ↦ ‖F j s‖) := by
        have hsk := (summable_durrmeyerKernel_terms B n hx hs.le).mul_right |f s|
        refine hsk.congr fun j ↦ ?_
        have hw : 0 ≤ s ^ j / (1 + s) ^ (n + j + 2) := by positivity
        simp only [F, c, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn j),
          abs_of_nonneg hw, mul_assoc]
      calc ‖∑' j : ℕ, F j s‖ₑ
          = ENNReal.ofReal ‖∑' j : ℕ, F j s‖ := Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal (∑' j : ℕ, ‖F j s‖) :=
            ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs_abs)
        _ = ∑' j : ℕ, ENNReal.ofReal ‖F j s‖ := ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ norm_nonneg _) hs_abs
        _ = ∑' j : ℕ, ‖F j s‖ₑ := by simp only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    have h_enorm : (∫⁻ s, ‖∑' j : ℕ, F j s‖ₑ ∂μ) ≤ ∑' j : ℕ, ∫⁻ s, ‖F j s‖ₑ ∂μ :=
      (lintegral_mono_ae h_pt).trans (le_of_eq (lintegral_tsum fun j ↦ (hF_meas j).eNorm))
    have h_enorm' : (∫⁻ s, ENNReal.ofReal ‖∑' j : ℕ, F j s‖ ∂μ) ≤
        ∑' j : ℕ, ∫⁻ s, ‖F j s‖ₑ ∂μ := by
      simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using h_enorm
    exact h_enorm'.trans_lt (lt_top_iff_ne_top.mpr h_lint)
  have h_tsum_int : Integrable (fun s : ℝ ↦ ∑' j : ℕ, F j s) μ := ⟨h_sum_meas, h_sum_fin⟩
  have h_kern_int : IntegrableOn (fun s : ℝ ↦ durrmeyerKernel B n x s * f s) (Ioi 0) := by
    have hcm : IntegrableOn (fun s : ℝ ↦
        (1 / (B.S 1 * B.ξ (B.quadArg n x))) * ∑' j : ℕ, F j s) (Ioi 0) :=
      h_tsum_int.const_mul (1 / (B.S 1 * B.ξ (B.quadArg n x)))
    refine hcm.congr_fun ?_ measurableSet_Ioi
    intro s (hs : 0 < s)
    dsimp only
    have hsumm_k := summable_durrmeyerKernel_terms B n hx hs.le
    rw [durrmeyerKernel_def, mul_assoc, ← hsumm_k.tsum_mul_right (f s)]
    congr 1
    refine tsum_congr fun j ↦ ?_
    simp only [F, c, mul_assoc]
  have h_int_tsum : ∫ s in Ioi (0 : ℝ), (∑' j : ℕ, F j s) =
      ∑' j : ℕ, ∫ s in Ioi (0 : ℝ), F j s :=
    integral_tsum hF_meas h_lint
  refine ⟨h_kern_int, ?_⟩
  rw [boasBuckDurrmeyerOp_def, mul_add]
  congr 1
  · ring
  · have h_fub :
        (1 / (B.S 1 * B.ξ (B.quadArg n x))) * ∫ s in Ioi (0 : ℝ), (∑' j : ℕ, F j s) =
          ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * f s := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hsumm_k := summable_durrmeyerKernel_terms B n hx hs.le
      rw [durrmeyerKernel_def, mul_assoc, ← hsumm_k.tsum_mul_right (f s)]
      congr 1
      refine tsum_congr fun j ↦ ?_
      simp only [F, c, mul_assoc]
    rw [← h_fub, h_int_tsum]
    refine congrArg ((1 / (B.S 1 * B.ξ (B.quadArg n x))) * ·) (tsum_congr fun j ↦ ?_)
    change c j * ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s =
      ∫ s in Ioi (0 : ℝ), c j * ((s ^ j / (1 + s) ^ (n + j + 2)) * f s)
    rw [← integral_const_mul]

lemma integrableOn_durrmeyerKernel_mul (B : BoasBuckSetup) {n : ℕ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hf : DurrmeyerAdmissible n f) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ ↦ durrmeyerKernel B n x s * f s) (Ioi 0) :=
  (integrableOn_durrmeyerKernel_mul_and_fubini B hn hf hx).1

/-- Repaired Eq. (1.3) Fubini kernel representation of `boasBuckDurrmeyerOp B n f x`,
explicitly retaining the $j = 0$ point evaluation at $0$ alongside the integral against
`durrmeyerKernel B n x`. -/
theorem boasBuckDurrmeyerOp_eq_point_add_integral (B : BoasBuckSetup) {n : ℕ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hf : DurrmeyerAdmissible n f) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n f x =
      (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * f 0 +
        ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * f s :=
  (integrableOn_durrmeyerKernel_mul_and_fubini B hn hf hx).2

/-- Additivity of `boasBuckDurrmeyerOp` on `DurrmeyerAdmissible n` functions. -/
theorem boasBuckDurrmeyerOp_add (B : BoasBuckSetup) {n : ℕ} {f g : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) (hg : DurrmeyerAdmissible n g) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s ↦ f s + g s) x =
      boasBuckDurrmeyerOp B n f x + boasBuckDurrmeyerOp B n g x := by
  have hsf := summable_boasBuckDurrmeyer_series B hf hx
  have hsg := summable_boasBuckDurrmeyer_series B hg hx
  simp only [boasBuckDurrmeyerOp_def]
  have hterm :
      (fun j : ℕ ↦
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * (f s + g s)) =
      fun j : ℕ ↦
        ((B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s) +
        ((B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * g s) := by
    ext j
    have hint_f := integrableOn_boasBuckDurrmeyer_term hf j
    have hint_g := integrableOn_boasBuckDurrmeyer_term hg j
    have hmul : (fun s : ℝ ↦ (s ^ j / (1 + s) ^ (n + j + 2)) * (f s + g s)) =
        fun s : ℝ ↦
          (s ^ j / (1 + s) ^ (n + j + 2)) * f s + (s ^ j / (1 + s) ^ (n + j + 2)) * g s := by
      ext s; ring
    rw [hmul, integral_add hint_f hint_g]
    ring
  have hsum_eq :
      (∑' j : ℕ,
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * (f s + g s)) =
      (∑' j : ℕ,
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s) +
      (∑' j : ℕ,
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * g s) := by
    rw [hterm]
    exact hsf.tsum_add hsg
  rw [hsum_eq]
  ring

/-- Scalar homogeneity of `boasBuckDurrmeyerOp` on `DurrmeyerAdmissible n` functions. -/
theorem boasBuckDurrmeyerOp_const_mul (B : BoasBuckSetup) {n : ℕ} (c : ℝ) {f : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s ↦ c * f s) x = c * boasBuckDurrmeyerOp B n f x := by
  have hsf := summable_boasBuckDurrmeyer_series B hf hx
  simp only [boasBuckDurrmeyerOp_def]
  have hterm :
      (fun j : ℕ ↦
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * (c * f s)) =
      fun j : ℕ ↦ c *
        ((B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s) := by
    ext j
    have hmul : (fun s : ℝ ↦ (s ^ j / (1 + s) ^ (n + j + 2)) * (c * f s)) =
        fun s : ℝ ↦ c * ((s ^ j / (1 + s) ^ (n + j + 2)) * f s) := by
      ext s; ring
    rw [hmul, integral_const_mul]
    ring
  rw [hterm, hsf.tsum_mul_left]
  ring

/-- Linearity under subtraction for `boasBuckDurrmeyerOp`. -/
theorem boasBuckDurrmeyerOp_sub (B : BoasBuckSetup) {n : ℕ} {f g : ℝ → ℝ}
    (hf : DurrmeyerAdmissible n f) (hg : DurrmeyerAdmissible n g) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s ↦ f s - g s) x =
      boasBuckDurrmeyerOp B n f x - boasBuckDurrmeyerOp B n g x := by
  have h : (fun s : ℝ ↦ f s - g s) = fun s : ℝ ↦ f s + (-1) * g s := by ext s; ring
  rw [h, boasBuckDurrmeyerOp_add B hf (hg.const_mul (-1)) hx,
    boasBuckDurrmeyerOp_const_mul B (-1) hg hx]
  ring

/-- Positivity of `boasBuckDurrmeyerOp` on nonnegative admissible functions. -/
theorem boasBuckDurrmeyerOp_nonneg (B : BoasBuckSetup) {n : ℕ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hf_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f s) :
    0 ≤ boasBuckDurrmeyerOp B n f x := by
  have hden := B.denom_pos hn hx
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  rw [boasBuckDurrmeyerOp_def]
  refine mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (B.boasBuckPoly_nonneg hnx) (hf_nn 0 le_rfl))
    (tsum_nonneg fun j ↦ ?_))
  have hθ := B.boasBuckPoly_nonneg (j := j + 1) hnx
  have hβ := ProbabilityTheory.beta_pos (by positivity : 0 < (j : ℝ) + 1)
    (by positivity : 0 < (n : ℝ) + 1)
  refine mul_nonneg (div_nonneg hθ hβ.le) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
    mul_nonneg (by positivity) (hf_nn s hs.le)

/-- Monotonicity of `boasBuckDurrmeyerOp` on `DurrmeyerAdmissible n` functions ordered
on `[0, ∞)`. -/
theorem boasBuckDurrmeyerOp_mono (B : BoasBuckSetup) {n : ℕ} {f g : ℝ → ℝ}
    (hn : 1 ≤ n) (hf : DurrmeyerAdmissible n f) (hg : DurrmeyerAdmissible n g)
    {x : ℝ} (hx : 0 ≤ x) (hfg : ∀ s : ℝ, 0 ≤ s → f s ≤ g s) :
    boasBuckDurrmeyerOp B n f x ≤ boasBuckDurrmeyerOp B n g x := by
  have hdiff : 0 ≤ boasBuckDurrmeyerOp B n (fun s ↦ g s - f s) x :=
    boasBuckDurrmeyerOp_nonneg B hn hx (fun s hs ↦ sub_nonneg.mpr (hfg s hs))
  rw [boasBuckDurrmeyerOp_sub B hg hf hx] at hdiff
  linarith

/-- Triangle inequality `|tilde{B}_n(f; x)| <= tilde{B}_n(|f|; x)` for `DurrmeyerAdmissible n f`. -/
theorem abs_boasBuckDurrmeyerOp_le (B : BoasBuckSetup) {n : ℕ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hf : DurrmeyerAdmissible n f) {x : ℝ} (hx : 0 ≤ x) :
    |boasBuckDurrmeyerOp B n f x| ≤ boasBuckDurrmeyerOp B n (fun s ↦ |f s|) x := by
  have habs := hf.abs
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := boasBuckDurrmeyerOp_mono B hn habs.neg hf hx fun s _ ↦ neg_abs_le (f s)
    rw [show (fun s : ℝ ↦ -|f s|) = fun s : ℝ ↦ (-1) * |f s| by ext s; ring,
      boasBuckDurrmeyerOp_const_mul B (-1) habs hx] at h1
    linarith
  · exact boasBuckDurrmeyerOp_mono B hn hf habs hx fun s _ ↦ le_abs_self (f s)

/-- Cauchy-Schwarz inequality for `boasBuckDurrmeyerOp`: for measurable `u, v` with `u^2, v^2`
admissible of order `n`, `tilde{B}_n(u v; x)^2 <= tilde{B}_n(u^2; x) * tilde{B}_n(v^2; x)`. -/
theorem boasBuckDurrmeyerOp_mul_sq_le (B : BoasBuckSetup) {n : ℕ} {u v : ℝ → ℝ}
    (hn : 1 ≤ n) (hmu : AEStronglyMeasurable u (Measure.restrict volume (Ioi 0)))
    (hmv : AEStronglyMeasurable v (Measure.restrict volume (Ioi 0)))
    (hu2 : DurrmeyerAdmissible n (fun s ↦ u s ^ 2))
    (hv2 : DurrmeyerAdmissible n (fun s ↦ v s ^ 2))
    {x : ℝ} (hx : 0 ≤ x) :
    (boasBuckDurrmeyerOp B n (fun s ↦ u s * v s) x) ^ 2 ≤
      boasBuckDurrmeyerOp B n (fun s ↦ u s ^ 2) x *
        boasBuckDurrmeyerOp B n (fun s ↦ v s ^ 2) x := by
  have huv_adm : DurrmeyerAdmissible n (fun s ↦ u s * v s) := by
    have hsum := (hu2.add hv2).const_mul (1 / 2)
    refine hsum.of_abs_le (hmu.mul hmv) fun s _ ↦ ?_
    have h0 : 0 ≤ (|u s| - |v s|) ^ 2 := sq_nonneg _
    rw [abs_mul]
    nlinarith [sq_abs (u s), sq_abs (v s)]
  let A : ℝ := boasBuckDurrmeyerOp B n (fun s ↦ u s ^ 2) x
  let C : ℝ := boasBuckDurrmeyerOp B n (fun s ↦ v s ^ 2) x
  let D : ℝ := boasBuckDurrmeyerOp B n (fun s ↦ u s * v s) x
  have hA : 0 ≤ A := boasBuckDurrmeyerOp_nonneg B hn hx fun s _ ↦ sq_nonneg _
  have hC : 0 ≤ C := boasBuckDurrmeyerOp_nonneg B hn hx fun s _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * D * t + C := fun t ↦ by
    have hpos : ∀ s : ℝ, 0 ≤ t ^ 2 * u s ^ 2 + (2 * t * (u s * v s) + v s ^ 2) := fun s ↦ by
      have : (t * u s + v s) ^ 2 ≥ 0 := sq_nonneg _
      linarith
    have hlin := boasBuckDurrmeyerOp_nonneg B hn hx fun s _ ↦ hpos s
    rw [boasBuckDurrmeyerOp_add B (hu2.const_mul (t ^ 2))
        ((huv_adm.const_mul (2 * t)).add hv2) hx,
      boasBuckDurrmeyerOp_const_mul B (t ^ 2) hu2 hx,
      boasBuckDurrmeyerOp_add B (huv_adm.const_mul (2 * t)) hv2 hx,
      boasBuckDurrmeyerOp_const_mul B (2 * t) huv_adm hx] at hlin
    dsimp only [A, C, D]
    linarith
  change D ^ 2 ≤ A * C
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0, zero_mul]
    by_contra! hDpos
    have hDt : D ≠ 0 := by
      intro h0
      rw [h0] at hDpos
      linarith [sq_nonneg (0 : ℝ)]
    have hq := hquad (-(C + 1) / (2 * D))
    rw [← hA0, zero_mul, zero_add] at hq
    have h2D : 2 * D ≠ 0 := mul_ne_zero two_ne_zero hDt
    have hsimp : 2 * D * (-(C + 1) / (2 * D)) + C = -1 := by
      field_simp [h2D]; ring
    rw [hsimp] at hq
    linarith
  · have hq := hquad (-D / A)
    have hmul : 0 ≤ A * (A * (-D / A) ^ 2 + 2 * D * (-D / A) + C) :=
      mul_nonneg hApos.le hq
    have hsimp : A * (A * (-D / A) ^ 2 + 2 * D * (-D / A) + C) = A * C - D ^ 2 := by
      field_simp [hApos.ne']; ring
    rw [hsimp] at hmul
    linarith

/-- Concave power / Hölder inequality for `boasBuckDurrmeyerOp`: for `1 ≤ n`, `0 ≤ x`,
`0 < α ≤ 1`, and `DurrmeyerAdmissible n g` with `0 ≤ g s` on `[0, ∞)`,
`tilde{B}_n(g^α; x) <= tilde{B}_n(g; x)^α`. -/
lemma boasBuckDurrmeyerOp_rpow_le_aux (B : BoasBuckSetup) {n : ℕ} {g : ℝ → ℝ}
    (hn : 1 ≤ n) (hg : DurrmeyerAdmissible n g) (hg_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (h1 : boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ 1) x = 1) :
    boasBuckDurrmeyerOp B n (fun s ↦ (g s) ^ α) x ≤ (boasBuckDurrmeyerOp B n g x) ^ α := by
  have hgα_adm : DurrmeyerAdmissible n (fun s ↦ (g s) ^ α) := by
    rcases hg with ⟨hm, σ, hσ0, hσn, M, hM, hb⟩
    have hmα : AEStronglyMeasurable (fun s ↦ (g s) ^ α) (Measure.restrict volume (Ioi 0)) :=
      (Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable hm
    refine ⟨hmα, σ, hσ0, hσn, M + 1, by positivity, fun s hs ↦ ?_⟩
    have hgs0 : 0 ≤ g s := hg_nn s hs.le
    rw [abs_of_nonneg (Real.rpow_nonneg hgs0 α)]
    have h1g : (g s) ^ α ≤ 1 + g s := by
      rcases le_or_gt (g s) 1 with hle | hgt
      · exact (Real.rpow_le_one hgs0 hle hα0.le).trans (by linarith)
      · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hα1).trans
          (by rw [Real.rpow_one]; linarith)
    have hb_s : g s ≤ M * (1 + s ^ σ) := by
      simpa [abs_of_nonneg hgs0] using hb s hs
    have h1_le : 1 ≤ 1 + s ^ σ := by linarith [Real.rpow_nonneg hs.le σ]
    nlinarith
  let A : ℝ := boasBuckDurrmeyerOp B n g x
  have hA : 0 ≤ A := boasBuckDurrmeyerOp_nonneg B hn hx hg_nn
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · simp
  · change boasBuckDurrmeyerOp B n (fun s ↦ (g s) ^ α) x ≤ A ^ α
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · rw [← hA0, Real.zero_rpow hα0.ne']
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      set δ : ℝ := (ε / 2) ^ α⁻¹
      have hδ0 : 0 < δ := Real.rpow_pos_of_pos (half_pos hε) _
      have hδα : δ ^ α = ε / 2 := by
        dsimp only [δ]
        rw [← Real.rpow_mul (half_pos hε).le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
      have h_ineq : ∀ s : ℝ, 0 ≤ s →
          (g s) ^ α ≤ δ ^ (α - 1) * g s + (ε / 2) * 1 := by
        intro s hs
        have hgs0 : 0 ≤ g s := hg_nn s hs
        rcases le_or_gt (g s) δ with hle | hgt
        · calc (g s) ^ α ≤ δ ^ α := Real.rpow_le_rpow hgs0 hle hα0.le
            _ = ε / 2 := hδα
            _ ≤ δ ^ (α - 1) * g s + (ε / 2) * 1 := by
                linarith [mul_nonneg (Real.rpow_nonneg hδ0.le (α - 1)) hgs0]
        · have h_ge1 : 1 ≤ g s / δ := (one_le_div hδ0).mpr hgt.le
          have h_rpow : (g s / δ) ^ α ≤ g s / δ :=
            (Real.rpow_le_rpow_of_exponent_le h_ge1 hα_lt.le).trans_eq (Real.rpow_one _)
          have hmul := mul_le_mul_of_nonneg_right h_rpow (Real.rpow_nonneg hδ0.le α)
          rw [← Real.mul_rpow (div_nonneg hgs0 hδ0.le) hδ0.le,
            div_mul_cancel₀ (g s) hδ0.ne'] at hmul
          have hpow : δ ^ α / δ = δ ^ (α - 1) := (Real.rpow_sub_one hδ0.ne' α).symm
          calc (g s) ^ α ≤ (g s / δ) * δ ^ α := hmul
            _ = (δ ^ α / δ) * g s := by ring
            _ = δ ^ (α - 1) * g s := by rw [hpow]
            _ ≤ δ ^ (α - 1) * g s + (ε / 2) * 1 := by linarith
      have hadm_rhs := (hg.const_mul (δ ^ (α - 1))).add
        ((durrmeyerAdmissible_const n 1).const_mul (ε / 2))
      have hmono := boasBuckDurrmeyerOp_mono B hn hgα_adm hadm_rhs hx h_ineq
      rw [boasBuckDurrmeyerOp_add B (hg.const_mul (δ ^ (α - 1)))
          ((durrmeyerAdmissible_const n 1).const_mul (ε / 2)) hx,
        boasBuckDurrmeyerOp_const_mul B (δ ^ (α - 1)) hg hx,
        boasBuckDurrmeyerOp_const_mul B (ε / 2) (durrmeyerAdmissible_const n 1) hx,
        h1, mul_one] at hmono
      change boasBuckDurrmeyerOp B n (fun s ↦ (g s) ^ α) x ≤ δ ^ (α - 1) * A + ε / 2 at hmono
      rw [← hA0, mul_zero, zero_add] at hmono
      linarith
    · have h_young : ∀ s : ℝ, 0 ≤ s →
          (g s / A) ^ α ≤ α * (g s / A) + (1 - α) := fun s hs ↦ by
        have hgs0 : 0 ≤ g s := hg_nn s hs
        have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := α) (w₂ := 1 - α)
          (p₁ := g s / A) (p₂ := 1) hα0.le (by linarith) (div_nonneg hgs0 hApos.le) zero_le_one
          (by ring)
        simpa [Real.one_rpow] using h
      have h_scaled : ∀ s : ℝ, 0 ≤ s →
          (g s) ^ α ≤ (α * A ^ (α - 1)) * g s + ((1 - α) * A ^ α) * 1 := fun s hs ↦ by
        have hgs0 : 0 ≤ g s := hg_nn s hs
        have hmul := mul_le_mul_of_nonneg_right (h_young s hs) (Real.rpow_nonneg hApos.le α)
        rw [← Real.mul_rpow (div_nonneg hgs0 hApos.le) hApos.le,
          div_mul_cancel₀ (g s) hApos.ne'] at hmul
        have hpow : A ^ α / A = A ^ (α - 1) := by
          rw [Real.rpow_sub_one hApos.ne']
        calc (g s) ^ α ≤ (α * (g s / A) + (1 - α)) * A ^ α := hmul
          _ = α * (A ^ α / A) * g s + (1 - α) * A ^ α * 1 := by ring
          _ = (α * A ^ (α - 1)) * g s + ((1 - α) * A ^ α) * 1 := by rw [hpow]
      have hadm_rhs := ((hg.const_mul (α * A ^ (α - 1))).add
        ((durrmeyerAdmissible_const n 1).const_mul ((1 - α) * A ^ α)))
      have hmono := boasBuckDurrmeyerOp_mono B hn hgα_adm hadm_rhs hx h_scaled
      rw [boasBuckDurrmeyerOp_add B (hg.const_mul (α * A ^ (α - 1)))
          ((durrmeyerAdmissible_const n 1).const_mul ((1 - α) * A ^ α)) hx,
        boasBuckDurrmeyerOp_const_mul B (α * A ^ (α - 1)) hg hx,
        boasBuckDurrmeyerOp_const_mul B ((1 - α) * A ^ α) (durrmeyerAdmissible_const n 1) hx,
        h1, mul_one] at hmono
      have hrhs : α * A ^ (α - 1) * A + (1 - α) * A ^ α = A ^ α := by
        have hmul : A ^ (α - 1) * A = A ^ α := by
          rw [← Real.rpow_add_one hApos.ne']
          congr 1; ring
        calc α * A ^ (α - 1) * A + (1 - α) * A ^ α
            = α * (A ^ (α - 1) * A) + (1 - α) * A ^ α := by ring
          _ = α * A ^ α + (1 - α) * A ^ α := by rw [hmul]
          _ = A ^ α := by ring
      linarith

end Papers.arxiv_2503_02243
