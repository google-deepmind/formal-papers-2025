module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, "Moment Inequalities for
   Suprema of Gaussian Random Processes", arXiv:2504.12478, https://arxiv.org/abs/2504.12478.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2504_12478.GaussianCorrelation
public import Papers.arxiv_2504_12478.GaussianInterpolation
public import TauCeti.Probability.HasLaw

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Papers.arxiv_2504_12478.AuxiliaryLemmas

/-!
# Smooth `ℓ^p` Maximum Approximation and Interpolation Remainder Bounds

This module formalizes the smooth test function `f_p(x) = (∑_i x_i^p + e^{-p^2})^{m/p}` of
Subsection 2.1 of Simona Diaconu, *Moment Inequalities for Suprema of Gaussian
Random Processes* (`arXiv:2504.12478v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_12478.smoothMaxBase` and `Papers.arxiv_2504_12478.smoothMaxPow`:
  the positive regularizer `A_p(x) = ∑ i, x i ^ p + exp (-p^2)` and smooth maximum power
  approximation `f_p(x) = A_p(x) ^ (m / p)` for even `p`.
* `Papers.arxiv_2504_12478.contDiff_smoothMaxPow`,
  `Papers.arxiv_2504_12478.sup_abs_rpow_le_smoothMaxPow`,
  `Papers.arxiv_2504_12478.smoothMaxPow_le_two_rpow_mul`, and
  `Papers.arxiv_2504_12478.tendsto_smoothMaxPow_even`: `C^∞` regularity, the two-sided
  sandwich bound `\eqref{bdd}`, and pointwise convergence to `(max_i |x_i|)^m`.
* `Papers.arxiv_2504_12478.partialDeriv1_smoothMaxPow`,
  `Papers.arxiv_2504_12478.partialDeriv2_smoothMaxPow`, and
  `Papers.arxiv_2504_12478.exists_partialDeriv2_smoothMaxPow_growth`: closed-form first and
  second coordinate partial derivatives and polynomial second-derivative growth for `m ≤ p`.
* `moment_sup_abs_le_of_nondeg_indep`: proof of Theorem 1 in the non-degenerate independent case
  `\eqref{str}` via mean-value
  Gaussian interpolation `\eqref{meant}`, the decomposition `Z_{p,u} = Z_{p,u,-} + Z_{p,u,0}`
  (`\eqref{decomp}`), and dominated convergence `\eqref{pin}`.

## Source correspondence

* Subsection 2.1, `\eqref{bdd}`, `\eqref{pin}`, `\eqref{meant}`,
  `\eqref{decomp}`, Parts I–III: `smoothMaxBase`, `smoothMaxPow`, `contDiff_smoothMaxPow`,
  `sup_abs_rpow_le_smoothMaxPow`, `smoothMaxPow_le_two_rpow_mul`, `tendsto_smoothMaxPow_even`,
  `partialDeriv1_smoothMaxPow`, `partialDeriv2_smoothMaxPow`,
  `exists_partialDeriv2_smoothMaxPow_growth`, `moment_sup_abs_le_of_nondeg_indep`.

## Formalization Notes

* In Subsection 2.1 (Part III, display before `\eqref{decomp}`), the intermediate sum over
  `1 ≤ i < j ≤ k` prints `(Δ_{ii} + Δ_{ij}) |x_i|^{p-1} |x_j|^{p-1}` in place of
  `(Δ_{ii} + Δ_{jj}) |x_i|^{p-1} |x_j|^{p-1}` before factoring as
  `|x_i|^{p-2} |x_j|^{p-2} (|x_i| - |x_j|) (Δ_{ii} |x_j| - Δ_{jj} |x_i|)`. The factored identity
  and all subsequent bounds are unaffected.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2504_12478

/-! ### 1. Smooth Test Function `f_p` and Two-Sided Sandwich Bounds (`\eqref{bdd}`) -/

/-- Positive regularized `ℓ^p` sum `A_p(x) = ∑ i, x i ^ p + exp (-((p : ℝ) ^ 2))`. -/
def smoothMaxBase {k : ℕ} (p : ℕ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin k, x i ^ p + Real.exp (-((p : ℝ) ^ 2))

/-- Definitional unfolding of `smoothMaxBase`. -/
theorem smoothMaxBase_def {k : ℕ} (p : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    smoothMaxBase p x = ∑ i : Fin k, x i ^ p + Real.exp (-((p : ℝ) ^ 2)) := by rfl

/-- Smooth approximation `f_p(x) = (∑ i, x i ^ p + exp (-p^2)) ^ (m / p)` to `(max_i |x_i|)^m`. -/
def smoothMaxPow {k : ℕ} (m : ℝ) (p : ℕ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  smoothMaxBase p x ^ (m / (p : ℝ))

/-- Definitional unfolding of `smoothMaxPow`. -/
theorem smoothMaxPow_def {k : ℕ} (m : ℝ) (p : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    smoothMaxPow m p x = smoothMaxBase p x ^ (m / (p : ℝ)) := by rfl

/-- For even `p`, `smoothMaxBase p x ≥ exp (-p^2) > 0` everywhere on `EuclideanSpace ℝ (Fin k)`. -/
theorem exp_neg_sq_le_smoothMaxBase {k p : ℕ} (hp : Even p) (x : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-((p : ℝ) ^ 2)) ≤ smoothMaxBase p x := by
  rw [smoothMaxBase_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hp.pow_nonneg (x i)]

/-- Strict positivity of `smoothMaxBase p x` for even `p`. -/
theorem smoothMaxBase_pos {k p : ℕ} (hp : Even p) (x : EuclideanSpace ℝ (Fin k)) :
    0 < smoothMaxBase p x :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_sq_le_smoothMaxBase hp x)

/-- Smoothness (`ContDiff ℝ ⊤`) of `smoothMaxBase p` on `EuclideanSpace ℝ (Fin k)`. -/
theorem contDiff_smoothMaxBase (k p : ℕ) : ContDiff ℝ ⊤ (smoothMaxBase (k := k) p) :=
  (ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow p).add contDiff_const

/-- Smoothness (`ContDiff ℝ ⊤`) of `smoothMaxPow m p` on `EuclideanSpace ℝ (Fin k)` for even `p`. -/
theorem contDiff_smoothMaxPow {k p : ℕ} (m : ℝ) (hp : Even p) :
    ContDiff ℝ ⊤ (smoothMaxPow (k := k) m p) :=
  (contDiff_smoothMaxBase k p).rpow_const_of_ne fun x ↦ (smoothMaxBase_pos hp x).ne'

/-- General power triangle bound: `(a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α)` for `a, b ≥ 0`,
`α > 0`. -/
private lemma rpow_add_le_two_rpow_mul {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) :
    (a + b) ^ α ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc
    (a + b) ^ α ≤ (2 * max a b) ^ α :=
      Real.rpow_le_rpow (add_nonneg ha hb) hmax hα.le
    _ = (2 : ℝ) ^ α * (max a b) ^ α :=
      Real.mul_rpow (by norm_num) hmax_nn
    _ ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg ha α]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg hb α]

/-- Lower sandwich bound (`\eqref{bdd}` LHS): `(max_i |x_i|)^m ≤ f_p(x)` for `m > 0` and even
`p ≥ 2`. -/
theorem sup_abs_rpow_le_smoothMaxPow {k p : ℕ} [NeZero k] (hp : Even p) (hp_pos : 0 < p)
    {m : ℝ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin k)) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|) ^ m ≤ smoothMaxPow m p x := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| with hM_def
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |x i|)
  have hM_eq : M = |x i₀| := hM_def.trans hi₀
  have hM_nn : 0 ≤ M := hM_eq ▸ abs_nonneg (x i₀)
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hbase : M ^ p ≤ smoothMaxBase p x := by
    rw [smoothMaxBase_def, hM_eq]
    have hsingle : |x i₀| ^ p ≤ ∑ i : Fin k, x i ^ p := by
      rw [hp.pow_abs (x i₀)]
      exact Finset.single_le_sum (fun i _ ↦ hp.pow_nonneg (x i)) (Finset.mem_univ i₀)
    linarith [Real.exp_pos (-((p : ℝ) ^ 2))]
  calc
    M ^ m = (M ^ (p : ℝ)) ^ (m / (p : ℝ)) := by
      rw [← Real.rpow_mul hM_nn, mul_div_cancel₀ m hp_real.ne']
    _ = (M ^ p) ^ (m / (p : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ smoothMaxBase p x ^ (m / (p : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hM_nn p) hbase (div_nonneg hm.le hp_real.le)
    _ = smoothMaxPow m p x := rfl

/-- Upper sandwich bound (`\eqref{bdd}` RHS):
`f_p(x) ≤ 2^{m/p} * (k^{m/p} * (max_i |x_i|)^m + exp (-p m))` for `m > 0` and even `p ≥ 2`. -/
theorem smoothMaxPow_le_two_rpow_mul {k p : ℕ} [NeZero k] (hp : Even p) (hp_pos : 0 < p)
    {m : ℝ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin k)) :
    smoothMaxPow m p x ≤
      (2 : ℝ) ^ (m / (p : ℝ)) *
        ((k : ℝ) ^ (m / (p : ℝ)) *
          (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|) ^ m +
          Real.exp (-((p : ℝ) * m))) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (x 0))
    (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ 0))
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hmp_pos : 0 < m / (p : ℝ) := div_pos hm hp_real
  have hsum_le : ∑ i : Fin k, x i ^ p ≤ (k : ℝ) * M ^ p := by
    calc
      ∑ i : Fin k, x i ^ p ≤ ∑ _i : Fin k, M ^ p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← hp.pow_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)) p
      _ = (k : ℝ) * M ^ p := by simp
  have hsum_nn : 0 ≤ ∑ i : Fin k, x i ^ p :=
    Finset.sum_nonneg fun i _ ↦ hp.pow_nonneg (x i)
  have hexp_nn : 0 ≤ Real.exp (-((p : ℝ) ^ 2)) := (Real.exp_pos _).le
  have hstep1 : smoothMaxPow m p x ≤
      (2 : ℝ) ^ (m / (p : ℝ)) *
        ((∑ i : Fin k, x i ^ p) ^ (m / (p : ℝ)) +
          Real.exp (-((p : ℝ) ^ 2)) ^ (m / (p : ℝ))) := by
    rw [smoothMaxPow_def, smoothMaxBase_def]
    exact rpow_add_le_two_rpow_mul hsum_nn hexp_nn hmp_pos
  have hstep2 : (∑ i : Fin k, x i ^ p) ^ (m / (p : ℝ)) ≤
      (k : ℝ) ^ (m / (p : ℝ)) * M ^ m := by
    calc
      (∑ i : Fin k, x i ^ p) ^ (m / (p : ℝ))
          ≤ ((k : ℝ) * M ^ p) ^ (m / (p : ℝ)) :=
        Real.rpow_le_rpow hsum_nn hsum_le hmp_pos.le
      _ = (k : ℝ) ^ (m / (p : ℝ)) * (M ^ p) ^ (m / (p : ℝ)) :=
        Real.mul_rpow (Nat.cast_nonneg k) (pow_nonneg hM_nn p)
      _ = (k : ℝ) ^ (m / (p : ℝ)) * M ^ m := by
        rw [← Real.rpow_natCast M p, ← Real.rpow_mul hM_nn, mul_div_cancel₀ m hp_real.ne']
  have hstep3 : Real.exp (-((p : ℝ) ^ 2)) ^ (m / (p : ℝ)) = Real.exp (-((p : ℝ) * m)) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hp_real.ne']
  calc
    smoothMaxPow m p x ≤
        (2 : ℝ) ^ (m / (p : ℝ)) *
          ((∑ i : Fin k, x i ^ p) ^ (m / (p : ℝ)) +
            Real.exp (-((p : ℝ) ^ 2)) ^ (m / (p : ℝ))) := hstep1
    _ ≤ (2 : ℝ) ^ (m / (p : ℝ)) *
          ((k : ℝ) ^ (m / (p : ℝ)) * M ^ m + Real.exp (-((p : ℝ) * m))) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      linarith

/-- Pointwise limit along even integers `p = 2 * (n + 1)`: `f_{2(n+1)}(x) → (max_i |x_i|)^m`. -/
theorem tendsto_smoothMaxPow_even {k : ℕ} [NeZero k] {m : ℝ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n : ℕ ↦ smoothMaxPow m (2 * (n + 1)) x)
      atTop (𝓝 ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|) ^ m)) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|
  have hlower : ∀ n : ℕ, M ^ m ≤ smoothMaxPow m (2 * (n + 1)) x := fun n ↦
    sup_abs_rpow_le_smoothMaxPow (even_two_mul _) (by positivity) hm x
  have hupper : ∀ n : ℕ, smoothMaxPow m (2 * (n + 1)) x ≤
      (2 : ℝ) ^ (m / ((2 * (n + 1) : ℕ) : ℝ)) *
        ((k : ℝ) ^ (m / ((2 * (n + 1) : ℕ) : ℝ)) * M ^ m +
          Real.exp (-(((2 * (n + 1) : ℕ) : ℝ) * m))) := fun n ↦
    smoothMaxPow_le_two_rpow_mul (even_two_mul _) (by positivity) hm x
  have hseq : Tendsto (fun n : ℕ ↦ 2 * (n + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ by omega) fun b ↦ ⟨b, by omega⟩
  have hdiv0 : Tendsto (fun n : ℕ ↦ m / ((2 * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat m).comp hseq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have h2_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (m / ((2 * (n + 1) : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).rpow hdiv0 (Or.inl (by norm_num))
  have hk_lim : Tendsto (fun n : ℕ ↦ (k : ℝ) ^ (m / ((2 * (n + 1) : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).rpow hdiv0 (Or.inl hk_pos.ne')
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(((2 * (n + 1) : ℕ) : ℝ) * m)))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ?_)
    exact (tendsto_natCast_atTop_atTop.comp hseq).atTop_mul_const hm
  have hupper_lim : Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ (m / ((2 * (n + 1) : ℕ) : ℝ)) *
        ((k : ℝ) ^ (m / ((2 * (n + 1) : ℕ) : ℝ)) * M ^ m +
          Real.exp (-(((2 * (n + 1) : ℕ) : ℝ) * m))))
      atTop (𝓝 (M ^ m)) := by
    simpa using h2_lim.mul ((hk_lim.mul_const (M ^ m)).add hexp_lim)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall hlower) (Eventually.of_forall hupper)

/-! ### 2. Partial Derivatives and Polynomial Growth of `f_p` -/

/-- First partial derivative of `smoothMaxPow m p` for even `p ≥ 2`:
`∂_i f_p(x) = m * A_p(x) ^ (m / p - 1) * x_i ^ (p - 1)`. -/
theorem partialDeriv1_smoothMaxPow {k p : ℕ} (hp : Even p) (hp_pos : 0 < p) (m : ℝ)
    (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    partialDeriv1 (smoothMaxPow m p) i x =
      m * smoothMaxBase p x ^ (m / (p : ℝ) - 1) * x i ^ (p - 1) := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hA_pos : 0 < smoothMaxBase p x := smoothMaxBase_pos hp x
  have hline : HasDerivAt (fun t : ℝ ↦ smoothMaxBase p (x + t • EuclideanSpace.single i 1))
      ((p : ℝ) * x i ^ (p - 1)) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j : Fin k, (x + t • EuclideanSpace.single i 1).ofLp j ^ p)
        (∑ j : Fin k, (p : ℝ) * (x + (0 : ℝ) • EuclideanSpace.single i 1).ofLp j ^ (p - 1) *
          (EuclideanSpace.single i (1 : ℝ)).ofLp j) 0 := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hc : HasDerivAt (fun t : ℝ ↦ (x + t • EuclideanSpace.single i 1).ofLp j)
          ((EuclideanSpace.single i (1 : ℝ)).ofLp j) 0 := by
        have h1 : (fun t : ℝ ↦ (x + t • EuclideanSpace.single i 1).ofLp j) =
            fun t : ℝ ↦ x j + t * (EuclideanSpace.single i (1 : ℝ)).ofLp j := by
          ext t; simp
        rw [h1]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((EuclideanSpace.single i (1 : ℝ)).ofLp j)).const_add (x j)
      convert (hc.pow p) using 1
    have hsum_eval : ∑ j : Fin k, (p : ℝ) *
        (x + (0 : ℝ) • EuclideanSpace.single i 1).ofLp j ^ (p - 1) *
        (EuclideanSpace.single i (1 : ℝ)).ofLp j = (p : ℝ) * x i ^ (p - 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_eval] at hsum
    simpa [smoothMaxBase_def] using hsum.add_const (Real.exp (-((p : ℝ) ^ 2)))
  have hpow : HasDerivAt
      (fun t : ℝ ↦ smoothMaxPow m p (x + t • EuclideanSpace.single i 1))
      ((m / (p : ℝ)) * smoothMaxBase p (x + (0 : ℝ) • EuclideanSpace.single i 1) ^
        (m / (p : ℝ) - 1) * ((p : ℝ) * x i ^ (p - 1))) 0 := by
    have h0 : smoothMaxBase p (x + (0 : ℝ) • EuclideanSpace.single i 1) ≠ 0 := by
      simpa using hA_pos.ne'
    convert hline.rpow_const (p := m / (p : ℝ)) (Or.inl h0) using 1
    · ext t; simp [smoothMaxPow, div_eq_mul_inv]
    · ring
  have hdiff : Differentiable ℝ (smoothMaxPow (k := k) m p) :=
    (contDiff_smoothMaxPow m hp).differentiable (by simp)
  have hcoord_deriv := (hasDerivAt_coord_line hdiff x i 0).deriv
  simp only [zero_smul, add_zero] at hcoord_deriv
  rw [← hcoord_deriv, hpow.deriv]
  simp only [zero_smul, add_zero]
  field_simp [hp_real.ne']

/-- Second partial derivative of `smoothMaxPow m p` for even `p ≥ 2`:
`∂_i ∂_j f_p(x) = m * (m - p) * A_p(x)^{m/p - 2} * x_i^{p-1} * x_j^{p-1} +`
`  (if i = j then m * (p - 1) * A_p(x)^{m/p - 1} * x_i^{p-2} else 0)`. -/
theorem partialDeriv2_smoothMaxPow {k p : ℕ} (hp : Even p) (hp2 : 2 ≤ p) (m : ℝ)
    (i j : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    partialDeriv2 (smoothMaxPow m p) i j x =
      m * (m - (p : ℝ)) * smoothMaxBase p x ^ (m / (p : ℝ) - 2) * x i ^ (p - 1) * x j ^ (p - 1) +
        if i = j then m * ((p : ℝ) - 1) * smoothMaxBase p x ^ (m / (p : ℝ) - 1) * x i ^ (p - 2)
        else 0 := by
  have hp_pos : 0 < p := by omega
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hA_pos : 0 < smoothMaxBase p x := smoothMaxBase_pos hp x
  have hlineA : HasDerivAt (fun t : ℝ ↦ smoothMaxBase p (x + t • EuclideanSpace.single i 1))
      ((p : ℝ) * x i ^ (p - 1)) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ r : Fin k, (x + t • EuclideanSpace.single i 1).ofLp r ^ p)
        (∑ r : Fin k, (p : ℝ) * (x + (0 : ℝ) • EuclideanSpace.single i 1).ofLp r ^ (p - 1) *
          (EuclideanSpace.single i (1 : ℝ)).ofLp r) 0 := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hc : HasDerivAt (fun t : ℝ ↦ (x + t • EuclideanSpace.single i 1).ofLp r)
          ((EuclideanSpace.single i (1 : ℝ)).ofLp r) 0 := by
        have h1 : (fun t : ℝ ↦ (x + t • EuclideanSpace.single i 1).ofLp r) =
            fun t : ℝ ↦ x r + t * (EuclideanSpace.single i (1 : ℝ)).ofLp r := by
          ext t; simp
        rw [h1]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((EuclideanSpace.single i (1 : ℝ)).ofLp r)).const_add (x r)
      convert (hc.pow p) using 1
    have hsum_eval : ∑ r : Fin k, (p : ℝ) *
        (x + (0 : ℝ) • EuclideanSpace.single i 1).ofLp r ^ (p - 1) *
        (EuclideanSpace.single i (1 : ℝ)).ofLp r = (p : ℝ) * x i ^ (p - 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_eval] at hsum
    simpa [smoothMaxBase_def] using hsum.add_const (Real.exp (-((p : ℝ) ^ 2)))
  have hApow : HasDerivAt
      (fun t : ℝ ↦ smoothMaxBase p (x + t • EuclideanSpace.single i 1) ^ (m / (p : ℝ) - 1))
      ((m / (p : ℝ) - 1) *
        smoothMaxBase p (x + (0 : ℝ) • EuclideanSpace.single i 1) ^ (m / (p : ℝ) - 1 - 1) *
        ((p : ℝ) * x i ^ (p - 1))) 0 := by
    have h0 : smoothMaxBase p (x + (0 : ℝ) • EuclideanSpace.single i 1) ≠ 0 := by
      simpa using hA_pos.ne'
    convert hlineA.rpow_const (p := m / (p : ℝ) - 1) (Or.inl h0) using 1
    ring
  have hcoord : HasDerivAt
      (fun t : ℝ ↦ (x + t • EuclideanSpace.single i 1).ofLp j ^ (p - 1))
      (((p - 1 : ℕ) : ℝ) * (x + (0 : ℝ) • EuclideanSpace.single i 1).ofLp j ^ (p - 1 - 1) *
        (EuclideanSpace.single i (1 : ℝ)).ofLp j) 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ (x + t • EuclideanSpace.single i 1).ofLp j)
        ((EuclideanSpace.single i (1 : ℝ)).ofLp j) 0 := by
      have h1 : (fun t : ℝ ↦ (x + t • EuclideanSpace.single i 1).ofLp j) =
          fun t : ℝ ↦ x j + t * (EuclideanSpace.single i (1 : ℝ)).ofLp j := by
        ext t; simp
      rw [h1]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        ((EuclideanSpace.single i (1 : ℝ)).ofLp j)).const_add (x j)
    convert (hc.pow (p - 1)) using 1
  have hprod : HasDerivAt
      (fun t : ℝ ↦ partialDeriv1 (smoothMaxPow m p) j (x + t • EuclideanSpace.single i 1))
      (m * (((m / (p : ℝ) - 1) *
        smoothMaxBase p (x + (0 : ℝ) • EuclideanSpace.single i 1) ^ (m / (p : ℝ) - 1 - 1) *
        ((p : ℝ) * x i ^ (p - 1))) *
        (x + (0 : ℝ) • EuclideanSpace.single i 1).ofLp j ^ (p - 1) +
        smoothMaxBase p (x + (0 : ℝ) • EuclideanSpace.single i 1) ^ (m / (p : ℝ) - 1) *
        (((p - 1 : ℕ) : ℝ) * (x + (0 : ℝ) • EuclideanSpace.single i 1).ofLp j ^ (p - 1 - 1) *
          (EuclideanSpace.single i (1 : ℝ)).ofLp j))) 0 := by
    have hfun :
        (fun t : ℝ ↦ partialDeriv1 (smoothMaxPow m p) j (x + t • EuclideanSpace.single i 1)) =
        fun t : ℝ ↦ m * (smoothMaxBase p (x + t • EuclideanSpace.single i 1) ^ (m / (p : ℝ) - 1) *
          (x + t • EuclideanSpace.single i 1).ofLp j ^ (p - 1)) := by
      ext t
      rw [partialDeriv1_smoothMaxPow hp hp_pos m j]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact (hApow.mul hcoord).const_mul m
  have hc2 : ContDiff ℝ 2 (smoothMaxPow (k := k) m p) :=
    (contDiff_smoothMaxPow m hp).of_le (by norm_num)
  have hcoord_deriv2 := (hasDerivAt_partialDeriv1_coord_line hc2 x i j 0).deriv
  simp only [zero_smul, add_zero] at hcoord_deriv2
  rw [← hcoord_deriv2, hprod.deriv]
  simp only [zero_smul, add_zero]
  have hexp_eq : m / (p : ℝ) - 1 - 1 = m / (p : ℝ) - 2 := by ring
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hp2_sub : p - 1 - 1 = p - 2 := by omega
  rw [hexp_eq, hp1_cast, hp2_sub]
  by_cases hij : i = j
  · subst hij
    have hsingle : (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1 := by simp
    rw [hsingle]; simp only [↓reduceIte, mul_one]; field_simp [hp_real.ne']
  · have hji : j ≠ i := Ne.symm hij
    have hsingle : (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 := by simp [hji]
    rw [hsingle]; simp only [hij, ↓reduceIte, mul_zero, add_zero]; field_simp [hp_real.ne']

/-- Polynomial growth bound on second partial derivatives of `smoothMaxPow m p` for even `p ≥ 2`
with `m ≤ p`. -/
theorem exists_partialDeriv2_smoothMaxPow_growth {k p : ℕ} (hp : Even p) (hp2 : 2 ≤ p)
    {m : ℝ} (hm : 1 ≤ m) (hm_le : m ≤ (p : ℝ)) :
    ∃ C ≥ 0, ∃ q : ℕ, ∀ (i j : Fin k) (x : EuclideanSpace ℝ (Fin k)),
      |partialDeriv2 (smoothMaxPow m p) i j x| ≤ C * (1 + ‖x‖ ^ q) := by
  have hp_pos : 0 < p := by omega
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hmp1_le : m / (p : ℝ) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hp_real]
    exact hm_le
  have hmp2_le : m / (p : ℝ) - 2 ≤ 0 := by linarith
  let e0 : ℝ := Real.exp (-((p : ℝ) ^ 2))
  have he0_pos : 0 < e0 := Real.exp_pos _
  let B2 : ℝ := e0 ^ (m / (p : ℝ) - 2)
  have hB2_nn : 0 ≤ B2 := Real.rpow_nonneg he0_pos.le _
  let B1 : ℝ := e0 ^ (m / (p : ℝ) - 1)
  have hB1_nn : 0 ≤ B1 := Real.rpow_nonneg he0_pos.le _
  have hp1_nn : 0 ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
    linarith
  let C : ℝ := |m * (m - (p : ℝ))| * B2 + m * ((p : ℝ) - 1) * B1
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg (abs_nonneg _) hB2_nn)
    (mul_nonneg (mul_nonneg (by linarith) hp1_nn) hB1_nn)
  refine ⟨C, hC_nn, 2 * p - 2, fun i j x ↦ ?_⟩
  have hA_ge : e0 ≤ smoothMaxBase p x := exp_neg_sq_le_smoothMaxBase hp x
  have hA_pow2 : smoothMaxBase p x ^ (m / (p : ℝ) - 2) ≤ B2 :=
    Real.rpow_le_rpow_of_nonpos he0_pos hA_ge hmp2_le
  have hA_pow1 : smoothMaxBase p x ^ (m / (p : ℝ) - 1) ≤ B1 :=
    Real.rpow_le_rpow_of_nonpos he0_pos hA_ge hmp1_le
  have hxi_le : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hxj_le : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  have hprod_le : |x i ^ (p - 1)| * |x j ^ (p - 1)| ≤ 1 + ‖x‖ ^ (2 * p - 2) := by
    rw [abs_pow, abs_pow]
    have h1 : |x i| ^ (p - 1) * |x j| ^ (p - 1) ≤ ‖x‖ ^ (p - 1) * ‖x‖ ^ (p - 1) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxi_le _)
        (pow_le_pow_left₀ (abs_nonneg _) hxj_le _) (pow_nonneg (abs_nonneg _) _)
        (pow_nonneg (norm_nonneg _) _)
    rw [← pow_add, show p - 1 + (p - 1) = 2 * p - 2 by omega] at h1
    linarith
  have hdiag_le : |x i ^ (p - 2)| ≤ 1 + ‖x‖ ^ (2 * p - 2) := by
    rw [abs_pow]
    have h1 : |x i| ^ (p - 2) ≤ ‖x‖ ^ (p - 2) :=
      pow_le_pow_left₀ (abs_nonneg _) hxi_le _
    rcases le_total ‖x‖ 1 with hx1 | hx1
    · have : ‖x‖ ^ (p - 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hx1
      linarith [pow_nonneg (norm_nonneg x) (2 * p - 2)]
    · have : ‖x‖ ^ (p - 2) ≤ ‖x‖ ^ (2 * p - 2) :=
        pow_le_pow_right₀ hx1 (by omega)
      linarith
  rw [partialDeriv2_smoothMaxPow hp hp2 m i j x]
  have hterm1 : |m * (m - (p : ℝ)) * smoothMaxBase p x ^ (m / (p : ℝ) - 2) *
      x i ^ (p - 1) * x j ^ (p - 1)| ≤ |m * (m - (p : ℝ))| * B2 * (1 + ‖x‖ ^ (2 * p - 2)) := by
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (smoothMaxBase_pos hp x).le _), mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA_pow2 (abs_nonneg _)) hprod_le
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) hB2_nn)
  have hterm2 : |if i = j then m * ((p : ℝ) - 1) * smoothMaxBase p x ^ (m / (p : ℝ) - 1) *
      x i ^ (p - 2) else 0| ≤ m * ((p : ℝ) - 1) * B1 * (1 + ‖x‖ ^ (2 * p - 2)) := by
    split_ifs with hij
    · rw [abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (by linarith) hp1_nn),
        abs_of_nonneg (Real.rpow_nonneg (smoothMaxBase_pos hp x).le _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hA_pow1 (mul_nonneg (by linarith) hp1_nn))
        hdiag_le (abs_nonneg _) (mul_nonneg (mul_nonneg (by linarith) hp1_nn) hB1_nn)
    · simp only [abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hp1_nn) hB1_nn) (by positivity)
  calc
    |m * (m - (p : ℝ)) * smoothMaxBase p x ^ (m / (p : ℝ) - 2) * x i ^ (p - 1) * x j ^ (p - 1) +
        if i = j then m * ((p : ℝ) - 1) * smoothMaxBase p x ^ (m / (p : ℝ) - 1) * x i ^ (p - 2)
        else 0|
        ≤ |m * (m - (p : ℝ)) * smoothMaxBase p x ^ (m / (p : ℝ) - 2) *
            x i ^ (p - 1) * x j ^ (p - 1)| +
          |if i = j then m * ((p : ℝ) - 1) * smoothMaxBase p x ^ (m / (p : ℝ) - 1) *
            x i ^ (p - 2) else 0| := abs_add_le _ _
    _ ≤ |m * (m - (p : ℝ))| * B2 * (1 + ‖x‖ ^ (2 * p - 2)) +
          m * ((p : ℝ) - 1) * B1 * (1 + ‖x‖ ^ (2 * p - 2)) := add_le_add hterm1 hterm2
    _ = C * (1 + ‖x‖ ^ (2 * p - 2)) := by dsimp only [C]; ring

/-! ### 3. Algebraic Decomposition of `Z_{p,u}` and Non-Degenerate Proof of Theorem 1 -/

/-- Part III algebraic factorization (Subsection 2.1, display before `\eqref{decomp}`):
`-Δ_ii a^{p-2} b^p - Δ_jj b^{p-2} a^p + (Δ_ii + Δ_jj) a^{p-1} b^{p-1} =`
`a^{p-2} b^{p-2} (a - b) (Δ_ii b - Δ_jj a)` for `p ≥ 2`. -/
private lemma partIII_pair_factorization {p : ℕ} (hp2 : 2 ≤ p) (dii djj a b : ℝ) :
    -dii * a ^ (p - 2) * b ^ p - djj * b ^ (p - 2) * a ^ p +
      (dii + djj) * a ^ (p - 1) * b ^ (p - 1) =
    a ^ (p - 2) * b ^ (p - 2) * (a - b) * (dii * b - djj * a) := by
  have ha0 : a ^ p = a ^ (p - 2) * a ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hp2]
  have hb0 : b ^ p = b ^ (p - 2) * b ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hp2]
  have ha1 : a ^ (p - 1) = a ^ (p - 2) * a := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  have hb1 : b ^ (p - 1) = b ^ (p - 2) * b := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  rw [ha0, hb0, ha1, hb1]
  ring

/-- Pointwise upper bound on the interpolation integrand `Z_{p,u}(x)` (`\eqref{decomp}`). -/
private lemma interpolation_integrand_decomp_bound {k p : ℕ} (hp : Even p) (hp2 : 2 ≤ p)
    {m : ℝ} (hm : 1 ≤ m) (hm_le : m ≤ (p : ℝ))
    {Δ : Fin k → Fin k → ℝ} (hΔ_symm : ∀ i j, Δ i j = Δ j i)
    (hΔ_cond : ∀ i j, 2 * |Δ i j| ≤ Δ i i + Δ j j)
    (x : EuclideanSpace ℝ (Fin k))
    (hstrict : ∀ i j : Fin k, i ≠ j →
      0 < min |x i| |x j| ∧ min |x i| |x j| < max |x i| |x j|) :
    let M : ℝ := ∑ i : Fin k, ∑ j : Fin k, |Δ i j|
    ∑ i : Fin k, ∑ j : Fin k, (-Δ i j) * partialDeriv2 (smoothMaxPow m p) i j x ≤
      M * m * (m - 1) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (max |x i| |x j|) ^ (m - 2) * (min |x i| |x j| / max |x i| |x j|) ^ (p - 1) +
      m * M * ((p : ℝ) - 1) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (max |x i| |x j|) ^ (m - 2) * (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
            (1 - min |x i| |x j| / max |x i| |x j|) := by
  intro M
  have hp_pos : 0 < p := by omega
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hp1_nn : 0 ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
    linarith
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hA_pos : 0 < smoothMaxBase p x := smoothMaxBase_pos hp x
  have hmp2_neg : m / (p : ℝ) - 2 < 0 := by
    rw [sub_lt_zero, div_lt_iff₀ hp_real]
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
    linarith
  have hΔ_ii : ∀ i, 0 ≤ Δ i i := fun i ↦ by
    have h := hΔ_cond i i
    have habs : 0 ≤ |Δ i i| := abs_nonneg _
    linarith
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hΔ_le_M (i j : Fin k) : |Δ i j| ≤ M := by
    calc
      |Δ i j| ≤ ∑ r : Fin k, |Δ i r| :=
        Finset.single_le_sum (s := Finset.univ) (f := fun r : Fin k ↦ |Δ i r|)
          (fun r _ ↦ abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ s : Fin k, ∑ r : Fin k, |Δ s r| :=
        Finset.single_le_sum (s := Finset.univ) (f := fun s : Fin k ↦ ∑ r : Fin k, |Δ s r|)
          (fun s _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _) (Finset.mem_univ i)
  -- Expand the double sum using `partialDeriv2_smoothMaxPow` and `m(m - p) = m(m - 1) - m(p - 1)`.
  set A : ℝ := smoothMaxBase p x
  have hexpand :
      ∑ i : Fin k, ∑ j : Fin k, (-Δ i j) * partialDeriv2 (smoothMaxPow m p) i j x =
        (-m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) +
        (-m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
          ∑ i : Fin k, Δ i i * x i ^ (2 * p - 2)) +
        (-m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) * Real.exp (-((p : ℝ) ^ 2)) *
          ∑ i : Fin k, Δ i i * x i ^ (p - 2)) +
        m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) := by
    simp_rw [partialDeriv2_smoothMaxPow hp hp2 m]
    have hdiag_split :
        ∑ i : Fin k, ∑ j : Fin k,
          (-Δ i j) * (if i = j then m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 1) * x i ^ (p - 2)
            else 0) =
        ∑ i : Fin k, (-Δ i i) * (m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 1) * x i ^ (p - 2)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hA_split : A ^ (m / (p : ℝ) - 1) = A ^ (m / (p : ℝ) - 2) * A := by
      rw [← Real.rpow_add_one hA_pos.ne']
      congr 1; ring
    have hpair_split :
        ∑ i : Fin k, ∑ j : Fin k, Δ i j * x i ^ (p - 1) * x j ^ (p - 1) =
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) +
          ∑ i : Fin k, Δ i i * x i ^ (2 * p - 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_comm]
      congr 1
      rw [show 2 * p - 2 = (p - 1) + (p - 1) by omega, pow_add]
      ring
    have hcross_split :
        ∑ i : Fin k, ∑ j : Fin k,
          (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : -Δ i i * x i ^ (p - 2) * x i ^ p + Δ i i * x i ^ (p - 1) * x i ^ (p - 1) = 0 := by
        have h1 : x i ^ (p - 2) * x i ^ p = x i ^ (p - 1) * x i ^ (p - 1) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
        linear_combination -Δ i i * h1
      rw [h0, zero_add]
    have hsum_A :
        A * ∑ i : Fin k, Δ i i * x i ^ (p - 2) =
        Real.exp (-((p : ℝ) ^ 2)) * ∑ i : Fin k, Δ i i * x i ^ (p - 2) +
          ∑ i : Fin k, ∑ j : Fin k, Δ i i * x i ^ (p - 2) * x j ^ p := by
      dsimp only [A]
      rw [smoothMaxBase_def, add_comm, add_mul, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplit0 :
        ∑ i : Fin k, ∑ j : Fin k,
          (-Δ i j) * (m * (m - (p : ℝ)) * A ^ (m / (p : ℝ) - 2) * x i ^ (p - 1) * x j ^ (p - 1) +
            if i = j then m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 1) * x i ^ (p - 2)
            else 0) =
        (∑ i : Fin k, ∑ j : Fin k,
          (-Δ i j) * (m * (m - (p : ℝ)) * A ^ (m / (p : ℝ) - 2) * x i ^ (p - 1) * x j ^ (p - 1))) +
        ∑ i : Fin k, ∑ j : Fin k,
          (-Δ i j) * (if i = j then m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 1) * x i ^ (p - 2)
            else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit0, hdiag_split]
    have h1 :
        ∑ i : Fin k, ∑ j : Fin k,
          (-Δ i j) * (m * (m - (p : ℝ)) * A ^ (m / (p : ℝ) - 2) * x i ^ (p - 1) * x j ^ (p - 1)) =
        -m * (m - (p : ℝ)) * A ^ (m / (p : ℝ) - 2) *
          ∑ i : Fin k, ∑ j : Fin k, Δ i j * x i ^ (p - 1) * x j ^ (p - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        ∑ i : Fin k, (-Δ i i) * (m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 1) * x i ^ (p - 2)) =
        -m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) * (A * ∑ i : Fin k, Δ i i * x i ^ (p - 2)) := by
      rw [hA_split, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hcross_expand :
        ∑ i : Fin k, ∑ j : Fin k,
          (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) =
        (∑ i : Fin k, ∑ j : Fin k, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) -
          ∑ i : Fin k, ∑ j : Fin k, Δ i i * x i ^ (p - 2) * x j ^ p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hsum_A, ← hcross_split, hcross_expand, hpair_split]
    ring
  -- Part II: negative diagonal terms `Z_{p,u,2} ≤ 0` and `Z_{p,u,3,-} ≤ 0`.
  have hpart2_le :
      -m * (m - 1) * A ^ (m / (p : ℝ) - 2) * ∑ i : Fin k, Δ i i * x i ^ (2 * p - 2) ≤ 0 := by
    have hev : Even (2 * p - 2) := by
      rcases hp with ⟨r, rfl⟩
      exact ⟨2 * r - 1, by omega⟩
    have hsum_nn : 0 ≤ ∑ i : Fin k, Δ i i * x i ^ (2 * p - 2) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΔ_ii i) (hev.pow_nonneg (x i))
    have hfac_nn : 0 ≤ m * (m - 1) * A ^ (m / (p : ℝ) - 2) :=
      mul_nonneg (mul_nonneg (by linarith) hm1_nn) (Real.rpow_nonneg hA_pos.le _)
    nlinarith
  have hpart3m_le :
      -m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) * Real.exp (-((p : ℝ) ^ 2)) *
        ∑ i : Fin k, Δ i i * x i ^ (p - 2) ≤ 0 := by
    have hp2_even : Even (p - 2) := by
      rcases hp with ⟨r, rfl⟩
      exact ⟨r - 1, by omega⟩
    have hsum_nn : 0 ≤ ∑ i : Fin k, Δ i i * x i ^ (p - 2) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΔ_ii i) (hp2_even.pow_nonneg (x i))
    have hfac_nn : 0 ≤ m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) * Real.exp (-((p : ℝ) ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hp1_nn) (Real.rpow_nonneg hA_pos.le _))
        (Real.exp_pos _).le
    nlinarith
  -- Key lower bound `A ≥ (max |x_i| |x_j|)^p`, so `A^{m/p - 2} ≤ (max |x_i| |x_j|)^{m - 2p}`.
  have hA_pow_pair (i j : Fin k) (hij : i ≠ j) :
      A ^ (m / (p : ℝ) - 2) ≤ (max |x i| |x j|) ^ (m - 2 * (p : ℝ)) := by
    obtain ⟨hmin_pos, hmin_lt⟩ := hstrict i j hij
    have hmax_pos : 0 < max |x i| |x j| := lt_trans hmin_pos hmin_lt
    have hbase_ge : (max |x i| |x j|) ^ p ≤ A := by
      dsimp only [A]
      rw [smoothMaxBase_def]
      have hterm_ge : (max |x i| |x j|) ^ p ≤ ∑ r : Fin k, x r ^ p := by
        rcases le_total |x i| |x j| with hle | hle
        · rw [max_eq_right hle, hp.pow_abs (x j)]
          exact Finset.single_le_sum (fun r _ ↦ hp.pow_nonneg (x r)) (Finset.mem_univ j)
        · rw [max_eq_left hle, hp.pow_abs (x i)]
          exact Finset.single_le_sum (fun r _ ↦ hp.pow_nonneg (x r)) (Finset.mem_univ i)
      linarith [Real.exp_pos (-((p : ℝ) ^ 2))]
    calc
      A ^ (m / (p : ℝ) - 2) ≤ ((max |x i| |x j|) ^ p) ^ (m / (p : ℝ) - 2) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hmax_pos p) hbase_ge hmp2_neg.le
      _ = ((max |x i| |x j|) ^ (p : ℝ)) ^ (m / (p : ℝ) - 2) := by rw [Real.rpow_natCast]
      _ = (max |x i| |x j|) ^ ((p : ℝ) * (m / (p : ℝ) - 2)) :=
        (Real.rpow_mul hmax_pos.le _ _).symm
      _ = (max |x i| |x j|) ^ (m - 2 * (p : ℝ)) := by
        congr 1; field_simp [hp_real.ne']
  -- Part I bound for `i ≠ j`.
  have hpart1_le :
      -m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1) ≤
      M * m * (m - 1) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (max |x i| |x j|) ^ (m - 2) * (min |x i| |x j| / max |x i| |x j|) ^ (p - 1) := by
    have hpref :
        -m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1) ≤
        m * (m - 1) *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            A ^ (m / (p : ℝ) - 2) * |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| := by
      have h1 :
          -m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1) ≤
          m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| := by
        have hfac_nn : 0 ≤ m * (m - 1) * A ^ (m / (p : ℝ) - 2) :=
          mul_nonneg (mul_nonneg (by linarith) hm1_nn) (Real.rpow_nonneg hA_pos.le _)
        have habs_sum :
            -(∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) ≤
              ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| := by
          calc
            -(∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1))
                ≤ |∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| :=
              neg_le_abs _
            _ ≤ ∑ i : Fin k, |∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        calc
          -m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
              ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)
              = (m * (m - 1) * A ^ (m / (p : ℝ) - 2)) *
                  (-(∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
                    Δ i j * x i ^ (p - 1) * x j ^ (p - 1))) := by ring
          _ ≤ (m * (m - 1) * A ^ (m / (p : ℝ) - 2)) *
                ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
                  |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| :=
            mul_le_mul_of_nonneg_left habs_sum hfac_nn
      calc
        -m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Δ i j * x i ^ (p - 1) * x j ^ (p - 1)
            ≤ m * (m - 1) * A ^ (m / (p : ℝ) - 2) *
                ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
                  |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| := h1
        _ = m * (m - 1) *
              ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
                A ^ (m / (p : ℝ) - 2) * |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| := by
          rw [mul_assoc (m * (m - 1)), Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    have hm_nn : (0 : ℝ) ≤ m := by linarith
    refine hpref.trans ?_
    rw [show M * m * (m - 1) = m * (m - 1) * M by ring, mul_assoc (m * (m - 1))]
    conv_rhs => rw [Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hm_nn hm1_nn)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨hmin_pos, hmin_lt⟩ := hstrict i j hij
    have hmax_pos : 0 < max |x i| |x j| := lt_trans hmin_pos hmin_lt
    have habs_prod : |x i ^ (p - 1) * x j ^ (p - 1)| =
        (max |x i| |x j|) ^ (p - 1) * (min |x i| |x j|) ^ (p - 1) := by
      rw [abs_mul, abs_pow, abs_pow]
      rcases le_total |x i| |x j| with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; ring
      · rw [max_eq_left hle, min_eq_right hle]
    have hterm :
        A ^ (m / (p : ℝ) - 2) * |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| ≤
        M * ((max |x i| |x j|) ^ (m - 2) *
          (min |x i| |x j| / max |x i| |x j|) ^ (p - 1)) := by
      rw [mul_assoc (Δ i j), abs_mul, habs_prod]
      calc
        A ^ (m / (p : ℝ) - 2) *
            (|Δ i j| * ((max |x i| |x j|) ^ (p - 1) * (min |x i| |x j|) ^ (p - 1))) ≤
          (max |x i| |x j|) ^ (m - 2 * (p : ℝ)) *
            (M * ((max |x i| |x j|) ^ (p - 1) * (min |x i| |x j|) ^ (p - 1))) :=
          mul_le_mul (hA_pow_pair i j hij)
            (mul_le_mul_of_nonneg_right (hΔ_le_M i j) (by positivity))
            (by positivity) (Real.rpow_nonneg hmax_pos.le _)
        _ = M * ((max |x i| |x j|) ^ (m - 2 * (p : ℝ)) *
              ((max |x i| |x j|) ^ (p - 1) * (min |x i| |x j|) ^ (p - 1))) := by ring
        _ = M * ((max |x i| |x j|) ^ (m - 2) *
              (min |x i| |x j| / max |x i| |x j|) ^ (p - 1)) := by
          congr 1
          rw [div_pow, ← Real.rpow_natCast (max |x i| |x j|) (p - 1),
            Nat.cast_sub (by omega), Nat.cast_one]
          have hpow1 : (max |x i| |x j|) ^ (m - 2 * (p : ℝ)) *
              ((max |x i| |x j|) ^ ((p : ℝ) - 1) * (min |x i| |x j|) ^ (p - 1)) =
              (max |x i| |x j|) ^ ((m - 2 * (p : ℝ)) + ((p : ℝ) - 1)) *
                (min |x i| |x j|) ^ (p - 1) := by
            rw [← mul_assoc, ← Real.rpow_add hmax_pos]
          have hpow2 : (max |x i| |x j|) ^ (m - 2) *
              ((min |x i| |x j|) ^ (p - 1) / (max |x i| |x j|) ^ ((p : ℝ) - 1)) =
              (max |x i| |x j|) ^ ((m - 2) - ((p : ℝ) - 1)) * (min |x i| |x j|) ^ (p - 1) := by
            rw [← mul_div_assoc, mul_div_right_comm, ← Real.rpow_sub hmax_pos]
          rw [hpow1, hpow2]
          congr 2; ring
    exact hterm
  -- Part III bound: symmetrize `(i, j)` with `(j, i)` over `i ≠ j`!
  have hpart3_le :
      m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) ≤
      m * M * ((p : ℝ) - 1) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (max |x i| |x j|) ^ (m - 2) * (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
            (1 - min |x i| |x j| / max |x i| |x j|) := by
    have hp2_even : Even (p - 2) := by
      rcases hp with ⟨r, rfl⟩
      exact ⟨r - 1, by omega⟩
    have hsymm_sum :
        2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (-Δ i i * |x i| ^ (p - 2) * |x j| ^ p - Δ j j * |x j| ^ (p - 2) * |x i| ^ p +
            2 * (Δ i j * x i ^ (p - 1) * x j ^ (p - 1))) := by
      have hswap :
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) =
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            (-Δ j j * x j ^ (p - 2) * x i ^ p + Δ j i * x j ^ (p - 1) * x i ^ (p - 1)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij' (fun s ↦ ⟨s.2, s.1⟩) (fun s ↦ ⟨s.2, s.1⟩)
          (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
            at hs ⊢
          exact hs.symm
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
            at hs ⊢
          exact hs.symm
      calc
        2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1))
            = (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
                (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1))) +
              (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
                (-Δ j j * x j ^ (p - 2) * x i ^ p + Δ j i * x j ^ (p - 1) * x i ^ (p - 1))) := by
          conv_lhs => rw [two_mul]; arg 2; rw [hswap]
        _ = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              (-Δ i i * |x i| ^ (p - 2) * |x j| ^ p - Δ j j * |x j| ^ (p - 2) * |x i| ^ p +
                2 * (Δ i j * x i ^ (p - 1) * x j ^ (p - 1))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hp2_even.pow_abs (x i), hp2_even.pow_abs (x j), hp.pow_abs (x i), hp.pow_abs (x j),
            hΔ_symm j i]
          ring
    have hpair_bound (i j : Fin k) (hij : i ≠ j) :
        -Δ i i * |x i| ^ (p - 2) * |x j| ^ p - Δ j j * |x j| ^ (p - 2) * |x i| ^ p +
          2 * (Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) ≤
        2 * M * (max |x i| |x j|) ^ (2 * p - 2) *
          (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
            (1 - min |x i| |x j| / max |x i| |x j|) := by
      obtain ⟨hmin_pos, hmin_lt⟩ := hstrict i j hij
      have hmax_pos : 0 < max |x i| |x j| := lt_trans hmin_pos hmin_lt
      have hcross_le : 2 * (Δ i j * x i ^ (p - 1) * x j ^ (p - 1)) ≤
          (Δ i i + Δ j j) * |x i| ^ (p - 1) * |x j| ^ (p - 1) := by
        have h1 : Δ i j * x i ^ (p - 1) * x j ^ (p - 1) ≤
            |Δ i j| * |x i| ^ (p - 1) * |x j| ^ (p - 1) := by
          calc
            Δ i j * x i ^ (p - 1) * x j ^ (p - 1) ≤ |Δ i j * x i ^ (p - 1) * x j ^ (p - 1)| :=
              le_abs_self _
            _ = |Δ i j| * |x i| ^ (p - 1) * |x j| ^ (p - 1) := by
              rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have h2 := mul_le_mul_of_nonneg_right (hΔ_cond i j)
          (mul_nonneg (pow_nonneg (abs_nonneg (x i)) (p - 1))
            (pow_nonneg (abs_nonneg (x j)) (p - 1)))
        linarith
      have hfac := partIII_pair_factorization hp2 (Δ i i) (Δ j j) |x i| |x j|
      have hlin_bound :
          |(|x i| - |x j|)| * |(Δ i i * |x j| - Δ j j * |x i|)| ≤
          (max |x i| |x j| - min |x i| |x j|) * (2 * M * max |x i| |x j|) := by
        have hdiff : |(|x i| - |x j|)| = max |x i| |x j| - min |x i| |x j| := by
          rcases le_total |x i| |x j| with hle | hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle, min_eq_left hle]; ring
          · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle, min_eq_right hle]
        have hlin : |(Δ i i * |x j| - Δ j j * |x i|)| ≤ 2 * M * max |x i| |x j| := by
          have hd1 : Δ i i ≤ M := (le_abs_self _).trans (hΔ_le_M i i)
          have hd2 : Δ j j ≤ M := (le_abs_self _).trans (hΔ_le_M j j)
          calc
            |(Δ i i * |x j| - Δ j j * |x i|)|
                ≤ |(Δ i i * |x j|)| + |(Δ j j * |x i|)| := abs_sub _ _
            _ = Δ i i * |x j| + Δ j j * |x i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hΔ_ii i), abs_of_nonneg (hΔ_ii j),
                abs_abs, abs_abs]
            _ ≤ M * max |x i| |x j| + M * max |x i| |x j| :=
              add_le_add (mul_le_mul hd1 (le_max_right _ _) (abs_nonneg _) hM_nn)
                (mul_le_mul hd2 (le_max_left _ _) (abs_nonneg _) hM_nn)
            _ = 2 * M * max |x i| |x j| := by ring
        rw [hdiff]
        exact mul_le_mul_of_nonneg_left hlin (sub_nonneg.mpr hmin_lt.le)
      have hprod_mm : |x i| ^ (p - 2) * |x j| ^ (p - 2) =
          (max |x i| |x j|) ^ (p - 2) * (min |x i| |x j|) ^ (p - 2) := by
        rcases le_total |x i| |x j| with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; ring
        · rw [max_eq_left hle, min_eq_right hle]
      calc
        -Δ i i * |x i| ^ (p - 2) * |x j| ^ p - Δ j j * |x j| ^ (p - 2) * |x i| ^ p +
            2 * (Δ i j * x i ^ (p - 1) * x j ^ (p - 1))
            ≤ -Δ i i * |x i| ^ (p - 2) * |x j| ^ p - Δ j j * |x j| ^ (p - 2) * |x i| ^ p +
                (Δ i i + Δ j j) * |x i| ^ (p - 1) * |x j| ^ (p - 1) := by linarith
        _ = |x i| ^ (p - 2) * |x j| ^ (p - 2) * (|x i| - |x j|) *
              (Δ i i * |x j| - Δ j j * |x i|) := hfac
        _ ≤ |(|x i| ^ (p - 2) * |x j| ^ (p - 2) * (|x i| - |x j|) *
              (Δ i i * |x j| - Δ j j * |x i|))| := le_abs_self _
        _ = (|x i| ^ (p - 2) * |x j| ^ (p - 2)) *
              (|(|x i| - |x j|)| * |(Δ i i * |x j| - Δ j j * |x i|)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
        _ ≤ ((max |x i| |x j|) ^ (p - 2) * (min |x i| |x j|) ^ (p - 2)) *
              ((max |x i| |x j| - min |x i| |x j|) * (2 * M * max |x i| |x j|)) := by
          rw [hprod_mm]
          exact mul_le_mul_of_nonneg_left hlin_bound (by positivity)
        _ = 2 * M * (max |x i| |x j|) ^ (2 * p - 2) *
              (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                (1 - min |x i| |x j| / max |x i| |x j|) := by
          set a := max |x i| |x j|
          set b := min |x i| |x j|
          rw [div_pow, one_sub_div hmax_pos.ne']
          have ha_pow : a ^ (2 * p - 2) = a ^ (p - 2) * a ^ (p - 2) * a * a := by
            have heq : 2 * p - 2 = (p - 2) + (p - 2) + 1 + 1 := by omega
            rw [heq, pow_add, pow_add, pow_add, pow_one]
          rw [ha_pow]
          field_simp [hmax_pos.ne']
    have hfac_nn : 0 ≤ m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) :=
      mul_nonneg (mul_nonneg (by linarith) hp1_nn) (Real.rpow_nonneg hA_pos.le _)
    calc
      m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2) *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1))
          = (1 / 2) * (m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2)) *
              (2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
                (-Δ i i * x i ^ (p - 2) * x j ^ p + Δ i j * x i ^ (p - 1) * x j ^ (p - 1))) := by
        ring
      _ ≤ (1 / 2) * (m * ((p : ℝ) - 1) * A ^ (m / (p : ℝ) - 2)) *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              (2 * M * (max |x i| |x j|) ^ (2 * p - 2) *
                (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                  (1 - min |x i| |x j| / max |x i| |x j|)) := by
        rw [hsymm_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
        exact hpair_bound i j (Finset.ne_of_mem_erase hj).symm
      _ = m * M * ((p : ℝ) - 1) *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              A ^ (m / (p : ℝ) - 2) * (max |x i| |x j|) ^ (2 * p - 2) *
                (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                  (1 - min |x i| |x j| / max |x i| |x j|) := by
        dsimp only [M]
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ m * M * ((p : ℝ) - 1) *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              (max |x i| |x j|) ^ (m - 2) *
                (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                  (1 - min |x i| |x j| / max |x i| |x j|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        obtain ⟨hmin_pos, hmin_lt⟩ := hstrict i j hij
        have hmax_pos : 0 < max |x i| |x j| := lt_trans hmin_pos hmin_lt
        have hratio_le : min |x i| |x j| / max |x i| |x j| ≤ 1 :=
          (div_le_one hmax_pos).mpr hmin_lt.le
        have hratio_nn : 0 ≤ min |x i| |x j| / max |x i| |x j| :=
          div_nonneg hmin_pos.le hmax_pos.le
        have htail_nn : 0 ≤ (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
            (1 - min |x i| |x j| / max |x i| |x j|) :=
          mul_nonneg (pow_nonneg hratio_nn _) (sub_nonneg.mpr hratio_le)
        have hhead : A ^ (m / (p : ℝ) - 2) * (max |x i| |x j|) ^ (2 * p - 2) ≤
            (max |x i| |x j|) ^ (m - 2) := by
          calc
            A ^ (m / (p : ℝ) - 2) * (max |x i| |x j|) ^ (2 * p - 2)
                ≤ (max |x i| |x j|) ^ (m - 2 * (p : ℝ)) * (max |x i| |x j|) ^ (2 * p - 2) :=
              mul_le_mul_of_nonneg_right (hA_pow_pair i j hij) (pow_nonneg hmax_pos.le _)
            _ = (max |x i| |x j|) ^ (m - 2 * (p : ℝ)) *
                  (max |x i| |x j|) ^ ((2 * p - 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
            _ = (max |x i| |x j|) ^ ((m - 2 * (p : ℝ)) + ((2 * p - 2 : ℕ) : ℝ)) :=
              (Real.rpow_add hmax_pos _ _).symm
            _ = (max |x i| |x j|) ^ (m - 2) := by
              congr 1
              rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
              ring
        calc
          A ^ (m / (p : ℝ) - 2) * (max |x i| |x j|) ^ (2 * p - 2) *
              (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                (1 - min |x i| |x j| / max |x i| |x j|)
              = (A ^ (m / (p : ℝ) - 2) * (max |x i| |x j|) ^ (2 * p - 2)) *
                  ((min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                    (1 - min |x i| |x j| / max |x i| |x j|)) := by ring
          _ ≤ (max |x i| |x j|) ^ (m - 2) *
                ((min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                  (1 - min |x i| |x j| / max |x i| |x j|)) :=
            mul_le_mul_of_nonneg_right hhead htail_nn
          _ = (max |x i| |x j|) ^ (m - 2) *
                (min |x i| |x j| / max |x i| |x j|) ^ (p - 2) *
                  (1 - min |x i| |x j| / max |x i| |x j|) := by ring
  linarith

/-- **Non-degenerate independent case of Theorem 1.** If `X, Y` are
independent centered Gaussian vectors in `EuclideanSpace ℝ (Fin k)` (`k ≥ 1`) with positive
coordinate variances, strict off-diagonal correlation bounds `|Corr(X_i, X_j)| < 1`,
`|Corr(Y_i, Y_j)| < 1` (`i ≠ j`), and
`2 |Σ^X_{ij} - Σ^Y_{ij}| ≤ Σ^Y_{ii} - Σ^X_{ii} + Σ^Y_{jj} - Σ^X_{jj}`,
then `𝔼[(max_i |X_i|)^m] ≤ 𝔼[(max_i |Y_i|)^m]` for all `m ≥ 1`. -/
theorem moment_sup_abs_le_of_nondeg_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} [NeZero k] {X Y : Ω → EuclideanSpace ℝ (Fin k)}
    {SX SY : Matrix (Fin k) (Fin k) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    (hindep : IndepFun X Y P)
    (hvarX : ∀ i : Fin k, 0 < Var[fun ω ↦ X ω i; P])
    (hvarY : ∀ i : Fin k, 0 < Var[fun ω ↦ Y ω i; P])
    (hcorrX : ∀ i j : Fin k, i ≠ j → |corr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P| < 1)
    (hcorrY : ∀ i j : Fin k, i ≠ j → |corr (fun ω ↦ Y ω i) (fun ω ↦ Y ω j) P| < 1)
    (hcond : ∀ i j : Fin k,
      2 * |SX i j - SY i j| ≤ SY i i - SX i i + SY j j - SX j j)
    {m : ℝ} (hm : 1 ≤ m) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X ω i|) ^ m ∂P ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y ω i|) ^ m ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  have hm_pos : 0 < m := by linarith
  let Δ : Fin k → Fin k → ℝ := fun i j ↦ SY i j - SX i j
  have hΔ_symm : ∀ i j, Δ i j = Δ j i := fun i j ↦ by
    dsimp only [Δ]
    rw [← hSY.isHermitian.apply i j, ← hSX.isHermitian.apply i j]; simp
  have hΔ_cond : ∀ i j, 2 * |Δ i j| ≤ Δ i i + Δ j j := fun i j ↦ by
    dsimp only [Δ]
    rw [abs_sub_comm]
    linarith [hcond i j]
  let M : ℝ := ∑ i : Fin k, ∑ j : Fin k, |Δ i j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  -- Uniform variance and correlation bounds along `Z(u) = gaussianInterp u X Y` on `[0, 1]`.
  let vmin : ℝ := min (Finset.univ.inf' Finset.univ_nonempty fun i ↦ Var[fun ω ↦ X ω i; P])
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ Var[fun ω ↦ Y ω i; P])
  let vmax : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Var[fun ω ↦ X ω i; P])
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Var[fun ω ↦ Y ω i; P])
  have hvmin_pos : 0 < vmin := by
    refine lt_min ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hvarX i)
      ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hvarY i)
  have hvmax_pos : 0 < vmax := lt_of_lt_of_le (hvarX 0)
    ((Finset.le_sup' (fun i ↦ Var[fun ω ↦ X ω i; P]) (Finset.mem_univ 0)).trans (le_max_left _ _))
  let offDiag : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≠ q.2
  let ρmax : ℝ := if hoff : offDiag.Nonempty then
    offDiag.sup' hoff fun q ↦ max |corr (fun ω ↦ X ω q.1) (fun ω ↦ X ω q.2) P|
      |corr (fun ω ↦ Y ω q.1) (fun ω ↦ Y ω q.2) P|
    else 0
  have hρmax_nn : 0 ≤ ρmax := by
    dsimp only [ρmax]
    split_ifs with hoff
    · obtain ⟨q, hq⟩ := hoff
      exact le_trans (abs_nonneg _) ((le_max_left _ _).trans
        (Finset.le_sup' (fun q : Fin k × Fin k ↦
          max |corr (fun ω ↦ X ω q.1) (fun ω ↦ X ω q.2) P|
            |corr (fun ω ↦ Y ω q.1) (fun ω ↦ Y ω q.2) P|) hq))
    · exact le_rfl
  have hρmax_lt : ρmax < 1 := by
    dsimp only [ρmax]
    split_ifs with hoff
    · rw [Finset.sup'_lt_iff]
      intro q hq
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      exact max_lt (hcorrX q.1 q.2 hne) (hcorrY q.1 q.2 hne)
    · exact zero_lt_one
  have h1mρ2_pos : 0 < 1 - ρmax ^ 2 := by nlinarith
  let scaleMax : ℝ := vmax ^ (m / 2) / (vmin * √(1 - ρmax ^ 2))
  have hscaleMax_nn : 0 ≤ scaleMax := by positivity
  let C_pair : ℝ := bivariateMaxMinConst m * scaleMax
  have hC_pair_nn : 0 ≤ C_pair := mul_nonneg (bivariateMaxMinConst_pos hm_pos).le hscaleMax_nn
  have hpair_apply (u : ℝ) (hu : u ∈ Set.Icc 0 1) (i j : Fin k) (hij : i ≠ j)
      {p : ℕ} (hp2 : 2 ≤ p) :
      let Zi : Ω → ℝ := fun ω ↦ gaussianInterp u X Y ω i
      let Zj : Ω → ℝ := fun ω ↦ gaussianInterp u X Y ω j
      (∀ᵐ ω ∂P, 0 < min |Zi ω| |Zj ω| ∧ min |Zi ω| |Zj ω| < max |Zi ω| |Zj ω|) ∧
        Integrable (fun ω ↦ (max |Zi ω| |Zj ω|) ^ (m - 2) *
          (min |Zi ω| |Zj ω| / max |Zi ω| |Zj ω|) ^ (p - 1)) P ∧
        (∫ ω, (max |Zi ω| |Zj ω|) ^ (m - 2) *
            (min |Zi ω| |Zj ω| / max |Zi ω| |Zj ω|) ^ (p - 1) ∂P) ≤
          C_pair / (p : ℝ) ∧
        Integrable (fun ω ↦ (max |Zi ω| |Zj ω|) ^ (m - 2) *
          (min |Zi ω| |Zj ω| / max |Zi ω| |Zj ω|) ^ (p - 2) *
          (1 - min |Zi ω| |Zj ω| / max |Zi ω| |Zj ω|)) P ∧
        (∫ ω, (max |Zi ω| |Zj ω|) ^ (m - 2) *
            (min |Zi ω| |Zj ω| / max |Zi ω| |Zj ω|) ^ (p - 2) *
            (1 - min |Zi ω| |Zj ω| / max |Zi ω| |Zj ω|) ∂P) ≤
          C_pair / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro Zi Zj
    let L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r : Fin 2 ↦
          if r = 0 then EuclideanSpace.proj (𝕜 := ℝ) i else EuclideanSpace.proj (𝕜 := ℝ) j)
    have hL2_0 (v : EuclideanSpace ℝ (Fin k)) : L2 v 0 = v i := by simp [L2]
    have hL2_1 (v : EuclideanSpace ℝ (Fin k)) : L2 v 1 = v j := by simp [L2]
    let X2 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ L2 (X ω)
    let Y2 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ L2 (Y ω)
    have hX2_gauss : HasGaussianLaw X2 P := hX.hasGaussianLaw.map_fun L2
    have hY2_gauss : HasGaussianLaw Y2 P := hY.hasGaussianLaw.map_fun L2
    have hind2 : IndepFun X2 Y2 P := hindep.comp L2.continuous.measurable L2.continuous.measurable
    have hZ_eq : (fun ω ↦ (Zi ω, Zj ω)) =
        fun ω ↦ (gaussianInterp u X2 Y2 ω 0, gaussianInterp u X2 Y2 ω 1) := by
      ext ω <;> simp [Zi, Zj, X2, Y2, hL2_0, hL2_1, gaussianInterp_apply]
    have hZ_gauss : HasGaussianLaw (fun ω ↦ (Zi ω, Zj ω)) P := by
      rw [hZ_eq]
      let L_pair : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)
      have hW_gauss : HasGaussianLaw (gaussianInterp u X2 Y2) P := by
        let L_comb : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
            EuclideanSpace ℝ (Fin 2) :=
          (√u • ContinuousLinearMap.fst ℝ _ _) + (√(1 - u) • ContinuousLinearMap.snd ℝ _ _)
        have hpair2 : HasGaussianLaw (fun ω ↦ (X2 ω, Y2 ω)) P :=
          hind2.hasGaussianLaw hX2_gauss hY2_gauss
        have hfn : gaussianInterp u X2 Y2 = fun ω ↦ L_comb (X2 ω, Y2 ω) := by
          ext ω r; simp [L_comb, gaussianInterp_apply]
        rw [hfn]
        exact hpair2.map_fun L_comb
      exact hW_gauss.map_fun L_pair
    have hmean_coord (Z : Ω → EuclideanSpace ℝ (Fin k))
        {S : Matrix (Fin k) (Fin k) ℝ} (hZ : HasLaw Z (multivariateGaussian 0 S) P)
        (r : Fin k) : ∫ ω, Z ω r ∂P = 0 := by
      have hint_Z : Integrable Z P := by
        have hm1 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
            (multivariateGaussian 0 S) := IsGaussian.integrable_id
        have hm2 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
            (P.map Z) := by rwa [hZ.map_eq]
        exact (integrable_map_measure hm2.aestronglyMeasurable hZ.aemeasurable).mp hm2
      have h0 : ∫ ω, Z ω ∂P = 0 := by
        change ∫ ω, id (Z ω) ∂P = 0
        rw [← integral_map hZ.aemeasurable aestronglyMeasurable_id, hZ.map_eq]
        exact integral_id_multivariateGaussian'
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hint_Z
      rw [h0, map_zero] at h1
      simpa [eq_comm] using h1
    have hZi_mean : ∫ ω, Zi ω ∂P = 0 := by
      have hmemX : Integrable (fun ω ↦ X ω i) P :=
        (memLp_two_coord_of_hasLaw_multivariateGaussian hX i).integrable one_le_two
      have hmemY : Integrable (fun ω ↦ Y ω i) P :=
        (memLp_two_coord_of_hasLaw_multivariateGaussian hY i).integrable one_le_two
      have hfn : Zi = fun ω ↦ √u * X ω i + √(1 - u) * Y ω i := by
        ext ω; simp [Zi, gaussianInterp_apply]
      rw [hfn, integral_add (hmemX.const_mul _) (hmemY.const_mul _),
        integral_const_mul, integral_const_mul, hmean_coord X hX i, hmean_coord Y hY i]
      simp
    have hZj_mean : ∫ ω, Zj ω ∂P = 0 := by
      have hmemX : Integrable (fun ω ↦ X ω j) P :=
        (memLp_two_coord_of_hasLaw_multivariateGaussian hX j).integrable one_le_two
      have hmemY : Integrable (fun ω ↦ Y ω j) P :=
        (memLp_two_coord_of_hasLaw_multivariateGaussian hY j).integrable one_le_two
      have hfn : Zj = fun ω ↦ √u * X ω j + √(1 - u) * Y ω j := by
        ext ω; simp [Zj, gaussianInterp_apply]
      rw [hfn, integral_add (hmemX.const_mul _) (hmemY.const_mul _),
        integral_const_mul, integral_const_mul, hmean_coord X hX j, hmean_coord Y hY j]
      simp
    have hv0 := variance_gaussianInterp_mem_Icc hX2_gauss hY2_gauss hind2 hu 0
    have hv1 := variance_gaussianInterp_mem_Icc hX2_gauss hY2_gauss hind2 hu 1
    have hc01 := abs_corr_gaussianInterp_le_max hX2_gauss hY2_gauss hind2
      (fun r ↦ by fin_cases r <;> simp [X2, hL2_0, hL2_1, hvarX])
      (fun r ↦ by fin_cases r <;> simp [Y2, hL2_0, hL2_1, hvarY]) hu
    simp only [X2, Y2, hL2_0, hL2_1, gaussianInterp_apply] at hv0 hv1 hc01
    have hZi_eq : (fun ω ↦ √u * X ω i + √(1 - u) * Y ω i) = Zi := by
      ext ω; simp [Zi, gaussianInterp_apply]
    have hZj_eq : (fun ω ↦ √u * X ω j + √(1 - u) * Y ω j) = Zj := by
      ext ω; simp [Zj, gaussianInterp_apply]
    rw [hZi_eq] at hv0 hc01
    rw [hZj_eq] at hv1 hc01
    have hZi_pos : 0 < Var[Zi; P] := lt_of_lt_of_le
      (lt_min (lt_min (hvarX i) (hvarX j)) (lt_min (hvarY i) (hvarY j))) hv0.2.1
    have hZj_pos : 0 < Var[Zj; P] := lt_of_lt_of_le
      (lt_min (lt_min (hvarX i) (hvarX j)) (lt_min (hvarY i) (hvarY j))) hv1.2.1
    have hZi_le_vmax : Var[Zi; P] ≤ vmax := by
      refine hv0.2.2.trans (max_le ?_ ?_)
      · exact max_le
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ X ω r; P]) (Finset.mem_univ i)).trans
            (le_max_left _ _))
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ X ω r; P]) (Finset.mem_univ j)).trans
            (le_max_left _ _))
      · exact max_le
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ Y ω r; P]) (Finset.mem_univ i)).trans
            (le_max_right _ _))
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ Y ω r; P]) (Finset.mem_univ j)).trans
            (le_max_right _ _))
    have hZj_le_vmax : Var[Zj; P] ≤ vmax := by
      refine hv1.2.2.trans (max_le ?_ ?_)
      · exact max_le
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ X ω r; P]) (Finset.mem_univ i)).trans
            (le_max_left _ _))
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ X ω r; P]) (Finset.mem_univ j)).trans
            (le_max_left _ _))
      · exact max_le
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ Y ω r; P]) (Finset.mem_univ i)).trans
            (le_max_right _ _))
          ((Finset.le_sup' (fun r ↦ Var[fun ω ↦ Y ω r; P]) (Finset.mem_univ j)).trans
            (le_max_right _ _))
    have hvmin_le_Zi : vmin ≤ Var[Zi; P] := by
      refine le_trans ?_ hv0.2.1
      refine le_min ?_ ?_
      · exact le_min ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
          ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
      · exact le_min ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
          ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
    have hvmin_le_Zj : vmin ≤ Var[Zj; P] := by
      refine le_trans ?_ hv1.2.1
      refine le_min ?_ ?_
      · exact le_min ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
          ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
      · exact le_min ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
          ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
    have hρ_le_max : |corr Zi Zj P| ≤ ρmax := by
      have hmem : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hoff : offDiag.Nonempty := ⟨(i, j), hmem⟩
      refine hc01.trans ?_
      dsimp only [ρmax]
      simp only [hoff, ↓reduceDIte]
      exact Finset.le_sup' (fun q : Fin k × Fin k ↦
        max |corr (fun ω ↦ X ω q.1) (fun ω ↦ X ω q.2) P|
          |corr (fun ω ↦ Y ω q.1) (fun ω ↦ Y ω q.2) P|) hmem
    have hρ_lt_one : |corr Zi Zj P| < 1 := lt_of_le_of_lt hρ_le_max hρmax_lt
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
      linarith
    have hres := bivariate_gaussian_max_min_bounds hZ_gauss hZi_mean hZj_mean hZi_pos hZj_pos
      hρ_lt_one hm_pos hp_gt1
    have hscale_le :
        (max Var[Zi; P] Var[Zj; P]) ^ (m / 2) /
          √(Var[Zi; P] * Var[Zj; P] * (1 - corr Zi Zj P ^ 2)) ≤ scaleMax := by
      dsimp only [scaleMax]
      have hnum : (max Var[Zi; P] Var[Zj; P]) ^ (m / 2) ≤ vmax ^ (m / 2) :=
        Real.rpow_le_rpow (le_trans hZi_pos.le (le_max_left _ _))
          (max_le hZi_le_vmax hZj_le_vmax) (by positivity)
      have h1m_le : 1 - ρmax ^ 2 ≤ 1 - corr Zi Zj P ^ 2 := by
        have hsq : corr Zi Zj P ^ 2 ≤ ρmax ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hρmax_nn]; exact hρ_le_max)
        linarith
      have hden_ge : vmin * √(1 - ρmax ^ 2) ≤
          √(Var[Zi; P] * Var[Zj; P] * (1 - corr Zi Zj P ^ 2)) := by
        calc
          vmin * √(1 - ρmax ^ 2) = √(vmin ^ 2) * √(1 - ρmax ^ 2) := by
            rw [Real.sqrt_sq hvmin_pos.le]
          _ = √(vmin ^ 2 * (1 - ρmax ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ ≤ √(Var[Zi; P] * Var[Zj; P] * (1 - corr Zi Zj P ^ 2)) := by
            refine Real.sqrt_le_sqrt ?_
            have hv_prod : vmin ^ 2 ≤ Var[Zi; P] * Var[Zj; P] := by
              rw [sq]; exact mul_le_mul hvmin_le_Zi hvmin_le_Zj hvmin_pos.le hZi_pos.le
            exact mul_le_mul hv_prod h1m_le h1mρ2_pos.le (mul_nonneg hZi_pos.le hZj_pos.le)
      exact div_le_div₀ (Real.rpow_nonneg hvmax_pos.le _) hnum (by positivity) hden_ge
    have hrpow1 : ∀ r : ℝ, r ^ (p - 1) = r ^ ((p : ℝ) - 1) := fun r ↦ by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have hrpow2 : ∀ r : ℝ, r ^ (p - 2) = r ^ ((p : ℝ) - 2) := fun r ↦ by
      rw [← Real.rpow_natCast, Nat.cast_sub hp2, Nat.cast_ofNat]
    simp_rw [hrpow1, hrpow2]
    refine ⟨hres.1, hres.2.1, hres.2.2.1.trans ?_, hres.2.2.2.1, hres.2.2.2.2.trans ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale_le (bivariateMaxMinConst_pos hm_pos).le)
        (Nat.cast_nonneg p)
    · have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale_le (bivariateMaxMinConst_pos hm_pos).le)
        (mul_nonneg (Nat.cast_nonneg p) hp1_pos.le)
  -- Uniform `O(1 / p)` bound on `𝔼[f_p(X)] - 𝔼[f_p(Y)]` for all even `p ≥ 2` with `m ≤ p`.
  let C_total : ℝ := (1 / 2) * (M * m * (m - 1) + m * M) * (k : ℝ) ^ 2 * C_pair
  have hC_total_nn : 0 ≤ C_total := by
    dsimp only [C_total]
    have : 0 ≤ M * m * (m - 1) + m * M :=
      add_nonneg (mul_nonneg (mul_nonneg hM_nn (by linarith)) (by linarith))
        (mul_nonneg (by linarith) hM_nn)
    positivity
  have hdiff_le (p : ℕ) (hp : Even p) (hp2 : 2 ≤ p) (hm_le : m ≤ (p : ℝ)) :
      (∫ ω, smoothMaxPow m p (X ω) ∂P) - (∫ ω, smoothMaxPow m p (Y ω) ∂P) ≤
        C_total / (p : ℝ) := by
    obtain ⟨C_g, hC_g_nn, q_g, hgrowth⟩ :=
      exists_partialDeriv2_smoothMaxPow_growth (k := k) hp hp2 hm hm_le
    obtain ⟨u, hu_mem, hmeant⟩ := exists_mem_Ioo_integral_sub_eq_gaussianInterp hSX hSY hX hY
      hindep ((contDiff_smoothMaxPow m hp).of_le le_top) ⟨C_g, hC_g_nn, q_g, hgrowth⟩
    have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hu_mem
    have hp_pos : 0 < p := by omega
    have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
      linarith
    have hae_all : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j →
        0 < min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| ∧
          min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| <
            max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ hne ↦ absurd hij hne
      · filter_upwards [(hpair_apply u hu_icc i j hij hp2).1] with ω hω _
        exact hω
    have hint_p2 (i j : Fin k) :
        Integrable (fun ω ↦ (-Δ i j) *
          partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω)) P :=
      (integrable_partialDeriv2_gaussianInterp hX hY
        ((contDiff_smoothMaxPow m hp).of_le le_top)
        ⟨C_g, hC_g_nn, q_g, hgrowth⟩ i j hu_icc).const_mul _
    have hint_t1 (i j : Fin k) (hij : i ≠ j) :
        Integrable (fun ω ↦
          (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
            (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
              max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 1)) P :=
      (hpair_apply u hu_icc i j hij hp2).2.1
    have hint_t2 (i j : Fin k) (hij : i ≠ j) :
        Integrable (fun ω ↦
          (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
            (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
              max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 2) *
            (1 - min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
              max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|)) P :=
      (hpair_apply u hu_icc i j hij hp2).2.2.2.1
    have hsum_eq :
        ∑ i : Fin k, ∑ j : Fin k, (SX i j - SY i j) *
          ∫ ω, partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω) ∂P =
        ∫ ω, ∑ i : Fin k, ∑ j : Fin k, (-Δ i j) *
          partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω) ∂P := by
      have h1 : ∀ i j : Fin k, (SX i j - SY i j) *
          ∫ ω, partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω) ∂P =
          ∫ ω, (-Δ i j) *
            partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω) ∂P := fun i j ↦ by
        rw [← integral_const_mul]
        congr 1; ext ω; dsimp only [Δ]; ring
      simp_rw [h1, ← integral_finsetSum _ fun j _ ↦ hint_p2 _ j]
      rw [← integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hint_p2 i j]
    have hint_rhs1 : Integrable (fun ω ↦ M * m * (m - 1) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
            (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
              max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 1)) P :=
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
        hint_t1 i j (Finset.ne_of_mem_erase hj).symm).const_mul _
    have hint_rhs2 : Integrable (fun ω ↦ m * M * ((p : ℝ) - 1) *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
            (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
              max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 2) *
            (1 - min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
              max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|)) P :=
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
        hint_t2 i j (Finset.ne_of_mem_erase hj).symm).const_mul _
    have hint_lhs : Integrable (fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, (-Δ i j) *
        partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω)) P :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_p2 i j
    have hint_le :
        (∫ ω, ∑ i : Fin k, ∑ j : Fin k, (-Δ i j) *
          partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω) ∂P) ≤
        M * m * (m - 1) * ((k : ℝ) ^ 2 * (C_pair / (p : ℝ))) +
          m * M * ((p : ℝ) - 1) * ((k : ℝ) ^ 2 * (C_pair / ((p : ℝ) * ((p : ℝ) - 1)))) := by
      have hmono := integral_mono_ae hint_lhs (hint_rhs1.add hint_rhs2) (by
        filter_upwards [hae_all] with ω hω
        exact interpolation_integrand_decomp_bound hp hp2 hm hm_le hΔ_symm hΔ_cond
          (gaussianInterp u X Y ω) hω)
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul] at hmono
      have hsum1 :
          (∫ ω, ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
              (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
                max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 1) ∂P) ≤
          (k : ℝ) ^ 2 * (C_pair / (p : ℝ)) := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
          hint_t1 i j (Finset.ne_of_mem_erase hj).symm]
        simp_rw [integral_finsetSum _ fun j hj ↦ hint_t1 _ j (Finset.ne_of_mem_erase hj).symm]
        calc
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              ∫ ω, (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
                (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
                  max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 1) ∂P
              ≤ ∑ i : Fin k, ∑ _j ∈ Finset.univ.erase i, (C_pair / (p : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
              (hpair_apply u hu_icc i j (Finset.ne_of_mem_erase hj).symm hp2).2.2.1
          _ ≤ ∑ _i : Fin k, (k : ℝ) * (C_pair / (p : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hC_pair_nn hp_real.le)
            exact_mod_cast (Finset.card_erase_le.trans_eq (Finset.card_fin k))
          _ = (k : ℝ) ^ 2 * (C_pair / (p : ℝ)) := by simp [sq, mul_assoc]
      have hsum2 :
          (∫ ω, ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
              (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
                max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 2) *
              (1 - min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
                max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ∂P) ≤
          (k : ℝ) ^ 2 * (C_pair / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
          hint_t2 i j (Finset.ne_of_mem_erase hj).symm]
        simp_rw [integral_finsetSum _ fun j hj ↦ hint_t2 _ j (Finset.ne_of_mem_erase hj).symm]
        calc
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              ∫ ω, (max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (m - 2) *
                (min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
                  max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ^ (p - 2) *
                (1 - min |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j| /
                  max |gaussianInterp u X Y ω i| |gaussianInterp u X Y ω j|) ∂P
              ≤ ∑ i : Fin k, ∑ _j ∈ Finset.univ.erase i, (C_pair / ((p : ℝ) * ((p : ℝ) - 1))) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
              (hpair_apply u hu_icc i j (Finset.ne_of_mem_erase hj).symm hp2).2.2.2.2
          _ ≤ ∑ _i : Fin k, (k : ℝ) * (C_pair / ((p : ℝ) * ((p : ℝ) - 1))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_
              (div_nonneg hC_pair_nn (mul_nonneg hp_real.le hp1_pos.le))
            exact_mod_cast (Finset.card_erase_le.trans_eq (Finset.card_fin k))
          _ = (k : ℝ) ^ 2 * (C_pair / ((p : ℝ) * ((p : ℝ) - 1))) := by simp [sq, mul_assoc]
      refine hmono.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left hsum1
          (mul_nonneg (mul_nonneg hM_nn hm_pos.le) (by linarith))
      · exact mul_le_mul_of_nonneg_left hsum2
          (mul_nonneg (mul_nonneg hm_pos.le hM_nn) hp1_pos.le)
    rw [hmeant, hsum_eq]
    calc
      (1 / 2) * ∫ ω, ∑ i : Fin k, ∑ j : Fin k, (-Δ i j) *
          partialDeriv2 (smoothMaxPow m p) i j (gaussianInterp u X Y ω) ∂P
          ≤ (1 / 2) * (M * m * (m - 1) * ((k : ℝ) ^ 2 * (C_pair / (p : ℝ))) +
              m * M * ((p : ℝ) - 1) * ((k : ℝ) ^ 2 * (C_pair / ((p : ℝ) * ((p : ℝ) - 1))))) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num)
      _ = C_total / (p : ℝ) := by
        dsimp only [C_total]
        field_simp [hp_real.ne', hp1_pos.ne']
  -- Dominated convergence along `p_n = 2 * (n + 1)` as `n → ∞` (`\eqref{pin}`).
  have hint_sup_rpow (Z : Ω → EuclideanSpace ℝ (Fin k))
      {S : Matrix (Fin k) (Fin k) ℝ} (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
      Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i|) ^ m) P := by
    let q : ℕ := Nat.ceil m
    have hq_ge : m ≤ (q : ℝ) := Nat.le_ceil m
    have hmem_Z : MemLp Z (q : ENNReal) P := by
      have hm_id : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (q : ENNReal)
          (multivariateGaussian 0 S) :=
        IsGaussian.memLp_id (multivariateGaussian 0 S) (q : ENNReal) (ENNReal.natCast_ne_top q)
      have hm_map : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (q : ENNReal)
          (P.map Z) := by rwa [hZ.map_eq]
      exact (memLp_map_measure_iff hm_map.aestronglyMeasurable hZ.aemeasurable).mp hm_map
    have hint_norm : Integrable (fun ω ↦ ‖Z ω‖ ^ q) P :=
      hmem_Z.integrable_norm_pow'
    have haes : AEStronglyMeasurable
        (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i|) ^ m) P := by
      have hcont : Continuous
          (fun v : EuclideanSpace ℝ (Fin k) ↦
            (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) ^ m) :=
        (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const fun _ ↦ Or.inr hm_pos.le
      exact hcont.aestronglyMeasurable.comp_aemeasurable hZ.aemeasurable
    refine (integrable_const (1 : ℝ) |>.add hint_norm).mono' haes (ae_of_all _ fun ω ↦ ?_)
    set Mz : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i|
    have hMz_nn : 0 ≤ Mz := le_trans (abs_nonneg (Z ω 0))
      (Finset.le_sup' (fun i ↦ |Z ω i|) (Finset.mem_univ 0))
    have hMz_le_norm : Mz ≤ ‖Z ω‖ :=
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ PiLp.norm_apply_le (Z ω) i
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hMz_nn _)]
    dsimp only [Pi.add_apply]
    rcases le_total Mz 1 with hle1 | hge1
    · have : Mz ^ m ≤ 1 := Real.rpow_le_one hMz_nn hle1 hm_pos.le
      linarith [pow_nonneg (norm_nonneg (Z ω)) q]
    · have h1 : Mz ^ m ≤ Mz ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hq_ge
      rw [Real.rpow_natCast] at h1
      have h2 : Mz ^ q ≤ ‖Z ω‖ ^ q := pow_le_pow_left₀ hMz_nn hMz_le_norm q
      linarith
  have htend_int (Z : Ω → EuclideanSpace ℝ (Fin k))
      {S : Matrix (Fin k) (Fin k) ℝ} (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
      Tendsto (fun n : ℕ ↦ ∫ ω, smoothMaxPow m (2 * (n + 1)) (Z ω) ∂P)
        atTop (𝓝 (∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i|) ^ m ∂P)) := by
    let bound : Ω → ℝ := fun ω ↦ (2 : ℝ) ^ m *
      ((k : ℝ) ^ m * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i|) ^ m + 1)
    have hbound_int : Integrable bound P :=
      ((hint_sup_rpow Z hZ).const_mul ((k : ℝ) ^ m) |>.add (integrable_const 1)).const_mul _
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (((contDiff_smoothMaxPow m (even_two_mul (n + 1))).continuous).aestronglyMeasurable
        |>.comp_aemeasurable hZ.aemeasurable))
      hbound_int (fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun ω ↦ tendsto_smoothMaxPow_even hm_pos (Z ω))
    set p : ℕ := 2 * (n + 1)
    have hp_even : Even p := even_two_mul (n + 1)
    have hp_pos : 0 < p := by positivity
    have hmp_le : m / (p : ℝ) ≤ m :=
      div_le_self hm_pos.le (by exact_mod_cast (show 1 ≤ p by omega))
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (NeZero.pos k)
    have hMz_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i| :=
      le_trans (abs_nonneg (Z ω 0)) (Finset.le_sup' (fun i ↦ |Z ω i|) (Finset.mem_univ 0))
    rw [smoothMaxPow_def,
      Real.norm_of_nonneg (Real.rpow_nonneg (smoothMaxBase_pos hp_even (Z ω)).le _)]
    refine (smoothMaxPow_le_two_rpow_mul hp_even hp_pos hm_pos (Z ω)).trans ?_
    dsimp only [bound]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmp_le)
      (add_le_add
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk_ge1 hmp_le)
          (Real.rpow_nonneg hMz_nn _))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg p) hm_pos.le))))
      (add_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (Real.rpow_nonneg hMz_nn _)) (Real.exp_pos _).le) (Real.rpow_nonneg (by norm_num) _)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (∫ ω, smoothMaxPow m (2 * (n + 1)) (Y ω) ∂P) +
      C_total / ((2 * (n + 1) : ℕ) : ℝ)) atTop
      (𝓝 (∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y ω i|) ^ m ∂P)) := by
    have hzero : Tendsto (fun n : ℕ ↦ C_total / ((2 * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat C_total).comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ by omega) fun b ↦ ⟨b, by omega⟩)
    simpa using (htend_int Y hY).add hzero
  refine le_of_tendsto_of_tendsto (htend_int X hX) hlim_rhs ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil m)] with n hn
  have hceil : m ≤ (n : ℝ) := (Nat.le_ceil m).trans (Nat.cast_le.mpr hn)
  have h1 := hdiff_le (2 * (n + 1)) (even_two_mul (n + 1)) (by omega) (by push_cast; linarith)
  linarith

end Papers.arxiv_2504_12478
