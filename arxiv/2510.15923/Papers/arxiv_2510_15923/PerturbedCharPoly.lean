module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2510_15923.SummandMoments

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Perturbed $k$-bonacci Characteristic Polynomial and Dominant Root Cumulant Expansion

This module constructs the complex-parameter family of perturbed $k$-bonacci characteristic
polynomials `charPolyC k u`, proves existence and local Lipschitz regularity of the perturbed
dominant root `domRootPerturbed k hk u` near `u = 1` via the Banach contraction mapping theorem,
and establishes the order-2 cumulant Taylor expansion of `domRootPerturbed k hk (exp(i θ)) / λ₁`
around `θ = 0` under standard Lean axioms.

## Main declarations

- **Perturbed characteristic polynomial**: `charPolyC`, `eval_charPolyC`, `charPolyC_one`,
  `monic_charPolyC`, `natDegree_charPolyC`, `charPolyC_ne_zero`, `eval_charPolyC_one_domRoot`,
  `norm_pow_sub_one_le`.
- **Perturbed dominant root and cumulant expansion**: `domRootDelta`, `domRootDelta_pos`,
  `domRootDelta_le_one`, `domRootCr`, `domRootPerturbed`, `domRootPerturbed_spec`,
  `domRootPerturbed_one`, `continuousAt_domRootPerturbed_one`, `domRootPerturbed_exp_taylor`.

## Source correspondence

Supports the quasi-powers Gaussian Central Limit Theorem for Theorem 1.23 and Subsection 3.2
of `main.tex` (`arXiv:2510.15923v2`).
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

open Filter Metric Polynomial
open scoped Topology NNReal Complex

/-! ### 2. Perturbed Characteristic Polynomial and Dominant Root Contraction -/

/-- Perturbed `k`-bonacci characteristic polynomial `X^k - ∑_{j=0}^{k-1} u^j X^{k-1-j}` over `ℂ`. -/
def charPolyC (k : ℕ) (u : ℂ) : ℂ[X] :=
  X ^ k - ∑ j ∈ Finset.range k, C (u ^ j) * X ^ (k - 1 - j)

theorem charPolyC_def (k : ℕ) (u : ℂ) :
    charPolyC k u = X ^ k - ∑ j ∈ Finset.range k, C (u ^ j) * X ^ (k - 1 - j) := by
  rw [charPolyC]


/-- Pointwise evaluation formula for `charPolyC k u` at `z : ℂ`. -/
theorem eval_charPolyC (k : ℕ) (u z : ℂ) :
    (charPolyC k u).eval z = z ^ k - ∑ j ∈ Finset.range k, u ^ j * z ^ (k - 1 - j) := by
  rw [charPolyC, eval_sub, eval_X_pow]; congr 1
  exact (map_sum (Polynomial.evalRingHom z) _ _).trans (by simp)

/-- At `u = 1`, `charPolyC k 1` agrees with `kbonacciCharPoly k` mapped to `ℂ[X]`. -/
theorem charPolyC_one (k : ℕ) :
    charPolyC k 1 = (kbonacciCharPoly k).map (algebraMap ℤ ℂ) := by
  rw [charPolyC, kbonacciCharPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum]; congr 1; simp only [one_pow, map_one, one_mul, Polynomial.map_pow,
      Polynomial.map_X]
  exact Finset.sum_nbij' (k - 1 - ·) (k - 1 - ·)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
    (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
    (fun r hr ↦ by have := Finset.mem_range.mp hr; omega) fun _ _ ↦ rfl

private lemma degree_sum_charPolyC_lt (k : ℕ) (u : ℂ) :
    (∑ j ∈ Finset.range k, C (u ^ j) * (X : ℂ[X]) ^ (k - 1 - j)).degree <
      ((X : ℂ[X]) ^ k).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj ↦ ?_)
  have hj_lt := Finset.mem_range.mp hj
  have hlt : k - 1 - j < k := by omega
  exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hlt)

/-- `charPolyC k u` is monic for every `k` and `u`. -/
theorem monic_charPolyC (k : ℕ) (u : ℂ) : (charPolyC k u).Monic :=
  Monic.sub_of_left (monic_X_pow k) (degree_sum_charPolyC_lt k u)

/-- `charPolyC k u` has degree `k` for every `k` and `u`. -/
theorem natDegree_charPolyC (k : ℕ) (u : ℂ) : (charPolyC k u).natDegree = k := by
  rw [charPolyC, natDegree_eq_of_degree_eq
    (degree_sub_eq_left_of_degree_lt (degree_sum_charPolyC_lt k u)), natDegree_X_pow]

/-- `charPolyC k u` is nonzero for every `k` and `u`. -/
theorem charPolyC_ne_zero (k : ℕ) (u : ℂ) : charPolyC k u ≠ 0 :=
  (monic_charPolyC k u).ne_zero

private lemma domRootDerivC_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (derivative (charPolyC k 1)).eval (kbonacciDomRoot k : ℂ) ≠ 0 := by
  rw [charPolyC_one, Polynomial.derivative_map, eval_map, ← aeval_def]
  exact aeval_derivative_kbonacciCharPoly_ne_zero hk (by
    simpa [aeval_kbonacciCharPoly] using congrArg Complex.ofReal (aeval_kbonacciDomRoot hk))

/-- The dominant Pisot root `kbonacciDomRoot k` is a root of `charPolyC k 1` (`2 ≤ k`). -/
theorem eval_charPolyC_one_domRoot {k : ℕ} (hk : 2 ≤ k) :
    (charPolyC k 1).eval (kbonacciDomRoot k : ℂ) = 0 := by
  rw [charPolyC_one, eval_map, ← aeval_def]
  simpa [aeval_kbonacciCharPoly] using congrArg Complex.ofReal (aeval_kbonacciDomRoot hk)

private def polyDiffQuot (m : ℕ) (z w : ℂ) : ℂ := ∑ i ∈ Finset.range m, z ^ i * w ^ (m - 1 - i)

private lemma pow_sub_pow_eq_mul_polyDiffQuot (m : ℕ) (z w : ℂ) :
    z ^ m - w ^ m = (z - w) * polyDiffQuot m z w := by
  induction m with
  | zero => simp [polyDiffQuot]
  | succ m ih =>
    rw [polyDiffQuot, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
      show ∑ i ∈ Finset.range m, z ^ i * w ^ (m - i) = w * polyDiffQuot m z w by
        rw [polyDiffQuot, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := Finset.mem_range.mp hi
        rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ']; ring]
    linear_combination w * ih

private lemma polyDiffQuot_diag (m : ℕ) (z : ℂ) : polyDiffQuot m z z = (m : ℂ) * z ^ (m - 1) := by
  cases m with
  | zero => simp [polyDiffQuot]
  | succ m =>
    rw [polyDiffQuot, Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_range.mp hi
      rw [← pow_add, show i + (m + 1 - 1 - i) = m by omega],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp

private def charPolySlope (k : ℕ) (z w : ℂ) : ℂ :=
  polyDiffQuot k z w - ∑ j ∈ Finset.range k, polyDiffQuot (k - 1 - j) z w

private lemma charPolyC_one_sub_eq_mul_slope (k : ℕ) (z w : ℂ) :
    (charPolyC k 1).eval z - (charPolyC k 1).eval w = (z - w) * charPolySlope k z w := by
  simp only [eval_charPolyC, one_pow, one_mul, charPolySlope]
  rw [mul_sub, Finset.mul_sum, show (z ^ k - ∑ j ∈ Finset.range k, z ^ (k - 1 - j)) -
      (w ^ k - ∑ j ∈ Finset.range k, w ^ (k - 1 - j)) =
      (z ^ k - w ^ k) - ∑ j ∈ Finset.range k, (z ^ (k - 1 - j) - w ^ (k - 1 - j)) by
    rw [Finset.sum_sub_distrib]; ring, pow_sub_pow_eq_mul_polyDiffQuot]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ pow_sub_pow_eq_mul_polyDiffQuot _ z w

private lemma charPolySlope_diag (k : ℕ) (z : ℂ) :
    charPolySlope k z z = (derivative (charPolyC k 1)).eval z := by
  rw [charPolySlope, polyDiffQuot_diag, charPolyC_one, Polynomial.derivative_map,
    kbonacciCharPoly_def, derivative_sub, derivative_X_pow, derivative_sum,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  simp only [map_natCast]; congr 1
  simp only [derivative_X_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, polyDiffQuot_diag]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  exact (Finset.sum_range_reflect (fun x : ℕ ↦ (x : ℂ) * z ^ (x - 1)) k).trans
    (Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.coe_evalRingHom])

private lemma continuous_polyDiffQuot (m : ℕ) :
    Continuous fun p : ℂ × ℂ ↦ polyDiffQuot m p.1 p.2 := by unfold polyDiffQuot; fun_prop

private lemma continuous_charPolySlope (k : ℕ) :
    Continuous fun p : ℂ × ℂ ↦ charPolySlope k p.1 p.2 := by
  refine (continuous_polyDiffQuot k).sub ?_
  induction Finset.range k using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_polyDiffQuot _).add ih

private lemma charPolyC_sub_one_diff (k : ℕ) (u z w : ℂ) :
    ((charPolyC k u).eval z - (charPolyC k u).eval w) -
      ((charPolyC k 1).eval z - (charPolyC k 1).eval w) =
    -(z - w) * ∑ j ∈ Finset.range k, (u ^ j - 1) * polyDiffQuot (k - 1 - j) z w := by
  simp only [eval_charPolyC, one_pow, one_mul]
  have hsum : (∑ j ∈ Finset.range k, z ^ (k - 1 - j)) -
      (∑ j ∈ Finset.range k, w ^ (k - 1 - j)) -
      ((∑ j ∈ Finset.range k, u ^ j * z ^ (k - 1 - j)) -
        (∑ j ∈ Finset.range k, u ^ j * w ^ (k - 1 - j))) =
      ∑ j ∈ Finset.range k, (1 - u ^ j) * (z ^ (k - 1 - j) - w ^ (k - 1 - j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show (z ^ k - ∑ j ∈ Finset.range k, u ^ j * z ^ (k - 1 - j) -
        (w ^ k - ∑ j ∈ Finset.range k, u ^ j * w ^ (k - 1 - j))) -
      (z ^ k - ∑ j ∈ Finset.range k, z ^ (k - 1 - j) -
        (w ^ k - ∑ j ∈ Finset.range k, w ^ (k - 1 - j))) =
      ∑ j ∈ Finset.range k, (1 - u ^ j) * (z ^ (k - 1 - j) - w ^ (k - 1 - j)) by
    linear_combination hsum]
  simp_rw [pow_sub_pow_eq_mul_polyDiffQuot]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def domStepMap (k : ℕ) (u z : ℂ) : ℂ :=
  z - (charPolyC k u).eval z / (derivative (charPolyC k 1)).eval (kbonacciDomRoot k : ℂ)

/-- Geometric bound `‖u^j - 1‖ ≤ 3^j ‖u - 1‖` on the closed unit disk around `1`. -/
theorem norm_pow_sub_one_le {u : ℂ} (hu1 : ‖u - 1‖ ≤ 1) (j : ℕ) :
    ‖u ^ j - 1‖ ≤ (3 : ℝ) ^ j * ‖u - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu_norm : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, (by simp : ‖(1 : ℂ)‖ = 1)]
    rw [show u ^ (j + 1) - 1 = u * (u ^ j - 1) + (u - 1) by ring]
    calc ‖u * (u ^ j - 1) + (u - 1)‖
        ≤ ‖u‖ * ‖u ^ j - 1‖ + ‖u - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * ((3 : ℝ) ^ j * ‖u - 1‖) + 1 * ‖u - 1‖ :=
          add_le_add (mul_le_mul hu_norm ih (norm_nonneg _) zero_le_two) (by linarith)
      _ ≤ (3 : ℝ) ^ (j + 1) * ‖u - 1‖ := by
          have hge : 1 * ‖u - 1‖ ≤ (3 : ℝ) ^ j * ‖u - 1‖ :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (norm_nonneg _)
          rw [pow_succ']; linarith

private lemma exists_domRoot_contraction {k : ℕ} (hk : 2 ≤ k) :
    let lamC : ℂ := (kbonacciDomRoot k : ℂ)
    let d₁ : ℂ := (derivative (charPolyC k 1)).eval lamC
    ∃ ε δ Cr : ℝ, 0 < ε ∧ ε ≤ (kbonacciDomRoot k - 1) / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < Cr ∧
      (∀ u ∈ closedBall (1 : ℂ) δ,
        Set.MapsTo (domStepMap k u) (closedBall lamC ε) (closedBall lamC ε)) ∧
      (∀ u ∈ closedBall (1 : ℂ) δ,
        ∀ hmap : Set.MapsTo (domStepMap k u) (closedBall lamC ε) (closedBall lamC ε),
          ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict (domStepMap k u) _ _)) ∧
      (∀ u ∈ closedBall (1 : ℂ) δ, ‖(charPolyC k u).eval lamC / d₁‖ ≤ (Cr / 2) * ‖u - 1‖) := by
  intro lamC d₁
  have hd₁ : d₁ ≠ 0 := domRootDerivC_ne_zero hk
  have hd₁_pos : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁
  have hlam1 : 1 < kbonacciDomRoot k := one_lt_kbonacciDomRoot hk
  have hcont_slope := (continuous_charPolySlope k).tendsto (lamC, lamC)
  rw [charPolySlope_diag, Metric.tendsto_nhds_nhds] at hcont_slope
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hcont_slope (‖d₁‖ / 4) (by positivity)
  set ε : ℝ := min (ε₁ / 2) ((kbonacciDomRoot k - 1) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hslope_bound : ∀ z ∈ closedBall lamC ε, ∀ w ∈ closedBall lamC ε,
      ‖charPolySlope k z w - d₁‖ ≤ ‖d₁‖ / 4 := fun z hz w hw ↦ by
    have hε_lt : ε < ε₁ := by linarith [min_le_left (ε₁ / 2) ((kbonacciDomRoot k - 1) / 2)]
    have hdist : dist (z, w) (lamC, lamC) < ε₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_closedBall.mp hz).trans_lt hε_lt, (mem_closedBall.mp hw).trans_lt hε_lt⟩
    have h := (hε₁ hdist).le; rwa [dist_eq_norm] at h
  set R_ball : ℝ := max (‖lamC‖ + ε + 1) (k : ℝ)
  set B : ℝ := R_ball ^ k + 1
  have hR_ge1 : 1 ≤ R_ball := le_trans (by linarith [norm_nonneg lamC]) (le_max_left _ _)
  have hnorm_ball : ∀ z ∈ closedBall lamC ε, ‖z‖ ≤ R_ball := fun z hz ↦ by
    have := mem_closedBall.mp hz; rw [dist_eq_norm] at this
    exact le_trans (by linarith [norm_sub_norm_le z lamC]) (le_max_left _ _)
  have hpoly_bound : ∀ j ∈ Finset.range k, ∀ z ∈ closedBall lamC ε, ∀ w ∈ closedBall lamC ε,
      ‖polyDiffQuot (k - 1 - j) z w‖ ≤ B := fun j hj z hz w hw ↦ by
    have := Finset.mem_range.mp hj
    calc ‖polyDiffQuot (k - 1 - j) z w‖
        ≤ ∑ i ∈ Finset.range (k - 1 - j), ‖z‖ ^ i * ‖w‖ ^ (k - 1 - j - 1 - i) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_pow, norm_pow])
      _ ≤ ∑ i ∈ Finset.range (k - 1 - j), R_ball ^ i * R_ball ^ (k - 1 - j - 1 - i) :=
          Finset.sum_le_sum fun _ _ ↦ mul_le_mul
            (pow_le_pow_left₀ (norm_nonneg _) (hnorm_ball z hz) _)
            (pow_le_pow_left₀ (norm_nonneg _) (hnorm_ball w hw) _) (by positivity) (by positivity)
      _ ≤ ∑ _i ∈ Finset.range (k - 1 - j), R_ball ^ (k - 1 - j) :=
          Finset.sum_le_sum fun i hi ↦ by
            have := Finset.mem_range.mp hi; rw [← pow_add]
            exact pow_le_pow_right₀ hR_ge1 (by omega)
      _ ≤ R_ball * R_ball ^ (k - 1 - j) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (le_trans (by exact_mod_cast (by omega : k - 1 - j ≤ k)) (le_max_right _ _))
            (by positivity)
      _ ≤ B := by
          rw [← pow_succ', show k - 1 - j + 1 = k - j by omega]
          exact (pow_le_pow_right₀ hR_ge1 (by omega : k - j ≤ k)).trans (by dsimp [B]; linarith)
  set C_u : ℝ := (k : ℝ) * (3 : ℝ) ^ k * B + 1
  have hC_u_pos : 0 < C_u := by positivity
  set Cr : ℝ := 2 * (C_u / ‖d₁‖) + 1
  have hCr_pos : 0 < Cr := by positivity
  set δ : ℝ := min 1 (min (‖d₁‖ / (4 * C_u)) (ε / Cr))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hu_le1 : ∀ {u : ℂ}, u ∈ closedBall (1 : ℂ) δ → ‖u - 1‖ ≤ 1 := fun hu ↦ by
    have := mem_closedBall.mp hu; rw [dist_eq_norm] at this; exact this.trans hδ_le1
  have hpow3_bound : ∀ {u : ℂ}, u ∈ closedBall (1 : ℂ) δ → ∀ j ∈ Finset.range k,
      ‖u ^ j - 1‖ ≤ (3 : ℝ) ^ k * ‖u - 1‖ := fun hu j hj ↦
    (norm_pow_sub_one_le (hu_le1 hu) j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le) (norm_nonneg _))
  have hdiff_bound : ∀ {u : ℂ}, u ∈ closedBall (1 : ℂ) δ →
      ∀ z ∈ closedBall lamC ε, ∀ w ∈ closedBall lamC ε,
      ‖((charPolyC k u).eval z - (charPolyC k u).eval w) -
        ((charPolyC k 1).eval z - (charPolyC k 1).eval w)‖ ≤ C_u * ‖u - 1‖ * ‖z - w‖ := by
    intro u hu z hz w hw
    rw [charPolyC_sub_one_diff, norm_mul, norm_neg]
    have hsum_le : ‖∑ j ∈ Finset.range k, (u ^ j - 1) * polyDiffQuot (k - 1 - j) z w‖ ≤
        C_u * ‖u - 1‖ :=
      calc ‖∑ j ∈ Finset.range k, (u ^ j - 1) * polyDiffQuot (k - 1 - j) z w‖
          ≤ ∑ j ∈ Finset.range k, ‖u ^ j - 1‖ * ‖polyDiffQuot (k - 1 - j) z w‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)
        _ ≤ ∑ _j ∈ Finset.range k, ((3 : ℝ) ^ k * ‖u - 1‖) * B :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul (hpow3_bound hu j hj)
              (hpoly_bound j hj z hz w hw) (norm_nonneg _) (by positivity)
        _ ≤ C_u * ‖u - 1‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [C_u]; nlinarith [norm_nonneg (u - 1)]
    exact (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)).trans_eq (by ring)
  have heval_lam : ∀ {u : ℂ}, u ∈ closedBall (1 : ℂ) δ →
      ‖(charPolyC k u).eval lamC / d₁‖ ≤ (Cr / 2) * ‖u - 1‖ := fun {u} hu ↦ by
    have h0 : (charPolyC k u).eval lamC =
        ∑ j ∈ Finset.range k, (1 - u ^ j) * lamC ^ (k - 1 - j) := by
      have h1 := eval_charPolyC_one_domRoot hk; simp only [eval_charPolyC, one_pow, one_mul] at h1 ⊢
      have hsum : (∑ j ∈ Finset.range k, lamC ^ (k - 1 - j)) -
          ∑ j ∈ Finset.range k, u ^ j * lamC ^ (k - 1 - j) =
          ∑ j ∈ Finset.range k, (1 - u ^ j) * lamC ^ (k - 1 - j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linear_combination h1 + hsum
    have hnum : ‖(charPolyC k u).eval lamC‖ ≤ C_u * ‖u - 1‖ := by
      rw [h0]
      calc ‖∑ j ∈ Finset.range k, (1 - u ^ j) * lamC ^ (k - 1 - j)‖
          ≤ ∑ j ∈ Finset.range k, ‖u ^ j - 1‖ * ‖lamC‖ ^ (k - 1 - j) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
              rw [norm_mul, norm_sub_rev, norm_pow])
        _ ≤ ∑ _j ∈ Finset.range k, ((3 : ℝ) ^ k * ‖u - 1‖) * B :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul (hpow3_bound hu j hj)
              ((pow_le_pow_left₀ (norm_nonneg _)
                (hnorm_ball lamC (mem_closedBall_self hε_pos.le)) _).trans
                ((pow_le_pow_right₀ hR_ge1 (by omega : k - 1 - j ≤ k)).trans
                  (by dsimp [B]; linarith)))
              (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ ≤ C_u * ‖u - 1‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [C_u]; nlinarith [norm_nonneg (u - 1)]
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hnum hd₁_pos.le).trans
      (by dsimp [Cr]; nlinarith [norm_nonneg (u - 1), div_nonneg (norm_nonneg (u - 1)) hd₁_pos.le,
        show (C_u * ‖u - 1‖) / ‖d₁‖ = (C_u / ‖d₁‖) * ‖u - 1‖ by ring])
  have hlip_ball : ∀ {u : ℂ}, u ∈ closedBall (1 : ℂ) δ →
      ∀ z ∈ closedBall lamC ε, ∀ w ∈ closedBall lamC ε,
      dist (domStepMap k u z) (domStepMap k u w) ≤ (1 / 2 : ℝ≥0) * dist z w := by
    intro u hu z hz w hw
    simp only [domStepMap, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hsplit : (z - (charPolyC k u).eval z / d₁) - (w - (charPolyC k u).eval w / d₁) =
        ((d₁ - charPolySlope k z w) / d₁) * (z - w) -
          (((charPolyC k u).eval z - (charPolyC k u).eval w) -
            ((charPolyC k 1).eval z - (charPolyC k 1).eval w)) / d₁ := by
      have hs := charPolyC_one_sub_eq_mul_slope k z w; field_simp [hd₁]; linear_combination -hs
    have hu_d : C_u * ‖u - 1‖ ≤ ‖d₁‖ / 4 := by
      have hu_le : ‖u - 1‖ ≤ ‖d₁‖ / (4 * C_u) :=
        (by simpa [dist_eq_norm] using mem_closedBall.mp hu :
        ‖u - 1‖ ≤ δ).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_left hu_le hC_u_pos.le).trans_eq (by field_simp [hC_u_pos.ne'])
    change ‖(z - (charPolyC k u).eval z / d₁) - (w - (charPolyC k u).eval w / d₁)‖ ≤
      (1 / 2) * ‖z - w‖
    rw [hsplit]
    calc ‖((d₁ - charPolySlope k z w) / d₁) * (z - w) -
            (((charPolyC k u).eval z - (charPolyC k u).eval w) -
              ((charPolyC k 1).eval z - (charPolyC k 1).eval w)) / d₁‖
        ≤ ‖(d₁ - charPolySlope k z w) / d₁‖ * ‖z - w‖ +
            ‖((charPolyC k u).eval z - (charPolyC k u).eval w) -
              ((charPolyC k 1).eval z - (charPolyC k 1).eval w)‖ / ‖d₁‖ := by
          rw [← norm_mul, ← norm_div]; exact norm_sub_le _ _
      _ ≤ ((‖d₁‖ / 4) / ‖d₁‖) * ‖z - w‖ + (C_u * ‖u - 1‖ * ‖z - w‖) / ‖d₁‖ := by
          rw [norm_div, norm_sub_rev]; gcongr
          · exact hslope_bound z hz w hw
          · exact hdiff_bound hu z hz w hw
      _ ≤ (1 / 4) * ‖z - w‖ + ((‖d₁‖ / 4) * ‖z - w‖) / ‖d₁‖ := by
          rw [show (‖d₁‖ / 4) / ‖d₁‖ = 1 / 4 by field_simp [hd₁_pos.ne']]; gcongr
      _ = (1 / 2) * ‖z - w‖ := by field_simp [hd₁_pos.ne']; ring
  have hmaps : ∀ u ∈ closedBall (1 : ℂ) δ,
      Set.MapsTo (domStepMap k u) (closedBall lamC ε) (closedBall lamC ε) := fun u hu z hz ↦ by
    have hz' : ‖z - lamC‖ ≤ ε := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have hu_eps : (Cr / 2) * ‖u - 1‖ ≤ ε / 2 := by
      have hu_le : ‖u - 1‖ ≤ ε / Cr := (by simpa [dist_eq_norm] using mem_closedBall.mp hu :
        ‖u - 1‖ ≤ δ).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq (by field_simp [hCr_pos.ne'])
    have hlip := hlip_ball hu z hz lamC (mem_closedBall_self hε_pos.le)
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hlip
    rw [mem_closedBall, dist_eq_norm]
    calc ‖domStepMap k u z - lamC‖
        ≤ ‖domStepMap k u z - domStepMap k u lamC‖ + ‖domStepMap k u lamC - lamC‖ := by
          simpa using
            norm_add_le (domStepMap k u z - domStepMap k u lamC) (domStepMap k u lamC - lamC)
      _ ≤ (1 / 2) * ‖z - lamC‖ + ‖(charPolyC k u).eval lamC / d₁‖ := by
          rw [show domStepMap k u lamC - lamC = -(charPolyC k u).eval lamC / d₁ by
            dsimp [domStepMap, d₁]; ring, norm_div, norm_neg, ← norm_div]; linarith
      _ ≤ (1 / 2) * ε + ε / 2 := add_le_add (by linarith) ((heval_lam hu).trans hu_eps)
      _ = ε := by ring
  exact ⟨ε, δ, Cr, hε_pos, min_le_right _ _, hδ_pos, hδ_le1, hCr_pos, hmaps, fun u hu _ ↦
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w ↦ hlip_ball hu z.1 z.2 w.1 w.2⟩,
    fun _ hu ↦ heval_lam hu⟩

/-! ### 3. Perturbed Dominant Root Fixed Point and Order-2 Taylor Expansion -/

private def domRootParams {k : ℕ} (hk : 2 ≤ k) : ℝ × ℝ × ℝ :=
  let h := exists_domRoot_contraction hk
  (Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

private def domRootEps {k : ℕ} (hk : 2 ≤ k) : ℝ := (domRootParams hk).1
/-- Radius `δ > 0` around `u = 1` on which the dominant-root contraction is defined. -/
def domRootDelta {k : ℕ} (hk : 2 ≤ k) : ℝ := (domRootParams hk).2.1
/-- Lipschitz constant `C_r > 0` for `domRootPerturbed k hk` near `u = 1`. -/
def domRootCr {k : ℕ} (hk : 2 ≤ k) : ℝ := (domRootParams hk).2.2

private lemma domRootParams_spec {k : ℕ} (hk : 2 ≤ k) :
    let lamC : ℂ := (kbonacciDomRoot k : ℂ)
    let d₁ : ℂ := (derivative (charPolyC k 1)).eval lamC
    0 < domRootEps hk ∧ domRootEps hk ≤ (kbonacciDomRoot k - 1) / 2 ∧
      0 < domRootDelta hk ∧ domRootDelta hk ≤ 1 ∧ 0 < domRootCr hk ∧
      (∀ u ∈ closedBall (1 : ℂ) (domRootDelta hk),
        Set.MapsTo (domStepMap k u) (closedBall lamC (domRootEps hk))
          (closedBall lamC (domRootEps hk))) ∧
      (∀ u ∈ closedBall (1 : ℂ) (domRootDelta hk),
        ∀ hmap : Set.MapsTo (domStepMap k u) (closedBall lamC (domRootEps hk))
          (closedBall lamC (domRootEps hk)),
          ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict (domStepMap k u) _ _)) ∧
      (∀ u ∈ closedBall (1 : ℂ) (domRootDelta hk),
        ‖(charPolyC k u).eval lamC / d₁‖ ≤ (domRootCr hk / 2) * ‖u - 1‖) :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_domRoot_contraction hk)))

/-- Strict positivity of the contraction radius `domRootDelta hk`. -/
theorem domRootDelta_pos {k : ℕ} (hk : 2 ≤ k) : 0 < domRootDelta hk :=
  (domRootParams_spec hk).2.2.1

/-- Upper bound `domRootDelta hk ≤ 1` on the contraction radius. -/
theorem domRootDelta_le_one {k : ℕ} (hk : 2 ≤ k) : domRootDelta hk ≤ 1 :=
  (domRootParams_spec hk).2.2.2.1

private def domRootBallFP {k : ℕ} (hk : 2 ≤ k) {u : ℂ}
    (hu : u ∈ closedBall (1 : ℂ) (domRootDelta hk)) :
    closedBall ((kbonacciDomRoot k : ℂ)) (domRootEps hk) := by
  have hspec := domRootParams_spec hk
  have : Nonempty (closedBall ((kbonacciDomRoot k : ℂ)) (domRootEps hk)) :=
    (nonempty_closedBall.mpr hspec.1.le).to_subtype
  have : CompleteSpace (closedBall ((kbonacciDomRoot k : ℂ)) (domRootEps hk)) :=
    isClosed_closedBall.completeSpace_coe
  exact (hspec.2.2.2.2.2.2.1 u hu (hspec.2.2.2.2.2.1 u hu)).fixedPoint
    ((hspec.2.2.2.2.2.1 u hu).restrict (domStepMap k u) _ _)

/-- Perturbed dominant root `r(u)` of `charPolyC k u` on `closedBall 1 (domRootDelta hk)`. -/
def domRootPerturbed (k : ℕ) (hk : 2 ≤ k) (u : ℂ) : ℂ := by
  classical
  exact if hu : u ∈ closedBall (1 : ℂ) (domRootDelta hk) then
    (domRootBallFP hk hu).1
  else (kbonacciDomRoot k : ℂ)

/-- Root property, Lipschitz bound, and modulus `> 1` of `domRootPerturbed k hk u`. -/
theorem domRootPerturbed_spec {k : ℕ} (hk : 2 ≤ k) {u : ℂ}
    (hu : u ∈ closedBall (1 : ℂ) (domRootDelta hk)) :
    (charPolyC k u).eval (domRootPerturbed k hk u) = 0 ∧
      ‖domRootPerturbed k hk u - (kbonacciDomRoot k : ℂ)‖ ≤ domRootCr hk * ‖u - 1‖ ∧
      1 < ‖domRootPerturbed k hk u‖ := by
  have hspec := domRootParams_spec hk
  set lamC : ℂ := (kbonacciDomRoot k : ℂ); set d₁ : ℂ := (derivative (charPolyC k 1)).eval lamC
  have : Nonempty (closedBall lamC (domRootEps hk)) :=
    (nonempty_closedBall.mpr hspec.1.le).to_subtype
  have : CompleteSpace (closedBall lamC (domRootEps hk)) := isClosed_closedBall.completeSpace_coe
  set hmap := hspec.2.2.2.2.2.1 u hu; set hcontr := hspec.2.2.2.2.2.2.1 u hu hmap
  set fp := hcontr.fixedPoint (hmap.restrict (domStepMap k u) _ _)
  rw [show domRootPerturbed k hk u = fp.1 by
    dsimp [domRootPerturbed, domRootBallFP]; exact dite_eq_left hu]
  have hfix : domStepMap k u fp.1 = fp.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  refine ⟨(div_eq_zero_iff.mp (by dsimp [domStepMap] at hfix; linear_combination -hfix :
    (charPolyC k u).eval fp.1 / d₁ = 0)).resolve_right (domRootDerivC_ne_zero hk), ?_, ?_⟩
  · have h1 := hcontr.dist_fixedPoint_le ⟨lamC, mem_closedBall_self hspec.1.le⟩
    change dist lamC fp.1 ≤ dist lamC (domStepMap k u lamC) / (1 - (1 / 2 : ℝ≥0)) at h1
    rw [dist_comm, dist_eq_norm, dist_eq_norm,
      show lamC - domStepMap k u lamC = (charPolyC k u).eval lamC / d₁ by
        dsimp [domStepMap, d₁]; ring,
      show (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at h1
    linarith [hspec.2.2.2.2.2.2.2 u hu]
  · have hball : ‖fp.1 - lamC‖ ≤ domRootEps hk := by
      rw [← dist_eq_norm]; exact mem_closedBall.mp fp.2
    have hlam_norm : ‖lamC‖ = kbonacciDomRoot k := by
      dsimp [lamC]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kbonacciDomRoot_pos hk)]
    have h1 : ‖lamC‖ - ‖fp.1‖ ≤ ‖fp.1 - lamC‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le lamC fp.1
    linarith [hspec.2.1, one_lt_kbonacciDomRoot hk]

/-- At `u = 1`, `domRootPerturbed k hk 1` equals `kbonacciDomRoot k`. -/
@[simp] theorem domRootPerturbed_one {k : ℕ} (hk : 2 ≤ k) :
    domRootPerturbed k hk 1 = (kbonacciDomRoot k : ℂ) := by
  obtain ⟨_, hdist, _⟩ :=
    domRootPerturbed_spec hk (mem_closedBall_self (domRootParams_spec hk).2.2.1.le)
  simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] at hdist
  exact sub_eq_zero.mp hdist

/-- Continuity of `domRootPerturbed k hk` at `u = 1`. -/
theorem continuousAt_domRootPerturbed_one {k : ℕ} (hk : 2 ≤ k) :
    ContinuousAt (domRootPerturbed k hk) 1 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  have hspec := domRootParams_spec hk; have hCr : 0 < domRootCr hk := hspec.2.2.2.2.1
  refine ⟨min (domRootDelta hk) (ε / (domRootCr hk + 1)),
    lt_min hspec.2.2.1 (by positivity), fun {u} hu ↦ ?_⟩
  rw [domRootPerturbed_one hk, dist_eq_norm]; rw [dist_eq_norm] at hu
  obtain ⟨_, hdist, _⟩ := domRootPerturbed_spec hk (mem_closedBall.mpr
    (by rw [dist_eq_norm]; exact hu.le.trans (min_le_left _ _)))
  calc ‖domRootPerturbed k hk u - (kbonacciDomRoot k : ℂ)‖ ≤ domRootCr hk * ‖u - 1‖ := hdist
    _ ≤ (domRootCr hk + 1) * ‖u - 1‖ := by nlinarith [norm_nonneg (u - 1)]
    _ < (domRootCr hk + 1) * (ε / (domRootCr hk + 1)) :=
        mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private def binomTwoNat (m : ℕ) : ℕ := m * (m - 1) / 2

private lemma two_mul_binomTwoNat (m : ℕ) : 2 * binomTwoNat m = m * (m - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma binomTwoNat_succ (m : ℕ) : binomTwoNat (m + 1) = m + binomTwoNat m := by
  have h1 := two_mul_binomTwoNat (m + 1); have h2 := two_mul_binomTwoNat m
  cases m with
  | zero => simp [binomTwoNat]
  | succ m =>
    simp only [Nat.add_sub_cancel] at h1 h2
    have h3 : 2 * binomTwoNat (m + 2) = 2 * (m + 1 + binomTwoNat (m + 1)) := by
      calc 2 * binomTwoNat (m + 2) = (m + 2) * (m + 1) := h1
        _ = 2 * (m + 1) + (m + 1) * m := by ring
        _ = 2 * (m + 1 + binomTwoNat (m + 1)) := by linarith
    rw [show m + 1 + 1 = m + 2 by omega] at h3 ⊢; omega

private def remPow (m : ℕ) (x : ℂ) : ℂ :=
  (1 + x) ^ m - (1 + (m : ℂ) * x + (binomTwoNat m : ℂ) * x ^ 2)

private lemma remPow_succ (m : ℕ) (x : ℂ) :
    remPow (m + 1) x = (1 + x) * remPow m x + (binomTwoNat m : ℂ) * x ^ 3 := by
  simp only [remPow, pow_succ', Nat.cast_add, Nat.cast_one, binomTwoNat_succ]; ring

private lemma binomTwoNat_le_sq {m k : ℕ} (hm : m ≤ k) : (binomTwoNat m : ℝ) ≤ (k : ℝ) ^ 2 := by
  have h' : (2 : ℝ) * (binomTwoNat m : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (by
      rw [sq, two_mul_binomTwoNat]; exact Nat.mul_le_mul hm ((Nat.sub_le m 1).trans hm) :
      2 * binomTwoNat m ≤ k ^ 2)
  linarith [Nat.cast_nonneg (α := ℝ) (binomTwoNat m)]

private lemma norm_remPow_le (m : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖remPow m x‖ ≤ (3 : ℝ) ^ m * ‖x‖ ^ 3 := by
  induction m with
  | zero => simp [remPow, binomTwoNat]
  | succ m ih =>
    rw [remPow_succ]
    have h1x : ‖1 + x‖ ≤ 2 := by linarith [norm_add_le (1 : ℂ) x, (by simp : ‖(1 : ℂ)‖ = 1)]
    have hc2 : (binomTwoNat m : ℝ) ≤ (3 : ℝ) ^ m := by
      have h3m : ∀ n : ℕ, n * (n - 1) ≤ 2 * 3 ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          simp only [Nat.add_sub_cancel]; rcases n with _ | n
          · simp
          · simp only [Nat.add_sub_cancel] at ihn
            have hpow : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
            have hn3 : n ≤ 3 ^ (n + 1) := (Nat.lt_pow_self (by omega)).le.trans
              (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
            have hmul : 2 * 3 ^ (n + 2) = 6 * 3 ^ (n + 1) := by rw [pow_succ']; ring
            have hsq : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * n + 2 := by ring
            omega
      have h' : (2 : ℝ) * (binomTwoNat m : ℝ) ≤ 2 * (3 : ℝ) ^ m := by
        exact_mod_cast (by rw [two_mul_binomTwoNat]; exact h3m m : 2 * binomTwoNat m ≤ 2 * 3 ^ m)
      linarith
    calc ‖(1 + x) * remPow m x + (binomTwoNat m : ℂ) * x ^ 3‖
        ≤ ‖1 + x‖ * ‖remPow m x‖ + ‖(binomTwoNat m : ℂ)‖ * ‖x‖ ^ 3 := by
          rw [← norm_mul, ← norm_pow, ← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * ((3 : ℝ) ^ m * ‖x‖ ^ 3) + (3 : ℝ) ^ m * ‖x‖ ^ 3 := by
          rw [Complex.norm_natCast]; gcongr
      _ = (3 : ℝ) ^ (m + 1) * ‖x‖ ^ 3 := by rw [pow_succ']; ring

private lemma norm_sub_lin_le_remPow {m k : ℕ} (hm : m ≤ k) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖(1 + x) ^ m - (1 + (m : ℂ) * x)‖ ≤ ((3 : ℝ) ^ k + (k : ℝ) ^ 2) * ‖x‖ ^ 2 := by
  rw [show (1 + x) ^ m - (1 + (m : ℂ) * x) = (binomTwoNat m : ℂ) * x ^ 2 + remPow m x by
    dsimp [remPow]; ring]
  have hc2 := binomTwoNat_le_sq hm
  have hpow : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hm
  have hx3 : ‖x‖ ^ 3 ≤ 1 * ‖x‖ ^ 2 := by rw [show ‖x‖ ^ 3 = ‖x‖ * ‖x‖ ^ 2 by ring]; gcongr
  calc ‖(binomTwoNat m : ℂ) * x ^ 2 + remPow m x‖
      ≤ (binomTwoNat m : ℝ) * ‖x‖ ^ 2 + (3 : ℝ) ^ m * ‖x‖ ^ 3 :=
        (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, Complex.norm_natCast, norm_pow])
          (norm_remPow_le m hx))
    _ ≤ (k : ℝ) ^ 2 * ‖x‖ ^ 2 + (3 : ℝ) ^ k * (1 * ‖x‖ ^ 2) := by gcongr
    _ = ((3 : ℝ) ^ k + (k : ℝ) ^ 2) * ‖x‖ ^ 2 := by ring

private lemma sum_j_add_one_inv_pow_domRoot (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * ((kbonacciDomRoot k)⁻¹) ^ (j + 1) =
      (kbonacciBinetCoeff k)⁻¹ := by
  rw [kbonacciBinetCoeff_def, one_div, inv_inv]
  exact Finset.sum_nbij' (· + 1) (· - 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ _ ↦ by omega) (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) fun _ _ ↦ by
      rw [Nat.cast_add, Nat.cast_one, zpow_neg, zpow_natCast, inv_pow]

private lemma inv_domRoot_weighted_sums {k : ℕ} (hk : 2 ≤ k) :
    let lamC : ℂ := (kbonacciDomRoot k : ℂ)
    let Sr : ℝ := (kbonacciBinetCoeff k)⁻¹
    (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) = 1) ∧
    (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((j : ℂ) + 1) = (Sr : ℂ)) ∧
    (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (j : ℂ) = (Sr : ℂ) - 1) ∧
    (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((k - 1 - j : ℕ) : ℂ) = (k : ℂ) - (Sr : ℂ)) := by
  intro lamC Sr
  have h1 : ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) = 1 := by
    dsimp [lamC]; exact_mod_cast sum_inv_pow_kbonacciDomRoot hk
  have hS : ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((j : ℂ) + 1) = (Sr : ℂ) := by
    have hr := congrArg Complex.ofReal (sum_j_add_one_inv_pow_domRoot k)
    dsimp [Sr, lamC]; push_cast at hr ⊢; exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hr
  refine ⟨h1, hS, ?_, ?_⟩
  · rw [show ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (j : ℂ) =
      (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((j : ℂ) + 1)) -
        ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hS, h1]
  · rw [show ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((k - 1 - j : ℕ) : ℂ) =
      (k : ℂ) * (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1))) -
        ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((j : ℂ) + 1) by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnat : ((k - 1 - j : ℕ) : ℂ) + ((j : ℂ) + 1) = (k : ℂ) := by
        exact_mod_cast (by have := Finset.mem_range.mp hj; omega : k - 1 - j + (j + 1) = k)
      rw [show ((k - 1 - j : ℕ) : ℂ) = (k : ℂ) - ((j : ℂ) + 1) by linear_combination hnat]; ring,
      h1, hS]; ring

private lemma quad_coeff_var_identity {k : ℕ} (hk : 2 ≤ k) :
    let lam := kbonacciDomRoot k; let C_Lek := kbonacciLekkerkerkerConst k
    let C_var := kbonacciVarConst k; let Sr := (kbonacciBinetCoeff k)⁻¹
    let Qww := (binomTwoNat k : ℝ) -
      ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat (k - 1 - j) : ℝ)
    let Qhw := ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) * ((k - 1 - j : ℕ) : ℝ))
    let Qhh := ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat j : ℝ)
    let β₂ := -(C_Lek ^ 2 + C_var) / 2
    Sr * β₂ + (Sr - 1) / 2 = Qww * C_Lek ^ 2 - Qhw * C_Lek - Qhh := by
  intro lam C_Lek C_var Sr Qww Qhw Qhh β₂
  set a₁ := kbonacciBinetCoeff k
  set S₂ := ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) + 1) ^ 2
  have hsum1 : ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) = 1 := sum_inv_pow_kbonacciDomRoot hk
  have hSr_eq : Sr = ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (lam⁻¹) ^ (j + 1) :=
    (sum_j_add_one_inv_pow_domRoot k).symm
  have haSr : a₁ * Sr = 1 := mul_inv_cancel₀ (kbonacciBinetCoeff_mem_Ioo hk).1.ne'
  have hLek : C_Lek = 1 - a₁ := kbonacciLekkerkerkerConst_def k
  have hcast_sub : ∀ j ∈ Finset.range k,
      ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - ((j : ℝ) + 1) := fun j hj ↦ by
    have hnat : ((k - 1 - j : ℕ) : ℝ) + ((j : ℝ) + 1) = (k : ℝ) := by
      exact_mod_cast (by have := Finset.mem_range.mp hj; omega : k - 1 - j + (j + 1) = k)
    linarith
  have hc2_real : ∀ m : ℕ, 2 * (binomTwoNat m : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := fun m ↦ by
    rcases m with _ | m
    · simp [binomTwoNat]
    · have h2 : (2 * binomTwoNat (m + 1) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
        exact_mod_cast (by
          simpa using two_mul_binomTwoNat (m + 1) : 2 * binomTwoNat (m + 1) = (m + 1) * m)
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2; rw [h2]; push_cast; ring
  have hQww2 : 2 * Qww = (2 * (k : ℝ) - 1) * Sr - S₂ := by
    dsimp [Qww]; rw [hSr_eq]; dsimp [S₂]
    have hsum_c : 2 * ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat (k - 1 - j) : ℝ) =
        ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) *
          (((k : ℝ) - ((j : ℝ) + 1)) * ((k : ℝ) - ((j : ℝ) + 1) - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have h2 := hc2_real (k - 1 - j); rw [hcast_sub j hj] at h2
      linear_combination (lam⁻¹) ^ (j + 1) * h2
    have hpoly : ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) *
        (((k : ℝ) - ((j : ℝ) + 1)) * ((k : ℝ) - ((j : ℝ) + 1) - 1)) =
        (k : ℝ) * ((k : ℝ) - 1) * (∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1)) -
          (2 * (k : ℝ) - 1) * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (lam⁻¹) ^ (j + 1)) +
          ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [mul_sub, hc2_real k, hsum_c, hpoly, hsum1]; ring
  have hQhw_eq : Qhw = ((k : ℝ) + 1) * Sr - (k : ℝ) - S₂ := by
    dsimp [Qhw]; rw [hSr_eq]; dsimp [S₂]
    have hpoly : ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) * ((k - 1 - j : ℕ) : ℝ)) =
        ((k : ℝ) + 1) * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (lam⁻¹) ^ (j + 1)) -
          (k : ℝ) * (∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1)) -
          ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [hcast_sub j hj]; ring
    rw [hpoly, hsum1]; ring
  have hQhh2 : 2 * Qhh = S₂ - 3 * Sr + 2 := by
    dsimp [Qhh]; rw [hSr_eq]; dsimp [S₂]
    have hsum_c : 2 * ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat j : ℝ) =
        ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) * ((j : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by linear_combination (lam⁻¹) ^ (j + 1) * hc2_real j
    have hpoly : ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) * ((j : ℝ) - 1)) =
        (∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) + 1) ^ 2) -
          3 * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (lam⁻¹) ^ (j + 1)) +
          2 * (∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_c, hpoly, hsum1]; ring
  have hVar : Sr * C_var = a₁ ^ 2 * S₂ - 1 := by
    dsimp [C_var]; rw [kbonacciVarConst_def]
    have h1 : Sr * (a₁ * ∑ j ∈ Finset.range k,
        (lam⁻¹) ^ (j + 1) * ((j : ℝ) - ((j : ℝ) + 1) * C_Lek) ^ 2) =
        ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (a₁ * ((j : ℝ) + 1) - 1) ^ 2 := by
      rw [← mul_assoc, mul_comm Sr a₁, haSr, one_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hLek]; ring
    have hpoly : ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (a₁ * ((j : ℝ) + 1) - 1) ^ 2 =
        a₁ ^ 2 * S₂ - 2 * a₁ * Sr + (∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1)) := by
      rw [hSr_eq]; dsimp [S₂]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hpoly, hsum1]; linear_combination -2 * haSr
  have hmain2 : 2 * (Sr * β₂ + (Sr - 1) / 2) = 2 * (Qww * C_Lek ^ 2 - Qhw * C_Lek - Qhh) := by
    rw [show 2 * (Sr * β₂ + (Sr - 1) / 2) =
        -Sr * C_Lek ^ 2 - Sr * C_var + Sr - 1 by dsimp [β₂]; ring,
      show 2 * (Qww * C_Lek ^ 2 - Qhw * C_Lek - Qhh) =
        (2 * Qww) * C_Lek ^ 2 - 2 * Qhw * C_Lek - (2 * Qhh) by ring,
      hQww2, hQhw_eq, hQhh2, hVar, hLek]
    linear_combination (2 * (k : ℝ) - 2 - 2 * (k : ℝ) * a₁) * haSr
  linarith

private lemma real_exp_half_le_three : Real.exp (1 / 2) ≤ 3 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
  have hle2 : Real.exp (1 / 2) ≤ (1 / 2 : ℝ)⁻¹ :=
    (le_inv_comm₀ (Real.exp_pos (1 / 2)) (by norm_num)).mpr (by linarith)
  linarith

private lemma domRootPerturbed_rel_poly_eq {k : ℕ} (hk : 2 ≤ k) {u : ℂ}
    (hu : u ∈ closedBall (1 : ℂ) (domRootDelta hk)) :
    (1 + (domRootPerturbed k hk u / (kbonacciDomRoot k : ℂ) - 1)) ^ k -
      ∑ j ∈ Finset.range k, (((kbonacciDomRoot k : ℂ)⁻¹) ^ (j + 1)) * (1 + (u - 1)) ^ j *
        (1 + (domRootPerturbed k hk u / (kbonacciDomRoot k : ℂ) - 1)) ^ (k - 1 - j) = 0 := by
  set lamC : ℂ := (kbonacciDomRoot k : ℂ)
  set w : ℂ := domRootPerturbed k hk u / lamC - 1; set h : ℂ := u - 1
  have hlamC_ne : lamC ≠ 0 := Complex.ofReal_ne_zero.mpr (kbonacciDomRoot_pos hk).ne'
  obtain ⟨hr_eval, _, _⟩ := domRootPerturbed_spec hk hu
  rw [eval_charPolyC,
    show domRootPerturbed k hk u = lamC * (1 + w) by dsimp [w]; field_simp [hlamC_ne]; ring,
    show u = 1 + h by dsimp [h]; ring] at hr_eval
  have hdiv : ((lamC * (1 + w)) ^ k -
      ∑ j ∈ Finset.range k, (1 + h) ^ j * (lamC * (1 + w)) ^ (k - 1 - j)) / lamC ^ k = 0 := by
    rw [hr_eval, zero_div]
  rw [sub_div, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero k hlamC_ne), Finset.sum_div] at hdiv
  rw [← hdiv]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := Finset.mem_range.mp hj
  rw [mul_pow, show lamC ^ k = lamC ^ (j + 1) * lamC ^ (k - 1 - j) by
    rw [← pow_add, show j + 1 + (k - 1 - j) = k by omega], inv_pow]; field_simp [hlamC_ne]

private lemma domRootPerturbed_rel_lin {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ₂ Cw Cw₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ 1 / 2 ∧ 0 < Cw ∧ 0 < Cw₂ ∧
      ∀ θ : ℝ, |θ| ≤ δ₂ →
        let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
        let w : ℂ := domRootPerturbed k hk u / (kbonacciDomRoot k : ℂ) - 1
        let h : ℂ := u - 1
        u ∈ closedBall (1 : ℂ) (domRootDelta hk) ∧
        ‖h‖ ≤ 2 * |θ| ∧ ‖w‖ ≤ Cw * |θ| ∧ ‖w‖ ≤ 1 ∧
        ‖w - (kbonacciLekkerkerkerConst k : ℂ) * h‖ ≤ Cw₂ * |θ| ^ 2 := by
  set lam := kbonacciDomRoot k; set lamC : ℂ := (lam : ℂ); set Sr := (kbonacciBinetCoeff k)⁻¹
  have hlam1 := one_lt_kbonacciDomRoot hk; have hlam_pos := kbonacciDomRoot_pos hk
  have hlamC_ne : lamC ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have ha₁_pos := (kbonacciBinetCoeff_mem_Ioo hk).1; have hSr_pos : 0 < Sr := inv_pos.mpr ha₁_pos
  have hSr_Lek : Sr * kbonacciLekkerkerkerConst k = Sr - 1 := by
    rw [kbonacciLekkerkerkerConst_def k]; linear_combination -(mul_inv_cancel₀ ha₁_pos.ne')
  obtain ⟨h1_sum, _, hJ_sum, hK_sum⟩ := inv_domRoot_weighted_sums hk
  have hspec := domRootParams_spec hk
  have hCr_pos : 0 < domRootCr hk := hspec.2.2.2.2.1
  have hDelta_pos : 0 < domRootDelta hk := hspec.2.2.1
  set Cw : ℝ := 2 * (domRootCr hk / lam) + 1; have hCw_pos : 0 < Cw := by positivity
  set δ₂ : ℝ := min (1 / 2) (min (domRootDelta hk / 3) (1 / (4 * Cw)))
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₂_half : δ₂ ≤ 1 / 2 := min_le_left _ _
  set B_lin : ℝ := (3 : ℝ) ^ k + (k : ℝ) ^ 2
  set Cw₂ : ℝ := (B_lin * Cw ^ 2 + (k : ℝ) * (4 * B_lin * (2 : ℝ) ^ k +
    (1 + (k : ℝ)) * B_lin * Cw ^ 2 + 2 * (k : ℝ) ^ 2 * Cw)) / Sr
  refine ⟨δ₂, Cw, Cw₂, hδ₂_pos, hδ₂_half, hCw_pos, by positivity, fun θ hθ ↦ ?_⟩
  intro u w h
  have hθ_half : |θ| ≤ 1 / 2 := hθ.trans hδ₂_half
  have hz_norm : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have hh_norm : ‖h‖ ≤ 2 * |θ| := by
    have h1 := Complex.norm_exp_sub_one_le (x := (θ : ℂ) * Complex.I) (by rw [hz_norm]; linarith)
    rwa [hz_norm] at h1
  have hh_le1 : ‖h‖ ≤ 1 := by linarith
  have hu_ball : u ∈ closedBall (1 : ℂ) (domRootDelta hk) := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [hθ.trans ((min_le_right _ _).trans (min_le_left _ _))]
  obtain ⟨_, hr_dist, _⟩ := domRootPerturbed_spec hk hu_ball
  have hw_norm : ‖w‖ ≤ Cw * |θ| := by
    rw [show w = (domRootPerturbed k hk u - lamC) / lamC by dsimp [w]; field_simp [hlamC_ne],
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    calc ‖domRootPerturbed k hk u - lamC‖ / lam ≤ (domRootCr hk * ‖h‖) / lam :=
          div_le_div_of_nonneg_right hr_dist hlam_pos.le
      _ ≤ (domRootCr hk * (2 * |θ|)) / lam := by gcongr
      _ ≤ Cw * |θ| := by
          dsimp [Cw]; nlinarith [abs_nonneg θ,
            show (domRootCr hk * (2 * |θ|)) / lam = 2 * (domRootCr hk / lam) * |θ| by ring]
  have hw_le1 : ‖w‖ ≤ 1 := by
    have h2 : Cw * |θ| ≤ 1 / 4 := (mul_le_mul_of_nonneg_left
      (hθ.trans ((min_le_right _ _).trans (min_le_right _ _))) hCw_pos.le).trans_eq
      (by field_simp [hCw_pos.ne'])
    linarith
  let Rw := (1 + w) ^ k - (1 + (k : ℂ) * w)
  let Rh := fun j : ℕ ↦ (1 + h) ^ j - (1 + (j : ℂ) * h)
  let Rk := fun j : ℕ ↦ (1 + w) ^ (k - 1 - j) - (1 + ((k - 1 - j : ℕ) : ℂ) * w)
  have hlin_id : (Sr : ℂ) * (w - (kbonacciLekkerkerkerConst k : ℂ) * h) =
      -Rw + ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) *
        (Rh j * (1 + w) ^ (k - 1 - j) + (1 + (j : ℂ) * h) * Rk j +
          (j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h * w) := by
    have hSrL : (Sr : ℂ) * (kbonacciLekkerkerkerConst k : ℂ) = (Sr : ℂ) - 1 := by
      exact_mod_cast hSr_Lek
    have h0 := domRootPerturbed_rel_poly_eq hk hu_ball
    change (1 + w) ^ k -
      ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (1 + h) ^ j * (1 + w) ^ (k - 1 - j) = 0 at h0
    rw [show ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (1 + h) ^ j * (1 + w) ^ (k - 1 - j) =
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1))) +
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (j : ℂ)) * h +
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((k - 1 - j : ℕ) : ℂ)) * w +
        ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) *
          (Rh j * (1 + w) ^ (k - 1 - j) + (1 + (j : ℂ) * h) * Rk j +
            (j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h * w) by
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Rh, Rk]; ring,
      h1_sum, hJ_sum, hK_sum] at h0; dsimp [Rw] at *
    linear_combination h0 - h * hSrL
  have hRw_le : ‖Rw‖ ≤ B_lin * Cw ^ 2 * |θ| ^ 2 :=
    (norm_sub_lin_le_remPow le_rfl hw_le1).trans
      ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2) (by positivity)).trans_eq (by ring))
  have hsum_j : ∑ j ∈ Finset.range k,
      ‖((lamC⁻¹) ^ (j + 1)) * (Rh j * (1 + w) ^ (k - 1 - j) + (1 + (j : ℂ) * h) * Rk j +
        (j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h * w)‖ ≤
      ∑ _j ∈ Finset.range k,
        (4 * B_lin * (2 : ℝ) ^ k + (1 + (k : ℝ)) * B_lin * Cw ^ 2 +
          2 * (k : ℝ) ^ 2 * Cw) * |θ| ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    have hli : ‖(lamC⁻¹) ^ (j + 1)‖ ≤ 1 := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
      exact pow_le_one₀ (inv_nonneg.mpr hlam_pos.le) ((inv_le_one₀ hlam_pos).mpr hlam1.le)
    have h1w : ‖(1 + w) ^ (k - 1 - j)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [norm_add_le (1 : ℂ) w, (by simp : ‖(1 : ℂ)‖ = 1)]) _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h1jh : ‖1 + (j : ℂ) * h‖ ≤ 1 + (k : ℝ) := by
      have h1 : ‖1 + (j : ℂ) * h‖ ≤ 1 + (j : ℝ) * ‖h‖ :=
        (norm_add_le (1 : ℂ) ((j : ℂ) * h)).trans (by rw [norm_one, norm_mul, Complex.norm_natCast])
      have h2 : (j : ℝ) * ‖h‖ ≤ (k : ℝ) * 1 :=
        mul_le_mul (by exact_mod_cast hj_lt.le) hh_le1 (norm_nonneg _) (by positivity)
      linarith
    have hRh : ‖Rh j‖ ≤ 4 * B_lin * |θ| ^ 2 :=
      (norm_sub_lin_le_remPow hj_lt.le hh_le1).trans
        ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hh_norm 2) (by positivity)).trans_eq (by ring))
    have hRk : ‖Rk j‖ ≤ B_lin * Cw ^ 2 * |θ| ^ 2 :=
      (norm_sub_lin_le_remPow (m := k - 1 - j) (k := k) (by omega) hw_le1).trans
        ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2) (by positivity)).trans_eq (by ring))
    have hjk : ‖(j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h * w‖ ≤ 2 * (k : ℝ) ^ 2 * Cw * |θ| ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have : (j : ℝ) ≤ k := by exact_mod_cast hj_lt.le
      have : ((k - 1 - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k - 1 - j ≤ k)
      calc (j : ℝ) * ((k - 1 - j : ℕ) : ℝ) * ‖h‖ * ‖w‖
          ≤ (k : ℝ) * (k : ℝ) * (2 * |θ|) * (Cw * |θ|) := by gcongr
        _ = 2 * (k : ℝ) ^ 2 * Cw * |θ| ^ 2 := by ring
    rw [norm_mul]; refine (mul_le_mul_of_nonneg_right hli (norm_nonneg _)).trans ?_; rw [one_mul]
    calc ‖Rh j * (1 + w) ^ (k - 1 - j) + (1 + (j : ℂ) * h) * Rk j +
            (j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h * w‖
        ≤ ‖Rh j‖ * ‖(1 + w) ^ (k - 1 - j)‖ + ‖1 + (j : ℂ) * h‖ * ‖Rk j‖ +
            ‖(j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h * w‖ :=
          (norm_add_le (_ + _) _).trans
            (add_le_add ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul])) le_rfl)
      _ ≤ (4 * B_lin * |θ| ^ 2) * (2 : ℝ) ^ k +
            (1 + (k : ℝ)) * (B_lin * Cw ^ 2 * |θ| ^ 2) + 2 * (k : ℝ) ^ 2 * Cw * |θ| ^ 2 := by gcongr
      _ = (4 * B_lin * (2 : ℝ) ^ k + (1 + (k : ℝ)) * B_lin * Cw ^ 2 +
            2 * (k : ℝ) ^ 2 * Cw) * |θ| ^ 2 := by ring
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_j
  have hSr_norm : ‖(Sr : ℂ) * (w - (kbonacciLekkerkerkerConst k : ℂ) * h)‖ =
      Sr * ‖w - (kbonacciLekkerkerkerConst k : ℂ) * h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSr_pos]
  have htot : Sr * ‖w - (kbonacciLekkerkerkerConst k : ℂ) * h‖ ≤ (Sr * Cw₂) * |θ| ^ 2 := by
    rw [← hSr_norm, hlin_id, show Sr * Cw₂ = B_lin * Cw ^ 2 + (k : ℝ) * (4 * B_lin * (2 : ℝ) ^ k +
      (1 + (k : ℝ)) * B_lin * Cw ^ 2 + 2 * (k : ℝ) ^ 2 * Cw) by
        dsimp [Cw₂]; field_simp [hSr_pos.ne']]
    have htri := (norm_add_le (-Rw) (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) *
      (Rh j * (1 + w) ^ (k - 1 - j) + (1 + (j : ℂ) * h) * Rk j +
        (j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h * w))).trans
      (add_le_add (by rw [norm_neg]) (norm_sum_le _ _))
    linarith
  exact ⟨hu_ball, hh_norm, hw_norm, hw_le1, le_of_mul_le_mul_left
    (by simpa [mul_assoc] using htot) hSr_pos⟩

private lemma domRootPerturbed_rel_quad {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ₂ C_quad : ℝ, 0 < δ₂ ∧ δ₂ ≤ 1 / 2 ∧ 0 < C_quad ∧
      ∀ θ : ℝ, |θ| ≤ δ₂ →
        let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
        let w : ℂ := domRootPerturbed k hk u / (kbonacciDomRoot k : ℂ) - 1
        let β₂ : ℝ := -(kbonacciLekkerkerkerConst k ^ 2 + kbonacciVarConst k) / 2
        ‖w - ((kbonacciLekkerkerkerConst k : ℂ) * ((θ : ℂ) * Complex.I) +
          (β₂ : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C_quad * |θ| ^ 3 := by
  obtain ⟨δ₂, Cw, Cw₂, hδ₂_pos, hδ₂_half, hCw_pos, hCw₂_pos, hlin⟩ := domRootPerturbed_rel_lin hk
  set lam := kbonacciDomRoot k; set lamC : ℂ := (lam : ℂ)
  set C_Lek := kbonacciLekkerkerkerConst k; set Sr := (kbonacciBinetCoeff k)⁻¹
  have hlam_pos := kbonacciDomRoot_pos hk
  have hlam_inv_le1 : lam⁻¹ ≤ 1 := (inv_le_one₀ hlam_pos).mpr (one_lt_kbonacciDomRoot hk).le
  have hSr_pos : 0 < Sr := inv_pos.mpr (kbonacciBinetCoeff_mem_Ioo hk).1
  have hSr_Lek : Sr * C_Lek = Sr - 1 := by
    dsimp [C_Lek]; rw [kbonacciLekkerkerkerConst_def k]
    linear_combination -(mul_inv_cancel₀ (kbonacciBinetCoeff_mem_Ioo hk).1.ne')
  obtain ⟨h1_sum, _, hJ_sum, hK_sum⟩ := inv_domRoot_weighted_sums hk
  have hq_id := quad_coeff_var_identity hk; dsimp only at hq_id
  set B3 : ℝ := (3 : ℝ) ^ k
  set C_quad : ℝ := ((k : ℝ) ^ 2 * 3 +
    (k : ℝ) ^ 2 * ((Cw + 2 * |C_Lek|) * Cw₂ + 15 * |C_Lek| ^ 2) +
    (k : ℝ) ^ 3 * (2 * Cw₂ + 15 * |C_Lek|) + (k : ℝ) ^ 3 * 15 + B3 * Cw ^ 3 +
    (k : ℝ) * (8 * B3 * (2 : ℝ) ^ k + (1 + (k : ℝ) + (k : ℝ) ^ 2) * B3 * Cw ^ 3 +
      2 * (k : ℝ) ^ 3 * Cw ^ 2 + 4 * (k : ℝ) ^ 3 * Cw + 4 * (k : ℝ) ^ 4 * Cw ^ 2)) / Sr
  refine ⟨δ₂, C_quad, hδ₂_pos, hδ₂_half, by positivity, fun θ hθ ↦ ?_⟩
  intro u w β₂; set h : ℂ := u - 1; set z_arg : ℂ := (θ : ℂ) * Complex.I
  have hθ_half : |θ| ≤ 1 / 2 := hθ.trans hδ₂_half; have hθ_le1 : |θ| ≤ 1 := by linarith
  have hθ4 : |θ| ^ 4 ≤ |θ| ^ 3 := by
    rw [show |θ| ^ 4 = |θ| * |θ| ^ 3 by ring]
    simpa using mul_le_mul_of_nonneg_right hθ_le1 (pow_nonneg (abs_nonneg θ) 3)
  obtain ⟨hu_ball, hh_norm, hw_norm, hw_le1, hw_lin⟩ := hlin θ hθ
  have hh_le1 : ‖h‖ ≤ 1 := by linarith
  have hzn : ‖z_arg‖ = |θ| := by simp [z_arg, Complex.norm_real, Real.norm_eq_abs]
  have hz2 : z_arg ^ 2 = -(θ : ℂ) ^ 2 := by dsimp [z_arg]; rw [mul_pow, Complex.I_sq]; ring
  have hh_taylor : ‖h - (z_arg - (θ : ℂ) ^ 2 / 2)‖ ≤ 3 * |θ| ^ 3 := by
    have h3 := Complex.norm_exp_sub_sum_le_norm_mul_exp z_arg 3
    rw [show (∑ m ∈ Finset.range 3, z_arg ^ m / (m.factorial : ℂ)) = 1 + z_arg - (θ : ℂ) ^ 2 / 2 by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat, hz2]; ring, hzn] at h3
    have hm := mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr hθ_half).trans real_exp_half_le_three) (pow_nonneg (abs_nonneg θ) 3)
    rw [show h - (z_arg - (θ : ℂ) ^ 2 / 2) = Complex.exp z_arg - (1 + z_arg - (θ : ℂ) ^ 2 / 2) by
      dsimp [h, u, z_arg]; ring]; linarith
  set Qww : ℝ := (binomTwoNat k : ℝ) -
    ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat (k - 1 - j) : ℝ)
  set Qhw : ℝ := ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) * ((k - 1 - j : ℕ) : ℝ))
  set Qhh : ℝ := ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat j : ℝ)
  have hQww_C : (binomTwoNat k : ℂ) -
      ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (binomTwoNat (k - 1 - j) : ℂ) = (Qww : ℂ) := by
    dsimp [Qww]; push_cast; rfl
  have hQhw_C : ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((j : ℂ) * ((k - 1 - j : ℕ) : ℂ)) =
      (Qhw : ℂ) := by dsimp [Qhw]; push_cast; rfl
  have hQhh_C : ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (binomTwoNat j : ℂ) = (Qhh : ℂ) := by
    dsimp [Qhh]; push_cast; rfl
  have hquad_alg : (Sr : ℂ) * (w - ((C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2)) =
      ((Sr : ℂ) - 1) * (h - (z_arg - (θ : ℂ) ^ 2 / 2)) -
      (Qww : ℂ) * (w ^ 2 + (C_Lek : ℂ) ^ 2 * (θ : ℂ) ^ 2) +
      (Qhw : ℂ) * (h * w + (C_Lek : ℂ) * (θ : ℂ) ^ 2) +
      (Qhh : ℂ) * (h ^ 2 + (θ : ℂ) ^ 2) - remPow k w +
      ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) *
        (remPow j h * (1 + w) ^ (k - 1 - j) +
          (1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2) * remPow (k - 1 - j) w +
          (j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h * w ^ 2 +
          (binomTwoNat j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h ^ 2 * w +
          (binomTwoNat j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h ^ 2 * w ^ 2) := by
    have hSrL : (Sr : ℂ) * (C_Lek : ℂ) = (Sr : ℂ) - 1 := by exact_mod_cast hSr_Lek
    have hqC : (Sr : ℂ) * (β₂ : ℂ) + ((Sr : ℂ) - 1) / 2 =
        (Qww : ℂ) * (C_Lek : ℂ) ^ 2 - (Qhw : ℂ) * (C_Lek : ℂ) - (Qhh : ℂ) := by exact_mod_cast hq_id
    have h0 := domRootPerturbed_rel_poly_eq hk hu_ball
    change (1 + w) ^ k -
      ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (1 + h) ^ j * (1 + w) ^ (k - 1 - j) = 0 at h0
    rw [show (1 + w) ^ k = 1 + (k : ℂ) * w + (binomTwoNat k : ℂ) * w ^ 2 + remPow k w by
      dsimp [remPow]; ring,
      show ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (1 + h) ^ j * (1 + w) ^ (k - 1 - j) =
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1))) +
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (j : ℂ)) * h +
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((k - 1 - j : ℕ) : ℂ)) * w +
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (binomTwoNat j : ℂ)) * h ^ 2 +
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * ((j : ℂ) * ((k - 1 - j : ℕ) : ℂ))) * (h * w) +
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (binomTwoNat (k - 1 - j) : ℂ)) * w ^ 2 +
        ∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) *
          (remPow j h * (1 + w) ^ (k - 1 - j) +
            (1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2) * remPow (k - 1 - j) w +
            (j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h * w ^ 2 +
            (binomTwoNat j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h ^ 2 * w +
            (binomTwoNat j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h ^ 2 * w ^ 2) by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (1 + h) ^ j = 1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2 + remPow j h by
            dsimp [remPow]; ring,
          show (1 + w) ^ (k - 1 - j) = 1 + ((k - 1 - j : ℕ) : ℂ) * w +
            (binomTwoNat (k - 1 - j) : ℂ) * w ^ 2 + remPow (k - 1 - j) w by dsimp [remPow]; ring]
        ring,
      h1_sum, hJ_sum, hK_sum, hQhh_C, hQhw_C, show (kbonacciBinetCoeff k)⁻¹ = Sr from rfl] at h0
    have hQww_sub : (binomTwoNat k : ℂ) * w ^ 2 -
        (∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) * (binomTwoNat (k - 1 - j) : ℂ)) * w ^ 2 =
        (Qww : ℂ) * w ^ 2 := by rw [← sub_mul, hQww_C]
    linear_combination h0 - hQww_sub - z_arg * hSrL - (θ : ℂ) ^ 2 * hqC
  have hQ_bound : |Qww| ≤ (k : ℝ) ^ 2 ∧ |Qhw| ≤ (k : ℝ) ^ 3 ∧ |Qhh| ≤ (k : ℝ) ^ 3 := by
    have hc2k := binomTwoNat_le_sq (le_refl k)
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Qww]
      have hs : 0 ≤ ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat (k - 1 - j) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hs2 : ∑ j ∈ Finset.range k,
          (lam⁻¹) ^ (j + 1) * (binomTwoNat (k - 1 - j) : ℝ) ≤ (k : ℝ) ^ 2 := by
        calc _ ≤ ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (k : ℝ) ^ 2 :=
              Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
                (binomTwoNat_le_sq (by omega)) (pow_nonneg (inv_nonneg.mpr hlam_pos.le) _)
          _ = (k : ℝ) ^ 2 := by rw [← Finset.sum_mul, sum_inv_pow_kbonacciDomRoot hk, one_mul]
      rw [abs_le]; exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (binomTwoNat k)], by linarith⟩
    · dsimp [Qhw]; rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      have hs : ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * ((j : ℝ) * ((k - 1 - j : ℕ) : ℝ)) ≤
          ∑ _j ∈ Finset.range k, (1 : ℝ) * ((k : ℝ) * (k : ℝ)) := Finset.sum_le_sum fun j hj ↦
        mul_le_mul (pow_le_one₀ (inv_nonneg.mpr hlam_pos.le) hlam_inv_le1)
          (mul_le_mul (by exact_mod_cast (Finset.mem_range.mp hj).le)
            (by exact_mod_cast (by omega : k - 1 - j ≤ k)) (by positivity) (by positivity))
          (by positivity) zero_le_one
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs; exact hs.trans_eq (by ring)
    · dsimp [Qhh]; rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      have hs : ∑ j ∈ Finset.range k, (lam⁻¹) ^ (j + 1) * (binomTwoNat j : ℝ) ≤
          ∑ _j ∈ Finset.range k, (1 : ℝ) * (k : ℝ) ^ 2 := Finset.sum_le_sum fun j hj ↦
        mul_le_mul (pow_le_one₀ (inv_nonneg.mpr hlam_pos.le) hlam_inv_le1)
          (binomTwoNat_le_sq (Finset.mem_range.mp hj).le) (Nat.cast_nonneg _) zero_le_one
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs; exact hs.trans_eq (by ring)
  have hh2_err : ‖h ^ 2 + (θ : ℂ) ^ 2‖ ≤ 15 * |θ| ^ 3 := by
    rw [show h ^ 2 + (θ : ℂ) ^ 2 = (h - (z_arg - (θ : ℂ) ^ 2 / 2)) *
      (h + (z_arg - (θ : ℂ) ^ 2 / 2)) - z_arg * (θ : ℂ) ^ 2 + (θ : ℂ) ^ 4 / 4 by
        calc h ^ 2 + (θ : ℂ) ^ 2 = h ^ 2 - z_arg ^ 2 := by rw [hz2]; ring
          _ = _ := by ring]
    have hθ2 : |θ| ^ 2 ≤ |θ| := by
      rw [sq]; simpa using mul_le_mul_of_nonneg_right hθ_le1 (abs_nonneg θ)
    have hhz : ‖h + (z_arg - (θ : ℂ) ^ 2 / 2)‖ ≤ 4 * |θ| := by
      have h1 := (norm_add_le h (z_arg - (θ : ℂ) ^ 2 / 2)).trans
        (add_le_add le_rfl (norm_sub_le z_arg ((θ : ℂ) ^ 2 / 2)))
      have h3 : ‖(θ : ℂ) ^ 2 / 2‖ = |θ| ^ 2 / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_nonneg θ]
    have h1 : ‖(h - (z_arg - (θ : ℂ) ^ 2 / 2)) * (h + (z_arg - (θ : ℂ) ^ 2 / 2)) -
        z_arg * (θ : ℂ) ^ 2 + (θ : ℂ) ^ 4 / 4‖ ≤
        ‖h - (z_arg - (θ : ℂ) ^ 2 / 2)‖ * ‖h + (z_arg - (θ : ℂ) ^ 2 / 2)‖ +
          ‖z_arg‖ * ‖(θ : ℂ) ^ 2‖ + ‖(θ : ℂ) ^ 4 / 4‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)) le_rfl)
    have hp1 := mul_le_mul hh_taylor hhz (norm_nonneg _) (by positivity)
    rw [hzn, show ‖(θ : ℂ) ^ 2‖ = |θ| ^ 2 by simp [Complex.norm_real, Real.norm_eq_abs],
      show ‖(θ : ℂ) ^ 4 / 4‖ = |θ| ^ 4 / 4 by simp [Complex.norm_real, Real.norm_eq_abs],
      show |θ| * |θ| ^ 2 = |θ| ^ 3 by ring] at h1
    linarith [pow_nonneg (abs_nonneg θ) 3, show (3 * |θ| ^ 3) * (4 * |θ|) = 12 * |θ| ^ 4 by ring]
  have hhw_err : ‖h * w + (C_Lek : ℂ) * (θ : ℂ) ^ 2‖ ≤ (2 * Cw₂ + 15 * |C_Lek|) * |θ| ^ 3 := by
    rw [show h * w + (C_Lek : ℂ) * (θ : ℂ) ^ 2 =
      h * (w - (C_Lek : ℂ) * h) + (C_Lek : ℂ) * (h ^ 2 + (θ : ℂ) ^ 2) by ring]
    calc ‖h * (w - (C_Lek : ℂ) * h) + (C_Lek : ℂ) * (h ^ 2 + (θ : ℂ) ^ 2)‖
        ≤ ‖h‖ * ‖w - (C_Lek : ℂ) * h‖ + |C_Lek| * ‖h ^ 2 + (θ : ℂ) ^ 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le
            (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
      _ ≤ (2 * |θ|) * (Cw₂ * |θ| ^ 2) + |C_Lek| * (15 * |θ| ^ 3) := by gcongr
      _ = (2 * Cw₂ + 15 * |C_Lek|) * |θ| ^ 3 := by ring
  have hww_err : ‖w ^ 2 + (C_Lek : ℂ) ^ 2 * (θ : ℂ) ^ 2‖ ≤
      ((Cw + 2 * |C_Lek|) * Cw₂ + 15 * |C_Lek| ^ 2) * |θ| ^ 3 := by
    rw [show w ^ 2 + (C_Lek : ℂ) ^ 2 * (θ : ℂ) ^ 2 =
      (w + (C_Lek : ℂ) * h) * (w - (C_Lek : ℂ) * h) +
        (C_Lek : ℂ) ^ 2 * (h ^ 2 + (θ : ℂ) ^ 2) by ring]
    have hwh : ‖w + (C_Lek : ℂ) * h‖ ≤ (Cw + 2 * |C_Lek|) * |θ| :=
      ((norm_add_le _ _).trans
        (add_le_add le_rfl (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))).trans
        (by calc ‖w‖ + |C_Lek| * ‖h‖ ≤ Cw * |θ| + |C_Lek| * (2 * |θ|) := by gcongr
          _ = (Cw + 2 * |C_Lek|) * |θ| := by ring)
    calc ‖(w + (C_Lek : ℂ) * h) * (w - (C_Lek : ℂ) * h) + (C_Lek : ℂ) ^ 2 * (h ^ 2 + (θ : ℂ) ^ 2)‖
        ≤ ‖w + (C_Lek : ℂ) * h‖ * ‖w - (C_Lek : ℂ) * h‖ + |C_Lek| ^ 2 * ‖h ^ 2 + (θ : ℂ) ^ 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le
            (by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]))
      _ ≤ ((Cw + 2 * |C_Lek|) * |θ|) * (Cw₂ * |θ| ^ 2) + |C_Lek| ^ 2 * (15 * |θ| ^ 3) := by gcongr
      _ = ((Cw + 2 * |C_Lek|) * Cw₂ + 15 * |C_Lek| ^ 2) * |θ| ^ 3 := by ring
  have hrem_k : ‖remPow k w‖ ≤ B3 * Cw ^ 3 * |θ| ^ 3 :=
    (norm_remPow_le k hw_le1).trans
      ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hw_norm 3) (by positivity)).trans_eq (by ring))
  have hsum_rem : ‖∑ j ∈ Finset.range k, ((lamC⁻¹) ^ (j + 1)) *
      (remPow j h * (1 + w) ^ (k - 1 - j) +
        (1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2) * remPow (k - 1 - j) w +
        (j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h * w ^ 2 +
        (binomTwoNat j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h ^ 2 * w +
        (binomTwoNat j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h ^ 2 * w ^ 2)‖ ≤
      (k : ℝ) * (8 * B3 * (2 : ℝ) ^ k + (1 + (k : ℝ) + (k : ℝ) ^ 2) * B3 * Cw ^ 3 +
        2 * (k : ℝ) ^ 3 * Cw ^ 2 + 4 * (k : ℝ) ^ 3 * Cw + 4 * (k : ℝ) ^ 4 * Cw ^ 2) * |θ| ^ 3 := by
    have hsum_j : ∑ j ∈ Finset.range k, ‖((lamC⁻¹) ^ (j + 1)) *
        (remPow j h * (1 + w) ^ (k - 1 - j) +
          (1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2) * remPow (k - 1 - j) w +
          (j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h * w ^ 2 +
          (binomTwoNat j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h ^ 2 * w +
          (binomTwoNat j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h ^ 2 * w ^ 2)‖ ≤
        ∑ _j ∈ Finset.range k, (8 * B3 * (2 : ℝ) ^ k + (1 + (k : ℝ) + (k : ℝ) ^ 2) * B3 * Cw ^ 3 +
          2 * (k : ℝ) ^ 3 * Cw ^ 2 + 4 * (k : ℝ) ^ 3 * Cw +
          4 * (k : ℝ) ^ 4 * Cw ^ 2) * |θ| ^ 3 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      have hc2j := binomTwoNat_le_sq hj_lt.le
      have hc2kj := binomTwoNat_le_sq (m := k - 1 - j) (k := k) (by omega)
      have hj_le : (j : ℝ) ≤ k := by exact_mod_cast hj_lt.le
      have hkj_le : ((k - 1 - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k - 1 - j ≤ k)
      have hli : ‖(lamC⁻¹) ^ (j + 1)‖ ≤ 1 := by
        rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
        exact pow_le_one₀ (inv_nonneg.mpr hlam_pos.le) hlam_inv_le1
      have h1w : ‖(1 + w) ^ (k - 1 - j)‖ ≤ (2 : ℝ) ^ k := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _)
          (by linarith [norm_add_le (1 : ℂ) w, (by simp : ‖(1 : ℂ)‖ = 1)]) _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hquad_jh : ‖1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2‖ ≤ 1 + (k : ℝ) + (k : ℝ) ^ 2 :=
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (by rw [norm_one, norm_mul, Complex.norm_natCast]))
          (by rw [norm_mul, Complex.norm_natCast, norm_pow]))).trans
          (by calc (1 + (j : ℝ) * ‖h‖) + (binomTwoNat j : ℝ) * ‖h‖ ^ 2
                ≤ (1 + (k : ℝ) * 1) + (k : ℝ) ^ 2 * 1 ^ 2 := by gcongr
              _ = 1 + (k : ℝ) + (k : ℝ) ^ 2 := by ring)
      have hrem_jh : ‖remPow j h‖ ≤ 8 * B3 * |θ| ^ 3 :=
        (norm_remPow_le j hh_le1).trans (by
          have hp : (3 : ℝ) ^ j ≤ B3 := pow_le_pow_right₀ (by norm_num) hj_lt.le
          calc (3 : ℝ) ^ j * ‖h‖ ^ 3 ≤ B3 * (2 * |θ|) ^ 3 := by gcongr
            _ = 8 * B3 * |θ| ^ 3 := by ring)
      have hrem_kw : ‖remPow (k - 1 - j) w‖ ≤ B3 * Cw ^ 3 * |θ| ^ 3 :=
        (norm_remPow_le (k - 1 - j) hw_le1).trans (by
          have hp : (3 : ℝ) ^ (k - 1 - j) ≤ B3 := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (3 : ℝ) ^ (k - 1 - j) * ‖w‖ ^ 3 ≤ B3 * (Cw * |θ|) ^ 3 := by gcongr
            _ = B3 * Cw ^ 3 * |θ| ^ 3 := by ring)
      have ht3 : ‖(j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h * w ^ 2‖ ≤
          2 * (k : ℝ) ^ 3 * Cw ^ 2 * |θ| ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
        calc (j : ℝ) * (binomTwoNat (k - 1 - j) : ℝ) * ‖h‖ * ‖w‖ ^ 2
            ≤ (k : ℝ) * (k : ℝ) ^ 2 * (2 * |θ|) * (Cw * |θ|) ^ 2 := by gcongr
          _ = 2 * (k : ℝ) ^ 3 * Cw ^ 2 * |θ| ^ 3 := by ring
      have ht4 : ‖(binomTwoNat j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h ^ 2 * w‖ ≤
          4 * (k : ℝ) ^ 3 * Cw * |θ| ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
        calc (binomTwoNat j : ℝ) * ((k - 1 - j : ℕ) : ℝ) * ‖h‖ ^ 2 * ‖w‖
            ≤ (k : ℝ) ^ 2 * (k : ℝ) * (2 * |θ|) ^ 2 * (Cw * |θ|) := by gcongr
          _ = 4 * (k : ℝ) ^ 3 * Cw * |θ| ^ 3 := by ring
      have ht5 : ‖(binomTwoNat j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h ^ 2 * w ^ 2‖ ≤
          4 * (k : ℝ) ^ 4 * Cw ^ 2 * |θ| ^ 3 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
          norm_pow, norm_pow]
        calc (binomTwoNat j : ℝ) * (binomTwoNat (k - 1 - j) : ℝ) * ‖h‖ ^ 2 * ‖w‖ ^ 2
            ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 * (2 * |θ|) ^ 2 * (Cw * |θ|) ^ 2 := by gcongr
          _ = 4 * (k : ℝ) ^ 4 * Cw ^ 2 * |θ| ^ 4 := by ring
          _ ≤ 4 * (k : ℝ) ^ 4 * Cw ^ 2 * |θ| ^ 3 := by gcongr
      rw [norm_mul]; refine (mul_le_mul_of_nonneg_right hli (norm_nonneg _)).trans ?_; rw [one_mul]
      calc ‖remPow j h * (1 + w) ^ (k - 1 - j) +
              (1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2) * remPow (k - 1 - j) w +
              (j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h * w ^ 2 +
              (binomTwoNat j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h ^ 2 * w +
              (binomTwoNat j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h ^ 2 * w ^ 2‖
          ≤ ‖remPow j h‖ * ‖(1 + w) ^ (k - 1 - j)‖ +
              ‖1 + (j : ℂ) * h + (binomTwoNat j : ℂ) * h ^ 2‖ * ‖remPow (k - 1 - j) w‖ +
              ‖(j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h * w ^ 2‖ +
              ‖(binomTwoNat j : ℂ) * ((k - 1 - j : ℕ) : ℂ) * h ^ 2 * w‖ +
              ‖(binomTwoNat j : ℂ) * (binomTwoNat (k - 1 - j) : ℂ) * h ^ 2 * w ^ 2‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                (by rw [norm_mul, norm_mul])) le_rfl)) le_rfl)) le_rfl)
        _ ≤ (8 * B3 * |θ| ^ 3) * (2 : ℝ) ^ k +
              (1 + (k : ℝ) + (k : ℝ) ^ 2) * (B3 * Cw ^ 3 * |θ| ^ 3) +
              2 * (k : ℝ) ^ 3 * Cw ^ 2 * |θ| ^ 3 + 4 * (k : ℝ) ^ 3 * Cw * |θ| ^ 3 +
              4 * (k : ℝ) ^ 4 * Cw ^ 2 * |θ| ^ 3 := by gcongr
        _ = (8 * B3 * (2 : ℝ) ^ k + (1 + (k : ℝ) + (k : ℝ) ^ 2) * B3 * Cw ^ 3 +
              2 * (k : ℝ) ^ 3 * Cw ^ 2 + 4 * (k : ℝ) ^ 3 * Cw +
              4 * (k : ℝ) ^ 4 * Cw ^ 2) * |θ| ^ 3 := by
            ring
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_j
    exact (norm_sum_le _ _).trans (hsum_j.trans_eq (by ring))
  have hSr1_le : |Sr - 1| ≤ (k : ℝ) ^ 2 := by
    have hge1 : 1 ≤ Sr :=
      (one_le_inv₀ (kbonacciBinetCoeff_mem_Ioo hk).1).mpr (kbonacciBinetCoeff_mem_Ioo hk).2.le
    have hle : Sr ≤ (k : ℝ) ^ 2 := by
      dsimp [Sr]; rw [← sum_j_add_one_inv_pow_domRoot k]
      have hsj : ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (lam⁻¹) ^ (j + 1) ≤
          ∑ _j ∈ Finset.range k, (k : ℝ) * 1 := Finset.sum_le_sum fun j hj ↦
        mul_le_mul (by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 1 ≤ k))
          (pow_le_one₀ (inv_nonneg.mpr hlam_pos.le) hlam_inv_le1) (by positivity) (by positivity)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsj; exact hsj.trans_eq (by ring)
    rw [abs_of_nonneg (by linarith)]; linarith
  have h1_sr : ‖((Sr : ℂ) - 1) * (h - (z_arg - (θ : ℂ) ^ 2 / 2))‖ ≤
      (k : ℝ) ^ 2 * (3 * |θ| ^ 3) := by
    rw [norm_mul, show (Sr : ℂ) - 1 = ((Sr - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]; gcongr
  have h2_q : ‖(Qww : ℂ) * (w ^ 2 + (C_Lek : ℂ) ^ 2 * (θ : ℂ) ^ 2)‖ ≤
      (k : ℝ) ^ 2 * (((Cw + 2 * |C_Lek|) * Cw₂ + 15 * |C_Lek| ^ 2) * |θ| ^ 3) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hQ_bound.1
  have h3_q : ‖(Qhw : ℂ) * (h * w + (C_Lek : ℂ) * (θ : ℂ) ^ 2)‖ ≤
      (k : ℝ) ^ 3 * ((2 * Cw₂ + 15 * |C_Lek|) * |θ| ^ 3) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hQ_bound.2.1
  have h4_q : ‖(Qhh : ℂ) * (h ^ 2 + (θ : ℂ) ^ 2)‖ ≤ (k : ℝ) ^ 3 * (15 * |θ| ^ 3) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hQ_bound.2.2
  have htot : Sr * ‖w - ((C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2)‖ ≤
      (Sr * C_quad) * |θ| ^ 3 := by
    rw [← show ‖(Sr : ℂ) * (w - ((C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2))‖ =
        Sr * ‖w - ((C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2)‖ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSr_pos],
      hquad_alg, show Sr * C_quad = (k : ℝ) ^ 2 * 3 +
        (k : ℝ) ^ 2 * ((Cw + 2 * |C_Lek|) * Cw₂ + 15 * |C_Lek| ^ 2) +
        (k : ℝ) ^ 3 * (2 * Cw₂ + 15 * |C_Lek|) + (k : ℝ) ^ 3 * 15 + B3 * Cw ^ 3 +
        (k : ℝ) * (8 * B3 * (2 : ℝ) ^ k + (1 + (k : ℝ) + (k : ℝ) ^ 2) * B3 * Cw ^ 3 +
          2 * (k : ℝ) ^ 3 * Cw ^ 2 + 4 * (k : ℝ) ^ 3 * Cw + 4 * (k : ℝ) ^ 4 * Cw ^ 2) by
        dsimp [C_quad]; field_simp [hSr_pos.ne']]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add h1_sr h2_q)) h3_q)) h4_q))
      hrem_k)) hsum_rem).trans_eq (by ring))
  exact le_of_mul_le_mul_left (by simpa [mul_assoc] using htot) hSr_pos

/-- Order-2 cumulant Taylor approximation of `domRootPerturbed k hk (exp(i θ)) / λ₁`
near `θ = 0`. -/
theorem domRootPerturbed_exp_taylor {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ₃ C₃ : ℝ, 0 < δ₃ ∧ δ₃ ≤ 1 ∧ 0 < C₃ ∧
      ∀ θ : ℝ, |θ| ≤ δ₃ →
        ‖domRootPerturbed k hk (Complex.exp ((θ : ℂ) * Complex.I)) /
            (kbonacciDomRoot k : ℂ) -
          Complex.exp ((kbonacciLekkerkerkerConst k : ℂ) * (θ : ℂ) * Complex.I -
            ((kbonacciVarConst k : ℂ) / 2) * (θ : ℂ) ^ 2)‖ ≤ C₃ * |θ| ^ 3 := by
  obtain ⟨δ₂, C₂, hδ₂_pos, hδ₂_half, hC₂_pos, hrel⟩ := domRootPerturbed_rel_quad hk
  set C_Lek := kbonacciLekkerkerkerConst k; set C_var := kbonacciVarConst k
  set K_exp : ℝ := |C_Lek| + |C_var| / 2 + 1; have hK_exp_pos : 0 < K_exp := by positivity
  set C₃ : ℝ := C₂ + (|C_Lek| * |C_var| + |C_var| ^ 2 / 8) + K_exp ^ 3 * Real.exp K_exp + 1
  refine ⟨δ₂, C₃, hδ₂_pos, hδ₂_half.trans (by norm_num), by positivity, fun θ hθ ↦ ?_⟩
  have hθ_le1 : |θ| ≤ 1 := by linarith [hθ.trans hδ₂_half]
  have hw_quad := hrel θ hθ; dsimp only at hw_quad
  set z_arg : ℂ := (θ : ℂ) * Complex.I
  set z_exp : ℂ := (C_Lek : ℂ) * z_arg - ((C_var : ℂ) / 2) * (θ : ℂ) ^ 2
  set β₂ : ℝ := -(C_Lek ^ 2 + C_var) / 2
  have hz_exp_norm : ‖z_exp‖ ≤ K_exp * |θ| := by
    have hθ2 : |θ| ^ 2 ≤ |θ| := by
      rw [sq]; simpa using mul_le_mul_of_nonneg_right hθ_le1 (abs_nonneg θ)
    calc ‖z_exp‖ ≤ ‖(C_Lek : ℂ) * z_arg‖ + ‖((C_var : ℂ) / 2) * (θ : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = |C_Lek| * |θ| + (|C_var| / 2) * |θ| ^ 2 := by
          simp [z_arg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ K_exp * |θ| := by dsimp [K_exp]; nlinarith [abs_nonneg C_var, abs_nonneg θ]
  have hexp_taylor : ‖Complex.exp z_exp - (1 + z_exp + z_exp ^ 2 / 2)‖ ≤
      K_exp ^ 3 * Real.exp K_exp * |θ| ^ 3 := by
    have h3 := Complex.norm_exp_sub_sum_le_norm_mul_exp z_exp 3
    rw [show (∑ m ∈ Finset.range 3, z_exp ^ m / (m.factorial : ℂ)) = 1 + z_exp + z_exp ^ 2 / 2 by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat]] at h3
    calc ‖Complex.exp z_exp - (1 + z_exp + z_exp ^ 2 / 2)‖ ≤ ‖z_exp‖ ^ 3 * Real.exp ‖z_exp‖ := h3
      _ ≤ (K_exp * |θ|) ^ 3 * Real.exp K_exp :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_exp_norm 3)
            (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg θ])) (Real.exp_pos _).le (by positivity)
      _ = K_exp ^ 3 * Real.exp K_exp * |θ| ^ 3 := by ring
  have hpoly_taylor : ‖(1 + z_exp + z_exp ^ 2 / 2) -
      (1 + (C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2)‖ ≤
      (|C_Lek| * |C_var| + |C_var| ^ 2 / 8) * |θ| ^ 3 := by
    have hz2 : z_arg ^ 2 = -(θ : ℂ) ^ 2 := by dsimp [z_arg]; rw [mul_pow, Complex.I_sq]; ring
    rw [show (1 + z_exp + z_exp ^ 2 / 2) - (1 + (C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2) =
        -((C_Lek : ℂ) * ((C_var : ℂ) / 2) * Complex.I) * (θ : ℂ) ^ 3 +
          ((C_var : ℂ) ^ 2 / 8) * (θ : ℂ) ^ 4 by
      dsimp [z_exp, β₂]; push_cast; linear_combination ((C_Lek : ℂ) ^ 2 / 2) * hz2]
    have hθ4 : |θ| ^ 4 ≤ |θ| ^ 3 := by
      rw [show |θ| ^ 4 = |θ| * |θ| ^ 3 by ring]
      simpa using mul_le_mul_of_nonneg_right hθ_le1 (pow_nonneg (abs_nonneg θ) 3)
    have h1 : |C_Lek| * (|C_var| / 2) * |θ| ^ 3 ≤ |C_Lek| * |C_var| * |θ| ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_self (abs_nonneg C_var) (by norm_num)) (abs_nonneg C_Lek))
        (pow_nonneg (abs_nonneg θ) 3)
    have h2 : (|C_var| ^ 2 / 8) * |θ| ^ 4 ≤ (|C_var| ^ 2 / 8) * |θ| ^ 3 :=
      mul_le_mul_of_nonneg_left hθ4 (by positivity)
    calc ‖-((C_Lek : ℂ) * ((C_var : ℂ) / 2) * Complex.I) * (θ : ℂ) ^ 3 +
            ((C_var : ℂ) ^ 2 / 8) * (θ : ℂ) ^ 4‖
        ≤ |C_Lek| * (|C_var| / 2) * |θ| ^ 3 + (|C_var| ^ 2 / 8) * |θ| ^ 4 :=
          (norm_add_le _ _).trans (add_le_add (by simp [Complex.norm_real, Real.norm_eq_abs])
            (by simp [Complex.norm_real, Real.norm_eq_abs]))
      _ ≤ (|C_Lek| * |C_var| + |C_var| ^ 2 / 8) * |θ| ^ 3 := by linarith
  set w : ℂ := domRootPerturbed k hk (Complex.exp z_arg) / (kbonacciDomRoot k : ℂ) - 1
  rw [show (C_Lek : ℂ) * (θ : ℂ) * Complex.I - ((C_var : ℂ) / 2) * (θ : ℂ) ^ 2 = z_exp by
    dsimp [z_exp, z_arg]; ring]
  change ‖domRootPerturbed k hk (Complex.exp z_arg) / (kbonacciDomRoot k : ℂ) -
    Complex.exp z_exp‖ ≤ C₃ * |θ| ^ 3
  rw [show domRootPerturbed k hk (Complex.exp z_arg) / (kbonacciDomRoot k : ℂ) = 1 + w by
      dsimp [w]; ring,
    show (1 + w) - Complex.exp z_exp = (w - ((C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2)) -
      ((1 + z_exp + z_exp ^ 2 / 2) - (1 + (C_Lek : ℂ) * z_arg + (β₂ : ℂ) * (θ : ℂ) ^ 2)) -
      (Complex.exp z_exp - (1 + z_exp + z_exp ^ 2 / 2)) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hw_quad hpoly_taylor)) hexp_taylor).trans ?_)
  dsimp [C₃]; nlinarith [pow_nonneg (abs_nonneg θ) 3]

end Papers.arxiv_2510_15923
end
