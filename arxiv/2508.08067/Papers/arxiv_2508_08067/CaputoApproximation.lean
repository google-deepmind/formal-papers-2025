module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Filomena Di Tommaso,
   Ilde Ferrara, "The univariate multinode Shepard method for the Caputo fractional derivatives:
   from Approximation to the solution of Bagley-Torvik equation", arXiv:2508.08067,
   https://arxiv.org/abs/2508.08067v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2508_08067.MultinodeShepard

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gauss–Jacobi Multinode Shepard Approximation of the Caputo Fractional Derivative

This module formalizes the integral representation and Gauss–Jacobi multinode Shepard quadrature
approximation of left-sided Caputo fractional derivatives anchored at $0$, polynomial reproduction
exactness of the discretized fractional differential operator, approximation error metrics, and
closed-form analytical Caputo fractional derivatives for trigonometric, half-integer power, and
exponential benchmark functions under standard Lean axioms:

1. **Caputo integral representation and multinode Shepard substitution
   (`caputoDerivOrder_zero_eq_intervalIntegral`,
   `MultinodeCovering.caputoDerivOrder_multinodeShepardOp_of_lt`,
   `MultinodeCovering.caputoDerivOrder_multinodeShepardVec_of_lt`)**: links
   `MeasureTheory.caputoDerivOrder m α 0 f x` directly to the interval integral on $[0, x]$ and
   expands $(D^\alpha \mathcal{M}_\mu[f])(x)$ in the cardinal basis $g_i^{(m)}$.
2. **Gauss–Jacobi quadrature discretization and polynomial exactness (`quadOrder`,
   `caputoQuadNode`, `MultinodeCovering.caputoCardinalQuad`,
   `MultinodeCovering.caputoShepardQuad`, `MultinodeCovering.caputoShepardVecQuad`,
   `MultinodeCovering.caputoShepardVecQuad_eval_poly`,
   `MultinodeCovering.caputoShepardQuad_eval_poly`)**: defines the quadrature order
   $N = \lceil (n - m) / 2 \rceil$, affine-mapped Jacobi nodes on $[0, x]$, and the discrete
   Caputo Shepard operator, proving exact reproduction of $D^\alpha P$ for all polynomials
   $P \in \mathbb{R}[X]$ with $\deg(P) < p$.
3. **Error metrics and analytical benchmark fractional derivatives (`pointwiseError`,
   `meanAbsError`, `MultinodeCovering.caputoPointwiseError`,
   `MultinodeCovering.caputoMeanAbsError`, `caputoDerivOrder_sin`,
   `caputoDerivOrder_rpow_nine_halves`, `hasSum_caputoDerivOrder_exp_two_mul`,
   `caputoDerivOrder_exp_two_mul`)**: formalizes pointwise and mean absolute approximation errors,
   Mittag-Leffler and power-series representations for $\sin(x)$, $x^{9/2}$, and $\mathrm{e}^{2x}$,
   and explicit non-vacuity evaluations on `unitThreeNodeCovering`.

## Main declarations

* `Papers.arxiv_2508_08067.caputoDerivOrder_zero_eq_intervalIntegral`,
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoDerivOrder_multinodeShepardOp_of_lt`,
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoDerivOrder_multinodeShepardVec_of_lt`.
* `Papers.arxiv_2508_08067.quadOrder`, `Papers.arxiv_2508_08067.caputoQuadNode`,
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoCardinalQuad`,
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoShepardQuad`,
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoShepardVecQuad`.
* `Papers.arxiv_2508_08067.MultinodeCovering.caputoShepardVecQuad_eval_poly` and
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoShepardQuad_eval_poly`: exact reproduction of
  Caputo fractional derivatives of polynomials of degree $< p$.
* `Papers.arxiv_2508_08067.pointwiseError`, `Papers.arxiv_2508_08067.meanAbsError`,
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoPointwiseError`,
  `Papers.arxiv_2508_08067.MultinodeCovering.caputoMeanAbsError`.
* `Papers.arxiv_2508_08067.caputoDerivOrder_sin`,
  `Papers.arxiv_2508_08067.caputoDerivOrder_rpow_nine_halves`,
  `Papers.arxiv_2508_08067.hasSum_caputoDerivOrder_exp_two_mul`,
  `Papers.arxiv_2508_08067.caputoDerivOrder_exp_two_mul`,
  `Papers.arxiv_2508_08067.unitThreeNodeCovering_caputoShepardQuad_id`.

## Source correspondence

`paper.tex`, Sections 1, 3, and 6.1:
* Caputo fractional derivative integral representation: `caputoDerivOrder_zero_eq_intervalIntegral`.
* Multinode Shepard Caputo integral expansion:
  `MultinodeCovering.caputoDerivOrder_multinodeShepardVec_of_lt`,
  `MultinodeCovering.caputoDerivOrder_multinodeShepardOp_of_lt`,
  `MultinodeCovering.caputoDerivOrder_multinodeShepardVec_even`,
  `MultinodeCovering.caputoDerivOrder_multinodeShepardOp_even`.
* Gauss–Jacobi quadrature discretization and polynomial
  exactness: `quadOrder`, `quadOrder_of_le`, `one_le_quadOrder_of_lt`, `sub_le_two_mul_quadOrder`,
  `caputoQuadNode`, `MultinodeCovering.caputoCardinalQuad`,
  `MultinodeCovering.caputoShepardQuad`, `MultinodeCovering.caputoShepardVecQuad`,
  `MultinodeCovering.caputoShepardQuad_eq_caputoShepardVecQuad`,
  `MultinodeCovering.caputoShepardVecQuad_eval_poly`,
  `MultinodeCovering.caputoShepardQuad_eval_poly`.
* Pointwise and mean absolute errors and Mittag-Leffler series: `pointwiseError`, `meanAbsError`,
  `MultinodeCovering.caputoPointwiseError`, `MultinodeCovering.caputoMeanAbsError`,
  `mittagLeffler_eq_tsum_div_gamma`.
* Analytical Caputo fractional derivative examples: `caputoDerivOrder_sin`,
  `caputoDerivOrder_rpow_nine_halves`,
  `hasSum_caputoDerivOrder_exp_two_mul`, `caputoDerivOrder_exp_two_mul`.

## Formalization Notes

* Section 6.1: writes
  $E^\alpha(\xi_k) = |y(\xi_k) - (D^\alpha \mathcal{M}_4[y])(\xi_k)|$ with an undifferentiated
  first term $y(\xi_k)$ instead of $(D^\alpha f)(\xi_k)$ (compare the subsection heading and the
  exact $(D^\alpha f)(x)$ formulas evaluated in Examples 1–3);
  `MultinodeCovering.caputoPointwiseError` compares `MeasureTheory.caputoDerivOrder m α 0 f`
  against `C.caputoShepardQuad 4 m α f`, while
  `unitThreeNodeCovering_literal_pointwiseError_ne_zero` and
  `MultinodeCovering.caputoPointwiseError_exp_two_mul_zero_vs_literal` record that the literal
  undifferentiated expression evaluates to $1 \ne 0$ (including on the exponential benchmark
  $f(t) = \mathrm{e}^{2t}$ at $\xi = 0$) where the exact fractional derivative error vanishes.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Polynomial Topology

namespace Papers.arxiv_2508_08067

/-! ### 1. Caputo Integral Representation and Multinode Shepard Substitution -/

/-- Interval-integral representation of the left-sided Caputo fractional derivative anchored at `0`:
for $x \ge 0$,
$(D^\alpha f)(x) = \frac{1}{\Gamma(m - \alpha)} \int_0^x (x - t)^{m - \alpha - 1} f^{(m)}(t)\,
\mathrm{d}t$. -/
theorem caputoDerivOrder_zero_eq_intervalIntegral (m : ℕ) (α : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    MeasureTheory.caputoDerivOrder m α 0 f x =
      (1 / Real.Gamma ((m : ℝ) - α)) *
        ∫ t in (0 : ℝ)..x, (x - t) ^ ((m : ℝ) - α - 1) * iteratedDeriv m f t := by
  rw [MeasureTheory.caputoDerivOrder_def, MeasureTheory.riemannLiouvilleIntegral_def,
    intervalIntegral.integral_of_le hx, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_eq_mul]
  ring

private lemma intervalIntegrable_caputoKernel_mul_of_continuous {β x : ℝ} (hβ : 0 < β)
    (hx : 0 ≤ x) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (β - 1) * g t) volume 0 x := by
  have hrl : MeasureTheory.RiemannLiouvilleIntegrable β 0 g x :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ hg.continuousOn
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hmul : IntegrableOn (fun t : ℝ ↦ Real.Gamma β *
      (((x - t) ^ (β - 1) / Real.Gamma β) • g t)) (Ioo 0 x) := hrl.const_mul (Real.Gamma β)
  have hcongr : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (β - 1) * g t) (Ioo 0 x) := by
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [smul_eq_mul]
    field_simp [hG]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mpr hcongr

namespace MultinodeCovering

section CaputoShepardIntegral

variable {n s p : ℕ} (C : MultinodeCovering n s p)

/-- Cardinal-basis integral expansion of the Caputo fractional derivative of
`MultinodeCovering.multinodeShepardVec` when `(m : ℝ) < μ`, `α < (m : ℝ)`, and `0 ≤ x`. -/
theorem caputoDerivOrder_multinodeShepardVec_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ)
    {α : ℝ} (hα : α < (m : ℝ)) (y : Fin n → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    MeasureTheory.caputoDerivOrder m α 0 (C.multinodeShepardVec μ y) x =
      (1 / Real.Gamma ((m : ℝ) - α)) *
        ∑ i : Fin n, y i *
          ∫ t in (0 : ℝ)..x,
            (x - t) ^ ((m : ℝ) - α - 1) * iteratedDeriv m (C.cardinalBasis μ i) t := by
  rw [caputoDerivOrder_zero_eq_intervalIntegral m α _ hx]
  congr 1
  have hfun : (fun t : ℝ ↦ (x - t) ^ ((m : ℝ) - α - 1) *
        iteratedDeriv m (C.multinodeShepardVec μ y) t) =
      fun t : ℝ ↦ ∑ i : Fin n, y i *
        ((x - t) ^ ((m : ℝ) - α - 1) * iteratedDeriv m (C.cardinalBasis μ i) t) := by
    ext t
    rw [C.iteratedDeriv_multinodeShepardVec_of_lt hm y t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  · intro i _
    have hcont : Continuous (iteratedDeriv m (C.cardinalBasis μ i)) :=
      (C.contDiff_cardinalBasis_of_lt hm i).continuous_iteratedDeriv m le_rfl
    exact (intervalIntegrable_caputoKernel_mul_of_continuous (sub_pos.mpr hα) hx hcont).const_mul _

/-- Cardinal-basis integral expansion of $(D^\alpha \mathcal{M}_\mu[f])(x)$ when `(m : ℝ) < μ`,
`α < (m : ℝ)`, and `0 ≤ x`. -/
theorem caputoDerivOrder_multinodeShepardOp_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ)
    {α : ℝ} (hα : α < (m : ℝ)) (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    MeasureTheory.caputoDerivOrder m α 0 (C.multinodeShepardOp μ f) x =
      (1 / Real.Gamma ((m : ℝ) - α)) *
        ∑ i : Fin n, f (C.nodes i) *
          ∫ t in (0 : ℝ)..x,
            (x - t) ^ ((m : ℝ) - α - 1) * iteratedDeriv m (C.cardinalBasis μ i) t := by
  rw [show C.multinodeShepardOp μ f = C.multinodeShepardVec μ (fun i ↦ f (C.nodes i)) from
    funext (C.multinodeShepardOp_eq_multinodeShepardVec μ f)]
  exact C.caputoDerivOrder_multinodeShepardVec_of_lt hm hα _ hx

/-- Cardinal-basis integral expansion of the Caputo fractional derivative of
`MultinodeCovering.multinodeShepardVec` for even $\mu = 2q \ge 2$, valid for all $m \in \mathbb{N}$
with $\alpha < m$ and $0 \le x$. -/
theorem caputoDerivOrder_multinodeShepardVec_even {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    {α : ℝ} (hα : α < (m : ℝ)) (y : Fin n → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    MeasureTheory.caputoDerivOrder m α 0 (C.multinodeShepardVec ((2 * q : ℕ) : ℝ) y) x =
      (1 / Real.Gamma ((m : ℝ) - α)) *
        ∑ i : Fin n, y i *
          ∫ t in (0 : ℝ)..x,
            (x - t) ^ ((m : ℝ) - α - 1) *
              iteratedDeriv m (C.cardinalBasis ((2 * q : ℕ) : ℝ) i) t := by
  rw [caputoDerivOrder_zero_eq_intervalIntegral m α _ hx]
  congr 1
  have hfun : (fun t : ℝ ↦ (x - t) ^ ((m : ℝ) - α - 1) *
        iteratedDeriv m (C.multinodeShepardVec ((2 * q : ℕ) : ℝ) y) t) =
      fun t : ℝ ↦ ∑ i : Fin n, y i *
        ((x - t) ^ ((m : ℝ) - α - 1) *
          iteratedDeriv m (C.cardinalBasis ((2 * q : ℕ) : ℝ) i) t) := by
    ext t
    rw [C.iteratedDeriv_multinodeShepardVec_even hq m y t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  · intro i _
    have hcont : Continuous (iteratedDeriv m (C.cardinalBasis ((2 * q : ℕ) : ℝ) i)) :=
      (C.contDiff_cardinalBasis_even hq i).continuous_iteratedDeriv m (by simp)
    exact (intervalIntegrable_caputoKernel_mul_of_continuous (sub_pos.mpr hα) hx hcont).const_mul _

/-- Cardinal-basis integral expansion of $(D^\alpha \mathcal{M}_{2q}[f])(x)$ for even
$\mu = 2q \ge 2$, valid for all $m \in \mathbb{N}$ with $\alpha < m$ and $0 \le x$. -/
theorem caputoDerivOrder_multinodeShepardOp_even {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    {α : ℝ} (hα : α < (m : ℝ)) (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    MeasureTheory.caputoDerivOrder m α 0 (C.multinodeShepardOp ((2 * q : ℕ) : ℝ) f) x =
      (1 / Real.Gamma ((m : ℝ) - α)) *
        ∑ i : Fin n, f (C.nodes i) *
          ∫ t in (0 : ℝ)..x,
            (x - t) ^ ((m : ℝ) - α - 1) *
              iteratedDeriv m (C.cardinalBasis ((2 * q : ℕ) : ℝ) i) t := by
  rw [show C.multinodeShepardOp ((2 * q : ℕ) : ℝ) f =
      C.multinodeShepardVec ((2 * q : ℕ) : ℝ) (fun i ↦ f (C.nodes i)) from
    funext (C.multinodeShepardOp_eq_multinodeShepardVec _ f)]
  exact C.caputoDerivOrder_multinodeShepardVec_even hq m hα _ hx

end CaputoShepardIntegral

end MultinodeCovering

/-! ### 2. Gauss–Jacobi Quadrature Approximation and Polynomial Exactness -/

/-- Gauss–Jacobi quadrature order $N = \lceil (n - m) / 2 \rceil$ associated with `n` global
interpolation nodes and derivative ceiling `m`. -/
@[expose] noncomputable def quadOrder (n m : ℕ) : ℕ :=
  Nat.ceil (((n : ℝ) - (m : ℝ)) / 2)

theorem quadOrder_def (n m : ℕ) :
    quadOrder n m = Nat.ceil (((n : ℝ) - (m : ℝ)) / 2) := rfl

/-- When `n ≤ m`, the quadrature order `quadOrder n m` vanishes. -/
theorem quadOrder_of_le {n m : ℕ} (h : n ≤ m) : quadOrder n m = 0 := by
  rw [quadOrder_def, Nat.ceil_eq_zero]
  have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
  linarith

/-- When `m < n`, the quadrature order satisfies `1 ≤ quadOrder n m`. -/
theorem one_le_quadOrder_of_lt {n m : ℕ} (h : m < n) : 1 ≤ quadOrder n m := by
  rw [quadOrder_def]
  have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr h
  exact Nat.ceil_pos.mpr (by linarith)

/-- Degree-capacity bound `n - m ≤ 2 * quadOrder n m` for `n`-node, ceiling-`m` quadrature. -/
theorem sub_le_two_mul_quadOrder (n m : ℕ) : n - m ≤ 2 * quadOrder n m := by
  rcases le_or_gt n m with hle | hlt
  · simp [Nat.sub_eq_zero_of_le hle]
  · have hceil : ((n : ℝ) - (m : ℝ)) / 2 ≤ (quadOrder n m : ℝ) :=
      Nat.le_ceil (((n : ℝ) - (m : ℝ)) / 2)
    have hcast : ((n - m : ℕ) : ℝ) ≤ ((2 * quadOrder n m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact Nat.cast_le.mp hcast

/-- Arithmetic formula `quadOrder n m = (n - m + 1) / 2` in natural-number division. -/
theorem quadOrder_eq_div (n m : ℕ) : quadOrder n m = (n - m + 1) / 2 := by
  rcases le_or_gt n m with hle | hlt
  · rw [quadOrder_of_le hle, Nat.sub_eq_zero_of_le hle]
  · rw [quadOrder_def]
    refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le]
      have hdiv : 2 * ((n - m + 1) / 2) ≥ n - m := by omega
      have hcast : ((n - m : ℕ) : ℝ) ≤ (2 : ℝ) * (((n - m + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [Nat.cast_sub hlt.le] at hcast
      linarith
    · have hlt_ceil : (((n - m + 1) / 2 - 1 : ℕ) : ℝ) < (((n : ℝ) - (m : ℝ)) / 2) := by
        have hpos : 1 ≤ (n - m + 1) / 2 := by omega
        have hmul : 2 * ((n - m + 1) / 2 - 1) < n - m := by omega
        have hcast : (2 : ℝ) * (((n - m + 1) / 2 - 1 : ℕ) : ℝ) < ((n - m : ℕ) : ℝ) := by
          exact_mod_cast hmul
        rw [Nat.cast_sub hlt.le] at hcast
        linarith
      have hle' := Nat.lt_ceil.mpr hlt_ceil
      omega

/-- Affine-mapped Gauss–Jacobi quadrature evaluation point
$\frac{x}{2}\, x_k^{(m - \alpha - 1, 0)} + \frac{x}{2}$ on $[0, x]$. -/
@[expose] noncomputable def caputoQuadNode (x : ℝ) (N m : ℕ) (α : ℝ) (k : Fin N) : ℝ :=
  (x / 2) * Polynomial.jacobiZero ((m : ℝ) - α - 1) 0 N k + x / 2

theorem caputoQuadNode_def (x : ℝ) (N m : ℕ) (α : ℝ) (k : Fin N) :
    caputoQuadNode x N m α k =
      (x / 2) * Polynomial.jacobiZero ((m : ℝ) - α - 1) 0 N k + x / 2 := rfl

@[simp, grind =]
theorem caputoQuadNode_zero (N m : ℕ) (α : ℝ) (k : Fin N) :
    caputoQuadNode 0 N m α k = 0 := by
  simp [caputoQuadNode_def]

/-- For $x > 0$ and $\alpha < m$, every mapped Gauss–Jacobi node `caputoQuadNode x N m α k` lies
strictly inside $(0, x)$. -/
theorem caputoQuadNode_mem_Ioo {x : ℝ} (hx : 0 < x) {N m : ℕ} {α : ℝ} (hα : α < (m : ℝ))
    (k : Fin N) :
    caputoQuadNode x N m α k ∈ Ioo 0 x := by
  have hz := Polynomial.jacobiZero_mem_Ioo (α := (m : ℝ) - α - 1) (β := 0) (by linarith)
    (by norm_num) N k
  rw [caputoQuadNode_def]
  constructor <;> nlinarith [hz.1, hz.2]

/-- Strict monotonicity of `caputoQuadNode x N m α` in the quadrature index `k` when $x > 0$ and
$\alpha < m$. -/
theorem strictMono_caputoQuadNode {x : ℝ} (hx : 0 < x) {N m : ℕ} {α : ℝ} (hα : α < (m : ℝ)) :
    StrictMono (caputoQuadNode x N m α) := by
  intro j k hjk
  have hz := Polynomial.strictMono_jacobiZero (α := (m : ℝ) - α - 1) (β := 0) (by linarith)
    (by norm_num) N hjk
  rw [caputoQuadNode_def, caputoQuadNode_def]
  nlinarith

private lemma iteratedDeriv_eval_poly :
    ∀ (m : ℕ) (P : ℝ[X]) (x : ℝ),
      iteratedDeriv m (fun t : ℝ ↦ P.eval t) x = (Polynomial.derivative^[m] P).eval x
  | 0, P, x => by simp
  | m + 1, P, x => by
    rw [iteratedDeriv_succ',
      show deriv (fun t : ℝ ↦ P.eval t) = fun t ↦ P.derivative.eval t from funext fun _ ↦ P.deriv,
      iteratedDeriv_eval_poly m P.derivative x, Function.iterate_succ_apply]

private lemma natDegree_iterate_derivative_le :
    ∀ (m : ℕ) (P : ℝ[X]), (Polynomial.derivative^[m] P).natDegree ≤ P.natDegree - m
  | 0, P => by simp
  | m + 1, P => by
    rw [Function.iterate_succ_apply]
    exact (natDegree_iterate_derivative_le m P.derivative).trans
      (by have h := P.natDegree_derivative_le; omega)

private lemma iterate_derivative_eq_zero_of_natDegree_lt :
    ∀ {m : ℕ} {P : ℝ[X]}, P.natDegree < m → Polynomial.derivative^[m] P = 0
  | 0, _, h => by omega
  | m + 1, P, h => by
    rw [Function.iterate_succ_apply]
    rcases eq_or_ne P.natDegree 0 with h0 | hpos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      exact Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, map_zero]) m
    · refine iterate_derivative_eq_zero_of_natDegree_lt ?_
      have hd := P.natDegree_derivative_le
      omega

namespace MultinodeCovering

section CaputoQuadrature

variable {n s p : ℕ} (C : MultinodeCovering n s p)

/-- Gauss–Jacobi quadrature approximation of the Caputo fractional derivative of the `i`-th
cardinal basis function $g_i$ of covering `C`. -/
@[expose] noncomputable def caputoCardinalQuad (μ : ℝ) (m : ℕ) (α : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  (1 / Real.Gamma ((m : ℝ) - α)) * (x / 2) ^ ((m : ℝ) - α) *
    ∑ k : Fin (quadOrder n m),
      Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
        iteratedDeriv m (C.cardinalBasis μ i) (caputoQuadNode x (quadOrder n m) m α k)

theorem caputoCardinalQuad_def (μ : ℝ) (m : ℕ) (α : ℝ) (i : Fin n) (x : ℝ) :
    C.caputoCardinalQuad μ m α i x =
      (1 / Real.Gamma ((m : ℝ) - α)) * (x / 2) ^ ((m : ℝ) - α) *
        ∑ k : Fin (quadOrder n m),
          Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
            iteratedDeriv m (C.cardinalBasis μ i)
              (caputoQuadNode x (quadOrder n m) m α k) := rfl

/-- Gauss–Jacobi multinode Shepard approximation operator for the Caputo fractional derivative of
order `α` with integer ceiling `m` and smoothness exponent `μ`. -/
@[expose] noncomputable def caputoShepardQuad (μ : ℝ) (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / Real.Gamma ((m : ℝ) - α)) * (x / 2) ^ ((m : ℝ) - α) *
    ∑ i : Fin n, ∑ k : Fin (quadOrder n m),
      Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
        iteratedDeriv m (C.cardinalBasis μ i) (caputoQuadNode x (quadOrder n m) m α k) *
        f (C.nodes i)

theorem caputoShepardQuad_def (μ : ℝ) (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    C.caputoShepardQuad μ m α f x =
      (1 / Real.Gamma ((m : ℝ) - α)) * (x / 2) ^ ((m : ℝ) - α) *
        ∑ i : Fin n, ∑ k : Fin (quadOrder n m),
          Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
            iteratedDeriv m (C.cardinalBasis μ i) (caputoQuadNode x (quadOrder n m) m α k) *
            f (C.nodes i) := rfl

/-- Nodal-vector form of the Gauss–Jacobi multinode Shepard Caputo fractional derivative operator:
$\sum_{i=1}^n \widetilde{D}^\alpha g_i(x)\, y_i$. -/
@[expose] noncomputable def caputoShepardVecQuad (μ : ℝ) (m : ℕ) (α : ℝ) (y : Fin n → ℝ)
    (x : ℝ) : ℝ :=
  ∑ i : Fin n, C.caputoCardinalQuad μ m α i x * y i

theorem caputoShepardVecQuad_def (μ : ℝ) (m : ℕ) (α : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    C.caputoShepardVecQuad μ m α y x = ∑ i : Fin n, C.caputoCardinalQuad μ m α i x * y i := rfl

/-- Agreement between `MultinodeCovering.caputoShepardQuad` and
`MultinodeCovering.caputoShepardVecQuad` on sampled nodal values `i ↦ f (C.nodes i)`. -/
theorem caputoShepardQuad_eq_caputoShepardVecQuad (μ : ℝ) (m : ℕ) (α : ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    C.caputoShepardQuad μ m α f x = C.caputoShepardVecQuad μ m α (fun i ↦ f (C.nodes i)) x := by
  rw [caputoShepardQuad_def, caputoShepardVecQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [caputoCardinalQuad_def]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Nodal congruence between `caputoShepardQuad` and `caputoShepardVecQuad` when `f` agrees with
`y` at all global nodes `C.nodes i`. -/
theorem caputoShepardQuad_congr_nodes (μ : ℝ) (m : ℕ) (α : ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ i : Fin n, f (C.nodes i) = y i) (x : ℝ) :
    C.caputoShepardQuad μ m α f x = C.caputoShepardVecQuad μ m α y x := by
  rw [C.caputoShepardQuad_eq_caputoShepardVecQuad]
  congr 1
  exact funext hf

/-- Applying `caputoShepardQuad` to `C.multinodeShepardVec μ y` recovers `caputoShepardVecQuad`
whenever `0 < μ`. -/
theorem caputoShepardQuad_multinodeShepardVec {μ : ℝ} (hμ : 0 < μ) (m : ℕ) (α : ℝ)
    (y : Fin n → ℝ) (x : ℝ) :
    C.caputoShepardQuad μ m α (C.multinodeShepardVec μ y) x =
      C.caputoShepardVecQuad μ m α y x :=
  C.caputoShepardQuad_congr_nodes μ m α (fun i ↦ C.multinodeShepardVec_node hμ y i) x

/-- Vanishing of `caputoCardinalQuad` at the initial point `x = 0` when `α < (m : ℝ)`. -/
theorem caputoCardinalQuad_at_zero (μ : ℝ) {m : ℕ} {α : ℝ} (hα : α < (m : ℝ)) (i : Fin n) :
    C.caputoCardinalQuad μ m α i 0 = 0 := by
  rw [caputoCardinalQuad_def, zero_div, Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero, zero_mul]

/-- Vanishing of `caputoShepardVecQuad` at `x = 0` when `α < (m : ℝ)`. -/
theorem caputoShepardVecQuad_at_zero (μ : ℝ) {m : ℕ} {α : ℝ} (hα : α < (m : ℝ))
    (y : Fin n → ℝ) :
    C.caputoShepardVecQuad μ m α y 0 = 0 := by
  rw [caputoShepardVecQuad_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [C.caputoCardinalQuad_at_zero μ hα i, zero_mul]

/-- Vanishing of `caputoShepardQuad` at `x = 0` when `α < (m : ℝ)`. -/
theorem caputoShepardQuad_at_zero (μ : ℝ) {m : ℕ} {α : ℝ} (hα : α < (m : ℝ)) (f : ℝ → ℝ) :
    C.caputoShepardQuad μ m α f 0 = 0 := by
  rw [C.caputoShepardQuad_eq_caputoShepardVecQuad, C.caputoShepardVecQuad_at_zero μ hα]

@[simp, grind =]
theorem caputoShepardVecQuad_zero (μ : ℝ) (m : ℕ) (α : ℝ) (x : ℝ) :
    C.caputoShepardVecQuad μ m α 0 x = 0 := by
  simp [caputoShepardVecQuad_def]

/-- Additivity of `caputoShepardVecQuad` in the nodal vector `y`. -/
theorem caputoShepardVecQuad_add (μ : ℝ) (m : ℕ) (α : ℝ) (y₁ y₂ : Fin n → ℝ) (x : ℝ) :
    C.caputoShepardVecQuad μ m α (y₁ + y₂) x =
      C.caputoShepardVecQuad μ m α y₁ x + C.caputoShepardVecQuad μ m α y₂ x := by
  simp only [caputoShepardVecQuad_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `caputoShepardVecQuad` in the nodal vector `y`. -/
theorem caputoShepardVecQuad_sub (μ : ℝ) (m : ℕ) (α : ℝ) (y₁ y₂ : Fin n → ℝ) (x : ℝ) :
    C.caputoShepardVecQuad μ m α (y₁ - y₂) x =
      C.caputoShepardVecQuad μ m α y₁ x - C.caputoShepardVecQuad μ m α y₂ x := by
  simp only [caputoShepardVecQuad_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar-multiplication homogeneity of `caputoShepardVecQuad` in the nodal vector `y`. -/
theorem caputoShepardVecQuad_smul (μ : ℝ) (m : ℕ) (α c : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    C.caputoShepardVecQuad μ m α (c • y) x = c * C.caputoShepardVecQuad μ m α y x := by
  rw [caputoShepardVecQuad_def, caputoShepardVecQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma caputoPolyQuad_eq_caputoDerivOrder (hn : 1 ≤ n) {μ : ℝ} {m : ℕ} {α : ℝ}
    (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.degree < p) {x : ℝ} (hx : 0 ≤ x)
    (hsum : ∀ t : ℝ,
      ∑ i : Fin n, iteratedDeriv m (C.cardinalBasis μ i) t * P.eval (C.nodes i) =
        iteratedDeriv m (fun s ↦ P.eval s) t) :
    C.caputoShepardVecQuad μ m α (fun i ↦ P.eval (C.nodes i)) x =
      MeasureTheory.caputoDerivOrder m α 0 (fun t ↦ P.eval t) x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [C.caputoShepardVecQuad_at_zero μ hα, MeasureTheory.caputoDerivOrder_same]
  · set R : ℝ[X] := Polynomial.derivative^[m] P
    have hlhs : C.caputoShepardVecQuad μ m α (fun i ↦ P.eval (C.nodes i)) x =
        (1 / Real.Gamma ((m : ℝ) - α)) * ((x / 2) ^ ((m : ℝ) - α) *
          ∑ k : Fin (quadOrder n m),
            Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
              R.eval (caputoQuadNode x (quadOrder n m) m α k)) := by
      rw [← C.caputoShepardQuad_eq_caputoShepardVecQuad μ m α (fun t ↦ P.eval t) x,
        caputoShepardQuad_def, mul_assoc]
      congr 1
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (∑ i : Fin n,
            Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
              iteratedDeriv m (C.cardinalBasis μ i) (caputoQuadNode x (quadOrder n m) m α k) *
              P.eval (C.nodes i)) =
          Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
            ∑ i : Fin n,
              iteratedDeriv m (C.cardinalBasis μ i) (caputoQuadNode x (quadOrder n m) m α k) *
                P.eval (C.nodes i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hk, hsum, iteratedDeriv_eval_poly]
    rw [hlhs, caputoDerivOrder_zero_eq_intervalIntegral m α _ hx]
    congr 1
    have hrhs_poly : (∫ t in (0 : ℝ)..x,
          (x - t) ^ ((m : ℝ) - α - 1) * iteratedDeriv m (fun s ↦ P.eval s) t) =
        ∫ t in (0 : ℝ)..x, (x - t) ^ ((m : ℝ) - α - 1) * R.eval t :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [iteratedDeriv_eval_poly]
    rw [hrhs_poly]
    rcases eq_or_ne P 0 with rfl | hP0
    · have hR0 : R = 0 := by
        dsimp only [R]
        clear * -
        induction m with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
      simp [hR0]
    · rcases lt_or_ge P.natDegree m with hdeg_lt | hdeg_ge
      · have hR0 : R = 0 := iterate_derivative_eq_zero_of_natDegree_lt hdeg_lt
        simp [hR0]
      · have hPnat : P.natDegree < p := by
          rwa [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt] at hP
        have hpn : p ≤ n := C.stencilSize_le_nodes hn
        have hRdeg : R.natDegree < 2 * quadOrder n m := by
          have h1 : R.natDegree ≤ P.natDegree - m := natDegree_iterate_derivative_le m P
          have h2 : n - m ≤ 2 * quadOrder n m := sub_le_two_mul_quadOrder n m
          omega
        let L : ℝ[X] := Polynomial.C (x / 2) * Polynomial.X + Polynomial.C (x / 2)
        have hLdeg : L.natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simpa using Polynomial.natDegree_mul_le (p := Polynomial.C (x / 2)) (q := Polynomial.X)
        let Q : ℝ[X] := R.comp L
        have hQdeg : Q.natDegree < 2 * quadOrder n m := by
          calc Q.natDegree ≤ R.natDegree * L.natDegree := Polynomial.natDegree_comp_le
            _ ≤ R.natDegree * 1 := Nat.mul_le_mul_left _ hLdeg
            _ < 2 * quadOrder n m := by omega
        have hquad := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
          (α := (m : ℝ) - α - 1) (β := 0) (n := quadOrder n m) (p := Q)
          (by linarith) (by norm_num) hQdeg
        have hsum_eq : (∑ k : Fin (quadOrder n m),
              Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
                R.eval (caputoQuadNode x (quadOrder n m) m α k)) =
            ∑ k : Fin (quadOrder n m),
              Polynomial.gaussJacobiWeight ((m : ℝ) - α - 1) 0 (quadOrder n m) k *
                Q.eval (Polynomial.jacobiZero ((m : ℝ) - α - 1) 0 (quadOrder n m) k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Q, L, Polynomial.eval_comp, caputoQuadNode_def]
        rw [hsum_eq, ← hquad]
        set β : ℝ := (m : ℝ) - α
        have h2 : 0 < x / 2 := half_pos hx_pos
        have hrpow_split : (x / 2) ^ β = (x / 2) * (x / 2) ^ (β - 1) := by
          rw [Real.rpow_sub_one h2.ne' β]
          field_simp [h2.ne']
        rw [hrpow_split, mul_assoc, ← intervalIntegral.integral_const_mul]
        have hint_congr : (∫ s in (-1 : ℝ)..1,
              (x / 2) ^ (β - 1) * (Polynomial.jacobiWeight (β - 1) 0 s * Q.eval s)) =
            ∫ s in (-1 : ℝ)..1,
              (x - ((x / 2) * s + x / 2)) ^ (β - 1) * R.eval ((x / 2) * s + x / 2) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
          have hsub_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
          have hxt : x - ((x / 2) * s + x / 2) = (x / 2) * (1 - s) := by ring
          simp only [Polynomial.jacobiWeight_def, Real.rpow_zero, mul_one, Q, L,
            Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, hxt, Real.mul_rpow h2.le hsub_nn, mul_assoc]
        rw [hint_congr]
        have hcomp := intervalIntegral.smul_integral_comp_mul_add
          (f := fun t ↦ (x - t) ^ (β - 1) * R.eval t) (a := (-1 : ℝ)) (b := 1) (x / 2) (x / 2)
        rw [smul_eq_mul, show x / 2 * (-1 : ℝ) + x / 2 = 0 by ring,
          show x / 2 * (1 : ℝ) + x / 2 = x by ring] at hcomp
        exact hcomp

/-- **Polynomial exactness of `MultinodeCovering.caputoShepardVecQuad`**: for `1 ≤ n`,
`(m : ℝ) < μ`, `α < (m : ℝ)`, `0 ≤ x`, and any polynomial $P \in \mathbb{R}[X]$ with
$\deg(P) < p$, the discrete Gauss–Jacobi Caputo Shepard operator reproduces the exact Caputo
fractional derivative of $P$ at $x$. -/
theorem caputoShepardVecQuad_eval_poly (hn : 1 ≤ n) {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ)
    {α : ℝ} (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.degree < p) {x : ℝ} (hx : 0 ≤ x) :
    C.caputoShepardVecQuad μ m α (fun i ↦ P.eval (C.nodes i)) x =
      MeasureTheory.caputoDerivOrder m α 0 (fun t ↦ P.eval t) x :=
  C.caputoPolyQuad_eq_caputoDerivOrder hn hα hP hx
    (C.sum_iteratedDeriv_cardinalBasis_mul_eval_poly hn hm hP)

/-- **Polynomial exactness of `MultinodeCovering.caputoShepardQuad`**: for `1 ≤ n`,
`(m : ℝ) < μ`, `α < (m : ℝ)`, `0 ≤ x`, and any polynomial $P \in \mathbb{R}[X]$ with
$\deg(P) < p$, $(D^\alpha \mathcal{M}_\mu[P])(x)$ computed via Gauss–Jacobi quadrature of order
$N = \lceil (n - m) / 2 \rceil$ equals $(D^\alpha P)(x)$. -/
theorem caputoShepardQuad_eval_poly (hn : 1 ≤ n) {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ)
    {α : ℝ} (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.degree < p) {x : ℝ} (hx : 0 ≤ x) :
    C.caputoShepardQuad μ m α (fun t ↦ P.eval t) x =
      MeasureTheory.caputoDerivOrder m α 0 (fun t ↦ P.eval t) x := by
  rw [C.caputoShepardQuad_eq_caputoShepardVecQuad]
  exact C.caputoShepardVecQuad_eval_poly hn hm hα hP hx

/-- Polynomial exactness of `caputoShepardVecQuad` phrased via `P.natDegree ≤ p - 1`. -/
theorem caputoShepardVecQuad_eval_poly_of_natDegree_le (hn : 1 ≤ n) {μ : ℝ} {m : ℕ}
    (hm : (m : ℝ) < μ) {α : ℝ} (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.natDegree ≤ p - 1)
    {x : ℝ} (hx : 0 ≤ x) :
    C.caputoShepardVecQuad μ m α (fun i ↦ P.eval (C.nodes i)) x =
      MeasureTheory.caputoDerivOrder m α 0 (fun t ↦ P.eval t) x := by
  have hp1 : 1 ≤ p := C.one_le_stencilSize_of_pos hn
  have hdeg : P.degree < p := by
    rcases eq_or_ne P 0 with rfl | hP0
    · simp
    · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]; omega
  exact C.caputoShepardVecQuad_eval_poly hn hm hα hdeg hx

/-- Polynomial exactness of `caputoShepardQuad` phrased via `P.natDegree ≤ p - 1`. -/
theorem caputoShepardQuad_eval_poly_of_natDegree_le (hn : 1 ≤ n) {μ : ℝ} {m : ℕ}
    (hm : (m : ℝ) < μ) {α : ℝ} (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.natDegree ≤ p - 1)
    {x : ℝ} (hx : 0 ≤ x) :
    C.caputoShepardQuad μ m α (fun t ↦ P.eval t) x =
      MeasureTheory.caputoDerivOrder m α 0 (fun t ↦ P.eval t) x := by
  rw [C.caputoShepardQuad_eq_caputoShepardVecQuad]
  exact C.caputoShepardVecQuad_eval_poly_of_natDegree_le hn hm hα hP hx

/-- Even-exponent polynomial exactness of `caputoShepardVecQuad` for $\mu = 2q \ge 2$, valid for
all $m \in \mathbb{N}$ with $\alpha < m$, $\deg(P) < p$, and $0 \le x$. -/
theorem caputoShepardVecQuad_even_eval_poly (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    {α : ℝ} (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.degree < p) {x : ℝ} (hx : 0 ≤ x) :
    C.caputoShepardVecQuad ((2 * q : ℕ) : ℝ) m α (fun i ↦ P.eval (C.nodes i)) x =
      MeasureTheory.caputoDerivOrder m α 0 (fun t ↦ P.eval t) x := by
  have hμ : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by positivity
  refine C.caputoPolyQuad_eq_caputoDerivOrder hn hα hP hx fun t ↦ ?_
  rw [← C.iteratedDeriv_multinodeShepardOp_even hq m (fun s ↦ P.eval s) t,
    C.multinodeShepardOp_eval_poly_eq hn hμ hP]

/-- Even-exponent polynomial exactness of `caputoShepardQuad` for $\mu = 2q \ge 2$, valid for all
$m \in \mathbb{N}$ with $\alpha < m$, $\deg(P) < p$, and $0 \le x$. -/
theorem caputoShepardQuad_even_eval_poly (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    {α : ℝ} (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.degree < p) {x : ℝ} (hx : 0 ≤ x) :
    C.caputoShepardQuad ((2 * q : ℕ) : ℝ) m α (fun t ↦ P.eval t) x =
      MeasureTheory.caputoDerivOrder m α 0 (fun t ↦ P.eval t) x := by
  rw [C.caputoShepardQuad_eq_caputoShepardVecQuad]
  exact C.caputoShepardVecQuad_even_eval_poly hn hq m hα hP hx

end CaputoQuadrature

end MultinodeCovering

/-! ### 3. Pointwise and Mean Absolute Error Metrics and Analytical Caputo Derivatives -/

/-- Pointwise absolute approximation error $|\mathrm{exact}(\xi) - \mathrm{approx}(\xi)|$ at an
evaluation point $\xi \in \mathbb{R}$. -/
@[expose] def pointwiseError (exact approx : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  |exact ξ - approx ξ|

theorem pointwiseError_def (exact approx : ℝ → ℝ) (ξ : ℝ) :
    pointwiseError exact approx ξ = |exact ξ - approx ξ| := rfl

@[simp, grind =]
theorem pointwiseError_self (f : ℝ → ℝ) (ξ : ℝ) : pointwiseError f f ξ = 0 := by
  simp [pointwiseError_def]

/-- Symmetry of `pointwiseError` in its two function arguments. -/
theorem pointwiseError_comm (f g : ℝ → ℝ) (ξ : ℝ) :
    pointwiseError f g ξ = pointwiseError g f ξ :=
  abs_sub_comm (f ξ) (g ξ)

/-- Nonnegativity of `pointwiseError`. -/
theorem pointwiseError_nonneg (exact approx : ℝ → ℝ) (ξ : ℝ) :
    0 ≤ pointwiseError exact approx ξ :=
  abs_nonneg _

/-- Mean absolute approximation error $\frac{1}{N} \sum_{k=1}^N |\mathrm{exact}(\xi_k) -
\mathrm{approx}(\xi_k)|$ over `N` evaluation points. -/
@[expose] noncomputable def meanAbsError {N : ℕ} (exact approx : ℝ → ℝ) (ξ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, pointwiseError exact approx (ξ k)

theorem meanAbsError_def {N : ℕ} (exact approx : ℝ → ℝ) (ξ : Fin N → ℝ) :
    meanAbsError exact approx ξ =
      (1 / (N : ℝ)) * ∑ k : Fin N, pointwiseError exact approx (ξ k) := rfl

@[simp, grind =]
theorem meanAbsError_self {N : ℕ} (f : ℝ → ℝ) (ξ : Fin N → ℝ) :
    meanAbsError f f ξ = 0 := by
  simp [meanAbsError_def]

/-- Symmetry of `meanAbsError` in its two function arguments. -/
theorem meanAbsError_comm {N : ℕ} (f g : ℝ → ℝ) (ξ : Fin N → ℝ) :
    meanAbsError f g ξ = meanAbsError g f ξ := by
  simp only [meanAbsError_def, pointwiseError_comm]

/-- Nonnegativity of `meanAbsError`. -/
theorem meanAbsError_nonneg {N : ℕ} (exact approx : ℝ → ℝ) (ξ : Fin N → ℝ) :
    0 ≤ meanAbsError exact approx ξ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ pointwiseError_nonneg exact approx (ξ k))

namespace MultinodeCovering

section ErrorMetrics

variable {n s p : ℕ} (C : MultinodeCovering n s p)

/-- Pointwise absolute Caputo fractional derivative approximation error
$|(D^\alpha f)(\xi) - \widetilde{D}^\alpha \mathcal{M}_4[f](\xi)|$ at smoothness exponent
$\mu = 4$. -/
@[expose] noncomputable def caputoPointwiseError (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  pointwiseError (MeasureTheory.caputoDerivOrder m α 0 f) (C.caputoShepardQuad 4 m α f) ξ

theorem caputoPointwiseError_def (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    C.caputoPointwiseError m α f ξ =
      pointwiseError (MeasureTheory.caputoDerivOrder m α 0 f) (C.caputoShepardQuad 4 m α f) ξ :=
  rfl

/-- Mean absolute Caputo fractional derivative approximation error at smoothness exponent
$\mu = 4$ over evaluation points `ξ : Fin N → ℝ`. -/
@[expose] noncomputable def caputoMeanAbsError {N : ℕ} (m : ℕ) (α : ℝ) (f : ℝ → ℝ)
    (ξ : Fin N → ℝ) : ℝ :=
  meanAbsError (MeasureTheory.caputoDerivOrder m α 0 f) (C.caputoShepardQuad 4 m α f) ξ

theorem caputoMeanAbsError_def {N : ℕ} (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (ξ : Fin N → ℝ) :
    C.caputoMeanAbsError m α f ξ =
      meanAbsError (MeasureTheory.caputoDerivOrder m α 0 f) (C.caputoShepardQuad 4 m α f) ξ :=
  rfl

/-- Exact vanishing of `caputoPointwiseError` on any polynomial $P \in \mathbb{R}[X]$ with
$\deg(P) < p$ for `1 ≤ n`, `α < (m : ℝ)`, and `0 ≤ ξ`. -/
theorem caputoPointwiseError_eval_poly_eq_zero (hn : 1 ≤ n) (m : ℕ) {α : ℝ} (hα : α < (m : ℝ))
    {P : ℝ[X]} (hP : P.degree < p) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    C.caputoPointwiseError m α (fun t ↦ P.eval t) ξ = 0 := by
  rw [caputoPointwiseError_def, pointwiseError_def,
    show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num,
    C.caputoShepardQuad_even_eval_poly hn (by omega) m hα hP hξ, sub_self, abs_zero]

/-- Exact vanishing of `caputoMeanAbsError` on any polynomial $P \in \mathbb{R}[X]$ with
$\deg(P) < p$ for `1 ≤ n`, `α < (m : ℝ)`, and nonnegative evaluation grid `0 ≤ ξ k`. -/
theorem caputoMeanAbsError_eval_poly_eq_zero {N : ℕ} (hn : 1 ≤ n) (m : ℕ) {α : ℝ}
    (hα : α < (m : ℝ)) {P : ℝ[X]} (hP : P.degree < p) {ξ : Fin N → ℝ}
    (hξ : ∀ k : Fin N, 0 ≤ ξ k) :
    C.caputoMeanAbsError m α (fun t ↦ P.eval t) ξ = 0 := by
  rw [caputoMeanAbsError_def, meanAbsError_def, Finset.sum_eq_zero (fun k _ ↦ by
    rw [← C.caputoPointwiseError_def]
    exact C.caputoPointwiseError_eval_poly_eq_zero hn m hα hP (hξ k)), mul_zero]

end ErrorMetrics

end MultinodeCovering

/-- Power-series characterization of the generalized complex Mittag-Leffler function
$E_{\gamma, \delta}(z) = \sum_{k=0}^\infty \frac{z^k}{\Gamma(\gamma k + \delta)}$. -/
theorem mittagLeffler_eq_tsum_div_gamma (γ δ z : ℂ) :
    Complex.mittagLeffler γ δ z = ∑' k : ℕ, z ^ k / Complex.Gamma (γ * (k : ℂ) + δ) :=
  Complex.mittagLeffler_def γ δ z

private lemma riemannLiouvilleIntegral_ofReal (β a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    ((MeasureTheory.riemannLiouvilleIntegral β a g x : ℝ) : ℂ) =
      MeasureTheory.riemannLiouvilleIntegral β a (fun t : ℝ ↦ (g t : ℂ)) x := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
  exact integral_ofReal.symm.trans
    (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [Complex.real_smul])

private lemma hasSum_riemannLiouvilleIntegral_cexp {β : ℝ} (hβ : 0 < β) (c : ℂ) {x : ℝ}
    (hx : 0 < x) :
    HasSum
      (fun k : ℕ ↦
        c ^ k / Complex.Gamma (((k : ℝ) + 1 + β : ℝ) : ℂ) * ((x ^ ((k : ℝ) + β) : ℝ) : ℂ))
      (MeasureTheory.riemannLiouvilleIntegral β 0 (fun t : ℝ ↦ Complex.exp (c * t)) x) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 x)
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  let F : ℕ → ℝ → ℂ := fun k t ↦
    ((x - t) ^ (β - 1) / Real.Gamma β) • ((c * (t : ℂ)) ^ k / (k.factorial : ℂ))
  let bound : ℕ → ℝ → ℝ := fun k t ↦
    ((‖c‖ * x) ^ k / (k.factorial : ℝ)) * ((x - t) ^ (β - 1) / Real.Gamma β)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hk1 : ContinuousOn (fun t : ℝ ↦ (x - t) ^ (β - 1) / Real.Gamma β) (Ioo 0 x) :=
      (ContinuousOn.rpow_const ((continuousOn_const (s := Ioo 0 x)).sub continuousOn_id)
        fun t ht ↦ Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _
    have hk2 : ContinuousOn (fun t : ℝ ↦ (c * (t : ℂ)) ^ k / (k.factorial : ℂ)) (Ioo 0 x) :=
      (((continuous_const.mul Complex.continuous_ofReal).pow k).div_const _).continuousOn
    exact hk1.smul hk2
  have h_bound : ∀ k : ℕ, ∀ᵐ t ∂μ, ‖F k t‖ ≤ bound k t := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hxt _), abs_of_pos hG, norm_div, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht.1.le, Complex.norm_natCast]
    have hpow : (‖c‖ * t) ^ k ≤ (‖c‖ * x) ^ k :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg c) ht.1.le)
        (mul_le_mul_of_nonneg_left ht.2.le (norm_nonneg c)) k
    calc (x - t) ^ (β - 1) / Real.Gamma β * ((‖c‖ * t) ^ k / (k.factorial : ℝ))
        ≤ (x - t) ^ (β - 1) / Real.Gamma β * ((‖c‖ * x) ^ k / (k.factorial : ℝ)) := by gcongr
      _ = bound k t := by dsimp only [bound]; ring
  have bound_summable : ∀ᵐ t ∂μ, Summable fun k : ℕ ↦ bound k t :=
    Eventually.of_forall fun t ↦ (Real.summable_pow_div_factorial (‖c‖ * x)).mul_right _
  have bound_integrable : Integrable (fun t : ℝ ↦ ∑' k : ℕ, bound k t) μ := by
    have hrl : MeasureTheory.RiemannLiouvilleIntegrable β 0
        (fun _ : ℝ ↦ Real.exp (‖c‖ * x)) x :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ continuousOn_const
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
    refine hrl.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only [bound]
    rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, smul_eq_mul, mul_comm]
  have h_lim : ∀ᵐ t ∂μ,
      HasSum (fun k : ℕ ↦ F k t)
        (((x - t) ^ (β - 1) / Real.Gamma β) • Complex.exp (c * (t : ℂ))) := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (c * (t : ℂ))).const_smul
      ((x - t) ^ (β - 1) / Real.Gamma β)
  have hsum_int := hasSum_integral_of_dominated_convergence bound hF_meas h_bound bound_summable
    bound_integrable h_lim
  refine hsum_int.congr_fun fun k ↦ ?_
  have hterm : ∫ t in Ioo 0 x, F k t =
      (MeasureTheory.riemannLiouvilleIntegral β 0 (fun t : ℝ ↦ (t - 0) ^ (k : ℝ)) x) •
        (c ^ k / (k.factorial : ℂ)) := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_smul_const]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [F]
    simp only [sub_zero, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Real.rpow_natCast,
      Complex.ofReal_pow, mul_pow]
    ring
  rw [hterm, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hβ
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hx, sub_zero, Real.Gamma_nat_eq_factorial,
    Complex.real_smul, show β + (k : ℝ) + 1 = (k : ℝ) + 1 + β by ring,
    show β + (k : ℝ) = (k : ℝ) + β by ring, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.Gamma_ofReal, Complex.ofReal_natCast]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfac]

private lemma riemannLiouvilleIntegral_cexp_eq_mittagLeffler {β : ℝ} (hβ : 0 < β) (c : ℂ)
    {x : ℝ} (hx : 0 < x) :
    MeasureTheory.riemannLiouvilleIntegral β 0 (fun t : ℝ ↦ Complex.exp (c * t)) x =
      ((x ^ β : ℝ) : ℂ) * Complex.mittagLeffler 1 (((β + 1 : ℝ) : ℂ)) (c * (x : ℂ)) := by
  have h1 := hasSum_riemannLiouvilleIntegral_cexp hβ c hx
  have h2 := (Complex.hasSum_mittagLeffler (α := 1) (by simp) (((β + 1 : ℝ) : ℂ))
    (c * (x : ℂ))).mul_left ((x ^ β : ℝ) : ℂ)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [Real.rpow_add hx, Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow,
    one_mul, show (k : ℂ) + ((β + 1 : ℝ) : ℂ) = (((k : ℝ) + 1 + β : ℝ) : ℂ) by push_cast; ring]
  ring

private lemma ofReal_iteratedDeriv_sin (m : ℕ) (t : ℝ) :
    ((iteratedDeriv m Real.sin t : ℝ) : ℂ) =
      (Complex.I ^ m / (2 * Complex.I)) *
        (Complex.exp (Complex.I * (t : ℂ)) -
          (-1 : ℂ) ^ m * Complex.exp (-Complex.I * (t : ℂ))) := by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_sin, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_sin, Complex.sin, pow_mul, pow_mul, Complex.I_sq, neg_one_sq, one_pow,
      one_mul, show -(t : ℂ) * Complex.I = -Complex.I * (t : ℂ) by ring,
      show (t : ℂ) * Complex.I = Complex.I * (t : ℂ) by ring]
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  · rw [Real.iteratedDeriv_odd_sin, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_cos, Complex.cos, pow_succ, pow_mul, Complex.I_sq,
      pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul,
      show -(t : ℂ) * Complex.I = -Complex.I * (t : ℂ) by ring,
      show (t : ℂ) * Complex.I = Complex.I * (t : ℂ) by ring]
    field_simp [hI]
    ring

/-- **Analytical Caputo fractional derivative of $\sin(x)$** in terms of the two-parameter
Mittag-Leffler function: for $m \in \mathbb{N}$, $\alpha < m$, and $x > 0$,
$(D^\alpha \sin)(x) = \frac{\mathrm{i}^m x^{m - \alpha}}{2\mathrm{i}}
\left(E_{1, m - \alpha + 1}(\mathrm{i} x) - (-1)^m E_{1, m - \alpha + 1}(-\mathrm{i} x)\right)$. -/
theorem caputoDerivOrder_sin (m : ℕ) {α : ℝ} (hα : α < (m : ℝ)) {x : ℝ} (hx : 0 < x) :
    ((MeasureTheory.caputoDerivOrder m α 0 Real.sin x : ℝ) : ℂ) =
      (Complex.I ^ m * (x : ℂ) ^ (((m : ℝ) - α : ℝ) : ℂ) / (2 * Complex.I)) *
        (Complex.mittagLeffler 1 (((m : ℝ) - α + 1 : ℝ) : ℂ) (Complex.I * (x : ℂ)) -
          (-1 : ℂ) ^ m *
            Complex.mittagLeffler 1 (((m : ℝ) - α + 1 : ℝ) : ℂ) (-Complex.I * (x : ℂ))) := by
  set β : ℝ := (m : ℝ) - α
  have hβ : 0 < β := sub_pos.mpr hα
  rw [MeasureTheory.caputoDerivOrder_def, riemannLiouvilleIntegral_ofReal]
  have hsin_eq : (fun t : ℝ ↦ ((iteratedDeriv m Real.sin t : ℝ) : ℂ)) =
      (fun t : ℝ ↦ (Complex.I ^ m / (2 * Complex.I)) * Complex.exp (Complex.I * (t : ℂ))) -
        fun t : ℝ ↦ ((Complex.I ^ m / (2 * Complex.I)) * (-1 : ℂ) ^ m) *
          Complex.exp (-Complex.I * (t : ℂ)) := by
    ext t
    rw [Pi.sub_apply, ofReal_iteratedDeriv_sin]
    ring
  rw [hsin_eq]
  change MeasureTheory.riemannLiouvilleIntegral β 0 _ x = _
  have hint1 : MeasureTheory.RiemannLiouvilleIntegrable β 0
      (fun t : ℝ ↦ (Complex.I ^ m / (2 * Complex.I)) * Complex.exp (Complex.I * (t : ℂ))) x :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn)
  have hint2 : MeasureTheory.RiemannLiouvilleIntegrable β 0
      (fun t : ℝ ↦ ((Complex.I ^ m / (2 * Complex.I)) * (-1 : ℂ) ^ m) *
        Complex.exp (-Complex.I * (t : ℂ))) x :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn)
  have hpull : ∀ (a c : ℂ),
      MeasureTheory.riemannLiouvilleIntegral β 0
        (fun t : ℝ ↦ a * Complex.exp (c * (t : ℂ))) x =
        a * MeasureTheory.riemannLiouvilleIntegral β 0
          (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) x := by
    intro a c
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [Complex.real_smul, Complex.real_smul]
    ring
  rw [MeasureTheory.riemannLiouvilleIntegral_sub hint1 hint2, hpull, hpull,
    riemannLiouvilleIntegral_cexp_eq_mittagLeffler hβ Complex.I hx,
    riemannLiouvilleIntegral_cexp_eq_mittagLeffler hβ (-Complex.I) hx,
    Complex.ofReal_cpow hx.le]
  ring

private lemma caputoDerivOrder_zero_rpow {m : ℕ} {α β x : ℝ}
    (hβ : -1 < β - (m : ℝ)) (hα : α < (m : ℝ)) (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder m α 0 (fun t : ℝ ↦ t ^ β) x =
      (Real.Gamma (β + 1) / Real.Gamma (β + 1 - α)) * x ^ (β - α) := by
  rw [MeasureTheory.caputoDerivOrder_def]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - α) 0
        (iteratedDeriv m fun t : ℝ ↦ t ^ β) x =
      MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - α) 0
        (fun t : ℝ ↦ (∏ k ∈ Finset.range m, (β - (k : ℝ))) • (t - 0) ^ (β - (m : ℝ))) x := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have h := MeasureTheory.iteratedDeriv_sub_rpow m (a := 0) β ht.1
    simpa [sub_zero, smul_eq_mul] using h
  rw [hcongr]
  change MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - α) 0
      ((∏ k ∈ Finset.range m, (β - (k : ℝ))) • fun t : ℝ ↦ (t - 0) ^ (β - (m : ℝ))) x = _
  rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα) hβ hx, sub_zero,
    show (m : ℝ) - α + (β - (m : ℝ)) + 1 = β + 1 - α by ring,
    show (m : ℝ) - α + (β - (m : ℝ)) = β - α by ring]
  have hGam : (∏ k ∈ Finset.range m, (β - (k : ℝ))) * Real.Gamma (β - (m : ℝ) + 1) =
      Real.Gamma (β + 1) := by
    have hrec : ∀ (r : ℕ) (z : ℝ), 0 < z →
        Real.Gamma (z + (r : ℝ)) = (∏ j ∈ Finset.range r, (z + (j : ℝ))) * Real.Gamma z := by
      intro r
      induction r with
      | zero => intro z _; simp
      | succ r ih =>
        intro z hz
        have hpos : 0 < z + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos.ne', ih z hz,
          Finset.prod_range_succ]
        ring
    have hz : 0 < β - (m : ℝ) + 1 := by linarith
    have h1 := hrec m (β - (m : ℝ) + 1) hz
    rw [show β - (m : ℝ) + 1 + (m : ℝ) = β + 1 by ring] at h1
    rw [h1]
    congr 1
    rw [← Finset.prod_range_reflect (fun j ↦ β - (m : ℝ) + 1 + (j : ℝ)) m]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)),
      Nat.cast_sub (Nat.one_le_of_lt (Finset.mem_range.mp hk)), Nat.cast_one]
    ring
  rw [← mul_assoc, ← mul_div_assoc, hGam]

/-- **Analytical Caputo fractional derivative of $x^{9/2}$**: for $m \le 5$, $\alpha < m$, and
$x > 0$,
$(D^\alpha (t \mapsto t^{9/2}))(x) =
\frac{\Gamma(9/2 + 1)}{\Gamma(9/2 + 1 - \alpha)} x^{9/2 - \alpha}$. -/
theorem caputoDerivOrder_rpow_nine_halves {m : ℕ} (hm : m ≤ 5) {α : ℝ} (hα : α < (m : ℝ))
    {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder m α 0 (fun t : ℝ ↦ t ^ (9 / 2 : ℝ)) x =
      (Real.Gamma (9 / 2 + 1) / Real.Gamma (9 / 2 + 1 - α)) * x ^ (9 / 2 - α) := by
  have hm_cast : (m : ℝ) ≤ 5 := by exact_mod_cast hm
  exact caputoDerivOrder_zero_rpow (by linarith) hα hx

private lemma iteratedDeriv_rexp_two_mul :
    ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m (fun s : ℝ ↦ Real.exp (2 * s)) t = 2 ^ m * Real.exp (2 * t)
  | 0, t => by simp
  | m + 1, t => by
    have hd : ∀ u : ℝ,
        HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ m * Real.exp (2 * s))
          ((2 : ℝ) ^ (m + 1) * Real.exp (2 * u)) u := fun u ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
        simpa [mul_one] using (hasDerivAt_id u).const_mul (2 : ℝ)
      have h2 := (Real.hasDerivAt_exp (2 * u)).comp u h1
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h2.const_mul ((2 : ℝ) ^ m)
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun s : ℝ ↦ Real.exp (2 * s)) =
        fun s : ℝ ↦ (2 : ℝ) ^ m * Real.exp (2 * s) from
        funext (iteratedDeriv_rexp_two_mul m),
      (hd t).deriv]

/-- **Power-series expansion of the Caputo fractional derivative of $\mathrm{e}^{2x}$**:
for $m \in \mathbb{N}$, $\alpha < m$, and $x > 0$,
$\sum_{k=0}^\infty \frac{2^{k + m}}{\Gamma(k + 1 + m - \alpha)} x^{k + m - \alpha}
= (D^\alpha (t \mapsto \mathrm{e}^{2t}))(x)$. -/
theorem hasSum_caputoDerivOrder_exp_two_mul (m : ℕ) {α : ℝ} (hα : α < (m : ℝ))
    {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun k : ℕ ↦
        2 ^ (k + m) / Real.Gamma ((k : ℝ) + 1 + (m : ℝ) - α) * x ^ ((k : ℝ) + (m : ℝ) - α))
      (MeasureTheory.caputoDerivOrder m α 0 (fun t : ℝ ↦ Real.exp (2 * t)) x) := by
  set β : ℝ := (m : ℝ) - α
  have hβ : 0 < β := sub_pos.mpr hα
  refine Complex.hasSum_ofReal.mp ?_
  rw [MeasureTheory.caputoDerivOrder_def,
    show iteratedDeriv m (fun t : ℝ ↦ Real.exp (2 * t)) =
      ((2 : ℝ) ^ m) • fun t : ℝ ↦ Real.exp (2 * t) from
      funext fun t ↦ by rw [iteratedDeriv_rexp_two_mul, Pi.smul_apply, smul_eq_mul],
    MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul, Complex.ofReal_mul,
    riemannLiouvilleIntegral_ofReal]
  have hcexp : (fun t : ℝ ↦ ((Real.exp (2 * t) : ℝ) : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((2 : ℂ) * (t : ℂ)) := by
    ext t; simp [Complex.ofReal_exp]
  rw [hcexp]
  refine ((hasSum_riemannLiouvilleIntegral_cexp hβ 2 hx).mul_left
    (((2 : ℝ) ^ m : ℝ) : ℂ)).congr_fun fun k ↦ ?_
  have harg1 : (k : ℝ) + 1 + (m : ℝ) - α = (k : ℝ) + 1 + β := by dsimp only [β]; ring
  have harg2 : (k : ℝ) + (m : ℝ) - α = (k : ℝ) + β := by dsimp only [β]; ring
  rw [harg1, harg2, Complex.ofReal_mul, Complex.ofReal_div, Complex.Gamma_ofReal, pow_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  push_cast
  ring

/-- **Mittag-Leffler closed form of the Caputo fractional derivative of $\mathrm{e}^{2x}$**:
for $m \in \mathbb{N}$, $\alpha < m$, and $x > 0$,
$(D^\alpha (t \mapsto \mathrm{e}^{2t}))(x) = 2^m x^{m - \alpha} E_{1, m - \alpha + 1}(2x)$. -/
theorem caputoDerivOrder_exp_two_mul (m : ℕ) {α : ℝ} (hα : α < (m : ℝ)) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder m α 0 (fun t : ℝ ↦ Real.exp (2 * t)) x =
      2 ^ m * x ^ ((m : ℝ) - α) * Real.mittagLeffler 1 ((m : ℝ) - α + 1) (2 * x) := by
  have h1 := hasSum_caputoDerivOrder_exp_two_mul m hα hx
  have h2 := (Real.hasSum_mittagLeffler zero_lt_one ((m : ℝ) - α + 1) (2 * x)).mul_left
    ((2 : ℝ) ^ m * x ^ ((m : ℝ) - α))
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [show (k : ℝ) + (m : ℝ) - α = (k : ℝ) + ((m : ℝ) - α) by ring,
    Real.rpow_add hx, Real.rpow_natCast, mul_pow, pow_add, one_mul,
    show (k : ℝ) + ((m : ℝ) - α + 1) = (k : ℝ) + 1 + (m : ℝ) - α by ring]
  ring

/-! ### 4. Concrete Three-Node Benchmark Evaluations and Literal-Error Witness -/

/-- Explicit evaluation of `caputoShepardQuad` on `unitThreeNodeCovering` ($n = 3, s = 2, p = 2$,
$\mu = 4$, $m = 1$, $\alpha = 1/2$) for the linear function $f(t) = t$ at $x > 0$, yielding the
exact non-zero fractional derivative $x^{1/2} / \Gamma(3/2)$. -/
theorem unitThreeNodeCovering_caputoShepardQuad_id {x : ℝ} (hx : 0 < x) :
    unitThreeNodeCovering.caputoShepardQuad 4 1 (1 / 2) (fun t ↦ t) x =
      x ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
  have hpoly := unitThreeNodeCovering.caputoShepardQuad_eval_poly (n := 3) (s := 2) (p := 2)
    (by omega) (μ := 4) (m := 1) (by norm_num) (α := 1 / 2) (by norm_num)
    (P := Polynomial.X) (by simp) hx.le
  simp only [Polynomial.eval_X] at hpoly
  have hcongr : MeasureTheory.caputoDerivOrder 1 (1 / 2) 0 (fun t : ℝ ↦ t) x =
      MeasureTheory.caputoDerivOrder 1 (1 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (1 : ℝ)) x :=
    MeasureTheory.caputoDerivOrder_congr fun t _ ↦ by rw [sub_zero, Real.rpow_one]
  rw [hpoly, hcongr, MeasureTheory.caputoDerivOrder_one,
    MeasureTheory.caputoDeriv_sub_rpow (by norm_num) zero_lt_one hx,
    show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero, Real.Gamma_two]
  ring

/-- Witness on `unitThreeNodeCovering` at $\mu = 4, m = 1, \alpha = 1/2, \xi = 1$ for $y(t) = 1$:
the Caputo approximation error `caputoPointwiseError` vanishes identically, whereas the literal
undifferentiated expression $|y(1) - \widetilde{D}^{1/2} \mathcal{M}_4[y](1)|$ equals $1 \ne 0$. -/
theorem unitThreeNodeCovering_literal_pointwiseError_ne_zero :
    unitThreeNodeCovering.caputoPointwiseError 1 (1 / 2) (fun _ ↦ 1) 1 = 0 ∧
      |(1 : ℝ) - unitThreeNodeCovering.caputoShepardQuad 4 1 (1 / 2) (fun _ ↦ 1) 1| = 1 := by
  have herr : unitThreeNodeCovering.caputoPointwiseError 1 (1 / 2) (fun _ ↦ 1) 1 = 0 := by
    simpa using unitThreeNodeCovering.caputoPointwiseError_eval_poly_eq_zero (by omega) 1
      (α := 1 / 2) (by norm_num) (P := 1) (by simp) zero_le_one
  have hquad : unitThreeNodeCovering.caputoShepardQuad 4 1 (1 / 2) (fun _ ↦ 1) 1 = 0 := by
    have hpoly := unitThreeNodeCovering.caputoShepardQuad_eval_poly (by omega) (μ := 4) (m := 1)
      (by norm_num) (α := 1 / 2) (by norm_num) (P := 1) (by simp) zero_le_one
    simpa [MeasureTheory.caputoDerivOrder_const (m := 1) le_rfl] using hpoly
  exact ⟨herr, by rw [hquad]; norm_num⟩

/-- On any covering `C` and any fractional order $\alpha < m$, for the exponential benchmark
$f(t) = \mathrm{e}^{2t}$ at the left evaluation endpoint $\xi = 0 \in [0, 1]$,
`C.caputoPointwiseError m α` vanishes whereas the literal undifferentiated expression
$|f(0) - \widetilde{D}^\alpha \mathcal{M}_4[f](0)|$ equals $1 \ne 0$. -/
theorem MultinodeCovering.caputoPointwiseError_exp_two_mul_zero_vs_literal {n s p : ℕ}
    (C : MultinodeCovering n s p) {m : ℕ} {α : ℝ} (hα : α < (m : ℝ)) :
    C.caputoPointwiseError m α (fun t ↦ Real.exp (2 * t)) 0 = 0 ∧
      |Real.exp (2 * (0 : ℝ)) -
          C.caputoShepardQuad 4 m α (fun t ↦ Real.exp (2 * t)) 0| = 1 := by
  have hquad : C.caputoShepardQuad 4 m α (fun t ↦ Real.exp (2 * t)) 0 = 0 :=
    C.caputoShepardQuad_at_zero 4 hα _
  refine ⟨?_, ?_⟩
  · rw [MultinodeCovering.caputoPointwiseError_def, pointwiseError_def,
      MeasureTheory.caputoDerivOrder_same, hquad, sub_self, abs_zero]
  · rw [hquad, mul_zero, Real.exp_zero, sub_zero, abs_one]

end Papers.arxiv_2508_08067
