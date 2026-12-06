/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00708.MainTheorem
public import PaperLib.Analysis.Complex.BallBergman.Toeplitz

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Szegő-Type Limit Theorem for Weighted Bergman Spaces $A_\alpha^2(\mathbb{B}_d)$

This module formalizes the concluding weighted Bergman extension of Section 3 of Arya Gayathri
Memana, *Szegő-Type Limit Theorem in the Drury-Arveson Space* (`arXiv:2508.00708`):
1. Constructing the weighted probability measure $d\nu_\alpha(z) = c_\alpha (1 - |z|^2)^\alpha
   d\nu(z)$ ($\alpha > -1$) on the complex unit ball $\mathbb{B}_d$ and the holomorphic weighted
   Bergman Hilbert space $A_\alpha^2(\mathbb{B}_d) = L^2(\mathbb{B}_d, d\nu_\alpha) \cap
   \mathcal{H}(\mathbb{B}_d)$ (`Complex.BallBergmanSpace`).
2. Establishing its reproducing kernel
   $K^\alpha(z, w) = (1 - \langle z, w \rangle)^{-(d+1+\alpha)}$, its canonical orthonormal basis
   $e_m^\alpha(z) = \sqrt{\frac{\Gamma(d+|m|+\alpha+1)}{m!\,\Gamma(d+\alpha+1)}}\,z^m$, and the
   coordinate multiplication shifts $(S_i^\alpha f)(z) = z_i f(z)$ on $A_\alpha^2(\mathbb{B}_d)$.
3. Proving that under the unitary identification $U_\alpha : A_\alpha^2(\mathbb{B}_d)
   \xrightarrow{\sim} H_d^2$ ($e_m^\alpha \mapsto e_m$), the Bergman shifts satisfy
   $S_i^\alpha = S_i(I + K_i)$ with $K_i \in \mathcal{K}(H_d^2)$, so $\tau_d^\alpha =
   C^*(1, S^\alpha) \subseteq \mathcal{T}_d$ and the Szegő-type limit theorem holds for
   $\tau_d^\alpha$ (both on $A_\alpha^2(\mathbb{B}_d)$ directly and unitarily on $H_d^2$).

## Main declarations

* `Papers.arxiv_2508_00708.bergmanMeasure`, `Papers.arxiv_2508_00708.WeightedBergmanSpace`,
  `Papers.arxiv_2508_00708.bergmanBasis`, `Papers.arxiv_2508_00708.bergmanKernelVec`,
  `Papers.arxiv_2508_00708.bergmanKernelVec_representative`: weighted Bergman probability measure
  $d\nu_\alpha$, holomorphic Bergman space $A_\alpha^2(\mathbb{B}_d)$, orthonormal basis
  $e_m^\alpha$, and reproducing kernel $K^\alpha(z, w)$.
* `Papers.arxiv_2508_00708.bergmanShiftOp`, `Papers.arxiv_2508_00708.bergmanShiftOp_apply_basis`,
  `Papers.arxiv_2508_00708.bergmanToDruryArveson`, `Papers.arxiv_2508_00708.bergmanShift`,
  `Papers.arxiv_2508_00708.bergmanShift_apply_basis`: coordinate multiplication shifts
  $S_i^\alpha f(z) = z_i f(z)$ on $A_\alpha^2(\mathbb{B}_d)$ and their unitary transfer to $H_d^2$.
* `Papers.arxiv_2508_00708.bergmanPerturbation`,
  `Papers.arxiv_2508_00708.bergmanPerturbation_mem_compactTwoSidedIdeal`,
  `Papers.arxiv_2508_00708.bergmanShift_eq_daShift_mul_one_add_compact`: compact perturbation
  factorization $S_i^\alpha = S_i(I + K_i)$ with $K_i \in \mathcal{K}(H_d^2)$.
* `Papers.arxiv_2508_00708.bergmanToeplitzCStarAlgebra`,
  `Papers.arxiv_2508_00708.bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra`,
  `Papers.arxiv_2508_00708.isSzegoPair_degreeSubspace_bergmanToeplitzCStarAlgebra`,
  `Papers.arxiv_2508_00708.tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz`,
  `Papers.arxiv_2508_00708.bergmanToeplitzOpCStarAlgebra`,
  `Papers.arxiv_2508_00708.tendsto_integral_empiricalSpectralMeasure_bergmanToeplitzOp`:
  Szegő-type limit theorem for the weighted Bergman Toeplitz algebra $\tau_d^\alpha$.

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 3, weighted Bergman measure $d\nu_\alpha$, space $A_\alpha^2(\mathbb{B}_d)$
    ($\alpha > -1$), reproducing kernel $K^\alpha(z, w)$, basis $e_m^\alpha$, and shift matrix
    entries $S_i^\alpha e_m^\alpha = \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}\,e_{m'}^\alpha$:
    `bergmanMeasure`, `WeightedBergmanSpace`, `bergmanBasis`, `bergmanKernelVec`,
    `bergmanKernelVec_representative`, `bergmanShiftOp`, `bergmanShiftOp_apply_basis`,
    `bergmanShift`, `bergmanShift_apply_basis`.
  * Section 3, asymptotic coefficient ratio $\lim_{|m| \to \infty}
    \frac{\sqrt{(m_i + 1)/(|m| + 1)}}{\sqrt{(m_i + 1)/(d + |m| + \alpha + 1)}} = 1$ and
    compact perturbation $S_i^\alpha = S_i(I + K_i)$:
    `tendsto_bergman_shift_coeff_ratio`, `bergmanPerturbation`,
    `bergmanPerturbation_mem_compactTwoSidedIdeal`,
    `bergmanShift_eq_daShift_mul_one_add_compact`.
  * Section 3, Szegő-type limit theorem for $\tau_d^\alpha = C^*(1, S^\alpha)$:
    `bergmanToeplitzCStarAlgebra`, `bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra`,
    `isSzegoPair_degreeSubspace_bergmanToeplitzCStarAlgebra`,
    `tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz`,
    `bergmanToeplitzOpCStarAlgebra`, `tendsto_integral_empiricalSpectralMeasure_bergmanToeplitzOp`.

## Formalization notes

In the orthonormal basis
$e_m^\alpha(z) = \sqrt{\frac{\Gamma(d + |m| + \alpha + 1)}{m!\,\Gamma(d + \alpha + 1)}}\,z^m$,
multiplication by $z_i$ yields the denominator $d + |m| + \alpha + 1$ (since
$\Gamma(d + |m| + \alpha + 2) = (d + |m| + \alpha + 1)\,\Gamma(d + |m| + \alpha + 1)$);
`main.tex` prints $d + |m| + \alpha + 2$, which corresponds to parameter $\alpha + 1$ (verified
explicitly on $d = 1, \alpha = 0, m = 0$ by `bergmanShift_denominator_witness`). See
`README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2508_00708

open scoped Papers.arxiv_2508_00708

/-! ### 1. Weighted Bergman Space $A_\alpha^2(\mathbb{B}_d)$, Kernel $K^\alpha$, and Shifts -/

/-- The normalized weighted Lebesgue probability measure
$d\nu_\alpha(z) = c_\alpha (1 - |z|^2)^\alpha\,d\nu(z)$ on $\mathbb{B}_d$ for $\alpha > -1$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev bergmanMeasure (d : ℕ) (α : ℝ) :
    Measure (EuclideanSpace ℂ (Fin d)) :=
  Complex.ballBergmanMeasure d α

theorem isProbabilityMeasure_bergmanMeasure {d : ℕ} {α : ℝ} (hα : -1 < α) :
    IsProbabilityMeasure (bergmanMeasure d α) :=
  Complex.isProbabilityMeasure_ballBergmanMeasure hα

/-- The weighted Bergman space $A_\alpha^2(\mathbb{B}_d) = L^2(\mathbb{B}_d, d\nu_\alpha) \cap
\mathcal{H}(\mathbb{B}_d)$ of holomorphic functions square-integrable against $d\nu_\alpha$. -/
@[nolint defsWithUnderscore]
abbrev WeightedBergmanSpace (d : ℕ) (α : ℝ) : Type :=
  Complex.BallBergmanSpace d α

/-- Orthonormal basis vector
$e_m^\alpha(z) = \sqrt{\frac{\Gamma(d + |m| + \alpha + 1)}{m!\,\Gamma(d + \alpha + 1)}}\,z^m
\in A_\alpha^2(\mathbb{B}_d)$ indexed by $m \in \mathbb{N}^d$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanBasis (d : ℕ) (α : ℝ) (m : MultiIndex d) :
    WeightedBergmanSpace d α :=
  Complex.ballBergmanMonomial d α m

theorem bergmanBasis_representative {d : ℕ} {α : ℝ} (hα : -1 < α) (m : MultiIndex d)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (bergmanBasis d α m).representative z =
      (Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight m : ℝ) + α + 1) /
        ((multiFactorial m : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) : ℂ) *
        ∏ j : Fin d, z j ^ m j := by
  rw [bergmanBasis, Complex.representative_ballBergmanMonomial hα m hz,
    Complex.ballBergmanNormFactor_def, Complex.ballMonomial_def]
  rfl

/-- Complete orthonormal monomial Hilbert basis $\{e_m^\alpha\}_{m \in \mathbb{N}^d}$ of
$A_\alpha^2(\mathbb{B}_d)$ for $\alpha > -1$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanHilbertBasis (d : ℕ) {α : ℝ} (hα : -1 < α) :
    HilbertBasis (MultiIndex d) ℂ (WeightedBergmanSpace d α) :=
  Complex.ballBergmanBasis d hα

theorem bergmanHilbertBasis_apply (d : ℕ) {α : ℝ} (hα : -1 < α) (m : MultiIndex d) :
    bergmanHilbertBasis d hα m = bergmanBasis d α m :=
  Complex.ballBergmanBasis_apply hα m

theorem bergmanBasis_orthonormal (d : ℕ) {α : ℝ} (hα : -1 < α) :
    Orthonormal ℂ (bergmanBasis d α) :=
  Complex.orthonormal_ballBergmanMonomial hα

/-- Reproducing kernel vector $k_w^\alpha \in A_\alpha^2(\mathbb{B}_d)$ at $w \in \mathbb{B}_d$
($\alpha > -1$), obtained as the Riesz dual of point evaluation $\mathrm{ev}_w$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanKernelVec {d : ℕ} {α : ℝ} (hα : -1 < α) (w : Complex.unitBall d) :
    WeightedBergmanSpace d α :=
  (Complex.BallBergmanSpace.evalCLM hα w.1 (Complex.unitBall_def d ▸ w.2)).adjoint 1

/-- Reproducing property $\langle k_w^\alpha, u \rangle_\alpha = u(w)$ for all
$u \in A_\alpha^2(\mathbb{B}_d)$. -/
theorem inner_bergmanKernelVec {d : ℕ} {α : ℝ} (hα : -1 < α) (w : Complex.unitBall d)
    (u : WeightedBergmanSpace d α) :
    ⟪bergmanKernelVec hα w, u⟫_ℂ = u.representative w.1 := by
  rw [bergmanKernelVec, ContinuousLinearMap.adjoint_inner_left,
    Complex.BallBergmanSpace.evalCLM_apply]
  simp

private theorem ringChoose_add_nat_eq_gamma_div {a : ℝ} (ha : 0 < a + 1) (k : ℕ) :
    Ring.choose (a + (k : ℝ)) k =
      Real.Gamma (a + 1 + (k : ℝ)) / ((k.factorial : ℝ) * Real.Gamma (a + 1)) := by
  induction k with
  | zero =>
    simp [Real.Gamma_pos_of_pos ha |>.ne']
  | succ k ih =>
    have h1 : Ring.choose (a + ((k + 1 : ℕ) : ℝ)) (k + 1) =
        (((k + 1 : ℕ).factorial : ℝ)⁻¹ * (a + (k : ℝ) + 1)) *
          ((k.factorial : ℝ) * Ring.choose (a + (k : ℝ)) k) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul]
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [mul_inv_cancel_left₀ hk_ne]
      rw [descPochhammer_succ_left]
      simp only [Polynomial.smeval_mul, Polynomial.smeval_X]
      have hcomp :
          (Polynomial.comp (descPochhammer ℤ k) (Polynomial.X - 1)).smeval
              (a + ((k + 1 : ℕ) : ℝ)) =
            (descPochhammer ℤ k).smeval (a + (k : ℝ)) := by
        rw [Polynomial.smeval_comp]
        simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
        push_cast
        ring_nf
      rw [hcomp]
      push_cast
      ring
    rw [h1, ih]
    have hpos_k : 0 < a + 1 + (k : ℝ) := by positivity
    have hgamma : Real.Gamma (a + 1 + ((k + 1 : ℕ) : ℝ)) =
        (a + (k : ℝ) + 1) * Real.Gamma (a + 1 + (k : ℝ)) := by
      have hadd : a + 1 + ((k + 1 : ℕ) : ℝ) = (a + 1 + (k : ℝ)) + 1 := by push_cast; ring
      rw [hadd, Real.Gamma_add_one hpos_k.ne']
      ring
    rw [hgamma]
    have hfac : ((k + 1 : ℕ).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hga_ne : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    rw [hfac]
    field_simp

/-- **Exact Weighted Bergman Reproducing Kernel Formula (Section 3, p. 11)**:
For every $\alpha > -1$ and $z, w \in \mathbb{B}_d$,
$$K^\alpha(z, w) = \frac{1}{(1 - \langle z, w \rangle)^{d + 1 + \alpha}}.$$ -/
theorem bergmanKernelVec_representative {d : ℕ} {α : ℝ} (hα : -1 < α)
    (z w : Complex.unitBall d) :
    (bergmanKernelVec hα w).representative z.1 =
      1 / (1 - ⟪w.1, z.1⟫_ℂ) ^ ((d : ℂ) + 1 + (α : ℂ)) := by
  have hz_ball : z.1 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    Complex.unitBall_def d ▸ z.2
  have hw_ball : w.1 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    Complex.unitBall_def d ▸ w.2
  have hsum := Complex.hasSum_representative_ballBergmanBasis hα (bergmanKernelVec hα w) hz_ball
  have hterm :
      ∀ m : MultiIndex d,
        ⟪Complex.ballBergmanBasis d hα m, bergmanKernelVec hα w⟫_ℂ *
            (Complex.ballBergmanBasis d hα m).representative z.1 =
          ((Real.Gamma ((d : ℝ) + (∑ j, m j : ℕ) + α + 1) /
              (((∏ j, (m j).factorial : ℕ) : ℝ) * Real.Gamma ((d : ℝ) + α + 1)) : ℝ) : ℂ) *
            ((∏ j : Fin d, z.1 j ^ m j) * starRingEnd ℂ (∏ j : Fin d, w.1 j ^ m j)) := by
    intro m
    have hinner :
        ⟪Complex.ballBergmanBasis d hα m, bergmanKernelVec hα w⟫_ℂ =
          starRingEnd ℂ ((Complex.ballBergmanBasis d hα m).representative w.1) := by
      rw [← inner_conj_symm, inner_bergmanKernelVec]
    rw [hinner, Complex.ballBergmanBasis_apply,
      Complex.representative_ballBergmanMonomial hα m hw_ball,
      Complex.representative_ballBergmanMonomial hα m hz_ball]
    simp only [Complex.ballMonomial_def, map_mul, Complex.conj_ofReal]
    have hsq : (Complex.ballBergmanNormFactor d α m : ℂ) *
          (Complex.ballBergmanNormFactor d α m : ℂ) =
        ((Real.Gamma ((d : ℝ) + (∑ j, m j : ℕ) + α + 1) /
          (((∏ j, (m j).factorial : ℕ) : ℝ) * Real.Gamma ((d : ℝ) + α + 1)) : ℝ) : ℂ) := by
      rw [← sq, ← Complex.ofReal_pow, Complex.ballBergmanNormFactor_sq hα m]
    calc
      (Complex.ballBergmanNormFactor d α m : ℂ) * starRingEnd ℂ (∏ j, w.1 j ^ m j) *
          ((Complex.ballBergmanNormFactor d α m : ℂ) * ∏ j, z.1 j ^ m j)
        = ((Complex.ballBergmanNormFactor d α m : ℂ) *
            (Complex.ballBergmanNormFactor d α m : ℂ)) *
            ((∏ j, z.1 j ^ m j) * starRingEnd ℂ (∏ j, w.1 j ^ m j)) := by ring
      _ = _ := by rw [hsq]
  have hsum' := hsum.congr_fun fun m => (hterm m).symm
  have heq_tsum : (bergmanKernelVec hα w).representative z.1 =
      ∑' m : MultiIndex d,
        ((Real.Gamma ((d : ℝ) + (∑ j, m j : ℕ) + α + 1) /
            (((∏ j, (m j).factorial : ℕ) : ℝ) * Real.Gamma ((d : ℝ) + α + 1)) : ℝ) : ℂ) *
          ((∏ j : Fin d, z.1 j ^ m j) * starRingEnd ℂ (∏ j : Fin d, w.1 j ^ m j)) :=
    hsum'.tsum_eq.symm
  rw [heq_tsum]
  have hs : Summable (fun m : MultiIndex d =>
      ((Real.Gamma ((d : ℝ) + (∑ j, m j : ℕ) + α + 1) /
          (((∏ j, (m j).factorial : ℕ) : ℝ) * Real.Gamma ((d : ℝ) + α + 1)) : ℝ) : ℂ) *
        ((∏ j : Fin d, z.1 j ^ m j) * starRingEnd ℂ (∏ j : Fin d, w.1 j ^ m j))) :=
    hsum'.summable
  let f : MultiIndex d → ℂ := fun m =>
    ((Real.Gamma ((d : ℝ) + (∑ j, m j : ℕ) + α + 1) /
        (((∏ j, (m j).factorial : ℕ) : ℝ) * Real.Gamma ((d : ℝ) + α + 1)) : ℝ) : ℂ) *
      ((∏ j : Fin d, z.1 j ^ m j) * starRingEnd ℂ (∏ j : Fin d, w.1 j ^ m j))
  let e : (Σ k : ℕ, ↥(Finset.finAntidiagonal d k)) ≃ MultiIndex d :=
    { toFun := fun p => p.2.1
      invFun := fun m => ⟨∑ j, m j, ⟨m, Finset.mem_finAntidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨k, m, hm⟩ => by
        have hk : ∑ j, m j = k := Finset.mem_finAntidiagonal.mp hm
        subst hk
        rfl
      right_inv := fun m => rfl }
  have hfib : (∑' m : MultiIndex d, f m) =
      ∑' k : ℕ, ∑ m ∈ Finset.finAntidiagonal d k, f m := by
    have hs_sigma :
        Summable (fun p : (Σ k : ℕ, ↥(Finset.finAntidiagonal d k)) => f (e p)) :=
      hs.comp_injective e.injective
    rw [← e.tsum_eq f,
      Summable.tsum_sigma' (fun k => (hasSum_fintype _).summable) hs_sigma]
    refine tsum_congr fun k => ?_
    simp only [e, Equiv.coe_fn_mk]
    rw [tsum_fintype, Finset.sum_coe_sort_eq_attach (Finset.finAntidiagonal d k) fun m => f m.1,
      Finset.sum_attach (Finset.finAntidiagonal d k) f]
  rw [hfib]
  have hdeg : ∀ k : ℕ,
      (∑ m ∈ Finset.finAntidiagonal d k, f m) =
        Ring.choose ((d : ℂ) + 1 + (α : ℂ) + (k : ℂ) - 1) k * ⟪w.1, z.1⟫_ℂ ^ k := by
    intro k
    have ha_pos : 0 < ((d : ℝ) + α) + 1 := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hchoose :
        ((Real.Gamma ((d : ℝ) + (k : ℝ) + α + 1) /
            ((k.factorial : ℝ) * Real.Gamma ((d : ℝ) + α + 1)) : ℝ) : ℂ) =
          Ring.choose ((d : ℂ) + 1 + (α : ℂ) + (k : ℂ) - 1) k := by
      have hreal := ringChoose_add_nat_eq_gamma_div (a := (d : ℝ) + α) ha_pos k
      have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
      rw [Complex.ofReal_choose] at hcast
      have harg : (((d : ℝ) + α + (k : ℝ) : ℝ) : ℂ) = (d : ℂ) + 1 + (α : ℂ) + (k : ℂ) - 1 := by
        push_cast; ring
      have hga : (d : ℝ) + α + 1 + (k : ℝ) = (d : ℝ) + (k : ℝ) + α + 1 := by ring
      have hga0 : (d : ℝ) + α + 1 = (d : ℝ) + α + 1 := rfl
      rw [harg, hga] at hcast
      exact hcast.symm
    have hsum_anti :
        ∑ m ∈ Finset.finAntidiagonal d k, f m =
          ((Real.Gamma ((d : ℝ) + (k : ℝ) + α + 1) /
            ((k.factorial : ℝ) * Real.Gamma ((d : ℝ) + α + 1)) : ℝ) : ℂ) *
            ∑ m ∈ Finset.finAntidiagonal d k,
              (((k.factorial : ℝ) / ((∏ j, (m j).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
                ((∏ j, z.1 j ^ m j) * starRingEnd ℂ (∏ j, w.1 j ^ m j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_eq : ∑ j, m j = k := Finset.mem_finAntidiagonal.mp hm
      dsimp only [f]
      rw [hm_eq]
      have hfac_ne : (((∏ j, (m j).factorial : ℕ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.prod_pos fun j _ => Nat.factorial_pos (m j)).ne'
      have hk_ne : ((k.factorial : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos k).ne'
      push_cast
      field_simp [hfac_ne, hk_ne]
    rw [hsum_anti, Complex.sum_multinomial_monomial_mul_conj d k z.1 w.1, hchoose]
  simp_rw [hdeg]
  have hpow := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((d : ℂ) + 1 + (α : ℂ))
  have hball : ⟪w.1, z.1⟫_ℂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hw1 : ‖w.1‖ < 1 := mem_ball_zero_iff.mp hw_ball
    have hz1 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp hz_ball
    calc
      ‖⟪w.1, z.1⟫_ℂ‖ ≤ ‖w.1‖ * ‖z.1‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖z.1‖ := mul_le_mul_of_nonneg_right hw1.le (norm_nonneg _)
      _ < 1 := by simpa using hz1
  have heball : ⟪w.1, z.1⟫_ℂ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hball)
  have hhas := hpow.hasSum heball
  simpa only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Fin.prod_const,
    smul_eq_mul, zero_add] using hhas.tsum_eq

/-- Canonical unitary identification $U_\alpha : A_\alpha^2(\mathbb{B}_d) \xrightarrow{\sim} H_d^2$
sending $e_m^\alpha \mapsto e_m$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanToDruryArveson (d : ℕ) {α : ℝ} (hα : -1 < α) :
    WeightedBergmanSpace d α ≃ₗᵢ[ℂ] DruryArvesonSpace d :=
  (bergmanHilbertBasis d hα).repr.trans (daHilbertBasis d).repr.symm

@[simp]
theorem bergmanToDruryArveson_apply_basis (d : ℕ) {α : ℝ} (hα : -1 < α) (m : MultiIndex d) :
    bergmanToDruryArveson d hα (bergmanBasis d α m) = daBasis d m := by
  rw [bergmanToDruryArveson, LinearIsometryEquiv.trans_apply, ← bergmanHilbertBasis_apply d hα m,
    HilbertBasis.repr_self, ← daHilbertBasis_apply d m, HilbertBasis.repr_symm_single]

@[simp]
theorem bergmanToDruryArveson_symm_apply_basis (d : ℕ) {α : ℝ} (hα : -1 < α) (m : MultiIndex d) :
    (bergmanToDruryArveson d hα).symm (daBasis d m) = bergmanBasis d α m := by
  rw [← bergmanToDruryArveson_apply_basis d hα m, LinearIsometryEquiv.symm_apply_apply]

/-- The $i$-th coordinate shift operator $S_i^\alpha : A_\alpha^2(\mathbb{B}_d) \to
A_\alpha^2(\mathbb{B}_d)$ defined directly on the weighted Bergman space as Toeplitz
multiplication by the coordinate function $z \mapsto z_i$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanShiftOp {d : ℕ} {α : ℝ} (_hα : -1 < α) (i : Fin d) :
    WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α :=
  Complex.ballToeplitz d α (Complex.ballCoordSymbol d α i)

/-- Pointwise evaluation of $S_i^\alpha u$ on $\mathbb{B}_d$: $(S_i^\alpha u)(z) = z_i u(z)$. -/
theorem bergmanShiftOp_representative {d : ℕ} {α : ℝ} (hα : -1 < α) (i : Fin d)
    (u : WeightedBergmanSpace d α) {z : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (bergmanShiftOp hα i u).representative z = z i * u.representative z := by
  let vFun : EuclideanSpace ℂ (Fin d) → ℂ := fun w => w i * u.representative w
  have hv_diff : DifferentiableOn ℂ vFun (Metric.ball 0 1) :=
    (PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : Fin d => ℂ) i).differentiable.differentiableOn.mul
      u.differentiableOn_representative
  have hu_mem : MemLp u.representative 2 (Complex.ballBergmanMeasure d α) :=
    (Lp.memLp u.1).ae_eq u.coeFn_ae_eq_representative
  have hv_mem : MemLp vFun 2 (Complex.ballBergmanMeasure d α) := by
    refine hu_mem.mono
      ((Complex.aestronglyMeasurable_ballBergmanMeasure_of_continuousOn
        hv_diff.continuousOn)) ?_
    filter_upwards [Complex.ae_mem_ball_ballBergmanMeasure d α] with w hw
    rw [norm_mul]
    have hwi : ‖w i‖ ≤ 1 :=
      (PiLp.norm_apply_le w i).trans (mem_ball_zero_iff.mp hw).le
    exact mul_le_of_le_one_left (norm_nonneg _) hwi
  let v : WeightedBergmanSpace d α := Complex.BallBergmanSpace.of vFun hv_diff hv_mem
  have heq : bergmanShiftOp hα i u = v := by
    refine ext_inner_left ℂ fun w => ?_
    rw [bergmanShiftOp, Complex.inner_ballToeplitz_eq_integral_representative]
    have hae :
        (fun x : EuclideanSpace ℂ (Fin d) =>
          star (w.representative x) * (Complex.ballCoordSymbol d α i x * u.representative x))
        =ᵐ[Complex.ballBergmanMeasure d α]
          fun x => star (w.1 x) * v.1 x := by
      filter_upwards [Complex.coeFn_ballCoordSymbol d α i, w.coeFn_ae_eq_representative,
        Complex.BallBergmanSpace.coeFn_of vFun hv_diff hv_mem] with x hx_coord hx_w hx_v
      rw [hx_coord, hx_w, hx_v]
    rw [integral_congr_ae hae]
    change _ = ⟪w.1, v.1⟫_ℂ
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [RCLike.inner_apply', Complex.star_def]
  rw [heq]
  exact Complex.BallBergmanSpace.representative_of hα vFun hv_diff hv_mem hz

/-- Exact action of $S_i^\alpha$ on the orthonormal basis $e_m^\alpha$ of
$A_\alpha^2(\mathbb{B}_d)$, derived from $(S_i^\alpha e_m^\alpha)(z) = z_i e_m^\alpha(z)$:
$$S_i^\alpha e_m^\alpha =
  \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}\, e_{m + \epsilon_i}^\alpha.$$ -/
theorem bergmanShiftOp_apply_basis {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) (m : MultiIndex d) :
    bergmanShiftOp hα i (bergmanBasis d α m) =
      ((Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ)) •
        bergmanBasis d α (m + basisIndex i) := by
  refine Complex.BallBergmanSpace.ext_of_representative_eq fun z hz => ?_
  rw [bergmanShiftOp_representative hα i (bergmanBasis d α m) hz,
    Complex.BallBergmanSpace.representative_smul hα _ _ hz,
    bergmanBasis_representative hα m hz,
    bergmanBasis_representative hα (m + basisIndex i) hz]
  have hprod :
      z i * ∏ j : Fin d, z j ^ m j = ∏ j : Fin d, z j ^ (m + basisIndex i) j := by
    have hsplit :
        ∏ j : Fin d, z j ^ (m + basisIndex i) j =
          z i ^ (m + basisIndex i) i *
            ∏ j ∈ Finset.univ.erase i, z j ^ (m + basisIndex i) j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hsplit0 :
        ∏ j : Fin d, z j ^ m j =
          z i ^ m i * ∏ j ∈ Finset.univ.erase i, z j ^ m j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        ∏ j ∈ Finset.univ.erase i, z j ^ (m + basisIndex i) j =
          ∏ j ∈ Finset.univ.erase i, z j ^ m j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [basisIndex_of_ne hne]
    rw [hsplit, hsplit0, hrest, Pi.add_apply, basisIndex_self, pow_succ']
    ring
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hm_nonneg : (0 : ℝ) ≤ (multiWeight m : ℝ) := Nat.cast_nonneg _
  have hden0 : (0 : ℝ) < (d : ℝ) + α + 1 := by linarith
  have hden_m : (0 : ℝ) < (d : ℝ) + (multiWeight m : ℝ) + α + 1 := by linarith
  have hgamma_num :
      Real.Gamma ((d : ℝ) + (multiWeight (m + basisIndex i) : ℝ) + α + 1) =
        ((d : ℝ) + (multiWeight m : ℝ) + α + 1) *
          Real.Gamma ((d : ℝ) + (multiWeight m : ℝ) + α + 1) := by
    rw [multiWeight_add_basisIndex]
    have hadd : (d : ℝ) + ((multiWeight m + 1 : ℕ) : ℝ) + α + 1 =
        ((d : ℝ) + (multiWeight m : ℝ) + α + 1) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hden_m.ne']
  have hfac_m : (multiFactorial (m + basisIndex i) : ℝ) =
      ((m i : ℝ) + 1) * (multiFactorial m : ℝ) := by
    exact_mod_cast multiFactorial_add_basisIndex m i
  have hsqrt_real :
      Real.sqrt (((m i : ℝ) + 1) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) *
          Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight (m + basisIndex i) : ℝ) + α + 1) /
            ((multiFactorial (m + basisIndex i) : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) =
        Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight m : ℝ) + α + 1) /
          ((multiFactorial m : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hgamma_num, hfac_m]
    have hmi1 : ((m i : ℝ) + 1) ≠ 0 := by positivity
    have hfac_ne : (multiFactorial m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_pos m).ne'
    have hga_ne : Real.Gamma ((d : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hden0).ne'
    field_simp [hden_m.ne', hmi1, hfac_ne, hga_ne]
  have hcoeff :
      (Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ) *
          (Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight (m + basisIndex i) : ℝ) + α + 1) /
            ((multiFactorial (m + basisIndex i) : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) : ℂ) =
        (Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight m : ℝ) + α + 1) /
          ((multiFactorial m : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) : ℂ) := by
    exact_mod_cast hsqrt_real
  calc
    z i * ((Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight m : ℝ) + α + 1) /
          ((multiFactorial m : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) : ℂ) *
          ∏ j : Fin d, z j ^ m j)
      = (Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight m : ℝ) + α + 1) /
          ((multiFactorial m : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) : ℂ) *
          (z i * ∏ j : Fin d, z j ^ m j) := by ring
    _ = ((Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ) *
          (Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight (m + basisIndex i) : ℝ) + α + 1) /
            ((multiFactorial (m + basisIndex i) : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) : ℂ)) *
          ∏ j : Fin d, z j ^ (m + basisIndex i) j := by rw [hprod, hcoeff]
    _ = (Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ) *
          ((Real.sqrt (Real.Gamma ((d : ℝ) + (multiWeight (m + basisIndex i) : ℝ) + α + 1) /
            ((multiFactorial (m + basisIndex i) : ℝ) * Real.Gamma ((d : ℝ) + α + 1))) : ℂ) *
            ∏ j : Fin d, z j ^ (m + basisIndex i) j) := by ring

/-- The $i$-th weighted Bergman shift operator $S_i^\alpha$ ($d \ge 1$, $\alpha > -1$), transferred
to $H_d^2$ via $U_\alpha : e_m^\alpha \mapsto e_m$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanShift {d : ℕ} {α : ℝ} (hα : -1 < α) (i : Fin d) :
    DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
  (bergmanToDruryArveson d hα).toLinearIsometry.toContinuousLinearMap.comp
    ((bergmanShiftOp hα i).comp
      (bergmanToDruryArveson d hα).symm.toLinearIsometry.toContinuousLinearMap)

/-- Action of the $U_\alpha$-transferred Bergman shift $S_i^\alpha$ on the Drury–Arveson basis:
$$S_i^\alpha e_m =
  \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}\, e_{m + \epsilon_i}.$$ -/
theorem bergmanShift_apply_basis {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) (m : MultiIndex d) :
    bergmanShift hα i (daBasis d m) =
      ((Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ)) •
        daBasis d (m + basisIndex i) := by
  rw [bergmanShift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change bergmanToDruryArveson d hα
      (bergmanShiftOp hα i ((bergmanToDruryArveson d hα).symm (daBasis d m))) = _
  rw [bergmanToDruryArveson_symm_apply_basis, bergmanShiftOp_apply_basis hα i m, map_smul,
    bergmanToDruryArveson_apply_basis]

/-! ### 2. Compact Perturbation Factorization $S_i^\alpha = S_i(I + K_i)$ -/

/-- Asymptotic ratio of the Drury–Arveson and weighted Bergman shift weights as $|m| \to \infty$
(Section 3, p. 11):
$$\lim_{|m| \to \infty} \frac{\sqrt{\frac{m_i + 1}{|m| + 1}}}
{\sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}} = 1.$$ -/
theorem tendsto_bergman_shift_coeff_ratio (d : ℕ) {α : ℝ} (_hα : -1 < α) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (((d : ℝ) + (n : ℝ) + α + 1) / ((n : ℝ) + 1)))
      atTop (nhds 1) := by
  have hrew :
      ∀ n : ℕ,
        ((d : ℝ) + (n : ℝ) + α + 1) / ((n : ℝ) + 1) =
          1 + ((d : ℝ) + α) / ((n : ℝ) + 1) := by
    intro n
    have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hinner :
      Tendsto (fun n : ℕ => ((d : ℝ) + (n : ℝ) + α + 1) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    simp_rw [hrew]
    have hinf : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hinf)
  have hsqrt := hinner.sqrt
  rwa [Real.sqrt_one] at hsqrt

/-- Diagonal perturbation coefficient $\delta_{m,\alpha} =
\sqrt{\frac{|m| + 1}{d + |m| + \alpha + 1}} - 1 \in [-1, 0]$. -/
private noncomputable def bergmanDiagDiff (d : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) - 1

private theorem abs_bergmanDiagDiff_le_one {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) (n : ℕ) :
    |bergmanDiagDiff d α n| ≤ 1 := by
  unfold bergmanDiagDiff
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hnum_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (d : ℝ) + (n : ℝ) + α + 1 := by linarith
  have hle : ((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  have hs0 : 0 ≤ Real.sqrt (((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) ≤ 1 :=
    Real.sqrt_le_one.mpr hle
  rw [abs_le]
  constructor <;> linarith

private theorem tendsto_bergmanDiagDiff (d : ℕ) [NeZero d] {α : ℝ} (hα : -1 < α) :
    Tendsto (bergmanDiagDiff d α) atTop (nhds 0) := by
  unfold bergmanDiagDiff
  have hrew :
      ∀ n : ℕ,
        ((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1) =
          1 - ((d : ℝ) + α) / ((d : ℝ) + (n : ℝ) + α + 1) := by
    intro n
    have hd : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : ((d : ℝ) + (n : ℝ) + α + 1) ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hinner :
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) atTop (nhds 1) := by
    simp_rw [hrew]
    have hinf : Tendsto (fun n : ℕ => ((d : ℝ) + (n : ℝ) + α + 1)) atTop atTop :=
      ((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hinf)
  have hsqrt := hinner.sqrt
  rw [Real.sqrt_one] at hsqrt
  simpa using hsqrt.sub (tendsto_const_nhds (x := (1 : ℝ)))

private theorem memℓp_bergmanPerturbationFun {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (f : DruryArvesonSpace d) :
    Memℓp (fun w : MultiIndex d => (bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hf : Summable (fun w : MultiIndex d => ‖f.toLp w‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp f.toLp).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun w => ?_) hf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have h1 := abs_bergmanDiagDiff_le_one (d := d) hα (multiWeight w)
  have h0 : 0 ≤ |bergmanDiagDiff d α (multiWeight w)| := abs_nonneg _
  have hsq : |bergmanDiagDiff d α (multiWeight w)| ^ 2 ≤ 1 := by nlinarith
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

/-- The diagonal compact perturbation operator $K_{i,\alpha} \in \mathcal{K}(H_d^2)$ satisfying
$S_i^\alpha = S_i(I + K_{i,\alpha})$ (Section 3, p. 11). -/
@[nolint defsWithUnderscore]
noncomputable def bergmanPerturbation {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) (_i : Fin d) :
    DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨⟨fun w => (bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w,
          memℓp_bergmanPerturbationFun hα f⟩⟩
      map_add' := fun f g => by
        apply Complex.DruryArvesonSpace.toLp_injective
        ext w
        simp only [Complex.DruryArvesonSpace.toLp_add, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun c f => by
        apply Complex.DruryArvesonSpace.toLp_injective
        ext w
        simp only [Complex.DruryArvesonSpace.toLp_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
    1
    (fun f => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      let out : DruryArvesonSpace d :=
        ⟨⟨fun w => (bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w,
          memℓp_bergmanPerturbationFun hα f⟩⟩
      change ‖out‖ ≤ ‖f‖
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2,
        ← Complex.DruryArvesonSpace.norm_toLp f,
        ← Complex.DruryArvesonSpace.norm_toLp out,
        lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, out]
      have hsum_k :
          Summable (fun w : MultiIndex d =>
            ‖(bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_bergmanPerturbationFun hα f).summable h2
      have hsum_f : Summable (fun w : MultiIndex d => ‖f.toLp w‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f.toLp).summable h2
      refine Summable.tsum_le_tsum (fun w => ?_) hsum_k hsum_f
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have h1 := abs_bergmanDiagDiff_le_one (d := d) hα (multiWeight w)
      have h0 : 0 ≤ |bergmanDiagDiff d α (multiWeight w)| := abs_nonneg _
      have hsq : |bergmanDiagDiff d α (multiWeight w)| ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hsq)

/-- Every perturbation operator $K_{i,\alpha}$ is compact on $H_d^2$. -/
theorem bergmanPerturbation_mem_compactTwoSidedIdeal {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) (i : Fin d) :
    bergmanPerturbation hα i ∈
      ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
  rw [← SetLike.mem_coe,
    ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_bergmanDiagDiff d hα) (ε / 2) (by positivity)
  let R : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    ∑ w ∈ multiIndexLeFinset d N₀,
      (bergmanDiagDiff d α (multiWeight w) : ℂ) •
        InnerProductSpace.rankOne ℂ (daBasis d w) (daBasis d w)
  have hR_fin : (R : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d).HasFiniteRange := by
    have hle :
        LinearMap.range (R : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d) ≤
          degreeSubspace d N₀ := by
      rintro _ ⟨x, rfl⟩
      dsimp only [R]
      rw [ContinuousLinearMap.toLinearMap_sum, LinearMap.sum_apply]
      refine sum_mem fun w hw => ?_
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply]
      exact Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (daBasis_mem_degreeSubspace (mem_multiIndexLeFinset.mp hw)))
    let _ : FiniteDimensional ℂ (degreeSubspace d N₀) := finiteDimensional_degreeSubspace d N₀
    exact Submodule.fg_iff_finiteDimensional _ |>.mpr (Submodule.finiteDimensional_of_le hle)
  refine ⟨R, hR_fin, ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖bergmanPerturbation hα i - R‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) h2,
      ← Complex.DruryArvesonSpace.norm_toLp ((bergmanPerturbation hα i - R) f),
      ← Complex.DruryArvesonSpace.norm_toLp f,
      lp.norm_rpow_eq_tsum h2, Real.mul_rpow (by positivity) (norm_nonneg _),
      lp.norm_rpow_eq_tsum h2, ← tsum_mul_left]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum_diff :
        Summable (fun w : MultiIndex d =>
          ‖((bergmanPerturbation hα i - R) f).toLp w‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp ((bergmanPerturbation hα i - R) f).toLp).summable h2
    have hf2 : Summable (fun w : MultiIndex d => ‖f.toLp w‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f.toLp).summable h2
    have hsum_f : Summable (fun w : MultiIndex d => (ε / 2) ^ 2 * ‖f.toLp w‖ ^ 2) :=
      hf2.mul_left _
    refine Summable.tsum_le_tsum (fun w => ?_) hsum_diff hsum_f
    have hRw : (R f).toLp w =
        if w ∈ multiIndexLeFinset d N₀ then
          (bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w
        else 0 := by
      dsimp only [R]
      rw [sum_apply]
      have htoLp_sum : ∀ (s : Finset (MultiIndex d))
          (g : MultiIndex d → DruryArvesonSpace d),
          (∑ u ∈ s, g u).toLp = ∑ u ∈ s, (g u).toLp := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [htoLp_sum, lp.coeFn_sum, Finset.sum_apply]
      have hterm :
          ∀ u ∈ multiIndexLeFinset d N₀,
            (((bergmanDiagDiff d α (multiWeight u) : ℂ) •
              InnerProductSpace.rankOne ℂ (daBasis d u) (daBasis d u)) f).toLp w =
            if w = u then (bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w else 0 := by
        intro u _
        rw [smul_apply, Complex.DruryArvesonSpace.toLp_smul, lp.coeFn_smul, Pi.smul_apply,
          InnerProductSpace.rankOne_apply, inner_daBasis_left,
          Complex.DruryArvesonSpace.toLp_smul, lp.coeFn_smul, Pi.smul_apply, daBasis_apply]
        by_cases huw : w = u
        · subst huw; simp [mul_comm]
        · simp [huw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (multiIndexLeFinset d N₀) w]
    have hdiff_w : ((bergmanPerturbation hα i - R) f).toLp w =
        if w ∈ multiIndexLeFinset d N₀ then 0
        else (bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w := by
      rw [sub_apply, Complex.DruryArvesonSpace.toLp_sub, lp.coeFn_sub, Pi.sub_apply, hRw]
      change (bergmanDiagDiff d α (multiWeight w) : ℂ) * f.toLp w - _ = _
      split_ifs <;> simp
    rw [hdiff_w]
    split_ifs with hw
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hgt : N₀ ≤ multiWeight w := by
        rw [mem_multiIndexLeFinset] at hw
        omega
      have hbd := hN₀ (multiWeight w) hgt
      rw [Real.dist_eq, sub_zero] at hbd
      have hsq : |bergmanDiagDiff d α (multiWeight w)| ^ 2 ≤ (ε / 2) ^ 2 := by
        nlinarith [abs_nonneg (bergmanDiagDiff d α (multiWeight w))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  linarith

/-- **Section 3 (Compact perturbation identity)**: For every $i \in \{1, \dots, d\}$ and
$\alpha > -1$,
$$S_i^\alpha = S_i(I + K_{i,\alpha}).$$ -/
theorem bergmanShift_eq_daShift_mul_one_add_compact {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) (i : Fin d) :
    bergmanShift hα i = daShift i * (1 + bergmanPerturbation hα i) := by
  apply ext_daBasis
  intro m
  rw [bergmanShift_apply_basis hα i m]
  have hKm :
      bergmanPerturbation hα i (daBasis d m) =
        (bergmanDiagDiff d α (multiWeight m) : ℂ) • daBasis d m := by
    apply Complex.DruryArvesonSpace.toLp_injective
    ext w
    change (bergmanDiagDiff d α (multiWeight w) : ℂ) * ((daBasis d m).toLp w) = _
    rw [Complex.DruryArvesonSpace.toLp_smul, lp.coeFn_smul, Pi.smul_apply, daBasis_apply]
    by_cases hwm : m = w
    · subst hwm; simp
    · simp [hwm]
  rw [mul_apply_eq_comp, add_apply, one_apply_eq_self, hKm,
    map_add, map_smul, daShift_apply_basis, smul_smul]
  have h1s :
      (Real.sqrt ((m i + 1 : ℝ) / (multiWeight m + 1 : ℝ)) : ℂ) • daBasis d (m + basisIndex i) =
        (1 * (Real.sqrt ((m i + 1 : ℝ) / (multiWeight m + 1 : ℝ)) : ℂ)) •
          daBasis d (m + basisIndex i) := by
    rw [one_mul]
  conv_rhs =>
    lhs
    rw [h1s]
  rw [← add_smul, ← add_mul]
  congr 1
  have hcoeff :
      ((1 + (bergmanDiagDiff d α (multiWeight m) : ℂ)) *
        (Real.sqrt ((m i + 1 : ℝ) / (multiWeight m + 1 : ℝ)) : ℂ)) =
      (Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ) := by
    unfold bergmanDiagDiff
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    have hd : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hden1 : (0 : ℝ) < (multiWeight m : ℝ) + 1 := by positivity
    have hden2 : (0 : ℝ) < (d : ℝ) + (multiWeight m : ℝ) + α + 1 := by linarith
    have h1 :
        1 + (Real.sqrt (((multiWeight m : ℝ) + 1) /
          ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) - 1) =
        Real.sqrt (((multiWeight m : ℝ) + 1) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) := by
      ring
    rw [h1, ← Real.sqrt_mul (div_nonneg hden1.le hden2.le)]
    congr 1
    field_simp [hden1.ne', hden2.ne']
  exact hcoeff.symm

/-! ### 3. Bergman Toeplitz Algebra $\tau_d^\alpha$ and Szegő Limit Theorem -/

/-- The weighted Bergman Toeplitz $C^*$-algebra
$\tau_d^\alpha = C^*(1, S_1^\alpha, \dots, S_d^\alpha)$ ($\alpha > -1$), transferred unitarily to
$\mathcal{B}(H_d^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanToeplitzCStarAlgebra {d : ℕ} {α : ℝ} (hα : -1 < α) :
    StarSubalgebra ℂ (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :=
  (StarAlgebra.adjoin ℂ (Set.range (bergmanShift (d := d) hα))).topologicalClosure

instance isClosed_bergmanToeplitzCStarAlgebra {d : ℕ} {α : ℝ} (hα : -1 < α) :
    IsClosed (bergmanToeplitzCStarAlgebra (d := d) hα :
      Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) :=
  (StarAlgebra.adjoin ℂ (Set.range (bergmanShift (d := d) hα))).isClosed_topologicalClosure

/-- Every weighted Bergman shift $S_i^\alpha$ belongs to the Drury–Arveson Toeplitz algebra
$\mathcal{T}_d$. -/
theorem bergmanShift_mem_toeplitzCStarAlgebra {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) :
    bergmanShift (d := d) hα i ∈ toeplitzCStarAlgebra d := by
  rw [bergmanShift_eq_daShift_mul_one_add_compact hα i]
  exact mul_mem (daShift_mem_toeplitzCStarAlgebra i)
    (add_mem (one_mem _) (compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d
      (bergmanPerturbation_mem_compactTwoSidedIdeal hα i)))

/-- Consequently, $\tau_d^\alpha \subseteq \mathcal{T}_d$ for every $\alpha > -1$. -/
theorem bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) :
    bergmanToeplitzCStarAlgebra (d := d) hα ≤ toeplitzCStarAlgebra d := by
  have hgen :
      Set.range (bergmanShift (d := d) hα) ⊆
        (toeplitzCStarAlgebra d : Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) := by
    rintro _ ⟨i, rfl⟩
    exact bergmanShift_mem_toeplitzCStarAlgebra hα i
  have hadj :
      StarAlgebra.adjoin ℂ (Set.range (bergmanShift (d := d) hα)) ≤ toeplitzCStarAlgebra d :=
    (StarAlgebra.adjoin_le_iff (S := toeplitzCStarAlgebra d)).mpr hgen
  exact StarSubalgebra.topologicalClosure_minimal hadj (isClosed_toeplitzCStarAlgebra d)

/-- Each weighted Bergman shift $S_i^\alpha$ has continuous symbol $\pi(S_i^\alpha) = z_i$. -/
@[simp]
theorem continuousSymbol_bergmanShift {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) (i : Fin d) :
    continuousSymbol (bergmanShift (d := d) hα i) (bergmanShift_mem_toeplitzCStarAlgebra hα i) =
      sphereCoord i := by
  have h1 :
      (⟨bergmanShift (d := d) hα i, bergmanShift_mem_toeplitzCStarAlgebra hα i⟩ :
          toeplitzCStarAlgebra d) =
        ⟨daShift i, daShift_mem_toeplitzCStarAlgebra i⟩ *
          (1 + ⟨bergmanPerturbation hα i,
            compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d
              (bergmanPerturbation_mem_compactTwoSidedIdeal hα i)⟩) :=
    Subtype.ext (bergmanShift_eq_daShift_mul_one_add_compact hα i)
  simp only [continuousSymbol_def]
  rw [h1, map_mul, map_add, map_one, arvesonSymbolHom_daShift, ← continuousSymbol_def,
    continuousSymbol_of_mem_compactTwoSidedIdeal
      (bergmanPerturbation_mem_compactTwoSidedIdeal hα i),
    add_zero, mul_one]

/-- The weak$^*$ limit state $\chi_\alpha$ on the Bergman Toeplitz algebra $\tau_d^\alpha$,
obtained by restricting $\chi(T) = \int_{\partial\mathbb{B}_d} \pi(T)\,d\sigma$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanLimitState (d : ℕ) [NeZero d] {α : ℝ} (hα : -1 < α) :
    bergmanToeplitzCStarAlgebra (d := d) hα →ₚ[ℂ] ℂ where
  toFun T :=
    toeplitzLimitState d
      ⟨T.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T.2⟩
  map_add' T₁ T₂ :=
    map_add (toeplitzLimitState d)
      ⟨T₁.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T₁.2⟩
      ⟨T₂.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T₂.2⟩
  map_smul' c T :=
    map_smul (toeplitzLimitState d) c
      ⟨T.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T.2⟩
  monotone' {T₁ T₂} hle := by
    change (T₁.1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ≤ T₂.1 at hle
    exact (toeplitzLimitState d).monotone' hle

@[simp]
theorem bergmanLimitState_one (d : ℕ) [NeZero d] {α : ℝ} (hα : -1 < α) :
    bergmanLimitState d hα 1 = 1 :=
  toeplitzLimitState_one d

/-- $\{P_N\}_{N \ge 0}$ is a Følner sequence for the Bergman Toeplitz algebra $\tau_d^\alpha$. -/
theorem isFolnerSequence_degreeSubspace_bergmanToeplitzCStarAlgebra {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) :
    IsFolnerSequence (degreeSubspace d) (bergmanToeplitzCStarAlgebra (d := d) hα) := by
  have hDA : IsFolnerSequence (degreeSubspace d) (toeplitzCStarAlgebra d) :=
    isFolnerSequence_degreeSubspace_toeplitzCStarAlgebra d
  rw [isFolnerSequence_iff_one_sub] at hDA ⊢
  intro A hA
  exact hDA A (bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hA)

/-- **Section 3 (Szegő pair for $A_\alpha^2$)**: For every $d \ge 1$ and $\alpha > -1$,
$(\{P_N\}_{N \ge 0}, \chi_\alpha)$ is a Szegő pair for $\tau_d^\alpha$. -/
theorem isSzegoPair_degreeSubspace_bergmanToeplitzCStarAlgebra {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) :
    IsSzegoPair (degreeSubspace d) (bergmanToeplitzCStarAlgebra (d := d) hα)
      (bergmanLimitState d hα) := by
  have hRank : ∀ᶠ N in atTop, 0 < subspaceRank (degreeSubspace d) N :=
    Eventually.of_forall fun N => by
      change 0 < Module.finrank ℂ (degreeSubspace d N)
      rw [finrank_degreeSubspace]
      exact Nat.choose_pos (Nat.le_add_left d N)
  have hDA := isSzegoPair_degreeSubspace_toeplitzCStarAlgebra d
  rw [isSzegoPair_iff (degreeSubspace d) hRank (toeplitzCStarAlgebra d)
    (toeplitzLimitState d) (toeplitzLimitState_one d)] at hDA
  rw [isSzegoPair_iff (degreeSubspace d) hRank (bergmanToeplitzCStarAlgebra (d := d) hα)
    (bergmanLimitState d hα) (bergmanLimitState_one d hα)]
  refine ⟨fun T => ?_, isFolnerSequence_degreeSubspace_bergmanToeplitzCStarAlgebra hα⟩
  exact hDA.1 ⟨T.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T.2⟩

/-- **Section 3 (Szegő-type limit theorem on $A_\alpha^2$)**: For every $d \ge 1$, $\alpha > -1$,
positive operator $T \in \tau_d^\alpha$, and $g \in C(\mathbb{R}, \mathbb{R})$,
$$\lim_{N \to \infty} \int_{\mathbb{R}} g\, d\mu_T^N =
  \int_{\partial\mathbb{B}_d} (g \circ \pi(T))\, d\sigma.$$ -/
theorem tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)
    (hT_mem : T ∈ bergmanToeplitzCStarAlgebra (d := d) hα) (hT_pos : 0 ≤ T) (g : C(ℝ, ℝ)) :
    Tendsto
      (fun N : ℕ =>
        ∫ x, g x ∂(empiricalSpectralMeasure (degreeSubspace d) N
          ((isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
            (x := ⟨T, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem⟩)
            hT_pos).isSelfAdjoint)))
      atTop
      (nhds (∫ z : ComplexBallBoundary d,
        g ((continuousSymbol T
          (bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem) z).re)
          ∂(sphereMeasure d))) :=
  tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral d T
    ((isPositiveToeplitzLike_iff T).mpr
      ⟨bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem,
        isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
          (x := ⟨T, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem⟩)
          hT_pos⟩) g

/-! ### 4. Direct Bergman-Space Formulation and Shift Denominator Witness -/

/-- The Bergman Toeplitz $C^*$-algebra $\tau_d^\alpha = C^*(1, S_1^\alpha, \dots, S_d^\alpha)
\subseteq \mathcal{B}(A_\alpha^2(\mathbb{B}_d))$ acting directly on $A_\alpha^2(\mathbb{B}_d)$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanToeplitzOpCStarAlgebra {d : ℕ} {α : ℝ} (hα : -1 < α) :
    StarSubalgebra ℂ (WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α) :=
  (StarAlgebra.adjoin ℂ (Set.range (bergmanShiftOp (d := d) hα))).topologicalClosure

instance isClosed_bergmanToeplitzOpCStarAlgebra {d : ℕ} {α : ℝ} (hα : -1 < α) :
    IsClosed (bergmanToeplitzOpCStarAlgebra (d := d) hα :
      Set (WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α)) :=
  (StarAlgebra.adjoin ℂ (Set.range (bergmanShiftOp (d := d) hα))).isClosed_topologicalClosure

/-- Unitary conjugation $\mathrm{Ad}(U_\alpha) : \mathcal{B}(A_\alpha^2(\mathbb{B}_d)) \to
\mathcal{B}(H_d^2)$ sending $T \mapsto U_\alpha T U_\alpha^*$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanConjStarAlgEquiv (d : ℕ) {α : ℝ} (hα : -1 < α) :
    (WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α) ≃⋆ₐ[ℂ]
      (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :=
  let U := bergmanToDruryArveson d hα
  { toFun := fun T =>
      U.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp U.symm.toLinearIsometry.toContinuousLinearMap)
    invFun := fun T =>
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp U.toLinearIsometry.toContinuousLinearMap)
    left_inv := fun T => ContinuousLinearMap.ext fun x => by simp
    right_inv := fun T => ContinuousLinearMap.ext fun x => by simp
    map_mul' := fun T₁ T₂ => ContinuousLinearMap.ext fun x => by simp
    map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun x => by simp
    map_smul' := fun c T => ContinuousLinearMap.ext fun x => by simp
    map_star' := fun T => by
      refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
        ContinuousLinearMap.adjoint_inner_right]
      calc
        ⟪y, U (T.adjoint (U.symm x))⟫_ℂ
          = ⟪U.symm y, T.adjoint (U.symm x)⟫_ℂ := by
              rw [← U.symm.inner_map_map y (U (T.adjoint (U.symm x))),
                LinearIsometryEquiv.symm_apply_apply]
        _ = ⟪T (U.symm y), U.symm x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right T _ _
        _ = ⟪U (T (U.symm y)), x⟫_ℂ := by
            rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply] }

private theorem isometry_bergmanConjStarAlgEquiv (d : ℕ) {α : ℝ} (hα : -1 < α) :
    Isometry (bergmanConjStarAlgEquiv d hα) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun T => ?_
  let U := bergmanToDruryArveson d hα
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
    change ‖U (T (U.symm x))‖ ≤ ‖T‖ * ‖x‖
    rw [U.norm_map]
    exact (T.le_opNorm (U.symm x)).trans_eq (by rw [U.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have hnorm : ‖T x‖ = ‖(bergmanConjStarAlgEquiv d hα T) (U x)‖ := by
      change ‖T x‖ = ‖U (T (U.symm (U x)))‖
      rw [U.symm_apply_apply, U.norm_map]
    rw [hnorm]
    exact ((bergmanConjStarAlgEquiv d hα T).le_opNorm (U x)).trans_eq (by rw [U.norm_map])

theorem bergmanConjStarAlgEquiv_mem_bergmanToeplitzCStarAlgebra {d : ℕ}
    {α : ℝ} (hα : -1 < α) {T : WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α}
    (hT : T ∈ bergmanToeplitzOpCStarAlgebra (d := d) hα) :
    bergmanConjStarAlgEquiv d hα T ∈ bergmanToeplitzCStarAlgebra (d := d) hα := by
  have himg :
      bergmanConjStarAlgEquiv d hα '' (bergmanToeplitzOpCStarAlgebra (d := d) hα :
          Set (WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α)) ⊆
        (bergmanToeplitzCStarAlgebra (d := d) hα :
          Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) := by
    rintro _ ⟨A, hA, rfl⟩
    have hpre :
        bergmanToeplitzOpCStarAlgebra (d := d) hα ≤
          (bergmanToeplitzCStarAlgebra (d := d) hα).comap
            (bergmanConjStarAlgEquiv d hα).toStarAlgHom := by
      have hadj :
          StarAlgebra.adjoin ℂ (Set.range (bergmanShiftOp (d := d) hα)) ≤
            (bergmanToeplitzCStarAlgebra (d := d) hα).comap
              (bergmanConjStarAlgEquiv d hα).toStarAlgHom := by
        rw [StarAlgebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        change bergmanShift hα i ∈ bergmanToeplitzCStarAlgebra (d := d) hα
        exact subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
      have hcl : IsClosed (((bergmanToeplitzCStarAlgebra (d := d) hα).comap
          (bergmanConjStarAlgEquiv d hα).toStarAlgHom :
          StarSubalgebra ℂ (WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α)) :
          Set (WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α)) :=
        (isClosed_bergmanToeplitzCStarAlgebra (d := d) hα).preimage
          (isometry_bergmanConjStarAlgEquiv d hα).continuous
      exact StarSubalgebra.topologicalClosure_minimal hadj hcl
    exact hpre hA
  exact himg ⟨T, hT, rfl⟩

/-- Finite-rank degree subspace $H_N^\alpha = \mathrm{span}\{e_m^\alpha : |m| \le N\} \subseteq
A_\alpha^2(\mathbb{B}_d)$. -/
@[nolint defsWithUnderscore]
noncomputable def bergmanDegreeSubspace (d : ℕ) (α : ℝ) (N : ℕ) :
    Submodule ℂ (WeightedBergmanSpace d α) :=
  Submodule.span ℂ (Set.range (fun p : multiIndexLeFinset d N => bergmanBasis d α p.1))

instance instFiniteDimensionalBergmanDegreeSubspace (d : ℕ) (α : ℝ) (N : ℕ) :
    FiniteDimensional ℂ (bergmanDegreeSubspace d α N) :=
  FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

instance instCompleteSpaceBergmanDegreeSubspace (d : ℕ) (α : ℝ) (N : ℕ) :
    CompleteSpace (bergmanDegreeSubspace d α N) :=
  FiniteDimensional.completeSpace ℂ _

instance instHasOrthogonalProjectionBergmanDegreeSubspace (d : ℕ) (α : ℝ) (N : ℕ) :
    (bergmanDegreeSubspace d α N).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

private theorem map_bergmanDegreeSubspace (d : ℕ) {α : ℝ} (hα : -1 < α) (N : ℕ) :
    (bergmanDegreeSubspace d α N).map (bergmanToDruryArveson d hα).toLinearMap =
      degreeSubspace d N := by
  rw [bergmanDegreeSubspace, degreeSubspace_def, Submodule.map_span, ← Set.range_comp]
  refine congr_arg (Submodule.span ℂ) (Set.ext fun x => ?_)
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, (bergmanToDruryArveson_apply_basis d hα p.1).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, bergmanToDruryArveson_apply_basis d hα p.1⟩

private theorem finrank_bergmanDegreeSubspace (d : ℕ) [NeZero d] {α : ℝ} (hα : -1 < α) (N : ℕ) :
    Module.finrank ℂ (bergmanDegreeSubspace d α N) = Nat.choose (N + d) d := by
  have h1 := LinearEquiv.finrank_map_eq (bergmanToDruryArveson d hα).toLinearEquiv
    (bergmanDegreeSubspace d α N)
  change Module.finrank ℂ ((bergmanDegreeSubspace d α N).map
    (bergmanToDruryArveson d hα).toLinearMap) =
    Module.finrank ℂ (bergmanDegreeSubspace d α N) at h1
  rw [map_bergmanDegreeSubspace d hα N, finrank_degreeSubspace N] at h1
  exact h1.symm

private theorem starProjection_bergmanDegreeSubspace_conj (d : ℕ) {α : ℝ} (hα : -1 < α)
    (N : ℕ) (z : WeightedBergmanSpace d α) :
    bergmanToDruryArveson d hα ((bergmanDegreeSubspace d α N).starProjection z) =
      (degreeSubspace d N).starProjection (bergmanToDruryArveson d hα z) := by
  let U := bergmanToDruryArveson d hα
  let Pα := (bergmanDegreeSubspace d α N).starProjection
  let P := (degreeSubspace d N).starProjection
  have hmem1 : U (Pα z) ∈ degreeSubspace d N := by
    rw [← map_bergmanDegreeSubspace d hα N]
    exact Submodule.mem_map_of_mem ((bergmanDegreeSubspace d α N).starProjection_apply_mem z)
  have hdiff_mem : U (Pα z) - P (U z) ∈ degreeSubspace d N :=
    (degreeSubspace d N).sub_mem hmem1 ((degreeSubspace d N).starProjection_apply_mem (U z))
  have horth : ∀ v ∈ degreeSubspace d N, ⟪v, U (Pα z) - P (U z)⟫_ℂ = 0 := by
    intro v hv
    have hv_symm : U.symm v ∈ bergmanDegreeSubspace d α N := by
      have hy : v ∈ (bergmanDegreeSubspace d α N).map U.toLinearMap := by
        rw [map_bergmanDegreeSubspace d hα N]
        exact hv
      rcases Submodule.mem_map.mp hy with ⟨x, hx, hxv⟩
      have hEq : U.symm v = x := by
        apply U.injective
        rw [U.apply_symm_apply]
        exact hxv.symm
      exact hEq ▸ hx
    have h1 : ⟪v, U (Pα z)⟫_ℂ = ⟪v, U z⟫_ℂ := by
      calc
        ⟪v, U (Pα z)⟫_ℂ = ⟪U.symm v, Pα z⟫_ℂ := by
          rw [← U.inner_map_map (U.symm v) (Pα z), U.apply_symm_apply]
        _ = ⟪Pα (U.symm v), z⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            (isSelfAdjoint_starProjection _).star_eq]
        _ = ⟪U.symm v, z⟫_ℂ := by
          rw [(bergmanDegreeSubspace d α N).starProjection_eq_self_iff.mpr hv_symm]
        _ = ⟪v, U z⟫_ℂ := by
          rw [← U.inner_map_map (U.symm v) z, U.apply_symm_apply]
    have h2 : ⟪v, P (U z)⟫_ℂ = ⟪v, U z⟫_ℂ := by
      calc
        ⟪v, P (U z)⟫_ℂ = ⟪P v, U z⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            (isSelfAdjoint_starProjection _).star_eq]
        _ = ⟪v, U z⟫_ℂ := by
          rw [(degreeSubspace d N).starProjection_eq_self_iff.mpr hv]
    rw [inner_sub_right, h1, h2, sub_self]
  have hzero : ⟪U (Pα z) - P (U z), U (Pα z) - P (U z)⟫_ℂ = 0 :=
    horth (U (Pα z) - P (U z)) hdiff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private noncomputable def bergmanDegreeEquiv (d : ℕ) {α : ℝ} (hα : -1 < α) (N : ℕ) :
    bergmanDegreeSubspace d α N ≃ₗᵢ[ℂ] degreeSubspace d N where
  toFun x := ⟨bergmanToDruryArveson d hα x.1, by
    rw [← map_bergmanDegreeSubspace d hα N]
    exact Submodule.mem_map_of_mem x.2⟩
  invFun y := ⟨(bergmanToDruryArveson d hα).symm y.1, by
    have hy : y.1 ∈ (bergmanDegreeSubspace d α N).map (bergmanToDruryArveson d hα).toLinearMap := by
      rw [map_bergmanDegreeSubspace d hα N]
      exact y.2
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    have hEq : (bergmanToDruryArveson d hα).symm y.1 = x := by
      apply (bergmanToDruryArveson d hα).injective
      rw [(bergmanToDruryArveson d hα).apply_symm_apply]
      exact hxy.symm
    exact hEq ▸ hx⟩
  left_inv x := Subtype.ext ((bergmanToDruryArveson d hα).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((bergmanToDruryArveson d hα).apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext ((bergmanToDruryArveson d hα).map_add x₁.1 x₂.1)
  map_smul' c x := Subtype.ext ((bergmanToDruryArveson d hα).map_smul c x.1)
  norm_map' x := (bergmanToDruryArveson d hα).norm_map x.1

private theorem integral_empiricalSpectralMeasure_bergmanDegreeSubspace_eq {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) (N : ℕ)
    {T : WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α} (hT : IsSelfAdjoint T)
    (hT_conj : IsSelfAdjoint (bergmanConjStarAlgEquiv d hα T))
    (g : C(ℝ, ℝ)) :
    ∫ x, g x ∂(empiricalSpectralMeasure (bergmanDegreeSubspace d α) N hT) =
      ∫ x, g x ∂(empiricalSpectralMeasure (degreeSubspace d) N hT_conj) := by
  let μ₁ := empiricalSpectralMeasure (bergmanDegreeSubspace d α) N hT
  let μ₂ := empiricalSpectralMeasure (degreeSubspace d) N hT_conj
  let eN := (bergmanDegreeEquiv d hα N).toLinearEquiv
  let TN := T.compression (bergmanDegreeSubspace d α N).subtypeL
  let SN := (bergmanConjStarAlgEquiv d hα T).compression (degreeSubspace d N).subtypeL
  have hinter : ∀ x : bergmanDegreeSubspace d α N, SN (eN x) = eN (TN x) := by
    intro x
    apply Subtype.ext
    change ((bergmanConjStarAlgEquiv d hα T).compression (degreeSubspace d N).subtypeL
        (bergmanDegreeEquiv d hα N x) : DruryArvesonSpace d) =
      bergmanToDruryArveson d hα
        ((T.compression (bergmanDegreeSubspace d α N).subtypeL x : WeightedBergmanSpace d α))
    rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL,
      ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
    change (degreeSubspace d N).starProjection
        (bergmanConjStarAlgEquiv d hα T (bergmanToDruryArveson d hα x.1)) =
      bergmanToDruryArveson d hα ((bergmanDegreeSubspace d α N).starProjection (T x.1))
    have hconj : bergmanConjStarAlgEquiv d hα T (bergmanToDruryArveson d hα x.1) =
        bergmanToDruryArveson d hα (T x.1) := by
      change bergmanToDruryArveson d hα
          (T ((bergmanToDruryArveson d hα).symm (bergmanToDruryArveson d hα x.1))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [hconj, starProjection_bergmanDegreeSubspace_conj]
  have hinter_pow : ∀ (k : ℕ) (x : bergmanDegreeSubspace d α N),
      (SN ^ k) (eN x) = eN ((TN ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change SN ((SN ^ k) (eN x)) = eN (TN ((TN ^ k) x))
      rw [ih x, hinter]
  have hconj_pow : ∀ k : ℕ,
      ((SN ^ k : degreeSubspace d N →L[ℂ] degreeSubspace d N) :
          degreeSubspace d N →ₗ[ℂ] degreeSubspace d N) =
        eN.conj ((TN ^ k : bergmanDegreeSubspace d α N →L[ℂ] bergmanDegreeSubspace d α N) :
          bergmanDegreeSubspace d α N →ₗ[ℂ] bergmanDegreeSubspace d α N) := by
    intro k
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply]
    change (SN ^ k) y = eN ((TN ^ k) (eN.symm y))
    have h := hinter_pow k (eN.symm y)
    simpa only [LinearEquiv.apply_symm_apply] using h
  have hpow : ∀ k : ℕ, ∫ x, x ^ k ∂μ₁ = ∫ x, x ^ k ∂μ₂ := by
    intro k
    apply Complex.ofReal_injective
    rw [integral_pow_empiricalSpectralMeasure (bergmanDegreeSubspace d α) N hT k,
      integral_pow_empiricalSpectralMeasure (degreeSubspace d) N hT_conj k]
    have hrank_eq :
        subspaceRank (bergmanDegreeSubspace d α) N = subspaceRank (degreeSubspace d) N := by
      change Module.finrank ℂ (bergmanDegreeSubspace d α N) =
        Module.finrank ℂ (degreeSubspace d N)
      rw [finrank_bergmanDegreeSubspace d hα N, finrank_degreeSubspace N]
    rw [hrank_eq]
    congr 1
    rw [hconj_pow k, LinearMap.trace_conj']
  have hpoly : ∀ p : Polynomial ℝ, ∫ x, p.eval x ∂μ₁ = ∫ x, p.eval x ∂μ₂ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_empiricalSpectralMeasure, integral_empiricalSpectralMeasure] at hp hq ⊢
      rw [Finset.sum_add_distrib, add_div, hp, hq, ← add_div, ← Finset.sum_add_distrib]
    | monomial k c =>
      simp only [Polynomial.eval_monomial]
      rw [integral_empiricalSpectralMeasure, integral_empiricalSpectralMeasure]
      have hk := hpow k
      rw [integral_empiricalSpectralMeasure, integral_empiricalSpectralMeasure] at hk
      simp only [← Finset.mul_sum, mul_div_assoc, hk]
  have hRank1 : 0 < subspaceRank (bergmanDegreeSubspace d α) N := by
    change 0 < Module.finrank ℂ (bergmanDegreeSubspace d α N)
    rw [finrank_bergmanDegreeSubspace d hα N]
    exact Nat.choose_pos (Nat.le_add_left d N)
  have hRank2 : 0 < subspaceRank (degreeSubspace d) N := by
    change 0 < Module.finrank ℂ (degreeSubspace d N)
    rw [finrank_degreeSubspace N]
    exact Nat.choose_pos (Nat.le_add_left d N)
  refine eq_of_forall_dist_le fun ε hε => ?_
  let M : ℝ := ‖T‖ + 1
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M g g.continuous.continuousOn
    (ε / 3) (by positivity)
  have hnorm_conj : ‖bergmanConjStarAlgEquiv d hα T‖ = ‖T‖ := by
    have hdist := (isometry_bergmanConjStarAlgEquiv d hα).dist_eq T 0
    rwa [dist_zero_right, map_zero, dist_zero_right] at hdist
  have hcompl1 : μ₁ (Set.Icc (-M) M)ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr ?_)
      (empiricalSpectralMeasure_compl_Icc (bergmanDegreeSubspace d α) N hT)
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcompl2 : μ₂ (Set.Icc (-M) M)ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr ?_)
      (empiricalSpectralMeasure_compl_Icc (degreeSubspace d) N hT_conj)
    intro x hx
    rw [hnorm_conj] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : |∫ x, g x ∂μ₁ - ∫ x, p.eval x ∂μ₁| ≤ ε / 3 := by
    have heig_mem :
        ∀ i : Fin (subspaceRank (bergmanDegreeSubspace d α) N),
          (ContinuousLinearMap.isSymmetric_compression (bergmanDegreeSubspace d α N).subtypeL
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)).eigenvalues rfl i ∈
              Set.Icc (-M) M := by
      have hint0 :
          ∫ x, Set.indicator (Set.Icc (-M) M)ᶜ (fun _ => (1 : ℝ)) x ∂μ₁ = 0 := by
        rw [integral_indicator (measurableSet_Icc.compl), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, hcompl1, ENNReal.toReal_zero]
      rw [integral_empiricalSpectralMeasure] at hint0
      have hrank_pos : (0 : ℝ) < (subspaceRank (bergmanDegreeSubspace d α) N : ℝ) := by
        exact_mod_cast hRank1
      have hsum0 :
          ∑ i : Fin (subspaceRank (bergmanDegreeSubspace d α) N),
            Set.indicator (Set.Icc (-M) M)ᶜ (fun _ => (1 : ℝ))
              ((ContinuousLinearMap.isSymmetric_compression
                (bergmanDegreeSubspace d α N).subtypeL
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)).eigenvalues rfl i) =
              0 :=
        (div_eq_zero_iff.mp hint0).resolve_right hrank_pos.ne'
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _).mp hsum0
      intro i
      by_contra hnot
      have h1_eq := hall i (Finset.mem_univ i)
      rw [Set.indicator_of_mem hnot] at h1_eq
      exact one_ne_zero h1_eq
    have hrank_pos : (0 : ℝ) < (subspaceRank (bergmanDegreeSubspace d α) N : ℝ) := by
      exact_mod_cast hRank1
    rw [integral_empiricalSpectralMeasure, integral_empiricalSpectralMeasure,
      ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hrank_pos, div_le_iff₀ hrank_pos]
    calc
      |∑ i : Fin (subspaceRank (bergmanDegreeSubspace d α) N),
          (g ((ContinuousLinearMap.isSymmetric_compression (bergmanDegreeSubspace d α N).subtypeL
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)).eigenvalues rfl i) -
            p.eval ((ContinuousLinearMap.isSymmetric_compression
              (bergmanDegreeSubspace d α N).subtypeL
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)).eigenvalues rfl i))|
        ≤ ∑ i : Fin (subspaceRank (bergmanDegreeSubspace d α) N),
            |g ((ContinuousLinearMap.isSymmetric_compression (bergmanDegreeSubspace d α N).subtypeL
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)).eigenvalues rfl i) -
              p.eval ((ContinuousLinearMap.isSymmetric_compression
                (bergmanDegreeSubspace d α N).subtypeL
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)).eigenvalues
                  rfl i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (subspaceRank (bergmanDegreeSubspace d α) N), ε / 3 :=
          Finset.sum_le_sum fun i _ => by
            rw [abs_sub_comm]
            exact le_of_lt (hp _ (heig_mem i))
      _ = ε / 3 * (subspaceRank (bergmanDegreeSubspace d α) N : ℝ) := by
          simp [mul_comm]
  have h2 : |∫ x, p.eval x ∂μ₂ - ∫ x, g x ∂μ₂| ≤ ε / 3 := by
    have heig_mem :
        ∀ i : Fin (subspaceRank (degreeSubspace d) N),
          (ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_conj)).eigenvalues rfl i ∈
              Set.Icc (-M) M := by
      have hint0 :
          ∫ x, Set.indicator (Set.Icc (-M) M)ᶜ (fun _ => (1 : ℝ)) x ∂μ₂ = 0 := by
        rw [integral_indicator (measurableSet_Icc.compl), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, hcompl2, ENNReal.toReal_zero]
      rw [integral_empiricalSpectralMeasure] at hint0
      have hrank_pos : (0 : ℝ) < (subspaceRank (degreeSubspace d) N : ℝ) := by
        exact_mod_cast hRank2
      have hsum0 :
          ∑ i : Fin (subspaceRank (degreeSubspace d) N),
            Set.indicator (Set.Icc (-M) M)ᶜ (fun _ => (1 : ℝ))
              ((ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_conj)).eigenvalues
                  rfl i) = 0 :=
        (div_eq_zero_iff.mp hint0).resolve_right hrank_pos.ne'
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _).mp hsum0
      intro i
      by_contra hnot
      have h1_eq := hall i (Finset.mem_univ i)
      rw [Set.indicator_of_mem hnot] at h1_eq
      exact one_ne_zero h1_eq
    have hrank_pos : (0 : ℝ) < (subspaceRank (degreeSubspace d) N : ℝ) := by
      exact_mod_cast hRank2
    rw [integral_empiricalSpectralMeasure, integral_empiricalSpectralMeasure,
      ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hrank_pos, div_le_iff₀ hrank_pos]
    calc
      |∑ i : Fin (subspaceRank (degreeSubspace d) N),
          (p.eval ((ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_conj)).eigenvalues rfl i) -
            g ((ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_conj)).eigenvalues
                rfl i))|
        ≤ ∑ i : Fin (subspaceRank (degreeSubspace d) N),
            |p.eval ((ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_conj)).eigenvalues
                  rfl i) -
              g ((ContinuousLinearMap.isSymmetric_compression (degreeSubspace d N).subtypeL
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_conj)).eigenvalues
                  rfl i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (subspaceRank (degreeSubspace d) N), ε / 3 :=
          Finset.sum_le_sum fun i _ => le_of_lt (hp _ (heig_mem i))
      _ = ε / 3 * (subspaceRank (degreeSubspace d) N : ℝ) := by
          simp [mul_comm]
  rw [Real.dist_eq]
  change |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ ε
  have htri :
      |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤
        |∫ x, g x ∂μ₁ - ∫ x, p.eval x ∂μ₁| + |∫ x, p.eval x ∂μ₂ - ∫ x, g x ∂μ₂| := by
    have hsplit :
        ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ =
          (∫ x, g x ∂μ₁ - ∫ x, p.eval x ∂μ₁) + (∫ x, p.eval x ∂μ₂ - ∫ x, g x ∂μ₂) := by
      rw [hpoly p]; ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith

/-- **Section 3 (Szegő-type limit theorem directly on $A_\alpha^2(\mathbb{B}_d)$)**:
For every $d \ge 1$, $\alpha > -1$, positive operator $T \in \tau_d^\alpha \subseteq
\mathcal{B}(A_\alpha^2(\mathbb{B}_d))$, and $g \in C(\mathbb{R}, \mathbb{R})$,
the normalized empirical eigenvalue distributions of $P_N^\alpha T P_N^\alpha|_{H_N^\alpha}$
converge weakly to $\pi(U_\alpha T U_\alpha^*)_* \sigma$. -/
theorem tendsto_integral_empiricalSpectralMeasure_bergmanToeplitzOp {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α)
    (T : WeightedBergmanSpace d α →L[ℂ] WeightedBergmanSpace d α)
    (hT_mem : T ∈ bergmanToeplitzOpCStarAlgebra (d := d) hα) (hT_pos : 0 ≤ T) (g : C(ℝ, ℝ)) :
    Tendsto
      (fun N : ℕ =>
        ∫ x, g x ∂(empiricalSpectralMeasure (bergmanDegreeSubspace d α) N
          ((ContinuousLinearMap.nonneg_iff_isPositive.mp hT_pos).isSelfAdjoint)))
      atTop
      (nhds (∫ z : ComplexBallBoundary d,
        g ((continuousSymbol (bergmanConjStarAlgEquiv d hα T)
          (bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα
            (bergmanConjStarAlgEquiv_mem_bergmanToeplitzCStarAlgebra hα hT_mem)) z).re)
          ∂(sphereMeasure d))) := by
  have hUT_mem := bergmanConjStarAlgEquiv_mem_bergmanToeplitzCStarAlgebra hα hT_mem
  have hT_isPos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT_pos
  have hUT_isPos : (bergmanConjStarAlgEquiv d hα T).IsPositive := by
    have hmap : bergmanConjStarAlgEquiv d hα (star T) = star (bergmanConjStarAlgEquiv d hα T) :=
      (bergmanConjStarAlgEquiv d hα).map_star' T
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨isSelfAdjoint_iff.mpr (by rw [← hmap, hT_isPos.isSelfAdjoint.star_eq]), ?_⟩
    intro x
    change 0 ≤ ⟪bergmanToDruryArveson d hα
      (T ((bergmanToDruryArveson d hα).symm x)), x⟫_ℂ
    have hinner :
        ⟪bergmanToDruryArveson d hα (T ((bergmanToDruryArveson d hα).symm x)), x⟫_ℂ =
          ⟪T ((bergmanToDruryArveson d hα).symm x), (bergmanToDruryArveson d hα).symm x⟫_ℂ := by
      rw [← (bergmanToDruryArveson d hα).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    rw [hinner]
    have hT_nn := hT_isPos
    rw [ContinuousLinearMap.isPositive_iff'] at hT_nn
    exact hT_nn.2 _
  have hUT_pos : 0 ≤ bergmanConjStarAlgEquiv d hα T :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hUT_isPos
  have heq :
      (fun N : ℕ =>
        ∫ x, g x ∂(empiricalSpectralMeasure (bergmanDegreeSubspace d α) N
          ((ContinuousLinearMap.nonneg_iff_isPositive.mp hT_pos).isSelfAdjoint))) =
      fun N : ℕ =>
        ∫ x, g x ∂(empiricalSpectralMeasure (degreeSubspace d) N
          ((isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
            (x := ⟨bergmanConjStarAlgEquiv d hα T,
              bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hUT_mem⟩)
            hUT_pos).isSelfAdjoint)) := by
    funext N
    exact integral_empiricalSpectralMeasure_bergmanDegreeSubspace_eq hα N _ _ g
  rw [heq]
  exact tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz hα
    (bergmanConjStarAlgEquiv d hα T) hUT_mem hUT_pos g

/-- **Witness for `main.tex:538` Shift Denominator**: On the unweighted Bergman space
$A_0^2(\mathbb{B}_1)$ ($d = 1, \alpha = 0$), $\|S_0^0 e_0^0\|^2 = \frac{1}{2} =
\frac{0 + 1}{1 + 0 + 0 + 1} \neq \frac{0 + 1}{1 + 0 + 0 + 2} = \frac{1}{3}$. -/
theorem bergmanShift_denominator_witness :
    let hα : (-1 : ℝ) < 0 := by norm_num
    ‖bergmanShiftOp (d := 1) hα 0 (bergmanBasis 1 0 0)‖ ^ 2 = (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≠ (0 + 1 : ℝ) / (1 + 0 + 0 + 2) := by
  intro hα
  have hbasis := bergmanShiftOp_apply_basis hα (0 : Fin 1) (0 : MultiIndex 1)
  have hnorm_e1 : ‖bergmanBasis 1 0 (0 + basisIndex 0)‖ = 1 :=
    (bergmanBasis_orthonormal 1 hα).1 _
  rw [hbasis, norm_smul, Complex.norm_real, hnorm_e1, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  norm_num

end Papers.arxiv_2508_00708
