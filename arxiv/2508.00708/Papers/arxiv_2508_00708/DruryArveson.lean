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

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.UnitBallSpace.DruryArveson
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.Star.Subalgebra
public import Papers.arxiv_2508_00708.Combinatorics

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Drury–Arveson Space, Shift Tuple, and Toeplitz $C^*$-Algebra

This module formalizes the Drury–Arveson reproducing kernel Hilbert space $H_d^2$ of holomorphic
functions on the complex unit ball $\mathbb{B}_d$, its canonical orthonormal basis
$\{e_w\}_{w \in \mathbb{N}^d}$ with $e_w(z) = \sqrt{\frac{|w|!}{w!}}\, z^w$, the commuting
$d$-shift tuple $S = (S_1, \dots, S_d)$ acting by $(S_i f)(z) = z_i f(z)$, the unital Toeplitz
$C^*$-algebra $\mathcal{T}_d = C^*(1, S) \subseteq \mathcal{B}(H_d^2)$, the containment
$\mathcal{K}(H_d^2) \subseteq \mathcal{T}_d$, the finite-rank degree projections $P_N$, and the
normalized trace states $\chi_N$ from Sections 2 and 3 of Arya Gayathri Memana, *Szegő-Type Limit
Theorem in the Drury-Arveson space* (`arXiv:2508.00708`).

## Main declarations

* `Papers.arxiv_2508_00708.DruryArvesonSpace`, `daBasis`, `daBasis_apply_ball`,
  `daBasis_orthonormal`, `daHilbertBasis`, `ext_daBasis`: the Drury–Arveson holomorphic RKHS
  $H_d^2$ on $\mathbb{B}_d$ with reproducing kernel $(1 - \langle z, w \rangle)^{-1}$, its
  canonical weighted-monomial orthonormal basis $e_w$, and operator extensionality.
* `Papers.arxiv_2508_00708.daShift`, `daShift_apply_ball`, `daShift_comm`,
  `opNorm_daShift_le_one`, `daShift_apply_basis`, `star_daShift_apply_basis`, `daShiftMulti`,
  `norm_daShiftMulti_apply_basis_sq`, `inner_daShiftMulti_basis_eq_zero_of_ne`: the coordinate
  multiplication shifts $S_i f(z) = z_i f(z)$, multi-index powers $S^\alpha$, and their derived
  matrix coefficients.
* `Papers.arxiv_2508_00708.toeplitzCStarAlgebra`, `IsToeplitzLike`, `IsPositiveToeplitzLike`:
  Definition 2.1 and Definition 2.2 ($\mathcal{T}_d = C^*(1, S)$ and positive Toeplitz-like
  operators).
* `Papers.arxiv_2508_00708.one_sub_sum_daShift_mul_star_eq_rankOne`,
  `rankOne_daBasis_mem_toeplitzCStarAlgebra`, `rankOne_mem_toeplitzCStarAlgebra`,
  `compactTwoSidedIdeal_subset_toeplitzCStarAlgebra`: rank-one defect identity
  $I - \sum_i S_i S_i^* = P_0$ and $\mathcal{K}(H_d^2) \subseteq \mathcal{T}_d$.
* `Papers.arxiv_2508_00708.degreeSubspace`, `degreeProj`, `finrank_degreeSubspace`, `chiN`,
  `chiN_one`, `norm_chiN_le`: Section 2 projections $P_N$ of rank $\binom{N+d}{d}$ and Definition
  3.2 / Remark 2 states $\chi_N$.

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 2 (Drury–Arveson space, shifts, $H_N$, $P_N$): `DruryArvesonSpace`, `daBasis`,
    `daShift`, `daShiftMulti`, `degreeSubspace`, `degreeProj`, `finrank_degreeSubspace`.
  * Definitions 2.1 & 2.2: `toeplitzCStarAlgebra`, `IsToeplitzLike`, `IsPositiveToeplitzLike`.
  * Definition 3.2 & Remark 2: `chiN`, `chiN_one`, `norm_chiN_le`.
-/

public section

open Filter Finset Submodule
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2508_00708

/-! ### 1. Drury–Arveson Space and Canonical Orthonormal Basis -/

/-- The Drury–Arveson space $H_d^2$ of holomorphic functions on the open $d$-dimensional unit ball
$\mathbb{B}_d \subset \mathbb{C}^d$ with weighted $\ell^2$ Taylor coefficients and reproducing
kernel $K(z, w) = (1 - \langle z, w \rangle)^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev DruryArvesonSpace (d : ℕ) :=
  Complex.DruryArvesonSpace d

/-- Every function in $H_d^2$ is holomorphic on $\mathbb{B}_d$. -/
theorem differentiableOn_druryArveson (d : ℕ) (f : DruryArvesonSpace d) :
    DifferentiableOn ℂ (Complex.DruryArvesonSpace.evalFun f) (Complex.unitBall d) :=
  Complex.DruryArvesonSpace.differentiableOn_evalFun f

/-- Exact reproducing kernel formula $K(z, w) = (1 - \langle z, w \rangle)^{-1}$ on
$\mathbb{B}_d$. -/
theorem druryArveson_reproducing_kernel {d : ℕ} (z w : Complex.unitBall d) :
    (RKHS.kerFun (DruryArvesonSpace d) z 1) w = (1 - ⟪z.1, w.1⟫_ℂ)⁻¹ :=
  Complex.DruryArvesonSpace.kerFun_apply_eval z w

private theorem druryArvesonWeight_mul_multinomialCoeff (d : ℕ) (w : MultiIndex d) :
    Complex.druryArvesonWeight d w * (multinomialCoeff w : ℝ) = 1 := by
  rw [Complex.druryArvesonWeight_def]
  have hmul := multinomialCoeff_mul_multiFactorial w
  have hwt_ne : (Nat.factorial (multiWeight w) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcast : (multinomialCoeff w : ℝ) * (multiFactorial w : ℝ) =
      (Nat.factorial (multiWeight w) : ℝ) := by
    exact_mod_cast hmul
  change ((multiFactorial w : ℝ) / (Nat.factorial (multiWeight w) : ℝ)) *
      (multinomialCoeff w : ℝ) = 1
  rw [div_mul_eq_mul_div, mul_comm (multiFactorial w : ℝ), hcast, div_self hwt_ne]

private theorem sqrt_multinomialCoeff_mul_sqrt_weight (d : ℕ) (w : MultiIndex d) :
    Real.sqrt (multinomialCoeff w : ℝ) * Real.sqrt (Complex.druryArvesonWeight d w) = 1 := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm,
    druryArvesonWeight_mul_multinomialCoeff, Real.sqrt_one]

private theorem druryArvesonWeight_pos_local (d : ℕ) (w : MultiIndex d) :
    0 < Complex.druryArvesonWeight d w := by
  rw [Complex.druryArvesonWeight_def]
  exact div_pos (Nat.cast_pos.mpr (multiFactorial_pos w))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- The canonical orthonormal basis element $e_w(z) = \sqrt{\frac{|w|!}{w!}}\, z^w \in H_d^2$. -/
@[nolint defsWithUnderscore]
noncomputable def daBasis (d : ℕ) (w : MultiIndex d) : DruryArvesonSpace d :=
  (Real.sqrt (multinomialCoeff w : ℝ) : ℂ) • Complex.DruryArvesonSpace.monomial (n := d) w

theorem daBasis_apply_ball {d : ℕ} (w : MultiIndex d) (z : Complex.unitBall d) :
    daBasis d w z = (Real.sqrt (multinomialCoeff w : ℝ) : ℂ) * ∏ j : Fin d, z.1 j ^ w j := by
  rw [daBasis]
  change Complex.DruryArvesonSpace.evalFun
      ((Real.sqrt (multinomialCoeff w : ℝ) : ℂ) • Complex.DruryArvesonSpace.monomial w) z.1 = _
  rw [Complex.DruryArvesonSpace.evalFun_smul, Complex.DruryArvesonSpace.evalFun_monomial w z.2]

private theorem monomial_toLp_apply (d : ℕ) (w u : MultiIndex d) :
    (Complex.DruryArvesonSpace.monomial w).toLp u =
      if u = w then (Real.sqrt (Complex.druryArvesonWeight d w) : ℂ) else 0 := by
  have h1 := Complex.DruryArvesonSpace.inner_monomial_left u
    (Complex.DruryArvesonSpace.monomial w)
  rw [Complex.DruryArvesonSpace.inner_monomial_monomial,
    Complex.DruryArvesonSpace.ballTaylorCoeff_evalFun] at h1
  have hwu : (Complex.druryArvesonWeight d u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (druryArvesonWeight_pos_local d u).ne'
  have hsq : (Real.sqrt (Complex.druryArvesonWeight d u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (druryArvesonWeight_pos_local d u)).ne'
  by_cases hu : u = w
  · subst hu
    simp only [↓reduceIte] at h1 ⊢
    have hdiv : (Complex.DruryArvesonSpace.monomial u).toLp u /
        (Real.sqrt (Complex.druryArvesonWeight d u) : ℂ) = 1 :=
      mul_left_cancel₀ hwu (by simpa only [mul_one] using h1.symm)
    exact ((div_eq_iff hsq).mp hdiv).trans (one_mul _)
  · simp only [hu, ↓reduceIte] at h1 ⊢
    have hzero : (Complex.DruryArvesonSpace.monomial w).toLp u /
        (Real.sqrt (Complex.druryArvesonWeight d u) : ℂ) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left hwu
    exact (div_eq_zero_iff.mp hzero).resolve_right hsq

private theorem daBasis_toLp (d : ℕ) (w : MultiIndex d) :
    (daBasis d w).toLp = lp.single (E := fun _ : MultiIndex d => ℂ) 2 w 1 := by
  ext u
  rw [daBasis, Complex.DruryArvesonSpace.toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change (Real.sqrt (multinomialCoeff w : ℝ) : ℂ) *
      (Complex.DruryArvesonSpace.monomial w).toLp u = _
  rw [monomial_toLp_apply, lp.single_apply]
  by_cases hu : u = w
  · subst hu
    simp only [↓reduceIte, Pi.single_eq_same]
    exact_mod_cast sqrt_multinomialCoeff_mul_sqrt_weight d u
  · simp [hu]

/-- The canonical Hilbert basis of $H_d^2$ indexed by multi-indices $w \in \mathbb{N}^d$. -/
@[nolint defsWithUnderscore]
noncomputable def daHilbertBasis (d : ℕ) :
    HilbertBasis (MultiIndex d) ℂ (DruryArvesonSpace d) :=
  HilbertBasis.ofRepr (Complex.DruryArvesonSpace.toLpEquiv d)

theorem daHilbertBasis_apply (d : ℕ) (w : MultiIndex d) :
    daHilbertBasis d w = daBasis d w := by
  apply Complex.DruryArvesonSpace.toLp_injective
  have hrepr := (daHilbertBasis d).repr_self w
  have h1 : (daHilbertBasis d).repr (daHilbertBasis d w) =
      (daHilbertBasis d w).toLp := rfl
  rw [h1] at hrepr
  rw [hrepr, daBasis_toLp]

theorem daBasis_apply (d : ℕ) (u v : MultiIndex d) :
    (daBasis d u).toLp v = Pi.single (M := fun _ : MultiIndex d => ℂ) u (1 : ℂ) v := by
  rw [daBasis_toLp, lp.single_apply]

theorem daBasis_orthonormal (d : ℕ) : Orthonormal ℂ (daBasis d) := by
  simpa only [funext (daHilbertBasis_apply d)] using (daHilbertBasis d).orthonormal

@[simp]
theorem norm_daBasis (d : ℕ) (w : MultiIndex d) : ‖daBasis d w‖ = 1 :=
  (daBasis_orthonormal d).1 w

theorem inner_daBasis_eq_ite (d : ℕ) (u v : MultiIndex d) :
    ⟪daBasis d u, daBasis d v⟫_ℂ = if u = v then (1 : ℂ) else 0 := by
  classical
  rw [← Complex.DruryArvesonSpace.inner_toLp, daBasis_toLp, lp.inner_single_left, daBasis_apply]
  split_ifs with h
  · subst h; simp
  · rw [Pi.single_eq_of_ne (M := fun _ : MultiIndex d => ℂ) h, inner_zero_right]

@[simp]
theorem inner_daBasis_left (d : ℕ) (w : MultiIndex d) (f : DruryArvesonSpace d) :
    ⟪daBasis d w, f⟫_ℂ = f.toLp w := by
  rw [← Complex.DruryArvesonSpace.inner_toLp, daBasis_toLp, lp.inner_single_left]
  simp

@[simp]
theorem inner_daBasis_right (d : ℕ) (w : MultiIndex d) (f : DruryArvesonSpace d) :
    ⟪f, daBasis d w⟫_ℂ = starRingEnd ℂ (f.toLp w) := by
  rw [← inner_conj_symm, inner_daBasis_left]

/-- Two bounded linear operators on $H_d^2$ agree whenever they agree on every basis element
$e_w$. -/
theorem ext_daBasis {d : ℕ} {T₁ T₂ : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d}
    (h : ∀ w : MultiIndex d, T₁ (daBasis d w) = T₂ (daBasis d w)) :
    T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hsum : HasSum (fun w : MultiIndex d => f.toLp w • daBasis d w) f := by
    have hr := (daHilbertBasis d).hasSum_repr f
    have hcoeff : ∀ w : MultiIndex d, (daHilbertBasis d).repr f w = f.toLp w := fun w => by
      rw [HilbertBasis.repr_apply_apply, daHilbertBasis_apply, inner_daBasis_left]
    simpa only [hcoeff, daHilbertBasis_apply] using hr
  have h1 : HasSum (fun w : MultiIndex d => T₁ (f.toLp w • daBasis d w)) (T₁ f) := by
    simpa only [HasSum, Function.comp_def, map_sum] using (T₁.continuous.tendsto f).comp hsum
  have h2 : HasSum (fun w : MultiIndex d => T₂ (f.toLp w • daBasis d w)) (T₂ f) := by
    simpa only [HasSum, Function.comp_def, map_sum] using (T₂.continuous.tendsto f).comp hsum
  have heq : (fun w : MultiIndex d => T₁ (f.toLp w • daBasis d w)) =
      (fun w : MultiIndex d => T₂ (f.toLp w • daBasis d w)) := by
    funext w
    rw [map_smul, map_smul, h w]
  rw [heq] at h1
  exact h1.unique h2

/-! ### 2. Left Shift Operators $S_i$ and Multi-Index Shifts $S^\alpha$ -/

private theorem sub_basisIndex_add_basisIndex {d : ℕ} (w : MultiIndex d) (i : Fin d) :
    w + basisIndex i - basisIndex i = w := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [basisIndex_of_ne h]

private theorem add_basisIndex_sub_basisIndex {d : ℕ} {w : MultiIndex d} {i : Fin d}
    (hw : w i ≠ 0) :
    w - basisIndex i + basisIndex i = w := by
  ext j
  by_cases h : j = i
  · subst h
    simp only [Pi.add_apply, Pi.sub_apply, basisIndex_self]
    omega
  · simp [basisIndex_of_ne h]

/-- The $i$-th left shift operator $S_i : H_d^2 \to H_d^2$ defined by multiplication by the
$i$-th coordinate function: $(S_i f)(z) = z_i f(z)$. -/
@[nolint defsWithUnderscore]
noncomputable def daShift {d : ℕ} (i : Fin d) :
    DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
  RKHS.multiplierOp (DruryArvesonSpace d)
    (Complex.DruryArvesonSpace.isMultiplier_coord d i)

/-- Pointwise evaluation of $S_i f$ on $\mathbb{B}_d$: $(S_i f)(z) = z_i f(z)$. -/
theorem daShift_apply_ball {d : ℕ} (i : Fin d) (f : DruryArvesonSpace d)
    (z : Complex.unitBall d) :
    (daShift i f) z = z.1 i * f z :=
  RKHS.multiplierOp_apply_eval
    (Complex.DruryArvesonSpace.isMultiplier_coord d i) f z

theorem opNorm_daShift_le_one {d : ℕ} (i : Fin d) : ‖daShift i‖ ≤ 1 := by
  rw [daShift, Complex.DruryArvesonSpace.opNorm_multiplierOp_coord_eq_one d i]

/-- Action of $S_i$ on the canonical orthonormal basis, derived from $(S_i e_w)(z) = z_i e_w(z)$:
$$S_i e_w = \sqrt{\frac{w_i + 1}{|w| + 1}}\, e_{w + \epsilon_i}.$$ -/
theorem daShift_apply_basis {d : ℕ} (i : Fin d) (w : MultiIndex d) :
    daShift i (daBasis d w) =
      (Real.sqrt ((w i + 1 : ℝ) / (multiWeight w + 1 : ℝ)) : ℂ) • daBasis d (w + basisIndex i) := by
  apply RKHS.ext
  intro z
  rw [daShift_apply_ball, daBasis_apply_ball]
  have hsmul :
      ((Real.sqrt ((w i + 1 : ℝ) / (multiWeight w + 1 : ℝ)) : ℂ) •
          daBasis d (w + basisIndex i)) z =
        (Real.sqrt ((w i + 1 : ℝ) / (multiWeight w + 1 : ℝ)) : ℂ) *
          daBasis d (w + basisIndex i) z := by
    simp only [Complex.DruryArvesonSpace.coe_apply, Complex.DruryArvesonSpace.evalFun_smul]
  rw [hsmul, daBasis_apply_ball]
  have hprod :
      z.1 i * ∏ j : Fin d, z.1 j ^ w j = ∏ j : Fin d, z.1 j ^ (w + basisIndex i) j := by
    have hsplit :
        ∏ j : Fin d, z.1 j ^ (w + basisIndex i) j =
          z.1 i ^ (w + basisIndex i) i *
            ∏ j ∈ Finset.univ.erase i, z.1 j ^ (w + basisIndex i) j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hsplit0 :
        ∏ j : Fin d, z.1 j ^ w j =
          z.1 i ^ w i * ∏ j ∈ Finset.univ.erase i, z.1 j ^ w j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        ∏ j ∈ Finset.univ.erase i, z.1 j ^ (w + basisIndex i) j =
          ∏ j ∈ Finset.univ.erase i, z.1 j ^ w j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [basisIndex_of_ne hne]
    rw [hsplit, hsplit0, hrest, Pi.add_apply, basisIndex_self, pow_succ']
    ring
  have hmult :
      (multinomialCoeff (w + basisIndex i) : ℝ) * ((w i : ℝ) + 1) =
        (multinomialCoeff w : ℝ) * ((multiWeight w : ℝ) + 1) := by
    have hnat :
        multinomialCoeff (w + basisIndex i) * (w i + 1) =
          multinomialCoeff w * (multiWeight w + 1) := by
      refine Nat.eq_of_mul_eq_mul_right (multiFactorial_pos w) ?_
      calc
        multinomialCoeff (w + basisIndex i) * (w i + 1) * multiFactorial w
          = multinomialCoeff (w + basisIndex i) * ((w i + 1) * multiFactorial w) := by ring
        _ = multinomialCoeff (w + basisIndex i) * multiFactorial (w + basisIndex i) := by
            rw [multiFactorial_add_basisIndex]
        _ = Nat.factorial (multiWeight (w + basisIndex i)) :=
            multinomialCoeff_mul_multiFactorial (w + basisIndex i)
        _ = (multiWeight w + 1) * Nat.factorial (multiWeight w) := by
            rw [multiWeight_add_basisIndex, Nat.factorial_succ]
        _ = (multiWeight w + 1) * (multinomialCoeff w * multiFactorial w) := by
            rw [multinomialCoeff_mul_multiFactorial w]
        _ = multinomialCoeff w * (multiWeight w + 1) * multiFactorial w := by ring
    exact_mod_cast hnat
  have hsqrt :
      Real.sqrt ((w i + 1 : ℝ) / (multiWeight w + 1 : ℝ)) *
          Real.sqrt (multinomialCoeff (w + basisIndex i) : ℝ) =
        Real.sqrt (multinomialCoeff w : ℝ) := by
    have hpos : (0 : ℝ) < (multiWeight w : ℝ) + 1 := by positivity
    rw [Real.sqrt_div (by positivity), div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity),
      mul_comm ((w i : ℝ) + 1), hmult, Real.sqrt_mul (Nat.cast_nonneg _),
      mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hpos)]
  have hcoeff :
      (Real.sqrt ((w i + 1 : ℝ) / (multiWeight w + 1 : ℝ)) : ℂ) *
          (Real.sqrt (multinomialCoeff (w + basisIndex i) : ℝ) : ℂ) =
        (Real.sqrt (multinomialCoeff w : ℝ) : ℂ) := by
    exact_mod_cast hsqrt
  calc
    z.1 i * ((Real.sqrt (multinomialCoeff w : ℝ) : ℂ) * ∏ j : Fin d, z.1 j ^ w j)
      = (Real.sqrt (multinomialCoeff w : ℝ) : ℂ) * (z.1 i * ∏ j : Fin d, z.1 j ^ w j) := by ring
    _ = ((Real.sqrt ((w i + 1 : ℝ) / (multiWeight w + 1 : ℝ)) : ℂ) *
          (Real.sqrt (multinomialCoeff (w + basisIndex i) : ℝ) : ℂ)) *
          ∏ j : Fin d, z.1 j ^ (w + basisIndex i) j := by rw [hprod, hcoeff]
    _ = (Real.sqrt ((w i + 1 : ℝ) / (multiWeight w + 1 : ℝ)) : ℂ) *
          ((Real.sqrt (multinomialCoeff (w + basisIndex i) : ℝ) : ℂ) *
            ∏ j : Fin d, z.1 j ^ (w + basisIndex i) j) := by ring

/-- Action of the adjoint $S_i^*$ on the canonical orthonormal basis:
$$S_i^* e_w = \begin{cases} 0 & w_i = 0, \\ \sqrt{\frac{w_i}{|w|}}\, e_{w - \epsilon_i} &
w_i \ge 1. \end{cases}$$ -/
theorem star_daShift_apply_basis {d : ℕ} (i : Fin d) (w : MultiIndex d) :
    (star (daShift i) : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) (daBasis d w) =
      if w i = 0 then 0
      else (Real.sqrt ((w i : ℝ) / (multiWeight w : ℝ)) : ℂ) • daBasis d (w - basisIndex i) := by
  apply (daHilbertBasis d).repr.injective
  ext u
  rw [HilbertBasis.repr_apply_apply, daHilbertBasis_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, daShift_apply_basis, inner_smul_left,
    inner_daBasis_eq_ite, Complex.conj_ofReal]
  by_cases hwi : w i = 0
  · have hne : u + basisIndex i ≠ w := by
      intro heq
      have h0 := congr_fun heq i
      simp only [Pi.add_apply, basisIndex_self] at h0
      omega
    simp [hwi, hne]
  · simp only [hwi, ↓reduceIte, HilbertBasis.repr_apply_apply, daHilbertBasis_apply,
      inner_smul_right, inner_daBasis_eq_ite]
    by_cases hu : u + basisIndex i = w
    · have hu_eq : u = w - basisIndex i := by
        rw [← hu, sub_basisIndex_add_basisIndex]
      have hw_eq : (u i : ℝ) + 1 = (w i : ℝ) := by
        have := congr_fun hu i
        simp only [Pi.add_apply, basisIndex_self] at this
        exact_mod_cast this
      have hwt_eq : (multiWeight u : ℝ) + 1 = (multiWeight w : ℝ) := by
        have := congr_arg multiWeight hu
        rw [multiWeight_add_basisIndex] at this
        exact_mod_cast this
      have hu1 : (if u + basisIndex i = w then (1 : ℂ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd hu h
      have hu2 : (if u = w - basisIndex i then (1 : ℂ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd hu_eq h
      rw [hu1, hu2, mul_one, mul_one, hw_eq, hwt_eq]
    · have hne' : u ≠ w - basisIndex i := by
        intro heq
        apply hu
        rw [heq]
        exact add_basisIndex_sub_basisIndex hwi
      simp [hu, hne']

/-- Coordinate action of $S_i$ in the canonical orthonormal basis $\{e_w\}_{w \in \mathbb{N}^d}$:
$(S_i f)^{\wedge}(w) = \sqrt{\frac{w_i}{|w|}}\, f^{\wedge}(w - \epsilon_i)$ for $w_i \ge 1$ and
$0$ otherwise. -/
theorem daShift_apply_coord {d : ℕ} (i : Fin d) (f : DruryArvesonSpace d) (w : MultiIndex d) :
    (daShift i f).toLp w =
      if w i = 0 then 0
      else (Real.sqrt ((w i : ℝ) / (multiWeight w : ℝ)) : ℂ) * f.toLp (w - basisIndex i) := by
  rw [← inner_daBasis_left, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_daShift_apply_basis]
  split_ifs
  · simp
  · rw [inner_smul_left, Complex.conj_ofReal, inner_daBasis_left]

/-- The left shifts $S_1, \dots, S_d$ commute pairwise, since $(S_i S_j f)(z) = z_i z_j f(z)$. -/
theorem daShift_comm {d : ℕ} (i j : Fin d) :
    daShift i * daShift j = daShift j * daShift i := by
  refine ContinuousLinearMap.ext fun f => RKHS.ext fun z => ?_
  change (daShift i (daShift j f)) z = (daShift j (daShift i f)) z
  rw [daShift_apply_ball, daShift_apply_ball, daShift_apply_ball, daShift_apply_ball]
  ring

/-- Multi-index shift operator $S^\alpha = \prod_{i=1}^d S_i^{\alpha_i}$. -/
@[nolint defsWithUnderscore]
noncomputable def daShiftMulti {d : ℕ} (α : MultiIndex d) :
    DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
  (List.finRange d).foldr (fun i acc => daShift i ^ α i * acc) 1

private theorem foldr_daShift_zero {d : ℕ} (l : List (Fin d)) :
    l.foldr (fun i acc => daShift i ^ (0 : MultiIndex d) i * acc)
        (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) = 1 := by
  induction l with
  | nil => rfl
  | cons i l _ => simp

@[simp]
theorem daShiftMulti_zero (d : ℕ) :
    daShiftMulti (0 : MultiIndex d) = 1 :=
  foldr_daShift_zero _

private theorem daShift_pow_comm {d : ℕ} (i j : Fin d) (a b : ℕ) :
    daShift i ^ a * daShift j ^ b = daShift j ^ b * daShift i ^ a :=
  (Commute.pow_pow (daShift_comm i j) a b).eq

private theorem foldr_daShift_comm_single {d : ℕ} (l : List (Fin d)) (i : Fin d) (a : ℕ)
    (α : MultiIndex d) :
    daShift i ^ a * l.foldr (fun j acc => daShift j ^ α j * acc) 1 =
      l.foldr (fun j acc => daShift j ^ α j * acc) 1 * daShift i ^ a := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons]
    calc
      daShift i ^ a * (daShift j ^ α j * l.foldr (fun k acc => daShift k ^ α k * acc) 1)
        = (daShift i ^ a * daShift j ^ α j) * l.foldr (fun k acc => daShift k ^ α k * acc) 1 := by
            rw [mul_assoc]
      _ = (daShift j ^ α j * daShift i ^ a) * l.foldr (fun k acc => daShift k ^ α k * acc) 1 := by
            rw [daShift_pow_comm]
      _ = daShift j ^ α j * (daShift i ^ a * l.foldr (fun k acc => daShift k ^ α k * acc) 1) := by
            rw [mul_assoc]
      _ = daShift j ^ α j * (l.foldr (fun k acc => daShift k ^ α k * acc) 1 * daShift i ^ a) := by
            rw [ih]
      _ = (daShift j ^ α j * l.foldr (fun k acc => daShift k ^ α k * acc) 1) * daShift i ^ a := by
            rw [mul_assoc]

private theorem foldr_daShift_add {d : ℕ} (l : List (Fin d)) (α β : MultiIndex d) :
    l.foldr (fun i acc => daShift i ^ (α + β) i * acc)
        (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) =
      l.foldr (fun i acc => daShift i ^ α i * acc) 1 *
        l.foldr (fun i acc => daShift i ^ β i * acc) 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, Pi.add_apply, pow_add]
    calc
      daShift i ^ α i * daShift i ^ β i *
          l.foldr (fun i acc => daShift i ^ α i * daShift i ^ β i * acc) 1
        = daShift i ^ α i * daShift i ^ β i *
            (l.foldr (fun j acc => daShift j ^ α j * acc) 1 *
              l.foldr (fun j acc => daShift j ^ β j * acc) 1) := by
            simpa only [Pi.add_apply, pow_add] using
              congr_arg (fun x => daShift i ^ α i * daShift i ^ β i * x) ih
      _ = daShift i ^ α i *
            ((daShift i ^ β i * l.foldr (fun j acc => daShift j ^ α j * acc) 1) *
              l.foldr (fun j acc => daShift j ^ β j * acc) 1) := by
            simp only [mul_assoc]
      _ = daShift i ^ α i *
            ((l.foldr (fun j acc => daShift j ^ α j * acc) 1 * daShift i ^ β i) *
              l.foldr (fun j acc => daShift j ^ β j * acc) 1) := by
            rw [foldr_daShift_comm_single]
      _ = (daShift i ^ α i * l.foldr (fun j acc => daShift j ^ α j * acc) 1) *
            (daShift i ^ β i * l.foldr (fun j acc => daShift j ^ β j * acc) 1) := by
            simp only [mul_assoc]

theorem daShiftMulti_add {d : ℕ} (α β : MultiIndex d) :
    daShiftMulti (α + β) = daShiftMulti α * daShiftMulti β :=
  foldr_daShift_add _ α β

@[simp]
theorem daShiftMulti_basisIndex {d : ℕ} (i : Fin d) :
    daShiftMulti (basisIndex i) = daShift i := by
  unfold daShiftMulti
  have hmem : i ∈ List.finRange d := List.mem_finRange i
  have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
  generalize List.finRange d = l at hmem hnodup
  induction l with
  | nil => simp at hmem
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [basisIndex_self, pow_one]
      have hrest :
          l.foldr (fun k acc => daShift k ^ (basisIndex i k) * acc)
              (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) = 1 := by
        clear ih hmem
        induction l with
        | nil => rfl
        | cons k l ihl =>
          rw [List.mem_cons, not_or] at hnodup
          simp only [List.foldr_cons, basisIndex_of_ne (Ne.symm hnodup.1.1), pow_zero, one_mul]
          exact ihl ⟨hnodup.1.2, (List.nodup_cons.mp hnodup.2).2⟩
      rw [hrest, mul_one]
    · have hji : j ≠ i := fun h => hnodup.1 (h ▸ hmem')
      simp only [basisIndex_of_ne hji, pow_zero, one_mul]
      exact ih hmem' hnodup.2

/-- Exact action of $S^\alpha$ on $e_w$:
$$S^\alpha e_w = \sqrt{\frac{|w|!}{w!} \cdot \frac{(w + \alpha)!}{(|w| + |\alpha|)!}}\,
e_{w + \alpha}.$$ -/
theorem daShiftMulti_apply_basis {d : ℕ} (α w : MultiIndex d) :
    daShiftMulti α (daBasis d w) =
      (Real.sqrt ((Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
        ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ))) : ℂ) •
        daBasis d (w + α) := by
  obtain ⟨n, hn⟩ : ∃ n, multiWeight α = n := ⟨multiWeight α, rfl⟩
  induction n generalizing α w with
  | zero =>
    have hα : α = 0 := multiWeight_eq_zero_iff.mp hn
    subst hα
    simp only [daShiftMulti_zero, one_apply_eq_self, add_zero]
    have hden1 : (multiFactorial w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_pos w).ne'
    have hden2 : (Nat.factorial (multiWeight w) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hone :
        (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
          ((multiFactorial w : ℝ) / (Nat.factorial (multiWeight w) : ℝ)) = 1 := by
      field_simp
    rw [hone, Real.sqrt_one, Complex.ofReal_one, one_smul]
  | succ n ih =>
    have hne : α ≠ 0 := by
      rintro rfl
      simp at hn
    obtain ⟨i, hi⟩ : ∃ i : Fin d, α i ≠ 0 := Function.ne_iff.mp hne
    let α' : MultiIndex d := α - basisIndex i
    have hα_eq : α = α' + basisIndex i := (add_basisIndex_sub_basisIndex hi).symm
    have hwt' : multiWeight α' = n := by
      have h1 := congr_arg multiWeight hα_eq
      rw [multiWeight_add_basisIndex, hn] at h1
      omega
    rw [hα_eq, daShiftMulti_add, daShiftMulti_basisIndex, mul_apply_eq_comp,
      daShift_apply_basis, map_smul, ih α' (w + basisIndex i) hwt', smul_smul]
    have hidx : w + basisIndex i + α' = w + (α' + basisIndex i) := by abel
    rw [hidx]
    congr 1
    norm_cast
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    have hwt1 : multiWeight (w + basisIndex i) = multiWeight w + 1 :=
      multiWeight_add_basisIndex w i
    have hfac1 : multiFactorial (w + basisIndex i) = (w i + 1) * multiFactorial w :=
      multiFactorial_add_basisIndex w i
    have hidx' : w + (α' + basisIndex i) = w + basisIndex i + α' := by abel
    rw [hidx', hwt1, hfac1, Nat.factorial_succ]
    have hden1 : (multiFactorial w : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_pos w).ne'
    have hden2 : (Nat.factorial (multiWeight w) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden3 : ((multiWeight w + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- Squared norm of $S^\alpha e_w$ (Proposition 3.7):
$$\|S^\alpha e_w\|^2 = \frac{|w|!}{w!} \cdot \frac{(w + \alpha)!}{(|w| + |\alpha|)!}.$$ -/
theorem norm_daShiftMulti_apply_basis_sq {d : ℕ} (α w : MultiIndex d) :
    ‖daShiftMulti α (daBasis d w)‖ ^ 2 =
      (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
        ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ)) := by
  rw [daShiftMulti_apply_basis, norm_smul, norm_daBasis, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (by positivity)

/-- Orthogonality of $S^\beta e_w$ and $S^\alpha e_w$ for $\alpha \neq \beta$ (Proposition 3.4):
$$\langle e_w, (S^\alpha)^* S^\beta e_w \rangle = \langle S^\alpha e_w, S^\beta e_w \rangle = 0.$$
-/
theorem inner_daShiftMulti_basis_eq_zero_of_ne {d : ℕ} {α β : MultiIndex d} (hab : α ≠ β)
    (w : MultiIndex d) :
    ⟪daShiftMulti α (daBasis d w), daShiftMulti β (daBasis d w)⟫_ℂ = 0 := by
  rw [daShiftMulti_apply_basis, daShiftMulti_apply_basis, inner_smul_left, inner_smul_right,
    inner_daBasis_eq_ite]
  have hne : w + α ≠ w + β := fun h => hab (add_left_cancel h)
  simp [hne]

/-! ### 3. Toeplitz $C^*$-Algebra $\mathcal{T}_d$, Defect Identity, and Compact Ideal -/

/-- **Definition 2.1**: The Toeplitz $C^*$-algebra $\mathcal{T}_d = C^*(1, S) \subseteq
\mathcal{B}(H_d^2)$ generated by the identity and the left shift operators $S_1, \dots, S_d$. -/
@[nolint defsWithUnderscore]
noncomputable def toeplitzCStarAlgebra (d : ℕ) :
    StarSubalgebra ℂ (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :=
  (StarAlgebra.adjoin ℂ (Set.range (daShift (d := d)))).topologicalClosure

theorem toeplitzCStarAlgebra_def (d : ℕ) :
    toeplitzCStarAlgebra d =
      (StarAlgebra.adjoin ℂ (Set.range (daShift (d := d)))).topologicalClosure := by
  unfold toeplitzCStarAlgebra
  rfl

/-- **Definition 2.2**: A *Toeplitz-like operator* is an element of $\mathcal{T}_d$. -/
@[nolint defsWithUnderscore]
def IsToeplitzLike {d : ℕ} (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) : Prop :=
  T ∈ toeplitzCStarAlgebra d

@[simp]
theorem isToeplitzLike_iff {d : ℕ} (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    IsToeplitzLike T ↔ T ∈ toeplitzCStarAlgebra d := by
  unfold IsToeplitzLike
  rfl

/-- **Definition 2.2**: A *positive Toeplitz-like operator* is a positive element of
$\mathcal{T}_d$. -/
@[nolint defsWithUnderscore]
def IsPositiveToeplitzLike {d : ℕ} (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) : Prop :=
  IsToeplitzLike T ∧ T.IsPositive

theorem isPositiveToeplitzLike_iff {d : ℕ} (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    IsPositiveToeplitzLike T ↔ T ∈ toeplitzCStarAlgebra d ∧ T.IsPositive := by
  unfold IsPositiveToeplitzLike IsToeplitzLike
  rfl

theorem isClosed_toeplitzCStarAlgebra (d : ℕ) :
    IsClosed (toeplitzCStarAlgebra d : Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) :=
  StarSubalgebra.isClosed_topologicalClosure _

instance instIsClosedToeplitzCStarAlgebra (d : ℕ) :
    IsClosed (toeplitzCStarAlgebra d : Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) :=
  isClosed_toeplitzCStarAlgebra d

theorem daShift_mem_toeplitzCStarAlgebra {d : ℕ} (i : Fin d) :
    daShift i ∈ toeplitzCStarAlgebra d :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ (Set.range (daShift (d := d))) (Set.mem_range_self i))

theorem star_daShift_mem_toeplitzCStarAlgebra {d : ℕ} (i : Fin d) :
    star (daShift i) ∈ toeplitzCStarAlgebra d :=
  (toeplitzCStarAlgebra d).star_mem' (daShift_mem_toeplitzCStarAlgebra i)

theorem daShiftMulti_mem_toeplitzCStarAlgebra {d : ℕ} (α : MultiIndex d) :
    daShiftMulti α ∈ toeplitzCStarAlgebra d := by
  unfold daShiftMulti
  induction List.finRange d with
  | nil => exact one_mem _
  | cons i l ih =>
    simp only [List.foldr_cons]
    exact mul_mem (pow_mem (daShift_mem_toeplitzCStarAlgebra i) _) ih

/-- **Vacuum defect identity**: $I - \sum_{i=1}^d S_i S_i^* = P_0$ (the rank-one orthogonal
projection onto $\mathbb{C} e_0$). -/
theorem one_sub_sum_daShift_mul_star_eq_rankOne (d : ℕ) :
    (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) -
        ∑ i : Fin d, daShift i * star (daShift i) =
      InnerProductSpace.rankOne ℂ (daBasis d 0) (daBasis d 0) := by
  refine ext_daBasis fun w => ?_
  simp only [sub_apply, one_apply_eq_self, sum_apply, mul_apply_eq_comp,
    InnerProductSpace.rankOne_apply]
  by_cases hw0 : w = 0
  · subst hw0
    have hsum : ∑ i : Fin d, daShift i (star (daShift i) (daBasis d 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [star_daShift_apply_basis]
      simp
    rw [hsum, sub_zero, inner_daBasis_eq_ite]
    simp
  · have hwt_pos : 0 < multiWeight w := Nat.pos_of_ne_zero (mt multiWeight_eq_zero_iff.mp hw0)
    have hterm :
        ∀ i : Fin d, daShift i (star (daShift i) (daBasis d w)) =
          ((w i : ℝ) / (multiWeight w : ℝ) : ℂ) • daBasis d w := by
      intro i
      rw [star_daShift_apply_basis]
      split_ifs with hwi
      · simp [hwi]
      · rw [map_smul, daShift_apply_basis, smul_smul, add_basisIndex_sub_basisIndex hwi]
        have h1 : ((w - basisIndex i) i + 1 : ℝ) = (w i : ℝ) := by
          simp only [Pi.sub_apply, basisIndex_self]
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hwi)
        have h2 : (multiWeight (w - basisIndex i) + 1 : ℝ) = (multiWeight w : ℝ) := by
          have hw' := congr_arg multiWeight (add_basisIndex_sub_basisIndex hwi)
          rw [multiWeight_add_basisIndex] at hw'
          exact_mod_cast hw'
        rw [h1, h2]
        congr 1
        norm_cast
        rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    simp_rw [hterm, ← Finset.sum_smul]
    have hsum_coeff :
        (∑ i : Fin d, ((w i : ℝ) / (multiWeight w : ℝ) : ℂ)) = 1 := by
      have hcast :
          (∑ i : Fin d, ((w i : ℝ) / (multiWeight w : ℝ) : ℂ)) =
            (((∑ i : Fin d, w i : ℕ) : ℝ) / (multiWeight w : ℝ) : ℂ) := by
        push_cast
        rw [Finset.sum_div]
      rw [hcast]
      have hwt_def : ∑ i : Fin d, w i = multiWeight w := rfl
      rw [hwt_def]
      have hne : ((multiWeight w : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hwt_pos.ne')
      exact div_self hne
    rw [hsum_coeff, one_smul, sub_self, inner_daBasis_eq_ite]
    simp [Ne.symm hw0]

/-- Every rank-one basis operator $|e_u\rangle\langle e_v|$ belongs to $\mathcal{T}_d$. -/
theorem rankOne_daBasis_mem_toeplitzCStarAlgebra (d : ℕ) (u v : MultiIndex d) :
    InnerProductSpace.rankOne ℂ (daBasis d u) (daBasis d v) ∈ toeplitzCStarAlgebra d := by
  have hp0 : InnerProductSpace.rankOne ℂ (daBasis d 0) (daBasis d 0) ∈ toeplitzCStarAlgebra d := by
    rw [← one_sub_sum_daShift_mul_star_eq_rankOne]
    exact sub_mem (one_mem _)
      (sum_mem fun i _ => mul_mem (daShift_mem_toeplitzCStarAlgebra i)
        (star_daShift_mem_toeplitzCStarAlgebra i))
  have cu_pos : (0 : ℝ) < (multiFactorial u : ℝ) / (Nat.factorial (multiWeight u) : ℝ) := by
    have h1 : (0 : ℝ) < multiFactorial u := Nat.cast_pos.mpr (multiFactorial_pos u)
    have h2 : (0 : ℝ) < Nat.factorial (multiWeight u) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact div_pos h1 h2
  have cv_pos : (0 : ℝ) < (multiFactorial v : ℝ) / (Nat.factorial (multiWeight v) : ℝ) := by
    have h1 : (0 : ℝ) < multiFactorial v := Nat.cast_pos.mpr (multiFactorial_pos v)
    have h2 : (0 : ℝ) < Nat.factorial (multiWeight v) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact div_pos h1 h2
  let cu : ℝ := Real.sqrt ((multiFactorial u : ℝ) / (Nat.factorial (multiWeight u) : ℝ))
  let cv : ℝ := Real.sqrt ((multiFactorial v : ℝ) / (Nat.factorial (multiWeight v) : ℝ))
  have hformula :
      InnerProductSpace.rankOne ℂ (daBasis d u) (daBasis d v) =
        ((cu⁻¹ * cv⁻¹ : ℝ) : ℂ) •
          (daShiftMulti u * InnerProductSpace.rankOne ℂ (daBasis d 0) (daBasis d 0) *
            star (daShiftMulti v)) := by
    refine ext_daBasis fun w => ?_
    change InnerProductSpace.rankOne ℂ (daBasis d u) (daBasis d v) (daBasis d w) =
      ((cu⁻¹ * cv⁻¹ : ℝ) : ℂ) •
        (daShiftMulti u
          (InnerProductSpace.rankOne ℂ (daBasis d 0) (daBasis d 0)
            (star (daShiftMulti v) (daBasis d w))))
    simp only [InnerProductSpace.rankOne_apply, ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right (daShiftMulti v) (daBasis d 0) (daBasis d w)]
    have hu0 : daShiftMulti u (daBasis d 0) = (cu : ℂ) • daBasis d u := by
      rw [daShiftMulti_apply_basis, zero_add, multiWeight_zero, multiFactorial_zero,
        Nat.factorial_zero]
      simp only [Nat.cast_one, div_one, one_mul]
      rfl
    have hv0 : daShiftMulti v (daBasis d 0) = (cv : ℂ) • daBasis d v := by
      rw [daShiftMulti_apply_basis, zero_add, multiWeight_zero, multiFactorial_zero,
        Nat.factorial_zero]
      simp only [Nat.cast_one, div_one, one_mul]
      rfl
    rw [hv0, inner_smul_left, map_smul, hu0]
    simp only [Complex.conj_ofReal, smul_smul]
    have hcu_ne : (cu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr cu_pos).ne'
    have hcv_ne : (cv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr cv_pos).ne'
    have hscalar :
        ((cu⁻¹ * cv⁻¹ : ℝ) : ℂ) * ((cv : ℂ) * ⟪daBasis d v, daBasis d w⟫_ℂ * (cu : ℂ)) =
          ⟪daBasis d v, daBasis d w⟫_ℂ := by
      push_cast
      field_simp
    rw [hscalar]
  rw [hformula]
  exact Subalgebra.smul_mem _
    (mul_mem (mul_mem (daShiftMulti_mem_toeplitzCStarAlgebra u) hp0)
      ((toeplitzCStarAlgebra d).star_mem' (daShiftMulti_mem_toeplitzCStarAlgebra v))) _

/-- Rank-one operator continuity in the first argument. -/
private theorem continuous_rankOne_left {d : ℕ} (y : DruryArvesonSpace d) :
    Continuous (fun x : DruryArvesonSpace d => InnerProductSpace.rankOne ℂ x y) := by
  let f : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    { toFun := fun x => InnerProductSpace.rankOne ℂ x y
      map_add' := fun x₁ x₂ => by
        refine ContinuousLinearMap.ext fun z => ?_
        simp [InnerProductSpace.rankOne_apply]
      map_smul' := fun c x => by
        refine ContinuousLinearMap.ext fun z => ?_
        simp [InnerProductSpace.rankOne_apply, smul_smul] }
  refine (f.mkContinuous ‖y‖ fun x => ?_).continuous
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖InnerProductSpace.rankOne ℂ x y z‖ ≤ ‖y‖ * ‖x‖ * ‖z‖
  rw [InnerProductSpace.rankOne_apply x y z, norm_smul]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) y z
  have h2 := norm_nonneg x
  nlinarith

/-- Rank-one operator continuity in the second argument. -/
private theorem continuous_rankOne_right {d : ℕ} (x : DruryArvesonSpace d) :
    Continuous (fun y : DruryArvesonSpace d => InnerProductSpace.rankOne ℂ x y) := by
  let f : DruryArvesonSpace d →ₛₗ[starRingEnd ℂ]
      DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    { toFun := fun y => InnerProductSpace.rankOne ℂ x y
      map_add' := fun y₁ y₂ => by
        refine ContinuousLinearMap.ext fun z => ?_
        simp [InnerProductSpace.rankOne_apply]
      map_smul' := fun c y => by
        refine ContinuousLinearMap.ext fun z => ?_
        simp [InnerProductSpace.rankOne_apply, smul_smul] }
  refine (f.mkContinuous ‖x‖ fun y => ?_).continuous
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖InnerProductSpace.rankOne ℂ x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖
  rw [InnerProductSpace.rankOne_apply x y z, norm_smul]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) y z
  have h2 := norm_nonneg x
  nlinarith

/-- Every rank-one operator $|x\rangle\langle y|$ on $H_d^2$ belongs to $\mathcal{T}_d$. -/
theorem rankOne_mem_toeplitzCStarAlgebra {d : ℕ} (x y : DruryArvesonSpace d) :
    InnerProductSpace.rankOne ℂ x y ∈ toeplitzCStarAlgebra d := by
  have hbasis_y : ∀ u : MultiIndex d,
      InnerProductSpace.rankOne ℂ (daBasis d u) y ∈ toeplitzCStarAlgebra d := by
    intro u
    have hsum := (daHilbertBasis d).hasSum_repr y
    simp_rw [daHilbertBasis_apply] at hsum
    have hlim :
        Tendsto
          (fun J : Finset (MultiIndex d) =>
            InnerProductSpace.rankOne ℂ (daBasis d u)
              (∑ v ∈ J, (daHilbertBasis d).repr y v • daBasis d v))
          atTop (𝓝 (InnerProductSpace.rankOne ℂ (daBasis d u) y)) :=
      (continuous_rankOne_right (daBasis d u)).continuousAt.tendsto.comp hsum
    refine (isClosed_toeplitzCStarAlgebra d).mem_of_tendsto hlim (Eventually.of_forall fun J => ?_)
    have hfin :
        InnerProductSpace.rankOne ℂ (daBasis d u)
            (∑ v ∈ J, (daHilbertBasis d).repr y v • daBasis d v) =
          ∑ v ∈ J, starRingEnd ℂ ((daHilbertBasis d).repr y v) •
            InnerProductSpace.rankOne ℂ (daBasis d u) (daBasis d v) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [InnerProductSpace.rankOne_apply, smul_smul]
    rw [hfin]
    exact sum_mem fun v _ =>
      Subalgebra.smul_mem _ (rankOne_daBasis_mem_toeplitzCStarAlgebra d u v) _
  have hsum_x := (daHilbertBasis d).hasSum_repr x
  simp_rw [daHilbertBasis_apply] at hsum_x
  have hlim_x :
      Tendsto
        (fun J : Finset (MultiIndex d) =>
          InnerProductSpace.rankOne ℂ (∑ u ∈ J, (daHilbertBasis d).repr x u • daBasis d u) y)
        atTop (𝓝 (InnerProductSpace.rankOne ℂ x y)) :=
    (continuous_rankOne_left y).continuousAt.tendsto.comp hsum_x
  refine (isClosed_toeplitzCStarAlgebra d).mem_of_tendsto hlim_x (Eventually.of_forall fun J => ?_)
  have hfin :
      InnerProductSpace.rankOne ℂ (∑ u ∈ J, (daHilbertBasis d).repr x u • daBasis d u) y =
        ∑ u ∈ J, (daHilbertBasis d).repr x u •
          InnerProductSpace.rankOne ℂ (daBasis d u) y := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp [InnerProductSpace.rankOne_apply, smul_smul]
  rw [hfin]
  exact sum_mem fun u _ => Subalgebra.smul_mem _ (hbasis_y u) _

/-- Every compact operator on $H_d^2$ lies in the Toeplitz $C^*$-algebra $\mathcal{T}_d$. -/
theorem compactTwoSidedIdeal_subset_toeplitzCStarAlgebra (d : ℕ) :
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) :
        Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) ⊆
      (toeplitzCStarAlgebra d : Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) := by
  rw [ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
  refine closure_minimal (fun R hR => ?_) (isClosed_toeplitzCStarAlgebra d)
  let W : Submodule ℂ (DruryArvesonSpace d) :=
    LinearMap.range (R : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d)
  have hW : FiniteDimensional ℂ W :=
    Submodule.fg_iff_finiteDimensional W |>.mp hR
  let b := stdOrthonormalBasis ℂ W
  have hR_eq :
      R = ∑ k, InnerProductSpace.rankOne ℂ (b k : DruryArvesonSpace d)
        (ContinuousLinearMap.adjoint R (b k : DruryArvesonSpace d)) := by
    refine ContinuousLinearMap.ext fun z => ?_
    have hz : R z ∈ W := LinearMap.mem_range_self _ z
    have hdecomp := b.sum_repr ⟨R z, hz⟩
    have hval := congr_arg (Subtype.val : W → DruryArvesonSpace d) hdecomp
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply,
      Submodule.coe_inner, sum_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.adjoint_inner_left] at hval ⊢
    exact hval.symm
  rw [hR_eq]
  exact sum_mem fun k _ => rankOne_mem_toeplitzCStarAlgebra _ _

/-! ### 4. Finite-Rank Degree Projections $P_N$ and Normalized Trace States $\chi_N$ -/

/-- The finite-dimensional subspace $H_N = \mathrm{span}\{e_w : |w| \le N\} \subseteq H_d^2$. -/
@[nolint defsWithUnderscore]
noncomputable def degreeSubspace (d N : ℕ) : Submodule ℂ (DruryArvesonSpace d) :=
  Submodule.span ℂ (Set.range (fun p : multiIndexLeFinset d N => daBasis d p.1))

theorem degreeSubspace_def (d N : ℕ) :
    degreeSubspace d N =
      Submodule.span ℂ (Set.range (fun p : multiIndexLeFinset d N => daBasis d p.1)) := by
  unfold degreeSubspace; rfl

instance instFiniteDimensionalDegreeSubspace (d N : ℕ) :
    FiniteDimensional ℂ (degreeSubspace d N) :=
  FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

instance instCompleteSpaceDegreeSubspace (d N : ℕ) :
    CompleteSpace (degreeSubspace d N) :=
  FiniteDimensional.completeSpace ℂ _

instance instHasOrthogonalProjectionDegreeSubspace (d N : ℕ) :
    (degreeSubspace d N).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (degreeSubspace d N)

/-- The orthogonal projection $P_N : H_d^2 \to H_d^2$ onto $H_N$. -/
@[nolint defsWithUnderscore]
noncomputable def degreeProj (d N : ℕ) : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
  (degreeSubspace d N).starProjection

theorem degreeProj_def (d N : ℕ) :
    degreeProj d N = (degreeSubspace d N).starProjection := by
  unfold degreeProj; rfl

theorem finiteDimensional_degreeSubspace (d N : ℕ) :
    FiniteDimensional ℂ (degreeSubspace d N) :=
  instFiniteDimensionalDegreeSubspace d N

theorem degreeProj_mem_degreeSubspace (d N : ℕ) (x : DruryArvesonSpace d) :
    degreeProj d N x ∈ degreeSubspace d N :=
  Submodule.starProjection_apply_mem (degreeSubspace d N) x

theorem daBasis_mem_degreeSubspace {d N : ℕ} {w : MultiIndex d} (hw : multiWeight w ≤ N) :
    daBasis d w ∈ degreeSubspace d N :=
  Submodule.subset_span ⟨⟨w, mem_multiIndexLeFinset.mpr hw⟩, rfl⟩

theorem daBasis_mem_orthogonal_degreeSubspace {d N : ℕ} {w : MultiIndex d}
    (hw : N < multiWeight w) :
    daBasis d w ∈ (degreeSubspace d N)ᗮ := by
  rw [degreeSubspace, Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨p, rfl⟩
    rw [inner_daBasis_eq_ite]
    have hp : multiWeight p.1 ≤ N := mem_multiIndexLeFinset.mp p.2
    have hne : p.1 ≠ w := fun h => by rw [h] at hp; omega
    simp [hne]
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

theorem degreeProj_apply_basis_of_le {d N : ℕ} {w : MultiIndex d} (hw : multiWeight w ≤ N) :
    degreeProj d N (daBasis d w) = daBasis d w :=
  (degreeSubspace d N).starProjection_eq_self_iff.mpr (daBasis_mem_degreeSubspace hw)

theorem degreeProj_apply_basis_of_gt {d N : ℕ} {w : MultiIndex d} (hw : N < multiWeight w) :
    degreeProj d N (daBasis d w) = 0 := by
  have horth := daBasis_mem_orthogonal_degreeSubspace hw
  have hself : (degreeSubspace d N)ᗮ.starProjection (daBasis d w) = daBasis d w :=
    (degreeSubspace d N)ᗮ.starProjection_eq_self_iff.mpr horth
  rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self] at hself
  exact sub_eq_self.mp hself

theorem finrank_degreeSubspace {d : ℕ} [NeZero d] (N : ℕ) :
    Module.finrank ℂ (degreeSubspace d N) = Nat.choose (N + d) d := by
  unfold degreeSubspace
  have hli :
      LinearIndependent ℂ (fun p : multiIndexLeFinset d N => daBasis d p.1) :=
    (daBasis_orthonormal d).linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe, card_multiIndexLeFinset]

/-- **Definition 3.2**: Normalized finite-rank trace functional
$$\chi_N(T) = \frac{\mathrm{Tr}(P_N T P_N)}{\mathrm{rank}(P_N)}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def chiN {d : ℕ} (N : ℕ)
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) : ℂ :=
  (∑ w ∈ multiIndexLeFinset d N, ⟪daBasis d w, T (daBasis d w)⟫_ℂ) /
    (Nat.choose (N + d) d : ℂ)

theorem chiN_def {d : ℕ} (N : ℕ)
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    chiN N T =
      (∑ w ∈ multiIndexLeFinset d N, ⟪daBasis d w, T (daBasis d w)⟫_ℂ) /
        (Nat.choose (N + d) d : ℂ) := by
  unfold chiN; rfl

/-- **Remark 2**: $\chi_N(I) = 1$. -/
@[simp]
theorem chiN_one {d : ℕ} [NeZero d] (N : ℕ) :
    chiN N (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) = 1 := by
  unfold chiN
  simp only [one_apply_eq_self, inner_daBasis_eq_ite, ↓reduceIte, Finset.sum_const,
    card_multiIndexLeFinset, nsmul_eq_mul, mul_one]
  have hne : (Nat.choose (N + d) d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left d N)).ne'
  exact div_self hne

/-- **Remark 2**: $|\chi_N(T)| \le \|T\|$ for every $T \in \mathcal{B}(H_d^2)$. -/
theorem norm_chiN_le {d : ℕ} [NeZero d] (N : ℕ)
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    ‖chiN N T‖ ≤ ‖T‖ := by
  unfold chiN
  rw [norm_div, Complex.norm_natCast]
  have hpos : (0 : ℝ) < Nat.choose (N + d) d :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left d N))
  rw [div_le_iff₀ hpos]
  calc
    ‖∑ w ∈ multiIndexLeFinset d N, ⟪daBasis d w, T (daBasis d w)⟫_ℂ‖
      ≤ ∑ w ∈ multiIndexLeFinset d N, ‖⟪daBasis d w, T (daBasis d w)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ w ∈ multiIndexLeFinset d N, ‖T‖ := by
        refine Finset.sum_le_sum fun w _ => ?_
        calc
          ‖⟪daBasis d w, T (daBasis d w)⟫_ℂ‖
            ≤ ‖daBasis d w‖ * ‖T (daBasis d w)‖ := norm_inner_le_norm _ _
          _ ≤ 1 * (‖T‖ * ‖daBasis d w‖) := by
              have hle := T.le_opNorm (daBasis d w)
              rw [norm_daBasis] at hle ⊢
              linarith
          _ = ‖T‖ := by rw [norm_daBasis]; ring
    _ = ‖T‖ * (Nat.choose (N + d) d : ℝ) := by
        simp [card_multiIndexLeFinset, mul_comm]

end Papers.arxiv_2508_00708
