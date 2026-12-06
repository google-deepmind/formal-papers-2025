module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lung-Hui Chen, "Recovering the Topology in
   One Point Interaction Problem on Extended Non-Local Star Graphs", arXiv:2506.22322 (v1),
   https://arxiv.org/abs/2506.22322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22322.FourierSine
public import Papers.arxiv_2506_22322.Geometry

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Special Edge Solutions and Differential Equation Verification (Lemma 3.1)

This module verifies the boundary evaluations, termwise spatial differentiation, Kirchhoff
vertex derivative sums, and differential equations satisfied by the special solutions on the
radial edges `e_j` of `T` and the extended cyclic edges `ē_j` of `T̄`.

## Main declarations

* `Papers.arxiv_2506_22322.starEdgeSol_zero`,
  `Papers.arxiv_2506_22322.starEdgeSol_zero_of_int`,
  `Papers.arxiv_2506_22322.starEdgeSol_edgeLen`: boundary values `\phi_j(0; z) = \sin(z\pi)
  \prod_{k \neq j} \sin(z l_k)` (vanishing for `z \in \mathbb{Z}`) and `\phi_j(l_j; z) = 0`.
* `Papers.arxiv_2506_22322.starEdgeSolDeriv_zero_eq`,
  `Papers.arxiv_2506_22322.sum_starEdgeSolDerivZero`: central-vertex derivative `\phi_j'(0; z)`
  (Eq. (2.7)) and sum `\sum_j \phi_j'(0; z)` (Eq. (2.8)).
* `Papers.arxiv_2506_22322.hasDerivAt_starEdgeSol`,
  `Papers.arxiv_2506_22322.starEdgeSolSecondDeriv`,
  `Papers.arxiv_2506_22322.starEdgeSolSecondDeriv_def`,
  `Papers.arxiv_2506_22322.hasDerivAt_starEdgeSolDeriv`: termwise `C^1` and `C^2` differentiation
  of the Fourier-sine series representation of `\phi_j(x; z)`.
* `Papers.arxiv_2506_22322.starEdgeSol_ode_residual`,
  `Papers.arxiv_2506_22322.lemma_3_1_starEdgeSol_satisfies_ode`: Lemma 3.1, proving the exact
  differential-operator residual of `starEdgeSol` and its vanishing for `z = k : ℤ` when
  `q_{j,|k|} = 0` (for `k ≠ 0`) and either `k = 0`, `q_j = 0`, or `k l_r ∈ π ℤ`.
* `Papers.arxiv_2506_22322.extEdgeSol_zero_of_int`,
  `Papers.arxiv_2506_22322.extEdgeSol_extEdgeLen`,
  `Papers.arxiv_2506_22322.extEdgeSol_eq_zero_iff`,
  `Papers.arxiv_2506_22322.extEdgeSolDeriv`,
  `Papers.arxiv_2506_22322.extEdgeSolSecondDeriv`,
  `Papers.arxiv_2506_22322.hasDerivAt_extEdgeSol`,
  `Papers.arxiv_2506_22322.hasDerivAt_extEdgeSolDeriv`,
  `Papers.arxiv_2506_22322.extEdgeSol_satisfies_ode`,
  `Papers.arxiv_2506_22322.outer_vertex_deriv_sum`,
  `Papers.arxiv_2506_22322.sum_outer_vertex_deriv`: zero locus, continuity, Dirichlet boundary
  conditions, differential equation, and outer-vertex derivative sums for `\phi_j^{ext}(x; z)` on
  `\bar{e}_j`.
* `Papers.arxiv_2506_22322.EdgeProfile.zero`,
  `Papers.arxiv_2506_22322.specialRadialProfile`,
  `Papers.arxiv_2506_22322.specialOuterProfile`,
  `Papers.arxiv_2506_22322.isExtendedStarSystemSol_zero`,
  `Papers.arxiv_2506_22322.kirchhoff_sum_specialSol_eq_neg_charFuncKirchhoff`,
  `Papers.arxiv_2506_22322.isExtendedStarSystemSol_of_specialSol`: zero and special-solution
  profiles for the extended non-local Sturm–Liouville system Eq. (1.5) and exact identification
  of the total Kirchhoff boundary functional with `-charFuncKirchhoff`.

## Source correspondence

* `Top_Star.tex` (`arXiv:2506.22322v1`):
  Section 1 (Eq. (1.5)), Section 2 (Eqs. (2.3)–(2.12), Eq. (2.13)), and Section 3
  (Lemma 3.1, `Top_Star.tex:173-191`).

## Formalization notes

* In Eqs. (2.3), (2.6), (2.7), and `Top_Star.tex:152`, the spectral-parameter
  denominator `(z\pi / l_j)^2 - (n\pi / l_j)^2` (in place of `z^2 - (n\pi / l_j)^2`) ensures
  that termwise differentiation produces the eigenvalue `(z\pi / l_j)^2` in Eq. (1.5).
* At integer spectral parameters `z = k \in \mathbb{Z}`, the series denominator
  `(k\pi / l_j)^2 - ((n + 1)\pi / l_j)^2` vanishes at `n + 1 = |k|` when `k \neq 0`, so the
  non-pole condition requires `(z\pi / l_j)^2 \neq ((n + 1)\pi / l_j)^2` only on active modes
  `q_{j,n+1} \neq 0` (equivalently `q_{j,|k|} = 0` for nonzero `k : \mathbb{Z}`), and the
  series prefactor `\sin(z l_j)` leaves an inhomogeneous residual
  `-\sin(k l_j) (\prod_{r \neq j} \sin(k l_r)) q_j(x)` unless `k = 0`, `q_j = 0`, or
  `k l_r \in \pi \mathbb{Z}` for some `r`.
* In `Top_Star.tex:119`, `\phi_j(0; z)` equals `\sin(z\pi) \prod_{k \neq j} \sin(z l_k)`, which
  vanishes for all `z \in \mathbb{Z}` (`starEdgeSol_zero_of_int`).
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate
open Filter Topology

/-! ### Boundary Evaluations of `starEdgeSol` -/

private lemma complex_sin_nat_mul_pi (n : ℕ) : Complex.sin ((n : ℂ) * Real.pi) = 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Real.sin_nat_mul_pi]
  simp

private lemma complex_cos_nat_mul_pi' (n : ℕ) :
    Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  norm_cast

private lemma complex_sin_int_mul_pi (k : ℤ) : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Real.sin_int_mul_pi]
  simp

/-- Evaluation at the central vertex `x = 0`:
`\phi_j(0; z) = \sin(z\pi) \prod_{k \neq j} \sin(z l_k)`. -/
@[simp]
theorem starEdgeSol_zero {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ) :
    starEdgeSol T Q j 0 z = Complex.sin (z * Real.pi) * otherSinProd T j z := by
  simp only [starEdgeSol_def, Complex.ofReal_zero, zero_div, sub_zero, mul_one]
  have hlj : (T.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.edgeLen_pos j).ne'
  have hzero : (fun n : ℕ ↦
      let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
      (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
        Complex.sin ((n1 * Real.pi / T.edgeLen j) * T.edgeLen j)) /
        ((z * Real.pi / T.edgeLen j) ^ 2 - (n1 * Real.pi / T.edgeLen j) ^ 2)) = 0 := by
    ext n; dsimp only [Pi.zero_apply]
    have harg : (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) * T.edgeLen j =
        ((n + 1 : ℕ) : ℂ) * Real.pi := by field_simp [hlj]
    rw [harg, complex_sin_nat_mul_pi]; simp
  rw [hzero, Pi.zero_def, tsum_zero]; simp

/-- At every integer `k : ℤ`, `\phi_j(0; k) = 0` for all `j`, establishing the common vertex
continuity condition `\phi_1(0; k) = \dots = \phi_m(0; k) = 0` in Eq. (1.2). -/
theorem starEdgeSol_zero_of_int {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (k : ℤ) : starEdgeSol T Q j 0 k = 0 := by
  rw [starEdgeSol_zero T Q, complex_sin_int_mul_pi, zero_mul]

/-- Dirichlet boundary condition `\phi_j(l_j; z) = 0` at the outer vertex `x = l_j`
(Eq. (1.2)). -/
@[simp]
theorem starEdgeSol_edgeLen {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ) : starEdgeSol T Q j (T.edgeLen j) z = 0 := by
  have hlj : (T.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.edgeLen_pos j).ne'
  simp [starEdgeSol_def T Q, div_self hlj]

/-- Consistency of the formal derivative expression `starEdgeSolDeriv` at `x = 0` with
`starEdgeSolDerivZero` (Eq. (2.7)). -/
theorem starEdgeSolDeriv_zero_eq {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ) : starEdgeSolDeriv T Q j 0 z = starEdgeSolDerivZero T Q j z := by
  have hlj : (T.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.edgeLen_pos j).ne'
  simp only [starEdgeSolDeriv_def T Q, starEdgeSolDerivZero_def T Q, Complex.ofReal_zero, zero_div,
    sub_zero, mul_one]
  congr 3; refine tsum_congr fun n ↦ ?_
  have harg : (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) * T.edgeLen j =
      ((n + 1 : ℕ) : ℂ) * Real.pi := by field_simp [hlj]
  rw [harg, complex_cos_nat_mul_pi']; ring

/-- Central-vertex derivative sum `\sum_j \phi_j'(0; z)` (Eq. (2.8)). -/
theorem sum_starEdgeSolDerivZero {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (z : ℂ) :
    ∑ j : Fin m, starEdgeSolDerivZero T Q j z =
      -∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        let lamZ : ℂ := (z * Real.pi / lj) ^ 2
        ((z * Real.pi / lj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) * ∑' n : ℕ,
            let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
            ((-1 : ℂ) ^ (n + 1) * n1 * Real.pi / lj) *
              fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) /
              (lamZ - (n1 * Real.pi / lj) ^ 2)) * otherSinProd T j z := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [starEdgeSolDerivZero_def]; ring

/-! ### Termwise Differentiation and Lemma 3.1 on Radial Edges -/

private lemma norm_cast_div_eq {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ‖(((n + 1 : ℕ) : ℂ) * Real.pi / L)‖ = ((n + 1 : ℕ) : ℝ) * Real.pi / L := by
  have hcast : (((n + 1 : ℕ) : ℂ) * Real.pi / L) =
      (((((n + 1 : ℕ) : ℝ) * Real.pi / L : ℝ) : ℂ)) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma norm_cos_real_mul_sub_le_one (L x : ℝ) (n : ℕ) :
    ‖Complex.cos ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x))‖ ≤ 1 := by
  have hreal : (((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x) =
      (((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x) : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma norm_sin_real_mul_sub_le_one (L x : ℝ) (n : ℕ) :
    ‖Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x))‖ ≤ 1 := by
  have hreal : (((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x) =
      (((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x) : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma hasDerivAt_mul_sub_const (L : ℝ) (a : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * ((L : ℂ) - s)) (-a) x := by
  have hsub : HasDerivAt (fun s : ℝ ↦ (L : ℂ) - s) (-1) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (L : ℂ)
  exact (hsub.const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_linear_rev (L : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ z * Real.pi * (1 - (t : ℂ) / L)) (-(z * Real.pi / L)) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / L) (1 / L) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).div_const (L : ℂ)
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - (t : ℂ) / L) (-(1 / L)) x := by
    simpa using hdiv.const_sub 1
  exact (hsub.const_mul (z * Real.pi)).congr_deriv (by ring)

private lemma eventually_norm_lamZ_sub_lamN_ge {L : ℝ} (hL : 0 < L) (z : ℂ) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 ≤
        ‖(z * Real.pi / L) ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2)
      atTop atTop := by
    have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.pi / L) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        Real.pi_pos).atTop_div_const hL
    exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h2).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlim.eventually_ge_atTop ‖(z * Real.pi / L) ^ 2‖] with n hn
  let an : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
  have hnorm_lamN : ‖(((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ = an ^ 2 := by
    have hcast : (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2 = ((an ^ 2 : ℝ) : ℂ) := by
      simp only [an]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hrev := norm_sub_norm_le ((((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) ((z * Real.pi / L) ^ 2)
  rw [norm_sub_rev, hnorm_lamN] at hrev; linarith

private lemma inv_norm_lamZ_sub_lamN_eventually_le {L : ℝ} (hL : 0 < L) (z : ℂ) :
    ∀ᶠ n : ℕ in atTop,
      ‖(z * Real.pi / L) ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖⁻¹ ≤
        2 / (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 := by
  filter_upwards [eventually_norm_lamZ_sub_lamN_ge hL z] with n hden
  let an : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
  have han_pos : 0 < an := by positivity
  have hden_pos : 0 < ‖(z * Real.pi / L) ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ :=
    lt_of_lt_of_le (by positivity) hden
  rw [inv_le_comm₀ hden_pos (by positivity)]
  have : (2 / an ^ 2)⁻¹ = (1 / 2 : ℝ) * an ^ 2 := by field_simp [han_pos.ne']
  rw [this]; exact hden

private lemma summable_mode_weighted {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) (z : ℂ) :
    Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * Real.pi / L) * ‖fourierSineCoeff L f (n + 1)‖ /
        ‖(z * Real.pi / L) ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_norm_fourierSineCoeff_div hL hf).mul_left (2 * L / Real.pi)) ?_
  filter_upwards [inv_norm_lamZ_sub_lamN_eventually_le hL z] with n hinv
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  let an : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
  calc
    an * ‖fourierSineCoeff L f (n + 1)‖ *
        ‖(z * Real.pi / L) ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖⁻¹
      ≤ an * ‖fourierSineCoeff L f (n + 1)‖ * (2 / an ^ 2) := by gcongr
    _ = (2 * L / Real.pi) * (‖fourierSineCoeff L f (n + 1)‖ / (n + 1 : ℝ)) := by
        simp only [an]; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hL.ne', hn1, hpi]; push_cast; ring

private lemma summable_norm_div_lam_of_ell1 {L : ℝ} (hL : 0 < L) {g : ℕ → ℝ}
    (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) (z : ℂ) :
    Summable (fun n : ℕ ↦
      g n / ‖(z * Real.pi / L) ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖) := by
  refine Summable.of_norm_bounded_eventually_nat (hg.mul_left (2 * (L / Real.pi) ^ 2)) ?_
  filter_upwards [inv_norm_lamZ_sub_lamN_eventually_le hL z] with n hinv
  rw [Real.norm_of_nonneg (div_nonneg (hg0 n) (norm_nonneg _)), div_eq_mul_inv]
  let an : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  calc
    g n * ‖(z * Real.pi / L) ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖⁻¹
      ≤ g n * (2 / an ^ 2) := mul_le_mul_of_nonneg_left hinv (hg0 n)
    _ = (2 * (L / Real.pi) ^ 2) * (g n / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        simp only [an]; field_simp [hL.ne', hn1, hpi]
    _ ≤ (2 * (L / Real.pi) ^ 2) * g n := by gcongr; exact div_le_self (hg0 n) h1_le

/-- Spatial differentiability of `starEdgeSol T Q j · z` on `ℝ` with derivative
`starEdgeSolDeriv T Q j x z` (Eq. (2.6)). -/
theorem hasDerivAt_starEdgeSol {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ)
    (hz : ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) ≠ 0 →
      (z * Real.pi / T.edgeLen j) ^ 2 ≠
        (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ starEdgeSol T Q j t z) (starEdgeSolDeriv T Q j x z) x := by
  let L : ℝ := T.edgeLen j
  have hL : 0 < L := T.edgeLen_pos j
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  let lamZ : ℂ := (z * Real.pi / L) ^ 2
  let a : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ) * Real.pi / L
  let lamN : ℕ → ℂ := fun n ↦ (a n) ^ 2
  let f : ℕ → ℝ → ℂ := fun n t ↦
    (fourierSineCoeff L (Q.pot j) (n + 1) * Complex.sin (a n * ((L : ℂ) - t))) / (lamZ - lamN n)
  let f' : ℕ → ℝ → ℂ := fun n t ↦
    (-a n * (fourierSineCoeff L (Q.pot j) (n + 1) * Complex.cos (a n * ((L : ℂ) - t)))) /
      (lamZ - lamN n)
  let u : ℕ → ℝ := fun n ↦
    (((n + 1 : ℕ) : ℝ) * Real.pi / L) * ‖fourierSineCoeff L (Q.pot j) (n + 1)‖ /
      ‖lamZ - lamN n‖
  have hf_deriv : ∀ n : ℕ, ∀ t : ℝ, HasDerivAt (f n) (f' n t) t := by
    intro n t
    by_cases hq : fourierSineCoeff L (Q.pot j) (n + 1) = 0
    · have hf_eq : f n = fun _ ↦ 0 := by ext s; simp [f, hq]
      have hf'_eq : f' n t = 0 := by simp [f', hq]
      rw [hf_eq, hf'_eq]
      exact hasDerivAt_const t 0
    · have hne : lamZ - lamN n ≠ 0 := sub_ne_zero.mpr (hz n hq)
      have hnum :=
        ((Complex.hasDerivAt_sin _).comp t (hasDerivAt_mul_sub_const L (a n) t)).const_mul
          (fourierSineCoeff L (Q.pot j) (n + 1))
      refine (hnum.div_const (lamZ - lamN n)).congr_deriv ?_
      simp only [f']
      field_simp [hne]
  have hbound : ∀ n : ℕ, ∀ t : ℝ, ‖f' n t‖ ≤ u n := by
    intro n t; simp only [f', u, norm_div, norm_mul, norm_neg]; rw [norm_cast_div_eq hL n]
    have hcos := norm_cos_real_mul_sub_le_one L t n
    have hden_nonneg : 0 ≤ ‖lamZ - lamN n‖ := norm_nonneg _
    gcongr; exact mul_le_of_le_one_right (by positivity) hcos
  have hf0 : Summable fun n ↦ f n 0 := by
    have hzero : (fun n ↦ f n 0) = 0 := by
      ext n; simp only [f, a, Pi.zero_apply, Complex.ofReal_zero, sub_zero]
      have harg : (((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L : ℂ) = ((n + 1 : ℕ) : ℂ) * Real.pi := by
        field_simp [hL_ne]
      rw [harg, complex_sin_nat_mul_pi]; simp
    rw [hzero]; exact summable_zero
  have htsum : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, f n t) (∑' n : ℕ, f' n x) x :=
    hasDerivAt_tsum (summable_mode_weighted hL (Q.memLp_pot j) z) hf_deriv hbound hf0 x
  have hlead : HasDerivAt (fun t : ℝ ↦ Complex.sin (z * Real.pi * (1 - (t : ℂ) / L)))
      (-(z * Real.pi / L) * Complex.cos (z * Real.pi * (1 - (x : ℂ) / L))) x :=
    ((Complex.hasDerivAt_sin _).comp x (hasDerivAt_linear_rev L z x)).congr_deriv (by ring)
  have hsum_neg : (∑' n : ℕ, f' n x) = -∑' n : ℕ,
      a n * (fourierSineCoeff L (Q.pot j) (n + 1) *
        Complex.cos (a n * ((L : ℂ) - x))) / (lamZ - lamN n) := by
    rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_; simp only [f']; ring
  have htot := (hlead.add (htsum.const_mul (Complex.sin (z * L)))).mul_const (otherSinProd T j z)
  refine htot.congr_deriv ?_
  rw [hsum_neg]
  simp only [starEdgeSolDeriv_def, L, lamZ, a, lamN]
  ring

/-- Formal second spatial derivative `\phi_j''(x; z)` of `starEdgeSol` along the radial edge
`e_j`. -/
@[expose, nolint defsWithUnderscore] noncomputable def starEdgeSolSecondDeriv {m : ℕ}
    (T : StarGraphConfig m) (Q : EdgePotentials T) (j : Fin m) (x : ℝ) (z : ℂ) : ℂ :=
  let lj : ℂ := T.edgeLen j
  let lamZ : ℂ := (z * Real.pi / lj) ^ 2
  (-lamZ * Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) -
    Complex.sin (z * lj) * ∑' n : ℕ,
      let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
      let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
      lamN * (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
        Complex.sin ((n1 * Real.pi / lj) * (lj - x))) / (lamZ - lamN)) * otherSinProd T j z

/-- Definitional unfolding of `starEdgeSolSecondDeriv`. -/
theorem starEdgeSolSecondDeriv_def {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (x : ℝ) (z : ℂ) :
    starEdgeSolSecondDeriv T Q j x z =
      let lj : ℂ := T.edgeLen j
      let lamZ : ℂ := (z * Real.pi / lj) ^ 2
      (-lamZ * Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) -
        Complex.sin (z * lj) * ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let lamN : ℂ := (n1 * Real.pi / lj) ^ 2
          lamN * (fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
            Complex.sin ((n1 * Real.pi / lj) * (lj - x))) / (lamZ - lamN)) *
        otherSinProd T j z :=
  rfl

/-- Second spatial differentiability of `starEdgeSol` under `ℓ¹` summability of Fourier-sine
coefficients (Eq. (3.1)). -/
theorem hasDerivAt_starEdgeSolDeriv {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ)
    (hz : ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) ≠ 0 →
      (z * Real.pi / T.edgeLen j) ^ 2 ≠
        (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2)
    (hsum1 : Summable (fun n : ℕ ↦ ‖fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)‖))
    (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ starEdgeSolDeriv T Q j t z) (starEdgeSolSecondDeriv T Q j x z) x := by
  let L : ℝ := T.edgeLen j
  have hL : 0 < L := T.edgeLen_pos j
  let lamZ : ℂ := (z * Real.pi / L) ^ 2
  let a : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ) * Real.pi / L
  let lamN : ℕ → ℂ := fun n ↦ (a n) ^ 2
  let g : ℕ → ℝ → ℂ := fun n t ↦
    a n * (fourierSineCoeff L (Q.pot j) (n + 1) * Complex.cos (a n * ((L : ℂ) - t))) /
      (lamZ - lamN n)
  let g' : ℕ → ℝ → ℂ := fun n t ↦
    lamN n * (fourierSineCoeff L (Q.pot j) (n + 1) * Complex.sin (a n * ((L : ℂ) - t))) /
      (lamZ - lamN n)
  let u : ℕ → ℝ := fun n ↦
    let an : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
    an ^ 2 * ‖fourierSineCoeff L (Q.pot j) (n + 1)‖ / ‖lamZ - lamN n‖
  have hu : Summable u := by
    refine Summable.of_norm_bounded_eventually_nat (hsum1.mul_left 2) ?_
    filter_upwards [inv_norm_lamZ_sub_lamN_eventually_le hL z] with n hinv
    rw [Real.norm_of_nonneg (by positivity)]
    let an : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
    have han_pos : 0 < an := by positivity
    simp only [u, div_eq_mul_inv]
    calc
      an ^ 2 * ‖fourierSineCoeff L (Q.pot j) (n + 1)‖ * ‖lamZ - lamN n‖⁻¹
        ≤ an ^ 2 * ‖fourierSineCoeff L (Q.pot j) (n + 1)‖ * (2 / an ^ 2) := by gcongr
      _ = 2 * ‖fourierSineCoeff L (Q.pot j) (n + 1)‖ := by field_simp [han_pos.ne']
  have hg_deriv : ∀ n : ℕ, ∀ t : ℝ, HasDerivAt (g n) (g' n t) t := by
    intro n t
    by_cases hq : fourierSineCoeff L (Q.pot j) (n + 1) = 0
    · have hg_eq : g n = fun _ ↦ 0 := by ext s; simp [g, hq]
      have hg'_eq : g' n t = 0 := by simp [g', hq]
      rw [hg_eq, hg'_eq]
      exact hasDerivAt_const t 0
    · have hne : lamZ - lamN n ≠ 0 := sub_ne_zero.mpr (hz n hq)
      have hnum :=
        (((Complex.hasDerivAt_cos _).comp t (hasDerivAt_mul_sub_const L (a n) t)).const_mul
          (fourierSineCoeff L (Q.pot j) (n + 1))).const_mul (a n)
      refine (hnum.div_const (lamZ - lamN n)).congr_deriv ?_
      simp only [g', lamN]
      field_simp [hne]
  have hbound : ∀ n : ℕ, ∀ t : ℝ, ‖g' n t‖ ≤ u n := by
    intro n t; simp only [g', lamN, u, norm_div, norm_mul, norm_pow]; rw [norm_cast_div_eq hL n]
    have hsin := norm_sin_real_mul_sub_le_one L t n
    have hden_nonneg : 0 ≤ ‖lamZ - (a n) ^ 2‖ := norm_nonneg _
    gcongr; exact mul_le_of_le_one_right (by positivity) hsin
  have hg0 : Summable fun n ↦ g n 0 := by
    refine Summable.of_norm_bounded (summable_mode_weighted hL (Q.memLp_pot j) z) fun n ↦ ?_
    simp only [g, norm_div, norm_mul]; rw [norm_cast_div_eq hL n]
    have hcos := norm_cos_real_mul_sub_le_one L 0 n
    have hden_nonneg : 0 ≤ ‖lamZ - lamN n‖ := norm_nonneg _
    gcongr; exact mul_le_of_le_one_right (by positivity) hcos
  have htsum : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, g n t) (∑' n : ℕ, g' n x) x :=
    hasDerivAt_tsum hu hg_deriv hbound hg0 x
  have hlead : HasDerivAt (fun t : ℝ ↦ -(z * Real.pi / L) *
      Complex.cos (z * Real.pi * (1 - (t : ℂ) / L)))
      (-lamZ * Complex.sin (z * Real.pi * (1 - (x : ℂ) / L))) x :=
    (((Complex.hasDerivAt_cos _).comp x (hasDerivAt_linear_rev L z x)).const_mul
      (-(z * Real.pi / L))).congr_deriv (by simp only [lamZ]; ring)
  have htot := (hlead.sub (htsum.const_mul (Complex.sin (z * L)))).mul_const (otherSinProd T j z)
  exact htot.congr_deriv (by simp only [starEdgeSolSecondDeriv, L, lamZ, g', a, lamN])

/-- Exact differential-operator residual `-\phi_j''(x; z) - (z\pi / l_j)^2 \phi_j(x; z)` on the
radial edge `e_j` under `ℓ¹` summability of Fourier-sine coefficients. -/
theorem starEdgeSol_ode_residual {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ)
    (hz : ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) ≠ 0 →
      (z * Real.pi / T.edgeLen j) ^ 2 ≠
        (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2)
    (hsum1 : Summable (fun n : ℕ ↦ ‖fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)‖))
    (x : ℝ) :
    -starEdgeSolSecondDeriv T Q j x z -
      ((z * Real.pi / T.edgeLen j) ^ 2) * starEdgeSol T Q j x z =
      -Complex.sin (z * T.edgeLen j) * otherSinProd T j z *
        ∑' n : ℕ,
          fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
            Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) * (T.edgeLen j - x)) := by
  let lj : ℂ := T.edgeLen j
  let lamZ : ℂ := (z * Real.pi / lj) ^ 2
  let lamN : ℕ → ℂ := fun n ↦ (((n + 1 : ℕ) : ℂ) * Real.pi / lj) ^ 2
  let A : ℕ → ℂ := fun n ↦ fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) *
    Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / lj) * (lj - x))
  have hsum_base : Summable A := Summable.of_norm_bounded hsum1 fun n ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_sin_real_mul_sub_le_one (T.edgeLen j) x n)
  have hsum_quot : Summable (fun n : ℕ ↦ A n / (lamZ - lamN n)) := by
    refine Summable.of_norm_bounded
      (summable_norm_div_lam_of_ell1 (T.edgeLen_pos j) hsum1 (fun _ ↦ norm_nonneg _) z) fun n ↦ ?_
    rw [norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    simp only [A, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_sin_real_mul_sub_le_one (T.edgeLen j) x n)
  have hsum_lamN : Summable (fun n : ℕ ↦ lamN n * A n / (lamZ - lamN n)) := by
    refine ((hsum_quot.mul_left lamZ).sub hsum_base).congr fun n ↦ ?_
    by_cases hq : fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) = 0
    · simp [A, hq]
    · have hne : lamZ - lamN n ≠ 0 := sub_ne_zero.mpr (hz n hq)
      rw [eq_div_iff hne, sub_mul, mul_assoc, div_mul_cancel₀ _ hne]
      ring
  have htsum_eq : (∑' n : ℕ, lamN n * A n / (lamZ - lamN n)) -
      lamZ * ∑' n : ℕ, A n / (lamZ - lamN n) = -∑' n : ℕ, A n := by
    rw [← tsum_mul_left, ← hsum_lamN.tsum_sub (hsum_quot.mul_left lamZ), ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    by_cases hq : fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) = 0
    · simp [A, hq]
    · have hne : lamZ - lamN n ≠ 0 := sub_ne_zero.mpr (hz n hq)
      have hnum : lamN n * A n - lamZ * A n = -A n * (lamZ - lamN n) := by ring
      rw [← mul_div_assoc, ← sub_div, hnum, mul_div_cancel_right₀ _ hne]
  simp only [starEdgeSolSecondDeriv, starEdgeSol_def]
  have halg : -((-lamZ * Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) -
      Complex.sin (z * lj) * ∑' n : ℕ, lamN n * A n / (lamZ - lamN n)) * otherSinProd T j z) -
    lamZ * ((Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) +
      Complex.sin (z * lj) * ∑' n : ℕ, A n / (lamZ - lamN n)) * otherSinProd T j z) =
    Complex.sin (z * lj) * otherSinProd T j z *
      ((∑' n : ℕ, lamN n * A n / (lamZ - lamN n)) - lamZ * ∑' n : ℕ, A n / (lamZ - lamN n)) := by
    ring
  rw [halg, htsum_eq]; simp only [lj, A]; ring

/-- **Lemma 3.1** (`Top_Star.tex:173-191`): For every integer spectral parameter `z = k : ℤ`
satisfying the active-mode non-pole condition `(kπ / l_j)^2 ≠ ((n + 1)π / l_j)^2` whenever
`q_{j,n+1} ≠ 0` (equivalently `q_{j,|k|} = 0` when `k ≠ 0`), `starEdgeSol` satisfies the
non-local Sturm–Liouville equation
`-\phi_j''(x; k) + q_j(x) \phi_j(0; k) = (k\pi / l_j)^2 \phi_j(x; k)` whenever the prefactor
product `\sin(k l_j) \prod_{r \neq j} \sin(k l_r)` or the potential vanishes (in particular for
`k = 0`, for `q_j = 0`, or when `k l_r \in \pi \mathbb{Z}` for some `r`). -/
theorem lemma_3_1_starEdgeSol_satisfies_ode {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (k : ℤ)
    (hk : ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) ≠ 0 →
      ((k : ℂ) * Real.pi / T.edgeLen j) ^ 2 ≠
        (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2)
    (hsum1 : Summable (fun n : ℕ ↦ ‖fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)‖))
    (hvanish : Complex.sin ((k : ℂ) * T.edgeLen j) * otherSinProd T j k = 0 ∨
      ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) = 0)
    (x : ℝ) :
    -starEdgeSolSecondDeriv T Q j x k + Q.pot j x * starEdgeSol T Q j 0 k =
      ((k : ℂ) * Real.pi / T.edgeLen j) ^ 2 * starEdgeSol T Q j x k := by
  rw [starEdgeSol_zero_of_int, mul_zero, add_zero, ← sub_eq_zero,
    starEdgeSol_ode_residual T Q j k hk hsum1 x]
  rcases hvanish with hprod | hcoeff
  · have : -Complex.sin ((k : ℂ) * T.edgeLen j) * otherSinProd T j k =
        -(Complex.sin ((k : ℂ) * T.edgeLen j) * otherSinProd T j k) := by ring
    rw [this, hprod, neg_zero, zero_mul]
  · simp [hcoeff]

/-! ### Extended Cyclic Edge Solutions `\phi_j^{ext}(x; z)` on `T̄` -/

/-- At every integer `k : ℤ`, `\phi_j^{ext}(0; k) = 0` (`Top_Star.tex:146`). -/
@[simp]
theorem extEdgeSol_zero_of_int {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (k : ℤ) :
    extEdgeSol T j 0 k = 0 := by simp [extEdgeSol_def, complex_sin_int_mul_pi]

/-- Dirichlet boundary value `\phi_j^{ext}(l̄_j; z) = 0` (`Top_Star.tex:146`). -/
theorem extEdgeSol_extEdgeLen {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (z : ℂ) :
    extEdgeSol T j (T.extEdgeLen j) z = 0 := by
  have hlb : (T.extEdgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.extEdgeLen_pos j).ne'
  rw [extEdgeSol_def, div_self hlb, sub_self, mul_zero, Complex.sin_zero, zero_mul]

/-- Zero characterization for `\phi_j^{ext}(x; z)` on the extended cyclic edge `\bar{e}_j`
(`Top_Star.tex:143`): `\phi_j^{ext}(x; z) = 0` iff either
`z\pi(1 - x / \bar{l}_j) \in \pi\mathbb{Z}` or `z l_k \in \pi\mathbb{Z}` for some `k ≠ j`. -/
theorem extEdgeSol_eq_zero_iff {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (x : ℝ) (z : ℂ) :
    extEdgeSol T j x z = 0 ↔
      (∃ n : ℤ, z * Real.pi * (1 - (x : ℂ) / T.extEdgeLen j) = n * Real.pi) ∨
        ∃ k ∈ Finset.univ.erase j, ∃ n : ℤ, z * T.edgeLen k = n * Real.pi := by
  rw [extEdgeSol_def, otherSinProd_def, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp only [Complex.sin_eq_zero_iff]

/-- Spatial derivative `(\phi_j^{ext})'(x; z)` on the extended cyclic edge `\bar{e}_j`. -/
@[expose, nolint defsWithUnderscore] noncomputable def extEdgeSolDeriv {m : ℕ}
    (T : StarGraphConfig m) (j : Fin m) (x : ℝ) (z : ℂ) : ℂ :=
  -(z * Real.pi / T.extEdgeLen j) *
    Complex.cos (z * Real.pi * (1 - (x : ℂ) / T.extEdgeLen j)) * otherSinProd T j z

/-- Second spatial derivative `(\phi_j^{ext})''(x; z)` on the extended cyclic edge `\bar{e}_j`. -/
@[expose, nolint defsWithUnderscore] noncomputable def extEdgeSolSecondDeriv {m : ℕ}
    (T : StarGraphConfig m) (j : Fin m) (x : ℝ) (z : ℂ) : ℂ :=
  -((z * Real.pi / T.extEdgeLen j) ^ 2) * extEdgeSol T j x z

/-- First spatial derivative of `extEdgeSol T j · z` on `ℝ`. -/
theorem hasDerivAt_extEdgeSol {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ extEdgeSol T j t z) (extEdgeSolDeriv T j x z) x :=
  (((Complex.hasDerivAt_sin _).comp x
    (hasDerivAt_linear_rev (T.extEdgeLen j) z x)).mul_const (otherSinProd T j z)).congr_deriv
    (by simp only [extEdgeSolDeriv]; ring)

/-- Second spatial derivative of `extEdgeSol T j · z` on `ℝ`. -/
theorem hasDerivAt_extEdgeSolDeriv {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ extEdgeSolDeriv T j t z) (extEdgeSolSecondDeriv T j x z) x :=
  ((((Complex.hasDerivAt_cos _).comp x (hasDerivAt_linear_rev (T.extEdgeLen j) z x)).const_mul
    (-(z * Real.pi / T.extEdgeLen j))).mul_const (otherSinProd T j z)).congr_deriv
    (by simp only [extEdgeSolSecondDeriv, extEdgeSol_def]; ring)

/-- Differential equation `-(\phi_j^{ext})''(x; z) = (z\pi / \bar{l}_j)^2 \phi_j^{ext}(x; z)`
along every extended cyclic edge `\bar{e}_j` (`Top_Star.tex:148`). -/
theorem extEdgeSol_satisfies_ode {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (x : ℝ) (z : ℂ) :
    -extEdgeSolSecondDeriv T j x z =
      ((z * Real.pi / T.extEdgeLen j) ^ 2) * extEdgeSol T j x z := by
  simp [extEdgeSolSecondDeriv]

/-- Boundary derivative evaluations at `x = l_j` for `starEdgeSolDeriv` and at `x = 0, l̄_j` for
`extEdgeSolDeriv` (`Top_Star.tex:152`). -/
@[simp]
theorem starEdgeSolDeriv_edgeLen {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ) :
    starEdgeSolDeriv T Q j (T.edgeLen j) z =
      let lj : ℂ := T.edgeLen j
      let lamZ : ℂ := (z * Real.pi / lj) ^ 2
      (-(z * Real.pi / lj) -
        Complex.sin (z * lj) * ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          (n1 * Real.pi / lj) * fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) /
            (lamZ - (n1 * Real.pi / lj) ^ 2)) * otherSinProd T j z := by
  have hlj : (T.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.edgeLen_pos j).ne'
  simp [starEdgeSolDeriv_def, div_self hlj]

@[simp]
theorem extEdgeSolDeriv_zero {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (z : ℂ) :
    extEdgeSolDeriv T j 0 z =
      -(z * Real.pi / T.extEdgeLen j) * Complex.cos (z * Real.pi) * otherSinProd T j z := by
  simp [extEdgeSolDeriv]

theorem extEdgeSolDeriv_extEdgeLen {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (z : ℂ) :
    extEdgeSolDeriv T j (T.extEdgeLen j) z =
      -(z * Real.pi / T.extEdgeLen j) * otherSinProd T j z := by
  have hlb : (T.extEdgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.extEdgeLen_pos j).ne'
  rw [extEdgeSolDeriv, div_self hlb, sub_self, mul_zero, Complex.cos_zero, mul_one]

/-- Outer-vertex Kirchhoff derivative sum at `v_j` (`Top_Star.tex:152`). -/
theorem outer_vertex_deriv_sum {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ) :
    starEdgeSolDeriv T Q j (T.edgeLen j) z +
        extEdgeSolDeriv T (prevIdx T.two_le_edges j)
          (T.extEdgeLen (prevIdx T.two_le_edges j)) z +
        extEdgeSolDeriv T j 0 z =
      (let lj : ℂ := T.edgeLen j
      let lbj : ℂ := T.extEdgeLen j
      let lamZ : ℂ := (z * Real.pi / lj) ^ 2
      (-(z * Real.pi / lj) - (z * Real.pi / lbj) * Complex.cos (z * Real.pi) -
        Complex.sin (z * lj) * ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          (n1 * Real.pi / lj) * fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) /
            (lamZ - (n1 * Real.pi / lj) ^ 2)) * otherSinProd T j z) -
        (z * Real.pi / T.extEdgeLen (prevIdx T.two_le_edges j)) *
          otherSinProd T (prevIdx T.two_le_edges j) z := by
  rw [starEdgeSolDeriv_edgeLen, extEdgeSolDeriv_extEdgeLen, extEdgeSolDeriv_zero]; ring

/-- Cyclic sum of outer-vertex Kirchhoff derivatives over `j : Fin m`. -/
theorem sum_outer_vertex_deriv {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (z : ℂ) :
    ∑ j : Fin m,
        (starEdgeSolDeriv T Q j (T.edgeLen j) z +
          extEdgeSolDeriv T (prevIdx T.two_le_edges j)
            (T.extEdgeLen (prevIdx T.two_le_edges j)) z +
          extEdgeSolDeriv T j 0 z) =
      -∑ j : Fin m,
        let lj : ℂ := T.edgeLen j
        let lbj : ℂ := T.extEdgeLen j
        let lamZ : ℂ := (z * Real.pi / lj) ^ 2
        ((z * Real.pi / lj) + (z * Real.pi / lbj) +
          (z * Real.pi / lbj) * Complex.cos (z * Real.pi) +
          Complex.sin (z * lj) * ∑' n : ℕ,
            let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
            (n1 * Real.pi / lj) * fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) /
              (lamZ - (n1 * Real.pi / lj) ^ 2)) * otherSinProd T j z := by
  simp_rw [outer_vertex_deriv_sum, Finset.sum_sub_distrib]
  have hreindex :
      (∑ j : Fin m,
        (z * Real.pi / T.extEdgeLen (prevIdx T.two_le_edges j)) *
          otherSinProd T (prevIdx T.two_le_edges j) z) =
      ∑ j : Fin m, (z * Real.pi / T.extEdgeLen j) * otherSinProd T j z :=
    Fintype.sum_equiv
      ⟨prevIdx T.two_le_edges, nextIdx T.two_le_edges,
        nextIdx_prevIdx T.two_le_edges, prevIdx_nextIdx T.two_le_edges⟩
      _ _ fun _ ↦ rfl
  rw [hreindex, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-! ### Extended Non-Local Star System Profiles and `charFuncKirchhoff` -/

/-- Zero edge-profile triple `(0, 0, 0)` on `m` edges. -/
@[expose, nolint defsWithUnderscore] def EdgeProfile.zero (m : ℕ) : EdgeProfile m where
  val _ _ := 0; deriv _ _ := 0; secondDeriv _ _ := 0

/-- Edge-profile triple `(φ_j(·; z), φ_j'(·; z), φ_j''(·; z))` of special radial solutions. -/
@[expose, nolint defsWithUnderscore] noncomputable def specialRadialProfile {m : ℕ}
    (T : StarGraphConfig m) (Q : EdgePotentials T) (z : ℂ) : EdgeProfile m where
  val j x := starEdgeSol T Q j x z
  deriv j x := starEdgeSolDeriv T Q j x z
  secondDeriv j x := starEdgeSolSecondDeriv T Q j x z

/-- Edge-profile triple `(φ_j^{ext}(·; z), (φ_j^{ext})'(·; z), (φ_j^{ext})''(·; z))` of special
extended cyclic solutions. -/
@[expose, nolint defsWithUnderscore] noncomputable def specialOuterProfile {m : ℕ}
    (T : StarGraphConfig m) (z : ℂ) : EdgeProfile m where
  val j x := extEdgeSol T j x z
  deriv j x := extEdgeSolDeriv T j x z
  secondDeriv j x := extEdgeSolSecondDeriv T j x z

/-- The identically zero profile solves the extended non-local Sturm–Liouville system at `z = 0`. -/
theorem isExtendedStarSystemSol_zero {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T) :
    IsExtendedStarSystemSol T Q 0 (EdgeProfile.zero m) (EdgeProfile.zero m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x _; exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0, by simp [EdgeProfile.zero]⟩
  · intro j x _; exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0, by simp [EdgeProfile.zero]⟩
  · exact fun j ↦ ⟨continuousOn_const, continuousOn_const⟩
  · exact fun j ↦ ⟨continuousOn_const, continuousOn_const⟩
  · intro j; rfl
  · intro j k; rfl
  · intro j; exact ⟨rfl, rfl, rfl⟩
  · simp [EdgeProfile.zero]

private lemma integral_sin_sub_mul_conj_pot {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) (n : ℕ) :
    ∫ x in (0 : ℝ)..L,
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x)) * conj (f x) =
      ((L : ℂ) / 2) * conj (fourierSineCoeff L f (n + 1)) := by
  rw [fourierSineCoeff_def, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]
  have hint : IntervalIntegrable (fun x : ℝ ↦
      f x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x)))
      MeasureTheory.volume 0 L :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
      (hf.integrable one_le_two)).mul_continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x))).continuousOn
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [← hcomm]
  have hcongr : ∫ x in (0 : ℝ)..L,
      conj (f x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x))) =
      ∫ x in (0 : ℝ)..L,
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x)) * conj (f x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hreal : (((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x) =
        (((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x) : ℝ) : ℂ) := by push_cast; ring
    rw [map_mul, hreal, ← Complex.ofReal_sin, Complex.conj_ofReal, mul_comm]
  rw [hcongr]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp [hL']

private lemma integral_starEdgeSol_mul_conj {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (z : ℂ)
    (hz : ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) ≠ 0 →
      (z * Real.pi / T.edgeLen j) ^ 2 ≠
        (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2)
    (hsum1 : Summable (fun n : ℕ ↦ ‖fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)‖)) :
    ∫ x in (0 : ℝ)..T.edgeLen j, starEdgeSol T Q j x z * conj (Q.pot j x) =
      let lj : ℂ := T.edgeLen j
      let lamZ : ℂ := (z * Real.pi / lj) ^ 2
      ((∫ x in (0 : ℝ)..T.edgeLen j,
          Complex.sin (z * Real.pi * (1 - (x : ℂ) / lj)) * conj (Q.pot j x)) +
        Complex.sin (z * lj) * ∑' n : ℕ,
          let n1 : ℂ := ((n + 1 : ℕ) : ℂ)
          let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
          ((lj / 2) * qjn * conj qjn) / (lamZ - (n1 * Real.pi / lj) ^ 2)) *
        otherSinProd T j z := by
  let L : ℝ := T.edgeLen j
  have hL : 0 < L := T.edgeLen_pos j
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 L)
  let lamZ : ℂ := (z * Real.pi / L) ^ 2
  let s : ℕ → ℝ → ℂ := fun n x ↦
    Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - x))
  let c : ℕ → ℂ := fun n ↦
    fourierSineCoeff L (Q.pot j) (n + 1) / (lamZ - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)
  have hc_sum : Summable c :=
    Summable.of_norm_bounded (summable_norm_div_lam_of_ell1 hL hsum1 (fun _ ↦ norm_nonneg _) z)
      fun n ↦ by simp only [c, lamZ, L, norm_div, le_rfl]
  let g : ℕ → ℝ → ℂ := fun n x ↦ (c n * s n x) * conj (Q.pot j x)
  have hq_int : MeasureTheory.Integrable (fun x ↦ conj (Q.pot j x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Q.memLp_pot j).integrable one_le_two)
  have hg_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (g n) μ := fun n ↦
    ((by fun_prop : Continuous fun x ↦ c n * s n x).aestronglyMeasurable).mul
      hq_int.aestronglyMeasurable
  have hg_lint : ∑' n : ℕ, ∫⁻ x, ‖g n x‖ₑ ∂μ ≠ ⊤ := by
    have hsum_enn : ∑' n : ℕ, ENNReal.ofReal ‖c n‖ ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc_sum.norm]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum_enn hq_int.hasFiniteIntegral.ne) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono fun x ↦ ?_
    have hnorm_le : ‖g n x‖ ≤ ‖c n‖ * ‖conj (Q.pot j x)‖ := by
      simp only [g, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (norm_sin_real_mul_sub_le_one L x n))
        (norm_nonneg _)
    simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)] using
      ENNReal.ofReal_le_ofReal hnorm_le
  have htsum_int :
      ∫ x in (0 : ℝ)..L, (∑' n : ℕ, c n * s n x) * conj (Q.pot j x) =
        ∑' n : ℕ, c n * (((L : ℂ) / 2) * conj (fourierSineCoeff L (Q.pot j) (n + 1))) := by
    have hpoint : ∀ x : ℝ, (∑' n : ℕ, c n * s n x) * conj (Q.pot j x) = ∑' n : ℕ, g n x :=
      fun x ↦ by
      have hsum_x : Summable (fun n : ℕ ↦ c n * s n x) :=
        Summable.of_norm_bounded hc_sum.norm fun n ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_sin_real_mul_sub_le_one L x n)
      rw [← hsum_x.tsum_mul_right]
    simp_rw [hpoint, intervalIntegral.integral_of_le hL.le]
    rw [MeasureTheory.integral_tsum hg_meas hg_lint]
    refine tsum_congr fun n ↦ ?_
    have hpull : ∫ x, g n x ∂μ = c n * ∫ x, s n x * conj (Q.pot j x) ∂μ := by
      simp only [g, mul_assoc]; exact MeasureTheory.integral_const_mul _ _
    rw [hpull, ← intervalIntegral.integral_of_le hL.le,
      integral_sin_sub_mul_conj_pot hL (Q.memLp_pot j) n]
  have hcont_sum : Continuous (fun x : ℝ ↦ ∑' n : ℕ, c n * s n x) :=
    continuous_tsum (fun n ↦ by fun_prop) hc_sum.norm fun n x ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
        (norm_sin_real_mul_sub_le_one L x n)
  have hq_ii : IntervalIntegrable (fun x ↦ conj (Q.pot j x)) MeasureTheory.volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr hq_int
  have hsplit :
      ∫ x in (0 : ℝ)..L,
        (Complex.sin (z * Real.pi * (1 - (x : ℂ) / L)) +
          Complex.sin (z * L) * ∑' n : ℕ, c n * s n x) * conj (Q.pot j x) =
      (∫ x in (0 : ℝ)..L, Complex.sin (z * Real.pi * (1 - (x : ℂ) / L)) * conj (Q.pot j x)) +
        Complex.sin (z * L) * ∑' n : ℕ,
          c n * (((L : ℂ) / 2) * conj (fourierSineCoeff L (Q.pot j) (n + 1))) := by
    have hfun : (fun x : ℝ ↦ (Complex.sin (z * Real.pi * (1 - (x : ℂ) / L)) +
        Complex.sin (z * L) * ∑' n : ℕ, c n * s n x) * conj (Q.pot j x)) =
        (fun x : ℝ ↦ Complex.sin (z * Real.pi * (1 - (x : ℂ) / L)) * conj (Q.pot j x) +
          Complex.sin (z * L) * ((∑' n : ℕ, c n * s n x) * conj (Q.pot j x))) := by ext x; ring
    rw [hfun, intervalIntegral.integral_add
      (hq_ii.continuousOn_mul (by fun_prop : Continuous fun x : ℝ ↦
        Complex.sin (z * Real.pi * (1 - (x : ℂ) / L))).continuousOn)
      ((hq_ii.continuousOn_mul hcont_sum.continuousOn).const_mul _),
      intervalIntegral.integral_const_mul, htsum_int]
  simp only [starEdgeSol_def]
  have hrew : ∀ x : ℝ,
      ((Complex.sin (z * Real.pi * (1 - (x : ℂ) / L)) +
        Complex.sin (z * L) * ∑' n : ℕ, (fourierSineCoeff L (Q.pot j) (n + 1) * s n x) /
          (lamZ - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)) * otherSinProd T j z) *
        conj (Q.pot j x) =
      ((Complex.sin (z * Real.pi * (1 - (x : ℂ) / L)) +
        Complex.sin (z * L) * ∑' n : ℕ, c n * s n x) * conj (Q.pot j x)) *
        otherSinProd T j z := by
    intro x; have hts : (∑' n : ℕ, (fourierSineCoeff L (Q.pot j) (n + 1) * s n x) /
        (lamZ - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)) = ∑' n : ℕ, c n * s n x :=
      tsum_congr fun n ↦ by dsimp only [c]; ring
    rw [hts]; ring
  rw [intervalIntegral.integral_congr fun x _ ↦ hrew x, intervalIntegral.integral_mul_const, hsplit]
  congr 3; refine tsum_congr fun n ↦ ?_
  by_cases hq : fourierSineCoeff L (Q.pot j) (n + 1) = 0
  · simp [c, L, hq]
  · have hne : lamZ - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2 ≠ 0 := sub_ne_zero.mpr (hz n hq)
    dsimp only [c, lamZ, L]; field_simp [hne]

/-- Exact evaluation of the total Kirchhoff vertex-derivative sum on the special solutions
`starEdgeSol` and `extEdgeSol` as `-charFuncKirchhoff T Q z` (Eq. (1.5), Eq. (2.13)). -/
theorem kirchhoff_sum_specialSol_eq_neg_charFuncKirchhoff {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (z : ℂ)
    (hz : ∀ j : Fin m, ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) ≠ 0 →
      (z * Real.pi / T.edgeLen j) ^ 2 ≠
        (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2)
    (hsum1 : ∀ j : Fin m,
      Summable (fun n : ℕ ↦ ‖fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)‖)) :
    ∑ j : Fin m,
        (starEdgeSolDerivZero T Q j z -
          ∫ x in (0 : ℝ)..T.edgeLen j, starEdgeSol T Q j x z * conj (Q.pot j x)) +
      ∑ j : Fin m,
        (starEdgeSolDeriv T Q j (T.edgeLen j) z +
          extEdgeSolDeriv T (prevIdx T.two_le_edges j)
            (T.extEdgeLen (prevIdx T.two_le_edges j)) z +
          extEdgeSolDeriv T j 0 z) =
      -charFuncKirchhoff T Q z := by
  simp_rw [Finset.sum_sub_distrib, integral_starEdgeSol_mul_conj T Q _ z (hz _) (hsum1 _)]
  rw [sum_starEdgeSolDerivZero, sum_outer_vertex_deriv]
  simp only [charFuncKirchhoff_def]; ring

/-- The special solution profiles `(specialRadialProfile T Q k, specialOuterProfile T k)` solve the
extended non-local Sturm–Liouville system (Eq. (1.5)) at `z = k : ℤ` whenever
`charFuncKirchhoff T Q k = 0` and the Lemma 3.1 vanishing condition holds on every radial edge. -/
theorem isExtendedStarSystemSol_of_specialSol {m : ℕ} (T : StarGraphConfig m)
    (Q : EdgePotentials T) (k : ℤ)
    (hk : ∀ j : Fin m, ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) ≠ 0 →
      ((k : ℂ) * Real.pi / T.edgeLen j) ^ 2 ≠
        (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2)
    (hsum1 : ∀ j : Fin m,
      Summable (fun n : ℕ ↦ ‖fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)‖))
    (hvanish : ∀ j : Fin m, Complex.sin ((k : ℂ) * T.edgeLen j) * otherSinProd T j k = 0 ∨
      ∀ n : ℕ, fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1) = 0)
    (hkirch : charFuncKirchhoff T Q k = 0) :
    IsExtendedStarSystemSol T Q k (specialRadialProfile T Q k) (specialOuterProfile T k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x _
    exact ⟨hasDerivAt_starEdgeSol T Q j k (hk j) x,
      hasDerivAt_starEdgeSolDeriv T Q j k (hk j) (hsum1 j) x,
      lemma_3_1_starEdgeSol_satisfies_ode T Q j k (hk j) (hsum1 j) (hvanish j) x⟩
  · intro j x _
    exact ⟨hasDerivAt_extEdgeSol T j k x, hasDerivAt_extEdgeSolDeriv T j k x,
      extEdgeSol_satisfies_ode T j x k⟩
  · exact fun j ↦
      ⟨fun x _ ↦ (hasDerivAt_starEdgeSol T Q j k (hk j) x).continuousAt.continuousWithinAt,
       fun x _ ↦
         (hasDerivAt_starEdgeSolDeriv T Q j k (hk j) (hsum1 j) x).continuousAt.continuousWithinAt⟩
  · exact fun j ↦
      ⟨fun x _ ↦ (hasDerivAt_extEdgeSol T j k x).continuousAt.continuousWithinAt,
       fun x _ ↦ (hasDerivAt_extEdgeSolDeriv T j k x).continuousAt.continuousWithinAt⟩
  · intro j; exact starEdgeSol_edgeLen T Q j k
  · intro j j'; dsimp only [specialRadialProfile]
    rw [starEdgeSol_zero_of_int, starEdgeSol_zero_of_int]
  · intro j; exact ⟨starEdgeSol_edgeLen T Q j k,
      extEdgeSol_extEdgeLen T (prevIdx T.two_le_edges j) k, extEdgeSol_zero_of_int T j k⟩
  · dsimp only [specialRadialProfile, specialOuterProfile]
    simp_rw [starEdgeSolDeriv_zero_eq]
    rw [kirchhoff_sum_specialSol_eq_neg_charFuncKirchhoff T Q k hk hsum1, hkirch, neg_zero]

end

end Papers.arxiv_2506_22322
