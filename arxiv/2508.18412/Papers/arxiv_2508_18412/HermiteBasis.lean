module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Normalized Probabilists' Hermite Basis and Hydrodynamic Moments

This module formalizes the normalized probabilists' Hermite basis, weighted velocity spaces,
recursion and Sturm–Liouville identities, Parseval completeness, and algebraic relations between
Hermite moments and macroscopic hydrodynamic quantities from Sections 1–2 of
`arXiv:2508.18412v1`.

## Main declarations

- `Papers.arxiv_2508_18412.probHermite`: probabilists' Hermite polynomial $\mathrm{He}_n(v)$.
- `Papers.arxiv_2508_18412.probHermite_eq_rodrigues`: Rodrigues' formula
  $\mathrm{He}_n(v) = (-1)^n e^{v^2/2} \frac{d^n}{dv^n} e^{-v^2/2}$.
- `Papers.arxiv_2508_18412.hermiteNormConst`: normalization constant $c_n = n!\sqrt{2\pi}$.
- `Papers.arxiv_2508_18412.normProbHermite`: normalized Hermite polynomial
  $\widetilde{\mathrm{He}}_n(v) = \mathrm{He}_n(v) / \sqrt{c_n}$.
- `Papers.arxiv_2508_18412.hermiteBasisFn`: asymmetric Hermite basis function
  $\mathcal{H}_n(v) = \widetilde{\mathrm{He}}_n(v) e^{-v^2/2}$.
- `Papers.arxiv_2508_18412.invGaussianWeight`: inverse Gaussian weight $w(v) = e^{v^2/2}$.
- `Papers.arxiv_2508_18412.weightedVelNormSq`: weighted squared velocity norm
  $\|g\|_{w_v^{-1}}^2 = \int_{\mathbb{R}} |g(v)|^2 e^{v^2/2}\,dv$.
- `Papers.arxiv_2508_18412.hermiteMoment`: $n$-th Hermite velocity moment
  $m_n(g) = \int_{\mathbb{R}} g(v)\widetilde{\mathrm{He}}_n(v)\,dv$.
- `Papers.arxiv_2508_18412.tsum_sq_hermiteMoment_eq`: Parseval identity
  $\sum_{n=0}^{\infty} m_n(g)^2 = \|g\|_{w_v^{-1}}^2$.
- `Papers.arxiv_2508_18412.summable_sq_hermiteMoment`: summability of squared Hermite moments
  for $g \in L^2(\mathbb{R}, e^{v^2/2}\,dv)$.

## Source correspondence

- Macroscopic hydrodynamic moments (`eq:hydro mom`, Section 1, lines 244–250, 279):
  `macroEnergy_eq_half_pressure_add_kinetic`, `hermiteMoment_zero_eq_mass`,
  `hermiteMoment_one_eq_momentum`, `hermiteMoment_two_eq_energy`, `hermiteMoment_three_eq_flux`.
- Normalized Hermite basis, low-order values, Rodrigues' formula, orthogonality, and recursions
  (`eq:hermite recursion`, Section 2, lines 306–358, 547, 553, 598):
  `normProbHermite`, `hermiteBasisFn`, `probHermite_zero` through `probHermite_four`,
  `probHermite_eq_rodrigues`, `integral_normProbHermite_mul_gaussian`,
  `integral_hermiteBasisFn_mul_weighted`, `normProbHermite_deriv_rec`,
  `normProbHermite_three_term_rec`, `deriv_normProbHermite`, `deriv_hermiteBasisFn`,
  `mul_hermiteBasisFn`, `sturmLiouville_normProbHermite`.
- Parseval identity in $L^2(\mathbb{R}, e^{v^2/2}\,dv)$ (`eq:L^2 perturb bound` and
  Proposition 3.1 proof, lines 436, 562): `tsum_sq_hermiteMoment_eq`.

## Formalization Notes

- Section 2 (`main_v1.tex:314`) writes $\int \widetilde{\mathrm{He}}_m \widetilde{\mathrm{He}}_n
  w(v)\,dv = \delta_{mn}$ with $w(v) = e^{v^2/2}$; the actual orthogonality weight is
  $w(v)^{-1} = e^{-v^2/2}$ (line 441), formalized in `integral_normProbHermite_mul_gaussian`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory ProbabilityTheory Real Polynomial

/-- Probabilists' Hermite polynomial $\mathrm{He}_n(v)$ evaluated on $\mathbb{R}$. -/
noncomputable def probHermite (n : ℕ) (v : ℝ) : ℝ :=
  aeval v (Polynomial.hermite n)

lemma probHermite_def (n : ℕ) (v : ℝ) :
    probHermite n v = aeval v (Polynomial.hermite n) := by
  unfold probHermite; rfl

@[simp]
lemma probHermite_zero (v : ℝ) : probHermite 0 v = 1 := by
  simp [probHermite_def, Polynomial.hermite_zero]

@[simp]
lemma probHermite_one (v : ℝ) : probHermite 1 v = v := by
  simp [probHermite_def]

lemma probHermite_succ (n : ℕ) (v : ℝ) :
    probHermite (n + 1) v = v * probHermite n v - aeval v (derivative (Polynomial.hermite n)) := by
  rw [probHermite_def, probHermite_def, Polynomial.hermite_succ, map_sub, map_mul, aeval_X]

lemma probHermite_add_two (n : ℕ) (v : ℝ) :
    probHermite (n + 2) v = v * probHermite (n + 1) v - (n + 1 : ℝ) * probHermite n v := by
  rw [probHermite_def, probHermite_def, probHermite_def, Polynomial.hermite_add_two]
  simp

lemma probHermite_two (v : ℝ) : probHermite 2 v = v ^ 2 - 1 := by
  rw [probHermite_add_two 0 v]
  simp only [probHermite_one, probHermite_zero, Nat.cast_zero, zero_add, one_mul]
  ring

lemma probHermite_three (v : ℝ) : probHermite 3 v = v ^ 3 - 3 * v := by
  rw [probHermite_add_two 1 v, probHermite_two]
  simp only [probHermite_one, Nat.cast_one]
  ring

lemma probHermite_four (v : ℝ) : probHermite 4 v = v ^ 4 - 6 * v ^ 2 + 3 := by
  rw [probHermite_add_two 2 v, probHermite_three, probHermite_two]
  norm_num
  ring

lemma differentiable_probHermite (n : ℕ) : Differentiable ℝ (probHermite n) := by
  have h : probHermite n = fun x : ℝ ↦ aeval x (Polynomial.hermite n) := by
    ext x; exact probHermite_def n x
  rw [h]
  exact (Polynomial.hermite n).differentiable_aeval

lemma hasDerivAt_probHermite (n : ℕ) (v : ℝ) :
    HasDerivAt (probHermite n) ((n : ℝ) * probHermite (n - 1) v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ aeval x (Polynomial.hermite n))
      (aeval v (derivative (Polynomial.hermite n))) v :=
    (Polynomial.hermite n).hasDerivAt_aeval v
  rw [Polynomial.derivative_hermite] at h1
  have hfn : (fun x : ℝ ↦ aeval x (Polynomial.hermite n)) = probHermite n := by
    ext x; exact (probHermite_def n x).symm
  rw [hfn] at h1
  simpa [probHermite_def] using h1

lemma deriv_probHermite (n : ℕ) (v : ℝ) :
    deriv (probHermite n) v = (n : ℝ) * probHermite (n - 1) v :=
  (hasDerivAt_probHermite n v).deriv

private lemma hasDerivAt_exp_neg_sq_div_two (v : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (-v * Real.exp (-(v ^ 2 / 2))) v := by
  have hpoly : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-v) v := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) v v := by
      simpa using (hasDerivAt_pow 2 v).div_const (2 : ℝ)
    exact hp.neg
  simpa [mul_comm] using hpoly.exp

private lemma iteratedDeriv_neg_sq_div_two (n : ℕ) (v : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) v =
      (-1 : ℝ) ^ n * probHermite n v * Real.exp (-(v ^ 2 / 2)) := by
  induction n generalizing v with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, one_mul, probHermite_zero, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) =
        fun u : ℝ ↦ (-1 : ℝ) ^ n * probHermite n u * Real.exp (-(u ^ 2 / 2)) := by
      ext u; exact ih u
    rw [hfun]
    have hprod : HasDerivAt
        (fun u : ℝ ↦ (-1 : ℝ) ^ n * probHermite n u * Real.exp (-(u ^ 2 / 2)))
        ((-1 : ℝ) ^ n * ((n : ℝ) * probHermite (n - 1) v) * Real.exp (-(v ^ 2 / 2)) +
          (-1 : ℝ) ^ n * probHermite n v * (-v * Real.exp (-(v ^ 2 / 2)))) v :=
      ((hasDerivAt_probHermite n v).const_mul ((-1 : ℝ) ^ n)).mul
        (hasDerivAt_exp_neg_sq_div_two v)
    rw [hprod.deriv]
    have hsucc :
        probHermite (n + 1) v = v * probHermite n v - (n : ℝ) * probHermite (n - 1) v := by
      rw [probHermite_succ, Polynomial.derivative_hermite, map_nsmul, nsmul_eq_mul,
        ← probHermite_def]
    rw [pow_succ, hsucc]
    ring

/-- Rodrigues' formula for the probabilists' Hermite polynomials (`main_v1.tex:310`):
$\mathrm{He}_n(v) = (-1)^n e^{v^2/2} \frac{d^n}{dv^n} e^{-v^2/2}$. -/
theorem probHermite_eq_rodrigues (n : ℕ) (v : ℝ) :
    probHermite n v =
      (-1 : ℝ) ^ n * Real.exp (v ^ 2 / 2) *
        iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) v := by
  rw [iteratedDeriv_neg_sq_div_two]
  have hexp : Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hneg : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    probHermite n v = 1 * 1 * probHermite n v := by ring
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2 / 2))) * probHermite n v := by
          rw [hneg, hexp]
    _ = (-1 : ℝ) ^ n * Real.exp (v ^ 2 / 2) *
          ((-1 : ℝ) ^ n * probHermite n v * Real.exp (-(v ^ 2 / 2))) := by ring

/-- Normalization constant $c_n = n!\sqrt{2\pi}$ (`main_v1.tex:551`). -/
noncomputable def hermiteNormConst (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * Real.sqrt (2 * Real.pi)

lemma hermiteNormConst_def (n : ℕ) :
    hermiteNormConst n = (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) := by
  unfold hermiteNormConst; rfl

lemma hermiteNormConst_pos (n : ℕ) : 0 < hermiteNormConst n := by
  rw [hermiteNormConst_def]
  positivity

lemma hermiteNormConst_ne_zero (n : ℕ) : hermiteNormConst n ≠ 0 :=
  (hermiteNormConst_pos n).ne'

lemma hermiteNormConst_succ (n : ℕ) :
    hermiteNormConst (n + 1) = ((n : ℝ) + 1) * hermiteNormConst n := by
  rw [hermiteNormConst_def, hermiteNormConst_def, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Normalized probabilists' Hermite polynomial
$\widetilde{\mathrm{He}}_n(v) = \mathrm{He}_n(v) / \sqrt{n!\sqrt{2\pi}}$ (`main_v1.tex:310`). -/
noncomputable def normProbHermite (n : ℕ) (v : ℝ) : ℝ :=
  probHermite n v / Real.sqrt (hermiteNormConst n)

lemma normProbHermite_def (n : ℕ) (v : ℝ) :
    normProbHermite n v = probHermite n v / Real.sqrt (hermiteNormConst n) := by
  unfold normProbHermite; rfl

lemma differentiable_normProbHermite (n : ℕ) : Differentiable ℝ (normProbHermite n) := by
  have h : normProbHermite n = fun x : ℝ ↦ probHermite n x / Real.sqrt (hermiteNormConst n) := by
    ext x; exact normProbHermite_def n x
  rw [h]
  exact (differentiable_probHermite n).div_const _

lemma hasDerivAt_normProbHermite (n : ℕ) (v : ℝ) :
    HasDerivAt (normProbHermite n) (Real.sqrt (n : ℝ) * normProbHermite (n - 1) v) v := by
  have hfn : (fun x : ℝ ↦ probHermite n x / Real.sqrt (hermiteNormConst n)) =
      normProbHermite n := by
    ext x; exact (normProbHermite_def n x).symm
  rcases n with _ | m
  · have hd : HasDerivAt (normProbHermite 0)
        (((0 : ℕ) : ℝ) * probHermite (0 - 1) v / Real.sqrt (hermiteNormConst 0)) v := by
      rw [← hfn]
      exact (hasDerivAt_probHermite 0 v).div_const (Real.sqrt (hermiteNormConst 0))
    simpa using hd
  · have hsqrt_ne : Real.sqrt (hermiteNormConst (m + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hermiteNormConst_pos (m + 1))).ne'
    have hd : HasDerivAt (normProbHermite (m + 1))
        (((m + 1 : ℕ) : ℝ) * probHermite m v / Real.sqrt (hermiteNormConst (m + 1))) v := by
      rw [← hfn]
      simpa using (hasDerivAt_probHermite (m + 1) v).div_const
        (Real.sqrt (hermiteNormConst (m + 1)))
    refine hd.congr_deriv ?_
    rw [normProbHermite_def, hermiteNormConst_succ,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), Nat.cast_succ]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    calc
      ((m : ℝ) + 1) * probHermite m v /
          (Real.sqrt ((m : ℝ) + 1) * Real.sqrt (hermiteNormConst m))
          = (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) * probHermite m v /
              (Real.sqrt ((m : ℝ) + 1) * Real.sqrt (hermiteNormConst m)) := by
            rw [Real.mul_self_sqrt hm1]
      _ = Real.sqrt ((m : ℝ) + 1) * (probHermite m v / Real.sqrt (hermiteNormConst m)) := by
            field_simp [hsqrt_ne, (Real.sqrt_pos.mpr (by positivity : 0 < (m : ℝ) + 1)).ne']

lemma deriv_normProbHermite (n : ℕ) (v : ℝ) :
    deriv (normProbHermite n) v = Real.sqrt (n : ℝ) * normProbHermite (n - 1) v :=
  (hasDerivAt_normProbHermite n v).deriv

/-- First Hermite recursion (`eq:hermite recursion`, `main_v1.tex:355`):
$\sqrt{n+1}\widetilde{\mathrm{He}}_{n+1}(v)
= v\widetilde{\mathrm{He}}_n(v) - \widetilde{\mathrm{He}}_n'(v)$. -/
theorem normProbHermite_deriv_rec (n : ℕ) (v : ℝ) :
    Real.sqrt ((n : ℝ) + 1) * normProbHermite (n + 1) v =
      v * normProbHermite n v - deriv (normProbHermite n) v := by
  have hfn : (fun x : ℝ ↦ aeval x (Polynomial.hermite n) / Real.sqrt (hermiteNormConst n)) =
      normProbHermite n := by
    ext x; rw [normProbHermite_def, probHermite_def]
  have h1 : HasDerivAt (normProbHermite n)
      (aeval v (derivative (Polynomial.hermite n)) / Real.sqrt (hermiteNormConst n)) v := by
    rw [← hfn]
    exact ((Polynomial.hermite n).hasDerivAt_aeval v).div_const (Real.sqrt (hermiteNormConst n))
  rw [h1.deriv, normProbHermite_def, normProbHermite_def, probHermite_succ,
    hermiteNormConst_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hsn : Real.sqrt ((n : ℝ) + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ) + 1)).ne'
  have hsc : Real.sqrt (hermiteNormConst n) ≠ 0 :=
    (Real.sqrt_pos.mpr (hermiteNormConst_pos n)).ne'
  calc
    Real.sqrt ((n : ℝ) + 1) *
        ((v * probHermite n v - aeval v (derivative (Polynomial.hermite n))) /
          (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (hermiteNormConst n)))
        = (v * probHermite n v - aeval v (derivative (Polynomial.hermite n))) /
            Real.sqrt (hermiteNormConst n) := by field_simp [hsn, hsc]
    _ = v * (probHermite n v / Real.sqrt (hermiteNormConst n)) -
          aeval v (derivative (Polynomial.hermite n)) /
            Real.sqrt (hermiteNormConst n) := by ring

/-- Three-term Hermite recursion (`eq:hermite recursion`, `main_v1.tex:356`):
$\sqrt{n+1}\widetilde{\mathrm{He}}_{n+1}(v)
= v\widetilde{\mathrm{He}}_n(v) - \sqrt{n}\widetilde{\mathrm{He}}_{n-1}(v)$. -/
theorem normProbHermite_three_term_rec (n : ℕ) (v : ℝ) :
    Real.sqrt ((n : ℝ) + 1) * normProbHermite (n + 1) v =
      v * normProbHermite n v - Real.sqrt (n : ℝ) * normProbHermite (n - 1) v := by
  rw [normProbHermite_deriv_rec, deriv_normProbHermite]

/-- Sturm–Liouville eigenvalue equation (`main_v1.tex:547`):
$\frac{d}{dv}\bigl(e^{-v^2/2}\frac{d}{dv}\widetilde{\mathrm{He}}_n(v)\bigr)
= -n e^{-v^2/2}\widetilde{\mathrm{He}}_n(v)$. -/
theorem sturmLiouville_normProbHermite (n : ℕ) (v : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-(u ^ 2 / 2)) * deriv (normProbHermite n) u)
      (-(n : ℝ) * Real.exp (-(v ^ 2 / 2)) * normProbHermite n v) v := by
  rcases n with _ | m
  · have h0 : (fun u ↦ Real.exp (-(u ^ 2 / 2)) * deriv (normProbHermite 0) u) = fun _ ↦ 0 := by
      ext u
      simp [deriv_normProbHermite]
    rw [h0]
    simpa using hasDerivAt_const v (0 : ℝ)
  · have hfn : (fun u ↦ Real.exp (-(u ^ 2 / 2)) * deriv (normProbHermite (m + 1)) u) =
        fun u ↦ Real.sqrt ((m : ℝ) + 1) *
          (Real.exp (-(u ^ 2 / 2)) * normProbHermite m u) := by
      ext u
      simp [deriv_normProbHermite]
      ring
    rw [hfn]
    have hprod := ((hasDerivAt_exp_neg_sq_div_two v).mul
      (hasDerivAt_normProbHermite m v)).const_mul (Real.sqrt ((m : ℝ) + 1))
    refine hprod.congr_deriv ?_
    have hrec := normProbHermite_three_term_rec m v
    have hsm1 : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have h1 : Real.sqrt ((m : ℝ) + 1) *
        (-v * Real.exp (-(v ^ 2 / 2)) * normProbHermite m v +
          Real.exp (-(v ^ 2 / 2)) * (Real.sqrt (m : ℝ) * normProbHermite (m - 1) v)) =
        -Real.sqrt ((m : ℝ) + 1) * Real.exp (-(v ^ 2 / 2)) *
          (v * normProbHermite m v - Real.sqrt (m : ℝ) * normProbHermite (m - 1) v) := by ring
    rw [h1, ← hrec]
    calc
      -Real.sqrt ((m : ℝ) + 1) * Real.exp (-(v ^ 2 / 2)) *
          (Real.sqrt ((m : ℝ) + 1) * normProbHermite (m + 1) v)
          = -(Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) *
              Real.exp (-(v ^ 2 / 2)) * normProbHermite (m + 1) v := by ring
      _ = -((m + 1 : ℕ) : ℝ) * Real.exp (-(v ^ 2 / 2)) * normProbHermite (m + 1) v := by
            rw [hsm1, Nat.cast_succ]

/-- Asymmetric Hermite basis function $\mathcal{H}_n(v) = \widetilde{\mathrm{He}}_n(v) e^{-v^2/2}$
(`main_v1.tex:306`). -/
noncomputable def hermiteBasisFn (n : ℕ) (v : ℝ) : ℝ :=
  normProbHermite n v * Real.exp (-(v ^ 2 / 2))

lemma hermiteBasisFn_def (n : ℕ) (v : ℝ) :
    hermiteBasisFn n v = normProbHermite n v * Real.exp (-(v ^ 2 / 2)) := by
  unfold hermiteBasisFn; rfl

lemma differentiable_hermiteBasisFn (n : ℕ) : Differentiable ℝ (hermiteBasisFn n) := by
  have h : hermiteBasisFn n = fun x : ℝ ↦ normProbHermite n x * Real.exp (-(x ^ 2 / 2)) := by
    ext x; exact hermiteBasisFn_def n x
  rw [h]
  exact (differentiable_normProbHermite n).mul
    (((differentiable_id.pow 2).div_const 2).neg.exp)

/-- Derivative identity $\mathcal{H}_n'(v) = -\sqrt{n+1}\mathcal{H}_{n+1}(v)$
(`main_v1.tex:367, 598`). -/
theorem hasDerivAt_hermiteBasisFn (n : ℕ) (v : ℝ) :
    HasDerivAt (hermiteBasisFn n) (-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v) v := by
  have hprod : HasDerivAt (fun x : ℝ ↦ normProbHermite n x * Real.exp (-(x ^ 2 / 2)))
      (Real.sqrt (n : ℝ) * normProbHermite (n - 1) v * Real.exp (-(v ^ 2 / 2)) +
        normProbHermite n v * (-v * Real.exp (-(v ^ 2 / 2)))) v :=
    (hasDerivAt_normProbHermite n v).mul (hasDerivAt_exp_neg_sq_div_two v)
  have hfn : (fun x : ℝ ↦ normProbHermite n x * Real.exp (-(x ^ 2 / 2))) = hermiteBasisFn n := by
    ext x; exact (hermiteBasisFn_def n x).symm
  rw [hfn] at hprod
  refine hprod.congr_deriv ?_
  have hrec := normProbHermite_three_term_rec n v
  calc
    Real.sqrt (n : ℝ) * normProbHermite (n - 1) v * Real.exp (-(v ^ 2 / 2)) +
        normProbHermite n v * (-v * Real.exp (-(v ^ 2 / 2)))
        = -(v * normProbHermite n v - Real.sqrt (n : ℝ) * normProbHermite (n - 1) v) *
            Real.exp (-(v ^ 2 / 2)) := by ring
    _ = -Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v := by
          rw [← hrec, hermiteBasisFn_def]
          ring

lemma deriv_hermiteBasisFn (n : ℕ) (v : ℝ) :
    deriv (hermiteBasisFn n) v = -Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v :=
  (hasDerivAt_hermiteBasisFn n v).deriv

/-- Velocity multiplication identity (`main_v1.tex:364`):
$v\mathcal{H}_n(v) = \sqrt{n+1}\mathcal{H}_{n+1}(v) + \sqrt{n}\mathcal{H}_{n-1}(v)$. -/
theorem mul_hermiteBasisFn (n : ℕ) (v : ℝ) :
    v * hermiteBasisFn n v =
      Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v +
        Real.sqrt (n : ℝ) * hermiteBasisFn (n - 1) v := by
  have hrec := normProbHermite_three_term_rec n v
  simp only [hermiteBasisFn_def]
  calc
    v * (normProbHermite n v * Real.exp (-(v ^ 2 / 2)))
        = (v * normProbHermite n v - Real.sqrt (n : ℝ) * normProbHermite (n - 1) v) *
            Real.exp (-(v ^ 2 / 2)) +
          Real.sqrt (n : ℝ) * (normProbHermite (n - 1) v * Real.exp (-(v ^ 2 / 2))) := by ring
    _ = Real.sqrt ((n : ℝ) + 1) * (normProbHermite (n + 1) v * Real.exp (-(v ^ 2 / 2))) +
          Real.sqrt (n : ℝ) * (normProbHermite (n - 1) v * Real.exp (-(v ^ 2 / 2))) := by
          rw [← hrec]
          ring

/-- Inverse Gaussian weight $w(v) = e^{v^2/2}$ (`main_v1.tex:314`). -/
noncomputable def invGaussianWeight (v : ℝ) : ℝ :=
  Real.exp (v ^ 2 / 2)

lemma invGaussianWeight_def (v : ℝ) : invGaussianWeight v = Real.exp (v ^ 2 / 2) := by
  unfold invGaussianWeight; rfl

lemma invGaussianWeight_pos (v : ℝ) : 0 < invGaussianWeight v := by
  rw [invGaussianWeight_def]; exact Real.exp_pos _

lemma invGaussianWeight_mul_gaussian (v : ℝ) :
    invGaussianWeight v * Real.exp (-(v ^ 2 / 2)) = 1 := by
  rw [invGaussianWeight_def, ← Real.exp_add]
  simp

/-- Weighted squared velocity norm $\|g\|_{w_v^{-1}}^2 = \int_{\mathbb{R}} |g(v)|^2 e^{v^2/2}\,dv$
(`main_v1.tex:153, 562`). -/
noncomputable def weightedVelNormSq (g : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, g v ^ 2 * invGaussianWeight v

lemma weightedVelNormSq_def (g : ℝ → ℝ) :
    weightedVelNormSq g = ∫ v : ℝ, g v ^ 2 * invGaussianWeight v := by
  unfold weightedVelNormSq; rfl

lemma weightedVelNormSq_nonneg (g : ℝ → ℝ) : 0 ≤ weightedVelNormSq g := by
  rw [weightedVelNormSq_def]
  exact integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (invGaussianWeight_pos v).le

/-- $n$-th Hermite moment $m_n(g) = \int_{\mathbb{R}} g(v)\widetilde{\mathrm{He}}_n(v)\,dv$
(`main_v1.tex:318, 531`). -/
noncomputable def hermiteMoment (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, g v * normProbHermite n v

lemma hermiteMoment_def (n : ℕ) (g : ℝ → ℝ) :
    hermiteMoment n g = ∫ v : ℝ, g v * normProbHermite n v := by
  unfold hermiteMoment; rfl

/-- Orthonormality of $\{\widetilde{\mathrm{He}}_n\}$ with respect to $e^{-v^2/2}\,dv$
(`main_v1.tex:314, 441`). -/
theorem integral_normProbHermite_mul_gaussian (m n : ℕ) :
    ∫ v : ℝ, normProbHermite m v * normProbHermite n v * Real.exp (-(v ^ 2 / 2)) =
      if m = n then 1 else 0 := by
  have hrew : (fun v : ℝ ↦ normProbHermite m v * normProbHermite n v * Real.exp (-(v ^ 2 / 2))) =
      fun v : ℝ ↦ (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
        (aeval v (Polynomial.hermite m) * aeval v (Polynomial.hermite n) *
          gaussianPDFReal 0 1 v) := by
    ext v
    rw [normProbHermite_def, normProbHermite_def, hermiteNormConst_def, hermiteNormConst_def,
      probHermite_def, probHermite_def, Real.sqrt_mul (Nat.cast_nonneg m.factorial),
      Real.sqrt_mul (Nat.cast_nonneg n.factorial), gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hm : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
    have hn : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    calc
      aeval v (Polynomial.hermite m) /
          (Real.sqrt (m.factorial : ℝ) * Real.sqrt (Real.sqrt (2 * Real.pi))) *
          (aeval v (Polynomial.hermite n) /
            (Real.sqrt (n.factorial : ℝ) * Real.sqrt (Real.sqrt (2 * Real.pi)))) *
          Real.exp (-(v ^ 2 / 2))
          = (aeval v (Polynomial.hermite m) * aeval v (Polynomial.hermite n) *
              Real.exp (-(v ^ 2 / 2))) /
              (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) *
                (Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.sqrt (2 * Real.pi)))) := by
            ring
      _ = (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
            (aeval v (Polynomial.hermite m) * aeval v (Polynomial.hermite n) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2 / 2))) := by
            have hexp : Real.exp (-(v ^ 2 / 2)) = Real.exp (-v ^ 2 / 2) := by
              congr 1; ring
            rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), hexp]
            field_simp [hpi, hm, hn]
  rw [hrew, integral_const_mul, TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal]
  split_ifs with h
  · subst h
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg m.factorial), inv_mul_cancel₀ hm]
  · simp

/-- Orthonormality of $\{\mathcal{H}_n\}$ with respect to $w(v) = e^{v^2/2}$. -/
theorem integral_hermiteBasisFn_mul_weighted (m n : ℕ) :
    ∫ v : ℝ, hermiteBasisFn m v * hermiteBasisFn n v * invGaussianWeight v =
      if m = n then 1 else 0 := by
  have hrew : (fun v : ℝ ↦ hermiteBasisFn m v * hermiteBasisFn n v * invGaussianWeight v) =
      fun v : ℝ ↦ normProbHermite m v * normProbHermite n v * Real.exp (-(v ^ 2 / 2)) := by
    ext v
    rw [hermiteBasisFn_def, hermiteBasisFn_def, invGaussianWeight_def]
    calc
      normProbHermite m v * Real.exp (-(v ^ 2 / 2)) *
          (normProbHermite n v * Real.exp (-(v ^ 2 / 2))) * Real.exp (v ^ 2 / 2)
          = normProbHermite m v * normProbHermite n v *
              (Real.exp (-(v ^ 2 / 2)) * (Real.exp (-(v ^ 2 / 2)) * Real.exp (v ^ 2 / 2))) := by
            ring
      _ = normProbHermite m v * normProbHermite n v * Real.exp (-(v ^ 2 / 2)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hrew, integral_normProbHermite_mul_gaussian]

/-- Parseval identity in $L^2(\mathbb{R}, e^{v^2/2}\,dv)$ (`main_v1.tex:436, 562`):
$\sum_{n=0}^{\infty} m_n(g)^2 = \|g\|_{w_v^{-1}}^2$. -/
theorem tsum_sq_hermiteMoment_eq {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun v ↦ g v ^ 2 * invGaussianWeight v) volume) :
    ∑' n : ℕ, hermiteMoment n g ^ 2 = weightedVelNormSq g := by
  have hγ : (gaussianReal 0 1 : Measure ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hpdf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    fun_prop
  let ψ : ℝ → ℝ := fun v ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * g v * invGaussianWeight v
  have hψ_meas_vol : AEStronglyMeasurable ψ volume := by
    have hm : Measurable (fun v : ℝ ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * invGaussianWeight v) := by
      have : invGaussianWeight = fun v : ℝ ↦ Real.exp (v ^ 2 / 2) := by
        ext v; exact invGaussianWeight_def v
      rw [this]
      fun_prop
    have hmul : AEStronglyMeasurable
        (fun v ↦ ((2 * Real.pi) ^ ((1 : ℝ) / 4) * invGaussianWeight v) * g v) volume :=
      hm.aestronglyMeasurable.mul hg_meas
    simpa [ψ, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hψ_meas : AEStronglyMeasurable ψ (gaussianReal 0 1) := by
    rw [hγ]
    exact hψ_meas_vol.mono_ac (withDensity_absolutelyContinuous _ _)
  have hψ_sq : Integrable (fun v ↦ ψ v ^ 2) (gaussianReal 0 1) := by
    rw [hγ, integrable_withDensity_iff hpdf_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew : (fun v : ℝ ↦ ψ v ^ 2 * (ENNReal.ofReal (gaussianPDFReal 0 1 v)).toReal) =
        fun v : ℝ ↦ g v ^ 2 * invGaussianWeight v := by
      ext v
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 v)]
      simp only [ψ, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, invGaussianWeight_def]
      have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hsq : ((2 * Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (2 * Real.pi) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
        norm_num [Real.sqrt_eq_rpow]
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp : Real.exp (v ^ 2 / 2) * Real.exp (-v ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]
        have hzero : v ^ 2 / 2 + -v ^ 2 / 2 = 0 := by ring
        rw [hzero, Real.exp_zero]
      calc
        ((2 * Real.pi) ^ ((1 : ℝ) / 4) * g v * Real.exp (v ^ 2 / 2)) ^ 2 *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2 / 2))
            = (((2 * Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * (Real.sqrt (2 * Real.pi))⁻¹) *
                g v ^ 2 * (Real.exp (v ^ 2 / 2) ^ 2 * Real.exp (-v ^ 2 / 2)) := by ring
        _ = g v ^ 2 * Real.exp (v ^ 2 / 2) := by
              rw [hsq, mul_inv_cancel₀ hpi, one_mul, sq (Real.exp (v ^ 2 / 2)),
                mul_assoc (Real.exp _), hexp, mul_one]
    rw [hrew]
    exact hg_int
  have hψ_mem : MemLp ψ 2 (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq hψ_meas).2 hψ_sq
  let u : Lp ℝ 2 (gaussianReal 0 1) := hψ_mem.toLp ψ
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  have hparseval : ‖u‖ ^ 2 = ∑' n : ℕ, ‖inner ℝ (b n) u‖ ^ 2 := by
    have h2 : (0 : ℝ) < ((2 : ENNReal)).toReal := by norm_num
    have hlp := lp.norm_rpow_eq_tsum h2 (b.repr u)
    simpa [b.repr.norm_map u, HilbertBasis.repr_apply_apply] using hlp
  have hinner : ∀ n : ℕ, inner ℝ (b n) u = hermiteMoment n g := by
    intro n
    rw [L2.inner_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hb_γ : ⇑(b n) =ᵐ[volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)]
        fun x ↦ aeval x (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ) := by
      rw [← hγ]
      simpa using TauCeti.coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) n
    have hu_γ : (u : ℝ → ℝ) =ᵐ[volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)]
        ψ := by
      rw [← hγ]
      exact hψ_mem.coeFn_toLp
    have hb_vol : ∀ᵐ v ∂volume, (b n : ℝ → ℝ) v =
        aeval v (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ) := by
      filter_upwards [(ae_withDensity_iff hpdf_meas).1 hb_γ] with v hv
      exact hv (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 v one_ne_zero)).ne'
    have hu_vol : ∀ᵐ v ∂volume, (u : ℝ → ℝ) v = ψ v := by
      filter_upwards [(ae_withDensity_iff hpdf_meas).1 hu_γ] with v hv
      exact hv (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 v one_ne_zero)).ne'
    have hae : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
        @inner ℝ _ _ ((b n : ℝ → ℝ) x) ((u : ℝ → ℝ) x)) =ᵐ[volume]
        fun v : ℝ ↦ g v * normProbHermite n v := by
      filter_upwards [hb_vol, hu_vol] with v hbv huv
      rw [hbv, huv]
      simp only [ψ, smul_eq_mul, RCLike.inner_apply, conj_trivial,
        gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, invGaussianWeight_def,
        normProbHermite_def, hermiteNormConst_def, probHermite_def]
      rw [Real.sqrt_mul (Nat.cast_nonneg n.factorial)]
      have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq4 : ((2 * Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (2 * Real.pi) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
        norm_num [Real.sqrt_eq_rpow]
      have hpi4 : Real.sqrt (Real.sqrt (2 * Real.pi)) = (2 * Real.pi) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos]
        norm_num
      have hpi4_ne : (2 * Real.pi) ^ ((1 : ℝ) / 4) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hexp : Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]
        have hzero : -v ^ 2 / 2 + v ^ 2 / 2 = 0 := by ring
        rw [hzero, Real.exp_zero]
      rw [hpi4]
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2 / 2) *
            ((2 * Real.pi) ^ ((1 : ℝ) / 4) * g v * Real.exp (v ^ 2 / 2) *
              (aeval v (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ)))
            = ((Real.sqrt (2 * Real.pi))⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 4)) ^ 2) *
                (g v * (aeval v (Polynomial.hermite n) /
                  (Real.sqrt (n.factorial : ℝ) * (2 * Real.pi) ^ ((1 : ℝ) / 4)))) *
                (Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 2)) := by
              simp only [div_eq_mul_inv, mul_inv]
              have hcancel : (2 * Real.pi) ^ ((1 : ℝ) / 4) *
                  ((2 * Real.pi) ^ ((1 : ℝ) / 4))⁻¹ = 1 := mul_inv_cancel₀ hpi4_ne
              have h1 : (2 * Real.pi) ^ ((1 : ℝ) / 4) =
                  ((2 * Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 *
                    ((2 * Real.pi) ^ ((1 : ℝ) / 4))⁻¹ := by
                rw [sq, mul_assoc, hcancel, mul_one]
              simp only [div_eq_mul_inv] at h1
              conv_lhs => rw [h1]
              ring
        _ = g v * (aeval v (Polynomial.hermite n) /
              (Real.sqrt (n.factorial : ℝ) * (2 * Real.pi) ^ ((1 : ℝ) / 4))) := by
              rw [hsq4, inv_mul_cancel₀ hpi, one_mul, hexp, mul_one]
    rw [integral_congr_ae hae, hermiteMoment_def]
  simp_rw [hinner, Real.norm_eq_abs, sq_abs] at hparseval
  rw [← hparseval, ← real_inner_self_eq_norm_sq u, L2.inner_def,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hu_γ : (u : ℝ → ℝ) =ᵐ[volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)]
      ψ := by
    rw [← hγ]
    exact hψ_mem.coeFn_toLp
  have hu_vol : ∀ᵐ v ∂volume, (u : ℝ → ℝ) v = ψ v := by
    filter_upwards [(ae_withDensity_iff hpdf_meas).1 hu_γ] with v hv
    exact hv (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 v one_ne_zero)).ne'
  have hae2 : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
      @inner ℝ _ _ ((u : ℝ → ℝ) x) ((u : ℝ → ℝ) x)) =ᵐ[volume]
      fun v : ℝ ↦ g v ^ 2 * invGaussianWeight v := by
    filter_upwards [hu_vol] with v huv
    rw [huv]
    simp only [ψ, smul_eq_mul, RCLike.inner_apply, conj_trivial, gaussianPDFReal_def,
      NNReal.coe_one, mul_one, sub_zero, invGaussianWeight_def]
    have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hsq4 : ((2 * Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (2 * Real.pi) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
      norm_num [Real.sqrt_eq_rpow]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : Real.exp (-v ^ 2 / 2) * (Real.exp (v ^ 2 / 2) * Real.exp (v ^ 2 / 2)) =
        Real.exp (v ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2 / 2) *
          ((2 * Real.pi) ^ ((1 : ℝ) / 4) * g v * Real.exp (v ^ 2 / 2) *
            ((2 * Real.pi) ^ ((1 : ℝ) / 4) * g v * Real.exp (v ^ 2 / 2)))
          = (((2 * Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * (Real.sqrt (2 * Real.pi))⁻¹) *
              g v ^ 2 *
              (Real.exp (-v ^ 2 / 2) * (Real.exp (v ^ 2 / 2) * Real.exp (v ^ 2 / 2))) := by
            ring
      _ = g v ^ 2 * Real.exp (v ^ 2 / 2) := by
            rw [hsq4, mul_inv_cancel₀ hpi, one_mul, hexp]
  rw [integral_congr_ae hae2, weightedVelNormSq_def]

/-- Summability of squared Hermite moments for $g \in L^2(\mathbb{R}, e^{v^2/2}\,dv)$. -/
theorem summable_sq_hermiteMoment {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun v ↦ g v ^ 2 * invGaussianWeight v) volume) :
    Summable (fun n : ℕ ↦ hermiteMoment n g ^ 2) := by
  by_cases hzero : weightedVelNormSq g = 0
  · have hae_prod : (fun v ↦ g v ^ 2 * invGaussianWeight v) =ᵐ[volume] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun v ↦
          mul_nonneg (sq_nonneg _) (invGaussianWeight_pos v).le) hg_int]
      simpa [weightedVelNormSq_def] using hzero
    have hae_g : g =ᵐ[volume] 0 := by
      filter_upwards [hae_prod] with v hv
      simp only [Pi.zero_apply] at hv ⊢
      rcases mul_eq_zero.mp hv with hsq | hw
      · exact sq_eq_zero_iff.mp hsq
      · exact absurd hw (invGaussianWeight_pos v).ne'
    have hmom_zero : (fun n : ℕ ↦ hermiteMoment n g ^ 2) = fun _ ↦ 0 := by
      ext n
      have hae_m : (fun v ↦ g v * normProbHermite n v) =ᵐ[volume] 0 := by
        filter_upwards [hae_g] with v hv
        simp [hv]
      simp [hermiteMoment_def, integral_congr_ae hae_m]
    rw [hmom_zero]
    exact summable_zero
  · by_contra hnot
    have hsum := tsum_sq_hermiteMoment_eq hg_meas hg_int
    rw [tsum_eq_zero_of_not_summable hnot] at hsum
    exact hzero hsum.symm

/-- Macroscopic mass density $\rho(g) = \int_{\mathbb{R}} g(v)\,dv$ (`eq:hydro mom`). -/
noncomputable def macroDensity (g : ℝ → ℝ) : ℝ := ∫ v : ℝ, g v

lemma macroDensity_def (g : ℝ → ℝ) : macroDensity g = ∫ v : ℝ, g v := by
  unfold macroDensity; rfl

/-- Macroscopic momentum density $J(g) = \int_{\mathbb{R}} v g(v)\,dv$ (`eq:hydro mom`). -/
noncomputable def macroMomentum (g : ℝ → ℝ) : ℝ := ∫ v : ℝ, v * g v

lemma macroMomentum_def (g : ℝ → ℝ) : macroMomentum g = ∫ v : ℝ, v * g v := by
  unfold macroMomentum; rfl

/-- Macroscopic kinetic energy $\mathcal{E}(g) = \int_{\mathbb{R}} \frac{v^2}{2} g(v)\,dv$
(`eq:hydro mom`). -/
noncomputable def macroEnergy (g : ℝ → ℝ) : ℝ := ∫ v : ℝ, (v ^ 2 / 2) * g v

lemma macroEnergy_def (g : ℝ → ℝ) : macroEnergy g = ∫ v : ℝ, (v ^ 2 / 2) * g v := by
  unfold macroEnergy; rfl

/-- Macroscopic pressure $p(g; u) = \int_{\mathbb{R}} (v - u)^2 g(v)\,dv$ (`eq:hydro mom`). -/
noncomputable def macroPressure (g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v : ℝ, (v - u) ^ 2 * g v

lemma macroPressure_def (g : ℝ → ℝ) (u : ℝ) :
    macroPressure g u = ∫ v : ℝ, (v - u) ^ 2 * g v := by
  unfold macroPressure; rfl

/-- Macroscopic heat flux $q(g; u) = \int_{\mathbb{R}} \frac{(v - u)^3}{2} g(v)\,dv$
(`main_v1.tex:279`). -/
noncomputable def macroHeatFlux (g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v : ℝ, ((v - u) ^ 3 / 2) * g v

lemma macroHeatFlux_def (g : ℝ → ℝ) (u : ℝ) :
    macroHeatFlux g u = ∫ v : ℝ, ((v - u) ^ 3 / 2) * g v := by
  unfold macroHeatFlux; rfl

/-- Energy decomposition $\mathcal{E} = \frac{1}{2} p + \frac{1}{2} \rho u^2$
(`eq:hydro mom`, `main_v1.tex:248`). -/
theorem macroEnergy_eq_half_pressure_add_kinetic {g : ℝ → ℝ} {u : ℝ}
    (h0 : Integrable g volume) (h1 : Integrable (fun v ↦ v * g v) volume)
    (h2 : Integrable (fun v ↦ v ^ 2 * g v) volume)
    (hmom : macroMomentum g = macroDensity g * u) :
    macroEnergy g = macroPressure g u / 2 + macroDensity g * u ^ 2 / 2 := by
  have hp : macroPressure g u =
      (∫ v, v ^ 2 * g v) - 2 * u * macroMomentum g + u ^ 2 * macroDensity g := by
    have hrew : (fun v ↦ (v - u) ^ 2 * g v) =
        fun v ↦ v ^ 2 * g v - 2 * u * (v * g v) + u ^ 2 * g v := by
      ext v; ring
    have hsub : Integrable (fun v ↦ v ^ 2 * g v - 2 * u * (v * g v)) volume :=
      h2.sub (h1.const_mul (2 * u))
    rw [macroPressure, hrew, integral_add hsub (h0.const_mul (u ^ 2)),
      integral_sub h2 (h1.const_mul (2 * u)), integral_const_mul, integral_const_mul]
    rfl
  have he : macroEnergy g = (∫ v, v ^ 2 * g v) / 2 := by
    have hrew : (fun v ↦ (v ^ 2 / 2) * g v) = fun v ↦ (1 / 2 : ℝ) * (v ^ 2 * g v) := by
      ext v; ring
    rw [macroEnergy, hrew, integral_const_mul]
    ring
  rw [he, hp, hmom]
  ring

/-- Zeroth Hermite moment relation $m_0 = (2\pi)^{-1/4} \rho$ (`main_v1.tex:336`). -/
theorem hermiteMoment_zero_eq_mass (g : ℝ → ℝ) :
    hermiteMoment 0 g = (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * macroDensity g := by
  rw [hermiteMoment_def, macroDensity, ← integral_const_mul]
  congr 1 with v
  rw [normProbHermite_def, probHermite_zero, hermiteNormConst_def]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
  ring

/-- First Hermite moment relation $m_1 = (2\pi)^{-1/4} (\rho u)$ (`main_v1.tex:337`). -/
theorem hermiteMoment_one_eq_momentum (g : ℝ → ℝ) :
    hermiteMoment 1 g = (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * macroMomentum g := by
  rw [hermiteMoment_def, macroMomentum, ← integral_const_mul]
  congr 1 with v
  rw [normProbHermite_def, probHermite_one, hermiteNormConst_def]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  ring

/-- Second Hermite moment relation $m_2 = (2\sqrt{2\pi})^{-1/2}(2\mathcal{E} - \rho)$
(`main_v1.tex:338`). -/
theorem hermiteMoment_two_eq_energy {g : ℝ → ℝ}
    (h0 : Integrable g volume) (h2 : Integrable (fun v ↦ v ^ 2 * g v) volume) :
    hermiteMoment 2 g = (Real.sqrt (2 * Real.sqrt (2 * Real.pi)))⁻¹ *
      (2 * macroEnergy g - macroDensity g) := by
  have he : 2 * macroEnergy g = ∫ v, v ^ 2 * g v := by
    have hrew : (fun v ↦ (v ^ 2 / 2) * g v) = fun v ↦ (1 / 2 : ℝ) * (v ^ 2 * g v) := by
      ext v; ring
    rw [macroEnergy, hrew, integral_const_mul]
    ring
  rw [hermiteMoment_def, he, macroDensity, ← integral_sub h2 h0, ← integral_const_mul]
  congr 1 with v
  rw [normProbHermite_def, probHermite_two, hermiteNormConst_def]
  have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hf2]
  ring

/-- Third Hermite moment relation $m_3 = (6\sqrt{2\pi})^{-1/2}(2q + 3pu + \rho u^3 - 3\rho u)$
(`main_v1.tex:339`). -/
theorem hermiteMoment_three_eq_flux {g : ℝ → ℝ} {u : ℝ}
    (h0 : Integrable g volume) (h1 : Integrable (fun v ↦ v * g v) volume)
    (h2 : Integrable (fun v ↦ v ^ 2 * g v) volume)
    (h3 : Integrable (fun v ↦ v ^ 3 * g v) volume)
    (hmom : macroMomentum g = macroDensity g * u) :
    hermiteMoment 3 g = (Real.sqrt (6 * Real.sqrt (2 * Real.pi)))⁻¹ *
      (2 * macroHeatFlux g u + 3 * macroPressure g u * u +
        macroDensity g * u ^ 3 - 3 * macroDensity g * u) := by
  dsimp only [macroMomentum, macroDensity] at hmom
  have hq : 2 * macroHeatFlux g u =
      (∫ v, v ^ 3 * g v) - 3 * u * (∫ v, v ^ 2 * g v) +
        3 * u ^ 2 * (∫ v, v * g v) - u ^ 3 * (∫ v, g v) := by
    have hrew : (fun v ↦ ((v - u) ^ 3 / 2) * g v) =
        fun v ↦ (1 / 2 : ℝ) * (v ^ 3 * g v - 3 * u * (v ^ 2 * g v) +
          3 * u ^ 2 * (v * g v) - u ^ 3 * g v) := by
      ext v; ring
    have h12 : Integrable (fun v ↦ v ^ 3 * g v - 3 * u * (v ^ 2 * g v)) volume :=
      h3.sub (h2.const_mul (3 * u))
    have h123 : Integrable (fun v ↦ v ^ 3 * g v - 3 * u * (v ^ 2 * g v) +
        3 * u ^ 2 * (v * g v)) volume := h12.add (h1.const_mul (3 * u ^ 2))
    rw [macroHeatFlux, hrew, integral_const_mul, integral_sub h123 (h0.const_mul (u ^ 3)),
      integral_add h12 (h1.const_mul (3 * u ^ 2)), integral_sub h3 (h2.const_mul (3 * u)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hp : macroPressure g u =
      (∫ v, v ^ 2 * g v) - 2 * u * (∫ v, v * g v) + u ^ 2 * (∫ v, g v) := by
    have hrew : (fun v ↦ (v - u) ^ 2 * g v) =
        fun v ↦ v ^ 2 * g v - 2 * u * (v * g v) + u ^ 2 * g v := by
      ext v; ring
    have hsub : Integrable (fun v ↦ v ^ 2 * g v - 2 * u * (v * g v)) volume :=
      h2.sub (h1.const_mul (2 * u))
    rw [macroPressure, hrew, integral_add hsub (h0.const_mul (u ^ 2)),
      integral_sub h2 (h1.const_mul (2 * u)), integral_const_mul, integral_const_mul]
  have hcomb : 2 * macroHeatFlux g u + 3 * macroPressure g u * u +
      macroDensity g * u ^ 3 - 3 * macroDensity g * u =
      (∫ v, v ^ 3 * g v) - 3 * (∫ v, v * g v) := by
    rw [hq, hp, hmom]
    dsimp only [macroDensity]
    ring
  rw [hermiteMoment_def, hcomb, ← integral_const_mul, ← integral_sub h3 (h1.const_mul 3),
    ← integral_const_mul]
  congr 1 with v
  rw [normProbHermite_def, probHermite_three, hermiteNormConst_def]
  have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hf3]
  ring

end Papers.arxiv_2508_18412
