module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04809.Defs
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Time-Domain Kirchhoff--Helmholtz Surface Integral and Normal Derivative

Formalizes the three-dimensional time-domain Kirchhoff--Helmholtz boundary integral for the
acoustic pressure $p(\mathbf{x}, t)$ outside a spherical surface $S_a$ of radius $a > 0$,
together with the boundary integral representation for its spatial normal derivative
$\partial p(\mathbf{x}, t)/\partial n$.

## Main declarations

* `Papers.arxiv_2506_04809.kirchhoffIntegrand`, `kirchhoffSphereIntegral`: the time-domain
  Kirchhoff--Helmholtz integrand and surface integral over a sphere of radius $a$.
* `Papers.arxiv_2506_04809.kirchhoffNormalIntegrand`, `kirchhoffNormalSphereIntegral`: the
  normal-derivative integrand and surface integral over a sphere of radius $a$.
* `Papers.arxiv_2506_04809.hasDerivAt_kirchhoffIntegrand_line`: exact directional derivative
  of `kirchhoffIntegrand` along $\mathbf{x} + s\hat{\mathbf{n}}$ at $s = 0$, deriving the
  normal-derivative kernel from the pressure kernel.
* `Papers.arxiv_2506_04809.hasDerivAt_kirchhoffSphereIntegral_line`: integral-level
  directional derivative of `kirchhoffSphereIntegral` along $\mathbf{x} + s\hat{\mathbf{n}}$
  at $s = 0$, proving differentiation under the spherical surface integral.
* `Papers.arxiv_2506_04809.hasDerivAt_kirchhoffSphereIntegral_line_witness`: concrete
  non-vacuity witness instantiating `hasDerivAt_kirchhoffSphereIntegral_line`.
* `Papers.arxiv_2506_04809.kirchhoffSphereIntegral_interior_neg`: sign reversal when switching
  between exterior and interior normal conventions.

## Source correspondence

* `Manuscript.tex`:
  - Eq. (1) (`Manuscript.tex:164–184`): `kirchhoffIntegrand`, `kirchhoffSphereIntegral`.
  - Eq. (2) (`Manuscript.tex:205–237`): `kirchhoffNormalIntegrand`,
    `kirchhoffNormalSphereIntegral`, `hasDerivAt_kirchhoffIntegrand_line`,
    `hasDerivAt_kirchhoffSphereIntegral_line`.
  - Interior normal sign observation:
    `kirchhoffSphereIntegral_interior_neg`.

## Formalization notes

None for the continuous Kirchhoff--Helmholtz formulas in Section 2; see
`README.md` (`## Formalization Notes`) for notes on Section 2.1, Section 2.2,
and Appendix A.
-/

public section

noncomputable section

open MeasureTheory Metric
open scoped Real Topology

namespace Papers.arxiv_2506_04809

/-! ### Auxiliary kinematic lemmas -/

/-- For distinct points `x ≠ y`, the Euclidean distance `dispDist x y` is strictly positive. -/
theorem dispDist_pos_of_ne {x y : E3} (hxy : x ≠ y) : 0 < dispDist x y :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hxy)

/-- For distinct points `x ≠ y`, `unitDir x y` has unit Euclidean norm. -/
theorem norm_unitDir_of_ne {x y : E3} (hxy : x ≠ y) : ‖unitDir x y‖ = 1 := by
  have hpos : 0 < ‖x - y‖ := dispDist_pos_of_ne hxy
  rw [unitDir_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Inner product of `unitDir x y` with `x - y` equals `dispDist x y`. -/
theorem inner_unitDir_sub (x y : E3) : inner ℝ (unitDir x y) (x - y) = dispDist x y := by
  by_cases hxy : x = y
  · subst hxy; simp [unitDir_apply, dispDist_apply]
  · have hpos : 0 < ‖x - y‖ := dispDist_pos_of_ne hxy
    rw [unitDir_apply, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      dispDist_apply]
    field_simp [hpos.ne']

/-! ### Kirchhoff--Helmholtz pressure and normal-derivative integrals -/

/-- Integrand of the time-domain Kirchhoff--Helmholtz boundary integral:
$\hat{\mathbf{r}}\cdot\hat{\mathbf{n}}_1 \left(\frac{\dot{p}_1}{Rc} + \frac{p_1}{R^2}\right)
- \frac{1}{R}\frac{\partial p_1}{\partial n_1}$ evaluated at retarded time $\tau = t - R/c$. -/
@[expose] def kirchhoffIntegrand (c : ℝ) (p dpdt dpdn : E3 → ℝ → ℝ) (n₁ x y : E3) (t : ℝ) : ℝ :=
  let rhat := unitDir x y
  let R := dispDist x y
  let τ := retardedTime c x y t
  inner ℝ rhat n₁ * (dpdt y τ / (R * c) + p y τ / R ^ 2) - dpdn y τ / R

theorem kirchhoffIntegrand_def (c : ℝ) (p dpdt dpdn : E3 → ℝ → ℝ) (n₁ x y : E3) (t : ℝ) :
    kirchhoffIntegrand c p dpdt dpdn n₁ x y t =
      inner ℝ (unitDir x y) n₁ *
        (dpdt y (retardedTime c x y t) / (dispDist x y * c) +
          p y (retardedTime c x y t) / dispDist x y ^ 2) -
        dpdn y (retardedTime c x y t) / dispDist x y := rfl

/-- Time-domain Kirchhoff--Helmholtz integral over the sphere of radius `a` centered at the
origin, parameterized via `(volume : Measure E3).toSphere` on the unit sphere $\mathbb{S}^2$
with outward unit normal $\hat{\mathbf{n}}_1 = \mathbf{u}$ and surface element
$dS = a^2\,d\sigma(\mathbf{u})$. -/
@[expose] def kirchhoffSphereIntegral (a c : ℝ) (p dpdt dpdn : E3 → ℝ → ℝ) (x : E3) (t : ℝ) :
    ℝ :=
  (a ^ 2 / (4 * Real.pi)) *
    ∫ u : S2, kirchhoffIntegrand c p dpdt dpdn (u : E3) x (a • (u : E3)) t
      ∂(volume : Measure E3).toSphere

theorem kirchhoffSphereIntegral_def (a c : ℝ) (p dpdt dpdn : E3 → ℝ → ℝ) (x : E3) (t : ℝ) :
    kirchhoffSphereIntegral a c p dpdt dpdn x t =
      (a ^ 2 / (4 * Real.pi)) *
        ∫ u : S2, kirchhoffIntegrand c p dpdt dpdn (u : E3) x (a • (u : E3)) t
          ∂(volume : Measure E3).toSphere := rfl

/-- Integrand for the normal derivative $\partial p(\mathbf{x}, t)/\partial n$ of the
time-domain Kirchhoff--Helmholtz boundary integral:
$\left(\frac{\dot{p}_1}{R^2 c} + \frac{p_1}{R^3}\right)\hat{\mathbf{n}}\cdot\hat{\mathbf{n}}_1
- \left(\frac{\ddot{p}_1}{Rc^2} + 3\frac{\dot{p}_1}{R^2 c} + 3\frac{p_1}{R^3}\right)
  (\hat{\mathbf{r}}\cdot\hat{\mathbf{n}}_1)(\hat{\mathbf{r}}\cdot\hat{\mathbf{n}})
+ \left(\frac{1}{R^2}\frac{\partial p_1}{\partial n_1}
  + \frac{1}{Rc}\frac{\partial \dot{p}_1}{\partial n_1}\right)
  \hat{\mathbf{r}}\cdot\hat{\mathbf{n}}$. -/
@[expose] def kirchhoffNormalIntegrand (c : ℝ) (p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ)
    (n₁ n x y : E3) (t : ℝ) : ℝ :=
  let rhat := unitDir x y
  let R := dispDist x y
  let τ := retardedTime c x y t
  (dpdt y τ / (R ^ 2 * c) + p y τ / R ^ 3) * inner ℝ n n₁ -
    (d2pdt2 y τ / (R * c ^ 2) + 3 * dpdt y τ / (R ^ 2 * c) + 3 * p y τ / R ^ 3) *
      (inner ℝ rhat n₁ * inner ℝ rhat n) +
    (dpdn y τ / R ^ 2 + d2pdtdn y τ / (R * c)) * inner ℝ rhat n

theorem kirchhoffNormalIntegrand_def (c : ℝ) (p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ)
    (n₁ n x y : E3) (t : ℝ) :
    kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn n₁ n x y t =
      (dpdt y (retardedTime c x y t) / (dispDist x y ^ 2 * c) +
          p y (retardedTime c x y t) / dispDist x y ^ 3) * inner ℝ n n₁ -
        (d2pdt2 y (retardedTime c x y t) / (dispDist x y * c ^ 2) +
          3 * dpdt y (retardedTime c x y t) / (dispDist x y ^ 2 * c) +
          3 * p y (retardedTime c x y t) / dispDist x y ^ 3) *
          (inner ℝ (unitDir x y) n₁ * inner ℝ (unitDir x y) n) +
        (dpdn y (retardedTime c x y t) / dispDist x y ^ 2 +
          d2pdtdn y (retardedTime c x y t) / (dispDist x y * c)) *
          inner ℝ (unitDir x y) n := rfl

/-- Normal derivative of the time-domain Kirchhoff--Helmholtz integral over the sphere of
radius `a` centered at the origin. -/
@[expose] def kirchhoffNormalSphereIntegral (a c : ℝ) (p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ)
    (n x : E3) (t : ℝ) : ℝ :=
  (a ^ 2 / (4 * Real.pi)) *
    ∫ u : S2, kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn (u : E3) n x (a • (u : E3)) t
      ∂(volume : Measure E3).toSphere

theorem kirchhoffNormalSphereIntegral_def (a c : ℝ) (p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ)
    (n x : E3) (t : ℝ) :
    kirchhoffNormalSphereIntegral a c p dpdt d2pdt2 dpdn d2pdtdn n x t =
      (a ^ 2 / (4 * Real.pi)) *
        ∫ u : S2, kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn
          (u : E3) n x (a • (u : E3)) t ∂(volume : Measure E3).toSphere := rfl

/-! ### Directional derivative derivation of the normal-derivative kernel -/

private lemma hasDerivAt_dispDist_line {x y n : E3} (hxy : x ≠ y) :
    HasDerivAt (fun s : ℝ ↦ dispDist (x + s • n) y) (inner ℝ (unitDir x y) n) 0 := by
  have hRpos : 0 < ‖x - y‖ := dispDist_pos_of_ne hxy
  have hsq_eq : (fun s : ℝ ↦ ‖(x + s • n) - y‖ ^ 2) =
      fun s : ℝ ↦ (‖x - y‖ ^ 2 + 2 * inner ℝ (x - y) n * s) + ‖n‖ ^ 2 * s ^ 2 := by
    ext s
    rw [show (x + s • n) - y = (x - y) + s • n by abel, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hderiv_poly : HasDerivAt
      (fun s : ℝ ↦ (‖x - y‖ ^ 2 + 2 * inner ℝ (x - y) n * s) + ‖n‖ ^ 2 * s ^ 2)
      (2 * inner ℝ (x - y) n) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ‖x - y‖ ^ 2 + 2 * inner ℝ (x - y) n * s)
        (2 * inner ℝ (x - y) n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ (x - y) n)).const_add
        (‖x - y‖ ^ 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ ‖n‖ ^ 2 * s ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (‖n‖ ^ 2))
    convert h1.add h2 using 1
    ring
  have hderiv_sq : HasDerivAt (fun s : ℝ ↦ ‖(x + s • n) - y‖ ^ 2)
      (2 * inner ℝ (x - y) n) 0 := by
    rw [hsq_eq]; exact hderiv_poly
  have hpos0 : ‖(x + (0 : ℝ) • n) - y‖ ^ 2 ≠ 0 := by
    simp only [zero_smul, add_zero]
    positivity
  have hsqrt := (Real.hasDerivAt_sqrt hpos0).comp (0 : ℝ) hderiv_sq
  have hcongr : (Real.sqrt ∘ fun s : ℝ ↦ ‖(x + s • n) - y‖ ^ 2) =
      fun s : ℝ ↦ dispDist (x + s • n) y := by
    ext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [hcongr] at hsqrt
  refine hsqrt.congr_deriv ?_
  simp only [zero_smul, add_zero, Real.sqrt_sq hRpos.le]
  rw [unitDir_apply, inner_smul_left, RCLike.conj_to_real]
  field_simp [hRpos.ne']

private lemma hasDerivAt_inner_unitDir_line {x y n n₁ : E3} (hxy : x ≠ y) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (unitDir (x + s • n) y) n₁)
      ((inner ℝ n n₁ - inner ℝ (unitDir x y) n₁ * inner ℝ (unitDir x y) n) / dispDist x y) 0 := by
  have hRpos : 0 < dispDist x y := dispDist_pos_of_ne hxy
  have hnum : HasDerivAt (fun s : ℝ ↦ inner ℝ ((x + s • n) - y) n₁) (inner ℝ n n₁) 0 := by
    have heq : (fun s : ℝ ↦ inner ℝ ((x + s • n) - y) n₁) =
        fun s : ℝ ↦ inner ℝ (x - y) n₁ + inner ℝ n n₁ * s := by
      ext s
      rw [show (x + s • n) - y = (x - y) + s • n by abel, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
      ring
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (inner ℝ n n₁)).const_add (inner ℝ (x - y) n₁)
  have hden : HasDerivAt (fun s : ℝ ↦ dispDist (x + s • n) y) (inner ℝ (unitDir x y) n) 0 :=
    hasDerivAt_dispDist_line hxy
  have hdiv := hnum.div hden (by simpa using hRpos.ne')
  have hcongr : ((fun s : ℝ ↦ inner ℝ ((x + s • n) - y) n₁) /
      fun s : ℝ ↦ dispDist (x + s • n) y) =
      fun s : ℝ ↦ inner ℝ (unitDir (x + s • n) y) n₁ := by
    ext s
    rw [Pi.div_apply, unitDir_apply, dispDist_apply, inner_smul_left, RCLike.conj_to_real,
      div_eq_inv_mul]
  rw [hcongr] at hdiv
  refine hdiv.congr_deriv ?_
  simp only [zero_smul, add_zero]
  have hdir : inner ℝ (x - y) n₁ = dispDist x y * inner ℝ (unitDir x y) n₁ := by
    rw [unitDir_apply, dispDist_apply, inner_smul_left, RCLike.conj_to_real,
      mul_inv_cancel_left₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).ne']
  rw [hdir, dispDist_apply]
  field_simp [hRpos.ne']

/-- Exact directional derivative of `kirchhoffIntegrand` along $\mathbf{x} + s\hat{\mathbf{n}}$
at $s = 0$, deriving the normal-derivative kernel (Eq. (2), `Manuscript.tex:205-237`) from the
pressure kernel (Eq. (1), `Manuscript.tex:164-184`). -/
theorem hasDerivAt_kirchhoffIntegrand_line {c : ℝ} (hc : c ≠ 0)
    {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ} {n₁ n x y : E3} (hxy : x ≠ y) {t : ℝ}
    (hp : HasDerivAt (p y) (dpdt y (retardedTime c x y t)) (retardedTime c x y t))
    (hdp : HasDerivAt (dpdt y) (d2pdt2 y (retardedTime c x y t)) (retardedTime c x y t))
    (hdpn : HasDerivAt (dpdn y) (d2pdtdn y (retardedTime c x y t)) (retardedTime c x y t)) :
    HasDerivAt (fun s : ℝ ↦ kirchhoffIntegrand c p dpdt dpdn n₁ (x + s • n) y t)
      (kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn n₁ n x y t) 0 := by
  set R : ℝ := dispDist x y
  set rhat : E3 := unitDir x y
  set τ : ℝ := retardedTime c x y t
  have hRpos : 0 < R := dispDist_pos_of_ne hxy
  have hRne : R ≠ 0 := hRpos.ne'
  have hR : HasDerivAt (fun s : ℝ ↦ dispDist (x + s • n) y) (inner ℝ rhat n) 0 :=
    hasDerivAt_dispDist_line hxy
  have hτ : HasDerivAt (fun s : ℝ ↦ retardedTime c (x + s • n) y t)
      (-(inner ℝ rhat n / c)) 0 := by
    simpa [retardedTime_apply, dispDist_apply] using (hR.div_const c).const_sub t
  have hτ0 : retardedTime c (x + (0 : ℝ) • n) y t = τ := by simp [τ]
  have hp0 : HasDerivAt (p y) (dpdt y (retardedTime c (x + (0 : ℝ) • n) y t))
      (retardedTime c (x + (0 : ℝ) • n) y t) := by
    rw [hτ0]; exact hp
  have hdp0 : HasDerivAt (dpdt y) (d2pdt2 y (retardedTime c (x + (0 : ℝ) • n) y t))
      (retardedTime c (x + (0 : ℝ) • n) y t) := by
    rw [hτ0]; exact hdp
  have hdpn0 : HasDerivAt (dpdn y) (d2pdtdn y (retardedTime c (x + (0 : ℝ) • n) y t))
      (retardedTime c (x + (0 : ℝ) • n) y t) := by
    rw [hτ0]; exact hdpn
  have hp_s : HasDerivAt (fun s : ℝ ↦ p y (retardedTime c (x + s • n) y t))
      (dpdt y τ * (-(inner ℝ rhat n / c))) 0 := by
    have h := hp0.comp (0 : ℝ) hτ
    rw [hτ0] at h
    exact h
  have hdp_s : HasDerivAt (fun s : ℝ ↦ dpdt y (retardedTime c (x + s • n) y t))
      (d2pdt2 y τ * (-(inner ℝ rhat n / c))) 0 := by
    have h := hdp0.comp (0 : ℝ) hτ
    rw [hτ0] at h
    exact h
  have hdpn_s : HasDerivAt (fun s : ℝ ↦ dpdn y (retardedTime c (x + s • n) y t))
      (d2pdtdn y τ * (-(inner ℝ rhat n / c))) 0 := by
    have h := hdpn0.comp (0 : ℝ) hτ
    rw [hτ0] at h
    exact h
  have hRc : HasDerivAt (fun s : ℝ ↦ dispDist (x + s • n) y * c) (inner ℝ rhat n * c) 0 :=
    hR.mul_const c
  have hR2 : HasDerivAt (fun s : ℝ ↦ dispDist (x + s • n) y ^ 2) (2 * R * inner ℝ rhat n) 0 := by
    convert HasDerivAt.pow hR 2 using 1
    simp [R]
  have hR0 : dispDist (x + (0 : ℝ) • n) y = R := by simp [R]
  have ht1 := hdp_s.div hRc (by rw [hR0]; exact mul_ne_zero hRne hc)
  have ht2 := hp_s.div hR2 (by rw [hR0]; exact pow_ne_zero 2 hRne)
  have ht3 := hdpn_s.div hR (by rw [hR0]; exact hRne)
  have hdot := hasDerivAt_inner_unitDir_line (n₁ := n₁) (n := n) hxy
  have hcomb := (hdot.mul (ht1.add ht2)).sub ht3
  refine hcomb.congr_deriv ?_
  simp only [Pi.add_apply, Pi.div_apply, zero_smul, add_zero]
  change ((inner ℝ n n₁ - inner ℝ rhat n₁ * inner ℝ rhat n) / R) *
      (dpdt y τ / (R * c) + p y τ / R ^ 2) +
    inner ℝ rhat n₁ *
      ((d2pdt2 y τ * -(inner ℝ rhat n / c) * (R * c) - dpdt y τ * (inner ℝ rhat n * c)) /
          (R * c) ^ 2 +
        (dpdt y τ * -(inner ℝ rhat n / c) * R ^ 2 - p y τ * (2 * R * inner ℝ rhat n)) /
          (R ^ 2) ^ 2) -
    (d2pdtdn y τ * -(inner ℝ rhat n / c) * R - dpdn y τ * inner ℝ rhat n) / R ^ 2 =
    kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn n₁ n x y t
  rw [kirchhoffNormalIntegrand_def]
  change _ = (dpdt y τ / (R ^ 2 * c) + p y τ / R ^ 3) * inner ℝ n n₁ -
    (d2pdt2 y τ / (R * c ^ 2) + 3 * dpdt y τ / (R ^ 2 * c) + 3 * p y τ / R ^ 3) *
      (inner ℝ rhat n₁ * inner ℝ rhat n) +
    (dpdn y τ / R ^ 2 + d2pdtdn y τ / (R * c)) * inner ℝ rhat n
  field_simp [hRne, hc]
  ring

/-! ### Interior normal sign reversal and static exterior test field -/

/-- Replacing the outward normal $\hat{\mathbf{n}}_1$ by $-\hat{\mathbf{n}}_1$ (and reversing the
normal derivative sign $\partial p_1/\partial n_1 \mapsto -\partial p_1/\partial n_1$) negates
`kirchhoffIntegrand`. -/
theorem kirchhoffIntegrand_neg_normal (c : ℝ) (p dpdt dpdn : E3 → ℝ → ℝ) (n₁ x y : E3) (t : ℝ) :
    kirchhoffIntegrand c p dpdt (fun z s ↦ -dpdn z s) (-n₁) x y t =
      -kirchhoffIntegrand c p dpdt dpdn n₁ x y t := by
  simp only [kirchhoffIntegrand_def, inner_neg_right]
  ring

/-- Interior-problem sign relation: reversing the normal orientation negates
`kirchhoffSphereIntegral`. -/
theorem kirchhoffSphereIntegral_interior_neg (a c : ℝ) (p dpdt dpdn : E3 → ℝ → ℝ)
    (x : E3) (t : ℝ) :
    (a ^ 2 / (4 * Real.pi)) *
      ∫ u : S2, kirchhoffIntegrand c p dpdt (fun z s ↦ -dpdn z s) (-(u : E3)) x (a • (u : E3)) t
        ∂(volume : Measure E3).toSphere =
      -kirchhoffSphereIntegral a c p dpdt dpdn x t := by
  simp_rw [kirchhoffIntegrand_neg_normal, integral_neg, kirchhoffSphereIntegral_def]
  ring

/-- For a static unit pressure field $p \equiv 1$, $\dot{p} \equiv 0$,
$\partial p/\partial n_1 \equiv 0$, the Kirchhoff--Helmholtz integrand reduces to the geometric
solid-angle kernel $(\hat{\mathbf{r}}\cdot\hat{\mathbf{n}}_1)/R^2$. -/
theorem kirchhoffIntegrand_static_unit (c : ℝ) (n₁ x y : E3) (t : ℝ) :
    kirchhoffIntegrand c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) n₁ x y t =
      inner ℝ (unitDir x y) n₁ / dispDist x y ^ 2 := by
  simp [kirchhoffIntegrand_def, div_eq_mul_inv]

/-! ### Integral-level directional derivative under the spherical surface integral -/

private lemma sphere_point_ne_line {a : ℝ} (ha : 0 < a) {x n : E3} (hx : ‖x‖ ≠ a) {s : ℝ}
    (hs : |s| ≤ |‖x‖ - a| / (2 * (‖n‖ + 1))) (u : S2) :
    x + s • n ≠ a • (u : E3) := by
  have hu : ‖(u : E3)‖ = 1 := by simp
  have h_au : ‖a • (u : E3)‖ = a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hu, mul_one]
  have h1 := abs_norm_sub_norm_le x (a • (u : E3))
  rw [h_au] at h1
  have htri : ‖x - a • (u : E3)‖ ≤ ‖(x + s • n) - a • (u : E3)‖ + ‖s • n‖ := by
    have heq : x - a • (u : E3) = ((x + s • n) - a • (u : E3)) - s • n := by abel
    rw [heq]
    exact norm_sub_le _ _
  have hpos : 0 < |‖x‖ - a| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hden : 0 < 2 * (‖n‖ + 1) := by linarith [norm_nonneg n]
  have hsn : ‖s • n‖ < |‖x‖ - a| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul : |s| * ‖n‖ ≤ |‖x‖ - a| / (2 * (‖n‖ + 1)) * ‖n‖ :=
      mul_le_mul_of_nonneg_right hs (norm_nonneg n)
    have hlt : |‖x‖ - a| / (2 * (‖n‖ + 1)) * ‖n‖ < |‖x‖ - a| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [norm_nonneg n]
    exact lt_of_le_of_lt hmul hlt
  exact sub_ne_zero.mp (norm_pos_iff.mp (by linarith))

private lemma hasDerivAt_kirchhoffIntegrand_line_at {c : ℝ} (hc : c ≠ 0)
    {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ} {n₁ n x y : E3} {s₀ : ℝ}
    (hxy : x + s₀ • n ≠ y) {t : ℝ}
    (hp : HasDerivAt (p y) (dpdt y (retardedTime c (x + s₀ • n) y t))
      (retardedTime c (x + s₀ • n) y t))
    (hdp : HasDerivAt (dpdt y) (d2pdt2 y (retardedTime c (x + s₀ • n) y t))
      (retardedTime c (x + s₀ • n) y t))
    (hdpn : HasDerivAt (dpdn y) (d2pdtdn y (retardedTime c (x + s₀ • n) y t))
      (retardedTime c (x + s₀ • n) y t)) :
    HasDerivAt (fun s : ℝ ↦ kirchhoffIntegrand c p dpdt dpdn n₁ (x + s • n) y t)
      (kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn n₁ n (x + s₀ • n) y t) s₀ := by
  have hbase : HasDerivAt
      (fun s : ℝ ↦ kirchhoffIntegrand c p dpdt dpdn n₁ ((x + s₀ • n) + s • n) y t)
      (kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn n₁ n (x + s₀ • n) y t) (s₀ - s₀) := by
    rw [sub_self]
    exact hasDerivAt_kirchhoffIntegrand_line (n₁ := n₁) (n := n) hc hxy hp hdp hdpn
  have hshift : HasDerivAt (fun s : ℝ ↦ s - s₀) 1 s₀ := (hasDerivAt_id' s₀).sub_const s₀
  have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - s₀) s₀ hbase hshift
  have heq : (fun s : ℝ ↦
      kirchhoffIntegrand c p dpdt dpdn n₁ ((x + s₀ • n) + (s - s₀) • n) y t) =
      fun s : ℝ ↦ kirchhoffIntegrand c p dpdt dpdn n₁ (x + s • n) y t := by
    ext s
    rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [show (fun s : ℝ ↦ kirchhoffIntegrand c p dpdt dpdn n₁ ((x + s₀ • n) + s • n) y t) ∘
      (fun s : ℝ ↦ s - s₀) =
      fun s : ℝ ↦ kirchhoffIntegrand c p dpdt dpdn n₁ (x + s • n) y t from heq] at hcomp
  simpa only [mul_one] using hcomp

private lemma continuous_kirchhoffIntegrand_on_sphere {a c : ℝ} (hc : c ≠ 0)
    {p dpdt dpdn : E3 → ℝ → ℝ} {x : E3} (hne : ∀ u : S2, x ≠ a • (u : E3)) {t : ℝ}
    (hcont_p : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    (hcont_dp : Continuous (fun q : S2 × ℝ ↦ dpdt (a • (q.1 : E3)) q.2))
    (hcont_dpn : Continuous (fun q : S2 × ℝ ↦ dpdn (a • (q.1 : E3)) q.2)) :
    Continuous (fun u : S2 ↦ kirchhoffIntegrand c p dpdt dpdn (u : E3) x (a • (u : E3)) t) := by
  have hsub : Continuous (fun u : S2 ↦ x - a • (u : E3)) :=
    continuous_const.sub (continuous_subtype_val.const_smul a)
  have hR : Continuous (fun u : S2 ↦ dispDist x (a • (u : E3))) := hsub.norm
  have hRne : ∀ u : S2, dispDist x (a • (u : E3)) ≠ 0 :=
    fun u ↦ (dispDist_pos_of_ne (hne u)).ne'
  have hrhat : Continuous (fun u : S2 ↦ unitDir x (a • (u : E3))) := (hR.inv₀ hRne).smul hsub
  have hτ : Continuous (fun u : S2 ↦ retardedTime c x (a • (u : E3)) t) :=
    continuous_const.sub (hR.div_const c)
  have hpair : Continuous (fun u : S2 ↦ (u, retardedTime c x (a • (u : E3)) t)) :=
    continuous_id'.prodMk hτ
  have hdot := hrhat.inner (𝕜 := ℝ) continuous_subtype_val
  have ht1 := (hcont_dp.comp hpair).div (hR.mul continuous_const)
    (fun u ↦ mul_ne_zero (hRne u) hc)
  have ht2 := (hcont_p.comp hpair).div (hR.pow 2) (fun u ↦ pow_ne_zero 2 (hRne u))
  have ht3 := (hcont_dpn.comp hpair).div hR hRne
  exact (hdot.mul (ht1.add ht2)).sub ht3

private lemma continuousOn_kirchhoffNormalIntegrand_prod {a c : ℝ} (hc : c ≠ 0)
    {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ} {n x : E3} {t : ℝ} {K : Set (ℝ × S2)}
    (hne : ∀ q ∈ K, x + q.1 • n ≠ a • (q.2 : E3))
    (hcont_p : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    (hcont_dp : Continuous (fun q : S2 × ℝ ↦ dpdt (a • (q.1 : E3)) q.2))
    (hcont_d2p : Continuous (fun q : S2 × ℝ ↦ d2pdt2 (a • (q.1 : E3)) q.2))
    (hcont_dpn : Continuous (fun q : S2 × ℝ ↦ dpdn (a • (q.1 : E3)) q.2))
    (hcont_d2pn : Continuous (fun q : S2 × ℝ ↦ d2pdtdn (a • (q.1 : E3)) q.2)) :
    ContinuousOn
      (fun q : ℝ × S2 ↦
        kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn
          (q.2 : E3) n (x + q.1 • n) (a • (q.2 : E3)) t) K := by
  have hu : Continuous (fun q : ℝ × S2 ↦ (q.2 : E3)) :=
    continuous_subtype_val.comp continuous_snd
  have hsub : Continuous (fun q : ℝ × S2 ↦ (x + q.1 • n) - a • (q.2 : E3)) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).sub (hu.const_smul a)
  have hR : Continuous (fun q : ℝ × S2 ↦ dispDist (x + q.1 • n) (a • (q.2 : E3))) := hsub.norm
  have hRne : ∀ q ∈ K, dispDist (x + q.1 • n) (a • (q.2 : E3)) ≠ 0 :=
    fun q hq ↦ (dispDist_pos_of_ne (hne q hq)).ne'
  have hrhat : ContinuousOn (fun q : ℝ × S2 ↦ unitDir (x + q.1 • n) (a • (q.2 : E3))) K :=
    (hR.continuousOn.inv₀ hRne).smul hsub.continuousOn
  have hτ : Continuous (fun q : ℝ × S2 ↦ retardedTime c (x + q.1 • n) (a • (q.2 : E3)) t) :=
    continuous_const.sub (hR.div_const c)
  have hpair := continuous_snd.prodMk hτ
  have hp := (hcont_p.comp hpair).continuousOn (s := K)
  have hdp := (hcont_dp.comp hpair).continuousOn (s := K)
  have hd2p := (hcont_d2p.comp hpair).continuousOn (s := K)
  have hdpn := (hcont_dpn.comp hpair).continuousOn (s := K)
  have hd2pn := (hcont_d2pn.comp hpair).continuousOn (s := K)
  have hR_on := hR.continuousOn (s := K)
  have hnn₁ := ((continuous_const (y := n)).inner (𝕜 := ℝ) hu).continuousOn (s := K)
  have hrn₁ := hrhat.inner (𝕜 := ℝ) hu.continuousOn
  have hrn := hrhat.inner (𝕜 := ℝ) (continuousOn_const (c := n))
  have ha1 := (hdp.div ((hR_on.pow 2).mul (continuousOn_const (c := c)))
    (fun q hq ↦ mul_ne_zero (pow_ne_zero 2 (hRne q hq)) hc)).add
    (hp.div (hR_on.pow 3) (fun q hq ↦ pow_ne_zero 3 (hRne q hq)))
  have hb1 := hd2p.div (hR_on.mul (continuousOn_const (c := c ^ 2)))
    (fun q hq ↦ mul_ne_zero (hRne q hq) (pow_ne_zero 2 hc))
  have hb2 := ((continuousOn_const (c := (3 : ℝ))).mul hdp).div
    ((hR_on.pow 2).mul (continuousOn_const (c := c)))
    (fun q hq ↦ mul_ne_zero (pow_ne_zero 2 (hRne q hq)) hc)
  have hb3 := ((continuousOn_const (c := (3 : ℝ))).mul hp).div (hR_on.pow 3)
    (fun q hq ↦ pow_ne_zero 3 (hRne q hq))
  have hc1 := (hdpn.div (hR_on.pow 2) (fun q hq ↦ pow_ne_zero 2 (hRne q hq))).add
    (hd2pn.div (hR_on.mul (continuousOn_const (c := c)))
      (fun q hq ↦ mul_ne_zero (hRne q hq) hc))
  exact ((ha1.mul hnn₁).sub (((hb1.add hb2).add hb3).mul (hrn₁.mul hrn))).add (hc1.mul hrn)

/-- Integral-level directional derivative of `kirchhoffSphereIntegral` along
$\mathbf{x} + s\hat{\mathbf{n}}$ at $s = 0$: for any field point $\mathbf{x}$ off the sphere
of radius $a > 0$ and continuously twice-differentiable surface data, differentiating under the
spherical surface integral yields `kirchhoffNormalSphereIntegral`
(Eq. (2), `Manuscript.tex:205-237`). -/
theorem hasDerivAt_kirchhoffSphereIntegral_line {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ} {n x : E3} (hx : ‖x‖ ≠ a) {t : ℝ}
    (hp : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (p (a • (u : E3))) (dpdt (a • (u : E3)) τ) τ)
    (hdp : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (dpdt (a • (u : E3))) (d2pdt2 (a • (u : E3)) τ) τ)
    (hdpn : ∀ u : S2, ∀ τ : ℝ, HasDerivAt (dpdn (a • (u : E3))) (d2pdtdn (a • (u : E3)) τ) τ)
    (hcont_p : Continuous (fun q : S2 × ℝ ↦ p (a • (q.1 : E3)) q.2))
    (hcont_dp : Continuous (fun q : S2 × ℝ ↦ dpdt (a • (q.1 : E3)) q.2))
    (hcont_d2p : Continuous (fun q : S2 × ℝ ↦ d2pdt2 (a • (q.1 : E3)) q.2))
    (hcont_dpn : Continuous (fun q : S2 × ℝ ↦ dpdn (a • (q.1 : E3)) q.2))
    (hcont_d2pn : Continuous (fun q : S2 × ℝ ↦ d2pdtdn (a • (q.1 : E3)) q.2)) :
    HasDerivAt (fun s : ℝ ↦ kirchhoffSphereIntegral a c p dpdt dpdn (x + s • n) t)
      (kirchhoffNormalSphereIntegral a c p dpdt d2pdt2 dpdn d2pdtdn n x t) 0 := by
  let μ : Measure S2 := (volume : Measure E3).toSphere
  let ε : ℝ := |‖x‖ - a| / (2 * (‖n‖ + 1))
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) (by linarith [norm_nonneg n])
  let K : Set (ℝ × S2) := Metric.closedBall (0 : ℝ) (ε / 2) ×ˢ Set.univ
  have hne_K : ∀ q ∈ K, x + q.1 • n ≠ a • (q.2 : E3) := by
    rintro ⟨s, u⟩ ⟨hs, -⟩
    have hs_abs : |s| ≤ ε / 2 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
    exact sphere_point_ne_line ha hx (hs_abs.trans (by linarith)) u
  let F : ℝ → S2 → ℝ := fun s u ↦
    kirchhoffIntegrand c p dpdt dpdn (u : E3) (x + s • n) (a • (u : E3)) t
  let F' : ℝ → S2 → ℝ := fun s u ↦
    kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn (u : E3) n (x + s • n) (a • (u : E3)) t
  have hF_cont : ∀ s ∈ Metric.closedBall (0 : ℝ) (ε / 2), Continuous (F s) := fun s hs ↦
    continuous_kirchhoffIntegrand_on_sphere hc (fun u ↦ hne_K (s, u) ⟨hs, Set.mem_univ u⟩)
      hcont_p hcont_dp hcont_dpn
  have hF'_cont_K : ContinuousOn (fun q : ℝ × S2 ↦ F' q.1 q.2) K :=
    continuousOn_kirchhoffNormalIntegrand_prod hc hne_K hcont_p hcont_dp hcont_d2p hcont_dpn
      hcont_d2pn
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (0 : ℝ) (ε / 2)).prod isCompact_univ).exists_bound_of_continuousOn
      hF'_cont_K
  have hs_nhds : Metric.ball (0 : ℝ) (ε / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (half_pos hε)
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) μ := by
    filter_upwards [hs_nhds] with s hs
    exact (hF_cont s (Metric.ball_subset_closedBall hs)).aestronglyMeasurable
  have h0_mem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (ε / 2) :=
    Metric.mem_closedBall_self (half_pos hε).le
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    ((hF_cont 0 h0_mem).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF'_cont_K.comp_continuous (continuous_const.prodMk continuous_id)
      (fun u ↦ ⟨h0_mem, Set.mem_univ u⟩)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u s hs ↦
      hM (s, u) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ u⟩)
    (integrable_const M)
    (Filter.Eventually.of_forall fun u s hs ↦
      hasDerivAt_kirchhoffIntegrand_line_at hc
        (hne_K (s, u) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ u⟩)
        (hp u _) (hdp u _) (hdpn u _))).2
  simpa only [kirchhoffSphereIntegral_def, kirchhoffNormalSphereIntegral_def, F, F', μ,
    zero_smul, add_zero] using hmain.const_mul (a ^ 2 / (4 * Real.pi))

/-- Concrete non-vacuity witness instantiating `hasDerivAt_kirchhoffSphereIntegral_line` for
radius $a = 1$, sound speed $c = 1$, exterior point $\mathbf{x} = (2, 0, 0)$, direction
$\hat{\mathbf{n}} = (1, 0, 0)$, and linear pressure field $p(\mathbf{y}, \tau) = \tau$. -/
theorem hasDerivAt_kirchhoffSphereIntegral_line_witness (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        kirchhoffSphereIntegral 1 1 (fun _ τ ↦ τ) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
          (EuclideanSpace.single 0 2 + s • EuclideanSpace.single 0 1) t)
      (kirchhoffNormalSphereIntegral 1 1 (fun _ τ ↦ τ) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 2) t)
      0 := by
  have hx : ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ ≠ (1 : ℝ) := by simp
  exact hasDerivAt_kirchhoffSphereIntegral_line (by norm_num) (by norm_num) hx
    (fun _ τ ↦ hasDerivAt_id τ) (fun _ τ ↦ hasDerivAt_const τ 1) (fun _ τ ↦ hasDerivAt_const τ 0)
    continuous_snd continuous_const continuous_const continuous_const continuous_const

end Papers.arxiv_2506_04809
