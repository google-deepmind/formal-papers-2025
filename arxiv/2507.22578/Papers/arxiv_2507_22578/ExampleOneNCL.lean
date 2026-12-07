module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg I. Morozov, "Nonlocal conservation
   laws for the two-dimensional Euler equation in vorticity form", arXiv:2507.22578v1,
   https://arxiv.org/abs/2507.22578, DOI: https://doi.org/10.1016/j.geomphys.2025.105722.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22578.CanonicalConservation

/-!
# Explicit Nonlocal Conservation Law for the Scaling-Translation Symmetry Generator

This module formalizes the first explicit nonlocal conservation law (`\omega_2`) constructed for
the complex-rotated two-dimensional Euler vorticity equation from the contact symmetry generator
`q = u - x u_x` and the nonlocal cosymmetry `p_0 = s - \lambda t x y - (\mu + 2 \varepsilon) t u`
by eliminating `s_y` and `s_t` via the differential covering equations where
`\mathcal{D}(u_x) \neq 0`:

* The symmetry generator `ex1Generator` (`q = u - x u_x`) and its mixed-derivative and
  linearization identities `dxy_ex1Generator` and `linMainOp_ex1Generator`.
* The explicit jet-space coefficient functions `ex1L1`..`ex1L8` and reduced horizontal flux
  components `ex1K1`, `ex1K2`, together with the exact off-shell reduction identities
  `ex1K1_eq_canonicalK1_sub` and `ex1K2_eq_canonicalK2_sub`.
* The repaired nonlocal conservation 2-form `ex1NCL`, the horizontal remainder 2-form
  `ex1RemainderEta`, the off-shell Green's formula `ex1NCL_extDeriv`, and on-shell vanishing of
  the remainder and exterior derivative (`ex1RemainderEta_eq_zero_of_isCoveringSolutionOn`,
  `ex1NCL_extDeriv_eq_zero_of_isCoveringSolutionOn`).
* The verbatim printed 2-form `printedEx1NCL` and a smooth polynomial covering solution
  (`ex1CounterexampleU`, `ex1CounterexampleS`, `printedEx1NCL_not_closed_on_covering`) witnessing
  that omitting the `- \lambda t x y - (\mu + 2 \varepsilon) t u` shift on `dx \wedge dy` breaks
  on-shell closure.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.ex1Generator`,
  `Papers.arxiv_2507_22578.EulerVorticity.dxy_ex1Generator`,
  `Papers.arxiv_2507_22578.EulerVorticity.linMainOp_ex1Generator`
* `Papers.arxiv_2507_22578.EulerVorticity.ex1L1`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1L2`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1L3`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1L4`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1L5`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1L6`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1L7`, `Papers.arxiv_2507_22578.EulerVorticity.ex1L8`
* `Papers.arxiv_2507_22578.EulerVorticity.ex1K1`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1K2`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1NCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedEx1NCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1RemainderEta`
* `Papers.arxiv_2507_22578.EulerVorticity.ex1K1_eq_canonicalK1_sub`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1K2_eq_canonicalK2_sub`
* `Papers.arxiv_2507_22578.EulerVorticity.ex1NCL_extDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1RemainderEta_eq_zero_of_isCoveringSolutionOn`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1NCL_extDeriv_eq_zero_of_isCoveringSolutionOn`
* `Papers.arxiv_2507_22578.EulerVorticity.ex1CounterexampleU`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex1CounterexampleS`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedEx1NCL_not_closed_on_covering`

## Source correspondence

* Example 1, symmetry generator and coefficients `L_1, \dots, L_8`: `ex1Generator`,
  `ex1L1`..`ex1L8`, `ex1K1`, `ex1K2`, `ex1NCL`, `printedEx1NCL`.
* Example 1, Green's formula for `d_h \omega_2`: `ex1RemainderEta`, `ex1K1_eq_canonicalK1_sub`,
  `ex1K2_eq_canonicalK2_sub`, `ex1NCL_extDeriv`,
  `ex1RemainderEta_eq_zero_of_isCoveringSolutionOn`,
  `ex1NCL_extDeriv_eq_zero_of_isCoveringSolutionOn`.

## Formalization Notes

* In `arXiv:2507.22578v1`, Example 1 (line 334), the `dx \wedge dy` component of `\omega_2` is
  printed as `-x \mathcal{D}(u_x) s`, whereas substituting `q = u - x u_x` and
  `p_0 = s - \lambda t x y - (\mu + 2 \varepsilon) t u` into `\mathcal{D}(q) p_0 dx \wedge dy`
  gives `-x \mathcal{D}(u_x) p_0` (which is independent of `s_y` and `s_t` and therefore unchanged
  under elimination of `s_y, s_t` via the covering equations). On the smooth covering solution
  `u(t, x, y) = (x + y)^3`, `s(t, x, y) = \tfrac{1}{2} t (x + y)^2 + \tfrac{1}{6} y` for
  `(\lambda, \mu, \varepsilon) = (1, 0, 0)` (with `\mathcal{D}(u_x) = 6`), `printedEx1NCL` has
  exterior derivative `(-6) dt \wedge dx \wedge dy \neq 0` at `(0, 1, 1)`
  (`printedEx1NCL_not_closed_on_covering`), while `ex1NCL` restores `-x \mathcal{D}(u_x) p_0` on
  `dx \wedge dy` and satisfies both the stated Green's formula and on-shell closure.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

/-! ### Internal Calculus Helpers -/

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl
private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl
private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiffAt_coord {n : ℕ∞ω} (i : Fin 3) (z : Spacetime) :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt

private lemma contDiff_coord {n : ℕ∞ω} (i : Fin 3) : ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma differentiableAt_coord (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma diffAt_pderiv {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime} (i : Fin 3)
    (hf : ContDiffAt ℝ n f z) (hn : 2 ≤ n) : DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 1)
    (by simpa [one_add_one_eq_two] using hn)).differentiableAt one_ne_zero

private lemma diffAt_dxy {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ n f z) (hn : 3 ≤ n) : DifferentiableAt ℝ (dxy f) z :=
  (contDiffAt_dxy hf (m := 1)
    (by simpa [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hn)).differentiableAt one_ne_zero

private lemma dxy_congr_of_eventuallyEq {f g : Spacetime → ℝ} {z : Spacetime}
    (h : f =ᶠ[𝓝 z] g) : dxy f z = dxy g z := by
  have hy : dy f =ᶠ[𝓝 z] dy g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using pderiv_congr_of_eventuallyEq hw
  rw [dxy_def, dxy_def]; exact pderiv_congr_of_eventuallyEq hy

private lemma extDeriv_congr_of_eventuallyEq {n : ℕ}
    {ω₁ ω₂ : Spacetime → Spacetime [⋀^Fin n]→L[ℝ] ℝ} {z : Spacetime}
    (h : ω₁ =ᶠ[𝓝 z] ω₂) : extDeriv ω₁ z = extDeriv ω₂ z := by
  simpa only [extDerivWithin_univ] using h.extDerivWithin_eq_nhds (s := univ)

/-! ### 1. Symmetry Generator and Coefficient Functions `L₁..L₈` -/

/-- The contact symmetry generator `q = u - x u_x` used in the first explicit nonlocal
conservation law. -/
def ex1Generator (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  u z - z 1 * dx u z

theorem ex1Generator_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1Generator u z = u z - z 1 * dx u z := rfl

private lemma dt_ex1Generator {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 2 u z) :
    dt (ex1Generator u) z = dt u z - z 1 * dx (dt u) z := by
  have hu0 := hu.differentiableAt (by norm_num); have hux := diffAt_pderiv 1 hu le_rfl
  rw [show ex1Generator u = _ from funext (ex1Generator_def u), dt_eq_pderiv,
    pderiv_sub hu0 ((differentiableAt_coord 1 z).fun_mul hux),
    pderiv_mul (differentiableAt_coord 1 z) hux, pderiv_coord, pderiv_comm hu 0 1]
  norm_num

private lemma dx_ex1Generator {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 2 u z) :
    dx (ex1Generator u) z = -z 1 * dx (dx u) z := by
  have hu0 := hu.differentiableAt (by norm_num); have hux := diffAt_pderiv 1 hu le_rfl
  rw [show ex1Generator u = _ from funext (ex1Generator_def u), dx_eq_pderiv,
    pderiv_sub hu0 ((differentiableAt_coord 1 z).fun_mul hux),
    pderiv_mul (differentiableAt_coord 1 z) hux, pderiv_coord]
  norm_num

private lemma dy_ex1Generator {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 2 u z) :
    dy (ex1Generator u) z = dy u z - z 1 * dxy u z := by
  have hu0 := hu.differentiableAt (by norm_num); have hux := diffAt_pderiv 1 hu le_rfl
  rw [show ex1Generator u = _ from funext (ex1Generator_def u), dy_eq_pderiv,
    pderiv_sub hu0 ((differentiableAt_coord 1 z).fun_mul hux),
    pderiv_mul (differentiableAt_coord 1 z) hux, pderiv_coord]
  simp only [← dx_eq_pderiv, ← dy_eq_pderiv]
  rw [(dxy_eq_dy_dx hu).symm]; norm_num

/-- Mixed spatial derivative of `ex1Generator`: `\mathcal{D}(u - x u_x) = -x \mathcal{D}(u)_x`. -/
theorem dxy_ex1Generator {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 3 u z) :
    dxy (ex1Generator u) z = -z 1 * dx (dxy u) z := by
  have hy_ev : dy (ex1Generator u) =ᶠ[𝓝 z] fun w ↦ dy u w - w 1 * dxy u w := by
    filter_upwards [hu.eventually (by simp)] with w huw
    exact dy_ex1Generator (huw.of_le (by norm_num))
  have huy := diffAt_pderiv 2 hu (by norm_num); have hdu := diffAt_dxy hu le_rfl
  rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_sub huy ((differentiableAt_coord 1 z).fun_mul hdu),
    pderiv_mul (differentiableAt_coord 1 z) hdu, pderiv_coord]
  norm_num; simp only [dx_eq_pderiv, dxy_def]; ring

/-- Universal linearization identity for `ex1Generator`: `\ell_F(u - x u_x) = -x D_x(F[u])`. -/
theorem linMainOp_ex1Generator {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linMainOp u (ex1Generator u) z = -z 1 * dx (mainEqOp u) z := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hdu2 : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hdt_ev : dt (ex1Generator u) =ᶠ[𝓝 z] ex1Generator (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w huw
    rw [dt_ex1Generator (huw.of_le (by norm_num)), ex1Generator_def]
  have hdxy_dtq : dxy (dt (ex1Generator u)) z = -z 1 * dx (dxy (dt u)) z := by
    rw [dxy_congr_of_eventuallyEq hdt_ev]; exact dxy_ex1Generator (contDiffAt_pderiv hu
      (by norm_num))
  have hdxyq_ev : dxy (ex1Generator u) =ᶠ[𝓝 z] fun w ↦ -w 1 * dx (dxy u) w := by
    filter_upwards [hu.eventually (by simp)] with w huw
    exact dxy_ex1Generator (huw.of_le (by norm_num))
  have hz1 := differentiableAt_coord 1 z; have hd_dux := diffAt_pderiv 1 hdu2 le_rfl
  have hdx_dxyq : dx (dxy (ex1Generator u)) z = -dx (dxy u) z - z 1 * dx (dx (dxy u)) z := by
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hdxyq_ev,
      pderiv_mul hz1.fun_neg hd_dux, pderiv_neg, pderiv_coord]
    norm_num; simp only [dx_eq_pderiv]; ring
  have hdy_dxyq : dy (dxy (ex1Generator u)) z = -z 1 * dxy (dxy u) z := by
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxyq_ev,
      pderiv_mul hz1.fun_neg hd_dux, pderiv_neg, pderiv_coord]
    simp only [← dy_eq_pderiv, ← dx_eq_pderiv]
    rw [(dxy_eq_dy_dx hdu2).symm]; norm_num
  have hdx_main : dx (mainEqOp u) z =
      dx (dxy (dt u)) z - (dx (dx u) z * dy (dxy u) z - dxy u z * dx (dxy u) z +
        dx u z * dxy (dxy u) z - dy u z * dx (dx (dxy u)) z) := by
    have hd_dut := diffAt_dxy (contDiffAt_pderiv hu (i := 0) (m := 3) (by norm_num)) le_rfl
    have hd_judu := (contDiffAt_jacobi hu2 hdu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [show mainEqOp u = _ from funext (mainEqOp_def u), dx_eq_pderiv,
      pderiv_sub hd_dut hd_judu, pderiv_jacobi hu2 hdu2 1]
    simp only [← dx_eq_pderiv, jacobi_def, (dxy_eq_dy_dx hu2).symm, (dxy_eq_dy_dx hdu2).symm]; ring
  rw [linMainOp_def, hdxy_dtq, jacobi_def, dx_ex1Generator hu2, dy_ex1Generator hu2,
    jacobi_def, hdx_dxyq, hdy_dxyq, hdx_main]; ring

/-- Coefficient `L₁ = u_y (u - x u_x) \mathcal{D}(u_y) \mathcal{D}(u_x)^{-1}` in `\omega_2`. -/
def ex1L1 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dy u z * (u z - z 1 * dx u z) * dxy (dy u) z / dxy (dx u) z

theorem ex1L1_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L1 u z = dy u z * (u z - z 1 * dx u z) * dxy (dy u) z / dxy (dx u) z := rfl

/-- Coefficient `L₂` of `s_x` in the `dy \wedge dt` component of `\omega_2`. -/
def ex1L2 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dy u z * (z 1 * dx u z - u z) * dxy (dy u) z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 -
    dy u z * (z 1 * dx u z - u z) * dxy (dxy u) z / dxy (dx u) z +
    (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) * dxy (dy u) z / dxy (dx u) z -
    (z 1 * dx u z - u z) * dy (dy u) z - dy u z * (z 1 * dxy u z - dy u z)

theorem ex1L2_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L2 u z =
      dy u z * (z 1 * dx u z - u z) * dxy (dy u) z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 -
        dy u z * (z 1 * dx u z - u z) * dxy (dxy u) z / dxy (dx u) z +
        (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) * dxy (dy u) z / dxy (dx u) z -
        (z 1 * dx u z - u z) * dy (dy u) z - dy u z * (z 1 * dxy u z - dy u z) := rfl

/-- Coefficient `L₃` of `s` in the `dy \wedge dt` component of `\omega_2`. -/
def ex1L3 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (3 / 2 : ℝ) * z 1 * jacobi u (dxy u) z - u z * dxy (dy u) z - (1 / 2 : ℝ) * dy (dt u) z

theorem ex1L3_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L3 u z = (3 / 2 : ℝ) * z 1 * jacobi u (dxy u) z - u z * dxy (dy u) z -
      (1 / 2 : ℝ) * dy (dt u) z := rfl

/-- Sub-coefficient `L_{4,1}` multiplying `\lambda` in `L₄`. -/
def ex1L41 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dy u z * (z 1 * dx u z - u z) * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 +
    (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) / dxy (dx u) z -
    (3 / 2 : ℝ) * z 0 * (z 1) ^ 2 * z 2 * jacobi u (dxy u) z +
    z 0 * z 1 * z 2 * u z * dxy (dy u) z + (z 1) ^ 2 * (z 0 * dx u z - z 2) * dxy u z +
    z 0 * z 2 * (z 1 * dx u z - u z) * dy (dy u) z - dy u z * (z 0 * u z - z 1 * z 2) -
    (1 / 2 : ℝ) * z 0 * z 1 * (z 1 * dx (dt u) z - z 2 * dy (dt u) z - dt u z)

theorem ex1L41_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L41 u z =
      dy u z * (z 1 * dx u z - u z) * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 +
        (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) / dxy (dx u) z -
        (3 / 2 : ℝ) * z 0 * (z 1) ^ 2 * z 2 * jacobi u (dxy u) z +
        z 0 * z 1 * z 2 * u z * dxy (dy u) z + (z 1) ^ 2 * (z 0 * dx u z - z 2) * dxy u z +
        z 0 * z 2 * (z 1 * dx u z - u z) * dy (dy u) z - dy u z * (z 0 * u z - z 1 * z 2) -
        (1 / 2 : ℝ) * z 0 * z 1 * (z 1 * dx (dt u) z - z 2 * dy (dt u) z - dt u z) := rfl

/-- Sub-coefficient `L_{4,2}` multiplying `\mu` in `L₄`. -/
def ex1L42 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dy u z * (z 1 * dx u z - u z) * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 +
    (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) * dxy u z / dxy (dx u) z -
    (3 / 2 : ℝ) * z 0 * z 1 * u z * jacobi u (dxy u) z + z 0 * (u z) ^ 2 * dxy (dy u) z -
    (z 1 * u z + z 0 * (z 1 * dt u z + dy u z * (u z - 2 * z 1 * dx u z))) * dxy u z -
    (1 / 2 : ℝ) * (z 0 * z 1 * dy u z * dx (dt u) z - z 0 * u z * dy (dt u) z -
      dy u z * (z 0 * (3 * dt u z - 2 * dx u z * dy u z) - 2 * (z 1 * dx u z - 2 * u z))) +
    z 0 * dx u z * (z 1 * dx u z - u z) * dy (dy u) z

theorem ex1L42_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L42 u z =
      dy u z * (z 1 * dx u z - u z) * dxy u z * dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 +
        (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) * dxy u z / dxy (dx u) z -
        (3 / 2 : ℝ) * z 0 * z 1 * u z * jacobi u (dxy u) z + z 0 * (u z) ^ 2 * dxy (dy u) z -
        (z 1 * u z + z 0 * (z 1 * dt u z + dy u z * (u z - 2 * z 1 * dx u z))) * dxy u z -
        (1 / 2 : ℝ) * (z 0 * z 1 * dy u z * dx (dt u) z - z 0 * u z * dy (dt u) z -
          dy u z * (z 0 * (3 * dt u z - 2 * dx u z * dy u z) - 2 * (z 1 * dx u z - 2 * u z))) +
        z 0 * dx u z * (z 1 * dx u z - u z) * dy (dy u) z := rfl

/-- Sub-coefficient `L_{4,3}` multiplying `\varepsilon` in `L₄`. -/
def ex1L43 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dy u z * (z 1 * dx u z - u z) * (2 * dxy u z - z 2 * dxy (dy u) z) *
      dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 +
    z 2 * dy u z * (z 1 * dx u z - u z) * dxy (dxy u) z / dxy (dx u) z -
    (1 / 2 : ℝ) * z 2 * (z 1 * dx (dt u) z - dt u z) * dxy (dy u) z / dxy (dx u) z +
    (z 1 * dx (dt u) z - dt u z) * dxy u z / dxy (dx u) z -
    3 * z 0 * z 1 * u z * jacobi u (dxy u) z + 2 * z 0 * (u z) ^ 2 * dxy (dy u) z +
    (z 1 * (z 1 * dx u z + z 2 * dy u z - 4 * u z) -
      2 * z 0 * (z 1 * dt u z + dy u z * (u z - 2 * z 1 * dx u z))) * dxy u z -
    (1 / 2 : ℝ) * z 1 * (z 1 + 2 * z 0 * dy u z) * dx (dt u) z + z 0 * u z * dy (dt u) z +
    2 * z 0 * dx u z * (z 1 * dx u z - u z) * dy (dy u) z +
    (1 / 2 : ℝ) * (z 1 + 6 * z 0 * dy u z) * dt u z -
    dy u z * (2 * dx u z * (z 1 + z 0 * dy u z) + z 2 * dy u z - 5 * u z)

theorem ex1L43_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L43 u z =
      dy u z * (z 1 * dx u z - u z) * (2 * dxy u z - z 2 * dxy (dy u) z) *
          dxy (dx (dx u)) z / (dxy (dx u) z) ^ 2 +
        z 2 * dy u z * (z 1 * dx u z - u z) * dxy (dxy u) z / dxy (dx u) z -
        (1 / 2 : ℝ) * z 2 * (z 1 * dx (dt u) z - dt u z) * dxy (dy u) z / dxy (dx u) z +
        (z 1 * dx (dt u) z - dt u z) * dxy u z / dxy (dx u) z -
        3 * z 0 * z 1 * u z * jacobi u (dxy u) z + 2 * z 0 * (u z) ^ 2 * dxy (dy u) z +
        (z 1 * (z 1 * dx u z + z 2 * dy u z - 4 * u z) -
          2 * z 0 * (z 1 * dt u z + dy u z * (u z - 2 * z 1 * dx u z))) * dxy u z -
        (1 / 2 : ℝ) * z 1 * (z 1 + 2 * z 0 * dy u z) * dx (dt u) z + z 0 * u z * dy (dt u) z +
        2 * z 0 * dx u z * (z 1 * dx u z - u z) * dy (dy u) z +
        (1 / 2 : ℝ) * (z 1 + 6 * z 0 * dy u z) * dt u z -
        dy u z * (2 * dx u z * (z 1 + z 0 * dy u z) + z 2 * dy u z - 5 * u z) := rfl

/-- Constant-in-`s` term `L₄ = \lambda L_{4,1} + \mu L_{4,2} + \varepsilon L_{4,3}` in `K₁`. -/
def ex1L4 (lam mu eps : ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  lam * ex1L41 u z + mu * ex1L42 u z + eps * ex1L43 u z

theorem ex1L4_def (lam mu eps : ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L4 lam mu eps u z = lam * ex1L41 u z + mu * ex1L42 u z + eps * ex1L43 u z := rfl

/-- Coefficient `L₅ = u_y (x u_x - u)` of `s_{xx}` in `K₂`. -/
def ex1L5 (u : Spacetime → ℝ) (z : Spacetime) : ℝ := dy u z * (z 1 * dx u z - u z)

theorem ex1L5_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L5 u z = dy u z * (z 1 * dx u z - u z) := rfl

/-- Coefficient `L₆` of `s_x` in `K₂`. -/
def ex1L6 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (z 1 * dx u z - u z) * dxy u z - (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) +
    z 1 * dy u z * dx (dx u) z

theorem ex1L6_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L6 u z = (z 1 * dx u z - u z) * dxy u z -
      (1 / 2 : ℝ) * (z 1 * dx (dt u) z - dt u z) + z 1 * dy u z * dx (dx u) z := rfl

/-- Coefficient `L₇` of `s` in `K₂`. -/
def ex1L7 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  u z * dxy (dx u) z - (1 / 2 : ℝ) * z 1 * dx (dx (dt u)) z

theorem ex1L7_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L7 u z = u z * dxy (dx u) z - (1 / 2 : ℝ) * z 1 * dx (dx (dt u)) z := rfl

/-- Sub-coefficient `L_{8,1}` multiplying `\lambda` in `L₈`. -/
def ex1L81 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (1 / 2 : ℝ) * z 0 * ((z 1) ^ 2 * z 2 * dx (dx (dt u)) z + z 1 * z 2 * dx (dt u) z -
    z 2 * dt u z - 2 * z 1 * (dx u z) ^ 2) + dx u z * (z 0 * u z + z 1 * z 2) -
    z 0 * z 1 * z 2 * u z * dxy (dx u) z -
    z 0 * z 1 * (z 1 * dx u z + z 2 * dy u z - u z) * dx (dx u) z - z 2 * u z

theorem ex1L81_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L81 u z =
      (1 / 2 : ℝ) * z 0 * ((z 1) ^ 2 * z 2 * dx (dx (dt u)) z + z 1 * z 2 * dx (dt u) z -
        z 2 * dt u z - 2 * z 1 * (dx u z) ^ 2) + dx u z * (z 0 * u z + z 1 * z 2) -
        z 0 * z 1 * z 2 * u z * dxy (dx u) z -
        z 0 * z 1 * (z 1 * dx u z + z 2 * dy u z - u z) * dx (dx u) z - z 2 * u z := rfl

/-- Sub-coefficient `L_{8,2}` multiplying `\mu` in `L₈`. -/
def ex1L82 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (1 / 2 : ℝ) * z 0 * (z 1 * u z * dx (dx (dt u)) z +
    (3 * z 1 * dx u z - 2 * u z) * dx (dt u) z - dt u z * dx u z) +
    z 0 * (dx u z * (u z - z 1 * dx u z) * dxy u z - (u z) ^ 2 * dxy (dx u) z) +
    z 0 * dy u z * (u z - 2 * z 1 * dx u z) * dx (dx u) z + dx u z * (z 1 * dx u z - u z)

theorem ex1L82_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L82 u z =
      (1 / 2 : ℝ) * z 0 * (z 1 * u z * dx (dx (dt u)) z +
        (3 * z 1 * dx u z - 2 * u z) * dx (dt u) z - dt u z * dx u z) +
        z 0 * (dx u z * (u z - z 1 * dx u z) * dxy u z - (u z) ^ 2 * dxy (dx u) z) +
        z 0 * dy u z * (u z - 2 * z 1 * dx u z) * dx (dx u) z +
        dx u z * (z 1 * dx u z - u z) := rfl

/-- Sub-coefficient `L_{8,3}` multiplying `\varepsilon` in `L₈`. -/
def ex1L83 (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  z 0 * (z 1 * u z * dx (dx (dt u)) z + (3 * z 1 * dx u z - 2 * u z) * dx (dt u) z -
    dt u z * dx u z) - 2 * z 0 * (u z) ^ 2 * dxy (dx u) z + 3 * dx u z * (z 1 * dx u z - u z) +
    (u z - z 1 * dx u z) * (z 2 + 2 * z 0 * dx u z) * dxy u z +
    (z 1 * (u z - z 1 * dx u z) + 2 * z 0 * dy u z * (u z - 2 * z 1 * dx u z)) * dx (dx u) z

theorem ex1L83_def (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L83 u z =
      z 0 * (z 1 * u z * dx (dx (dt u)) z + (3 * z 1 * dx u z - 2 * u z) * dx (dt u) z -
        dt u z * dx u z) - 2 * z 0 * (u z) ^ 2 * dxy (dx u) z + 3 * dx u z * (z 1 * dx u z - u z) +
        (u z - z 1 * dx u z) * (z 2 + 2 * z 0 * dx u z) * dxy u z +
        (z 1 * (u z - z 1 * dx u z) + 2 * z 0 * dy u z * (u z - 2 * z 1 * dx u z)) *
          dx (dx u) z := rfl

/-- Constant-in-`s` term `L₈ = \lambda L_{8,1} + \mu L_{8,2} + \varepsilon L_{8,3}` in `K₂`. -/
def ex1L8 (lam mu eps : ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  lam * ex1L81 u z + mu * ex1L82 u z + eps * ex1L83 u z

theorem ex1L8_def (lam mu eps : ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex1L8 lam mu eps u z = lam * ex1L81 u z + mu * ex1L82 u z + eps * ex1L83 u z := rfl

/-- Reduced `dy \wedge dt` component `L₁ s_{xx} + L₂ s_x + L₃ s + L₄` of `\omega_2`. -/
def ex1K1 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ex1L1 u z * dx (dx s) z + ex1L2 u z * dx s z + ex1L3 u z * s z + ex1L4 lam mu eps u z

theorem ex1K1_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex1K1 lam mu eps u s z =
      ex1L1 u z * dx (dx s) z + ex1L2 u z * dx s z + ex1L3 u z * s z + ex1L4 lam mu eps u z := rfl

/-- Reduced `dt \wedge dx` component `L₅ s_{xx} + L₆ s_x + L₇ s + L₈` of `\omega_2`. -/
def ex1K2 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ex1L5 u z * dx (dx s) z + ex1L6 u z * dx s z + ex1L7 u z * s z + ex1L8 lam mu eps u z

theorem ex1K2_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex1K2 lam mu eps u s z =
      ex1L5 u z * dx (dx s) z + ex1L6 u z * dx s z + ex1L7 u z * s z + ex1L8 lam mu eps u z := rfl

/-! ### 2. Repaired and Printed Nonlocal Conservation 2-Forms -/

/-- Repaired nonlocal conservation 2-form `\omega_2` with `dx \wedge dy` component
`-x \mathcal{D}(u)_x p_0`. -/
def ex1NCL (lam mu eps : ℝ) (u s : Spacetime → ℝ) : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun z ↦ -z 1 * dx (dxy u) z * nonlocalCosym lam mu eps u s z)
    (ex1K1 lam mu eps u s) (ex1K2 lam mu eps u s)

theorem ex1NCL_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    ex1NCL lam mu eps u s = twoForm (fun z ↦ -z 1 * dx (dxy u) z * nonlocalCosym lam mu eps u s z)
      (ex1K1 lam mu eps u s) (ex1K2 lam mu eps u s) := rfl

@[simp] theorem ex1NCL_apply_e12 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex1NCL lam mu eps u s z ![basisVec 1, basisVec 2] =
      -z 1 * dx (dxy u) z * nonlocalCosym lam mu eps u s z := by simp [ex1NCL_def]

@[simp] theorem ex1NCL_apply_e02 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex1NCL lam mu eps u s z ![basisVec 0, basisVec 2] = -ex1K1 lam mu eps u s z := by
  simp [ex1NCL_def]

@[simp] theorem ex1NCL_apply_e01 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    ex1NCL lam mu eps u s z ![basisVec 0, basisVec 1] = ex1K2 lam mu eps u s z := by
  simp [ex1NCL_def]

/-- Verbatim printed 2-form for `\omega_2` placing `-x \mathcal{D}(u)_x s` on `dx \wedge dy` in
place of `-x \mathcal{D}(u)_x p_0`. -/
def printedEx1NCL (lam mu eps : ℝ) (u s : Spacetime → ℝ) : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun z ↦ -z 1 * dx (dxy u) z * s z) (ex1K1 lam mu eps u s) (ex1K2 lam mu eps u s)

theorem printedEx1NCL_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    printedEx1NCL lam mu eps u s =
      twoForm (fun z ↦ -z 1 * dx (dxy u) z * s z) (ex1K1 lam mu eps u s) (ex1K2 lam mu eps u s) :=
  rfl

@[simp] theorem printedEx1NCL_apply_e12 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    printedEx1NCL lam mu eps u s z ![basisVec 1, basisVec 2] = -z 1 * dx (dxy u) z * s z := by
  simp [printedEx1NCL_def]

@[simp] theorem printedEx1NCL_apply_e02 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    printedEx1NCL lam mu eps u s z ![basisVec 0, basisVec 2] = -ex1K1 lam mu eps u s z := by
  simp [printedEx1NCL_def]

@[simp] theorem printedEx1NCL_apply_e01 (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    printedEx1NCL lam mu eps u s z ![basisVec 0, basisVec 1] = ex1K2 lam mu eps u s z := by
  simp [printedEx1NCL_def]

/-! ### 3. Off-Shell Reduction to `canonicalCL` and Green's Formula -/

private lemma pderiv_nonlocalCosym_aux {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (i : Fin 3) (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    pderiv i (nonlocalCosym lam mu eps u s) z =
      pderiv i s z -
        lam * (((if (0 : Fin 3) = i then 1 else 0) * z 1 +
          z 0 * (if (1 : Fin 3) = i then 1 else 0)) * z 2 +
          z 0 * z 1 * (if (2 : Fin 3) = i then 1 else 0)) -
        (mu + 2 * eps) * ((if (0 : Fin 3) = i then 1 else 0) * u z + z 0 * pderiv i u z) := by
  have hz0 := differentiableAt_coord 0 z; have hz1 := differentiableAt_coord 1 z
  have hz2 := differentiableAt_coord 2 z
  have hlam := (((differentiableAt_const lam).fun_mul hz0).fun_mul hz1).fun_mul hz2
  have hc := ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0).fun_mul hu
  have heq1 : (fun w : Spacetime ↦ lam * w 0 * w 1 * w 2) =
      fun w : Spacetime ↦ lam * (w 0 * w 1 * w 2) := by ext w; ring
  have heq2 : (fun w : Spacetime ↦ (mu + 2 * eps) * w 0 * u w) =
      fun w : Spacetime ↦ (mu + 2 * eps) * (w 0 * u w) := by ext w; ring
  rw [show nonlocalCosym lam mu eps u s = _ from funext (nonlocalCosym_def lam mu eps u s),
    pderiv_sub (hs.fun_sub hlam) hc, pderiv_sub hs hlam,
    heq1, pderiv_const_mul lam ((hz0.fun_mul hz1).fun_mul hz2),
    pderiv_mul (hz0.fun_mul hz1) hz2, pderiv_mul hz0 hz1,
    heq2, pderiv_const_mul (mu + 2 * eps) (hz0.fun_mul hu),
    pderiv_mul hz0 hu, pderiv_coord, pderiv_coord, pderiv_coord]

private lemma dt_p0_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dt (nonlocalCosym lam mu eps u s) z =
      dt s z - lam * z 1 * z 2 - (mu + 2 * eps) * u z - (mu + 2 * eps) * z 0 * dt u z := by
  rw [dt_eq_pderiv, pderiv_nonlocalCosym_aux 0 hu hs, ← dt_eq_pderiv, ← dt_eq_pderiv]
  norm_num; ring

private lemma dx_p0_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dx (nonlocalCosym lam mu eps u s) z =
      dx s z - lam * z 0 * z 2 - (mu + 2 * eps) * z 0 * dx u z := by
  rw [dx_eq_pderiv, pderiv_nonlocalCosym_aux 1 hu hs, ← dx_eq_pderiv, ← dx_eq_pderiv]
  norm_num; ring

private lemma dy_p0_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dy (nonlocalCosym lam mu eps u s) z =
      dy s z - lam * z 0 * z 1 - (mu + 2 * eps) * z 0 * dy u z := by
  rw [dy_eq_pderiv, pderiv_nonlocalCosym_aux 2 hu hs, ← dy_eq_pderiv, ← dy_eq_pderiv]
  norm_num; ring

private lemma dx_dt_p0_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 2 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (dt (nonlocalCosym lam mu eps u s)) z =
      dx (dt s) z - lam * z 2 - (mu + 2 * eps) * dx u z - (mu + 2 * eps) * z 0 * dx (dt u) z := by
  have hev : dt (nonlocalCosym lam mu eps u s) =ᶠ[𝓝 z]
      fun w ↦ dt s w - lam * w 1 * w 2 - (mu + 2 * eps) * u w - (mu + 2 * eps) * w 0 * dt u w := by
    filter_upwards [hu.eventually (by simp), hs.eventually (by simp)] with w huw hsw
    exact dt_p0_eq (huw.differentiableAt (by norm_num)) (hsw.differentiableAt (by norm_num))
  have hst := diffAt_pderiv 0 hs le_rfl; have hu0 := hu.differentiableAt (by norm_num)
  have hut := diffAt_pderiv 0 hu le_rfl; have hz0 := differentiableAt_coord 0 z
  have hz1 := differentiableAt_coord 1 z; have hz2 := differentiableAt_coord 2 z
  have hlam := ((differentiableAt_const lam).fun_mul hz1).fun_mul hz2
  have hc1 := (differentiableAt_const (mu + 2 * eps)).fun_mul hu0
  have hc2 := ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0).fun_mul hut
  rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hev,
    pderiv_sub ((hst.fun_sub hlam).fun_sub hc1) hc2,
    pderiv_sub (hst.fun_sub hlam) hc1, pderiv_sub hst hlam,
    pderiv_mul ((differentiableAt_const lam).fun_mul hz1) hz2,
    pderiv_const_mul lam hz1, pderiv_const_mul (mu + 2 * eps) hu0,
    pderiv_mul ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0) hut,
    pderiv_const_mul (mu + 2 * eps) hz0, pderiv_coord, pderiv_coord, pderiv_coord]
  norm_num

private lemma dxy_p0_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 2 u z) (hs : ContDiffAt ℝ 2 s z) :
    dxy (nonlocalCosym lam mu eps u s) z =
      dxy s z - lam * z 0 - (mu + 2 * eps) * z 0 * dxy u z := by
  have hy_ev : dy (nonlocalCosym lam mu eps u s) =ᶠ[𝓝 z]
      fun w ↦ dy s w - lam * w 0 * w 1 - (mu + 2 * eps) * w 0 * dy u w := by
    filter_upwards [hu.eventually (by simp), hs.eventually (by simp)] with w huw hsw
    exact dy_p0_eq (huw.differentiableAt (by norm_num)) (hsw.differentiableAt (by norm_num))
  have hsy := diffAt_pderiv 2 hs le_rfl; have huy := diffAt_pderiv 2 hu le_rfl
  have hz0 := differentiableAt_coord 0 z; have hz1 := differentiableAt_coord 1 z
  have hlam := ((differentiableAt_const lam).fun_mul hz0).fun_mul hz1
  have hc := ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0).fun_mul huy
  rw [dxy_def, dx_eq_pderiv, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_sub (hsy.fun_sub hlam) hc, pderiv_sub hsy hlam,
    pderiv_mul ((differentiableAt_const lam).fun_mul hz0) hz1, pderiv_const_mul lam hz0,
    pderiv_mul ((differentiableAt_const (mu + 2 * eps)).fun_mul hz0) huy,
    pderiv_const_mul (mu + 2 * eps) hz0, pderiv_coord, pderiv_coord]
  norm_num; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]

private lemma dx_eulerScale_eq' {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
  have hfx := diffAt_pderiv 1 hf le_rfl; have hfy := diffAt_pderiv 2 hf le_rfl
  have hf1 := hf.differentiableAt (by norm_num)
  have hx := differentiableAt_coord 1 z; have hy := differentiableAt_coord 2 z
  rw [show eulerScale f = _ from funext (eulerScale_def f), dx_eq_pderiv,
    pderiv_sub ((hx.fun_mul hfx).fun_add (hy.fun_mul hfy)) ((differentiableAt_const 2).fun_mul hf1),
    pderiv_add (hx.fun_mul hfx) (hy.fun_mul hfy),
    pderiv_mul hx hfx, pderiv_mul hy hfy, pderiv_const_mul 2 hf1, pderiv_coord, pderiv_coord]
  norm_num; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring

private lemma dx_coveringOp₁_eq {eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 2 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (coveringOp₁ eps u s) z =
      dx (dt s) z -
        (dx (dx u) z * dy s z + dx u z * dxy s z - dxy u z * dx s z - dy u z * dx (dx s) z) -
        eps * (z 1 * dx (dx u) z + z 2 * dxy u z - dx u z) := by
  have hst := diffAt_pderiv 0 hs le_rfl
  have hjus := (contDiffAt_jacobi hu hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heu := (contDiffAt_eulerScale hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show coveringOp₁ eps u s = _ from funext (coveringOp₁_def eps u s), dx_eq_pderiv,
    pderiv_sub (hst.fun_sub hjus) ((differentiableAt_const eps).fun_mul heu),
    pderiv_sub hst hjus, pderiv_jacobi hu hs 1, pderiv_const_mul eps heu]
  simp only [← dx_eq_pderiv, jacobi_def, dx_eulerScale_eq' hu,
    (dxy_eq_dy_dx hu).symm, (dxy_eq_dy_dx hs).symm]; ring

private lemma dx_coveringOp₂_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (coveringOp₂ lam mu eps u s) z =
      (dx (dx (dxy u)) z * dy s z + dx (dxy u) z * dxy s z -
        dxy (dxy u) z * dx s z - dy (dxy u) z * dx (dx s) z) -
        (mu * dx (dxy u) z -
          eps * (z 1 * dx (dx (dxy u)) z + z 2 * dxy (dxy u) z - dx (dxy u) z)) := by
  have hdu2 : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have h1 := (contDiffAt_jacobi hdu2 hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 := hdu2.differentiableAt (by norm_num)
  have h3 := (contDiffAt_eulerScale hdu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hrhs := ((differentiableAt_const lam).fun_add
    ((differentiableAt_const mu).fun_mul h2)).fun_sub ((differentiableAt_const eps).fun_mul h3)
  rw [show coveringOp₂ lam mu eps u s = _ from funext (coveringOp₂_def lam mu eps u s),
    dx_eq_pderiv, pderiv_sub h1 hrhs, pderiv_jacobi hdu2 hs 1,
    pderiv_sub ((differentiableAt_const lam).fun_add ((differentiableAt_const mu).fun_mul h2))
      ((differentiableAt_const eps).fun_mul h3),
    pderiv_add (differentiableAt_const lam) ((differentiableAt_const mu).fun_mul h2),
    pderiv_const, pderiv_const_mul mu h2, pderiv_const_mul eps h3]
  simp only [← dx_eq_pderiv, jacobi_def, dx_eulerScale_eq' hdu2,
    (dxy_eq_dy_dx hdu2).symm, (dxy_eq_dy_dx hs).symm]; ring

private lemma dxy_dx_dx_eq {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    dxy (dx (dx u)) z = dx (dx (dxy u)) z := by
  rw [(dx_dxy_eq_dxy_dx (contDiffAt_pderiv hu (by norm_num))).symm]
  have hev : dxy (dx u) =ᶠ[𝓝 z] dx (dxy u) := by
    filter_upwards [hu.eventually (by simp)] with w huw
    exact (dx_dxy_eq_dxy_dx (huw.of_le (by norm_num))).symm
  rw [dx_eq_pderiv]
  exact pderiv_congr_of_eventuallyEq hev

private lemma pderiv_dt_q_mul_p_eq {u p : Spacetime → ℝ} {z : Spacetime} (i : Fin 3)
    (hu : ContDiffAt ℝ 3 u z) (hp : DifferentiableAt ℝ p z) :
    pderiv i (fun w ↦ dt (ex1Generator u) w * p w) z =
      pderiv i (ex1Generator (dt u)) z * p z + (dt u z - z 1 * dx (dt u) z) * pderiv i p z := by
  have hdtq_ev : dt (ex1Generator u) =ᶠ[𝓝 z] ex1Generator (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w huw
    rw [dt_ex1Generator (huw.of_le (by norm_num)), ex1Generator_def]
  have hev : (fun w ↦ dt (ex1Generator u) w * p w) =ᶠ[𝓝 z]
      fun w ↦ ex1Generator (dt u) w * p w := by
    filter_upwards [hdtq_ev] with w hw using congrArg (· * p w) hw
  have hut2 : ContDiffAt ℝ 2 (dt u) z := contDiffAt_pderiv hu (by norm_num)
  have hd_q : DifferentiableAt ℝ (ex1Generator (dt u)) z :=
    (hut2.of_le (by norm_num)).differentiableAt one_ne_zero |>.fun_sub
      ((differentiableAt_coord 1 z).fun_mul (diffAt_pderiv 1 hut2 le_rfl))
  rw [pderiv_congr_of_eventuallyEq hev, pderiv_mul hd_q hp, ex1Generator_def]

private lemma dx_dt_q_mul_p_eq {u p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hp : DifferentiableAt ℝ p z) :
    dx (fun w ↦ dt (ex1Generator u) w * p w) z =
      (-z 1 * dx (dx (dt u)) z) * p z + (dt u z - z 1 * dx (dt u) z) * dx p z := by
  rw [dx_eq_pderiv, pderiv_dt_q_mul_p_eq 1 hu hp, ← dx_eq_pderiv, ← dx_eq_pderiv,
    dx_ex1Generator (contDiffAt_pderiv hu (by norm_num))]

private lemma dy_dt_q_mul_p_eq {u p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hp : DifferentiableAt ℝ p z) :
    dy (fun w ↦ dt (ex1Generator u) w * p w) z =
      (dy (dt u) z - z 1 * dxy (dt u) z) * p z + (dt u z - z 1 * dx (dt u) z) * dy p z := by
  rw [dy_eq_pderiv, pderiv_dt_q_mul_p_eq 2 hu hp, ← dy_eq_pderiv, ← dy_eq_pderiv,
    dy_ex1Generator (contDiffAt_pderiv hu (by norm_num))]

/-- Exact off-shell reduction of the `dt \wedge dx` component `ex1K2` to `canonicalK₂`:
`ex1K2 = canonicalK₂ u q p_0 - q D_x(G_1)`. -/
theorem ex1K2_eq_canonicalK2_sub {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 3 s z) :
    ex1K2 lam mu eps u s z =
      canonicalK₂ u (ex1Generator u) (nonlocalCosym lam mu eps u s) z -
        ex1Generator u z * dx (coveringOp₁ eps u s) z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hu0 := hu2.differentiableAt (by norm_num); have hs0 := hs2.differentiableAt (by norm_num)
  have hp0 : DifferentiableAt ℝ (nonlocalCosym lam mu eps u s) z :=
    (contDiffAt_nonlocalCosym hu2 hs2).differentiableAt (by norm_num)
  rw [ex1K2_def, ex1L5_def, ex1L6_def, ex1L7_def, ex1L8_def, ex1L81_def, ex1L82_def, ex1L83_def,
    canonicalK₂_def, dx_dt_q_mul_p_eq hu3 hp0, dxy_ex1Generator hu3, dx_ex1Generator hu2,
    dxy_p0_eq hu2 hs2, dx_dt_p0_eq hu2 hs2, dx_p0_eq hu0 hs0, dy_p0_eq hu0 hs0,
    dx_coveringOp₁_eq hu2 hs2, ex1Generator_def, nonlocalCosym_def,
    (dx_dxy_eq_dxy_dx hu3).symm]; ring

/-- Exact off-shell reduction of the `dy \wedge dt` component `ex1K1` to `canonicalK₁` where
`dx (dxy u) z ≠ 0`. -/
theorem ex1K1_eq_canonicalK1_sub {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    ex1K1 lam mu eps u s z =
      canonicalK₁ u (ex1Generator u) (nonlocalCosym lam mu eps u s) z -
        (-dy (ex1Generator u) z * coveringOp₁ eps u s z +
          (1 / 2 : ℝ) * z 1 * nonlocalCosym lam mu eps u s z * mainEqOp u z +
          ex1Generator u z * dy u z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z -
          (ex1Generator u z * dy u z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
            (1 / 2 : ℝ) * dt (ex1Generator u) z / dx (dxy u) z) *
            coveringOp₂ lam mu eps u s z) := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hu0 := hu2.differentiableAt (by norm_num); have hs0 := hs2.differentiableAt (by norm_num)
  have hp0 : DifferentiableAt ℝ (nonlocalCosym lam mu eps u s) z :=
    (contDiffAt_nonlocalCosym hu2 hs2).differentiableAt (by norm_num)
  rw [ex1K1_def, ex1L1_def, ex1L2_def, ex1L3_def, ex1L4_def, ex1L41_def, ex1L42_def, ex1L43_def,
    canonicalK₁_def, dy_dt_q_mul_p_eq hu3 hp0, dxy_ex1Generator hu3, dy_ex1Generator hu2,
    dt_ex1Generator hu2, dxy_p0_eq hu2 hs2, dt_p0_eq hu0 hs0, dx_p0_eq hu0 hs0, dy_p0_eq hu0 hs0,
    dx_coveringOp₂_eq hu hs2, coveringOp₁_def, coveringOp₂_def, mainEqOp_def,
    ex1Generator_def, nonlocalCosym_def, eulerScale_def, eulerScale_def, jacobi_def, jacobi_def,
    jacobi_def, (dx_dxy_eq_dxy_dx hu3).symm, (dy_dxy_eq_dxy_dy hu3).symm, dxy_dx_dx_eq hu]
  set D := dx (dxy u) z; field_simp [hdux]; ring

/-- Horizontal remainder 2-form `\eta_2` in Green's formula for `d_h \omega_2`, supported purely
in the `dy \wedge dt` component and vanishing on solutions of the covering system. -/
def ex1RemainderEta (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0
    (fun z ↦
      -(3 / 2 : ℝ) * z 1 * nonlocalCosym lam mu eps u s z * mainEqOp u z -
        ex1Generator u z * dy u z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z +
        (ex1Generator u z * dy u z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
          (1 / 2 : ℝ) * dt (ex1Generator u) z / dx (dxy u) z) *
          coveringOp₂ lam mu eps u s z)
    0

theorem ex1RemainderEta_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    ex1RemainderEta lam mu eps u s =
      twoForm 0
        (fun z ↦
          -(3 / 2 : ℝ) * z 1 * nonlocalCosym lam mu eps u s z * mainEqOp u z -
            ex1Generator u z * dy u z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z +
            (ex1Generator u z * dy u z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
              (1 / 2 : ℝ) * dt (ex1Generator u) z / dx (dxy u) z) *
              coveringOp₂ lam mu eps u s z)
        0 := rfl

private lemma contDiffAt_ex1Generator {n m : ℕ∞ω} {u : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ n u z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (ex1Generator u) z :=
  (hu.of_le (le_trans le_self_add hmn)).sub ((contDiffAt_coord 1 z).mul (contDiffAt_pderiv hu hmn))

private lemma differentiableAt_ex1RemainderEta (lam mu eps : ℝ) {u s : Spacetime → ℝ}
    {z : Spacetime} (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z)
    (hdux : dx (dxy u) z ≠ 0) :
    DifferentiableAt ℝ (ex1RemainderEta lam mu eps u s) z := by
  have hq1 : ContDiffAt ℝ 1 (ex1Generator u) z := contDiffAt_ex1Generator hu (by norm_num)
  have hqt1 : ContDiffAt ℝ 1 (dt (ex1Generator u)) z :=
    contDiffAt_pderiv (contDiffAt_ex1Generator hu (m := 2) (by norm_num)) (by norm_num)
  have hp1 : ContDiffAt ℝ 1 (nonlocalCosym lam mu eps u s) z :=
    contDiffAt_nonlocalCosym (hu.of_le (by norm_num)) (hs.of_le (by norm_num))
  have hmain1 : ContDiffAt ℝ 1 (mainEqOp u) z :=
    ((contDiffAt_dxy (contDiffAt_pderiv hu (m := 3) (by norm_num)) (by norm_num))).sub
      (contDiffAt_jacobi (hu.of_le (by norm_num)) (contDiffAt_dxy hu (m := 2) (by norm_num))
        (by norm_num))
  have hdu3 : ContDiffAt ℝ 3 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hdux1 : ContDiffAt ℝ 1 (dx (dxy u)) z := contDiffAt_pderiv hdu3 (by norm_num)
  have hduxxx1 : ContDiffAt ℝ 1 (dx (dx (dxy u))) z :=
    contDiffAt_pderiv (contDiffAt_pderiv hdu3 (m := 2) (by norm_num)) (by norm_num)
  have hcov2_2 : ContDiffAt ℝ 2 (coveringOp₂ lam mu eps u s) z :=
    (contDiffAt_jacobi hdu3 hs (by norm_num)).sub
      ((contDiffAt_const.add (contDiffAt_const.mul (hdu3.of_le (by norm_num)))).sub
        (contDiffAt_const.mul (contDiffAt_eulerScale hdu3 (by norm_num))))
  have ht1 := (((contDiffAt_const (c := -(3 / 2 : ℝ))).mul (contDiffAt_coord 1 z)).mul hp1).mul
    hmain1
  have ht2 := ((hq1.mul (contDiffAt_pderiv hu (i := 2) (by norm_num))).div hdux1 hdux).mul
    (contDiffAt_pderiv hcov2_2 (i := 1) (by norm_num))
  have ht3 := ((((hq1.mul (contDiffAt_pderiv hu (i := 2) (by norm_num))).mul
    hduxxx1).div (hdux1.pow 2)
    (pow_ne_zero 2 hdux)).add
    (((contDiffAt_const (c := (1 / 2 : ℝ))).mul hqt1).div hdux1 hdux)).mul
    (hcov2_2.of_le (by norm_num))
  rw [ex1RemainderEta_def]
  exact differentiableAt_twoForm (differentiableAt_const 0)
    (((ht1.sub ht2).add ht3).differentiableAt one_ne_zero) (differentiableAt_const 0)

private def ex1AuxPhi (eps : ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun _ ↦ 0) (fun w ↦ -dy (ex1Generator u) w * coveringOp₁ eps u s w)
    (fun w ↦ ex1Generator u w * dx (coveringOp₁ eps u s) w)

private def ex1AuxPsi (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun _ ↦ 0) (fun w ↦ w 1 * nonlocalCosym lam mu eps u s w * mainEqOp u w) (fun _ ↦ 0)

private lemma ex1NCL_eventuallyEq_decomp (lam mu eps : ℝ) {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    ex1NCL lam mu eps u s =ᶠ[𝓝 z]
      fun w ↦ (canonicalCL u (ex1Generator u) (nonlocalCosym lam mu eps u s) w -
        ex1AuxPhi eps u s w + ex1AuxPsi lam mu eps u s w) +
        ex1RemainderEta lam mu eps u s w := by
  have hdux_cont : ContinuousAt (dx (dxy u)) z :=
    (contDiffAt_pderiv (contDiffAt_dxy hu (m := 3) (by norm_num)) (m := 2)
      (by norm_num)).continuousAt
  filter_upwards [hu.eventually (by simp), hs.eventually (by simp),
    hdux_cont.eventually_ne hdux] with w huw hsw hduxw
  have huw4 : ContDiffAt ℝ 4 u w := huw.of_le (by norm_num)
  have huw3 : ContDiffAt ℝ 3 u w := huw.of_le (by norm_num)
  rw [ex1NCL_def, canonicalCL_def, ex1RemainderEta_def, ex1AuxPhi, ex1AuxPsi]
  simp only [twoForm_def, Pi.zero_apply, zero_smul, zero_add, add_zero,
    ex1K1_eq_canonicalK1_sub huw4 hsw hduxw, ex1K2_eq_canonicalK2_sub huw4 hsw,
    dxy_ex1Generator huw3]
  module

private lemma differentiableAt_ex1_parts (lam mu eps : ℝ) {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z) :
    DifferentiableAt ℝ (canonicalCL u (ex1Generator u) (nonlocalCosym lam mu eps u s)) z ∧
      DifferentiableAt ℝ (ex1AuxPhi eps u s) z ∧
      DifferentiableAt ℝ (ex1AuxPsi lam mu eps u s) z := by
  have hu4 : ContDiffAt ℝ 4 u z := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hq3 : ContDiffAt ℝ 3 (ex1Generator u) z := contDiffAt_ex1Generator hu (by norm_num)
  have hp3 : ContDiffAt ℝ 3 (nonlocalCosym lam mu eps u s) z := contDiffAt_nonlocalCosym hu3 hs
  have hG1_2 : ContDiffAt ℝ 2 (coveringOp₁ eps u s) z :=
    ((contDiffAt_pderiv hs (by norm_num)).sub (contDiffAt_jacobi hu3 hs (by norm_num))).sub
      (contDiffAt_const.mul (contDiffAt_eulerScale hu3 (by norm_num)))
  have hmain1 : ContDiffAt ℝ 1 (mainEqOp u) z :=
    (contDiffAt_dxy (contDiffAt_pderiv hu4 (m := 3) (by norm_num)) (by norm_num)).sub
      (contDiffAt_jacobi (hu4.of_le (by norm_num)) (contDiffAt_dxy hu4 (m := 2)
        (by norm_num)) (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rw [canonicalCL_def]
    exact differentiableAt_twoForm
      ((diffAt_dxy hq3 le_rfl).fun_mul (hp3.differentiableAt (by norm_num)))
      ((contDiffAt_canonicalK₁ hu4 hq3 hp3).differentiableAt one_ne_zero)
      ((contDiffAt_canonicalK₂ hu4 hq3 hp3).differentiableAt one_ne_zero)
  · exact differentiableAt_twoForm (differentiableAt_const 0)
      ((diffAt_pderiv 2 hq3 (by norm_num)).fun_neg.fun_mul (hG1_2.differentiableAt (by norm_num)))
      ((hq3.differentiableAt (by norm_num)).fun_mul (diffAt_pderiv 1 hG1_2 le_rfl))
  · exact differentiableAt_twoForm (differentiableAt_const 0)
      (((differentiableAt_coord 1 z).fun_mul (hp3.differentiableAt (by norm_num))).fun_mul
        (hmain1.differentiableAt one_ne_zero))
      (differentiableAt_const 0)

private lemma differentiableAt_ex1NCL (lam mu eps : ℝ) {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    DifferentiableAt ℝ (ex1NCL lam mu eps u s) z := by
  obtain ⟨hd_can, hd_Phi, hd_Psi⟩ := differentiableAt_ex1_parts lam mu eps hu hs
  exact (((hd_can.fun_sub hd_Phi).fun_add hd_Psi).fun_add
    (differentiableAt_ex1RemainderEta lam mu eps hu hs hdux)).congr_of_eventuallyEq
      (ex1NCL_eventuallyEq_decomp lam mu eps hu hs hdux)

/-- Off-shell Green's formula for the exterior derivative of `ex1NCL` (`\omega_2`):
`d_h \omega_2 = ((x s_x + s - 2 t (\mu + 2 \varepsilon) u - 2 \lambda t x y) F -
x \mathcal{D}(u)_x G_1 + (u - x u_x) G_2) dt \wedge dx \wedge dy + d_h \eta_2`. -/
theorem ex1NCL_extDeriv {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    extDeriv (ex1NCL lam mu eps u s) z =
      ((z 1 * dx s z + s z - 2 * z 0 * (mu + 2 * eps) * u z -
          2 * lam * z 0 * z 1 * z 2) * mainEqOp u z -
        z 1 * dx (dxy u) z * coveringOp₁ eps u s z +
        (u z - z 1 * dx u z) * coveringOp₂ lam mu eps u s z) • dtdxdy +
        extDeriv (ex1RemainderEta lam mu eps u s) z := by
  obtain ⟨hd_can, hd_Phi, hd_Psi⟩ := differentiableAt_ex1_parts lam mu eps hu hs
  have hd_Eta := differentiableAt_ex1RemainderEta lam mu eps hu hs hdux
  rw [extDeriv_congr_of_eventuallyEq (ex1NCL_eventuallyEq_decomp lam mu eps hu hs hdux),
    extDeriv_fun_add ((hd_can.fun_sub hd_Phi).fun_add hd_Psi) hd_Eta]
  congr 1
  have hu4 : ContDiffAt ℝ 4 u z := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hq3 : ContDiffAt ℝ 3 (ex1Generator u) z := contDiffAt_ex1Generator hu (by norm_num)
  have hp3 : ContDiffAt ℝ 3 (nonlocalCosym lam mu eps u s) z := contDiffAt_nonlocalCosym hu3 hs
  have hG1_2 : ContDiffAt ℝ 2 (coveringOp₁ eps u s) z :=
    ((contDiffAt_pderiv hs (by norm_num)).sub (contDiffAt_jacobi hu3 hs (by norm_num))).sub
      (contDiffAt_const.mul (contDiffAt_eulerScale hu3 (by norm_num)))
  have hmain1 : ContDiffAt ℝ 1 (mainEqOp u) z :=
    (contDiffAt_dxy (contDiffAt_pderiv hu4 (m := 3) (by norm_num)) (by norm_num)).sub
      (contDiffAt_jacobi (hu4.of_le (by norm_num)) (contDiffAt_dxy hu4 (m := 2)
        (by norm_num)) (by norm_num))
  change extDeriv ((canonicalCL u (ex1Generator u) (nonlocalCosym lam mu eps u s) -
      ex1AuxPhi eps u s) + ex1AuxPsi lam mu eps u s) z = _
  rw [extDeriv_add (hd_can.sub hd_Phi) hd_Psi, TauCeti.extDeriv_sub hd_can hd_Phi,
    canonicalCL_nonlocalCosym_extDeriv hu4 hq3 hs]
  have hd_qy := diffAt_pderiv 2 hq3 (by norm_num); have hd_q0 := hq3.differentiableAt (by norm_num)
  have hd_G1 := hG1_2.differentiableAt (by norm_num); have hd_G1x := diffAt_pderiv 1 hG1_2 le_rfl
  have hPhi_d : extDeriv (ex1AuxPhi eps u s) z =
      (-dxy (ex1Generator u) z * coveringOp₁ eps u s z +
        ex1Generator u z * dxy (coveringOp₁ eps u s) z) • dtdxdy := by
    rw [ex1AuxPhi, extDeriv_twoForm (differentiableAt_const 0) (hd_qy.fun_neg.fun_mul hd_G1)
      (hd_q0.fun_mul hd_G1x)]
    congr 1
    rw [dt_eq_pderiv, pderiv_const, dx_eq_pderiv, pderiv_mul hd_qy.fun_neg hd_G1, pderiv_neg,
      dy_eq_pderiv, pderiv_mul hd_q0 hd_G1x]
    simp only [← dx_eq_pderiv, ← dy_eq_pderiv, ← dxy_def, (dxy_eq_dy_dx hG1_2).symm]; ring
  have hd_p0 := hp3.differentiableAt (by norm_num); have hd_F := hmain1.differentiableAt one_ne_zero
  have hd_Psi_K1 := ((differentiableAt_coord 1 z).fun_mul hd_p0).fun_mul hd_F
  have hPsi_d : extDeriv (ex1AuxPsi lam mu eps u s) z =
      ((nonlocalCosym lam mu eps u s z + z 1 * dx (nonlocalCosym lam mu eps u s) z) *
        mainEqOp u z + z 1 * nonlocalCosym lam mu eps u s z * dx (mainEqOp u) z) • dtdxdy := by
    rw [ex1AuxPsi, extDeriv_twoForm (differentiableAt_const 0) hd_Psi_K1 (differentiableAt_const 0)]
    congr 1
    rw [dt_eq_pderiv, pderiv_const, dy_eq_pderiv, pderiv_const, dx_eq_pderiv,
      pderiv_mul ((differentiableAt_coord 1 z).fun_mul hd_p0) hd_F,
      pderiv_mul (differentiableAt_coord 1 z) hd_p0, pderiv_coord]
    norm_num
  rw [hPhi_d, hPsi_d, ← sub_smul, ← add_smul]
  congr 1
  rw [linMainOp_ex1Generator hu4, dxy_ex1Generator hu3,
    dx_p0_eq (hu3.differentiableAt (by norm_num)) (hs.differentiableAt (by norm_num)),
    ex1Generator_def, nonlocalCosym_def]; ring

/-- The horizontal remainder 2-form `ex1RemainderEta` vanishes identically on any solution `(u, s)`
of the differential covering system on an open set `U`. -/
theorem ex1RemainderEta_eq_zero_of_isCoveringSolutionOn {U : Set Spacetime} {lam mu eps : ℝ}
    {u s : Spacetime → ℝ} (h : IsCoveringSolutionOn U lam mu eps u s) :
    ∀ z ∈ U, ex1RemainderEta lam mu eps u s z = 0 := by
  rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff] at h
  rcases h with ⟨⟨hU, _, hmain⟩, _, hcov⟩
  intro z hz
  have hdx_cov2 : dx (coveringOp₂ lam mu eps u s) z = 0 := by
    rw [dx_eq_pderiv, pderiv_congrOn_of_isOpen hU (fun w hw ↦ (hcov w hw).2) hz, pderiv_const]
  rw [ex1RemainderEta_def, twoForm_def, hmain z hz, (hcov z hz).2, hdx_cov2]; simp

/-- On-shell closure of the repaired nonlocal conservation 2-form `ex1NCL` (`\omega_2`) on any
covering solution `(u, s)` on `U` with `C⁵` regularity in `u` and `\mathcal{D}(u)_x \neq 0` on `U`.
-/
theorem ex1NCL_extDeriv_eq_zero_of_isCoveringSolutionOn {U : Set Spacetime} {lam mu eps : ℝ}
    {u s : Spacetime → ℝ} (h : IsCoveringSolutionOn U lam mu eps u s)
    (hu5 : ContDiffOn ℝ 5 u U) (hdux : ∀ z ∈ U, dx (dxy u) z ≠ 0) :
    ∀ z ∈ U, extDeriv (ex1NCL lam mu eps u s) z = 0 := by
  have heta0 := ex1RemainderEta_eq_zero_of_isCoveringSolutionOn h
  rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff] at h
  rcases h with ⟨⟨hU, _, hmain⟩, hs, hcov⟩
  intro z hz
  have hu5z : ContDiffAt ℝ 5 u z := hu5.contDiffAt (hU.mem_nhds hz)
  have hs3z : ContDiffAt ℝ 3 s z := (hs.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num)
  have heta_ev : ex1RemainderEta lam mu eps u s =ᶠ[𝓝 z]
      twoForm (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [heta0 w hw, twoForm_def]; simp
  have hd_eta0 : extDeriv (ex1RemainderEta lam mu eps u s) z = 0 := by
    rw [extDeriv_congr_of_eventuallyEq heta_ev, extDeriv_twoForm (differentiableAt_const 0)
      (differentiableAt_const 0) (differentiableAt_const 0)]
    rw [dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const, pderiv_const]; simp
  rw [ex1NCL_extDeriv hu5z hs3z (hdux z hz), hmain z hz, (hcov z hz).1, (hcov z hz).2, hd_eta0]
  simp

/-! ### 4. Counterexample to Closure of the Printed Form `printedEx1NCL` -/

/-- Smooth cubic vorticity potential `u(t, x, y) = (x + y)^3` solving the rotated Euler equation
with constant nonvanishing `\mathcal{D}(u)_x = 6`. -/
def ex1CounterexampleU (z : Spacetime) : ℝ := (z 1 + z 2) ^ 3

theorem ex1CounterexampleU_def (z : Spacetime) : ex1CounterexampleU z = (z 1 + z 2) ^ 3 := rfl

/-- Smooth covering pseudopotential `s(t, x, y) = \tfrac{1}{2} t (x + y)^2 + \tfrac{1}{6} y`
solving the covering system over `ex1CounterexampleU` for `(\lambda, \mu, \varepsilon) = (1, 0, 0)`.
-/
def ex1CounterexampleS (z : Spacetime) : ℝ :=
  z 0 * ((1 / 2 : ℝ) * (z 1 + z 2) ^ 2) + z 2 * (1 / 6 : ℝ)

theorem ex1CounterexampleS_def (z : Spacetime) :
    ex1CounterexampleS z = z 0 * ((1 / 2 : ℝ) * (z 1 + z 2) ^ 2) + z 2 * (1 / 6 : ℝ) := rfl

private lemma pderiv_sum_xy (i : Fin 3) (z : Spacetime) :
    pderiv i (fun w : Spacetime ↦ w 1 + w 2) z =
      (if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0) := by
  rw [pderiv_add (differentiableAt_coord 1 z) (differentiableAt_coord 2 z),
    pderiv_coord, pderiv_coord]

private lemma pderiv_sum_xy_sq (i : Fin 3) (z : Spacetime) :
    pderiv i (fun w : Spacetime ↦ (w 1 + w 2) ^ 2) z =
      2 * (z 1 + z 2) *
        ((if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0)) := by
  have hd := (differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)
  rw [show (fun w : Spacetime ↦ (w 1 + w 2) ^ 2) = fun w ↦ (w 1 + w 2) * (w 1 + w 2) by ext w; ring,
    pderiv_mul hd hd, pderiv_sum_xy]; ring

private lemma pderiv_ex1CounterexampleU (i : Fin 3) (z : Spacetime) :
    pderiv i ex1CounterexampleU z =
      3 * (z 1 + z 2) ^ 2 *
        ((if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0)) := by
  have hd1 := (differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)
  have hd2 : DifferentiableAt ℝ (fun w : Spacetime ↦ (w 1 + w 2) ^ 2) z := by
    simpa [pow_two] using hd1.fun_mul hd1
  rw [show ex1CounterexampleU = fun w ↦ (w 1 + w 2) * (w 1 + w 2) ^ 2 by
      ext w; rw [ex1CounterexampleU_def]; ring,
    pderiv_mul hd1 hd2, pderiv_sum_xy, pderiv_sum_xy_sq]; ring

private lemma dt_ex1CounterexampleU : dt ex1CounterexampleU = fun _ ↦ 0 := by
  ext z; rw [dt_eq_pderiv, pderiv_ex1CounterexampleU]; norm_num

private lemma dx_ex1CounterexampleU : dx ex1CounterexampleU = fun z ↦ 3 * (z 1 + z 2) ^ 2 := by
  ext z; rw [dx_eq_pderiv, pderiv_ex1CounterexampleU]; norm_num

private lemma dy_ex1CounterexampleU : dy ex1CounterexampleU = fun z ↦ 3 * (z 1 + z 2) ^ 2 := by
  ext z; rw [dy_eq_pderiv, pderiv_ex1CounterexampleU]; norm_num

private lemma dxy_ex1CounterexampleU : dxy ex1CounterexampleU = fun z ↦ 6 * (z 1 + z 2) := by
  ext z
  have hd1 := (differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)
  have hd2 : DifferentiableAt ℝ (fun w : Spacetime ↦ (w 1 + w 2) ^ 2) z := by
    simpa [pow_two] using hd1.fun_mul hd1
  rw [dxy_def, dy_ex1CounterexampleU, dx_eq_pderiv, pderiv_const_mul 3 hd2, pderiv_sum_xy_sq]
  norm_num; ring

/-- `ex1CounterexampleU` is globally `C⁵` on `Spacetime`. -/
theorem contDiff_ex1CounterexampleU : ContDiff ℝ 5 ex1CounterexampleU := by
  rw [show ex1CounterexampleU = fun z : Spacetime ↦ (z 1 + z 2) ^ 3 from
    funext ex1CounterexampleU_def]
  exact ((contDiff_coord 1).add (contDiff_coord 2)).pow 3

/-- The mixed third derivative `\mathcal{D}(u)_x` of `ex1CounterexampleU` is identically `6`. -/
theorem dx_dxy_ex1CounterexampleU (z : Spacetime) : dx (dxy ex1CounterexampleU) z = 6 := by
  rw [dxy_ex1CounterexampleU, dx_eq_pderiv,
    pderiv_const_mul 6 ((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)),
    pderiv_sum_xy]; norm_num

private lemma pderiv_ex1CounterexampleS (i : Fin 3) (z : Spacetime) :
    pderiv i ex1CounterexampleS z =
      (if (0 : Fin 3) = i then 1 else 0) * ((1 / 2 : ℝ) * (z 1 + z 2) ^ 2) +
        z 0 * ((z 1 + z 2) *
          ((if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0))) +
        (if (2 : Fin 3) = i then 1 else 0) * (1 / 6 : ℝ) := by
  have hd1 := (differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)
  have hd_sq : DifferentiableAt ℝ (fun v : Spacetime ↦ (v 1 + v 2) ^ 2) z := by
    simpa [pow_two] using hd1.fun_mul hd1
  rw [show ex1CounterexampleS = _ from funext ex1CounterexampleS_def,
    pderiv_add ((differentiableAt_coord 0 z).fun_mul
      ((differentiableAt_const (1 / 2 : ℝ)).fun_mul hd_sq))
      ((differentiableAt_coord 2 z).fun_mul (differentiableAt_const (1 / 6 : ℝ))),
    pderiv_mul (differentiableAt_coord 0 z) ((differentiableAt_const (1 / 2 : ℝ)).fun_mul hd_sq),
    pderiv_const_mul (1 / 2 : ℝ) hd_sq, pderiv_sum_xy_sq,
    pderiv_mul (differentiableAt_coord 2 z) (differentiableAt_const (1 / 6 : ℝ)),
    pderiv_coord, pderiv_coord, pderiv_const]; ring

/-- `(ex1CounterexampleU, ex1CounterexampleS)` is a global `C⁴` solution of the differential
covering system on `Set.univ` for `(\lambda, \mu, \varepsilon) = (1, 0, 0)`. -/
theorem isCoveringSolutionOn_ex1Counterexample :
    IsCoveringSolutionOn Set.univ 1 0 0 ex1CounterexampleU ex1CounterexampleS := by
  rw [isCoveringSolutionOn_iff, isMainEqSolutionOn_iff]
  have hu4 : ContDiffOn ℝ 4 ex1CounterexampleU Set.univ :=
    (contDiff_ex1CounterexampleU.of_le (by norm_num)).contDiffOn
  have hs4 : ContDiffOn ℝ 4 ex1CounterexampleS Set.univ := by
    rw [show ex1CounterexampleS = _ from funext ex1CounterexampleS_def]
    exact (((contDiff_coord 0).mul (contDiff_const.mul
      (((contDiff_coord 1).add (contDiff_coord 2)).pow 2))).add
      ((contDiff_coord 2).mul contDiff_const)).contDiffOn
  have hdy_du : ∀ z, dy (dxy ex1CounterexampleU) z = 6 := fun z ↦ by
    rw [dxy_ex1CounterexampleU, dy_eq_pderiv,
      pderiv_const_mul 6 ((differentiableAt_coord 1 z).fun_add (differentiableAt_coord 2 z)),
      pderiv_sum_xy]; norm_num
  have hmain : ∀ z ∈ (Set.univ : Set Spacetime), mainEqOp ex1CounterexampleU z = 0 := by
    intro z _
    have hdxy0 : dxy (dt ex1CounterexampleU) z = 0 := by
      rw [dt_ex1CounterexampleU, dxy_def,
        show dy (fun _ : Spacetime ↦ (0 : ℝ)) = fun _ ↦ 0 from
          funext fun _ ↦ by rw [dy_eq_pderiv, pderiv_const],
        dx_eq_pderiv, pderiv_const]
    rw [mainEqOp_def, hdxy0, jacobi_def, dx_ex1CounterexampleU, dy_ex1CounterexampleU,
      dx_dxy_ex1CounterexampleU, hdy_du]; ring
  refine ⟨⟨isOpen_univ, hu4, hmain⟩, hs4, fun z _ ↦ ?_⟩
  have hdt_s : dt ex1CounterexampleS z = (1 / 2 : ℝ) * (z 1 + z 2) ^ 2 := by
    rw [dt_eq_pderiv, pderiv_ex1CounterexampleS]; norm_num
  have hdx_s : dx ex1CounterexampleS z = z 0 * (z 1 + z 2) := by
    rw [dx_eq_pderiv, pderiv_ex1CounterexampleS]; norm_num
  have hdy_s : dy ex1CounterexampleS z = z 0 * (z 1 + z 2) + 1 / 6 := by
    rw [dy_eq_pderiv, pderiv_ex1CounterexampleS]; norm_num
  refine ⟨?_, ?_⟩
  · rw [coveringOp₁_def, jacobi_def, hdt_s, dx_ex1CounterexampleU, dy_ex1CounterexampleU,
      hdx_s, hdy_s]; ring
  · rw [coveringOp₂_def, jacobi_def, dx_dxy_ex1CounterexampleU, hdy_du, hdx_s, hdy_s]; ring

/-- Explicit exterior derivative of `printedEx1NCL 1 0 0 ex1CounterexampleU ex1CounterexampleS` at
`![0, 1, 1]`, evaluating to `(-6 : ℝ) • dtdxdy`. -/
theorem printedEx1NCL_ex1Counterexample_extDeriv :
    extDeriv (printedEx1NCL 1 0 0 ex1CounterexampleU ex1CounterexampleS) ![0, 1, 1] =
      (-6 : ℝ) • dtdxdy := by
  let z₀ : Spacetime := ![0, 1, 1]
  let δA : Spacetime → ℝ := fun w ↦ -6 * w 0 * (w 1) ^ 2 * w 2
  have hdecomp : printedEx1NCL 1 0 0 ex1CounterexampleU ex1CounterexampleS =
      fun w ↦ ex1NCL 1 0 0 ex1CounterexampleU ex1CounterexampleS w +
        twoForm δA (fun _ ↦ 0) (fun _ ↦ 0) w := by
    ext w v
    rw [printedEx1NCL_def, ex1NCL_def, twoForm_def, twoForm_def, twoForm_def,
      nonlocalCosym_def, dx_dxy_ex1CounterexampleU]
    simp only [δA, zero_smul, add_zero]
    have hsmul : (-w 1 * 6 * ex1CounterexampleS w) • dxdy =
        (-w 1 * 6 * (ex1CounterexampleS w - 1 * w 0 * w 1 * w 2 -
          (0 + 2 * 0) * w 0 * ex1CounterexampleU w)) • dxdy +
        (-6 * w 0 * (w 1) ^ 2 * w 2) • dxdy := by rw [← add_smul]; congr 1; ring
    rw [hsmul]; simp [add_left_comm, add_comm]
  have hcov := isCoveringSolutionOn_ex1Counterexample
  have hu5 : ContDiffAt ℝ 5 ex1CounterexampleU z₀ := contDiff_ex1CounterexampleU.contDiffAt
  have hs3 : ContDiffAt ℝ 3 ex1CounterexampleS z₀ :=
    ((isCoveringSolutionOn_iff.1 hcov).2.1.contDiffAt (isOpen_univ.mem_nhds trivial)).of_le
      (by norm_num)
  have hdux0 : dx (dxy ex1CounterexampleU) z₀ ≠ 0 := by rw [dx_dxy_ex1CounterexampleU]; norm_num
  have hd_rep := differentiableAt_ex1NCL 1 0 0 hu5 hs3 hdux0
  have hx2 : DifferentiableAt ℝ (fun w : Spacetime ↦ (w 1) ^ 2) z₀ := by
    simpa [pow_two] using (differentiableAt_coord 1 z₀).fun_mul (differentiableAt_coord 1 z₀)
  have hd_δA : DifferentiableAt ℝ δA z₀ :=
    (((differentiableAt_const (-6 : ℝ)).fun_mul
      (differentiableAt_coord 0 z₀)).fun_mul hx2).fun_mul (differentiableAt_coord 2 z₀)
  have hd_δ := differentiableAt_twoForm hd_δA (differentiableAt_const 0) (differentiableAt_const 0)
  have hex1_0 : extDeriv (ex1NCL 1 0 0 ex1CounterexampleU ex1CounterexampleS) z₀ = 0 :=
    ex1NCL_extDeriv_eq_zero_of_isCoveringSolutionOn hcov contDiff_ex1CounterexampleU.contDiffOn
      (fun w _ ↦ by rw [dx_dxy_ex1CounterexampleU]; norm_num) z₀ trivial
  rw [hdecomp, extDeriv_fun_add hd_rep hd_δ, hex1_0, zero_add,
    extDeriv_twoForm hd_δA (differentiableAt_const 0) (differentiableAt_const 0)]
  congr 1
  have hdt_δA : dt δA z₀ = -6 := by
    have heq : δA = fun w : Spacetime ↦ (-6 * (w 1) ^ 2 * w 2) * w 0 := by
      ext w; simp [δA]; ring
    have h_indep := ((differentiableAt_const (-6 : ℝ)).fun_mul hx2).fun_mul
      (differentiableAt_coord 2 z₀)
    have hx2_0 : dt (fun w : Spacetime ↦ (w 1) ^ 2) z₀ = 0 := by
      rw [show (fun w : Spacetime ↦ (w 1) ^ 2) = fun w ↦ w 1 * w 1 by ext w; ring,
        dt_eq_pderiv, pderiv_mul (differentiableAt_coord 1 z₀) (differentiableAt_coord 1 z₀),
        pderiv_coord]; norm_num
    have hdt0 : dt (fun w : Spacetime ↦ -6 * (w 1) ^ 2 * w 2) z₀ = 0 := by
      rw [dt_eq_pderiv,
        pderiv_mul ((differentiableAt_const (-6 : ℝ)).fun_mul hx2) (differentiableAt_coord 2 z₀),
        pderiv_const_mul (-6 : ℝ) hx2, ← dt_eq_pderiv, hx2_0, pderiv_coord]; norm_num
    rw [heq, dt_eq_pderiv, pderiv_mul h_indep (differentiableAt_coord 0 z₀),
      ← dt_eq_pderiv, hdt0, pderiv_coord]; simp [z₀]
  rw [hdt_δA, dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const]; ring

/-- The printed 2-form `printedEx1NCL` fails to be closed on solutions of the covering system:
for `(lam, mu, eps) = (1, 0, 0)`, there exists a global smooth covering solution `(u, s)` with
`\mathcal{D}(u)_x = 6` everywhere such that `extDeriv (printedEx1NCL 1 0 0 u s) ![0, 1, 1] =
(-6 : ℝ) • dtdxdy ≠ 0`. -/
theorem printedEx1NCL_not_closed_on_covering :
    ∃ u s : Spacetime → ℝ,
      IsCoveringSolutionOn Set.univ 1 0 0 u s ∧
      ContDiff ℝ 5 u ∧
      (∀ z, dx (dxy u) z = 6) ∧
      extDeriv (printedEx1NCL 1 0 0 u s) ![0, 1, 1] = (-6 : ℝ) • dtdxdy ∧
      extDeriv (printedEx1NCL 1 0 0 u s) ![0, 1, 1] ≠ 0 := by
  refine ⟨ex1CounterexampleU, ex1CounterexampleS, isCoveringSolutionOn_ex1Counterexample,
    contDiff_ex1CounterexampleU, dx_dxy_ex1CounterexampleU,
    printedEx1NCL_ex1Counterexample_extDeriv, ?_⟩
  rw [printedEx1NCL_ex1Counterexample_extDeriv]
  intro h0
  have h1 := congrFun (congrArg DFunLike.coe h0) ![basisVec 0, basisVec 1, basisVec 2]
  simp at h1

/-- Unconditional non-degenerate witness showing that `IsCoveringSolutionOn` and the hypotheses
of `ex1NCL_extDeriv_eq_zero_of_isCoveringSolutionOn` are jointly satisfied on `Set.univ` with
`dx (dxy u) z ≠ 0`, `extDeriv (ex1NCL lam mu eps u s) z = 0`, and `ex1NCL lam mu eps u s z ≠ 0`. -/
theorem ex1NCL_covering_witness :
    ∃ (U : Set Spacetime) (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime),
      IsCoveringSolutionOn U lam mu eps u s ∧ ContDiffOn ℝ 5 u U ∧ z ∈ U ∧
        dx (dxy u) z ≠ 0 ∧ extDeriv (ex1NCL lam mu eps u s) z = 0 ∧
        ex1NCL lam mu eps u s z ≠ 0 := by
  let z₀ : Spacetime := ![0, 1, 1]
  have hcov := isCoveringSolutionOn_ex1Counterexample
  have hu5 : ContDiffOn ℝ 5 ex1CounterexampleU Set.univ := contDiff_ex1CounterexampleU.contDiffOn
  have hdux : ∀ w ∈ (Set.univ : Set Spacetime), dx (dxy ex1CounterexampleU) w ≠ 0 := fun w _ ↦ by
    rw [dx_dxy_ex1CounterexampleU]; norm_num
  refine ⟨Set.univ, 1, 0, 0, ex1CounterexampleU, ex1CounterexampleS, z₀, hcov, hu5,
    mem_univ z₀, hdux z₀ (mem_univ z₀),
    ex1NCL_extDeriv_eq_zero_of_isCoveringSolutionOn hcov hu5 hdux z₀ (mem_univ z₀), ?_⟩
  intro h0
  have h1 := congrFun (congrArg DFunLike.coe h0) ![basisVec 1, basisVec 2]
  rw [ex1NCL_apply_e12, dx_dxy_ex1CounterexampleU, nonlocalCosym_def, ex1CounterexampleS_def] at h1
  simp [z₀] at h1

end EulerVorticity

end Papers.arxiv_2507_22578

end
