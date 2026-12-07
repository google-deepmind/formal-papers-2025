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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2507_22578.ContactSymmetries
public import Papers.arxiv_2507_22578.ExampleOneNCL
public import Papers.arxiv_2507_22578.ExampleTwoNCL

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# General Reduced Nonlocal Conservation Laws and Green's Formula Family

This module formalizes the reduction of the canonical nonlocal conservation laws `\Omega_{q, p_0}`
on the three-parameter differential covering of the complex-rotated 2D Euler equation
`\mathcal{D}(u_t) = J(u, \mathcal{D}u)` (`arXiv:2507.22578v1`, lines 316–326), establishing:

* Explicit reduced expressions `reducedSy`, `reducedSt`, `reducedSxy`, `reducedK₁`, `reducedK₂`,
  and the reduced horizontal 2-form `reducedCL` eliminating `s_y`, `s_t`, `s_{xy}`, and `s_{tx}`
  so that the coefficients depend on `s` solely through `(s, s_x, s_{xx})` and on `u` through
  fourth-order derivatives (`reducedCL_congr_jet`, `reducedCL_eq_canonicalCL_on_covering`).
* Universal off-shell Green's formula `reducedCL_extDeriv` and specialization to the eight contact
  symmetry generators `symPhiFamily` (`\omega_1, \dots, \omega_8` via `omegaNCL`):
  `d_h \omega_i = (P_i F + Q_i G_1 + R_i G_2)\, dt \wedge dx \wedge dy + d_h \eta_i`
  with explicit `P_i, Q_i, R_i`, identically vanishing `Q_8 = 0` (`omegaGreenQ_eight`), and
  on-shell vanishing and closure (`omegaEta_eq_zero_of_isCoveringSolutionOn`,
  `omegaNCL_extDeriv_eq_zero_of_isCoveringSolutionOn`).
* A global smooth covering solution `(exp(x + y - t) + y, y + t exp(x + y - t))` on all of
  `\mathbb{R}^3` witnessing that all 23 Green's-formula coefficients `P_1..P_8`, `Q_1..Q_7`, and
  `R_1..R_8` are nonzero at `(2, 0, 1)` (`omegaNCL_coefficients_witness`).
* Exact bridges `ex1NCL_eq_reducedCL_of_mainEqOp` and `ex2NCL_eq_reducedCL` connecting `reducedCL`
  to the two worked examples `ex1NCL` and `ex2NCL`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.reducedSy`,
  `Papers.arxiv_2507_22578.EulerVorticity.reducedSt`,
  `Papers.arxiv_2507_22578.EulerVorticity.reducedSxy`
* `Papers.arxiv_2507_22578.EulerVorticity.reducedK₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.reducedK₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.reducedCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.reducedEta`
* `Papers.arxiv_2507_22578.EulerVorticity.reducedCL_congr_jet`,
  `Papers.arxiv_2507_22578.EulerVorticity.reducedCL_eq_canonicalCL_on_covering`,
  `Papers.arxiv_2507_22578.EulerVorticity.reducedCL_extDeriv`
* `Papers.arxiv_2507_22578.EulerVorticity.symPhiFamily`,
  `Papers.arxiv_2507_22578.EulerVorticity.omegaNCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.omegaGreenP`,
  `Papers.arxiv_2507_22578.EulerVorticity.omegaGreenQ`,
  `Papers.arxiv_2507_22578.EulerVorticity.omegaGreenR`,
  `Papers.arxiv_2507_22578.EulerVorticity.omegaEta`
* `Papers.arxiv_2507_22578.EulerVorticity.omegaGreenQ_eight`,
  `Papers.arxiv_2507_22578.EulerVorticity.omegaNCL_extDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.omegaNCL_extDeriv_eq_zero_of_isCoveringSolutionOn`
* `Papers.arxiv_2507_22578.EulerVorticity.omegaNCL_coefficients_witness`
* `Papers.arxiv_2507_22578.EulerVorticity.ex1NCL_eq_reducedCL_of_mainEqOp`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2NCL_eq_reducedCL`

## Source correspondence

* Elimination of `s_y, s_t` and Green's formula for `\omega_1, \dots, \omega_8` in
  `Morozov_ncls_for_Euler_eq.tex` (lines 316–326).
* Bridges to Example 1 (`\omega_2`, lines 330–475) and Example 2 (`\omega_6`, lines 480–563).

## Formalization Notes

None.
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

private lemma diffAt_coord (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma contDiffAt_coord {n : ℕ∞ω} (i : Fin 3) (z : Spacetime) :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt

private lemma contDiff_coord {n : ℕ∞ω} (i : Fin 3) : ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma diffAt_pderiv {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime} (i : Fin 3)
    (hf : ContDiffAt ℝ n f z) (hn : 2 ≤ n) : DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 1)
    (by simpa [one_add_one_eq_two] using hn)).differentiableAt one_ne_zero

private lemma diffAt_dxy {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ n f z) (hn : 3 ≤ n) : DifferentiableAt ℝ (dxy f) z :=
  (contDiffAt_dxy hf (m := 1)
    (by simpa [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hn)).differentiableAt one_ne_zero

private lemma extDeriv_congr_of_eventuallyEq {n : ℕ}
    {ω₁ ω₂ : Spacetime → Spacetime [⋀^Fin n]→L[ℝ] ℝ} {z : Spacetime}
    (h : ω₁ =ᶠ[𝓝 z] ω₂) : extDeriv ω₁ z = extDeriv ω₂ z := by
  simpa only [extDerivWithin_univ] using h.extDerivWithin_eq_nhds (s := univ)

/-! ### 1. General Reduction Eliminating `s_y`, `s_t`, `s_{xy}`, and `s_{tx}` -/

/-- Auxiliary shift `\lambda t x y + (\mu + 2 \varepsilon) t u` relating `s` to `p_0`. -/
def cosymShift (lam mu eps : ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  lam * z 0 * z 1 * z 2 + (mu + 2 * eps) * z 0 * u z

theorem cosymShift_def (lam mu eps : ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    cosymShift lam mu eps u z = lam * z 0 * z 1 * z 2 + (mu + 2 * eps) * z 0 * u z := rfl

private lemma contDiffAt_cosymShift {n : ℕ∞ω} {lam mu eps : ℝ} {u : Spacetime → ℝ}
    {z : Spacetime} (hu : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (cosymShift lam mu eps u) z :=
  (((contDiffAt_const.mul (contDiffAt_coord 0 z)).mul (contDiffAt_coord 1 z)).mul
    (contDiffAt_coord 2 z)).add ((contDiffAt_const.mul (contDiffAt_coord 0 z)).mul hu)

/-- Covering-eliminated expression for `s_y` on the locus `\mathcal{D}(u_x) \neq 0`, depending
only on `s_x` and third-order derivatives of `u`. -/
def reducedSy (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (dy (dxy u) z * dx s z + lam + mu * dxy u z - eps * eulerScale (dxy u) z) / dx (dxy u) z

theorem reducedSy_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    reducedSy lam mu eps u s z =
      (dy (dxy u) z * dx s z + lam + mu * dxy u z - eps * eulerScale (dxy u) z) /
        dx (dxy u) z := rfl

/-- Covering-eliminated expression for `s_t`, obtained from `s_t = J(u, s) + \varepsilon E(u)`
after substituting `reducedSy` for `s_y`. -/
def reducedSt (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dx u z * reducedSy lam mu eps u s z - dy u z * dx s z + eps * eulerScale u z

theorem reducedSt_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    reducedSt lam mu eps u s z =
      dx u z * reducedSy lam mu eps u s z - dy u z * dx s z + eps * eulerScale u z := rfl

/-- Covering-eliminated expression for `s_{xy} = D_x(reducedSy)`, depending only on `(s_x, s_{xx})`
and fourth-order derivatives of `u`. -/
def reducedSxy (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ((dxy (dxy u) z * dx s z + dy (dxy u) z * dx (dx s) z + mu * dx (dxy u) z -
      eps * (z 1 * dx (dx (dxy u)) z + z 2 * dxy (dxy u) z - dx (dxy u) z)) *
        dx (dxy u) z -
      (dy (dxy u) z * dx s z + lam + mu * dxy u z - eps * eulerScale (dxy u) z) *
        dx (dx (dxy u)) z) /
    (dx (dxy u) z) ^ 2

theorem reducedSxy_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    reducedSxy lam mu eps u s z =
      ((dxy (dxy u) z * dx s z + dy (dxy u) z * dx (dx s) z + mu * dx (dxy u) z -
          eps * (z 1 * dx (dx (dxy u)) z + z 2 * dxy (dxy u) z - dx (dxy u) z)) *
            dx (dxy u) z -
          (dy (dxy u) z * dx s z + lam + mu * dxy u z - eps * eulerScale (dxy u) z) *
            dx (dx (dxy u)) z) /
        (dx (dxy u) z) ^ 2 := rfl

/-- Reduced `dy \wedge dt` component of `\Omega_{q, p_0}` obtained by eliminating `s_y`, `s_t`, and
`s_{xy}` via the covering system, depending on `s` solely through `(s, s_x, s_{xx})`. -/
def reducedK₁ (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  dy u z * (q z * reducedSxy lam mu eps u s z + dxy q z * s z) - dxy (dy u) z * q z * s z -
    (1 / 2 : ℝ) * (dy (dt q) z * s z + dt q z * reducedSy lam mu eps u s z) -
    dy q z * (-dy u z * dx s z + eps * eulerScale u z) + dy (dy u) z * q z * dx s z -
    canonicalK₁ u q (cosymShift lam mu eps u) z

theorem reducedK₁_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) :
    reducedK₁ lam mu eps u q s z =
      dy u z * (q z * reducedSxy lam mu eps u s z + dxy q z * s z) - dxy (dy u) z * q z * s z -
        (1 / 2 : ℝ) * (dy (dt q) z * s z + dt q z * reducedSy lam mu eps u s z) -
        dy q z * (-dy u z * dx s z + eps * eulerScale u z) + dy (dy u) z * q z * dx s z -
        canonicalK₁ u q (cosymShift lam mu eps u) z := rfl

/-- Reduced `dt \wedge dx` component of `\Omega_{q, p_0}` obtained by eliminating `s_y`, `s_{xy}`,
and `s_{tx}` via `D_x(G_1) = 0`, depending on `s` solely through `(s, s_x, s_{xx})`. -/
def reducedK₂ (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  -dx u z * dxy q z * s z + dxy (dx u) z * q z * s z +
    (1 / 2 : ℝ) * (dx (dt q) z * s z + dt q z * dx s z) +
    q z * (-dxy u z * dx s z - dy u z * dx (dx s) z + eps * dx (eulerScale u) z) -
    dy u z * dx q z * dx s z - canonicalK₂ u q (cosymShift lam mu eps u) z

theorem reducedK₂_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) :
    reducedK₂ lam mu eps u q s z =
      -dx u z * dxy q z * s z + dxy (dx u) z * q z * s z +
        (1 / 2 : ℝ) * (dx (dt q) z * s z + dt q z * dx s z) +
        q z * (-dxy u z * dx s z - dy u z * dx (dx s) z + eps * dx (eulerScale u) z) -
        dy u z * dx q z * dx s z - canonicalK₂ u q (cosymShift lam mu eps u) z := rfl

/-- General reduced nonlocal conservation 2-form for any field `q`, whose coefficients depend on `s`
solely through `(s, s_x, s_{xx})`. -/
def reducedCL (lam mu eps : ℝ) (u q s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun z ↦ dxy q z * nonlocalCosym lam mu eps u s z)
    (reducedK₁ lam mu eps u q s) (reducedK₂ lam mu eps u q s)

theorem reducedCL_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) :
    reducedCL lam mu eps u q s =
      twoForm (fun z ↦ dxy q z * nonlocalCosym lam mu eps u s z)
        (reducedK₁ lam mu eps u q s) (reducedK₂ lam mu eps u q s) := rfl

/-- Independence of `(s_t, s_y, s_{xy}, s_{tx})`: if two pseudopotentials `s₁, s₂` agree in
`(s, s_x, s_{xx})` at `z`, then `reducedCL` takes the identical 2-form value at `z`. -/
theorem reducedCL_congr_jet {lam mu eps : ℝ} {u q s₁ s₂ : Spacetime → ℝ} {z : Spacetime}
    (h0 : s₁ z = s₂ z) (h1 : dx s₁ z = dx s₂ z) (h2 : dx (dx s₁) z = dx (dx s₂) z) :
    reducedCL lam mu eps u q s₁ z = reducedCL lam mu eps u q s₂ z := by
  rw [reducedCL_def, reducedCL_def, twoForm_eq_iff, nonlocalCosym_def, nonlocalCosym_def,
    reducedK₁_def, reducedK₁_def, reducedK₂_def, reducedK₂_def,
    reducedSxy_def, reducedSxy_def, reducedSy_def, reducedSy_def, h0, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-- Auxiliary `dy \wedge dt` coefficient of the general remainder 2-form `reducedEta`. -/
def reducedEtaCoeff (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  -(dy u z * q z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z) +
    (dy u z * q z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
      (1 / 2 : ℝ) * dt q z / dx (dxy u) z) * coveringOp₂ lam mu eps u s z

theorem reducedEtaCoeff_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) :
    reducedEtaCoeff lam mu eps u q s z =
      -(dy u z * q z / dx (dxy u) z * dx (coveringOp₂ lam mu eps u s) z) +
        (dy u z * q z * dx (dx (dxy u)) z / (dx (dxy u) z) ^ 2 +
          (1 / 2 : ℝ) * dt q z / dx (dxy u) z) * coveringOp₂ lam mu eps u s z := rfl

/-- General horizontal remainder 2-form in Green's formula for `d_h(reducedCL)`. -/
def reducedEta (lam mu eps : ℝ) (u q s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0 (reducedEtaCoeff lam mu eps u q s) 0

theorem reducedEta_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) :
    reducedEta lam mu eps u q s = twoForm 0 (reducedEtaCoeff lam mu eps u q s) 0 := rfl

section OffShellReduction

variable {lam mu eps : ℝ} {u q s : Spacetime → ℝ} {z : Spacetime}

private lemma dx_eulerScale_at {f : Spacetime → ℝ} (hf : ContDiffAt ℝ 2 f z) :
    dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
  have hx := diffAt_coord 1 z; have hy := diffAt_coord 2 z
  have hfx := diffAt_pderiv 1 hf le_rfl; have hfy := diffAt_pderiv 2 hf le_rfl
  have hf0 := hf.differentiableAt (by norm_num)
  rw [show eulerScale f = fun w ↦ w 1 * dx f w + w 2 * dy f w - 2 * f w from
      funext (eulerScale_def f), dx_eq_pderiv,
    pderiv_sub ((hx.fun_mul hfx).fun_add (hy.fun_mul hfy)) ((differentiableAt_const 2).fun_mul hf0),
    pderiv_add (hx.fun_mul hfx) (hy.fun_mul hfy), pderiv_mul hx hfx, pderiv_mul hy hfy,
    pderiv_const_mul 2 hf0, pderiv_coord, pderiv_coord]
  norm_num; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring

private lemma pderiv_cosymShift_eq (i : Fin 3) (hu : DifferentiableAt ℝ u z) :
    pderiv i (cosymShift lam mu eps u) z =
      lam * (((if (0 : Fin 3) = i then 1 else 0) * z 1 +
        z 0 * (if (1 : Fin 3) = i then 1 else 0)) * z 2 +
        z 0 * z 1 * (if (2 : Fin 3) = i then 1 else 0)) +
      (mu + 2 * eps) * ((if (0 : Fin 3) = i then 1 else 0) * u z + z 0 * pderiv i u z) := by
  have h1 := (((differentiableAt_const lam).fun_mul (diffAt_coord 0 z)).fun_mul
    (diffAt_coord 1 z)).fun_mul (diffAt_coord 2 z)
  have h2 := ((differentiableAt_const (mu + 2 * eps)).fun_mul (diffAt_coord 0 z)).fun_mul hu
  rw [show cosymShift lam mu eps u = _ from funext (cosymShift_def lam mu eps u),
    pderiv_add h1 h2,
    show (fun w : Spacetime ↦ lam * w 0 * w 1 * w 2) = fun w ↦ lam * (w 0 * w 1 * w 2) by
      ext w; ring,
    pderiv_const_mul lam (((diffAt_coord 0 z).fun_mul (diffAt_coord 1 z)).fun_mul
      (diffAt_coord 2 z)),
    pderiv_mul ((diffAt_coord 0 z).fun_mul (diffAt_coord 1 z)) (diffAt_coord 2 z),
    pderiv_mul (diffAt_coord 0 z) (diffAt_coord 1 z),
    show (fun w : Spacetime ↦ (mu + 2 * eps) * w 0 * u w) =
      fun w ↦ (mu + 2 * eps) * (w 0 * u w) by ext w; ring,
    pderiv_const_mul (mu + 2 * eps) ((diffAt_coord 0 z).fun_mul hu),
    pderiv_mul (diffAt_coord 0 z) hu, pderiv_coord, pderiv_coord, pderiv_coord]

private lemma canonicalK₁_sub_cosym (hq : ContDiffAt ℝ 3 q z) (hs : ContDiffAt ℝ 3 s z)
    (hsh : ContDiffAt ℝ 3 (cosymShift lam mu eps u) z) :
    canonicalK₁ u q (nonlocalCosym lam mu eps u s) z =
      canonicalK₁ u q s z - canonicalK₁ u q (cosymShift lam mu eps u) z := by
  have hp_eq : nonlocalCosym lam mu eps u s = fun w ↦ s w - cosymShift lam mu eps u w := by
    ext w; rw [nonlocalCosym_def, cosymShift_def]; ring
  have hs0 := hs.differentiableAt (by norm_num); have hsh0 := hsh.differentiableAt (by norm_num)
  have hdt_sub : dt (fun w ↦ s w - cosymShift lam mu eps u w) z =
      dt s z - dt (cosymShift lam mu eps u) z := pderiv_sub hs0 hsh0
  have hdx_sub : dx (fun w ↦ s w - cosymShift lam mu eps u w) z =
      dx s z - dx (cosymShift lam mu eps u) z := pderiv_sub hs0 hsh0
  have hdy_sub : dy (fun w ↦ s w - cosymShift lam mu eps u w) z =
      dy s z - dy (cosymShift lam mu eps u) z := pderiv_sub hs0 hsh0
  have hdxy_sub : dxy (fun w ↦ s w - cosymShift lam mu eps u w) z =
      dxy s z - dxy (cosymShift lam mu eps u) z :=
    dxy_sub (hs.of_le (by norm_num)) (hsh.of_le (by norm_num))
  have hdy_qt : dy (fun w ↦ dt q w * (s w - cosymShift lam mu eps u w)) z =
      dy (fun w ↦ dt q w * s w) z - dy (fun w ↦ dt q w * cosymShift lam mu eps u w) z := by
    have hqt := diffAt_pderiv 0 hq (by norm_num)
    simp only [dy_eq_pderiv]
    rw [pderiv_mul hqt (hs0.fun_sub hsh0), pderiv_mul hqt hs0, pderiv_mul hqt hsh0,
      pderiv_sub hs0 hsh0]
    ring
  rw [hp_eq, canonicalK₁_def, canonicalK₁_def, canonicalK₁_def, hdt_sub, hdx_sub, hdy_sub,
    hdxy_sub, hdy_qt]
  ring

private lemma canonicalK₂_sub_cosym (hq : ContDiffAt ℝ 3 q z) (hs : ContDiffAt ℝ 3 s z)
    (hsh : ContDiffAt ℝ 3 (cosymShift lam mu eps u) z) :
    canonicalK₂ u q (nonlocalCosym lam mu eps u s) z =
      canonicalK₂ u q s z - canonicalK₂ u q (cosymShift lam mu eps u) z := by
  have hp_eq : nonlocalCosym lam mu eps u s = fun w ↦ s w - cosymShift lam mu eps u w := by
    ext w; rw [nonlocalCosym_def, cosymShift_def]; ring
  have hs0 := hs.differentiableAt (by norm_num); have hsh0 := hsh.differentiableAt (by norm_num)
  have hs1 (i : Fin 3) := diffAt_pderiv i hs (by norm_num)
  have hsh1 (i : Fin 3) := diffAt_pderiv i hsh (by norm_num)
  have hsub0 : pderiv 0 (fun w ↦ s w - cosymShift lam mu eps u w) =ᶠ[𝓝 z]
      fun w ↦ pderiv 0 s w - pderiv 0 (cosymShift lam mu eps u) w := by
    filter_upwards [hs.eventually (by simp), hsh.eventually (by simp)] with w hw1 hw2
    exact pderiv_sub (hw1.differentiableAt (by norm_num)) (hw2.differentiableAt (by norm_num))
  have hdxt_sub : dx (dt (fun w ↦ s w - cosymShift lam mu eps u w)) z =
      dx (dt s) z - dx (dt (cosymShift lam mu eps u)) z := by
    rw [dx_eq_pderiv, dt_eq_pderiv, pderiv_congr_of_eventuallyEq hsub0, pderiv_sub (hs1 0) (hsh1 0)]
  have hdx_sub : dx (fun w ↦ s w - cosymShift lam mu eps u w) z =
      dx s z - dx (cosymShift lam mu eps u) z := pderiv_sub hs0 hsh0
  have hdy_sub : dy (fun w ↦ s w - cosymShift lam mu eps u w) z =
      dy s z - dy (cosymShift lam mu eps u) z := pderiv_sub hs0 hsh0
  have hdxy_sub : dxy (fun w ↦ s w - cosymShift lam mu eps u w) z =
      dxy s z - dxy (cosymShift lam mu eps u) z :=
    dxy_sub (hs.of_le (by norm_num)) (hsh.of_le (by norm_num))
  have hdx_qt : dx (fun w ↦ dt q w * (s w - cosymShift lam mu eps u w)) z =
      dx (fun w ↦ dt q w * s w) z - dx (fun w ↦ dt q w * cosymShift lam mu eps u w) z := by
    have hqt := diffAt_pderiv 0 hq (by norm_num)
    simp only [dx_eq_pderiv]
    rw [pderiv_mul hqt (hs0.fun_sub hsh0), pderiv_mul hqt hs0, pderiv_mul hqt hsh0,
      pderiv_sub hs0 hsh0]
    ring
  rw [hp_eq, canonicalK₂_def, canonicalK₂_def, canonicalK₂_def, hdx_sub, hdy_sub, hdxy_sub,
    hdxt_sub, hdx_qt]
  ring

private lemma dx_coveringOp₁_at (hu : ContDiffAt ℝ 2 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (coveringOp₁ eps u s) z =
      dx (dt s) z - (dx (dx u) z * dy s z + dx u z * dxy s z -
        dxy u z * dx s z - dy u z * dx (dx s) z) - eps * dx (eulerScale u) z := by
  have hst := diffAt_pderiv 0 hs le_rfl
  have hj := (contDiffAt_jacobi hu hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := (contDiffAt_eulerScale hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show coveringOp₁ eps u s = _ from funext (coveringOp₁_def eps u s), dx_eq_pderiv,
    pderiv_sub (hst.fun_sub hj) ((differentiableAt_const eps).fun_mul he),
    pderiv_sub hst hj, pderiv_const_mul eps he, pderiv_jacobi hu hs 1]
  simp only [← dx_eq_pderiv, jacobi_def, (dxy_eq_dy_dx hu).symm, (dxy_eq_dy_dx hs).symm,
    dt_eq_pderiv]
  ring

private lemma dx_coveringOp₂_at (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 2 s z) :
    dx (coveringOp₂ lam mu eps u s) z =
      (dx (dx (dxy u)) z * dy s z + dx (dxy u) z * dxy s z -
        dxy (dxy u) z * dx s z - dy (dxy u) z * dx (dx s) z) -
        (mu * dx (dxy u) z - eps * dx (eulerScale (dxy u)) z) := by
  have hdu : ContDiffAt ℝ 2 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hj := (contDiffAt_jacobi hdu hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdu0 := hdu.differentiableAt (by norm_num)
  have he := (contDiffAt_eulerScale hdu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hrhs := ((differentiableAt_const lam).fun_add
    ((differentiableAt_const mu).fun_mul hdu0)).fun_sub ((differentiableAt_const eps).fun_mul he)
  rw [show coveringOp₂ lam mu eps u s = _ from funext (coveringOp₂_def lam mu eps u s),
    dx_eq_pderiv, pderiv_sub hj hrhs, pderiv_jacobi hdu hs 1,
    pderiv_sub ((differentiableAt_const lam).fun_add ((differentiableAt_const mu).fun_mul hdu0))
      ((differentiableAt_const eps).fun_mul he),
    pderiv_add (differentiableAt_const lam) ((differentiableAt_const mu).fun_mul hdu0),
    pderiv_const, pderiv_const_mul mu hdu0, pderiv_const_mul eps he]
  simp only [← dx_eq_pderiv, jacobi_def, (dxy_eq_dy_dx hdu).symm, (dxy_eq_dy_dx hs).symm]
  ring

/-- Off-shell bridge expressing `reducedK₁` in terms of `canonicalK₁`, `coveringOp₁`,
`coveringOp₂`, and `reducedEtaCoeff`. -/
theorem reducedK₁_eq_canonicalK₁_add (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z)
    (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    reducedK₁ lam mu eps u q s z =
      canonicalK₁ u q (nonlocalCosym lam mu eps u s) z +
        dy q z * coveringOp₁ eps u s z + reducedEtaCoeff lam mu eps u q s z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hsh3 : ContDiffAt ℝ 3 (cosymShift lam mu eps u) z := contDiffAt_cosymShift hu3
  have hqt := diffAt_pderiv 0 hq (by norm_num)
  have hs0 := hs.differentiableAt (by norm_num)
  have hdy_qt : dy (fun w ↦ dt q w * s w) z = dy (dt q) z * s z + dt q z * dy s z := by
    rw [dy_eq_pderiv, pderiv_mul hqt hs0]
  rw [canonicalK₁_sub_cosym hq hs hsh3, canonicalK₁_def, hdy_qt,
    reducedK₁_def, reducedSxy_def, reducedSy_def, reducedEtaCoeff_def,
    dx_coveringOp₂_at hu hs2, dx_eulerScale_at (contDiffAt_dxy hu (by norm_num)),
    coveringOp₁_def, coveringOp₂_def, jacobi_def, jacobi_def]
  field_simp [hdux]
  ring

/-- Off-shell bridge expressing `reducedK₂` in terms of `canonicalK₂` and `dx (coveringOp₁)`. -/
theorem reducedK₂_eq_canonicalK₂_sub (hu : ContDiffAt ℝ 4 u z) (hq : ContDiffAt ℝ 3 q z)
    (hs : ContDiffAt ℝ 3 s z) :
    reducedK₂ lam mu eps u q s z =
      canonicalK₂ u q (nonlocalCosym lam mu eps u s) z - q z * dx (coveringOp₁ eps u s) z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hsh3 : ContDiffAt ℝ 3 (cosymShift lam mu eps u) z := contDiffAt_cosymShift hu3
  have hqt := diffAt_pderiv 0 hq (by norm_num)
  have hs0 := hs.differentiableAt (by norm_num)
  have hdx_qt : dx (fun w ↦ dt q w * s w) z = dx (dt q) z * s z + dt q z * dx s z := by
    rw [dx_eq_pderiv, pderiv_mul hqt hs0]
  rw [canonicalK₂_sub_cosym hq hs hsh3, canonicalK₂_def, hdx_qt,
    reducedK₂_def, dx_coveringOp₁_at hu2 hs2]
  ring

/-- On any differential covering solution `(u, s)` on `U` where `\mathcal{D}(u_x)(z) \neq 0`, the
reduced 2-form `reducedCL` coincides pointwise with the canonical conservation 2-form
`canonicalCL u q (nonlocalCosym lam mu eps u s)`. -/
theorem reducedCL_eq_canonicalCL_on_covering {U : Set Spacetime}
    (h : IsCoveringSolutionOn U lam mu eps u s) (hq : ContDiffOn ℝ 3 q U)
    (hz : z ∈ U) (hdux : dx (dxy u) z ≠ 0) :
    reducedCL lam mu eps u q s z = canonicalCL u q (nonlocalCosym lam mu eps u s) z := by
  rcases isCoveringSolutionOn_iff.mp h with ⟨⟨hU, hu4, -⟩, hs4, hcov⟩
  have hmem := hU.mem_nhds hz
  have hu4z : ContDiffAt ℝ 4 u z := hu4.contDiffAt hmem
  have hq3z : ContDiffAt ℝ 3 q z := hq.contDiffAt hmem
  have hs3z : ContDiffAt ℝ 3 s z := (hs4.contDiffAt hmem).of_le (by norm_num)
  have hdx_G1 : dx (coveringOp₁ eps u s) z = 0 := by
    rw [dx_eq_pderiv, pderiv_congrOn_of_isOpen hU (fun w hw ↦ (hcov w hw).1) hz, pderiv_const 0]
  have hdx_G2 : dx (coveringOp₂ lam mu eps u s) z = 0 := by
    rw [dx_eq_pderiv, pderiv_congrOn_of_isOpen hU (fun w hw ↦ (hcov w hw).2) hz, pderiv_const 0]
  rw [reducedCL_def, canonicalCL_def, twoForm_eq_iff,
    reducedK₁_eq_canonicalK₁_add hu4z hq3z hs3z hdux,
    reducedK₂_eq_canonicalK₂_sub hu4z hq3z hs3z,
    reducedEtaCoeff_def, (hcov z hz).1, (hcov z hz).2, hdx_G1, hdx_G2]
  exact ⟨rfl, by ring, by ring⟩

private def reducedAuxPhi (eps : ℝ) (u q s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm 0 (fun w ↦ -dy q w * coveringOp₁ eps u s w) (fun w ↦ q w * dx (coveringOp₁ eps u s) w)

private lemma contDiffAt_reducedEtaCoeff (hu : ContDiffAt ℝ 5 u z) (hq : ContDiffAt ℝ 3 q z)
    (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    ContDiffAt ℝ 1 (reducedEtaCoeff lam mu eps u q s) z := by
  have hdu3 : ContDiffAt ℝ 3 (dxy u) z := contDiffAt_dxy hu (by norm_num)
  have hdux_cd : ContDiffAt ℝ 1 (dx (dxy u)) z := contDiffAt_pderiv hdu3 (by norm_num)
  have hduxx_cd : ContDiffAt ℝ 1 (dx (dx (dxy u))) z :=
    contDiffAt_pderiv (contDiffAt_pderiv hdu3 (m := 2) (by norm_num)) (by norm_num)
  have hcov2_cd2 : ContDiffAt ℝ 2 (coveringOp₂ lam mu eps u s) z :=
    (contDiffAt_jacobi hdu3 hs (by norm_num)).sub
      ((contDiffAt_const.add (contDiffAt_const.mul (hdu3.of_le (by norm_num)))).sub
        (contDiffAt_const.mul (contDiffAt_eulerScale hdu3 (by norm_num))))
  have hq1 : ContDiffAt ℝ 1 q z := hq.of_le (by norm_num)
  have huy : ContDiffAt ℝ 1 (dy u) z := contDiffAt_pderiv hu (by norm_num)
  have ht1 : ContDiffAt ℝ 1 (fun w ↦ -(dy u w * q w / dx (dxy u) w *
      dx (coveringOp₂ lam mu eps u s) w)) z :=
    (((huy.mul hq1).div hdux_cd hdux).mul (contDiffAt_pderiv hcov2_cd2 (by norm_num))).neg
  have ht2 : ContDiffAt ℝ 1 (fun w ↦ (dy u w * q w * dx (dx (dxy u)) w / (dx (dxy u) w) ^ 2 +
      (1 / 2 : ℝ) * dt q w / dx (dxy u) w) * coveringOp₂ lam mu eps u s w) z :=
    ((((huy.mul hq1).mul hduxx_cd).div (hdux_cd.pow 2) (pow_ne_zero 2 hdux)).add
      ((contDiffAt_const.mul (contDiffAt_pderiv hq (by norm_num))).div hdux_cd hdux)).mul
      (hcov2_cd2.of_le (by norm_num))
  exact ht1.add ht2

private lemma reducedCL_eventuallyEq_decomp (hu : ContDiffAt ℝ 5 u z) (hq : ContDiffAt ℝ 3 q z)
    (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    reducedCL lam mu eps u q s =ᶠ[𝓝 z]
      fun w ↦ canonicalCL u q (nonlocalCosym lam mu eps u s) w -
        reducedAuxPhi eps u q s w + reducedEta lam mu eps u q s w := by
  have hdux_cont : ContinuousAt (dx (dxy u)) z :=
    (contDiffAt_pderiv (contDiffAt_dxy hu (m := 3) (by norm_num)) (m := 2)
      (by norm_num)).continuousAt
  filter_upwards [hu.eventually (by simp), hq.eventually (by simp), hs.eventually (by simp),
    hdux_cont.eventually_ne hdux] with w huw hqw hsw hduxw
  have huw4 : ContDiffAt ℝ 4 u w := huw.of_le (by norm_num)
  rw [reducedCL_def, canonicalCL_def, reducedAuxPhi, reducedEta_def]
  simp only [twoForm_def, Pi.zero_apply, zero_smul, zero_add, add_zero,
    reducedK₁_eq_canonicalK₁_add huw4 hqw hsw hduxw,
    reducedK₂_eq_canonicalK₂_sub huw4 hqw hsw]
  module

private lemma differentiableAt_reducedEta (hu : ContDiffAt ℝ 5 u z) (hq : ContDiffAt ℝ 3 q z)
    (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    DifferentiableAt ℝ (reducedEta lam mu eps u q s) z := by
  rw [reducedEta_def]
  exact differentiableAt_twoForm (differentiableAt_const 0)
    ((contDiffAt_reducedEtaCoeff hu hq hs hdux).differentiableAt one_ne_zero)
    (differentiableAt_const 0)

/-- General off-shell Green's formula for the reduced 2-form `reducedCL` associated to any field
`q`:
`d_h(reducedCL) = (\ell_F(q) p_0 - (\mu + 2 \varepsilon) t q F[u] + \mathcal{D}(q) G_1 + q G_2) dt
\wedge dx \wedge dy + d_h(reducedEta)`. -/
theorem reducedCL_extDeriv (hu : ContDiffAt ℝ 5 u z) (hq : ContDiffAt ℝ 3 q z)
    (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    extDeriv (reducedCL lam mu eps u q s) z =
      (linMainOp u q z * nonlocalCosym lam mu eps u s z -
          (mu + 2 * eps) * z 0 * q z * mainEqOp u z +
          dxy q z * coveringOp₁ eps u s z + q z * coveringOp₂ lam mu eps u s z) • dtdxdy +
        extDeriv (reducedEta lam mu eps u q s) z := by
  have hu4 : ContDiffAt ℝ 4 u z := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hp3 : ContDiffAt ℝ 3 (nonlocalCosym lam mu eps u s) z := contDiffAt_nonlocalCosym hu3 hs
  have hG1_2 : ContDiffAt ℝ 2 (coveringOp₁ eps u s) z :=
    ((contDiffAt_pderiv hs (by norm_num)).sub (contDiffAt_jacobi hu3 hs (by norm_num))).sub
      (contDiffAt_const.mul (contDiffAt_eulerScale hu3 (by norm_num)))
  have hd_can : DifferentiableAt ℝ (canonicalCL u q (nonlocalCosym lam mu eps u s)) z := by
    rw [canonicalCL_def]
    exact differentiableAt_twoForm
      ((diffAt_dxy hq le_rfl).fun_mul (hp3.differentiableAt (by norm_num)))
      ((contDiffAt_canonicalK₁ hu4 hq hp3).differentiableAt one_ne_zero)
      ((contDiffAt_canonicalK₂ hu4 hq hp3).differentiableAt one_ne_zero)
  have hd_Phi : DifferentiableAt ℝ (reducedAuxPhi eps u q s) z :=
    differentiableAt_twoForm (differentiableAt_const 0)
      ((diffAt_pderiv 2 hq (by norm_num)).fun_neg.fun_mul (hG1_2.differentiableAt (by norm_num)))
      ((hq.differentiableAt (by norm_num)).fun_mul (diffAt_pderiv 1 hG1_2 le_rfl))
  have hd_Eta := differentiableAt_reducedEta (lam := lam) (mu := mu) (eps := eps) hu hq hs hdux
  rw [extDeriv_congr_of_eventuallyEq (reducedCL_eventuallyEq_decomp hu hq hs hdux),
    extDeriv_fun_add (hd_can.fun_sub hd_Phi) hd_Eta]
  congr 1
  change extDeriv (canonicalCL u q (nonlocalCosym lam mu eps u s) - reducedAuxPhi eps u q s) z = _
  rw [TauCeti.extDeriv_sub hd_can hd_Phi, canonicalCL_nonlocalCosym_extDeriv hu4 hq hs]
  have hd_Phi_val : extDeriv (reducedAuxPhi eps u q s) z =
      (-dxy q z * coveringOp₁ eps u s z + q z * dxy (coveringOp₁ eps u s) z) • dtdxdy := by
    have hzero : (0 : Spacetime → ℝ) = fun _ ↦ 0 := rfl
    rw [reducedAuxPhi, hzero]
    simp only [dy_eq_pderiv, dx_eq_pderiv]
    rw [extDeriv_twoForm (differentiableAt_const 0)
      ((diffAt_pderiv 2 hq (by norm_num)).fun_neg.fun_mul (hG1_2.differentiableAt (by norm_num)))
      ((hq.differentiableAt (by norm_num)).fun_mul (diffAt_pderiv 1 hG1_2 le_rfl))]
    congr 1
    rw [dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv, pderiv_const,
      pderiv_mul (diffAt_pderiv 2 hq (by norm_num)).fun_neg
        (hG1_2.differentiableAt (by norm_num)), pderiv_neg,
      pderiv_mul (hq.differentiableAt (by norm_num)) (diffAt_pderiv 1 hG1_2 le_rfl)]
    simp only [← dx_eq_pderiv, ← dy_eq_pderiv, ← dxy_def, (dxy_eq_dy_dx hG1_2).symm]
    ring
  rw [hd_Phi_val, ← sub_smul]
  congr 1
  ring

end OffShellReduction

/-! ### 2. The Eight Reduced NCLs `\omega_1..\omega_8` and Green's Formulas -/

/-- The eight infinitesimal contact symmetry generators `\varphi_1, \dots, \varphi_8` indexed by
`Fin 8`. -/
def symPhiFamily (A : ℝ → ℝ) : Fin 8 → (Jet1 → ℝ) :=
  ![symPhi1, symPhi2, symPhi3, symPhi4, symPhi5, symPhi6 A, symPhi7 A, symPhi8 A]

theorem symPhiFamily_def (A : ℝ → ℝ) :
    symPhiFamily A =
      ![symPhi1, symPhi2, symPhi3, symPhi4, symPhi5, symPhi6 A, symPhi7 A, symPhi8 A] := rfl

/-- The reduced nonlocal conservation law 2-form `\omega_i` (`i : Fin 8` corresponding to
`\varphi_1, \dots, \varphi_8`). -/
def omegaNCL (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  reducedCL lam mu eps u (evalJet1 (symPhiFamily A i) u) s

theorem omegaNCL_def (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    omegaNCL i A lam mu eps u s = reducedCL lam mu eps u (evalJet1 (symPhiFamily A i) u) s := rfl

/-- Coefficient `P_i` multiplying `F[u]` in Green's formula for `d_h \omega_i`. -/
def omegaGreenP (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ)
    (z : Spacetime) : ℝ :=
  match i with
  | 0 => z 0 * reducedSt lam mu eps u s z - s z + (mu + 2 * eps) * z 0 * u z
  | 1 => reducedSt lam mu eps u s z - lam * z 1 * z 2 - (mu + 2 * eps) * u z
  | 2 => z 1 * dx s z - z 2 * reducedSy lam mu eps u s z
  | 3 => z 0 * (z 1 * dx s z - z 2 * reducedSy lam mu eps u s z) - (mu + 2 * eps) * z 0 * z 1 * z 2
  | 4 => 2 * s z + z 1 * dx s z + z 2 * reducedSy lam mu eps u s z -
      4 * lam * z 0 * z 1 * z 2 - 4 * (mu + 2 * eps) * z 0 * u z
  | 5 => A (z 0) * (dx s z - lam * z 0 * z 2) - (mu + 2 * eps) * z 0 * deriv A (z 0) * z 2
  | 6 => A (z 0) * (reducedSy lam mu eps u s z - lam * z 0 * z 1) +
      (mu + 2 * eps) * z 0 * deriv A (z 0) * z 1
  | 7 => -(mu + 2 * eps) * z 0 * A (z 0)

/-- Coefficient `Q_i` multiplying `G_1` in Green's formula for `d_h \omega_i` (identically zero
for `i = 7`, corresponding to `\varphi_8`). -/
def omegaGreenQ (i : Fin 8) (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  let q := evalJet1 (symPhiFamily A i) u
  match i with
  | 0 => dxy q z + z 0 * mainEqOp u z
  | 1 => dxy q z + mainEqOp u z
  | 2 => dxy q z
  | 3 => dxy q z
  | 4 => dxy q z
  | 5 => dxy q z
  | 6 => dxy q z
  | 7 => 0

/-- Coefficient `R_i` multiplying `G_2` in Green's formula for `d_h \omega_i`. -/
def omegaGreenR (i : Fin 8) (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  let q := evalJet1 (symPhiFamily A i) u
  match i with
  | 0 => q z + z 0 * (dx u z / dx (dxy u) z) * mainEqOp u z
  | 1 => q z + (dx u z / dx (dxy u) z) * mainEqOp u z
  | 2 => q z - (z 2 / dx (dxy u) z) * mainEqOp u z
  | 3 => q z - (z 0 * z 2 / dx (dxy u) z) * mainEqOp u z
  | 4 => q z + (z 2 / dx (dxy u) z) * mainEqOp u z
  | 5 => q z
  | 6 => q z + (A (z 0) / dx (dxy u) z) * mainEqOp u z
  | 7 => q z

/-- Exact divergence 2-form contribution transferring derivatives off `F[u]` in Green's formula
for `d_h \omega_i`. -/
def omegaDivForm (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  let p₀ := nonlocalCosym lam mu eps u s
  let F := mainEqOp u
  match i with
  | 0 => twoForm (fun w ↦ -w 0 * p₀ w * F w) 0 0
  | 1 => twoForm (fun w ↦ -p₀ w * F w) 0 0
  | 2 => twoForm 0 (fun w ↦ -w 1 * p₀ w * F w) (fun w ↦ w 2 * p₀ w * F w)
  | 3 => twoForm 0 (fun w ↦ -w 0 * w 1 * p₀ w * F w) (fun w ↦ w 0 * w 2 * p₀ w * F w)
  | 4 => twoForm 0 (fun w ↦ -w 1 * p₀ w * F w) (fun w ↦ -w 2 * p₀ w * F w)
  | 5 => twoForm 0 (fun w ↦ -A (w 0) * p₀ w * F w) 0
  | 6 => twoForm 0 0 (fun w ↦ -A (w 0) * p₀ w * F w)
  | 7 => twoForm 0 0 0

theorem omegaDivForm_def (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    omegaDivForm i A lam mu eps u s =
      let p₀ := nonlocalCosym lam mu eps u s
      let F := mainEqOp u
      match i with
      | 0 => twoForm (fun w ↦ -w 0 * p₀ w * F w) 0 0
      | 1 => twoForm (fun w ↦ -p₀ w * F w) 0 0
      | 2 => twoForm 0 (fun w ↦ -w 1 * p₀ w * F w) (fun w ↦ w 2 * p₀ w * F w)
      | 3 => twoForm 0 (fun w ↦ -w 0 * w 1 * p₀ w * F w) (fun w ↦ w 0 * w 2 * p₀ w * F w)
      | 4 => twoForm 0 (fun w ↦ -w 1 * p₀ w * F w) (fun w ↦ -w 2 * p₀ w * F w)
      | 5 => twoForm 0 (fun w ↦ -A (w 0) * p₀ w * F w) 0
      | 6 => twoForm 0 0 (fun w ↦ -A (w 0) * p₀ w * F w)
      | 7 => twoForm 0 0 0 := rfl

/-- Horizontal remainder 2-form `\eta_i` in Green's formula for `d_h \omega_i`. -/
def omegaEta (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  fun w ↦ reducedEta lam mu eps u (evalJet1 (symPhiFamily A i) u) s w +
    omegaDivForm i A lam mu eps u s w

theorem omegaEta_def (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    omegaEta i A lam mu eps u s =
      fun w ↦ reducedEta lam mu eps u (evalJet1 (symPhiFamily A i) u) s w +
        omegaDivForm i A lam mu eps u s w := rfl

/-- The coefficient `Q_8` (index `7`) vanishes identically off-shell for all `A, u`. -/
@[simp]
theorem omegaGreenQ_eight (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    omegaGreenQ 7 A u z = 0 := rfl

private lemma contDiffAt_evalJet1_symPhi (i : Fin 8) {A : ℝ → ℝ} {u : Spacetime → ℝ}
    {z : Spacetime} (hA : ContDiffAt ℝ 4 A (z 0)) (hu : ContDiffAt ℝ 5 u z) :
    ContDiffAt ℝ 3 (evalJet1 (symPhiFamily A i) u) z := by
  have hu4 : ContDiffAt ℝ 4 u z := hu.of_le (by norm_num)
  have hA3 : ContDiffAt ℝ 3 (fun w : Spacetime ↦ A (w 0)) z :=
    (hA.of_le (by norm_num)).comp z (contDiffAt_coord 0 z)
  have hAp3 : ContDiffAt ℝ 3 (fun w : Spacetime ↦ deriv A (w 0)) z :=
    ((hA.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const).comp z
      (contDiffAt_coord 0 z)
  fin_cases i
  · suffices ContDiffAt ℝ 3 (fun w ↦ -w 0 * dt u w - u w) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi1_def, jet1Lift_def]
    exact ((contDiffAt_coord 0 z).neg.mul (contDiffAt_pderiv hu4 (by norm_num))).sub
      (hu4.of_le (by norm_num))
  · suffices ContDiffAt ℝ 3 (fun w ↦ -dt u w) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi2_def, jet1Lift_def]
    exact (contDiffAt_pderiv hu4 (by norm_num)).neg
  · suffices ContDiffAt ℝ 3 (fun w ↦ -w 1 * dx u w + w 2 * dy u w) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi3_def, jet1Lift_def]
    exact ((contDiffAt_coord 1 z).neg.mul (contDiffAt_pderiv hu4 (by norm_num))).add
      ((contDiffAt_coord 2 z).mul (contDiffAt_pderiv hu4 (by norm_num)))
  · suffices ContDiffAt ℝ 3
        (fun w ↦ -w 0 * w 1 * dx u w + w 0 * w 2 * dy u w + w 1 * w 2) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi4_def, jet1Lift_def]
    exact ((((contDiffAt_coord 0 z).neg.mul (contDiffAt_coord 1 z)).mul
      (contDiffAt_pderiv hu4 (by norm_num))).add
      (((contDiffAt_coord 0 z).mul (contDiffAt_coord 2 z)).mul
        (contDiffAt_pderiv hu4 (by norm_num)))).add
      ((contDiffAt_coord 1 z).mul (contDiffAt_coord 2 z))
  · suffices ContDiffAt ℝ 3 (fun w ↦ -w 1 * dx u w - w 2 * dy u w + 2 * u w) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi5_def, jet1Lift_def]
    exact (((contDiffAt_coord 1 z).neg.mul (contDiffAt_pderiv hu4 (by norm_num))).sub
      ((contDiffAt_coord 2 z).mul (contDiffAt_pderiv hu4 (by norm_num)))).add
      (contDiffAt_const.mul (hu4.of_le (by norm_num)))
  · suffices ContDiffAt ℝ 3 (fun w ↦ -A (w 0) * dx u w + deriv A (w 0) * w 2) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi6_def, jet1Lift_def]
    exact (hA3.neg.mul (contDiffAt_pderiv hu4 (by norm_num))).add (hAp3.mul (contDiffAt_coord 2 z))
  · suffices ContDiffAt ℝ 3 (fun w ↦ -A (w 0) * dy u w - deriv A (w 0) * w 1) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi7_def, jet1Lift_def]
    exact (hA3.neg.mul (contDiffAt_pderiv hu4 (by norm_num))).sub (hAp3.mul (contDiffAt_coord 1 z))
  · suffices ContDiffAt ℝ 3 (fun w ↦ A (w 0)) z by
      convert this using 1
      ext w; simp [symPhiFamily_def, evalJet1_def, symPhi8_def, jet1Lift_def]
    exact hA3

private lemma diffAt_cosymShift {lam mu eps : ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) : DifferentiableAt ℝ (cosymShift lam mu eps u) z :=
  ((((differentiableAt_const lam).fun_mul (diffAt_coord 0 z)).fun_mul (diffAt_coord 1 z)).fun_mul
    (diffAt_coord 2 z)).fun_add
    (((differentiableAt_const (mu + 2 * eps)).fun_mul (diffAt_coord 0 z)).fun_mul hu)

private lemma dt_nonlocalCosym_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dt (nonlocalCosym lam mu eps u s) z =
      dt s z - lam * z 1 * z 2 - (mu + 2 * eps) * u z - (mu + 2 * eps) * z 0 * dt u z := by
  rw [show nonlocalCosym lam mu eps u s = fun w ↦ s w - cosymShift lam mu eps u w from
      funext fun w ↦ by rw [nonlocalCosym_def, cosymShift_def]; ring,
    dt_eq_pderiv, pderiv_sub hs (diffAt_cosymShift hu), pderiv_cosymShift_eq 0 hu]
  norm_num; ring

private lemma dx_nonlocalCosym_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dx (nonlocalCosym lam mu eps u s) z =
      dx s z - lam * z 0 * z 2 - (mu + 2 * eps) * z 0 * dx u z := by
  rw [show nonlocalCosym lam mu eps u s = fun w ↦ s w - cosymShift lam mu eps u w from
      funext fun w ↦ by rw [nonlocalCosym_def, cosymShift_def]; ring,
    dx_eq_pderiv, pderiv_sub hs (diffAt_cosymShift hu), pderiv_cosymShift_eq 1 hu]
  norm_num; ring

private lemma dy_nonlocalCosym_eq {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : DifferentiableAt ℝ u z) (hs : DifferentiableAt ℝ s z) :
    dy (nonlocalCosym lam mu eps u s) z =
      dy s z - lam * z 0 * z 1 - (mu + 2 * eps) * z 0 * dy u z := by
  rw [show nonlocalCosym lam mu eps u s = fun w ↦ s w - cosymShift lam mu eps u w from
      funext fun w ↦ by rw [nonlocalCosym_def, cosymShift_def]; ring,
    dy_eq_pderiv, pderiv_sub hs (diffAt_cosymShift hu), pderiv_cosymShift_eq 2 hu]
  norm_num; ring

private lemma dxy_symPhi8 {A : ℝ → ℝ} {u : Spacetime → ℝ} (z : Spacetime) :
    dxy (evalJet1 (symPhi8 A) u) z = 0 := by
  have hev : dy (evalJet1 (symPhi8 A) u) = fun _ ↦ 0 := by
    ext w
    by_cases h : DifferentiableAt ℝ (evalJet1 (symPhi8 A) u) w
    · have hcurve : HasDerivAt (fun r : ℝ ↦ w + r • basisVec 2) (basisVec 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec 2)).const_add w
      have hAt : HasFDerivAt (evalJet1 (symPhi8 A) u)
          (fderiv ℝ (evalJet1 (symPhi8 A) u) w) (w + (0 : ℝ) • basisVec 2) := by
        simpa using h.hasFDerivAt
      have hline := hAt.comp_hasDerivAt (0 : ℝ) hcurve
      have hconst : (evalJet1 (symPhi8 A) u ∘ fun r : ℝ ↦ w + r • basisVec 2) =
          fun _ ↦ A (w 0) := by
        ext r; simp [evalJet1_def, symPhi8_def, jet1Lift_def, basisVec_apply]
      rw [hconst] at hline
      exact hline.unique (hasDerivAt_const (0 : ℝ) (A (w 0)))
    · rw [dy_eq_pderiv, pderiv_def, fderiv_zero_of_not_differentiableAt h, zero_apply]
  rw [dxy_def, hev, dx_eq_pderiv, pderiv_const]

private lemma smul_dtdxdy_basis (c : ℝ) :
    (c • dtdxdy) ![basisVec 0, basisVec 1, basisVec 2] = c := by
  simp [dtdxdy_basis]

/-- **Green's formulas for `\omega_1..\omega_8`** (`Morozov_ncls_for_Euler_eq.tex`, lines 321–325):
for each `i : Fin 8`,
`d_h \omega_i = (P_i F + Q_i G_1 + R_i G_2)\, dt \wedge dx \wedge dy + d_h \eta_i`. -/
theorem omegaNCL_extDeriv (i : Fin 8) {A : ℝ → ℝ} {lam mu eps : ℝ}
    {u s : Spacetime → ℝ} {z : Spacetime} (hA : ContDiffAt ℝ 4 A (z 0))
    (hu : ContDiffAt ℝ 5 u z) (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    extDeriv (omegaNCL i A lam mu eps u s) z =
      (omegaGreenP i A lam mu eps u s z * mainEqOp u z +
          omegaGreenQ i A u z * coveringOp₁ eps u s z +
          omegaGreenR i A u z * coveringOp₂ lam mu eps u s z) • dtdxdy +
        extDeriv (omegaEta i A lam mu eps u s) z := by
  have hu4 : ContDiffAt ℝ 4 u z := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu0 : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hs0 : DifferentiableAt ℝ s z := hs.differentiableAt (by norm_num)
  have hp3 : ContDiffAt ℝ 3 (nonlocalCosym lam mu eps u s) z := contDiffAt_nonlocalCosym hu3 hs
  have hp0 : DifferentiableAt ℝ (nonlocalCosym lam mu eps u s) z :=
    hp3.differentiableAt (by norm_num)
  have hF2 : ContDiffAt ℝ 2 (mainEqOp u) z :=
    contDiffAt_dxy (contDiffAt_pderiv hu (m := 4) (by norm_num)) (by norm_num) |>.sub
      (contDiffAt_jacobi (hu.of_le (by norm_num)) (contDiffAt_dxy hu (m := 3) (by norm_num))
        (by norm_num))
  have hF0 : DifferentiableAt ℝ (mainEqOp u) z := hF2.differentiableAt (by norm_num)
  have hq3 := contDiffAt_evalJet1_symPhi i hA hu
  have hred := reducedCL_extDeriv (lam := lam) (mu := mu) (eps := eps) hu hq3 hs hdux
  have hd_eta := differentiableAt_reducedEta (lam := lam) (mu := mu) (eps := eps) hu hq3 hs hdux
  have hdy_s : dy s z =
      reducedSy lam mu eps u s z + coveringOp₂ lam mu eps u s z / dx (dxy u) z := by
    rw [reducedSy_def, coveringOp₂_def, jacobi_def]; field_simp [hdux]; ring
  have hdt_s : dt s z = reducedSt lam mu eps u s z + coveringOp₁ eps u s z +
      (dx u z / dx (dxy u) z) * coveringOp₂ lam mu eps u s z := by
    rw [reducedSt_def, coveringOp₁_def, jacobi_def, hdy_s]; ring
  have hd_div : DifferentiableAt ℝ (omegaDivForm i A lam mu eps u s) z := by
    have hA1 : DifferentiableAt ℝ (fun w : Spacetime ↦ A (w 0)) z :=
      (hA.differentiableAt (by norm_num)).comp z (diffAt_coord 0 z)
    fin_cases i <;> rw [omegaDivForm_def]
    · exact differentiableAt_twoForm
        (((diffAt_coord 0 z).fun_neg.fun_mul hp0).fun_mul hF0)
        (differentiableAt_const 0) (differentiableAt_const 0)
    · exact differentiableAt_twoForm
        (hp0.fun_neg.fun_mul hF0) (differentiableAt_const 0) (differentiableAt_const 0)
    · exact differentiableAt_twoForm (differentiableAt_const 0)
        (((diffAt_coord 1 z).fun_neg.fun_mul hp0).fun_mul hF0)
        (((diffAt_coord 2 z).fun_mul hp0).fun_mul hF0)
    · exact differentiableAt_twoForm (differentiableAt_const 0)
        ((((diffAt_coord 0 z).fun_neg.fun_mul (diffAt_coord 1 z)).fun_mul hp0).fun_mul hF0)
        ((((diffAt_coord 0 z).fun_mul (diffAt_coord 2 z)).fun_mul hp0).fun_mul hF0)
    · exact differentiableAt_twoForm (differentiableAt_const 0)
        (((diffAt_coord 1 z).fun_neg.fun_mul hp0).fun_mul hF0)
        (((diffAt_coord 2 z).fun_neg.fun_mul hp0).fun_mul hF0)
    · exact differentiableAt_twoForm (differentiableAt_const 0)
        ((hA1.fun_neg.fun_mul hp0).fun_mul hF0) (differentiableAt_const 0)
    · exact differentiableAt_twoForm (differentiableAt_const 0) (differentiableAt_const 0)
        ((hA1.fun_neg.fun_mul hp0).fun_mul hF0)
    · exact differentiableAt_twoForm (differentiableAt_const 0)
        (differentiableAt_const 0) (differentiableAt_const 0)
  rw [omegaNCL_def, omegaEta_def, extDeriv_fun_add hd_eta hd_div, hred]
  have hmain_eq :
      linMainOp u (evalJet1 (symPhiFamily A i) u) z * nonlocalCosym lam mu eps u s z -
          (mu + 2 * eps) * z 0 * evalJet1 (symPhiFamily A i) u z * mainEqOp u z +
          dxy (evalJet1 (symPhiFamily A i) u) z * coveringOp₁ eps u s z +
          evalJet1 (symPhiFamily A i) u z * coveringOp₂ lam mu eps u s z =
      (omegaGreenP i A lam mu eps u s z * mainEqOp u z +
          omegaGreenQ i A u z * coveringOp₁ eps u s z +
          omegaGreenR i A u z * coveringOp₂ lam mu eps u s z) +
        (extDeriv (omegaDivForm i A lam mu eps u s) z) ![basisVec 0, basisVec 1, basisVec 2] := by
    have hdx_d : DifferentiableAt ℝ (fun w ↦ A (w 0)) z :=
      (hA.differentiableAt (by norm_num)).comp z (diffAt_coord 0 z)
    have hp_dt := dt_nonlocalCosym_eq (lam := lam) (mu := mu) (eps := eps) hu0 hs0
    have hp_dx := dx_nonlocalCosym_eq (lam := lam) (mu := mu) (eps := eps) hu0 hs0
    have hp_dy := dy_nonlocalCosym_eq (lam := lam) (mu := mu) (eps := eps) hu0 hs0
    have hp_dt' : pderiv 0 (nonlocalCosym lam mu eps u s) z =
        pderiv 0 s z - lam * z 1 * z 2 - (mu + 2 * eps) * u z -
          (mu + 2 * eps) * z 0 * pderiv 0 u z := by
      rw [← dt_eq_pderiv, ← dt_eq_pderiv, ← dt_eq_pderiv]; exact hp_dt
    have hp_dx' : pderiv 1 (nonlocalCosym lam mu eps u s) z =
        pderiv 1 s z - lam * z 0 * z 2 - (mu + 2 * eps) * z 0 * pderiv 1 u z := by
      rw [← dx_eq_pderiv, ← dx_eq_pderiv, ← dx_eq_pderiv]; exact hp_dx
    have hp_dy' : pderiv 2 (nonlocalCosym lam mu eps u s) z =
        pderiv 2 s z - lam * z 0 * z 1 - (mu + 2 * eps) * z 0 * pderiv 2 u z := by
      rw [← dy_eq_pderiv, ← dy_eq_pderiv, ← dy_eq_pderiv]; exact hp_dy
    have hdy_s' : pderiv 2 s z =
        reducedSy lam mu eps u s z + coveringOp₂ lam mu eps u s z / pderiv 1 (dxy u) z := by
      rw [← dy_eq_pderiv, ← dx_eq_pderiv]; exact hdy_s
    have hdt_s' : pderiv 0 s z = reducedSt lam mu eps u s z + coveringOp₁ eps u s z +
        (pderiv 1 u z / pderiv 1 (dxy u) z) * coveringOp₂ lam mu eps u s z := by
      rw [← dt_eq_pderiv, ← dx_eq_pderiv, ← dx_eq_pderiv]; exact hdt_s
    have hAx : pderiv 1 (fun w : Spacetime ↦ A (w 0)) z = 0 := by
      change fderiv ℝ (A ∘ (ContinuousLinearMap.proj 0 : Spacetime →L[ℝ] ℝ)) z (basisVec 1) = 0
      rw [fderiv_comp z (hA.differentiableAt (by norm_num))
        (ContinuousLinearMap.proj 0 : Spacetime →L[ℝ] ℝ).differentiableAt]
      simp [basisVec_apply]
    have hAy : pderiv 2 (fun w : Spacetime ↦ A (w 0)) z = 0 := by
      change fderiv ℝ (A ∘ (ContinuousLinearMap.proj 0 : Spacetime →L[ℝ] ℝ)) z (basisVec 2) = 0
      rw [fderiv_comp z (hA.differentiableAt (by norm_num))
        (ContinuousLinearMap.proj 0 : Spacetime →L[ℝ] ℝ).differentiableAt]
      simp [basisVec_apply]
    have hzero : (0 : Spacetime → ℝ) = fun _ ↦ 0 := rfl
    fin_cases i <;>
      rw [omegaDivForm_def] <;>
      dsimp [symPhiFamily, omegaGreenP, omegaGreenQ, omegaGreenR] <;>
      rw [hzero]
    · rw [extDeriv_twoForm (((diffAt_coord 0 z).fun_neg.fun_mul hp0).fun_mul hF0)
        (differentiableAt_const 0) (differentiableAt_const 0), smul_dtdxdy_basis]
      simp only [dt_eq_pderiv, dx_eq_pderiv, pderiv_const]
      rw [pderiv_mul ((diffAt_coord 0 z).fun_neg.fun_mul hp0) hF0,
        pderiv_mul (diffAt_coord 0 z).fun_neg hp0, pderiv_neg, pderiv_coord,
        linMainOp_symPhi1 hu4, hp_dt', hdt_s',
        nonlocalCosym_def, evalJet1_def, symPhi1_def, jet1Lift_def]
      simp only [dt_eq_pderiv, dx_eq_pderiv]; dsimp; ring
    · rw [extDeriv_twoForm (hp0.fun_neg.fun_mul hF0)
        (differentiableAt_const 0) (differentiableAt_const 0), smul_dtdxdy_basis]
      simp only [dt_eq_pderiv, dx_eq_pderiv, pderiv_const]
      rw [pderiv_mul hp0.fun_neg hF0, pderiv_neg,
        linMainOp_symPhi2 hu4, hp_dt', hdt_s', evalJet1_def, symPhi2_def, jet1Lift_def]
      simp only [dt_eq_pderiv, dx_eq_pderiv]; dsimp; ring
    · rw [extDeriv_twoForm (differentiableAt_const 0)
        (((diffAt_coord 1 z).fun_neg.fun_mul hp0).fun_mul hF0)
        (((diffAt_coord 2 z).fun_mul hp0).fun_mul hF0), smul_dtdxdy_basis]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]
      rw [pderiv_mul ((diffAt_coord 1 z).fun_neg.fun_mul hp0) hF0,
        pderiv_mul (diffAt_coord 1 z).fun_neg hp0, pderiv_neg, pderiv_coord,
        pderiv_mul ((diffAt_coord 2 z).fun_mul hp0) hF0,
        pderiv_mul (diffAt_coord 2 z) hp0, pderiv_coord,
        linMainOp_symPhi3 hu4, hp_dx', hp_dy', hdy_s', evalJet1_def, symPhi3_def, jet1Lift_def]
      simp only [dx_eq_pderiv, dy_eq_pderiv]; dsimp; ring
    · rw [extDeriv_twoForm (differentiableAt_const 0)
        ((((diffAt_coord 0 z).fun_neg.fun_mul (diffAt_coord 1 z)).fun_mul hp0).fun_mul hF0)
        ((((diffAt_coord 0 z).fun_mul (diffAt_coord 2 z)).fun_mul hp0).fun_mul hF0),
        smul_dtdxdy_basis]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]
      rw [pderiv_mul (((diffAt_coord 0 z).fun_neg.fun_mul (diffAt_coord 1 z)).fun_mul hp0) hF0,
        pderiv_mul ((diffAt_coord 0 z).fun_neg.fun_mul (diffAt_coord 1 z)) hp0,
        pderiv_mul (diffAt_coord 0 z).fun_neg (diffAt_coord 1 z), pderiv_neg, pderiv_coord,
        pderiv_coord,
        pderiv_mul (((diffAt_coord 0 z).fun_mul (diffAt_coord 2 z)).fun_mul hp0) hF0,
        pderiv_mul ((diffAt_coord 0 z).fun_mul (diffAt_coord 2 z)) hp0,
        pderiv_mul (diffAt_coord 0 z) (diffAt_coord 2 z), pderiv_coord, pderiv_coord,
        linMainOp_symPhi4 hu4, hp_dx', hp_dy', hdy_s', evalJet1_def, symPhi4_def, jet1Lift_def]
      simp only [dx_eq_pderiv, dy_eq_pderiv]; dsimp; ring
    · rw [extDeriv_twoForm (differentiableAt_const 0)
        (((diffAt_coord 1 z).fun_neg.fun_mul hp0).fun_mul hF0)
        (((diffAt_coord 2 z).fun_neg.fun_mul hp0).fun_mul hF0), smul_dtdxdy_basis]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]
      rw [pderiv_mul ((diffAt_coord 1 z).fun_neg.fun_mul hp0) hF0,
        pderiv_mul (diffAt_coord 1 z).fun_neg hp0, pderiv_neg, pderiv_coord,
        pderiv_mul ((diffAt_coord 2 z).fun_neg.fun_mul hp0) hF0,
        pderiv_mul (diffAt_coord 2 z).fun_neg hp0, pderiv_neg, pderiv_coord,
        linMainOp_symPhi5 hu4, hp_dx', hp_dy', hdy_s', nonlocalCosym_def, evalJet1_def,
        symPhi5_def, jet1Lift_def]
      simp only [dx_eq_pderiv, dy_eq_pderiv]; dsimp; ring
    · rw [extDeriv_twoForm (differentiableAt_const 0)
        ((hdx_d.fun_neg.fun_mul hp0).fun_mul hF0) (differentiableAt_const 0), smul_dtdxdy_basis]
      simp only [dx_eq_pderiv, pderiv_const]
      rw [pderiv_mul (hdx_d.fun_neg.fun_mul hp0) hF0,
        pderiv_mul hdx_d.fun_neg hp0, pderiv_neg, hAx,
        linMainOp_symPhi6 hA hu4, hp_dx', evalJet1_def, symPhi6_def, jet1Lift_def]
      simp only [dx_eq_pderiv]; dsimp; ring
    · rw [extDeriv_twoForm (differentiableAt_const 0) (differentiableAt_const 0)
        ((hdx_d.fun_neg.fun_mul hp0).fun_mul hF0), smul_dtdxdy_basis]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]
      rw [pderiv_mul (hdx_d.fun_neg.fun_mul hp0) hF0,
        pderiv_mul hdx_d.fun_neg hp0, pderiv_neg, hAy,
        linMainOp_symPhi7 hA hu4, hp_dy', hdy_s', evalJet1_def, symPhi7_def, jet1Lift_def]
      simp only [dx_eq_pderiv, dy_eq_pderiv]; dsimp; ring
    · rw [extDeriv_twoForm (differentiableAt_const 0) (differentiableAt_const 0)
        (differentiableAt_const 0), smul_dtdxdy_basis]
      simp only [pderiv_const]
      rw [linMainOp_symPhi8 A u z, dxy_symPhi8 z, evalJet1_def, symPhi8_def, jet1Lift_def]
      dsimp; ring
  have hdiv_form : extDeriv (omegaDivForm i A lam mu eps u s) z =
      ((extDeriv (omegaDivForm i A lam mu eps u s) z) ![basisVec 0, basisVec 1, basisVec 2]) •
        dtdxdy :=
    alternating_fin3_eq_smul_dtdxdy _
  conv_rhs => rw [add_comm (extDeriv (reducedEta lam mu eps u _ s) z), ← add_assoc,
    hdiv_form, ← add_smul, ← hmain_eq]

/-- On any covering solution `(u, s)` on `U`, `omegaEta` vanishes pointwise. -/
theorem omegaEta_eq_zero_of_isCoveringSolutionOn {U : Set Spacetime} (i : Fin 8)
    (A : ℝ → ℝ) {lam mu eps : ℝ} {u s : Spacetime → ℝ}
    (h : IsCoveringSolutionOn U lam mu eps u s) :
    ∀ z ∈ U, omegaEta i A lam mu eps u s z = 0 := by
  rcases isCoveringSolutionOn_iff.mp h with ⟨⟨hU, _, hmain⟩, _, hcov⟩
  intro z hz
  have hdx2 : dx (coveringOp₂ lam mu eps u s) z = 0 := by
    rw [dx_eq_pderiv, pderiv_congrOn_of_isOpen hU (fun w hw ↦ (hcov w hw).2) hz, pderiv_const 0]
  rw [omegaEta_def, reducedEta_def]
  dsimp only
  rw [twoForm_def, reducedEtaCoeff_def, (hcov z hz).2, hdx2]
  have hdiv0 : omegaDivForm i A lam mu eps u s z = 0 := by
    rw [omegaDivForm_def]
    fin_cases i <;> simp [twoForm_def, hmain z hz]
  simp [hdiv0]

/-- On-shell closure of all eight reduced NCLs `\omega_1..\omega_8` on any covering solution
`(u, s)` with `u ∈ C^5(U)`, `A ∈ C^4`, and `\mathcal{D}(u_x) \neq 0` on `U`. -/
theorem omegaNCL_extDeriv_eq_zero_of_isCoveringSolutionOn {U : Set Spacetime} (i : Fin 8)
    {A : ℝ → ℝ} {lam mu eps : ℝ} {u s : Spacetime → ℝ}
    (h : IsCoveringSolutionOn U lam mu eps u s) (hA : ContDiffOn ℝ 4 A (Set.univ))
    (hu5 : ContDiffOn ℝ 5 u U) (hdux : ∀ z ∈ U, dx (dxy u) z ≠ 0) :
    ∀ z ∈ U, extDeriv (omegaNCL i A lam mu eps u s) z = 0 := by
  have heta0 := omegaEta_eq_zero_of_isCoveringSolutionOn i A h
  rcases isCoveringSolutionOn_iff.mp h with ⟨⟨hU, _, hmain⟩, hs4, hcov⟩
  intro z hz
  have hmem := hU.mem_nhds hz
  have heta_ev : omegaEta i A lam mu eps u s =ᶠ[𝓝 z]
      twoForm (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    filter_upwards [hmem] with w hw
    simp [heta0 w hw, twoForm_def]
  have hd_eta0 : extDeriv (omegaEta i A lam mu eps u s) z = 0 := by
    rw [extDeriv_congr_of_eventuallyEq heta_ev,
      extDeriv_twoForm (differentiableAt_const 0) (differentiableAt_const 0)
        (differentiableAt_const 0),
      dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const, pderiv_const]
    simp
  rw [omegaNCL_extDeriv i (hA.contDiffAt Filter.univ_mem) (hu5.contDiffAt hmem)
    ((hs4.contDiffAt hmem).of_le (by norm_num)) (hdux z hz),
    hmain z hz, (hcov z hz).1, (hcov z hz).2, hd_eta0]
  simp

/-! ### 3. Global Exponential Witness for Nonvanishing of `(P_i, Q_i, R_i)` -/

/-- Smooth exponential solution `u(t, x, y) = \exp(x + y - t) + y` of the rotated 2D Euler
equation `\mathcal{D}(u_t) = J(u, \mathcal{D}u)`. -/
def expWitnessU (z : Spacetime) : ℝ := Real.exp (z 1 + z 2 - z 0) + z 2

theorem expWitnessU_def (z : Spacetime) :
    expWitnessU z = Real.exp (z 1 + z 2 - z 0) + z 2 := rfl

/-- Smooth covering pseudopotential `s(t, x, y) = y + t \exp(x + y - t)` over `expWitnessU`
for `(\lambda, \mu, \varepsilon) = (0, 1, 0)`. -/
def expWitnessS (z : Spacetime) : ℝ := z 2 + z 0 * Real.exp (z 1 + z 2 - z 0)

theorem expWitnessS_def (z : Spacetime) :
    expWitnessS z = z 2 + z 0 * Real.exp (z 1 + z 2 - z 0) := rfl

private lemma pderiv_expArg (i : Fin 3) (z : Spacetime) :
    pderiv i (fun w : Spacetime ↦ Real.exp (w 1 + w 2 - w 0)) z =
      (![-1, 1, 1] : Fin 3 → ℝ) i * Real.exp (z 1 + z 2 - z 0) := by
  let L : Spacetime →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1 : Spacetime →L[ℝ] ℝ) +
      (ContinuousLinearMap.proj 2 : Spacetime →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj 0 : Spacetime →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun w : Spacetime ↦ w 1 + w 2 - w 0) L z := L.hasFDerivAt
  have hexp : HasFDerivAt (fun w : Spacetime ↦ Real.exp (w 1 + w 2 - w 0))
      (Real.exp (z 1 + z 2 - z 0) • L) z :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt z hL
  rw [pderiv_def, hexp.fderiv, _root_.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [L, basisVec_apply]

private lemma pderiv_expWitnessU :
    dt expWitnessU = (fun z ↦ -Real.exp (z 1 + z 2 - z 0)) ∧
      dx expWitnessU = (fun z ↦ Real.exp (z 1 + z 2 - z 0)) ∧
      dy expWitnessU = (fun z ↦ Real.exp (z 1 + z 2 - z 0) + 1) := by
  have he (z : Spacetime) : DifferentiableAt ℝ (fun w : Spacetime ↦ Real.exp (w 1 + w 2 - w 0)) z :=
    ((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z) |>.exp
  have hU : expWitnessU = fun w : Spacetime ↦ Real.exp (w 1 + w 2 - w 0) + w 2 :=
    funext expWitnessU_def
  refine ⟨?_, ?_, ?_⟩
  · ext z; rw [hU, dt_eq_pderiv, pderiv_add (he z) (diffAt_coord 2 z),
      pderiv_expArg, pderiv_coord]; norm_num
  · ext z; rw [hU, dx_eq_pderiv, pderiv_add (he z) (diffAt_coord 2 z),
      pderiv_expArg, pderiv_coord]; norm_num
  · ext z; rw [hU, dy_eq_pderiv, pderiv_add (he z) (diffAt_coord 2 z),
      pderiv_expArg, pderiv_coord]; norm_num

private lemma pderiv_expWitnessS :
    dt expWitnessS = (fun z ↦ (1 - z 0) * Real.exp (z 1 + z 2 - z 0)) ∧
      dx expWitnessS = (fun z ↦ z 0 * Real.exp (z 1 + z 2 - z 0)) ∧
      dy expWitnessS = (fun z ↦ 1 + z 0 * Real.exp (z 1 + z 2 - z 0)) := by
  have he (z : Spacetime) : DifferentiableAt ℝ (fun w : Spacetime ↦ Real.exp (w 1 + w 2 - w 0)) z :=
    ((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z) |>.exp
  have hS : expWitnessS = fun w : Spacetime ↦ w 2 + w 0 * Real.exp (w 1 + w 2 - w 0) :=
    funext expWitnessS_def
  refine ⟨?_, ?_, ?_⟩
  · ext z; rw [hS, dt_eq_pderiv,
      pderiv_add (diffAt_coord 2 z) ((diffAt_coord 0 z).fun_mul (he z)),
      pderiv_mul (diffAt_coord 0 z) (he z), pderiv_coord, pderiv_coord, pderiv_expArg]; norm_num;
      ring
  · ext z; rw [hS, dx_eq_pderiv,
      pderiv_add (diffAt_coord 2 z) ((diffAt_coord 0 z).fun_mul (he z)),
      pderiv_mul (diffAt_coord 0 z) (he z), pderiv_coord, pderiv_coord, pderiv_expArg]; norm_num
  · ext z; rw [hS, dy_eq_pderiv,
      pderiv_add (diffAt_coord 2 z) ((diffAt_coord 0 z).fun_mul (he z)),
      pderiv_mul (diffAt_coord 0 z) (he z), pderiv_coord, pderiv_coord, pderiv_expArg]; norm_num

private lemma dxy_expArg_eq :
    dxy (fun z : Spacetime ↦ Real.exp (z 1 + z 2 - z 0)) =
      fun z ↦ Real.exp (z 1 + z 2 - z 0) := by
  ext z
  rw [dxy_def, show dy (fun w : Spacetime ↦ Real.exp (w 1 + w 2 - w 0)) =
      fun w ↦ Real.exp (w 1 + w 2 - w 0) from funext fun w ↦ by
    rw [dy_eq_pderiv, pderiv_expArg]; norm_num, dx_eq_pderiv, pderiv_expArg]
  norm_num

/-- **Nonzero coefficient witness** (`Morozov_ncls_for_Euler_eq.tex`, lines 324–325):
`(expWitnessU, expWitnessS)` is a global `C^\infty` covering solution on `\mathbb{R}^3` for
`(\lambda, \mu, \varepsilon) = (0, 1, 0)` with `\mathcal{D}(u_x) \neq 0` everywhere, on which
`Q_8 = 0` identically while all 23 remaining coefficients `P_1..P_8`, `Q_1..Q_7`, and `R_1..R_8`
are nonzero at `z = ![2, 0, 1]` for `A = fun _ ↦ 1`. -/
theorem omegaNCL_coefficients_witness :
    let z : Spacetime := ![2, 0, 1]
    let A : ℝ → ℝ := fun _ ↦ 1
    IsCoveringSolutionOn Set.univ 0 1 0 expWitnessU expWitnessS ∧
      ContDiff ℝ ∞ expWitnessU ∧
      (∀ w : Spacetime, dx (dxy expWitnessU) w ≠ 0) ∧
      (∀ i : Fin 8, omegaGreenP i A 0 1 0 expWitnessU expWitnessS z ≠ 0) ∧
      (∀ i : Fin 8, i ≠ 7 → omegaGreenQ i A expWitnessU z ≠ 0) ∧
      (∀ w : Spacetime, omegaGreenQ 7 A expWitnessU w = 0) ∧
      (∀ i : Fin 8, omegaGreenR i A expWitnessU z ≠ 0) := by
  intro z A
  rcases pderiv_expWitnessU with ⟨hdt_u, hdx_u, hdy_u⟩
  rcases pderiv_expWitnessS with ⟨hdt_s, hdx_s, hdy_s⟩
  have hdu : dxy expWitnessU = fun w ↦ Real.exp (w 1 + w 2 - w 0) := by
    ext w
    rw [dxy_def, hdy_u, dx_eq_pderiv, pderiv_add
      (((diffAt_coord 1 w).fun_add (diffAt_coord 2 w)).fun_sub (diffAt_coord 0 w)).exp
      (differentiableAt_const 1), pderiv_expArg, pderiv_const]
    norm_num
  have hdu_x : dx (dxy expWitnessU) = fun w ↦ Real.exp (w 1 + w 2 - w 0) := by
    ext w; rw [hdu, dx_eq_pderiv, pderiv_expArg]; norm_num
  have hdu_y : dy (dxy expWitnessU) = fun w ↦ Real.exp (w 1 + w 2 - w 0) := by
    ext w; rw [hdu, dy_eq_pderiv, pderiv_expArg]; norm_num
  have hdu_t : dxy (dt expWitnessU) = fun w ↦ -Real.exp (w 1 + w 2 - w 0) := by
    ext w
    rw [hdt_u, dxy_def, show dy (fun v : Spacetime ↦ -Real.exp (v 1 + v 2 - v 0)) =
        fun v ↦ -Real.exp (v 1 + v 2 - v 0) from funext fun v ↦ by
      rw [dy_eq_pderiv, pderiv_neg, pderiv_expArg]; norm_num,
      dx_eq_pderiv, pderiv_neg, pderiv_expArg]
    norm_num
  have hu_inf : ContDiff ℝ ∞ expWitnessU := by
    rw [show expWitnessU = fun w : Spacetime ↦ Real.exp (w 1 + w 2 - w 0) + w 2 from
      funext expWitnessU_def]
    exact (((contDiff_coord 1 (n := ∞)).add (contDiff_coord 2)).sub (contDiff_coord 0)).exp.add
      (contDiff_coord 2)
  have hs_inf : ContDiff ℝ ∞ expWitnessS := by
    rw [show expWitnessS = fun w : Spacetime ↦ w 2 + w 0 * Real.exp (w 1 + w 2 - w 0) from
      funext expWitnessS_def]
    exact (contDiff_coord 2 (n := ∞)).add ((contDiff_coord 0).mul
      ((((contDiff_coord 1).add (contDiff_coord 2)).sub (contDiff_coord 0)).exp))
  have hF_zero : ∀ w, mainEqOp expWitnessU w = 0 := fun w ↦ by
    rw [mainEqOp_def, hdu_t, jacobi_def, hdx_u, hdy_u, hdu_x, hdu_y]; ring
  have hcov : IsCoveringSolutionOn Set.univ 0 1 0 expWitnessU expWitnessS := by
    refine isCoveringSolutionOn_iff.mpr
      ⟨isMainEqSolutionOn_iff.mpr ⟨isOpen_univ, (hu_inf.of_le (by simp)).contDiffOn,
        fun w _ ↦ hF_zero w⟩,
      (hs_inf.of_le (by simp)).contDiffOn, fun w _ ↦ ⟨?_, ?_⟩⟩
    · rw [coveringOp₁_def, jacobi_def, hdt_s, hdx_u, hdy_u, hdx_s, hdy_s]; ring
    · rw [coveringOp₂_def, jacobi_def, hdu_x, hdu_y, hdu, hdx_s, hdy_s]; ring
  have hdux_ne : ∀ w : Spacetime, dx (dxy expWitnessU) w ≠ 0 := fun w ↦ by
    rw [hdu_x]; exact (Real.exp_pos _).ne'
  have hz_arg : z 1 + z 2 - z 0 = -1 := by simp [z]; norm_num
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have h2e_lt_one : 2 * Real.exp (-1) < 1 := by
    have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
    rw [Real.exp_neg 1, show 2 * (Real.exp 1)⁻¹ = 2 / Real.exp 1 from by ring]
    exact (div_lt_one (Real.exp_pos 1)).mpr hgt
  have hredSy_z : reducedSy 0 1 0 expWitnessU expWitnessS z = 1 + 2 * Real.exp (-1) := by
    rw [reducedSy_def, hdu_x, hdu_y, hdu, hdx_s]
    dsimp only
    rw [hz_arg]
    have hne : Real.exp (-1) ≠ 0 := he_pos.ne'
    dsimp [z]; field_simp [hne]; ring
  have hredSt_z : reducedSt 0 1 0 expWitnessU expWitnessS z = -Real.exp (-1) := by
    rw [reducedSt_def, hdx_u, hdy_u, hdx_s, hredSy_z]
    dsimp only
    rw [hz_arg]
    dsimp [z]; ring
  have hq0_dxy : dxy (evalJet1 symPhi1 expWitnessU) z = Real.exp (-1) := by
    have heq : evalJet1 symPhi1 expWitnessU = fun w ↦ w 0 * Real.exp (w 1 + w 2 - w 0) -
        Real.exp (w 1 + w 2 - w 0) - w 2 := by
      ext w
      rw [evalJet1_def, symPhi1_def, jet1Lift_def, hdt_u, expWitnessU_def]
      dsimp; ring
    have hdy_q : dy (evalJet1 symPhi1 expWitnessU) = fun w ↦
        (w 0 - 1) * Real.exp (w 1 + w 2 - w 0) - 1 := by
      ext w
      have hed := (((diffAt_coord 1 w).fun_add (diffAt_coord 2 w)).fun_sub
        (diffAt_coord 0 w)).exp
      rw [heq, dy_eq_pderiv, pderiv_sub (((diffAt_coord 0 w).fun_mul hed).fun_sub hed)
        (diffAt_coord 2 w), pderiv_sub ((diffAt_coord 0 w).fun_mul hed) hed,
        pderiv_mul (diffAt_coord 0 w) hed, pderiv_coord, pderiv_coord, pderiv_expArg]
      norm_num; ring
    rw [dxy_def, hdy_q, dx_eq_pderiv, pderiv_sub
      (((diffAt_coord 0 z).fun_sub (differentiableAt_const 1)).fun_mul
        ((((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z)).exp))
      (differentiableAt_const 1),
      pderiv_mul ((diffAt_coord 0 z).fun_sub (differentiableAt_const 1))
        ((((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z)).exp),
      pderiv_sub (diffAt_coord 0 z) (differentiableAt_const 1), pderiv_coord, pderiv_const,
      pderiv_expArg, hz_arg]
    dsimp [z]; norm_num
  have hq1_dxy : dxy (evalJet1 symPhi2 expWitnessU) z = Real.exp (-1) := by
    have heq : evalJet1 symPhi2 expWitnessU = fun w ↦ Real.exp (w 1 + w 2 - w 0) := by
      ext w; rw [evalJet1_def, symPhi2_def, jet1Lift_def, hdt_u]; dsimp; ring
    rw [heq, dxy_expArg_eq]
    dsimp only
    rw [hz_arg]
  have hq2_dxy : dxy (evalJet1 symPhi3 expWitnessU) z = Real.exp (-1) := by
    have heq : evalJet1 symPhi3 expWitnessU = fun w ↦
        (w 2 - w 1) * Real.exp (w 1 + w 2 - w 0) + w 2 := by
      ext w; rw [evalJet1_def, symPhi3_def, jet1Lift_def, hdx_u, hdy_u]; dsimp; ring
    have hdy_q : dy (evalJet1 symPhi3 expWitnessU) = fun w ↦
        (w 2 - w 1 + 1) * Real.exp (w 1 + w 2 - w 0) + 1 := by
      ext w
      have hed := (((diffAt_coord 1 w).fun_add (diffAt_coord 2 w)).fun_sub
        (diffAt_coord 0 w)).exp
      rw [heq, dy_eq_pderiv, pderiv_add (((diffAt_coord 2 w).fun_sub (diffAt_coord 1 w)).fun_mul
      hed)
        (diffAt_coord 2 w), pderiv_mul ((diffAt_coord 2 w).fun_sub (diffAt_coord 1 w)) hed,
        pderiv_sub (diffAt_coord 2 w) (diffAt_coord 1 w), pderiv_coord, pderiv_coord,
        pderiv_expArg]
      norm_num; ring
    rw [dxy_def, hdy_q, dx_eq_pderiv, pderiv_add
      ((((diffAt_coord 2 z).fun_sub (diffAt_coord 1 z)).fun_add (differentiableAt_const 1)).fun_mul
        ((((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z)).exp))
      (differentiableAt_const 1),
      pderiv_mul (((diffAt_coord 2 z).fun_sub (diffAt_coord 1 z)).fun_add (differentiableAt_const
      1))
        ((((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z)).exp),
      pderiv_add ((diffAt_coord 2 z).fun_sub (diffAt_coord 1 z)) (differentiableAt_const 1),
      pderiv_sub (diffAt_coord 2 z) (diffAt_coord 1 z), pderiv_coord, pderiv_coord, pderiv_const,
      pderiv_expArg, hz_arg]
    dsimp [z]; norm_num; ring
  have hq3_dxy : dxy (evalJet1 symPhi4 expWitnessU) z = 2 * Real.exp (-1) + 1 := by
    have heq : evalJet1 symPhi4 expWitnessU = fun w ↦
        w 0 * ((w 2 - w 1) * Real.exp (w 1 + w 2 - w 0) + w 2) + w 1 * w 2 := by
      ext w; rw [evalJet1_def, symPhi4_def, jet1Lift_def, hdx_u, hdy_u]; dsimp; ring
    have hdy_q : dy (evalJet1 symPhi4 expWitnessU) = fun w ↦
        w 0 * ((w 2 - w 1 + 1) * Real.exp (w 1 + w 2 - w 0) + 1) + w 1 := by
      ext w
      have hed := (((diffAt_coord 1 w).fun_add (diffAt_coord 2 w)).fun_sub
        (diffAt_coord 0 w)).exp
      rw [heq, dy_eq_pderiv, pderiv_add ((diffAt_coord 0 w).fun_mul
          ((((diffAt_coord 2 w).fun_sub (diffAt_coord 1 w)).fun_mul hed).fun_add (diffAt_coord 2
          w)))
        ((diffAt_coord 1 w).fun_mul (diffAt_coord 2 w)),
        pderiv_mul (diffAt_coord 0 w)
          ((((diffAt_coord 2 w).fun_sub (diffAt_coord 1 w)).fun_mul hed).fun_add (diffAt_coord 2
          w)),
        pderiv_add (((diffAt_coord 2 w).fun_sub (diffAt_coord 1 w)).fun_mul hed) (diffAt_coord 2 w),
        pderiv_mul ((diffAt_coord 2 w).fun_sub (diffAt_coord 1 w)) hed,
        pderiv_sub (diffAt_coord 2 w) (diffAt_coord 1 w),
        pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w)]
      simp only [pderiv_coord, pderiv_expArg, Fin.reduceEq, ite_true, ite_false,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hd_sub := (((diffAt_coord 2 z).fun_sub (diffAt_coord 1 z)).fun_add
      (differentiableAt_const 1)).fun_mul
      ((((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z)).exp)
    rw [dxy_def, hdy_q, dx_eq_pderiv,
      pderiv_add ((diffAt_coord 0 z).fun_mul (hd_sub.fun_add (differentiableAt_const 1)))
        (diffAt_coord 1 z),
      pderiv_mul (diffAt_coord 0 z) (hd_sub.fun_add (differentiableAt_const 1)),
      pderiv_add hd_sub (differentiableAt_const 1),
      pderiv_mul (((diffAt_coord 2 z).fun_sub (diffAt_coord 1 z)).fun_add (differentiableAt_const
      1))
        ((((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub (diffAt_coord 0 z)).exp),
      pderiv_add ((diffAt_coord 2 z).fun_sub (diffAt_coord 1 z)) (differentiableAt_const 1),
      pderiv_sub (diffAt_coord 2 z) (diffAt_coord 1 z)]
    simp only [pderiv_coord, pderiv_const, pderiv_expArg]
    rw [hz_arg]; dsimp [z]; norm_num only; ring
  have hq4_dxy : dxy (evalJet1 symPhi5 expWitnessU) z = -Real.exp (-1) := by
    have heq : evalJet1 symPhi5 expWitnessU = fun w ↦
        (2 - w 1 - w 2) * Real.exp (w 1 + w 2 - w 0) + w 2 := by
      ext w
      rw [evalJet1_def, symPhi5_def, jet1Lift_def, hdx_u, hdy_u, expWitnessU_def]
      dsimp; ring
    have hdy_q : dy (evalJet1 symPhi5 expWitnessU) = fun w ↦
        (1 - w 1 - w 2) * Real.exp (w 1 + w 2 - w 0) + 1 := by
      ext w
      have hed := (((diffAt_coord 1 w).fun_add (diffAt_coord 2 w)).fun_sub
        (diffAt_coord 0 w)).exp
      rw [heq, dy_eq_pderiv, pderiv_add
          ((((differentiableAt_const 2).fun_sub (diffAt_coord 1 w)).fun_sub
            (diffAt_coord 2 w)).fun_mul hed) (diffAt_coord 2 w),
        pderiv_mul (((differentiableAt_const 2).fun_sub (diffAt_coord 1 w)).fun_sub
          (diffAt_coord 2 w)) hed,
        pderiv_sub ((differentiableAt_const 2).fun_sub (diffAt_coord 1 w)) (diffAt_coord 2 w),
        pderiv_sub (differentiableAt_const 2) (diffAt_coord 1 w),
        pderiv_coord, pderiv_coord, pderiv_const, pderiv_expArg]
      norm_num; ring
    have hed := (((diffAt_coord 1 z).fun_add (diffAt_coord 2 z)).fun_sub
      (diffAt_coord 0 z)).exp
    rw [dxy_def, hdy_q, dx_eq_pderiv, pderiv_add
        ((((differentiableAt_const 1).fun_sub (diffAt_coord 1 z)).fun_sub
          (diffAt_coord 2 z)).fun_mul hed) (differentiableAt_const 1),
      pderiv_mul (((differentiableAt_const 1).fun_sub (diffAt_coord 1 z)).fun_sub
        (diffAt_coord 2 z)) hed,
      pderiv_sub ((differentiableAt_const 1).fun_sub (diffAt_coord 1 z)) (diffAt_coord 2 z),
      pderiv_sub (differentiableAt_const 1) (diffAt_coord 1 z),
      pderiv_coord, pderiv_coord, pderiv_const, pderiv_expArg, hz_arg]
    dsimp [z]; norm_num
  have hq5_dxy : dxy (evalJet1 (symPhi6 A) expWitnessU) z = -Real.exp (-1) := by
    have heq : evalJet1 (symPhi6 A) expWitnessU = fun w ↦ -Real.exp (w 1 + w 2 - w 0) := by
      ext w; rw [evalJet1_def, symPhi6_def, jet1Lift_def, hdx_u]
      dsimp [A]; rw [deriv_const]; ring
    rw [heq, dxy_def, show dy (fun w : Spacetime ↦ -Real.exp (w 1 + w 2 - w 0)) =
        fun w ↦ -Real.exp (w 1 + w 2 - w 0) from funext fun w ↦ by
      rw [dy_eq_pderiv, pderiv_neg, pderiv_expArg]; norm_num,
      dx_eq_pderiv, pderiv_neg, pderiv_expArg, hz_arg]
    norm_num
  have hq6_dxy : dxy (evalJet1 (symPhi7 A) expWitnessU) z = -Real.exp (-1) := by
    have heq : evalJet1 (symPhi7 A) expWitnessU = fun w ↦ -Real.exp (w 1 + w 2 - w 0) - 1 := by
      ext w; rw [evalJet1_def, symPhi7_def, jet1Lift_def, hdy_u]
      dsimp [A]; rw [deriv_const]; ring
    rw [heq, dxy_def, show dy (fun w : Spacetime ↦ -Real.exp (w 1 + w 2 - w 0) - 1) =
        fun w ↦ -Real.exp (w 1 + w 2 - w 0) from funext fun w ↦ by
      rw [dy_eq_pderiv, pderiv_sub (((diffAt_coord 1 w).fun_add (diffAt_coord 2 w)).fun_sub
        (diffAt_coord 0 w)).exp.fun_neg (differentiableAt_const 1), pderiv_neg, pderiv_expArg,
        pderiv_const]
      norm_num, dx_eq_pderiv, pderiv_neg, pderiv_expArg, hz_arg]
    norm_num
  have hderivA : deriv A = fun _ ↦ 0 := by ext x; exact deriv_const x (1 : ℝ)
  refine ⟨hcov, hu_inf, hdux_ne, ?_, ?_, fun w ↦ rfl, ?_⟩
  · intro i
    fin_cases i <;>
      dsimp [omegaGreenP] <;>
      (try simp only [expWitnessS_def, expWitnessU_def, hredSt_z, hredSy_z, hdx_s, hz_arg,
        hderivA]) <;>
      dsimp [z, A] <;> norm_num <;> linarith
  · intro i hi
    fin_cases i
    · dsimp [omegaGreenQ]; simp [symPhiFamily_def, hq0_dxy, hF_zero z]
    · dsimp [omegaGreenQ]; simp [symPhiFamily_def, hq1_dxy, hF_zero z]
    · dsimp [omegaGreenQ]; simp [symPhiFamily_def, hq2_dxy]
    · dsimp [omegaGreenQ]; simp [symPhiFamily_def, hq3_dxy]; linarith
    · dsimp [omegaGreenQ]; simp [symPhiFamily_def, hq4_dxy]
    · dsimp [omegaGreenQ]; simp [symPhiFamily_def, hq5_dxy]
    · dsimp [omegaGreenQ]; simp [symPhiFamily_def, hq6_dxy]
    · exact absurd rfl hi
  · intro i
    fin_cases i
    · dsimp [omegaGreenR]
      simp [symPhiFamily_def, hF_zero z, evalJet1_def, symPhi1_def, jet1Lift_def, hdt_u, hdx_u,
        hdy_u, expWitnessU_def, z]; norm_num; linarith
    · dsimp [omegaGreenR]
      simp [symPhiFamily_def, hF_zero z, evalJet1_def, symPhi2_def, jet1Lift_def, hdt_u, hdx_u,
        hdy_u, expWitnessU_def, z]
    · dsimp [omegaGreenR]
      simp [symPhiFamily_def, hF_zero z, evalJet1_def, symPhi3_def, jet1Lift_def, hdt_u, hdx_u,
        hdy_u, expWitnessU_def, z]; norm_num; linarith
    · dsimp [omegaGreenR]
      simp [symPhiFamily_def, hF_zero z, evalJet1_def, symPhi4_def, jet1Lift_def, hdt_u, hdx_u,
        hdy_u, expWitnessU_def, z]; norm_num; linarith
    · dsimp [omegaGreenR]
      simp [symPhiFamily_def, hF_zero z, evalJet1_def, symPhi5_def, jet1Lift_def, hdt_u, hdx_u,
        hdy_u, expWitnessU_def, z]; norm_num; linarith
    · dsimp [omegaGreenR]
      rw [symPhiFamily_def, evalJet1_def]; dsimp [z, A]
      rw [symPhi6_def, jet1Lift_def, hdt_u, hdx_u, hdy_u, expWitnessU_def]; dsimp; norm_num
    · dsimp [omegaGreenR]
      rw [symPhiFamily_def, hF_zero z, evalJet1_def]; dsimp [z, A]
      rw [symPhi7_def, jet1Lift_def, hdt_u, hdx_u, hdy_u, expWitnessU_def]
      dsimp; norm_num; linarith
    · dsimp [omegaGreenR]
      rw [symPhiFamily_def, evalJet1_def]; dsimp [z, A]
      rw [symPhi8_def]; norm_num

/-! ### 4. Bridges to Examples 1 and 2 -/

/-- Exact bridge relating Example 1 (`ex1NCL`, `\omega_2`) to `reducedCL` evaluated at
`q = ex1Generator u`: off-shell they differ solely by `-(1/2) x p_0 F[u]` in `dy \wedge dt`, and
along any solution of `mainEqOp u = 0` with `\mathcal{D}(u_x) \neq 0` they coincide identically. -/
theorem ex1NCL_eq_reducedCL_of_mainEqOp {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 3 s z) (hdux : dx (dxy u) z ≠ 0) :
    ex1NCL lam mu eps u s z =
      reducedCL lam mu eps u (ex1Generator u) s z +
        twoForm 0 (fun w ↦ -(1 / 2 : ℝ) * w 1 * nonlocalCosym lam mu eps u s w * mainEqOp u w) 0
          z := by
  have hq3 : ContDiffAt ℝ 3 (ex1Generator u) z :=
    (hu.of_le (by norm_num)).sub ((contDiffAt_coord 1 z).mul (contDiffAt_pderiv hu (by norm_num)))
  rw [ex1NCL_def, reducedCL_def, twoForm_def, twoForm_def, twoForm_def,
    ex1K1_eq_canonicalK1_sub hu hs hdux, ex1K2_eq_canonicalK2_sub hu hs,
    reducedK₁_eq_canonicalK₁_add hu hq3 hs hdux, reducedK₂_eq_canonicalK₂_sub hu hq3 hs,
    reducedEtaCoeff_def, dxy_ex1Generator (hu.of_le (by norm_num))]
  simp only [Pi.zero_apply, zero_smul, zero_add, add_zero]
  module

private lemma dt_ex2Generator_at {A : ℝ → ℝ} {z : Spacetime} (hA : DifferentiableAt ℝ A (z 0)) :
    dt (ex2Generator A) z = deriv A (z 0) := by
  let proj0 : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have heq : ex2Generator A = A ∘ proj0 := rfl
  rw [dt_eq_pderiv, pderiv_def, heq, fderiv_comp z hA proj0.differentiableAt, proj0.fderiv,
    ContinuousLinearMap.comp_apply]
  have hp0 : proj0 (basisVec 0) = 1 := by simp [proj0, basisVec_apply]
  rw [hp0]; rfl

private lemma pderiv_spatial_ex2Generator_at {A : ℝ → ℝ} (z : Spacetime) {i : Fin 3} (hi : i ≠ 0) :
    pderiv i (ex2Generator A) z = 0 := by
  by_cases h : DifferentiableAt ℝ (ex2Generator A) z
  · have hcurve : HasDerivAt (fun r : ℝ ↦ z + r • basisVec i) (basisVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add z
    have hAt : HasFDerivAt (ex2Generator A) (fderiv ℝ (ex2Generator A) z)
        (z + (0 : ℝ) • basisVec i) := by simpa using h.hasFDerivAt
    have hline := hAt.comp_hasDerivAt (0 : ℝ) hcurve
    have hconst : (ex2Generator A ∘ fun r : ℝ ↦ z + r • basisVec i) = fun _ ↦ A (z 0) := by
      ext r; simp [ex2Generator_def, basisVec_apply, hi.symm]
    rw [hconst] at hline
    rw [pderiv_def]; exact hline.unique (hasDerivAt_const (0 : ℝ) (A (z 0)))
  · rw [pderiv_def, fderiv_zero_of_not_differentiableAt h, zero_apply]

private lemma ex2_pderiv_dt_mul_p {A : ℝ → ℝ} {p : Spacetime → ℝ} {z : Spacetime}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hp : DifferentiableAt ℝ p z) {i : Fin 3} (hi : i ≠ 0) :
    pderiv i (fun w ↦ dt (ex2Generator A) w * p w) z = deriv A (z 0) * pderiv i p z := by
  have hdt_ev : dt (ex2Generator A) =ᶠ[𝓝 z] fun w ↦ deriv A (w 0) := by
    filter_upwards [(diffAt_coord 0 z).continuousAt.eventually (hA.eventually (by simp))] with w hw
    exact dt_ex2Generator_at (hw.differentiableAt (by norm_num))
  have hev : (fun w ↦ dt (ex2Generator A) w * p w) =ᶠ[𝓝 z] fun w ↦ deriv A (w 0) * p w :=
    hdt_ev.mono fun w hw ↦ congrArg (· * p w) hw
  have hderivA_diff : DifferentiableAt ℝ (deriv A) (z 0) :=
    ((hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hAp : DifferentiableAt ℝ (fun w : Spacetime ↦ deriv A (w 0)) z := by
    change DifferentiableAt ℝ (deriv A ∘ fun w : Spacetime ↦ w 0) z
    exact hderivA_diff.comp z (diffAt_coord 0 z)
  have hAp_sp : pderiv i (fun w : Spacetime ↦ deriv A (w 0)) z = 0 := by
    have heq : (fun w : Spacetime ↦ deriv A (w 0)) = ex2Generator (deriv A) := rfl
    rw [heq]
    exact pderiv_spatial_ex2Generator_at z hi
  rw [pderiv_congr_of_eventuallyEq hev, pderiv_mul hAp hp, hAp_sp, zero_mul, zero_add]

/-- Exact identity identifying Example 2 (`ex2NCL`, `\omega_6`) with `reducedCL` evaluated at the
time-only symmetry generator `q = ex2Generator A`. -/
theorem ex2NCL_eq_reducedCL {lam mu eps : ℝ} {A : ℝ → ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 3 s z) (hA : ContDiffAt ℝ 2 A (z 0))
    (hdux : dx (dxy u) z ≠ 0) :
    ex2NCL lam mu eps A u s z = reducedCL lam mu eps u (ex2Generator A) s z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hsh3 : ContDiffAt ℝ 3 (cosymShift lam mu eps u) z := contDiffAt_cosymShift hu3
  have hp0 : ContDiffAt ℝ 3 (nonlocalCosym lam mu eps u s) z := contDiffAt_nonlocalCosym hu3 hs
  have hp0d : DifferentiableAt ℝ (nonlocalCosym lam mu eps u s) z :=
    hp0.differentiableAt (by norm_num)
  have hsh0 : DifferentiableAt ℝ (cosymShift lam mu eps u) z :=
    hsh3.differentiableAt (by norm_num)
  have hqx : dx (ex2Generator A) z = 0 := pderiv_spatial_ex2Generator_at z (by decide)
  have hqy : dy (ex2Generator A) z = 0 := pderiv_spatial_ex2Generator_at z (by decide)
  have hqdt : dt (ex2Generator A) z = deriv A (z 0) :=
    dt_ex2Generator_at (hA.differentiableAt (by norm_num))
  have hq_dy_dt : dy (dt (ex2Generator A)) z = 0 := by
    have hdt_ev : dt (ex2Generator A) =ᶠ[𝓝 z] ex2Generator (deriv A) := by
      filter_upwards [(diffAt_coord 0 z).continuousAt.eventually (hA.eventually (by simp))]
        with w hw
      exact dt_ex2Generator_at (hw.differentiableAt (by norm_num))
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdt_ev]
    exact pderiv_spatial_ex2Generator_at z (by decide)
  have hq_dx_dt : dx (dt (ex2Generator A)) z = 0 := by
    have hdt_ev : dt (ex2Generator A) =ᶠ[𝓝 z] ex2Generator (deriv A) := by
      filter_upwards [(diffAt_coord 0 z).continuousAt.eventually (hA.eventually (by simp))]
        with w hw
      exact dt_ex2Generator_at (hw.differentiableAt (by norm_num))
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hdt_ev]
    exact pderiv_spatial_ex2Generator_at z (by decide)
  have hp_eq : nonlocalCosym lam mu eps u s = fun w ↦ s w - cosymShift lam mu eps u w := by
    ext w; rw [nonlocalCosym_def, cosymShift_def]; ring
  have hp0_val : nonlocalCosym lam mu eps u s z = s z - cosymShift lam mu eps u z :=
    congrFun hp_eq z
  have hdy_p0_mul : dy (fun w ↦ dt (ex2Generator A) w * nonlocalCosym lam mu eps u s w) z =
      deriv A (z 0) * (dy s z - dy (cosymShift lam mu eps u) z) := by
    rw [dy_eq_pderiv, ex2_pderiv_dt_mul_p hA hp0d (by decide), hp_eq,
      pderiv_sub (hs.differentiableAt (by norm_num)) hsh0]
  have hdy_sh_mul : dy (fun w ↦ dt (ex2Generator A) w * cosymShift lam mu eps u w) z =
      deriv A (z 0) * dy (cosymShift lam mu eps u) z := by
    rw [dy_eq_pderiv, ex2_pderiv_dt_mul_p hA hsh0 (by decide)]
  have hdx_p0_mul : dx (fun w ↦ dt (ex2Generator A) w * nonlocalCosym lam mu eps u s w) z =
      deriv A (z 0) * (dx s z - dx (cosymShift lam mu eps u) z) := by
    rw [dx_eq_pderiv, ex2_pderiv_dt_mul_p hA hp0d (by decide), hp_eq,
      pderiv_sub (hs.differentiableAt (by norm_num)) hsh0]
  have hdx_sh_mul : dx (fun w ↦ dt (ex2Generator A) w * cosymShift lam mu eps u w) z =
      deriv A (z 0) * dx (cosymShift lam mu eps u) z := by
    rw [dx_eq_pderiv, ex2_pderiv_dt_mul_p hA hsh0 (by decide)]
  have hp0_dt : dt (nonlocalCosym lam mu eps u s) z = dt s z - dt (cosymShift lam mu eps u) z := by
    rw [hp_eq, dt_eq_pderiv, pderiv_sub (hs.differentiableAt (by norm_num)) hsh0]
  have hp0_dx : dx (nonlocalCosym lam mu eps u s) z = dx s z - dx (cosymShift lam mu eps u) z := by
    rw [hp_eq, dx_eq_pderiv, pderiv_sub (hs.differentiableAt (by norm_num)) hsh0]
  have hp0_dy : dy (nonlocalCosym lam mu eps u s) z = dy s z - dy (cosymShift lam mu eps u) z := by
    rw [hp_eq, dy_eq_pderiv, pderiv_sub (hs.differentiableAt (by norm_num)) hsh0]
  have hp0_dxy : dxy (nonlocalCosym lam mu eps u s) z =
      dxy s z - dxy (cosymShift lam mu eps u) z := by
    rw [hp_eq, dxy_sub (hs.of_le (by norm_num)) (hsh3.of_le (by norm_num))]
  have hp0_dxt : dx (dt (nonlocalCosym lam mu eps u s)) z =
      dx (dt s) z - dx (dt (cosymShift lam mu eps u)) z := by
    have hsub0 : pderiv 0 (fun w ↦ s w - cosymShift lam mu eps u w) =ᶠ[𝓝 z]
        fun w ↦ pderiv 0 s w - pderiv 0 (cosymShift lam mu eps u) w := by
      filter_upwards [hs.eventually (by simp), hsh3.eventually (by simp)] with w hw1 hw2
      exact pderiv_sub (hw1.differentiableAt (by norm_num)) (hw2.differentiableAt (by norm_num))
    rw [hp_eq, dx_eq_pderiv, dt_eq_pderiv, pderiv_congr_of_eventuallyEq hsub0,
      pderiv_sub (diffAt_pderiv 0 hs (by norm_num)) (diffAt_pderiv 0 hsh3 (by norm_num))]
  rw [ex2NCL_def, reducedCL_def, twoForm_eq_iff, dxy_ex2Generator,
    ex2K1_eq_canonicalK1_sub hu hs hA hdux, ex2K2_eq_canonicalK2_sub hu hs hA,
    reducedK₁_def, reducedK₂_def, canonicalK₁_def, canonicalK₁_def, canonicalK₂_def,
    canonicalK₂_def,
    reducedSxy_def, reducedSy_def, dx_coveringOp₂_at hu hs2, dx_coveringOp₁_at hu2 hs2,
    dx_eulerScale_at (contDiffAt_dxy hu (by norm_num)), coveringOp₂_def, jacobi_def,
    hdy_p0_mul, hdy_sh_mul, hdx_p0_mul, hdx_sh_mul, hp0_val, hp0_dt, hp0_dx, hp0_dy, hp0_dxy,
    hp0_dxt, hqx, hqy, hqdt, hq_dy_dt, hq_dx_dt, dxy_ex2Generator, ex2Generator_def]
  refine ⟨by simp only [Pi.zero_apply, zero_mul], ?_, ?_⟩
  · field_simp [hdux]; ring
  · ring

end EulerVorticity

end Papers.arxiv_2507_22578

end
