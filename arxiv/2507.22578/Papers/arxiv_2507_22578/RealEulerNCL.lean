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

public import Papers.arxiv_2507_22578.SpacetimeCalculus

/-!
# Real-Variable Nonlocal Conservation Laws for the 2D Euler Vorticity Equation

This module formalizes the real-variable canonical conservation law, nonlocal cosymmetry,
Frobenius covering compatibility, jet reduction (`s_{xx}`-independence), and statement-discrepancy
counterexamples from the closing real-variable section of Oleg I. Morozov, *Nonlocal conservation
laws for the two-dimensional Euler equation in vorticity form* (`arXiv:2507.22578v1`,
lines 568–600).

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalK₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalK₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL`: the repaired horizontal canonical
  2-form `\tilde{\Omega}_{q,p}`
  for the real-variable 2D Euler vorticity equation `\Delta u_t = J(u, \Delta u)`.
* `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL_extDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL_extDeriv_eq_zero_of_isEulerWhitneySum`:
  off-shell Green identity
  `d_h \tilde{\Omega}_{q,p} = (\tilde{\ell}(q) p - q \tilde{\ell}^*(p))\, dt \wedge dx \wedge dy`
  and on-shell closedness on the Whitney sum covering.
* `Papers.arxiv_2507_22578.EulerVorticity.realNonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.adjEulerOp_realNonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.realNonlocalCosym_isCotangent`: the repaired nonlocal
  cosymmetry
  `p_0 = s - (\mu + 2\varepsilon) t u - \frac{1}{4} \lambda t (x^2 + y^2)`, its off-shell formal
  adjoint identity, and its on-shell cotangent covering property.
* `Papers.arxiv_2507_22578.EulerVorticity.realCovering_frobenius_compat`: Frobenius compatibility
  identity showing that the
  Laplacian covering system is integrable over solutions of `\Delta u_t = J(u, \Delta u)`.
* `Papers.arxiv_2507_22578.EulerVorticity.realReducedK₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.realReducedK₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.realReducedCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.realReducedCL_congr_jet`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL_eq_realReducedCL_on_covering`:
  explicit reduced nonlocal conservation law 2-form depending on the covering variable `s` solely
  through `(s(z), s_x(z))` (in particular independent of `s_{xx}`), and equality with
  `\tilde{\Omega}_{q,p_0}` along covering solutions wherever `\Delta u_x \ne 0`.
* `Papers.arxiv_2507_22578.EulerVorticity.printedRealCanonicalCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedRealNonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedRealCanonicalCL_not_closed_on_whitneySum`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedRealNonlocalCosym_not_cotangent`: verbatim
  printed counterparts and
  smooth global counterexamples on genuine carriers.

## Source correspondence

* Lines 568–595 (`\tilde{\Omega}_{q,p}`, `N_1`, `N_2`):
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalK₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalK₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL_extDeriv`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL_extDeriv_eq_zero_of_isEulerWhitneySum`.
* Lines 596–598 (`p_0` and the Laplacian `s`-covering):
  `Papers.arxiv_2507_22578.EulerVorticity.realNonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.adjEulerOp_realNonlocalCosym`,
  `Papers.arxiv_2507_22578.EulerVorticity.realNonlocalCosym_isCotangent`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCovering_frobenius_compat`.
* Lines 598–600 (`s_{xx}`-independence after eliminating `s_t` and `s_y`):
  `Papers.arxiv_2507_22578.EulerVorticity.realReducedK₁`,
  `Papers.arxiv_2507_22578.EulerVorticity.realReducedK₂`,
  `Papers.arxiv_2507_22578.EulerVorticity.realReducedCL`,
  `Papers.arxiv_2507_22578.EulerVorticity.realReducedCL_congr_jet`,
  `Papers.arxiv_2507_22578.EulerVorticity.realCanonicalCL_eq_realReducedCL_on_covering`.

## Formalization Notes

* In `arXiv:2507.22578v1`, line 580 prints `+\Delta q_y p` in place of `+\Delta u\, q_y p` in
  `N_1`, and line 590 prints `-q p_y` in place of `-q p_{yy}` inside the `u_x(\dots)` group of
  `N_2`; `Papers.arxiv_2507_22578.EulerVorticity.printedRealCanonicalCL_not_closed_on_whitneySum`
  exhibits smooth radial
  solutions `(u, q, p)` on all of `\mathbb{R}^3` for which the verbatim printed 2-form is not
  closed.
* In `arXiv:2507.22578v1`, line 597 prints
  `p_0 = s - (\mu + 2\varepsilon) t u - \frac{1}{4}\lambda (x^2 + y^2)`, omitting the factor `t`
  on the last term;
  `Papers.arxiv_2507_22578.EulerVorticity.printedRealNonlocalCosym_not_cotangent` exhibits a
  smooth
  covering solution `(u, s)` on `\mathbb{R}^3` for `(\lambda, \mu, \varepsilon) = (1, 0, 0)` on
  which `\tilde{\ell}^*(p_0^{\mathrm{printed}}) = -1 \ne 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

/-! ### Private Calculus and Jet Normalization Helpers -/

section PrivateHelpers

variable {f g a b : Spacetime → ℝ} {z : Spacetime}

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl

private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl

private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiff_coord (k : Fin 3) {n : ℕ∞ω} :
    ContDiff ℝ n (fun w : Spacetime ↦ w k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff

private lemma contDiffAt_coord (k : Fin 3) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w k) z :=
  (contDiff_coord k).contDiffAt

private lemma diffAt_coord (k : Fin 3) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w k) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).differentiableAt

private lemma diffAt_pow {f : Spacetime → ℝ} (hf : DifferentiableAt ℝ f z) :
    ∀ n : ℕ, DifferentiableAt ℝ (fun w ↦ f w ^ n) z
  | 0 => by simp
  | n + 1 => by
    have heq : (fun w ↦ f w ^ (n + 1)) = fun w ↦ f w ^ n * f w := by ext w; rw [pow_succ]
    rw [heq]
    exact (diffAt_pow hf n).fun_mul hf

private lemma diffAt_coord_sq (k : Fin 3) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w k ^ 2) z :=
  diffAt_pow (diffAt_coord k) 2

private lemma diffAt_radSq :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) z :=
  (diffAt_coord_sq 1).fun_add (diffAt_coord_sq 2)

private lemma lap_const_zero (c : ℝ) (w : Spacetime) : lap (fun _ : Spacetime ↦ c) w = 0 := by
  have hx0 : dx (fun _ : Spacetime ↦ c) = fun _ ↦ 0 := by ext v; rw [dx_eq_pderiv, pderiv_const]
  have hy0 : dy (fun _ : Spacetime ↦ c) = fun _ ↦ 0 := by ext v; rw [dy_eq_pderiv, pderiv_const]
  rw [lap_def, hx0, hy0, dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const, add_zero]

private lemma pderiv_sq (hf : DifferentiableAt ℝ f z) (i : Fin 3) :
    pderiv i (fun w ↦ f w ^ 2) z = 2 * f z * pderiv i f z := by
  rw [show (fun w ↦ f w ^ 2) = fun w ↦ f w * f w by ext w; ring, pderiv_mul hf hf]
  ring

private lemma pderiv_cube (hf : DifferentiableAt ℝ f z) (i : Fin 3) :
    pderiv i (fun w ↦ f w ^ 3) z = 3 * f z ^ 2 * pderiv i f z := by
  rw [show (fun w ↦ f w ^ 3) = fun w ↦ f w ^ 2 * f w by ext w; ring,
    pderiv_mul (diffAt_pow hf 2) hf, pderiv_sq hf i]
  ring

private lemma diffAt_c2 (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ f z :=
  hf.differentiableAt (by norm_num)

private lemma diffAt_p1_c2 (hf : ContDiffAt ℝ 2 f z) (i : Fin 3) :
    DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma diffAt_c3 (hf : ContDiffAt ℝ 3 f z) : DifferentiableAt ℝ f z :=
  hf.differentiableAt (by norm_num)

private lemma diffAt_p1_c3 (hf : ContDiffAt ℝ 3 f z) (i : Fin 3) :
    DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 2) (by norm_num)).differentiableAt (by norm_num)

private lemma diffAt_p2_c3 (hf : ContDiffAt ℝ 3 f z) (i j : Fin 3) :
    DifferentiableAt ℝ (pderiv i (pderiv j f)) z :=
  (contDiffAt_pderiv (contDiffAt_pderiv hf (m := 2) (by norm_num)) (m := 1)
    (by norm_num)).differentiableAt one_ne_zero

private lemma diffAt_dxy_c3 (hf : ContDiffAt ℝ 3 f z) : DifferentiableAt ℝ (dxy f) z :=
  (contDiffAt_dxy hf (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma diffAt_lap_c3 (hf : ContDiffAt ℝ 3 f z) : DifferentiableAt ℝ (lap f) z :=
  (contDiffAt_lap hf (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma p3_swap12 (hf : ContDiffAt ℝ 3 f z) (i j k : Fin 3) :
    pderiv i (pderiv j (pderiv k f)) z = pderiv j (pderiv i (pderiv k f)) z :=
  pderiv_comm (contDiffAt_pderiv hf (by norm_num)) i j

private lemma p3_swap23 (hf : ContDiffAt ℝ 3 f z) (i j k : Fin 3) :
    pderiv i (pderiv j (pderiv k f)) z = pderiv i (pderiv k (pderiv j f)) z := by
  apply pderiv_congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with w hw
  exact pderiv_comm (hw.of_le (by norm_num)) j k

private lemma pderiv_eulerScale_c2 (hf : ContDiffAt ℝ 2 f z) (i : Fin 3) :
    pderiv i (eulerScale f) z =
      (if (1 : Fin 3) = i then 1 else 0) * dx f z + z 1 * pderiv i (dx f) z +
        ((if (2 : Fin 3) = i then 1 else 0) * dy f z + z 2 * pderiv i (dy f) z) -
        2 * pderiv i f z := by
  have hfx := diffAt_p1_c2 hf 1
  have hfy := diffAt_p1_c2 hf 2
  have hf0 := diffAt_c2 hf
  have hx := diffAt_coord (z := z) 1
  have hy := diffAt_coord (z := z) 2
  have heq : eulerScale f = fun w ↦ w 1 * dx f w + w 2 * dy f w - 2 * f w :=
    funext (eulerScale_def f)
  rw [heq,
    pderiv_sub ((hx.fun_mul hfx).fun_add (hy.fun_mul hfy))
      ((differentiableAt_const 2).fun_mul hf0),
    pderiv_add (hx.fun_mul hfx) (hy.fun_mul hfy),
    pderiv_mul hx hfx, pderiv_mul hy hfy, pderiv_const_mul 2 hf0,
    pderiv_coord, pderiv_coord]

private lemma dx_eulerScale_c2 (hf : ContDiffAt ℝ 2 f z) :
    dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
  rw [dx_eq_pderiv, pderiv_eulerScale_c2 hf 1]
  norm_num
  rw [dxy_def]
  ring

private lemma dy_eulerScale_c2 (hf : ContDiffAt ℝ 2 f z) :
    dy (eulerScale f) z = z 1 * dxy f z + z 2 * dy (dy f) z - dy f z := by
  rw [dy_eq_pderiv, pderiv_eulerScale_c2 hf 2, pderiv_comm hf 2 1]
  norm_num
  rw [dxy_def]
  ring

/-- Product/Leibniz rule for the spatial Laplacian applied to a Jacobian bracket. -/
private lemma lap_jacobi (ha : ContDiffAt ℝ 3 a z) (hb : ContDiffAt ℝ 3 b z) :
    lap (jacobi a b) z =
      jacobi (lap a) b z + 2 * (jacobi (dx a) (dx b) z + jacobi (dy a) (dy b) z) +
        jacobi a (lap b) z := by
  have hx_ev : dx (jacobi a b) =ᶠ[𝓝 z] fun w ↦ jacobi (dx a) b w + jacobi a (dx b) w := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with w haw hbw
    exact pderiv_jacobi (haw.of_le (by norm_num)) (hbw.of_le (by norm_num)) 1
  have hy_ev : dy (jacobi a b) =ᶠ[𝓝 z] fun w ↦ jacobi (dy a) b w + jacobi a (dy b) w := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with w haw hbw
    exact pderiv_jacobi (haw.of_le (by norm_num)) (hbw.of_le (by norm_num)) 2
  have ha2 : ContDiffAt ℝ 2 a z := ha.of_le (by norm_num)
  have hb2 : ContDiffAt ℝ 2 b z := hb.of_le (by norm_num)
  have hax2 : ContDiffAt ℝ 2 (dx a) z := contDiffAt_pderiv ha (by norm_num)
  have hay2 : ContDiffAt ℝ 2 (dy a) z := contDiffAt_pderiv ha (by norm_num)
  have hbx2 : ContDiffAt ℝ 2 (dx b) z := contDiffAt_pderiv hb (by norm_num)
  have hby2 : ContDiffAt ℝ 2 (dy b) z := contDiffAt_pderiv hb (by norm_num)
  have hd_ax_b : DifferentiableAt ℝ (jacobi (dx a) b) z :=
    (contDiffAt_jacobi hax2 hb2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_a_bx : DifferentiableAt ℝ (jacobi a (dx b)) z :=
    (contDiffAt_jacobi ha2 hbx2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_ay_b : DifferentiableAt ℝ (jacobi (dy a) b) z :=
    (contDiffAt_jacobi hay2 hb2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_a_by : DifferentiableAt ℝ (jacobi a (dy b)) z :=
    (contDiffAt_jacobi ha2 hby2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [lap_def, dx_eq_pderiv, dy_eq_pderiv,
    pderiv_congr_of_eventuallyEq hx_ev, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_add hd_ax_b hd_a_bx, pderiv_add hd_ay_b hd_a_by,
    pderiv_jacobi hax2 hb2 1, pderiv_jacobi ha2 hbx2 1,
    pderiv_jacobi hay2 hb2 2, pderiv_jacobi ha2 hby2 2]
  simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv]
  rw [show lap a = fun w ↦ pderiv 1 (pderiv 1 a) w + pderiv 2 (pderiv 2 a) w from
      funext (lap_def a),
    show lap b = fun w ↦ pderiv 1 (pderiv 1 b) w + pderiv 2 (pderiv 2 b) w from
      funext (lap_def b),
    pderiv_add (diffAt_p2_c3 ha 1 1) (diffAt_p2_c3 ha 2 2),
    pderiv_add (diffAt_p2_c3 ha 1 1) (diffAt_p2_c3 ha 2 2),
    pderiv_add (diffAt_p2_c3 hb 1 1) (diffAt_p2_c3 hb 2 2),
    pderiv_add (diffAt_p2_c3 hb 1 1) (diffAt_p2_c3 hb 2 2),
    pderiv_comm ha2 2 1, pderiv_comm hb2 2 1,
    p3_swap12 ha 2 1 1, p3_swap23 ha 1 2 1, p3_swap12 ha 1 2 2,
    p3_swap12 hb 2 1 1, p3_swap23 hb 1 2 1, p3_swap12 hb 1 2 2]
  ring

/-- Simplified jet expansion of `adjEulerOp u p z` in which third derivatives of `u` cancel. -/
private lemma adjEulerOp_eq {u p : Spacetime → ℝ}
    (hu : ContDiffAt ℝ 3 u z) (hp : ContDiffAt ℝ 3 p z) :
    adjEulerOp u p z =
      -lap (dt p) z + 2 * (jacobi (dx u) (dx p) z + jacobi (dy u) (dy p) z) +
        jacobi u (lap p) z := by
  rw [adjEulerOp_def,
    lap_sub (contDiffAt_pderiv hp (by norm_num)) (contDiffAt_jacobi hu hp (by norm_num)),
    lap_jacobi hu hp]
  ring

/-- Derivation law of `eulerScale` with respect to the spatial Jacobian bracket. -/
private lemma eulerScale_jacobi (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) :
    eulerScale (jacobi a b) z =
      jacobi (eulerScale a) b z + jacobi a (eulerScale b) z := by
  rw [eulerScale_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_jacobi ha hb 1, pderiv_jacobi ha hb 2]
  simp only [jacobi_def, dx_eulerScale_c2 ha, dy_eulerScale_c2 ha,
    dx_eulerScale_c2 hb, dy_eulerScale_c2 hb, dxy_def, dx_eq_pderiv, dy_eq_pderiv]
  rw [pderiv_comm ha 2 1, pderiv_comm hb 2 1]
  ring

private lemma eulerScale_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    eulerScale (fun w ↦ f w - g w) z = eulerScale f z - eulerScale g z := by
  rw [eulerScale_def, eulerScale_def, eulerScale_def, dx_eq_pderiv, dy_eq_pderiv,
    pderiv_sub hf hg, pderiv_sub hf hg]
  ring

end PrivateHelpers

/-! ### 1. Repaired Real-Variable Canonical Conservation Law -/

/-- First flux component `N_1` of the repaired canonical conservation law `\tilde{\Omega}_{q,p}`
for the real-variable 2D Euler vorticity equation (restoring the factor `\Delta u` in
`+\Delta u\, q_y p`). -/
def realCanonicalK₁ (u q p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  q z * dx (dt p) z - dx q z * dt p z +
    dy u z * (lap q z * p z - dx q z * dx p z + q z * dx (dx p) z) +
    lap u z * dy q z * p z -
    dx u z * (q z * dxy p z + dxy q z * p z) -
    dxy u z * (dx q z * p z - q z * dx p z) +
    dy (dy u) z * q z * dy p z

theorem realCanonicalK₁_def (u q p : Spacetime → ℝ) (z : Spacetime) :
    realCanonicalK₁ u q p z =
      q z * dx (dt p) z - dx q z * dt p z +
        dy u z * (lap q z * p z - dx q z * dx p z + q z * dx (dx p) z) +
        lap u z * dy q z * p z -
        dx u z * (q z * dxy p z + dxy q z * p z) -
        dxy u z * (dx q z * p z - q z * dx p z) +
        dy (dy u) z * q z * dy p z := rfl

/-- Second flux component `N_2` of the repaired canonical conservation law `\tilde{\Omega}_{q,p}`
for the real-variable 2D Euler vorticity equation (restoring `-q p_{yy}` inside the `u_x(\dots)`
group). -/
def realCanonicalK₂ (u q p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  q z * dy (dt p) z - dy q z * dt p z +
    dx u z * (dy q z * dy p z - q z * dy (dy p) z + dx q z * dx p z - dy (dy q) z * p z) +
    dy u z * (q z * dxy p z - dy q z * dx p z) -
    dx (dx u) z * q z * dx p z -
    dy (dy u) z * dx q z * p z -
    dxy u z * q z * dy p z

theorem realCanonicalK₂_def (u q p : Spacetime → ℝ) (z : Spacetime) :
    realCanonicalK₂ u q p z =
      q z * dy (dt p) z - dy q z * dt p z +
        dx u z * (dy q z * dy p z - q z * dy (dy p) z + dx q z * dx p z - dy (dy q) z * p z) +
        dy u z * (q z * dxy p z - dy q z * dx p z) -
        dx (dx u) z * q z * dx p z -
        dy (dy u) z * dx q z * p z -
        dxy u z * q z * dy p z := rfl

/-- The repaired horizontal canonical conservation law 2-form
`\tilde{\Omega}_{q,p} = \Delta q\, p\, dx \wedge dy + N_1\, dy \wedge dt + N_2\, dt \wedge dx`
for the real-variable 2D Euler vorticity equation. -/
def realCanonicalCL (u q p : Spacetime → ℝ) : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun z ↦ lap q z * p z) (realCanonicalK₁ u q p) (realCanonicalK₂ u q p)

theorem realCanonicalCL_def (u q p : Spacetime → ℝ) :
    realCanonicalCL u q p =
      twoForm (fun z ↦ lap q z * p z) (realCanonicalK₁ u q p) (realCanonicalK₂ u q p) := rfl

private lemma diffAt_realCanonicalK₁ {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    DifferentiableAt ℝ (realCanonicalK₁ u q p) z := by
  have hu1 := diffAt_p1_c3 hu
  have hq0 := diffAt_c3 hq
  have hq1 := diffAt_p1_c3 hq
  have hp0 := diffAt_c3 hp
  have hp1 := diffAt_p1_c3 hp
  have hp2 := diffAt_p2_c3 hp
  exact ((((((hq0.fun_mul (hp2 1 0)).fun_sub ((hq1 1).fun_mul (hp1 0))).fun_add
    ((hu1 2).fun_mul ((((diffAt_lap_c3 hq).fun_mul hp0).fun_sub
      ((hq1 1).fun_mul (hp1 1))).fun_add (hq0.fun_mul (hp2 1 1))))).fun_add
    (((diffAt_lap_c3 hu).fun_mul (hq1 2)).fun_mul hp0)).fun_sub
    ((hu1 1).fun_mul ((hq0.fun_mul (diffAt_dxy_c3 hp)).fun_add
      ((diffAt_dxy_c3 hq).fun_mul hp0)))).fun_sub
    ((diffAt_dxy_c3 hu).fun_mul (((hq1 1).fun_mul hp0).fun_sub
      (hq0.fun_mul (hp1 1))))).fun_add
    (((diffAt_p2_c3 hu 2 2).fun_mul hq0).fun_mul (hp1 2))

private lemma diffAt_realCanonicalK₂ {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    DifferentiableAt ℝ (realCanonicalK₂ u q p) z := by
  have hu1 := diffAt_p1_c3 hu
  have hu2 := diffAt_p2_c3 hu
  have hq0 := diffAt_c3 hq
  have hq1 := diffAt_p1_c3 hq
  have hq2 := diffAt_p2_c3 hq
  have hp0 := diffAt_c3 hp
  have hp1 := diffAt_p1_c3 hp
  have hp2 := diffAt_p2_c3 hp
  exact (((((((hq0.fun_mul (hp2 2 0)).fun_sub ((hq1 2).fun_mul (hp1 0))).fun_add
    ((hu1 1).fun_mul (((((hq1 2).fun_mul (hp1 2)).fun_sub
      (hq0.fun_mul (hp2 2 2))).fun_add ((hq1 1).fun_mul (hp1 1))).fun_sub
      ((hq2 2 2).fun_mul hp0)))).fun_add
    ((hu1 2).fun_mul ((hq0.fun_mul (diffAt_dxy_c3 hp)).fun_sub
      ((hq1 2).fun_mul (hp1 1))))).fun_sub
    (((hu2 1 1).fun_mul hq0).fun_mul (hp1 1))).fun_sub
    (((hu2 2 2).fun_mul (hq1 1)).fun_mul hp0)).fun_sub
    (((diffAt_dxy_c3 hu).fun_mul hq0).fun_mul (hp1 2)))

/-- Off-shell Green identity for the repaired real-variable canonical conservation law:
`d_h \tilde{\Omega}_{q,p} = (\tilde{\ell}(q)\, p - q\, \tilde{\ell}^*(p))\, dt \wedge dx \wedge dy`
for arbitrary `C^3` fields `u`, `q`, `p`. -/
theorem realCanonicalCL_extDeriv {u q p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hq : ContDiffAt ℝ 3 q z) (hp : ContDiffAt ℝ 3 p z) :
    extDeriv (realCanonicalCL u q p) z =
      (linEulerOp u q z * p z - q z * adjEulerOp u p z) • dtdxdy := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hq2 : ContDiffAt ℝ 2 q z := hq.of_le (by norm_num)
  have hp2 : ContDiffAt ℝ 2 p z := hp.of_le (by norm_num)
  have hA : DifferentiableAt ℝ (fun w ↦ lap q w * p w) z :=
    (diffAt_lap_c3 hq).fun_mul (diffAt_c3 hp)
  rw [realCanonicalCL_def,
    extDeriv_twoForm hA (diffAt_realCanonicalK₁ hu hq hp) (diffAt_realCanonicalK₂ hu hq hp)]
  congr 1
  have hdA : dt (fun w ↦ lap q w * p w) z =
      (pderiv 0 (dx (dx q)) z + pderiv 0 (dy (dy q)) z) * p z + lap q z * dt p z := by
    rw [dt_eq_pderiv, pderiv_mul (diffAt_lap_c3 hq) (diffAt_c3 hp),
      show lap q = fun w ↦ dx (dx q) w + dy (dy q) w from funext (lap_def q),
      pderiv_add (diffAt_p2_c3 hq 1 1) (diffAt_p2_c3 hq 2 2)]
  have hdK₁ : dx (realCanonicalK₁ u q p) z =
      (dx q z * dx (dt p) z + q z * dx (dx (dt p)) z -
          (dx (dx q) z * dt p z + dx q z * dx (dt p) z)) +
        (dxy u z * (lap q z * p z - dx q z * dx p z + q z * dx (dx p) z) +
          dy u z * ((dx (dx (dx q)) z + dx (dy (dy q)) z) * p z + lap q z * dx p z -
            (dx (dx q) z * dx p z + dx q z * dx (dx p) z) +
            (dx q z * dx (dx p) z + q z * dx (dx (dx p)) z))) +
        (((dx (dx (dx u)) z + dx (dy (dy u)) z) * dy q z + lap u z * dxy q z) * p z +
          lap u z * dy q z * dx p z) -
        (dx (dx u) z * (q z * dxy p z + dxy q z * p z) +
          dx u z * (dx q z * dxy p z + q z * dx (dxy p) z +
            dx (dxy q) z * p z + dxy q z * dx p z)) -
        (dx (dxy u) z * (dx q z * p z - q z * dx p z) +
          dxy u z * (dx (dx q) z * p z + dx q z * dx p z -
            (dx q z * dx p z + q z * dx (dx p) z))) +
        ((dx (dy (dy u)) z * q z + dy (dy u) z * dx q z) * dy p z +
          dy (dy u) z * q z * dxy p z) := by
    have hu1 := diffAt_p1_c3 hu
    have hu2d := diffAt_p2_c3 hu
    have hq0 := diffAt_c3 hq
    have hq1 := diffAt_p1_c3 hq
    have hq2d := diffAt_p2_c3 hq
    have hp0 := diffAt_c3 hp
    have hp1 := diffAt_p1_c3 hp
    have hp2d := diffAt_p2_c3 hp
    have hd_lapu := diffAt_lap_c3 hu
    have hd_lapq := diffAt_lap_c3 hq
    have hd_dxyu := diffAt_dxy_c3 hu
    have hd_dxyq := diffAt_dxy_c3 hq
    have hd_dxyp := diffAt_dxy_c3 hp
    have h1 := ((hq0.fun_mul (hp2d 1 0)).fun_sub ((hq1 1).fun_mul (hp1 0)))
    have h2_in := (((hd_lapq.fun_mul hp0).fun_sub ((hq1 1).fun_mul (hp1 1))).fun_add
      (hq0.fun_mul (hp2d 1 1)))
    have h2 := (hu1 2).fun_mul h2_in
    have h3 := (hd_lapu.fun_mul (hq1 2)).fun_mul hp0
    have h4_in := (hq0.fun_mul hd_dxyp).fun_add (hd_dxyq.fun_mul hp0)
    have h4 := (hu1 1).fun_mul h4_in
    have h5_in := ((hq1 1).fun_mul hp0).fun_sub (hq0.fun_mul (hp1 1))
    have h5 := hd_dxyu.fun_mul h5_in
    have h6 := ((hu2d 2 2).fun_mul hq0).fun_mul (hp1 2)
    rw [show realCanonicalK₁ u q p = _ from funext (realCanonicalK₁_def u q p),
      show dx (fun w ↦ _) z = pderiv 1 (fun w ↦ _) z from rfl,
      pderiv_add ((((h1.fun_add h2).fun_add h3).fun_sub h4).fun_sub h5) h6,
      pderiv_sub (((h1.fun_add h2).fun_add h3).fun_sub h4) h5,
      pderiv_sub ((h1.fun_add h2).fun_add h3) h4,
      pderiv_add (h1.fun_add h2) h3,
      pderiv_add h1 h2,
      pderiv_sub (hq0.fun_mul (hp2d 1 0)) ((hq1 1).fun_mul (hp1 0)),
      pderiv_mul hq0 (hp2d 1 0), pderiv_mul (hq1 1) (hp1 0),
      pderiv_mul (hu1 2) h2_in,
      pderiv_add ((hd_lapq.fun_mul hp0).fun_sub ((hq1 1).fun_mul (hp1 1)))
        (hq0.fun_mul (hp2d 1 1)),
      pderiv_sub (hd_lapq.fun_mul hp0) ((hq1 1).fun_mul (hp1 1)),
      pderiv_mul hd_lapq hp0, pderiv_mul (hq1 1) (hp1 1), pderiv_mul hq0 (hp2d 1 1),
      pderiv_mul (hd_lapu.fun_mul (hq1 2)) hp0, pderiv_mul hd_lapu (hq1 2),
      pderiv_mul (hu1 1) h4_in,
      pderiv_add (hq0.fun_mul hd_dxyp) (hd_dxyq.fun_mul hp0),
      pderiv_mul hq0 hd_dxyp, pderiv_mul hd_dxyq hp0,
      pderiv_mul hd_dxyu h5_in,
      pderiv_sub ((hq1 1).fun_mul hp0) (hq0.fun_mul (hp1 1)),
      pderiv_mul (hq1 1) hp0, pderiv_mul hq0 (hp1 1),
      pderiv_mul ((hu2d 2 2).fun_mul hq0) (hp1 2), pderiv_mul (hu2d 2 2) hq0]
    have hdlq : pderiv 1 (lap q) z = dx (dx (dx q)) z + dx (dy (dy q)) z := by
      rw [show lap q = fun w ↦ dx (dx q) w + dy (dy q) w from funext (lap_def q),
        pderiv_add (hq2d 1 1) (hq2d 2 2)]
    have hdlu : pderiv 1 (lap u) z = dx (dx (dx u)) z + dx (dy (dy u)) z := by
      rw [show lap u = fun w ↦ dx (dx u) w + dy (dy u) w from funext (lap_def u),
        pderiv_add (hu2d 1 1) (hu2d 2 2)]
    rw [hdlq, hdlu]
    simp only [dxy_def, dx_eq_pderiv, dy_eq_pderiv]
    ring
  have hdK₂ : dy (realCanonicalK₂ u q p) z =
      (dy q z * dy (dt p) z + q z * dy (dy (dt p)) z -
          (dy (dy q) z * dt p z + dy q z * dy (dt p) z)) +
        (dy (dx u) z *
            (dy q z * dy p z - q z * dy (dy p) z + dx q z * dx p z - dy (dy q) z * p z) +
          dx u z * ((dy (dy q) z * dy p z + dy q z * dy (dy p) z) -
            (dy q z * dy (dy p) z + q z * dy (dy (dy p)) z) +
            (dy (dx q) z * dx p z + dx q z * dy (dx p) z) -
            (dy (dy (dy q)) z * p z + dy (dy q) z * dy p z))) +
        (dy (dy u) z * (q z * dxy p z - dy q z * dx p z) +
          dy u z * (dy q z * dxy p z + q z * dy (dxy p) z -
            (dy (dy q) z * dx p z + dy q z * dy (dx p) z))) -
        ((dy (dx (dx u)) z * q z + dx (dx u) z * dy q z) * dx p z +
          dx (dx u) z * q z * dy (dx p) z) -
        ((dy (dy (dy u)) z * dx q z + dy (dy u) z * dy (dx q) z) * p z +
          dy (dy u) z * dx q z * dy p z) -
        ((dy (dxy u) z * q z + dxy u z * dy q z) * dy p z +
          dxy u z * q z * dy (dy p) z) := by
    have hu1 := diffAt_p1_c3 hu
    have hu2d := diffAt_p2_c3 hu
    have hq0 := diffAt_c3 hq
    have hq1 := diffAt_p1_c3 hq
    have hq2d := diffAt_p2_c3 hq
    have hp0 := diffAt_c3 hp
    have hp1 := diffAt_p1_c3 hp
    have hp2d := diffAt_p2_c3 hp
    have hd_dxyu := diffAt_dxy_c3 hu
    have hd_dxyp := diffAt_dxy_c3 hp
    have h1 := (hq0.fun_mul (hp2d 2 0)).fun_sub ((hq1 2).fun_mul (hp1 0))
    have h2_in := ((((hq1 2).fun_mul (hp1 2)).fun_sub (hq0.fun_mul (hp2d 2 2))).fun_add
      ((hq1 1).fun_mul (hp1 1))).fun_sub ((hq2d 2 2).fun_mul hp0)
    have h2 := (hu1 1).fun_mul h2_in
    have h3_in := (hq0.fun_mul hd_dxyp).fun_sub ((hq1 2).fun_mul (hp1 1))
    have h3 := (hu1 2).fun_mul h3_in
    have h4 := ((hu2d 1 1).fun_mul hq0).fun_mul (hp1 1)
    have h5 := ((hu2d 2 2).fun_mul (hq1 1)).fun_mul hp0
    have h6 := (hd_dxyu.fun_mul hq0).fun_mul (hp1 2)
    rw [show realCanonicalK₂ u q p = _ from funext (realCanonicalK₂_def u q p),
      show dy (fun w ↦ _) z = pderiv 2 (fun w ↦ _) z from rfl,
      pderiv_sub ((((h1.fun_add h2).fun_add h3).fun_sub h4).fun_sub h5) h6,
      pderiv_sub (((h1.fun_add h2).fun_add h3).fun_sub h4) h5,
      pderiv_sub ((h1.fun_add h2).fun_add h3) h4,
      pderiv_add (h1.fun_add h2) h3,
      pderiv_add h1 h2,
      pderiv_sub (hq0.fun_mul (hp2d 2 0)) ((hq1 2).fun_mul (hp1 0)),
      pderiv_mul hq0 (hp2d 2 0), pderiv_mul (hq1 2) (hp1 0),
      pderiv_mul (hu1 1) h2_in,
      pderiv_sub ((((hq1 2).fun_mul (hp1 2)).fun_sub (hq0.fun_mul (hp2d 2 2))).fun_add
        ((hq1 1).fun_mul (hp1 1))) ((hq2d 2 2).fun_mul hp0),
      pderiv_add (((hq1 2).fun_mul (hp1 2)).fun_sub (hq0.fun_mul (hp2d 2 2)))
        ((hq1 1).fun_mul (hp1 1)),
      pderiv_sub ((hq1 2).fun_mul (hp1 2)) (hq0.fun_mul (hp2d 2 2)),
      pderiv_mul (hq1 2) (hp1 2), pderiv_mul hq0 (hp2d 2 2),
      pderiv_mul (hq1 1) (hp1 1), pderiv_mul (hq2d 2 2) hp0,
      pderiv_mul (hu1 2) h3_in,
      pderiv_sub (hq0.fun_mul hd_dxyp) ((hq1 2).fun_mul (hp1 1)),
      pderiv_mul hq0 hd_dxyp, pderiv_mul (hq1 2) (hp1 1),
      pderiv_mul ((hu2d 1 1).fun_mul hq0) (hp1 1), pderiv_mul (hu2d 1 1) hq0,
      pderiv_mul ((hu2d 2 2).fun_mul (hq1 1)) hp0, pderiv_mul (hu2d 2 2) (hq1 1),
      pderiv_mul (hd_dxyu.fun_mul hq0) (hp1 2), pderiv_mul hd_dxyu hq0]
  rw [hdA, hdK₁, hdK₂, linEulerOp_def, adjEulerOp_eq hu hp,
    show lap u = fun w ↦ dx (dx u) w + dy (dy u) w from funext (lap_def u),
    show lap q = fun w ↦ dx (dx q) w + dy (dy q) w from funext (lap_def q),
    show lap p = fun w ↦ dx (dx p) w + dy (dy p) w from funext (lap_def p)]
  simp only [jacobi_def, lap_def, dxy_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv]
  simp only [pderiv_add (diffAt_p2_c3 hu 1 1) (diffAt_p2_c3 hu 2 2),
    pderiv_add (diffAt_p2_c3 hq 1 1) (diffAt_p2_c3 hq 2 2),
    pderiv_add (diffAt_p2_c3 hp 1 1) (diffAt_p2_c3 hp 2 2)]
  rw [pderiv_comm hu2 1 2, pderiv_comm hq2 1 2, pderiv_comm hp2 1 2,
    p3_swap12 hu 2 1 1, p3_swap23 hu 1 2 1, p3_swap12 hu 2 1 2,
    p3_swap12 hq 0 1 1, p3_swap23 hq 1 0 1,
    p3_swap12 hq 0 2 2, p3_swap23 hq 2 0 2,
    p3_swap12 hq 2 1 1, p3_swap23 hq 1 2 1,
    p3_swap12 hp 2 1 2, p3_swap12 hp 2 1 1, p3_swap23 hp 1 2 1]
  ring

/-- On-shell closedness: `\tilde{\Omega}_{q,p}` is horizontally closed at every point of `U`
whenever `(u, q, p)` solves the Whitney sum of the tangent and cotangent coverings of the
real-variable Euler equation on `U`. -/
theorem realCanonicalCL_extDeriv_eq_zero_of_isEulerWhitneySum
    {U : Set Spacetime} {u q p : Spacetime → ℝ}
    (h : IsEulerWhitneySumSolutionOn U u q p) :
    ∀ z ∈ U, extDeriv (realCanonicalCL u q p) z = 0 := by
  rcases isEulerWhitneySumSolutionOn_iff.mp h with ⟨heu, hq4, hlin, hp4, hadj⟩
  rcases isEulerEqSolutionOn_iff.mp heu with ⟨hU, hu4, -⟩
  intro z hz
  have hmem := hU.mem_nhds hz
  have hu3 : ContDiffAt ℝ 3 u z := (hu4.contDiffAt hmem).of_le (by norm_num)
  have hq3 : ContDiffAt ℝ 3 q z := (hq4.contDiffAt hmem).of_le (by norm_num)
  have hp3 : ContDiffAt ℝ 3 p z := (hp4.contDiffAt hmem).of_le (by norm_num)
  rw [realCanonicalCL_extDeriv hu3 hq3 hp3, hlin z hz, hadj z hz]
  simp

/-! ### 2. Repaired Real-Variable Nonlocal Cosymmetry and Frobenius Compatibility -/

/-- Repaired nonlocal cosymmetry
`p_0 = s - (\mu + 2\varepsilon) t u - \frac{1}{4}\lambda t (x^2 + y^2)`
for the real-variable 2D Euler vorticity equation (restoring the factor `t` on
`-\frac{1}{4}\lambda t (x^2 + y^2)`). -/
def realNonlocalCosym (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  s z - (mu + 2 * eps) * z 0 * u z - (1 / 4 : ℝ) * lam * z 0 * (z 1 ^ 2 + z 2 ^ 2)

theorem realNonlocalCosym_def (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) :
    realNonlocalCosym lam mu eps u s z =
      s z - (mu + 2 * eps) * z 0 * u z - (1 / 4 : ℝ) * lam * z 0 * (z 1 ^ 2 + z 2 ^ 2) := rfl

private lemma lap_congr_of_eventuallyEq {f g : Spacetime → ℝ} {z : Spacetime}
    (h : f =ᶠ[𝓝 z] g) : lap f z = lap g z := by
  have hx : dx f =ᶠ[𝓝 z] dx g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    exact pderiv_congr_of_eventuallyEq hw
  have hy : dy f =ᶠ[𝓝 z] dy g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    exact pderiv_congr_of_eventuallyEq hw
  rw [lap_def, lap_def, dx_eq_pderiv, dy_eq_pderiv,
    pderiv_congr_of_eventuallyEq hx, pderiv_congr_of_eventuallyEq hy]

private lemma adjEulerOp_sub {u p₁ p₂ : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hp₁ : ContDiffAt ℝ 3 p₁ z) (hp₂ : ContDiffAt ℝ 3 p₂ z) :
    adjEulerOp u (fun w ↦ p₁ w - p₂ w) z = adjEulerOp u p₁ z - adjEulerOp u p₂ z := by
  have h_ev : (fun w ↦ dt (fun v ↦ p₁ v - p₂ v) w - jacobi u (fun v ↦ p₁ v - p₂ v) w) =ᶠ[𝓝 z]
      fun w ↦ (dt p₁ w - jacobi u p₁ w) - (dt p₂ w - jacobi u p₂ w) := by
    filter_upwards [hp₁.eventually (by simp), hp₂.eventually (by simp)] with w h1 h2
    have d1 := h1.differentiableAt (by norm_num)
    have d2 := h2.differentiableAt (by norm_num)
    rw [dt_eq_pderiv, pderiv_sub d1 d2, jacobi_sub_right u p₁ p₂ d1 d2,
      ← dt_eq_pderiv, ← dt_eq_pderiv]
    ring
  have hc1 : ContDiffAt ℝ 2 (fun w ↦ dt p₁ w - jacobi u p₁ w) z :=
    (contDiffAt_pderiv hp₁ (by norm_num)).sub (contDiffAt_jacobi hu hp₁ (by norm_num))
  have hc2 : ContDiffAt ℝ 2 (fun w ↦ dt p₂ w - jacobi u p₂ w) z :=
    (contDiffAt_pderiv hp₂ (by norm_num)).sub (contDiffAt_jacobi hu hp₂ (by norm_num))
  rw [adjEulerOp_def, lap_congr_of_eventuallyEq h_ev, lap_sub hc1 hc2,
    jacobi_sub_right _ _ _ (diffAt_c3 hp₁) (diffAt_c3 hp₂), adjEulerOp_def, adjEulerOp_def]
  ring

private lemma adjEulerOp_const_mul (c : ℝ) {u p : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hp : ContDiffAt ℝ 3 p z) :
    adjEulerOp u (fun w ↦ c * p w) z = c * adjEulerOp u p z := by
  have h_ev : (fun w ↦ dt (fun v ↦ c * p v) w - jacobi u (fun v ↦ c * p v) w) =ᶠ[𝓝 z]
      fun w ↦ c * (dt p w - jacobi u p w) := by
    filter_upwards [hp.eventually (by simp)] with w hw
    have dp := hw.differentiableAt (by norm_num)
    rw [dt_eq_pderiv, pderiv_const_mul c dp, jacobi_const_mul_right c u p dp, ← dt_eq_pderiv]
    ring
  have hc : ContDiffAt ℝ 2 (fun w ↦ dt p w - jacobi u p w) z :=
    (contDiffAt_pderiv hp (by norm_num)).sub (contDiffAt_jacobi hu hp (by norm_num))
  rw [adjEulerOp_def, lap_congr_of_eventuallyEq h_ev, lap_const_mul c hc,
    jacobi_const_mul_right c _ _ (diffAt_c3 hp), adjEulerOp_def]
  ring

private lemma adjEulerOp_time_mul_u {u : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) :
    adjEulerOp u (fun w ↦ w 0 * u w) z = -lap u z - z 0 * eulerEqOp u z := by
  have hdt_ev : dt (fun w ↦ w 0 * u w) =ᶠ[𝓝 z] fun w ↦ u w + w 0 * dt u w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    rw [dt_eq_pderiv, pderiv_mul (diffAt_coord 0) (hw.differentiableAt (by norm_num)), pderiv_coord]
    simp
  have hx_ev : dx (fun w ↦ w 0 * u w) =ᶠ[𝓝 z] fun w ↦ w 0 * dx u w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    rw [dx_eq_pderiv, pderiv_mul (diffAt_coord 0) (hw.differentiableAt (by norm_num)), pderiv_coord]
    simp
  have hy_ev : dy (fun w ↦ w 0 * u w) =ᶠ[𝓝 z] fun w ↦ w 0 * dy u w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    rw [dy_eq_pderiv, pderiv_mul (diffAt_coord 0) (hw.differentiableAt (by norm_num)), pderiv_coord]
    simp
  have hdiff_ev : (fun w ↦ dt (fun v ↦ v 0 * u v) w - jacobi u (fun v ↦ v 0 * u v) w) =ᶠ[𝓝 z]
      fun w ↦ u w + w 0 * dt u w := by
    filter_upwards [hdt_ev, hx_ev, hy_ev] with w hwt hwx hwy
    rw [hwt, jacobi_def, hwx, hwy]
    ring
  have hl0 : lap (fun w : Spacetime ↦ w 0) z = 0 := by
    have hx0 : dx (fun w : Spacetime ↦ w 0) = fun _ ↦ 0 := by
      ext w; rw [dx_eq_pderiv, pderiv_coord]; simp
    have hy0 : dy (fun w : Spacetime ↦ w 0) = fun _ ↦ 0 := by
      ext w; rw [dy_eq_pderiv, pderiv_coord]; simp
    rw [lap_def, hx0, hy0, dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const, add_zero]
  rw [adjEulerOp_def, lap_congr_of_eventuallyEq hdiff_ev,
    lap_add (hu.of_le (by norm_num)) ((contDiffAt_coord 0).mul
      (contDiffAt_pderiv hu (by norm_num))),
    lap_mul (contDiffAt_coord 0) (contDiffAt_pderiv hu (by norm_num)), hl0,
    jacobi_def, eulerEqOp_def, jacobi_def]
  rw [hx_ev.eq_of_nhds, hy_ev.eq_of_nhds]
  simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_coord]
  norm_num
  ring

private lemma lap_radSq (z : Spacetime) :
    lap (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) z = 4 := by
  have hx1 : dx (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) = fun w ↦ 2 * w 1 := by
    ext w
    rw [dx_eq_pderiv, pderiv_add (diffAt_coord_sq 1) (diffAt_coord_sq 2),
      pderiv_sq (diffAt_coord 1), pderiv_sq (diffAt_coord 2), pderiv_coord, pderiv_coord]
    norm_num
  have hy1 : dy (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) = fun w ↦ 2 * w 2 := by
    ext w
    rw [dy_eq_pderiv, pderiv_add (diffAt_coord_sq 1) (diffAt_coord_sq 2),
      pderiv_sq (diffAt_coord 1), pderiv_sq (diffAt_coord 2), pderiv_coord, pderiv_coord]
    norm_num
  rw [lap_def, hx1, hy1, dx_eq_pderiv, dy_eq_pderiv, pderiv_const_mul 2 (diffAt_coord 1),
    pderiv_const_mul 2 (diffAt_coord 2), pderiv_coord, pderiv_coord]
  norm_num

private lemma adjEulerOp_time_mul_radSq {u : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) :
    adjEulerOp u (fun w ↦ w 0 * (w 1 ^ 2 + w 2 ^ 2)) z = -4 := by
  let r : Spacetime → ℝ := fun w ↦ w 0 * (w 1 ^ 2 + w 2 ^ 2)
  have hr : ContDiffAt ℝ 3 r z :=
    (contDiffAt_coord 0).mul (((contDiffAt_coord 1).pow 2).add ((contDiffAt_coord 2).pow 2))
  have hdt : dt r = fun w ↦ w 1 ^ 2 + w 2 ^ 2 := by
    ext w
    change pderiv 0 (fun v ↦ v 0 * (v 1 ^ 2 + v 2 ^ 2)) w = _
    rw [pderiv_mul (diffAt_coord 0) diffAt_radSq,
      pderiv_add (diffAt_coord_sq 1) (diffAt_coord_sq 2),
      pderiv_sq (diffAt_coord 1), pderiv_sq (diffAt_coord 2),
      pderiv_coord, pderiv_coord, pderiv_coord]
    norm_num
  have hdx : dx r = fun w ↦ 2 * w 0 * w 1 := by
    ext w
    change pderiv 1 (fun v ↦ v 0 * (v 1 ^ 2 + v 2 ^ 2)) w = _
    rw [pderiv_mul (diffAt_coord 0) diffAt_radSq,
      pderiv_add (diffAt_coord_sq 1) (diffAt_coord_sq 2),
      pderiv_sq (diffAt_coord 1), pderiv_sq (diffAt_coord 2),
      pderiv_coord, pderiv_coord, pderiv_coord]
    norm_num
    ring
  have hdy : dy r = fun w ↦ 2 * w 0 * w 2 := by
    ext w
    change pderiv 2 (fun v ↦ v 0 * (v 1 ^ 2 + v 2 ^ 2)) w = _
    rw [pderiv_mul (diffAt_coord 0) diffAt_radSq,
      pderiv_add (diffAt_coord_sq 1) (diffAt_coord_sq 2),
      pderiv_sq (diffAt_coord 1), pderiv_sq (diffAt_coord 2),
      pderiv_coord, pderiv_coord, pderiv_coord]
    norm_num
    ring
  have hlap_r : lap r = fun w ↦ 4 * w 0 := by
    ext w
    rw [lap_def, hdx, hdy, dx_eq_pderiv, dy_eq_pderiv,
      pderiv_mul ((differentiableAt_const 2).fun_mul (diffAt_coord 0)) (diffAt_coord 1),
      pderiv_mul ((differentiableAt_const 2).fun_mul (diffAt_coord 0)) (diffAt_coord 2),
      pderiv_const_mul 2 (diffAt_coord 0), pderiv_const_mul 2 (diffAt_coord 0),
      pderiv_coord, pderiv_coord, pderiv_coord, pderiv_coord]
    norm_num
    ring
  rw [adjEulerOp_eq hu hr, hdt, lap_radSq z, hdx, hdy, hlap_r]
  simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv,
    pderiv_mul ((differentiableAt_const 2).fun_mul (diffAt_coord 0)) (diffAt_coord 1),
    pderiv_mul ((differentiableAt_const 2).fun_mul (diffAt_coord 0)) (diffAt_coord 2),
    pderiv_const_mul 2 (diffAt_coord 0), pderiv_const_mul 4 (diffAt_coord 0), pderiv_coord]
  rw [pderiv_comm (hu.of_le (by norm_num)) 2 1]
  norm_num

/-- Off-shell formal adjoint identity for the repaired nonlocal cosymmetry `p_0`:
`\tilde{\ell}^*(p_0) = (\mu + 2\varepsilon) t F[u] - \Delta G_1 - G_2`. -/
theorem adjEulerOp_realNonlocalCosym {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 3 u z) (hs : ContDiffAt ℝ 3 s z) :
    adjEulerOp u (realNonlocalCosym lam mu eps u s) z =
      (mu + 2 * eps) * z 0 * eulerEqOp u z -
        lap (realCoveringOp₁ eps u s) z -
        realCoveringOp₂ lam mu eps u s z := by
  have htu : ContDiffAt ℝ 3 (fun w ↦ w 0 * u w) z := (contDiffAt_coord 0).mul hu
  have htr : ContDiffAt ℝ 3 (fun w ↦ w 0 * (w 1 ^ 2 + w 2 ^ 2)) z :=
    (contDiffAt_coord 0).mul (((contDiffAt_coord 1).pow 2).add ((contDiffAt_coord 2).pow 2))
  have hp0_eq : realNonlocalCosym lam mu eps u s =
      fun w ↦ (s w - (mu + 2 * eps) * (w 0 * u w)) -
        ((1 / 4 : ℝ) * lam) * (w 0 * (w 1 ^ 2 + w 2 ^ 2)) := by
    ext w; rw [realNonlocalCosym_def]; ring
  have hs_adj : adjEulerOp u s z =
      -lap (realCoveringOp₁ eps u s) z - eps * eulerScale (lap u) z -
        2 * eps * lap u z - jacobi (lap u) s z := by
    have hG1_ev : (fun w ↦ dt s w - jacobi u s w) =ᶠ[𝓝 z]
        fun w ↦ realCoveringOp₁ eps u s w + eps * eulerScale u w := by
      filter_upwards with w
      rw [realCoveringOp₁_def]; ring
    have hcG1 : ContDiffAt ℝ 2 (realCoveringOp₁ eps u s) z := by
      have heq : realCoveringOp₁ eps u s =
          fun w ↦ dt s w - jacobi u s w - eps * eulerScale u w :=
        funext (realCoveringOp₁_def eps u s)
      rw [heq]
      exact ((contDiffAt_pderiv hs (by norm_num)).sub (contDiffAt_jacobi hu hs (by norm_num))).sub
        (contDiffAt_const.mul (contDiffAt_eulerScale hu (by norm_num)))
    rw [adjEulerOp_def, lap_congr_of_eventuallyEq hG1_ev,
      lap_add hcG1 (contDiffAt_const.mul (contDiffAt_eulerScale hu (by norm_num))),
      lap_const_mul eps (contDiffAt_eulerScale hu (by norm_num)), lap_eulerScale hu]
    ring
  rw [hp0_eq,
    adjEulerOp_sub hu (hs.sub (contDiffAt_const.mul htu)) (contDiffAt_const.mul htr),
    adjEulerOp_sub hu hs (contDiffAt_const.mul htu),
    adjEulerOp_const_mul (mu + 2 * eps) hu htu,
    adjEulerOp_const_mul ((1 / 4 : ℝ) * lam) hu htr,
    hs_adj, adjEulerOp_time_mul_u hu, adjEulerOp_time_mul_radSq hu, realCoveringOp₂_def]
  ring

/-- On-shell cosymmetry property: for any solution `(u, s)` of the real-variable covering system
on `U`, `realNonlocalCosym lam mu eps u s` solves the cotangent covering equation
`\tilde{\ell}^*(p_0) = 0` on `U`. -/
theorem realNonlocalCosym_isCotangent {U : Set Spacetime} {lam mu eps : ℝ}
    {u s : Spacetime → ℝ} (h : IsRealCoveringSolutionOn U lam mu eps u s) :
    ∀ z ∈ U, adjEulerOp u (realNonlocalCosym lam mu eps u s) z = 0 := by
  rcases isRealCoveringSolutionOn_iff.mp h with ⟨heu, hs4, hcov⟩
  rcases isEulerEqSolutionOn_iff.mp heu with ⟨hU, hu4, heuler⟩
  intro z hz
  have hmem := hU.mem_nhds hz
  have hu3 : ContDiffAt ℝ 3 u z := (hu4.contDiffAt hmem).of_le (by norm_num)
  have hs3 : ContDiffAt ℝ 3 s z := (hs4.contDiffAt hmem).of_le (by norm_num)
  have hG1_zero : lap (realCoveringOp₁ eps u s) z = 0 := by
    have hev : realCoveringOp₁ eps u s =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hmem] with w hw using (hcov w hw).1
    rw [lap_congr_of_eventuallyEq hev, lap_const_zero]
  rw [adjEulerOp_realNonlocalCosym hu3 hs3, heuler z hz, hG1_zero, (hcov z hz).2]
  ring

/-- Frobenius compatibility identity for the real-variable differential covering over the 2D Euler
equation:
`D_t G_2 - J(\Delta u, G_1) - J(u, G_2) - J(F[u], s) = -\mu F[u] + \varepsilon E(F[u])`. -/
theorem realCovering_frobenius_compat {lam mu eps : ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 2 s z) :
    dt (realCoveringOp₂ lam mu eps u s) z -
        jacobi (lap u) (realCoveringOp₁ eps u s) z -
        jacobi u (realCoveringOp₂ lam mu eps u s) z -
        jacobi (eulerEqOp u) s z =
      -mu * eulerEqOp u z + eps * eulerScale (eulerEqOp u) z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hlapu2 : ContDiffAt ℝ 2 (lap u) z := contDiffAt_lap hu (by norm_num)
  have hdt_lapu_ev : dt (lap u) =ᶠ[𝓝 z] lap (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dt_lap_eq_lap_dt (hw.of_le (by norm_num))
  have hdt_G2 : dt (realCoveringOp₂ lam mu eps u s) z =
      jacobi (lap (dt u)) s z + jacobi (lap u) (dt s) z -
        (mu * lap (dt u) z - eps * eulerScale (lap (dt u)) z) := by
    have hd_jac : DifferentiableAt ℝ (jacobi (lap u) s) z :=
      (contDiffAt_jacobi hlapu2 hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_lapu : DifferentiableAt ℝ (lap u) z := diffAt_c2 hlapu2
    have hd_elapu : DifferentiableAt ℝ (eulerScale (lap u)) z :=
      (contDiffAt_eulerScale hlapu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_rhs : DifferentiableAt ℝ
        (fun w ↦ lam + mu * lap u w - eps * eulerScale (lap u) w) z :=
      ((differentiableAt_const lam).fun_add ((differentiableAt_const mu).fun_mul hd_lapu)).fun_sub
        ((differentiableAt_const eps).fun_mul hd_elapu)
    have hjac_congr : jacobi (dt (lap u)) s z = jacobi (lap (dt u)) s z := by
      rw [jacobi_def, jacobi_def]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdt_lapu_ev]
    have heul_congr : eulerScale (dt (lap u)) z = eulerScale (lap (dt u)) z := by
      rw [eulerScale_def, eulerScale_def, hdt_lapu_ev.eq_of_nhds]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdt_lapu_ev]
    rw [show realCoveringOp₂ lam mu eps u s = _ from funext (realCoveringOp₂_def lam mu eps u s),
      dt_eq_pderiv, pderiv_sub hd_jac hd_rhs, pderiv_jacobi hlapu2 hs 0, hjac_congr,
      pderiv_sub ((differentiableAt_const lam).fun_add
        ((differentiableAt_const mu).fun_mul hd_lapu))
        ((differentiableAt_const eps).fun_mul hd_elapu),
      pderiv_add (differentiableAt_const lam) ((differentiableAt_const mu).fun_mul hd_lapu),
      pderiv_const, pderiv_const_mul mu hd_lapu, pderiv_const_mul eps hd_elapu,
      show pderiv 0 (lap u) z = dt (lap u) z from rfl,
      show pderiv 0 (eulerScale (lap u)) z = dt (eulerScale (lap u)) z from rfl,
      dt_lap_eq_lap_dt hu3, dt_eulerScale hlapu2, heul_congr]
    ring
  have hjac_G1 : jacobi (lap u) (realCoveringOp₁ eps u s) z =
      jacobi (lap u) (dt s) z - jacobi (lap u) (jacobi u s) z -
        eps * jacobi (lap u) (eulerScale u) z := by
    have hd_dts : DifferentiableAt ℝ (dt s) z := diffAt_p1_c2 hs 0
    have hd_jus : DifferentiableAt ℝ (jacobi u s) z :=
      (contDiffAt_jacobi hu2 hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_eu : DifferentiableAt ℝ (eulerScale u) z :=
      (contDiffAt_eulerScale hu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [show realCoveringOp₁ eps u s = _ from funext (realCoveringOp₁_def eps u s),
      jacobi_sub_right _ _ _ (hd_dts.fun_sub hd_jus) ((differentiableAt_const eps).fun_mul hd_eu),
      jacobi_sub_right _ _ _ hd_dts hd_jus, jacobi_const_mul_right eps _ _ hd_eu]
  have hjac_G2 : jacobi u (realCoveringOp₂ lam mu eps u s) z =
      jacobi u (jacobi (lap u) s) z - mu * jacobi u (lap u) z +
        eps * jacobi u (eulerScale (lap u)) z := by
    have hd_jlus : DifferentiableAt ℝ (jacobi (lap u) s) z :=
      (contDiffAt_jacobi hlapu2 hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_lapu : DifferentiableAt ℝ (lap u) z := diffAt_c2 hlapu2
    have hd_elapu : DifferentiableAt ℝ (eulerScale (lap u)) z :=
      (contDiffAt_eulerScale hlapu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hconst : jacobi u (fun _ ↦ lam) z = 0 := by
      rw [jacobi_def]; simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]; ring
    rw [show realCoveringOp₂ lam mu eps u s = _ from funext (realCoveringOp₂_def lam mu eps u s),
      jacobi_sub_right _ _ _ hd_jlus
        (((differentiableAt_const lam).fun_add
          ((differentiableAt_const mu).fun_mul hd_lapu)).fun_sub
          ((differentiableAt_const eps).fun_mul hd_elapu)),
      jacobi_sub_right _ _ _
        ((differentiableAt_const lam).fun_add ((differentiableAt_const mu).fun_mul hd_lapu))
        ((differentiableAt_const eps).fun_mul hd_elapu),
      jacobi_add_right _ _ _ (differentiableAt_const lam)
        ((differentiableAt_const mu).fun_mul hd_lapu),
      hconst, jacobi_const_mul_right mu _ _ hd_lapu, jacobi_const_mul_right eps _ _ hd_elapu]
    ring
  have hjac_F : jacobi (eulerEqOp u) s z =
      jacobi (lap (dt u)) s z - jacobi (jacobi u (lap u)) s z := by
    have hd_lapdtu : DifferentiableAt ℝ (lap (dt u)) z :=
      (contDiffAt_lap (contDiffAt_pderiv hu (m := 3) (by norm_num)) (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hd_julapu : DifferentiableAt ℝ (jacobi u (lap u)) z :=
      (contDiffAt_jacobi hu2 hlapu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [show eulerEqOp u = _ from funext (eulerEqOp_def u),
      jacobi_sub_left _ _ _ hd_lapdtu hd_julapu]
  have hji := jacobi_identity hu2 hlapu2 hs
  have hji_sym :
      jacobi (lap u) (jacobi u s) z - jacobi u (jacobi (lap u) s) z +
        jacobi (jacobi u (lap u)) s z = 0 := by
    have h1 : jacobi (jacobi s u) (lap u) z = jacobi (lap u) (jacobi u s) z := by
      have hs_eq : jacobi s u = fun w ↦ -jacobi u s w := funext fun w ↦ jacobi_antisymm s u w
      rw [jacobi_antisymm (jacobi s u) (lap u), hs_eq, jacobi_def, jacobi_def]
      simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_neg]
      ring
    have h2 : jacobi (jacobi (lap u) s) u z = -jacobi u (jacobi (lap u) s) z :=
      jacobi_antisymm (jacobi (lap u) s) u z
    linarith
  have heul_F : eulerScale (eulerEqOp u) z =
      eulerScale (lap (dt u)) z + jacobi (lap u) (eulerScale u) z -
        jacobi u (eulerScale (lap u)) z := by
    have hd_lapdtu : DifferentiableAt ℝ (lap (dt u)) z :=
      (contDiffAt_lap (contDiffAt_pderiv hu (m := 3) (by norm_num)) (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hd_julapu : DifferentiableAt ℝ (jacobi u (lap u)) z :=
      (contDiffAt_jacobi hu2 hlapu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [show eulerEqOp u = _ from funext (eulerEqOp_def u),
      eulerScale_sub hd_lapdtu hd_julapu, eulerScale_jacobi hu2 hlapu2,
      jacobi_antisymm (eulerScale u) (lap u)]
    ring
  rw [hdt_G2, hjac_G1, hjac_G2, hjac_F, heul_F, eulerEqOp_def]
  linarith

/-! ### 3. `s_{xx}`-Independence on Covering Solutions (Line 599) -/

/-- Auxiliary shift `(\mu + 2\varepsilon) t u + \frac{1}{4}\lambda t (x^2 + y^2)` relating the
covering potential `s` to the nonlocal cosymmetry `p_0`. -/
def realCosymShift (lam mu eps : ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (mu + 2 * eps) * z 0 * u z + (1 / 4 : ℝ) * lam * z 0 * (z 1 ^ 2 + z 2 ^ 2)

/-- First flux component `N_1` reduced on the real covering system (`s_t` and `s_y` eliminated),
depending on the pseudopotential `s` solely through `(s(z), s_x(z))` and independent of `s_{xx}`. -/
def realReducedK₁ (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (dy q z * lap u z + lap q z * dy u z - dx q z * dxy u z - dxy q z * dx u z) * s z +
    (q z * lap u z - dx q z * dx u z) *
      ((dy (lap u) z * dx s z + lam + mu * lap u z - eps * eulerScale (lap u) z) /
        dx (lap u) z) +
    q z * eps * dx (eulerScale u) z - dx q z * eps * eulerScale u z -
    realCanonicalK₁ u q (realCosymShift lam mu eps u) z

theorem realReducedK₁_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) :
    realReducedK₁ lam mu eps u q s z =
      (dy q z * lap u z + lap q z * dy u z - dx q z * dxy u z - dxy q z * dx u z) * s z +
        (q z * lap u z - dx q z * dx u z) *
          ((dy (lap u) z * dx s z + lam + mu * lap u z - eps * eulerScale (lap u) z) /
            dx (lap u) z) +
        q z * eps * dx (eulerScale u) z - dx q z * eps * eulerScale u z -
        realCanonicalK₁ u q (realCosymShift lam mu eps u) z := rfl

/-- Second flux component `N_2` reduced on the real covering system (`s_t` eliminated), depending
on the pseudopotential `s` solely through `(s(z), s_x(z))` and independent of `s_{xx}`. -/
def realReducedK₂ (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  (-dy (dy q) z * dx u z - dx q z * dy (dy u) z) * s z +
    (dx q z * dx u z - q z * lap u z) * dx s z +
    q z * eps * dy (eulerScale u) z - dy q z * eps * eulerScale u z -
    realCanonicalK₂ u q (realCosymShift lam mu eps u) z

theorem realReducedK₂_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) (z : Spacetime) :
    realReducedK₂ lam mu eps u q s z =
      (-dy (dy q) z * dx u z - dx q z * dy (dy u) z) * s z +
        (dx q z * dx u z - q z * lap u z) * dx s z +
        q z * eps * dy (eulerScale u) z - dy q z * eps * eulerScale u z -
        realCanonicalK₂ u q (realCosymShift lam mu eps u) z := rfl

/-- The reduced real-variable nonlocal conservation 2-form on covering solutions, whose
coefficients depend on `s` solely through `(s, s_x)` and are independent of `s_{xx}`. -/
def realReducedCL (lam mu eps : ℝ) (u q s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun z ↦ lap q z * realNonlocalCosym lam mu eps u s z)
    (realReducedK₁ lam mu eps u q s) (realReducedK₂ lam mu eps u q s)

theorem realReducedCL_def (lam mu eps : ℝ) (u q s : Spacetime → ℝ) :
    realReducedCL lam mu eps u q s =
      twoForm (fun z ↦ lap q z * realNonlocalCosym lam mu eps u s z)
        (realReducedK₁ lam mu eps u q s) (realReducedK₂ lam mu eps u q s) := rfl

/-- Explicit `s_{xx}`-independence: if two pseudopotentials `s₁, s₂` share the same value and
`x`-derivative at `z` (`s₁ z = s₂ z`, `dx s₁ z = dx s₂ z`), then `realReducedCL` takes the
identical 2-form value at `z` regardless of any second derivatives of `s₁` or `s₂`. -/
theorem realReducedCL_congr_jet {lam mu eps : ℝ} {u q s₁ s₂ : Spacetime → ℝ} {z : Spacetime}
    (h0 : s₁ z = s₂ z) (hx : dx s₁ z = dx s₂ z) :
    realReducedCL lam mu eps u q s₁ z = realReducedCL lam mu eps u q s₂ z := by
  rw [realReducedCL_def, realReducedCL_def, twoForm_eq_iff,
    realNonlocalCosym_def, realNonlocalCosym_def, realReducedK₁_def, realReducedK₁_def,
    realReducedK₂_def, realReducedK₂_def, h0, hx]
  exact ⟨rfl, rfl, rfl⟩

private lemma realCanonicalK₁_sub {u q p₁ p₂ : Spacetime → ℝ} {z : Spacetime}
    (hp₁ : ContDiffAt ℝ 3 p₁ z) (hp₂ : ContDiffAt ℝ 3 p₂ z) :
    realCanonicalK₁ u q (fun w ↦ p₁ w - p₂ w) z =
      realCanonicalK₁ u q p₁ z - realCanonicalK₁ u q p₂ z := by
  have hp1_0 := diffAt_c3 hp₁; have hp2_0 := diffAt_c3 hp₂
  have hp1_1 := diffAt_p1_c3 hp₁; have hp2_1 := diffAt_p1_c3 hp₂
  have hd_sub (i : Fin 3) : pderiv i (fun w ↦ p₁ w - p₂ w) =ᶠ[𝓝 z]
      fun w ↦ pderiv i p₁ w - pderiv i p₂ w := by
    filter_upwards [hp₁.eventually (by simp), hp₂.eventually (by simp)] with w hw1 hw2
    exact pderiv_sub (diffAt_c3 hw1) (diffAt_c3 hw2)
  have h10 : dx (dt fun w ↦ p₁ w - p₂ w) z = dx (dt p₁) z - dx (dt p₂) z := by
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq (hd_sub 0), pderiv_sub (hp1_1 0) (hp2_1 0)]
  have h11 : dx (dx fun w ↦ p₁ w - p₂ w) z = dx (dx p₁) z - dx (dx p₂) z := by
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq (hd_sub 1), pderiv_sub (hp1_1 1) (hp2_1 1)]
  have h12 : dxy (fun w ↦ p₁ w - p₂ w) z = dxy p₁ z - dxy p₂ z :=
    dxy_sub (hp₁.of_le (by norm_num)) (hp₂.of_le (by norm_num))
  rw [realCanonicalK₁_def, realCanonicalK₁_def, realCanonicalK₁_def, h10, h11, h12]
  simp only [dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv, pderiv_sub hp1_0 hp2_0]
  ring

private lemma realCanonicalK₂_sub {u q p₁ p₂ : Spacetime → ℝ} {z : Spacetime}
    (hp₁ : ContDiffAt ℝ 3 p₁ z) (hp₂ : ContDiffAt ℝ 3 p₂ z) :
    realCanonicalK₂ u q (fun w ↦ p₁ w - p₂ w) z =
      realCanonicalK₂ u q p₁ z - realCanonicalK₂ u q p₂ z := by
  have hp1_0 := diffAt_c3 hp₁; have hp2_0 := diffAt_c3 hp₂
  have hp1_1 := diffAt_p1_c3 hp₁; have hp2_1 := diffAt_p1_c3 hp₂
  have hd_sub (i : Fin 3) : pderiv i (fun w ↦ p₁ w - p₂ w) =ᶠ[𝓝 z]
      fun w ↦ pderiv i p₁ w - pderiv i p₂ w := by
    filter_upwards [hp₁.eventually (by simp), hp₂.eventually (by simp)] with w hw1 hw2
    exact pderiv_sub (diffAt_c3 hw1) (diffAt_c3 hw2)
  have h20 : dy (dt fun w ↦ p₁ w - p₂ w) z = dy (dt p₁) z - dy (dt p₂) z := by
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq (hd_sub 0), pderiv_sub (hp1_1 0) (hp2_1 0)]
  have h22 : dy (dy fun w ↦ p₁ w - p₂ w) z = dy (dy p₁) z - dy (dy p₂) z := by
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq (hd_sub 2), pderiv_sub (hp1_1 2) (hp2_1 2)]
  have h12 : dxy (fun w ↦ p₁ w - p₂ w) z = dxy p₁ z - dxy p₂ z :=
    dxy_sub (hp₁.of_le (by norm_num)) (hp₂.of_le (by norm_num))
  rw [realCanonicalK₂_def, realCanonicalK₂_def, realCanonicalK₂_def, h20, h22, h12]
  simp only [dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv, pderiv_sub hp1_0 hp2_0]
  ring

/-- Along any covering solution `(u, s)` on an open set `U` where `\Delta u_x(z) \ne 0`, the
repaired canonical conservation law `\tilde{\Omega}_{q, p_0}` equals the explicit reduced 2-form
`realReducedCL` (hence is independent of `s_{xx}`). -/
theorem realCanonicalCL_eq_realReducedCL_on_covering {U : Set Spacetime} {lam mu eps : ℝ}
    {u q s : Spacetime → ℝ} (h : IsRealCoveringSolutionOn U lam mu eps u s)
    {z : Spacetime} (hz : z ∈ U) (hdux : dx (lap u) z ≠ 0) :
    realCanonicalCL u q (realNonlocalCosym lam mu eps u s) z =
      realReducedCL lam mu eps u q s z := by
  rcases isRealCoveringSolutionOn_iff.mp h with ⟨heu, hs4, hcov⟩
  rcases isEulerEqSolutionOn_iff.mp heu with ⟨hU, hu4, -⟩
  have hmem := hU.mem_nhds hz
  have hu3 : ContDiffAt ℝ 3 u z := (hu4.contDiffAt hmem).of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu3.of_le (by norm_num)
  have hs3 : ContDiffAt ℝ 3 s z := (hs4.contDiffAt hmem).of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s z := hs3.of_le (by norm_num)
  have hsh3 : ContDiffAt ℝ 3 (realCosymShift lam mu eps u) z :=
    ((contDiffAt_const.mul (contDiffAt_coord 0)).mul hu3).add
      ((contDiffAt_const.mul (contDiffAt_coord 0)).mul
        (((contDiffAt_coord 1).pow 2).add ((contDiffAt_coord 2).pow 2)))
  have hp0_eq : realNonlocalCosym lam mu eps u s =
      fun w ↦ s w - realCosymShift lam mu eps u w := by
    ext w; rw [realNonlocalCosym_def, realCosymShift]; ring
  have hG1_ev : dt s =ᶠ[𝓝 z] fun w ↦ jacobi u s w + eps * eulerScale u w := by
    filter_upwards [hmem] with w hw
    have h0 := (hcov w hw).1
    rw [realCoveringOp₁_def] at h0
    linarith
  have hd_dts_x : dx (dt s) z = dx (jacobi u s) z + eps * dx (eulerScale u) z := by
    have hd_jus := (contDiffAt_jacobi hu2 hs2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_eu := (contDiffAt_eulerScale hu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hG1_ev,
      pderiv_add hd_jus ((differentiableAt_const eps).fun_mul hd_eu),
      pderiv_const_mul eps hd_eu]
  have hd_dts_y : dy (dt s) z = dy (jacobi u s) z + eps * dy (eulerScale u) z := by
    have hd_jus := (contDiffAt_jacobi hu2 hs2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_eu := (contDiffAt_eulerScale hu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq hG1_ev,
      pderiv_add hd_jus ((differentiableAt_const eps).fun_mul hd_eu),
      pderiv_const_mul eps hd_eu]
  have hsy : dy s z =
      (dy (lap u) z * dx s z + lam + mu * lap u z - eps * eulerScale (lap u) z) /
        dx (lap u) z := by
    have h0 := (hcov z hz).2
    rw [realCoveringOp₂_def, jacobi_def] at h0
    field_simp [hdux]
    linarith
  have hdts0 : dt s z = jacobi u s z + eps * eulerScale u z := hG1_ev.eq_of_nhds
  rw [realCanonicalCL_def, realReducedCL_def, twoForm_eq_iff]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [lap_def, dx_eq_pderiv, dy_eq_pderiv] at hsy
    rw [hp0_eq, realCanonicalK₁_sub hs3 hsh3, realReducedK₁_def, realCanonicalK₁_def,
      hd_dts_x, hdts0, show dx (jacobi u s) z = pderiv 1 (jacobi u s) z from rfl,
      pderiv_jacobi hu2 hs2 1]
    simp only [jacobi_def, lap_def, dxy_def, dx_eq_pderiv, dy_eq_pderiv]
    rw [hsy, pderiv_comm hu2 2 1, pderiv_comm hs2 2 1]
    ring
  · rw [hp0_eq, realCanonicalK₂_sub hs3 hsh3, realReducedK₂_def, realCanonicalK₂_def,
      hd_dts_y, hdts0, show dy (jacobi u s) z = pderiv 2 (jacobi u s) z from rfl,
      pderiv_jacobi hu2 hs2 2]
    simp only [jacobi_def, lap_def, dxy_def, dx_eq_pderiv, dy_eq_pderiv]
    ring

/-! ### 4. Printed Source Counterexamples (Lines 580, 590, 597) -/

/-- Verbatim printed `N_1` component (`Morozov_ncls_for_Euler_eq.tex`, line 580), which prints
`+\Delta q_y p` in place of `+\Delta u\, q_y p`. -/
def printedRealCanonicalK₁ (u q p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  q z * dx (dt p) z - dx q z * dt p z +
    dy u z * (lap q z * p z - dx q z * dx p z + q z * dx (dx p) z) +
    lap (dy q) z * p z -
    dx u z * (q z * dxy p z + dxy q z * p z) -
    dxy u z * (dx q z * p z - q z * dx p z) +
    dy (dy u) z * q z * dy p z

/-- Verbatim printed `N_2` component (`Morozov_ncls_for_Euler_eq.tex`, line 590), which prints
`-q p_y` in place of `-q p_{yy}` inside the `u_x(\dots)` bracket. -/
def printedRealCanonicalK₂ (u q p : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  q z * dy (dt p) z - dy q z * dt p z +
    dx u z * (dy q z * dy p z - q z * dy p z + dx q z * dx p z - dy (dy q) z * p z) +
    dy u z * (q z * dxy p z - dy q z * dx p z) -
    dx (dx u) z * q z * dx p z -
    dy (dy u) z * dx q z * p z -
    dxy u z * q z * dy p z

/-- Verbatim printed real-variable canonical 2-form `\tilde{\Omega}_{q,p}^{\mathrm{printed}}`. -/
def printedRealCanonicalCL (u q p : Spacetime → ℝ) : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  twoForm (fun z ↦ lap q z * p z) (printedRealCanonicalK₁ u q p) (printedRealCanonicalK₂ u q p)

/-- Verbatim printed nonlocal cosymmetry (`Morozov_ncls_for_Euler_eq.tex`, line 597), omitting the
time factor `t` on the quadratic term `-\frac{1}{4}\lambda (x^2 + y^2)`. -/
def printedRealNonlocalCosym (lam mu eps : ℝ) (u s : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  s z - (mu + 2 * eps) * z 0 * u z - (1 / 4 : ℝ) * lam * (z 1 ^ 2 + z 2 ^ 2)

private lemma pderiv_radSq (i : Fin 3) (z : Spacetime) :
    pderiv i (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) z =
      (if (1 : Fin 3) = i then 2 * z 1 else 0) + (if (2 : Fin 3) = i then 2 * z 2 else 0) := by
  rw [pderiv_add (diffAt_coord_sq 1) (diffAt_coord_sq 2),
    pderiv_sq (diffAt_coord 1), pderiv_sq (diffAt_coord 2), pderiv_coord, pderiv_coord]
  fin_cases i <;> simp

private lemma pderiv_radSqSq (i : Fin 3) (z : Spacetime) :
    pderiv i (fun w : Spacetime ↦ (w 1 ^ 2 + w 2 ^ 2) ^ 2) z =
      2 * (z 1 ^ 2 + z 2 ^ 2) * pderiv i (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) z :=
  pderiv_sq diffAt_radSq i

/-- Counterexample to the verbatim printed `\tilde{\Omega}_{q,p}` (`Morozov_ncls_for_Euler_eq.tex`,
lines 580 and 590): for smooth radial Whitney-sum solutions `u(t,x,y) = x^2 + y^2` and
`q(t,x,y) = p(t,x,y) = (x^2 + y^2)^2` on all of `\mathbb{R}^3`, the printed 2-form fails to be
horizontally closed at `z = (0, 1, 1)`. -/
theorem printedRealCanonicalCL_not_closed_on_whitneySum :
    let u : Spacetime → ℝ := fun w ↦ w 1 ^ 2 + w 2 ^ 2
    let q : Spacetime → ℝ := fun w ↦ (w 1 ^ 2 + w 2 ^ 2) ^ 2
    IsEulerWhitneySumSolutionOn Set.univ u q q ∧
      extDeriv (printedRealCanonicalCL u q q) ![0, 1, 1] ≠ 0 := by
  let u : Spacetime → ℝ := fun w ↦ w 1 ^ 2 + w 2 ^ 2
  let q : Spacetime → ℝ := fun w ↦ (w 1 ^ 2 + w 2 ^ 2) ^ 2
  have hu_cd : ContDiff ℝ 4 u := ((contDiff_coord 1).pow 2).add ((contDiff_coord 2).pow 2)
  have hq_cd : ContDiff ℝ 4 q := hu_cd.pow 2
  have hu3_pt : ∀ w, ContDiffAt ℝ 3 u w := fun _ ↦ hu_cd.contDiffAt.of_le (by norm_num)
  have hq3_pt : ∀ w, ContDiffAt ℝ 3 q w := fun _ ↦ hq_cd.contDiffAt.of_le (by norm_num)
  have hdx_u : dx u = fun w ↦ 2 * w 1 := by
    ext w; rw [dx_eq_pderiv, pderiv_radSq]; norm_num
  have hdy_u : dy u = fun w ↦ 2 * w 2 := by
    ext w; rw [dy_eq_pderiv, pderiv_radSq]; norm_num
  have hdt_u : dt u = fun _ ↦ 0 := by
    ext w; rw [dt_eq_pderiv, pderiv_radSq]; norm_num
  have hlap_u : lap u = fun _ ↦ 4 := funext lap_radSq
  have hdx_q : dx q = fun w ↦ 4 * w 1 * (w 1 ^ 2 + w 2 ^ 2) := by
    ext w; rw [dx_eq_pderiv, pderiv_radSqSq, pderiv_radSq]; norm_num; ring
  have hdy_q : dy q = fun w ↦ 4 * w 2 * (w 1 ^ 2 + w 2 ^ 2) := by
    ext w; rw [dy_eq_pderiv, pderiv_radSqSq, pderiv_radSq]; norm_num; ring
  have hdt_q : dt q = fun _ ↦ 0 := by
    ext w; rw [dt_eq_pderiv, pderiv_radSqSq, pderiv_radSq]; norm_num
  have hdxx_q : dx (dx q) = fun w ↦ 4 * (3 * w 1 ^ 2 + w 2 ^ 2) := by
    ext w
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ 4 * v 1) w :=
      (differentiableAt_const 4).fun_mul (diffAt_coord 1)
    rw [dx_eq_pderiv, hdx_q, show (fun v : Spacetime ↦ 4 * v 1 * (v 1 ^ 2 + v 2 ^ 2)) =
        fun v ↦ (4 * v 1) * (v 1 ^ 2 + v 2 ^ 2) from rfl,
      pderiv_mul hd1 diffAt_radSq, pderiv_const_mul 4 (diffAt_coord 1), pderiv_coord, pderiv_radSq]
    norm_num; ring
  have hdyy_q : dy (dy q) = fun w ↦ 4 * (w 1 ^ 2 + 3 * w 2 ^ 2) := by
    ext w
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ 4 * v 2) w :=
      (differentiableAt_const 4).fun_mul (diffAt_coord 2)
    rw [dy_eq_pderiv, hdy_q, show (fun v : Spacetime ↦ 4 * v 2 * (v 1 ^ 2 + v 2 ^ 2)) =
        fun v ↦ (4 * v 2) * (v 1 ^ 2 + v 2 ^ 2) from rfl,
      pderiv_mul hd1 diffAt_radSq, pderiv_const_mul 4 (diffAt_coord 2), pderiv_coord, pderiv_radSq]
    norm_num; ring
  have hlap_q : lap q = fun w ↦ 16 * (w 1 ^ 2 + w 2 ^ 2) := by
    ext w; rw [lap_def, hdxx_q, hdyy_q]; ring
  have heul : ∀ w ∈ Set.univ, eulerEqOp u w = 0 := by
    intro w _
    rw [eulerEqOp_def, hdt_u, lap_const_zero, hlap_u, jacobi_def]
    simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]; ring
  have hlin : ∀ w ∈ Set.univ, linEulerOp u q w = 0 := by
    intro w _
    rw [linEulerOp_def, hdt_q, lap_const_zero, hlap_u, hlap_q, jacobi_def, jacobi_def,
      hdx_u, hdy_u]
    simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const,
      pderiv_const_mul 16 diffAt_radSq, pderiv_radSq]
    norm_num; ring
  have hadj : ∀ w ∈ Set.univ, adjEulerOp u q w = 0 := by
    intro w _
    have hdiff_eq : (fun v ↦ dt q v - jacobi u q v) = fun _ ↦ 0 := by
      ext v; rw [hdt_q, jacobi_def, hdx_u, hdy_u, hdx_q, hdy_q]; ring
    rw [adjEulerOp_def, hdiff_eq, lap_const_zero, hlap_u, jacobi_def]
    simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]; ring
  have hwhit : IsEulerWhitneySumSolutionOn Set.univ u q q :=
    isEulerWhitneySumSolutionOn_iff.mpr
      ⟨isEulerEqSolutionOn_iff.mpr ⟨isOpen_univ, hu_cd.contDiffOn, heul⟩,
        hq_cd.contDiffOn, hlin, hq_cd.contDiffOn, hadj⟩
  refine ⟨hwhit, ?_⟩
  have hdiff_form : extDeriv (printedRealCanonicalCL u q q) ![0, 1, 1] =
      extDeriv (realCanonicalCL u q q) ![0, 1, 1] +
        extDeriv (printedRealCanonicalCL u q q - realCanonicalCL u q q) ![0, 1, 1] := by
    have h1 := differentiableAt_twoForm
      ((diffAt_lap_c3 (hq3_pt ![0, 1, 1])).fun_mul (diffAt_c3 (hq3_pt ![0, 1, 1])))
      (diffAt_realCanonicalK₁ (hu3_pt ![0, 1, 1]) (hq3_pt ![0, 1, 1]) (hq3_pt ![0, 1, 1]))
      (diffAt_realCanonicalK₂ (hu3_pt ![0, 1, 1]) (hq3_pt ![0, 1, 1]) (hq3_pt ![0, 1, 1]))
    have hprinted_k1 : DifferentiableAt ℝ (printedRealCanonicalK₁ u q q) ![0, 1, 1] := by
      have hu3 := hu3_pt ![0, 1, 1]; have hq3 := hq3_pt ![0, 1, 1]
      have hq4 : ContDiffAt ℝ 4 q ![0, 1, 1] := hq_cd.contDiffAt
      have hu1 := diffAt_p1_c3 hu3; have hq0 := diffAt_c3 hq3
      have hq1 := diffAt_p1_c3 hq3; have hq2 := diffAt_p2_c3 hq3
      have hdlap_qy : DifferentiableAt ℝ (lap (dy q)) ![0, 1, 1] :=
        (contDiffAt_lap (contDiffAt_pderiv hq4 (m := 3) (by norm_num)) (m := 1)
          (by norm_num)).differentiableAt
          one_ne_zero
      exact ((((((hq0.fun_mul (hq2 1 0)).fun_sub ((hq1 1).fun_mul (hq1 0))).fun_add
        ((hu1 2).fun_mul ((((diffAt_lap_c3 hq3).fun_mul hq0).fun_sub
          ((hq1 1).fun_mul (hq1 1))).fun_add (hq0.fun_mul (hq2 1 1))))).fun_add
        (hdlap_qy.fun_mul hq0)).fun_sub
        ((hu1 1).fun_mul ((hq0.fun_mul (diffAt_dxy_c3 hq3)).fun_add
          ((diffAt_dxy_c3 hq3).fun_mul hq0)))).fun_sub
        ((diffAt_dxy_c3 hu3).fun_mul (((hq1 1).fun_mul hq0).fun_sub
          (hq0.fun_mul (hq1 1))))).fun_add
        (((diffAt_p2_c3 hu3 2 2).fun_mul hq0).fun_mul (hq1 2))
    have hprinted_k2 : DifferentiableAt ℝ (printedRealCanonicalK₂ u q q) ![0, 1, 1] := by
      have hu3 := hu3_pt ![0, 1, 1]; have hq3 := hq3_pt ![0, 1, 1]
      have hu1 := diffAt_p1_c3 hu3; have hu2 := diffAt_p2_c3 hu3
      have hq0 := diffAt_c3 hq3; have hq1 := diffAt_p1_c3 hq3; have hq2 := diffAt_p2_c3 hq3
      exact (((((((hq0.fun_mul (hq2 2 0)).fun_sub ((hq1 2).fun_mul (hq1 0))).fun_add
        ((hu1 1).fun_mul (((((hq1 2).fun_mul (hq1 2)).fun_sub
          (hq0.fun_mul (hq1 2))).fun_add ((hq1 1).fun_mul (hq1 1))).fun_sub
          ((hq2 2 2).fun_mul hq0)))).fun_add
        ((hu1 2).fun_mul ((hq0.fun_mul (diffAt_dxy_c3 hq3)).fun_sub
          ((hq1 2).fun_mul (hq1 1))))).fun_sub
        (((hu2 1 1).fun_mul hq0).fun_mul (hq1 1))).fun_sub
        (((hu2 2 2).fun_mul (hq1 1)).fun_mul hq0)).fun_sub
        (((diffAt_dxy_c3 hu3).fun_mul hq0).fun_mul (hq1 2)))
    have h2 := differentiableAt_twoForm
      ((diffAt_lap_c3 (hq3_pt ![0, 1, 1])).fun_mul (diffAt_c3 (hq3_pt ![0, 1, 1])))
      hprinted_k1 hprinted_k2
    have heq_sum : printedRealCanonicalCL u q q =
        realCanonicalCL u q q + (printedRealCanonicalCL u q q - realCanonicalCL u q q) := by
      ext w v; simp
    conv_lhs => rw [heq_sum]
    exact extDeriv_add h1 (h2.fun_sub h1)
  have h_delta_eq : printedRealCanonicalCL u q q - realCanonicalCL u q q =
      twoForm 0
        (fun w ↦ (lap (dy q) w - lap u w * dy q w) * q w)
        (fun w ↦ dx u w * q w * (dy (dy q) w - dy q w)) := by
    ext w v
    simp only [printedRealCanonicalCL, realCanonicalCL_def, twoForm_def, printedRealCanonicalK₁,
      realCanonicalK₁_def, printedRealCanonicalK₂, realCanonicalK₂_def, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hd_u_sub :
      DifferentiableAt ℝ (fun w ↦ (lap (dy q) w - lap u w * dy q w) * q w) ![0, 1, 1] := by
    have h4q : ContDiffAt ℝ 4 q ![0, 1, 1] := hq_cd.contDiffAt
    have hdlqy : DifferentiableAt ℝ (lap (dy q)) ![0, 1, 1] :=
      (contDiffAt_lap (contDiffAt_pderiv h4q (i := 2) (m := 3) (by norm_num)) (m := 1)
        (by norm_num)).differentiableAt
        one_ne_zero
    exact ((hdlqy.fun_sub ((diffAt_lap_c3 (hu3_pt ![0, 1, 1])).fun_mul
      (diffAt_p1_c3 (hq3_pt ![0, 1, 1]) 2))).fun_mul (diffAt_c3 (hq3_pt ![0, 1, 1])))
  have hd_v_sub :
      DifferentiableAt ℝ (fun w ↦ dx u w * q w * (dy (dy q) w - dy q w)) ![0, 1, 1] := by
    exact (((diffAt_p1_c3 (hu3_pt ![0, 1, 1]) 1).fun_mul
      (diffAt_c3 (hq3_pt ![0, 1, 1]))).fun_mul
      ((diffAt_p2_c3 (hq3_pt ![0, 1, 1]) 2 2).fun_sub (diffAt_p1_c3 (hq3_pt ![0, 1, 1]) 2)))
  have hclosed_rep : extDeriv (realCanonicalCL u q q) ![0, 1, 1] = 0 :=
    realCanonicalCL_extDeriv_eq_zero_of_isEulerWhitneySum hwhit ![0, 1, 1] (mem_univ _)
  have h0_diff : DifferentiableAt ℝ (0 : Spacetime → ℝ) ![0, 1, 1] := differentiableAt_const 0
  rw [hdiff_form, hclosed_rep, zero_add, h_delta_eq,
    extDeriv_twoForm h0_diff hd_u_sub hd_v_sub]
  have h_eval_delta :
      dt (0 : Spacetime → ℝ) ![0, 1, 1] +
        dx (fun w ↦ (lap (dy q) w - lap u w * dy q w) * q w) ![0, 1, 1] +
        dy (fun w ↦ dx u w * q w * (dy (dy q) w - dy q w)) ![0, 1, 1] ≠ 0 := by
    have h_f1 : (fun w ↦ (lap (dy q) w - lap u w * dy q w) * q w) =
        fun w ↦ (32 * w 2 - 16 * w 2 * (w 1 ^ 2 + w 2 ^ 2)) * (w 1 ^ 2 + w 2 ^ 2) ^ 2 := by
      ext w
      have hdlq_y : lap (dy q) w = 32 * w 2 := by
        rw [← dy_lap_eq_lap_dy (hq3_pt w), hlap_q,
          dy_eq_pderiv, pderiv_const_mul 16 diffAt_radSq, pderiv_radSq]
        norm_num; ring
      rw [hdlq_y, hlap_u, hdy_q]; ring
    have h_f2 : (fun w ↦ dx u w * q w * (dy (dy q) w - dy q w)) =
        fun w ↦ 2 * w 1 * (w 1 ^ 2 + w 2 ^ 2) ^ 2 *
          (4 * (w 1 ^ 2 + 3 * w 2 ^ 2) - 4 * w 2 * (w 1 ^ 2 + w 2 ^ 2)) := by
      ext w; rw [hdx_u, hdyy_q, hdy_q]
    have h_val1 : dx (fun w : Spacetime ↦
        (32 * w 2 - 16 * w 2 * (w 1 ^ 2 + w 2 ^ 2)) * (w 1 ^ 2 + w 2 ^ 2) ^ 2)
        ![0, 1, 1] = -128 := by
      have hd_r := diffAt_radSq (z := ![0, 1, 1])
      have hd_a := ((differentiableAt_const 32).fun_mul (diffAt_coord (z := ![0, 1, 1]) 2)).fun_sub
        (((differentiableAt_const 16).fun_mul (diffAt_coord 2)).fun_mul hd_r)
      have hd_b := diffAt_pow hd_r 2
      rw [dx_eq_pderiv, pderiv_mul hd_a hd_b,
        pderiv_sub ((differentiableAt_const 32).fun_mul (diffAt_coord 2))
          (((differentiableAt_const 16).fun_mul (diffAt_coord 2)).fun_mul hd_r),
        pderiv_const_mul 32 (diffAt_coord 2),
        pderiv_mul ((differentiableAt_const 16).fun_mul (diffAt_coord 2)) hd_r,
        pderiv_const_mul 16 (diffAt_coord 2), pderiv_coord, pderiv_radSq, pderiv_radSqSq,
        pderiv_radSq]
      norm_num
    have h_val2 : dy (fun w : Spacetime ↦ 2 * w 1 * (w 1 ^ 2 + w 2 ^ 2) ^ 2 *
        (4 * (w 1 ^ 2 + 3 * w 2 ^ 2) - 4 * w 2 * (w 1 ^ 2 + w 2 ^ 2))) ![0, 1, 1] = 192 := by
      have hd_r := diffAt_radSq (z := ![0, 1, 1])
      have hd_x2 := (differentiableAt_const (2 : ℝ)).fun_mul (diffAt_coord (z := ![0, 1, 1]) 1)
      have hd_b := diffAt_pow hd_r 2
      have hd_p1 := (differentiableAt_const (4 : ℝ)).fun_mul
        ((diffAt_coord_sq (z := ![0, 1, 1]) 1).fun_add
          ((differentiableAt_const 3).fun_mul (diffAt_coord_sq 2)))
      have hd_p2 :=
        ((differentiableAt_const 4).fun_mul (diffAt_coord (z := ![0, 1, 1]) 2)).fun_mul hd_r
      rw [dy_eq_pderiv, pderiv_mul (hd_x2.fun_mul hd_b) (hd_p1.fun_sub hd_p2),
        pderiv_mul hd_x2 hd_b, pderiv_const_mul 2 (diffAt_coord 1), pderiv_coord,
        pderiv_radSqSq, pderiv_radSq,
        pderiv_sub hd_p1 hd_p2,
        pderiv_const_mul 4 ((diffAt_coord_sq 1).fun_add
          ((differentiableAt_const 3).fun_mul (diffAt_coord_sq 2))),
        pderiv_add (diffAt_coord_sq 1) ((differentiableAt_const 3).fun_mul (diffAt_coord_sq 2)),
        pderiv_sq (diffAt_coord 1), pderiv_const_mul 3 (diffAt_coord_sq 2),
        pderiv_sq (diffAt_coord 2), pderiv_coord, pderiv_coord,
        pderiv_mul ((differentiableAt_const 4).fun_mul (diffAt_coord 2)) hd_r,
        pderiv_const_mul 4 (diffAt_coord 2), pderiv_coord, pderiv_radSq]
      norm_num
    rw [dt_eq_pderiv, pderiv_zero, h_f1, h_f2, h_val1, h_val2]
    norm_num
  intro hzero
  have h1 := congrFun (congrArg DFunLike.coe hzero) ![basisVec 0, basisVec 1, basisVec 2]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, smul_eq_mul, dtdxdy_basis, mul_one] at h1
  exact h_eval_delta h1

private lemma pderiv_x_cube (i : Fin 3) (w : Spacetime) :
    pderiv i (fun v : Spacetime ↦ v 1 ^ 3 / 6) w =
      if (1 : Fin 3) = i then w 1 ^ 2 / 2 else 0 := by
  rw [show (fun v : Spacetime ↦ v 1 ^ 3 / 6) = fun v ↦ (1 / 6 : ℝ) * v 1 ^ 3 from by
      ext v; ring,
    pderiv_const_mul (1 / 6 : ℝ) (diffAt_pow (diffAt_coord 1) 3),
    pderiv_cube (diffAt_coord 1), pderiv_coord]
  split_ifs with h
  · simp [h]; ring
  · simp

private lemma pderiv_half_t_x_sq (i : Fin 3) (w : Spacetime) :
    pderiv i (fun v : Spacetime ↦ v 2 + v 0 * v 1 ^ 2 / 2) w =
      (if (2 : Fin 3) = i then 1 else 0) +
        (1 / 2 : ℝ) * ((if (0 : Fin 3) = i then 1 else 0) * w 1 ^ 2 +
          w 0 * (2 * w 1 * if (1 : Fin 3) = i then 1 else 0)) := by
  have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 0 * v 1 ^ 2) w :=
    (diffAt_coord 0).fun_mul (diffAt_coord_sq 1)
  rw [show (fun v : Spacetime ↦ v 2 + v 0 * v 1 ^ 2 / 2) =
      fun v ↦ v 2 + (1 / 2 : ℝ) * (v 0 * v 1 ^ 2) from by ext v; ring,
    pderiv_add (diffAt_coord 2) ((differentiableAt_const (1 / 2 : ℝ)).fun_mul hd1),
    pderiv_const_mul (1 / 2 : ℝ) hd1,
    pderiv_mul (diffAt_coord 0) (diffAt_coord_sq 1),
    pderiv_sq (diffAt_coord 1), pderiv_coord, pderiv_coord, pderiv_coord]

/-- Counterexample to the verbatim printed real-variable nonlocal cosymmetry
(`Morozov_ncls_for_Euler_eq.tex`, line 597, omitting `t` on `-\frac{1}{4}\lambda(x^2 + y^2)`):
on the global smooth covering solution `u(t,x,y) = x^3 / 6`, `s(t,x,y) = y + t x^2 / 2` for
`(\lambda, \mu, \varepsilon) = (1, 0, 0)`, the printed cosymmetry satisfies
`\tilde{\ell}^*(p_0^{\mathrm{printed}}) = -1 \ne 0` everywhere. -/
theorem printedRealNonlocalCosym_not_cotangent :
    let u : Spacetime → ℝ := fun w ↦ w 1 ^ 3 / 6
    let s : Spacetime → ℝ := fun w ↦ w 2 + w 0 * w 1 ^ 2 / 2
    IsRealCoveringSolutionOn Set.univ 1 0 0 u s ∧
      adjEulerOp u (printedRealNonlocalCosym 1 0 0 u s) ![0, 1, 1] = -1 ∧
      adjEulerOp u (printedRealNonlocalCosym 1 0 0 u s) ![0, 1, 1] ≠ 0 := by
  let u : Spacetime → ℝ := fun w ↦ w 1 ^ 3 / 6
  let s : Spacetime → ℝ := fun w ↦ w 2 + w 0 * w 1 ^ 2 / 2
  have hu_cd : ContDiff ℝ 4 u := ((contDiff_coord 1).pow 3).div_const 6
  have hs_cd : ContDiff ℝ 4 s :=
    (contDiff_coord 2).add (((contDiff_coord 0).mul ((contDiff_coord 1).pow 2)).div_const 2)
  have hu3_pt : ContDiffAt ℝ 3 u ![0, 1, 1] := hu_cd.contDiffAt.of_le (by norm_num)
  have hs3_pt : ContDiffAt ℝ 3 s ![0, 1, 1] := hs_cd.contDiffAt.of_le (by norm_num)
  have hdx_u : dx u = fun w ↦ w 1 ^ 2 / 2 := by
    ext w; change pderiv 1 (fun v : Spacetime ↦ v 1 ^ 3 / 6) w = _; rw [pderiv_x_cube]; norm_num
  have hdy_u : dy u = fun _ ↦ 0 := by
    ext w; change pderiv 2 (fun v : Spacetime ↦ v 1 ^ 3 / 6) w = _; rw [pderiv_x_cube]; norm_num
  have hdt_u : dt u = fun _ ↦ 0 := by
    ext w; change pderiv 0 (fun v : Spacetime ↦ v 1 ^ 3 / 6) w = _; rw [pderiv_x_cube]; norm_num
  have hlap_u : lap u = fun w ↦ w 1 := by
    ext w
    rw [lap_def, hdx_u, hdy_u,
      show (fun v : Spacetime ↦ v 1 ^ 2 / 2) = fun v ↦ (1 / 2 : ℝ) * v 1 ^ 2 from by ext v; ring,
      dx_eq_pderiv, dy_eq_pderiv, pderiv_const_mul (1 / 2 : ℝ) (diffAt_coord_sq 1),
      pderiv_sq (diffAt_coord 1), pderiv_coord, pderiv_const]
    norm_num; ring
  have hdt_s : dt s = fun w ↦ w 1 ^ 2 / 2 := by
    ext w; rw [dt_eq_pderiv, pderiv_half_t_x_sq]; norm_num; ring
  have hdx_s : dx s = fun w ↦ w 0 * w 1 := by
    ext w; rw [dx_eq_pderiv, pderiv_half_t_x_sq]; norm_num; ring
  have hdy_s : dy s = fun _ ↦ 1 := by
    ext w; rw [dy_eq_pderiv, pderiv_half_t_x_sq]; norm_num
  have hcov : IsRealCoveringSolutionOn Set.univ 1 0 0 u s := by
    refine isRealCoveringSolutionOn_iff.mpr
      ⟨isEulerEqSolutionOn_iff.mpr ⟨isOpen_univ, hu_cd.contDiffOn, fun w _ ↦ ?_⟩,
        hs_cd.contDiffOn, fun w _ ↦ ⟨?_, ?_⟩⟩
    · rw [eulerEqOp_def, hdt_u, lap_const_zero, hlap_u, jacobi_def, hdy_u]
      simp only [dx_eq_pderiv, pderiv_coord]; norm_num
    · rw [realCoveringOp₁_def, hdt_s, jacobi_def, hdx_u, hdy_u, hdy_s]
      ring
    · rw [realCoveringOp₂_def, hlap_u, jacobi_def, hdy_s]
      simp only [dx_eq_pderiv, pderiv_coord]; norm_num
  have hp_diff : printedRealNonlocalCosym 1 0 0 u s =
      fun w ↦ realNonlocalCosym 1 0 0 u s w -
        (-(1 / 4 : ℝ)) * (w 0 * (w 1 ^ 2 + w 2 ^ 2) - (w 1 ^ 2 + w 2 ^ 2)) := by
    ext w; rw [printedRealNonlocalCosym, realNonlocalCosym_def]; ring
  have hrad_cd : ContDiffAt ℝ 3 (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) ![0, 1, 1] :=
    ((contDiffAt_coord 1).pow 2).add ((contDiffAt_coord 2).pow 2)
  have htr_cd : ContDiffAt ℝ 3 (fun w : Spacetime ↦ w 0 * (w 1 ^ 2 + w 2 ^ 2)) ![0, 1, 1] :=
    (contDiffAt_coord 0).mul hrad_cd
  have hadj_rad : adjEulerOp u (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) ![0, 1, 1] = 0 := by
    have hdt0 : dt (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) = fun _ ↦ 0 := by
      ext w; rw [dt_eq_pderiv, pderiv_radSq]; norm_num
    have hdx0 : dx (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) = fun w ↦ 2 * w 1 := by
      ext w; rw [dx_eq_pderiv, pderiv_radSq]; norm_num
    have hdy0 : dy (fun w : Spacetime ↦ w 1 ^ 2 + w 2 ^ 2) = fun w ↦ 2 * w 2 := by
      ext w; rw [dy_eq_pderiv, pderiv_radSq]; norm_num
    have hsub_eq : (fun w ↦ dt (fun v : Spacetime ↦ v 1 ^ 2 + v 2 ^ 2) w -
        jacobi u (fun v : Spacetime ↦ v 1 ^ 2 + v 2 ^ 2) w) = fun w ↦ -(w 1 ^ 2 * w 2) := by
      ext w; rw [hdt0, jacobi_def, hdx_u, hdy_u, hdx0, hdy0]; ring
    have hlap_sub : lap (fun w : Spacetime ↦ -(w 1 ^ 2 * w 2)) ![0, 1, 1] = -2 := by
      have hd12 : ∀ w : Spacetime,
          dx (fun v : Spacetime ↦ -(v 1 ^ 2 * v 2)) w = -2 * w 1 * w 2 := by
        intro w
        rw [dx_eq_pderiv, pderiv_neg, pderiv_mul (diffAt_coord_sq 1) (diffAt_coord 2),
          pderiv_sq (diffAt_coord 1), pderiv_coord, pderiv_coord]
        norm_num
      have hd22 : ∀ w : Spacetime,
          dy (fun v : Spacetime ↦ -(v 1 ^ 2 * v 2)) w = -(w 1 ^ 2) := by
        intro w
        rw [dy_eq_pderiv, pderiv_neg, pderiv_mul (diffAt_coord_sq 1) (diffAt_coord 2),
          pderiv_sq (diffAt_coord 1), pderiv_coord, pderiv_coord]
        norm_num
      rw [lap_def, show dx (fun v : Spacetime ↦ -(v 1 ^ 2 * v 2)) = fun w ↦ -2 * w 1 * w 2 from
          funext hd12,
        show dy (fun v : Spacetime ↦ -(v 1 ^ 2 * v 2)) = fun w ↦ -(w 1 ^ 2) from funext hd22,
        dx_eq_pderiv, dy_eq_pderiv,
        pderiv_mul ((differentiableAt_const (-2)).fun_mul (diffAt_coord 1)) (diffAt_coord 2),
        pderiv_const_mul (-2) (diffAt_coord 1), pderiv_neg, pderiv_sq (diffAt_coord 1),
        pderiv_coord, pderiv_coord, pderiv_coord]
      norm_num
    rw [adjEulerOp_def, hsub_eq, hlap_sub, hlap_u, jacobi_def, hdy0,
      dx_eq_pderiv, dy_eq_pderiv, pderiv_coord, pderiv_coord]
    norm_num
  have hadj_cosym_rep : adjEulerOp u (realNonlocalCosym 1 0 0 u s) ![0, 1, 1] = 0 :=
    realNonlocalCosym_isCotangent hcov ![0, 1, 1] (mem_univ _)
  have hadj_val : adjEulerOp u (printedRealNonlocalCosym 1 0 0 u s) ![0, 1, 1] = -1 := by
    have hcosym_cd : ContDiffAt ℝ 3 (realNonlocalCosym 1 0 0 u s) ![0, 1, 1] :=
      (hs3_pt.sub ((contDiffAt_const.mul (contDiffAt_coord 0)).mul hu3_pt)).sub
        ((contDiffAt_const.mul (contDiffAt_coord 0)).mul hrad_cd)
    rw [hp_diff, adjEulerOp_sub hu3_pt hcosym_cd (contDiffAt_const.mul (htr_cd.sub hrad_cd)),
      adjEulerOp_const_mul (-(1 / 4 : ℝ)) hu3_pt (htr_cd.sub hrad_cd),
      adjEulerOp_sub hu3_pt htr_cd hrad_cd,
      hadj_cosym_rep, adjEulerOp_time_mul_radSq hu3_pt, hadj_rad]
    norm_num
  refine ⟨hcov, hadj_val, by rw [hadj_val]; norm_num⟩

end EulerVorticity

end Papers.arxiv_2507_22578

end
