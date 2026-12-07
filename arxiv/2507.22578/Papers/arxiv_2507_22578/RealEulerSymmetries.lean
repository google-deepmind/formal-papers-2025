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

public import Papers.arxiv_2507_22578.RealEulerNCL
public import Papers.arxiv_2507_22578.ContactSymmetries

/-!
# Real-Variable 2D Euler Contact Symmetries and Reduced Nonlocal Conservation Laws

This module completes the real-variable nonlocal conservation law construction from the closing
section of Oleg I. Morozov, *Nonlocal conservation laws for the two-dimensional Euler equation in
vorticity form* (`arXiv:2507.22578v1`, lines 568–600):

* Closedness `realCanonicalCL_nonlocalCosym_closed` of the canonical conservation law
  `realCanonicalCL u q (realNonlocalCosym lam mu eps u s)` and closedness
  `realReducedCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn` of the `s_{xx}`-independent reduced
  2-form `realReducedCL` along solutions of the Laplacian differential covering wherever
  `\Delta u_x \neq 0`.
* Infinitesimal contact symmetries `IsRealContactSymmetry` of the real-variable 2D Euler equation
  `\Delta u_t = J(u, \Delta u)` and its eight Lie algebra generators `realSymPhi1`..`realSymPhi8`
  (time scaling/translation, spatial rotation, rotational Galilean boost, spatial scaling,
  time-dependent translations, and gauge shift), together with off-shell linearization identities
  `linEulerOp_realSymPhi1`..`linEulerOp_realSymPhi8` and sufficiency
  `isRealContactSymmetry_of_eq_generators`.
* The resulting family `realOmegaNCL` of eight reduced real-variable nonlocal conservation laws,
  on-shell closure `realOmegaNCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn`, and an
  unconditional non-degenerate covering witness `realEulerNCL_covering_witness`.

## Main declarations

* `realCanonicalCL_nonlocalCosym_closed`,
  `realReducedCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn`
* `IsRealContactSymmetry`, `realSymPhi1`, `realSymPhi2`, `realSymPhi3`, `realSymPhi4`,
  `realSymPhi5`, `realSymPhi6`, `realSymPhi7`, `realSymPhi8`
* `linEulerOp_realSymPhi1` .. `linEulerOp_realSymPhi8`,
  `isRealContactSymmetry_realSymPhi1` .. `isRealContactSymmetry_realSymPhi8`,
  `isRealContactSymmetry_of_eq_generators`
* `realSymPhiFamily`, `realOmegaNCL`,
  `realOmegaNCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn`, `realEulerNCL_covering_witness`

## Source correspondence

* Real-variable nonlocal conservation laws from symmetries of `\Delta u_t = J(u, \Delta u)` and
  the Laplacian covering (`Morozov_ncls_for_Euler_eq.tex`, lines 596–600).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

/-! ### Internal Calculus and Linearization Helpers -/

section PrivateHelpers

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl
private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl
private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiff_coord {n : ℕ∞ω} (i : Fin 3) : ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma contDiffAt_coord {n : ℕ∞ω} (i : Fin 3) (z : Spacetime) :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w i) z :=
  (contDiff_coord i).contDiffAt

private lemma contDiffOn_coord {n : ℕ∞ω} (i : Fin 3) (U : Set Spacetime) :
    ContDiffOn ℝ n (fun w : Spacetime ↦ w i) U :=
  (contDiff_coord i).contDiffOn

private lemma diffAt_coord (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma diffAt_pow {f : Spacetime → ℝ} {z : Spacetime} (hf : DifferentiableAt ℝ f z) :
    ∀ n : ℕ, DifferentiableAt ℝ (fun w ↦ f w ^ n) z
  | 0 => by simp
  | n + 1 => by
    have heq : (fun w ↦ f w ^ (n + 1)) = fun w ↦ f w ^ n * f w := by ext w; rw [pow_succ]
    rw [heq]
    exact (diffAt_pow hf n).fun_mul hf

private lemma diffAt_pderiv {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime} (i : Fin 3)
    (hf : ContDiffAt ℝ n f z) (hn : 2 ≤ n) : DifferentiableAt ℝ (pderiv i f) z :=
  (contDiffAt_pderiv hf (m := 1)
    (by simpa [one_add_one_eq_two] using hn)).differentiableAt one_ne_zero

private lemma diffAt_lap {n : ℕ∞ω} {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ n f z) (hn : 3 ≤ n) : DifferentiableAt ℝ (lap f) z :=
  (contDiffAt_lap hf (m := 1)
    (by simpa [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hn)).differentiableAt one_ne_zero

private lemma lap_const_zero (c : ℝ) (w : Spacetime) : lap (fun _ : Spacetime ↦ c) w = 0 := by
  have hx0 : dx (fun _ : Spacetime ↦ c) = fun _ ↦ 0 := by ext v; rw [dx_eq_pderiv, pderiv_const]
  have hy0 : dy (fun _ : Spacetime ↦ c) = fun _ ↦ 0 := by ext v; rw [dy_eq_pderiv, pderiv_const]
  rw [lap_def, hx0, hy0, dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const, add_zero]

private lemma lap_congr_of_eventuallyEq {f g : Spacetime → ℝ} {z : Spacetime}
    (h : f =ᶠ[𝓝 z] g) : lap f z = lap g z := by
  have hx : dx f =ᶠ[𝓝 z] dx g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using pderiv_congr_of_eventuallyEq hw
  have hy : dy f =ᶠ[𝓝 z] dy g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using pderiv_congr_of_eventuallyEq hw
  rw [lap_def, lap_def, dx_eq_pderiv, dy_eq_pderiv,
    pderiv_congr_of_eventuallyEq hx, pderiv_congr_of_eventuallyEq hy]

private lemma lap_neg {f : Spacetime → ℝ} {z : Spacetime} :
    lap (fun w ↦ -f w) z = -lap f z := by
  have hx : dx (fun w ↦ -f w) = fun w ↦ -dx f w := funext fun _ ↦ pderiv_neg
  have hy : dy (fun w ↦ -f w) = fun w ↦ -dy f w := funext fun _ ↦ pderiv_neg
  rw [lap_def, hx, hy, dx_eq_pderiv, dy_eq_pderiv, pderiv_neg, pderiv_neg, lap_def]
  ring

private lemma pderiv_eulerScale_c2 {f : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ 2 f z) (i : Fin 3) :
    pderiv i (eulerScale f) z =
      (if (1 : Fin 3) = i then 1 else 0) * dx f z + z 1 * pderiv i (dx f) z +
        ((if (2 : Fin 3) = i then 1 else 0) * dy f z + z 2 * pderiv i (dy f) z) -
        2 * pderiv i f z := by
  have hfx := diffAt_pderiv 1 hf le_rfl
  have hfy := diffAt_pderiv 2 hf le_rfl
  have hf0 := hf.differentiableAt (by norm_num)
  have hx := diffAt_coord 1 z
  have hy := diffAt_coord 2 z
  have heq : eulerScale f = fun w ↦ w 1 * dx f w + w 2 * dy f w - 2 * f w :=
    funext (eulerScale_def f)
  rw [heq,
    pderiv_sub ((hx.fun_mul hfx).fun_add (hy.fun_mul hfy))
      ((differentiableAt_const 2).fun_mul hf0),
    pderiv_add (hx.fun_mul hfx) (hy.fun_mul hfy),
    pderiv_mul hx hfx, pderiv_mul hy hfy, pderiv_const_mul 2 hf0,
    pderiv_coord, pderiv_coord]

private lemma dx_eulerScale_c2 {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    dx (eulerScale f) z = z 1 * dx (dx f) z + z 2 * dxy f z - dx f z := by
  rw [dx_eq_pderiv, pderiv_eulerScale_c2 hf 1]
  norm_num
  rw [dxy_def]
  ring

private lemma dy_eulerScale_c2 {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    dy (eulerScale f) z = z 1 * dxy f z + z 2 * dy (dy f) z - dy f z := by
  rw [dy_eq_pderiv, pderiv_eulerScale_c2 hf 2, pderiv_comm hf 2 1]
  norm_num
  rw [dxy_def]
  ring

private lemma eulerScale_jacobi_c2 {a b : Spacetime → ℝ} {z : Spacetime}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) :
    eulerScale (jacobi a b) z =
      jacobi (eulerScale a) b z + jacobi a (eulerScale b) z := by
  rw [eulerScale_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_jacobi ha hb 1, pderiv_jacobi ha hb 2]
  simp only [jacobi_def, dx_eulerScale_c2 ha, dy_eulerScale_c2 ha,
    dx_eulerScale_c2 hb, dy_eulerScale_c2 hb, dxy_def, dx_eq_pderiv, dy_eq_pderiv]
  rw [pderiv_comm ha 2 1, pderiv_comm hb 2 1]
  ring

private lemma linEulerOp_neg {u q : Spacetime → ℝ} {z : Spacetime} (hq : ContDiffAt ℝ 3 q z) :
    linEulerOp u (fun w ↦ -q w) z = -linEulerOp u q z := by
  have hq0 := hq.differentiableAt (by norm_num)
  have hql := diffAt_lap hq le_rfl
  have hdt_neg : dt (fun w ↦ -q w) = fun w ↦ -dt q w := funext fun _ ↦ pderiv_neg
  have hlap_neg : lap (fun w ↦ -q w) = fun w ↦ -lap q w := funext fun _ ↦ lap_neg
  have h_eq1 : (fun w ↦ -q w) = fun w ↦ (-1 : ℝ) * q w := by ext w; ring
  have h_eq2 : (fun w ↦ -lap q w) = fun w ↦ (-1 : ℝ) * lap q w := by ext w; ring
  rw [linEulerOp_def, hdt_neg, lap_neg,
    show jacobi (fun w ↦ -q w) (lap u) z = -jacobi q (lap u) z by
      rw [h_eq1, jacobi_const_mul_left (-1) q (lap u) hq0]; ring,
    hlap_neg,
    show jacobi u (fun w ↦ -lap q w) z = -jacobi u (lap q) z by
      rw [h_eq2, jacobi_const_mul_right (-1) u (lap q) hql]; ring,
    linEulerOp_def]
  ring

private lemma linEulerOp_add {u q₁ q₂ : Spacetime → ℝ} {z : Spacetime}
    (hq₁ : ContDiffAt ℝ 3 q₁ z) (hq₂ : ContDiffAt ℝ 3 q₂ z) :
    linEulerOp u (fun w ↦ q₁ w + q₂ w) z = linEulerOp u q₁ z + linEulerOp u q₂ z := by
  have hdt_ev : dt (fun w ↦ q₁ w + q₂ w) =ᶠ[𝓝 z] fun w ↦ dt q₁ w + dt q₂ w := by
    filter_upwards [hq₁.eventually (by simp), hq₂.eventually (by simp)] with w h1 h2
    exact pderiv_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have hlap_ev : lap (fun w ↦ q₁ w + q₂ w) =ᶠ[𝓝 z] fun w ↦ lap q₁ w + lap q₂ w := by
    filter_upwards [hq₁.eventually (by simp), hq₂.eventually (by simp)] with w h1 h2
    exact lap_add (h1.of_le (by norm_num)) (h2.of_le (by norm_num))
  rw [linEulerOp_def, lap_congr_of_eventuallyEq hdt_ev,
    lap_add (contDiffAt_pderiv hq₁ (by norm_num)) (contDiffAt_pderiv hq₂ (by norm_num)),
    jacobi_add_left q₁ q₂ (lap u) (hq₁.differentiableAt (by norm_num))
      (hq₂.differentiableAt (by norm_num)),
    show jacobi u (lap (fun w ↦ q₁ w + q₂ w)) z =
        jacobi u (fun w ↦ lap q₁ w + lap q₂ w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hlap_ev],
    jacobi_add_right u (lap q₁) (lap q₂) (diffAt_lap hq₁ le_rfl) (diffAt_lap hq₂ le_rfl),
    linEulerOp_def, linEulerOp_def]
  ring

private lemma linEulerOp_sub {u q₁ q₂ : Spacetime → ℝ} {z : Spacetime}
    (hq₁ : ContDiffAt ℝ 3 q₁ z) (hq₂ : ContDiffAt ℝ 3 q₂ z) :
    linEulerOp u (fun w ↦ q₁ w - q₂ w) z = linEulerOp u q₁ z - linEulerOp u q₂ z := by
  have heq : (fun w ↦ q₁ w - q₂ w) = fun w ↦ q₁ w + (-q₂ w) := by ext w; ring
  rw [heq, linEulerOp_add hq₁ hq₂.neg, linEulerOp_neg hq₂]; ring

private lemma linEulerOp_const_mul {c : ℝ} {u q : Spacetime → ℝ} {z : Spacetime}
    (hq : ContDiffAt ℝ 3 q z) :
    linEulerOp u (fun w ↦ c * q w) z = c * linEulerOp u q z := by
  have hdt_ev : dt (fun w ↦ c * q w) =ᶠ[𝓝 z] fun w ↦ c * dt q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    exact pderiv_const_mul c (hw.differentiableAt (by norm_num))
  have hlap_ev : lap (fun w ↦ c * q w) =ᶠ[𝓝 z] fun w ↦ c * lap q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    exact lap_const_mul c (hw.of_le (by norm_num))
  have hlap_dt : lap (dt (fun w ↦ c * q w)) z = c * lap (dt q) z := by
    rw [lap_congr_of_eventuallyEq hdt_ev, lap_const_mul c (contDiffAt_pderiv hq (by norm_num))]
  rw [linEulerOp_def, hlap_dt,
    jacobi_const_mul_left c q (lap u) (hq.differentiableAt (by norm_num)),
    show jacobi u (lap (fun w ↦ c * q w)) z = jacobi u (fun w ↦ c * lap q w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hlap_ev],
    jacobi_const_mul_right c u (lap q) (diffAt_lap hq le_rfl), linEulerOp_def]
  ring

private lemma linEulerOp_congr_of_eventuallyEq {u q₁ q₂ : Spacetime → ℝ} {z : Spacetime}
    (h : q₁ =ᶠ[𝓝 z] q₂) : linEulerOp u q₁ z = linEulerOp u q₂ z := by
  have hdt : dt q₁ =ᶠ[𝓝 z] dt q₂ := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using pderiv_congr_of_eventuallyEq hw
  have hlap : lap q₁ =ᶠ[𝓝 z] lap q₂ := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using lap_congr_of_eventuallyEq hw
  have hx : dx q₁ z = dx q₂ z := pderiv_congr_of_eventuallyEq h
  have hy : dy q₁ z = dy q₂ z := pderiv_congr_of_eventuallyEq h
  have hxl : dx (lap q₁) z = dx (lap q₂) z := pderiv_congr_of_eventuallyEq hlap
  have hyl : dy (lap q₁) z = dy (lap q₂) z := pderiv_congr_of_eventuallyEq hlap
  rw [linEulerOp_def, linEulerOp_def, lap_congr_of_eventuallyEq hdt, jacobi_def, jacobi_def,
    jacobi_def, jacobi_def, hx, hy, hxl, hyl]

private lemma lap_coord_zero (z : Spacetime) : lap (fun w : Spacetime ↦ w 0) z = 0 := by
  have hx0 : dx (fun w : Spacetime ↦ w 0) = fun _ ↦ 0 := by
    ext w; rw [dx_eq_pderiv, pderiv_coord]; simp
  have hy0 : dy (fun w : Spacetime ↦ w 0) = fun _ ↦ 0 := by
    ext w; rw [dy_eq_pderiv, pderiv_coord]; simp
  rw [lap_def, hx0, hy0, dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const, add_zero]

private lemma lap_t_mul {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    lap (fun w ↦ w 0 * f w) z = z 0 * lap f z := by
  have hx0 : dx (fun w : Spacetime ↦ w 0) z = 0 := by rw [dx_eq_pderiv, pderiv_coord]; norm_num
  have hy0 : dy (fun w : Spacetime ↦ w 0) z = 0 := by rw [dy_eq_pderiv, pderiv_coord]; norm_num
  rw [lap_mul (contDiffAt_coord 0 z) hf, lap_coord_zero, hx0, hy0]
  ring

private lemma linEulerOp_t_mul {u q : Spacetime → ℝ} {z : Spacetime} (hq : ContDiffAt ℝ 3 q z) :
    linEulerOp u (fun w ↦ w 0 * q w) z = lap q z + z 0 * linEulerOp u q z := by
  have hdt_ev : dt (fun w ↦ w 0 * q w) =ᶠ[𝓝 z] fun w ↦ q w + w 0 * dt q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    rw [dt_eq_pderiv, pderiv_mul (diffAt_coord 0 w) (hw.differentiableAt (by norm_num)),
      pderiv_coord]
    norm_num
  have hlap_ev : lap (fun w ↦ w 0 * q w) =ᶠ[𝓝 z] fun w ↦ w 0 * lap q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    exact lap_t_mul (hw.of_le (by norm_num))
  have hlap_dt : lap (dt (fun w ↦ w 0 * q w)) z = lap q z + z 0 * lap (dt q) z := by
    rw [lap_congr_of_eventuallyEq hdt_ev,
      lap_add (hq.of_le (by norm_num)) ((contDiffAt_coord 0 z).mul
        (contDiffAt_pderiv hq (by norm_num))),
      lap_t_mul (contDiffAt_pderiv hq (by norm_num))]
  have hj1 : jacobi (fun w ↦ w 0 * q w) (lap u) z = z 0 * jacobi q (lap u) z := by
    rw [jacobi_def, dx_eq_pderiv, dy_eq_pderiv]
    change pderiv 1 (fun w ↦ w 0 * q w) z * pderiv 2 (lap u) z -
      pderiv 2 (fun w ↦ w 0 * q w) z * pderiv 1 (lap u) z = _
    rw [pderiv_mul (diffAt_coord 0 z) (hq.differentiableAt (by norm_num)),
      pderiv_mul (diffAt_coord 0 z) (hq.differentiableAt (by norm_num)),
      pderiv_coord, pderiv_coord, jacobi_def]
    norm_num; ring
  have hj2 : jacobi u (lap (fun w ↦ w 0 * q w)) z = z 0 * jacobi u (lap q) z := by
    rw [show jacobi u (lap (fun w ↦ w 0 * q w)) z = jacobi u (fun w ↦ w 0 * lap q w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hlap_ev]]
    rw [jacobi_def, dx_eq_pderiv, dy_eq_pderiv]
    change pderiv 1 u z * pderiv 2 (fun w ↦ w 0 * lap q w) z -
      pderiv 2 u z * pderiv 1 (fun w ↦ w 0 * lap q w) z = _
    rw [pderiv_mul (diffAt_coord 0 z) (diffAt_lap hq le_rfl),
      pderiv_mul (diffAt_coord 0 z) (diffAt_lap hq le_rfl),
      pderiv_coord, pderiv_coord, jacobi_def]
    norm_num; ring
  rw [linEulerOp_def, hlap_dt, hj1, hj2, linEulerOp_def]; ring

private lemma pderiv_eulerEqOp {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z)
    (i : Fin 3) :
    pderiv i (eulerEqOp u) z =
      lap (pderiv i (dt u)) z - jacobi (pderiv i u) (lap u) z - jacobi u (pderiv i (lap u)) z := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hlu2 : ContDiffAt ℝ 2 (lap u) z := contDiffAt_lap hu (by norm_num)
  have hd_lut : DifferentiableAt ℝ (lap (dt u)) z :=
    diffAt_lap (contDiffAt_pderiv hu (i := 0) (m := 3) (by norm_num)) le_rfl
  have hd_julu : DifferentiableAt ℝ (jacobi u (lap u)) z :=
    (contDiffAt_jacobi hu2 hlu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show eulerEqOp u = _ from funext (eulerEqOp_def u), pderiv_sub hd_lut hd_julu,
    pderiv_jacobi hu2 hlu2 i, pderiv_lap_eq_lap_pderiv (contDiffAt_pderiv hu (by norm_num)) i]
  ring

private lemma pderiv_eulerEqOp_eq_zero {U : Set Spacetime} {u : Spacetime → ℝ} {z : Spacetime}
    (hU : IsOpen U) (hzero : EqOn (eulerEqOp u) 0 U) (hz : z ∈ U) (i : Fin 3) :
    pderiv i (eulerEqOp u) z = 0 := by
  rw [pderiv_congrOn_of_isOpen hU hzero hz, pderiv_zero]

private lemma pderiv_y_dx_sub_x_dy {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 2 f z) :
    ∀ i : Fin 3, pderiv i (fun w ↦ w 2 * dx f w - w 1 * dy f w) z =
      (if (2 : Fin 3) = i then dx f z else 0) - (if (1 : Fin 3) = i then dy f z else 0) +
        z 2 * pderiv i (dx f) z - z 1 * pderiv i (dy f) z := by
  intro i
  have hx := diffAt_coord 1 z
  have hy := diffAt_coord 2 z
  have hfx := diffAt_pderiv 1 hf le_rfl
  have hfy := diffAt_pderiv 2 hf le_rfl
  rw [pderiv_sub (hy.fun_mul hfx) (hx.fun_mul hfy),
    pderiv_mul hy hfx, pderiv_mul hx hfy, pderiv_coord, pderiv_coord]
  fin_cases i <;> simp ; ring

private lemma lap_y_dx_sub_x_dy {f : Spacetime → ℝ} {z : Spacetime} (hf : ContDiffAt ℝ 3 f z) :
    lap (fun w ↦ w 2 * dx f w - w 1 * dy f w) z =
      z 2 * dx (lap f) z - z 1 * dy (lap f) z := by
  have hx_ev : dx (fun w ↦ w 2 * dx f w - w 1 * dy f w) =ᶠ[𝓝 z]
      fun w ↦ -dy f w + w 2 * dx (dx f) w - w 1 * dxy f w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    have hw2 : ContDiffAt ℝ 2 f w := hw.of_le (by norm_num)
    rw [dx_eq_pderiv, pderiv_y_dx_sub_x_dy hw2 1]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  have hy_ev : dy (fun w ↦ w 2 * dx f w - w 1 * dy f w) =ᶠ[𝓝 z]
      fun w ↦ dx f w + w 2 * dxy f w - w 1 * dy (dy f) w := by
    filter_upwards [hf.eventually (by simp)] with w hw
    have hw2 : ContDiffAt ℝ 2 f w := hw.of_le (by norm_num)
    rw [dy_eq_pderiv, pderiv_y_dx_sub_x_dy hw2 2]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; rw [pderiv_comm hw2 2 1]; ring
  have hfx := diffAt_pderiv 1 hf (by norm_num)
  have hfy := diffAt_pderiv 2 hf (by norm_num)
  have hfxx := diffAt_pderiv 1 (contDiffAt_pderiv hf (i := 1) (m := 2) (by norm_num)) le_rfl
  have hfyy := diffAt_pderiv 2 (contDiffAt_pderiv hf (i := 2) (m := 2) (by norm_num)) le_rfl
  have hfd := (contDiffAt_dxy hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hxx_comm : dy (dxy f) z = dx (dy (dy f)) z := dy_dxy_eq_dxy_dy hf
  have hyy_comm : dx (dxy f) z = dy (dx (dx f)) z := by
    have hev : dxy f =ᶠ[𝓝 z] dy (dx f) := by
      filter_upwards [hf.eventually (by simp)] with w hw
      exact dxy_eq_dy_dx (hw.of_le (by norm_num))
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hev]
    exact pderiv_comm (contDiffAt_pderiv hf (by norm_num)) 1 2
  rw [lap_def, dx_eq_pderiv, dy_eq_pderiv]
  change pderiv 1 (dx fun w ↦ w 2 * dx f w - w 1 * dy f w) z +
    pderiv 2 (dy fun w ↦ w 2 * dx f w - w 1 * dy f w) z = _
  rw [pderiv_congr_of_eventuallyEq hx_ev, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_sub (hfy.fun_neg.fun_add ((diffAt_coord 2 z).fun_mul hfxx))
      ((diffAt_coord 1 z).fun_mul hfd),
    pderiv_add hfy.fun_neg ((diffAt_coord 2 z).fun_mul hfxx), pderiv_neg,
    pderiv_mul (diffAt_coord 2 z) hfxx, pderiv_mul (diffAt_coord 1 z) hfd,
    pderiv_sub (hfx.fun_add ((diffAt_coord 2 z).fun_mul hfd))
      ((diffAt_coord 1 z).fun_mul hfyy),
    pderiv_add hfx ((diffAt_coord 2 z).fun_mul hfd),
    pderiv_mul (diffAt_coord 2 z) hfd, pderiv_mul (diffAt_coord 1 z) hfyy,
    pderiv_coord, pderiv_coord, pderiv_coord, pderiv_coord,
    dx_lap_eq_lap_dx hf, dy_lap_eq_lap_dy hf, lap_def, lap_def]
  have hcomm122 : pderiv 1 (pderiv 2 (pderiv 2 f)) z = pderiv 2 (pderiv 2 (pderiv 1 f)) z := by
    rw [pderiv_comm (contDiffAt_pderiv hf (by norm_num)) 1 2]
    exact pderiv_congr_of_eventuallyEq (by
      filter_upwards [hf.eventually (by simp)] with w hw
      exact pderiv_comm (hw.of_le (by norm_num)) 1 2)
  simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def] at hxx_comm hyy_comm hcomm122 ⊢
  rw [hxx_comm, hyy_comm, hcomm122, pderiv_comm (hf.of_le (by norm_num)) 2 1]
  norm_num; ring

private lemma pderiv_spatial_timeOnly (B : ℝ → ℝ) (z : Spacetime) {i : Fin 3} (hi : i ≠ 0) :
    pderiv i (fun w : Spacetime ↦ B (w 0)) z = 0 := by
  by_cases h : DifferentiableAt ℝ (fun w : Spacetime ↦ B (w 0)) z
  · have hcurve : HasDerivAt (fun r : ℝ ↦ z + r • basisVec i) (basisVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add z
    have hAt : HasFDerivAt (fun w : Spacetime ↦ B (w 0))
        (fderiv ℝ (fun w : Spacetime ↦ B (w 0)) z) (z + (0 : ℝ) • basisVec i) := by
      simpa using h.hasFDerivAt
    have hline := hAt.comp_hasDerivAt (0 : ℝ) hcurve
    have hline' : HasDerivAt (fun _ : ℝ ↦ B (z 0))
        (fderiv ℝ (fun w : Spacetime ↦ B (w 0)) z (basisVec i)) 0 := by
      simpa [Function.comp_def, basisVec_apply, hi.symm] using hline
    rw [pderiv_def]
    exact hline'.unique (hasDerivAt_const (0 : ℝ) (B (z 0)))
  · rw [pderiv_def, fderiv_zero_of_not_differentiableAt h, zero_apply]

private lemma pderiv_timeOnly_mul {B : ℝ → ℝ} {f : Spacetime → ℝ} {z : Spacetime}
    (hB : DifferentiableAt ℝ B (z 0)) (hf : DifferentiableAt ℝ f z) (i : Fin 3) :
    pderiv i (fun w : Spacetime ↦ B (w 0) * f w) z =
      (if (0 : Fin 3) = i then deriv B (z 0) * f z else 0) + B (z 0) * pderiv i f z := by
  have hB0 : DifferentiableAt ℝ (fun w : Spacetime ↦ B (w 0)) z :=
    hB.comp z (diffAt_coord 0 z)
  rw [pderiv_mul hB0 hf]
  fin_cases i
  · have hdt : pderiv 0 (fun w : Spacetime ↦ B (w 0)) z = deriv B (z 0) := by
      let proj0 : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      change fderiv ℝ (B ∘ proj0) z (basisVec 0) = deriv B (z 0)
      rw [fderiv_comp z hB proj0.differentiableAt, proj0.fderiv]
      simp [proj0, basisVec_apply]
    simp [hdt]
  · have h1 := pderiv_spatial_timeOnly B z (i := 1) (by decide)
    dsimp; rw [h1]; simp
  · have h2 := pderiv_spatial_timeOnly B z (i := 2) (by decide)
    dsimp; rw [h2]; simp

private lemma lap_timeOnly_mul {B : ℝ → ℝ} {f : Spacetime → ℝ} {z : Spacetime}
    (hB : ContDiffAt ℝ 1 B (z 0)) (hf : ContDiffAt ℝ 2 f z) :
    lap (fun w : Spacetime ↦ B (w 0) * f w) z = B (z 0) * lap f z := by
  have hB_ev := (diffAt_coord 0 z).continuousAt.eventually (hB.eventually (by simp))
  have hx_ev : dx (fun w ↦ B (w 0) * f w) =ᶠ[𝓝 z] fun w ↦ B (w 0) * dx f w := by
    filter_upwards [hB_ev, hf.eventually (by simp)] with w hBw hfw
    rw [dx_eq_pderiv, pderiv_timeOnly_mul (hBw.differentiableAt (by simp))
      (hfw.differentiableAt (by norm_num)) 1]
    dsimp; ring
  have hy_ev : dy (fun w ↦ B (w 0) * f w) =ᶠ[𝓝 z] fun w ↦ B (w 0) * dy f w := by
    filter_upwards [hB_ev, hf.eventually (by simp)] with w hBw hfw
    rw [dy_eq_pderiv, pderiv_timeOnly_mul (hBw.differentiableAt (by simp))
      (hfw.differentiableAt (by norm_num)) 2]
    dsimp; ring
  rw [lap_def, dx_eq_pderiv, dy_eq_pderiv]
  change pderiv 1 (dx fun w ↦ B (w 0) * f w) z + pderiv 2 (dy fun w ↦ B (w 0) * f w) z = _
  rw [pderiv_congr_of_eventuallyEq hx_ev, pderiv_congr_of_eventuallyEq hy_ev,
    pderiv_timeOnly_mul (hB.differentiableAt (by simp)) (diffAt_pderiv 1 hf le_rfl) 1,
    pderiv_timeOnly_mul (hB.differentiableAt (by simp)) (diffAt_pderiv 2 hf le_rfl) 2,
    lap_def]
  dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv]; ring

private lemma contDiffAt_deriv_of {A : ℝ → ℝ} {t : ℝ} {n m : ℕ∞ω}
    (hA : ContDiffAt ℝ n A t) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (deriv A) t :=
  (hA.fderiv_right hmn).clm_apply contDiffAt_const

private lemma linEulerOp_timeOnly_mul {B : ℝ → ℝ} {u f : Spacetime → ℝ} {z : Spacetime}
    (hB : ContDiffAt ℝ 3 B (z 0)) (hf : ContDiffAt ℝ 3 f z) :
    linEulerOp u (fun w : Spacetime ↦ B (w 0) * f w) z =
      deriv B (z 0) * lap f z + B (z 0) * linEulerOp u f z := by
  have hB2 : ContDiffAt ℝ 2 B (z 0) := hB.of_le (by norm_num)
  have hB1 : ContDiffAt ℝ 1 B (z 0) := hB.of_le (by norm_num)
  have hBp2 : ContDiffAt ℝ 2 (deriv B) (z 0) := contDiffAt_deriv_of hB (by norm_num)
  have hB_ev := (diffAt_coord 0 z).continuousAt.eventually (hB.eventually (by simp))
  have hdt_ev : dt (fun w ↦ B (w 0) * f w) =ᶠ[𝓝 z]
      fun w ↦ deriv B (w 0) * f w + B (w 0) * dt f w := by
    filter_upwards [hB_ev, hf.eventually (by simp)] with w hBw hfw
    rw [dt_eq_pderiv, pderiv_timeOnly_mul (hBw.differentiableAt (by simp))
      (hfw.differentiableAt (by norm_num)) 0]
    dsimp
  have hlap_ev : lap (fun w ↦ B (w 0) * f w) =ᶠ[𝓝 z] fun w ↦ B (w 0) * lap f w := by
    filter_upwards [hB_ev, hf.eventually (by simp)] with w hBw hfw
    exact lap_timeOnly_mul (hBw.of_le (by norm_num)) (hfw.of_le (by norm_num))
  have hlap_dt : lap (dt (fun w ↦ B (w 0) * f w)) z =
      deriv B (z 0) * lap f z + B (z 0) * lap (dt f) z := by
    have ht1 : ContDiffAt ℝ 2 (fun w ↦ deriv B (w 0) * f w) z :=
      (hBp2.comp z (contDiffAt_coord 0 z)).mul (hf.of_le (by norm_num))
    have ht2 : ContDiffAt ℝ 2 (fun w ↦ B (w 0) * dt f w) z :=
      (hB2.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_pderiv hf (by norm_num))
    rw [lap_congr_of_eventuallyEq hdt_ev, lap_add ht1 ht2,
      lap_timeOnly_mul (hBp2.of_le (by norm_num)) (hf.of_le (by norm_num)),
      lap_timeOnly_mul hB1 (contDiffAt_pderiv hf (by norm_num))]
  have hdx_Bf : dx (fun w ↦ B (w 0) * f w) z = B (z 0) * dx f z := by
    rw [dx_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
      (hf.differentiableAt (by norm_num)) 1]
    dsimp; ring
  have hdy_Bf : dy (fun w ↦ B (w 0) * f w) z = B (z 0) * dy f z := by
    rw [dy_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
      (hf.differentiableAt (by norm_num)) 2]
    dsimp; ring
  have hj1 : jacobi (fun w ↦ B (w 0) * f w) (lap u) z = B (z 0) * jacobi f (lap u) z := by
    rw [jacobi_def, hdx_Bf, hdy_Bf, jacobi_def]; ring
  have hj2 : jacobi u (lap (fun w ↦ B (w 0) * f w)) z = B (z 0) * jacobi u (lap f) z := by
    rw [show jacobi u (lap (fun w ↦ B (w 0) * f w)) z = jacobi u (fun w ↦ B (w 0) * lap f w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hlap_ev]]
    rw [jacobi_def,
      show dx (fun w ↦ B (w 0) * lap f w) z = B (z 0) * dx (lap f) z by
        rw [dx_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
          (diffAt_lap hf le_rfl) 1]
        dsimp; ring,
      show dy (fun w ↦ B (w 0) * lap f w) z = B (z 0) * dy (lap f) z by
        rw [dy_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp))
          (diffAt_lap hf le_rfl) 2]
        dsimp; ring,
      jacobi_def]
    ring
  rw [linEulerOp_def, hlap_dt, hj1, hj2, linEulerOp_def]; ring

private lemma linEulerOp_timeOnly (B : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    linEulerOp u (fun w : Spacetime ↦ B (w 0)) z = 0 := by
  let g : Spacetime → ℝ := fun w ↦ B (w 0)
  have hdt_eq : dt g = fun w : Spacetime ↦ dt g ![w 0, 0, 0] := by
    ext w
    let v : Spacetime := ![0, w 1, w 2]
    have hwv : (![w 0, 0, 0] : Spacetime) + v = w := by ext j; fin_cases j <;> simp [v]
    have hshift : (fun y : Spacetime ↦ g (y + v)) = g := by
      ext y; change B ((y + v) 0) = B (y 0); simp [v]
    have hf := congrArg (fun F ↦ fderiv ℝ F ![w 0, 0, 0] (basisVec 0)) hshift
    change fderiv ℝ (fun y ↦ g (y + v)) ![w 0, 0, 0] (basisVec 0) =
      fderiv ℝ g ![w 0, 0, 0] (basisVec 0) at hf
    rw [fderiv_comp_add_right v, hwv] at hf
    rw [dt_eq_pderiv, pderiv_def, pderiv_def]
    exact hf
  have hlap0 : lap g = 0 := by
    ext w
    have hx0 : dx g = 0 := by ext v; exact pderiv_spatial_timeOnly B v (by decide)
    have hy0 : dy g = 0 := by ext v; exact pderiv_spatial_timeOnly B v (by decide)
    rw [lap_def, hx0, hy0, dx_eq_pderiv, dy_eq_pderiv, pderiv_zero, pderiv_zero]; simp
  have hlap_dt0 : lap (dt g) z = 0 := by
    rw [hdt_eq, lap_def,
      show dx (fun w : Spacetime ↦ dt g ![w 0, 0, 0]) = 0 by
        ext w; exact pderiv_spatial_timeOnly (fun t ↦ dt g ![t, 0, 0]) w (by decide),
      show dy (fun w : Spacetime ↦ dt g ![w 0, 0, 0]) = 0 by
        ext w; exact pderiv_spatial_timeOnly (fun t ↦ dt g ![t, 0, 0]) w (by decide),
      dx_eq_pderiv, dy_eq_pderiv, pderiv_zero, pderiv_zero]; simp
  rw [linEulerOp_def, hlap_dt0, jacobi_def,
    show dx g z = 0 from pderiv_spatial_timeOnly B z (by decide),
    show dy g z = 0 from pderiv_spatial_timeOnly B z (by decide),
    jacobi_def, hlap0, dx_eq_pderiv 0, dy_eq_pderiv 0, pderiv_zero, pderiv_zero]
  ring

private lemma linEulerOp_timeOnly_mul_coord {B : ℝ → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hB : ContDiffAt ℝ 2 B (z 0)) (k : Fin 3) (hk : k ≠ 0) :
    linEulerOp u (fun w : Spacetime ↦ B (w 0) * w k) z =
      -B (z 0) * (if k = 1 then dy (lap u) z else -dx (lap u) z) := by
  have hB1 : ContDiffAt ℝ 1 B (z 0) := hB.of_le (by norm_num)
  have hBp1 : ContDiffAt ℝ 1 (deriv B) (z 0) := contDiffAt_deriv_of hB (by norm_num)
  have hB_ev := (diffAt_coord 0 z).continuousAt.eventually (hB.eventually (by simp))
  have hdt_ev : dt (fun w ↦ B (w 0) * w k) =ᶠ[𝓝 z] fun w ↦ deriv B (w 0) * w k := by
    filter_upwards [hB_ev] with w hBw
    rw [dt_eq_pderiv, pderiv_timeOnly_mul (hBw.differentiableAt (by simp)) (diffAt_coord k w) 0,
      pderiv_coord]
    simp [hk]
  have hlap_dt0 : lap (dt (fun w ↦ B (w 0) * w k)) z = 0 := by
    rw [lap_congr_of_eventuallyEq hdt_ev,
      lap_timeOnly_mul hBp1 (contDiffAt_coord k z), lap_def,
      show dx (fun w : Spacetime ↦ w k) = fun _ ↦ if k = 1 then 1 else 0 by
        ext w; rw [dx_eq_pderiv, pderiv_coord],
      show dy (fun w : Spacetime ↦ w k) = fun _ ↦ if k = 2 then 1 else 0 by
        ext w; rw [dy_eq_pderiv, pderiv_coord],
      dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const]
    simp
  have hlap0 : lap (fun w ↦ B (w 0) * w k) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hB_ev] with w hBw
    rw [lap_timeOnly_mul (hBw.of_le (by norm_num)) (contDiffAt_coord k w), lap_def,
      show dx (fun v : Spacetime ↦ v k) = fun _ ↦ if k = 1 then 1 else 0 by
        ext v; rw [dx_eq_pderiv, pderiv_coord],
      show dy (fun v : Spacetime ↦ v k) = fun _ ↦ if k = 2 then 1 else 0 by
        ext v; rw [dy_eq_pderiv, pderiv_coord],
      dx_eq_pderiv, dy_eq_pderiv, pderiv_const, pderiv_const]
    simp
  have hjac_lap0 : jacobi u (lap (fun w ↦ B (w 0) * w k)) z = 0 := by
    simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hlap0,
      pderiv_const]; ring
  have hdx_Bk : dx (fun w ↦ B (w 0) * w k) z = B (z 0) * (if k = 1 then 1 else 0) := by
    rw [dx_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp)) (diffAt_coord k z) 1,
      pderiv_coord]
    simp
  have hdy_Bk : dy (fun w ↦ B (w 0) * w k) z = B (z 0) * (if k = 2 then 1 else 0) := by
    rw [dy_eq_pderiv, pderiv_timeOnly_mul (hB1.differentiableAt (by simp)) (diffAt_coord k z) 2,
      pderiv_coord]
    simp
  rw [linEulerOp_def, hlap_dt0, hjac_lap0, jacobi_def, hdx_Bk, hdy_Bk]
  fin_cases k
  · exact absurd rfl hk
  · simp
  · simp

private lemma contDiffAt_jcoord {n : ℕ∞ω} (k : Fin 7) (ξ : Jet1) :
    ContDiffAt ℝ n (fun η : Jet1 ↦ η k) ξ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).contDiff.contDiffAt

private lemma contDiffAt_jet1Lift_real {n : ℕ∞ω} {u : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ (n + 1) u z) : ContDiffAt ℝ n (jet1Lift u) z := by
  rw [contDiffAt_pi]
  intro k
  fin_cases k
  · exact contDiffAt_coord 0 z
  · exact contDiffAt_coord 1 z
  · exact contDiffAt_coord 2 z
  · exact hu.of_le le_self_add
  · exact contDiffAt_pderiv hu le_rfl
  · exact contDiffAt_pderiv hu le_rfl
  · exact contDiffAt_pderiv hu le_rfl

end PrivateHelpers

/-! ### 1. Closedness of Real-Variable Canonical and Reduced NCLs on Covering Solutions -/

/-- On-shell closure of the real-variable canonical conservation law
`\tilde{\Omega}_{q, p_0}` evaluated at `p_0 = realNonlocalCosym lam mu eps u s` along any
covering solution `(u, s)` and tangent covering solution `q` on `U`. -/
theorem realCanonicalCL_nonlocalCosym_closed {U : Set Spacetime} {lam mu eps : ℝ}
    {u q s : Spacetime → ℝ} (hcov : IsRealCoveringSolutionOn U lam mu eps u s)
    (hq : ContDiffOn ℝ 4 q U) (hlin : ∀ z ∈ U, linEulerOp u q z = 0) :
    ∀ z ∈ U, extDeriv (realCanonicalCL u q (realNonlocalCosym lam mu eps u s)) z = 0 := by
  rcases isRealCoveringSolutionOn_iff.mp hcov with ⟨heu, hs4, _⟩
  rcases isEulerEqSolutionOn_iff.mp heu with ⟨hU, hu4, _⟩
  have hp0_cd : ContDiffOn ℝ 4 (realNonlocalCosym lam mu eps u s) U := by
    have heq : realNonlocalCosym lam mu eps u s =
        fun w ↦ s w - (mu + 2 * eps) * w 0 * u w -
          (1 / 4 : ℝ) * lam * w 0 * (w 1 ^ 2 + w 2 ^ 2) :=
      funext (realNonlocalCosym_def lam mu eps u s)
    rw [heq]
    exact (hs4.sub ((contDiffOn_const.mul (contDiffOn_coord 0 U)).mul hu4)).sub
      ((contDiffOn_const.mul (contDiffOn_coord 0 U)).mul
        (((contDiffOn_coord 1 U).pow 2).add ((contDiffOn_coord 2 U).pow 2)))
  exact realCanonicalCL_extDeriv_eq_zero_of_isEulerWhitneySum
    (isEulerWhitneySumSolutionOn_iff.mpr
      ⟨heu, hq, hlin, hp0_cd, realNonlocalCosym_isCotangent hcov⟩)

/-- On-shell closure of the `s_{xx}`-independent reduced real-variable nonlocal conservation 2-form
`realReducedCL` along any covering solution `(u, s)` and tangent covering solution `q` on `U`
wherever `\Delta u_x \neq 0`. -/
theorem realReducedCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn {U : Set Spacetime}
    {lam mu eps : ℝ} {u q s : Spacetime → ℝ}
    (hcov : IsRealCoveringSolutionOn U lam mu eps u s) (hq : ContDiffOn ℝ 4 q U)
    (hlin : ∀ z ∈ U, linEulerOp u q z = 0) (hdux : ∀ z ∈ U, dx (lap u) z ≠ 0) :
    ∀ z ∈ U, extDeriv (realReducedCL lam mu eps u q s) z = 0 := by
  have hU : IsOpen U :=
    (isEulerEqSolutionOn_iff.mp (isRealCoveringSolutionOn_iff.mp hcov).1).1
  intro z hz
  have hev : realReducedCL lam mu eps u q s =ᶠ[𝓝 z]
      realCanonicalCL u q (realNonlocalCosym lam mu eps u s) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (realCanonicalCL_eq_realReducedCL_on_covering hcov hw (hdux w hw)).symm
  rw [hev.extDeriv_eq]
  exact realCanonicalCL_nonlocalCosym_closed hcov hq hlin z hz

/-! ### 2. Infinitesimal Contact Symmetries of `\Delta u_t = J(u, \Delta u)` -/

/-- A first-order jet function `\Phi : Jet1 → ℝ` is an infinitesimal contact symmetry of the
real-variable 2D Euler equation `\Delta u_t = J(u, \Delta u)` iff `\tilde{\ell}(\Phi[u]) = 0`
along every `C^4` open-domain solution `u`. -/
def IsRealContactSymmetry (Φ : Jet1 → ℝ) : Prop :=
  ∀ (U : Set Spacetime) (u : Spacetime → ℝ),
    IsEulerEqSolutionOn U u → ∀ z ∈ U, linEulerOp u (evalJet1 Φ u) z = 0

theorem isRealContactSymmetry_def (Φ : Jet1 → ℝ) :
    IsRealContactSymmetry Φ =
      (∀ (U : Set Spacetime) (u : Spacetime → ℝ),
        IsEulerEqSolutionOn U u → ∀ z ∈ U, linEulerOp u (evalJet1 Φ u) z = 0) := rfl

@[simp, grind =]
theorem isRealContactSymmetry_iff (Φ : Jet1 → ℝ) :
    IsRealContactSymmetry Φ ↔
      ∀ (U : Set Spacetime) (u : Spacetime → ℝ),
        IsEulerEqSolutionOn U u → ∀ z ∈ U, linEulerOp u (evalJet1 Φ u) z = 0 := Iff.rfl

/-- Contact symmetry generator `\tilde{\varphi}_1 = -t u_t - u` of `\Delta u_t = J(u, \Delta u)`.
-/
def realSymPhi1 (ξ : Jet1) : ℝ := -ξ 0 * ξ 4 - ξ 3

theorem realSymPhi1_def (ξ : Jet1) : realSymPhi1 ξ = -ξ 0 * ξ 4 - ξ 3 := rfl

/-- Contact symmetry generator `\tilde{\varphi}_2 = -u_t` of `\Delta u_t = J(u, \Delta u)`. -/
def realSymPhi2 (ξ : Jet1) : ℝ := -ξ 4

theorem realSymPhi2_def (ξ : Jet1) : realSymPhi2 ξ = -ξ 4 := rfl

/-- Rotational contact symmetry generator `\tilde{\varphi}_3 = y u_x - x u_y` of
`\Delta u_t = J(u, \Delta u)`. -/
def realSymPhi3 (ξ : Jet1) : ℝ := ξ 2 * ξ 5 - ξ 1 * ξ 6

theorem realSymPhi3_def (ξ : Jet1) : realSymPhi3 ξ = ξ 2 * ξ 5 - ξ 1 * ξ 6 := rfl

/-- Rotational Galilean boost generator
`\tilde{\varphi}_4 = t (y u_x - x u_y) - \frac{1}{2}(x^2 + y^2)` of
`\Delta u_t = J(u, \Delta u)`. -/
def realSymPhi4 (ξ : Jet1) : ℝ :=
  ξ 0 * (ξ 2 * ξ 5 - ξ 1 * ξ 6) - (1 / 2 : ℝ) * (ξ 1 ^ 2 + ξ 2 ^ 2)

theorem realSymPhi4_def (ξ : Jet1) :
    realSymPhi4 ξ = ξ 0 * (ξ 2 * ξ 5 - ξ 1 * ξ 6) - (1 / 2 : ℝ) * (ξ 1 ^ 2 + ξ 2 ^ 2) := rfl

/-- Spatial scaling contact symmetry generator `\tilde{\varphi}_5 = -x u_x - y u_y + 2 u` of
`\Delta u_t = J(u, \Delta u)`. -/
def realSymPhi5 (ξ : Jet1) : ℝ := -ξ 1 * ξ 5 - ξ 2 * ξ 6 + 2 * ξ 3

theorem realSymPhi5_def (ξ : Jet1) : realSymPhi5 ξ = -ξ 1 * ξ 5 - ξ 2 * ξ 6 + 2 * ξ 3 := rfl

/-- Time-dependent `x`-translation generator `\tilde{\varphi}_6(A) = -A(t) u_x + A'(t) y` of
`\Delta u_t = J(u, \Delta u)`. -/
def realSymPhi6 (A : ℝ → ℝ) (ξ : Jet1) : ℝ := -A (ξ 0) * ξ 5 + deriv A (ξ 0) * ξ 2

theorem realSymPhi6_def (A : ℝ → ℝ) (ξ : Jet1) :
    realSymPhi6 A ξ = -A (ξ 0) * ξ 5 + deriv A (ξ 0) * ξ 2 := rfl

/-- Time-dependent `y`-translation generator `\tilde{\varphi}_7(A) = -A(t) u_y - A'(t) x` of
`\Delta u_t = J(u, \Delta u)`. -/
def realSymPhi7 (A : ℝ → ℝ) (ξ : Jet1) : ℝ := -A (ξ 0) * ξ 6 - deriv A (ξ 0) * ξ 1

theorem realSymPhi7_def (A : ℝ → ℝ) (ξ : Jet1) :
    realSymPhi7 A ξ = -A (ξ 0) * ξ 6 - deriv A (ξ 0) * ξ 1 := rfl

/-- Gauge contact symmetry generator `\tilde{\varphi}_8(A) = A(t)` of
`\Delta u_t = J(u, \Delta u)`. -/
def realSymPhi8 (A : ℝ → ℝ) (ξ : Jet1) : ℝ := A (ξ 0)

theorem realSymPhi8_def (A : ℝ → ℝ) (ξ : Jet1) : realSymPhi8 A ξ = A (ξ 0) := rfl

section OffShellAndGenerators

/-- Off-shell linearization identity for `\tilde{\varphi}_1 = -t u_t - u`:
`\tilde{\ell}(\tilde{\varphi}_1[u]) = -t D_t(F[u]) - 2 F[u]`. -/
theorem linEulerOp_realSymPhi1 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linEulerOp u (evalJet1 realSymPhi1 u) z = -z 0 * dt (eulerEqOp u) z - 2 * eulerEqOp u z := by
  have heq : evalJet1 realSymPhi1 u = fun w ↦ -(w 0 * dt u w + u w) := by
    ext w; rw [evalJet1_def, realSymPhi1_def, jet1Lift_def]; dsimp; ring
  have hut3 : ContDiffAt ℝ 3 (dt u) z := contDiffAt_pderiv hu (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hdt_lap_ev : pderiv 0 (lap u) =ᶠ[𝓝 z] lap (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dt_lap_eq_lap_dt (hw.of_le (by norm_num))
  rw [heq, linEulerOp_neg (((contDiffAt_coord 0 z).mul hut3).add hu3),
    linEulerOp_add ((contDiffAt_coord 0 z).mul hut3) hu3, linEulerOp_t_mul hut3,
    dt_eq_pderiv (eulerEqOp u), pderiv_eulerEqOp hu 0, linEulerOp_def, linEulerOp_def,
    eulerEqOp_def]
  simp only [jacobi_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv]
  simp_rw [pderiv_congr_of_eventuallyEq hdt_lap_ev]
  ring

/-- `\tilde{\varphi}_1 = -t u_t - u` is an infinitesimal contact symmetry of `eulerEqOp u = 0`. -/
theorem isRealContactSymmetry_realSymPhi1 : IsRealContactSymmetry realSymPhi1 := by
  refine (isRealContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linEulerOp_realSymPhi1 (hu4.contDiffAt (hU.mem_nhds hz)), dt_eq_pderiv,
    pderiv_eulerEqOp_eq_zero hU hzero hz 0, hzero z hz]
  ring

/-- Off-shell linearization identity for `\tilde{\varphi}_2 = -u_t`:
`\tilde{\ell}(\tilde{\varphi}_2[u]) = -D_t(F[u])`. -/
theorem linEulerOp_realSymPhi2 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linEulerOp u (evalJet1 realSymPhi2 u) z = -dt (eulerEqOp u) z := by
  have heq : evalJet1 realSymPhi2 u = fun w ↦ -dt u w := by
    ext w; rw [evalJet1_def, realSymPhi2_def, jet1Lift_def]; dsimp
  have hdt_lap_ev : pderiv 0 (lap u) =ᶠ[𝓝 z] lap (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dt_lap_eq_lap_dt (hw.of_le (by norm_num))
  rw [heq, linEulerOp_neg (contDiffAt_pderiv hu (by norm_num)), dt_eq_pderiv (eulerEqOp u),
    pderiv_eulerEqOp hu 0, linEulerOp_def]
  simp only [jacobi_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv]
  simp_rw [pderiv_congr_of_eventuallyEq hdt_lap_ev]

/-- `\tilde{\varphi}_2 = -u_t` is an infinitesimal contact symmetry of `eulerEqOp u = 0`. -/
theorem isRealContactSymmetry_realSymPhi2 : IsRealContactSymmetry realSymPhi2 := by
  refine (isRealContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linEulerOp_realSymPhi2 (hu4.contDiffAt (hU.mem_nhds hz)), dt_eq_pderiv,
    pderiv_eulerEqOp_eq_zero hU hzero hz 0, neg_zero]

/-- Off-shell linearization identity for `\tilde{\varphi}_3 = y u_x - x u_y`:
`\tilde{\ell}(\tilde{\varphi}_3[u]) = y D_x(F[u]) - x D_y(F[u])`. -/
theorem linEulerOp_realSymPhi3 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linEulerOp u (evalJet1 realSymPhi3 u) z =
      z 2 * dx (eulerEqOp u) z - z 1 * dy (eulerEqOp u) z := by
  have heq : evalJet1 realSymPhi3 u = fun w ↦ w 2 * dx u w - w 1 * dy u w := by
    ext w; rw [evalJet1_def, realSymPhi3_def, jet1Lift_def]; dsimp
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hdt_ev : dt (fun w ↦ w 2 * dx u w - w 1 * dy u w) =ᶠ[𝓝 z]
      fun w ↦ w 2 * dx (dt u) w - w 1 * dy (dt u) w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    have hw2 : ContDiffAt ℝ 2 u w := hw.of_le (by norm_num)
    rw [dt_eq_pderiv, pderiv_y_dx_sub_x_dy hw2 0]
    dsimp
    rw [pderiv_comm hw2 0 1, pderiv_comm hw2 0 2, ← dt_eq_pderiv, ← dx_eq_pderiv, ← dy_eq_pderiv]
    ring
  have hlap_ev : lap (fun w ↦ w 2 * dx u w - w 1 * dy u w) =ᶠ[𝓝 z]
      fun w ↦ w 2 * dx (lap u) w - w 1 * dy (lap u) w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact lap_y_dx_sub_x_dy (hw.of_le (by norm_num))
  have hlap_dt : lap (dt (fun w ↦ w 2 * dx u w - w 1 * dy u w)) z =
      z 2 * dx (lap (dt u)) z - z 1 * dy (lap (dt u)) z := by
    rw [lap_congr_of_eventuallyEq hdt_ev,
      lap_y_dx_sub_x_dy (contDiffAt_pderiv hu (by norm_num))]
  have hdx_q : dx (fun w ↦ w 2 * dx u w - w 1 * dy u w) z =
      -dy u z + z 2 * dx (dx u) z - z 1 * dxy u z := by
    rw [dx_eq_pderiv, pderiv_y_dx_sub_x_dy hu2 1]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  have hdy_q : dy (fun w ↦ w 2 * dx u w - w 1 * dy u w) z =
      dx u z + z 2 * dxy u z - z 1 * dy (dy u) z := by
    rw [dy_eq_pderiv, pderiv_y_dx_sub_x_dy hu2 2]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; rw [pderiv_comm hu2 2 1]; ring
  have hlu2 : ContDiffAt ℝ 2 (lap u) z := contDiffAt_lap hu (by norm_num)
  have hdx_lq : dx (lap (fun w ↦ w 2 * dx u w - w 1 * dy u w)) z =
      -dy (lap u) z + z 2 * dx (dx (lap u)) z - z 1 * dxy (lap u) z := by
    rw [dx_eq_pderiv, pderiv_congr_of_eventuallyEq hlap_ev, pderiv_y_dx_sub_x_dy hlu2 1]
    dsimp; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  have hdy_lq : dy (lap (fun w ↦ w 2 * dx u w - w 1 * dy u w)) z =
      dx (lap u) z + z 2 * dxy (lap u) z - z 1 * dy (dy (lap u)) z := by
    rw [dy_eq_pderiv, pderiv_congr_of_eventuallyEq hlap_ev, pderiv_y_dx_sub_x_dy hlu2 2]
    dsimp; rw [pderiv_comm hlu2 2 1]; simp only [dx_eq_pderiv, dy_eq_pderiv, dxy_def]; ring
  rw [heq, linEulerOp_def, hlap_dt, jacobi_def, hdx_q, hdy_q, jacobi_def, hdx_lq, hdy_lq,
    dx_eq_pderiv (eulerEqOp u), dy_eq_pderiv (eulerEqOp u), pderiv_eulerEqOp hu 1,
    pderiv_eulerEqOp hu 2, ← dx_eq_pderiv, ← dy_eq_pderiv,
    dx_lap_eq_lap_dx (contDiffAt_pderiv hu (by norm_num)),
    dy_lap_eq_lap_dy (contDiffAt_pderiv hu (by norm_num))]
  simp only [jacobi_def, dt_eq_pderiv, dx_eq_pderiv, dy_eq_pderiv]
  simp_rw [pderiv_comm hu2 2 1, pderiv_comm hlu2 2 1]
  simp only [dxy_def]
  ring

/-- `\tilde{\varphi}_3 = y u_x - x u_y` is an infinitesimal contact symmetry of `eulerEqOp u = 0`.
-/
theorem isRealContactSymmetry_realSymPhi3 : IsRealContactSymmetry realSymPhi3 := by
  refine (isRealContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linEulerOp_realSymPhi3 (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv, dy_eq_pderiv,
    pderiv_eulerEqOp_eq_zero hU hzero hz 1, pderiv_eulerEqOp_eq_zero hU hzero hz 2]
  ring

/-- Off-shell linearization identity for
`\tilde{\varphi}_4 = t (y u_x - x u_y) - \frac{1}{2}(x^2 + y^2)`:
`\tilde{\ell}(\tilde{\varphi}_4[u]) = t y D_x(F[u]) - t x D_y(F[u])`. -/
theorem linEulerOp_realSymPhi4 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linEulerOp u (evalJet1 realSymPhi4 u) z =
      z 0 * z 2 * dx (eulerEqOp u) z - z 0 * z 1 * dy (eulerEqOp u) z := by
  have heq : evalJet1 realSymPhi4 u =
      fun w ↦ w 0 * evalJet1 realSymPhi3 u w - (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2) := by
    ext w; rw [evalJet1_def, evalJet1_def, realSymPhi4_def, realSymPhi3_def, jet1Lift_def]; dsimp
  have hq3 : ContDiffAt ℝ 3 (evalJet1 realSymPhi3 u) z := by
    have heq3 : evalJet1 realSymPhi3 u = fun w ↦ w 2 * dx u w - w 1 * dy u w := by
      ext w; rw [evalJet1_def, realSymPhi3_def, jet1Lift_def]; dsimp
    rw [heq3]
    exact ((contDiffAt_coord 2 z).mul (contDiffAt_pderiv hu (by norm_num))).sub
      ((contDiffAt_coord 1 z).mul (contDiffAt_pderiv hu (by norm_num)))
  have hrad_cd : ContDiffAt ℝ 3 (fun w : Spacetime ↦ (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2)) z :=
    contDiffAt_const.mul (((contDiffAt_coord 1 z).pow 2).add ((contDiffAt_coord 2 z).pow 2))
  have h_lin_rad : linEulerOp u (fun w : Spacetime ↦ (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2)) z =
      z 2 * dx (lap u) z - z 1 * dy (lap u) z := by
    have hd_sq1 (w : Spacetime) : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1 ^ 2) w :=
      diffAt_pow (diffAt_coord 1 w) 2
    have hd_sq2 (w : Spacetime) : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2 ^ 2) w :=
      diffAt_pow (diffAt_coord 2 w) 2
    have hp_rad (i : Fin 3) (w : Spacetime) :
        pderiv i (fun v : Spacetime ↦ (1 / 2 : ℝ) * (v 1 ^ 2 + v 2 ^ 2)) w =
          (if (1 : Fin 3) = i then w 1 else 0) + (if (2 : Fin 3) = i then w 2 else 0) := by
      have hsq1 : (fun v : Spacetime ↦ v 1 ^ 2) = fun v ↦ v 1 * v 1 := by ext v; ring
      have hsq2 : (fun v : Spacetime ↦ v 2 ^ 2) = fun v ↦ v 2 * v 2 := by ext v; ring
      rw [pderiv_const_mul (1 / 2 : ℝ) ((hd_sq1 w).fun_add (hd_sq2 w)),
        pderiv_add (hd_sq1 w) (hd_sq2 w), hsq1, hsq2,
        pderiv_mul (diffAt_coord 1 w) (diffAt_coord 1 w),
        pderiv_mul (diffAt_coord 2 w) (diffAt_coord 2 w), pderiv_coord, pderiv_coord]
      fin_cases i <;> simp <;> ring
    have hdt0 : dt (fun w : Spacetime ↦ (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2)) = fun _ ↦ 0 := by
      ext w; rw [dt_eq_pderiv, hp_rad]; norm_num
    have hdx_r : dx (fun w : Spacetime ↦ (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2)) = fun w ↦ w 1 := by
      ext w; rw [dx_eq_pderiv, hp_rad]; norm_num
    have hdy_r : dy (fun w : Spacetime ↦ (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2)) = fun w ↦ w 2 := by
      ext w; rw [dy_eq_pderiv, hp_rad]; norm_num
    have hlap_r : lap (fun w : Spacetime ↦ (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2)) = fun _ ↦ 2 := by
      ext w
      rw [lap_def, hdx_r, hdy_r, dx_eq_pderiv, dy_eq_pderiv, pderiv_coord, pderiv_coord]
      norm_num
    rw [linEulerOp_def, hdt0, lap_const_zero, jacobi_def, hdx_r, hdy_r, jacobi_def, hlap_r]
    simp only [dx_eq_pderiv, dy_eq_pderiv, pderiv_const]
    ring
  have hlap3 : lap (evalJet1 realSymPhi3 u) z = z 2 * dx (lap u) z - z 1 * dy (lap u) z := by
    have heq3 : evalJet1 realSymPhi3 u = fun w ↦ w 2 * dx u w - w 1 * dy u w := by
      ext w; rw [evalJet1_def, realSymPhi3_def, jet1Lift_def]; dsimp
    rw [heq3]
    exact lap_y_dx_sub_x_dy (hu.of_le (by norm_num))
  rw [heq, linEulerOp_sub ((contDiffAt_coord 0 z).mul hq3) hrad_cd,
    linEulerOp_t_mul hq3, h_lin_rad, hlap3, linEulerOp_realSymPhi3 hu]
  ring

/-- `\tilde{\varphi}_4 = t (y u_x - x u_y) - \frac{1}{2}(x^2 + y^2)` is an infinitesimal contact
symmetry of `eulerEqOp u = 0`. -/
theorem isRealContactSymmetry_realSymPhi4 : IsRealContactSymmetry realSymPhi4 := by
  refine (isRealContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linEulerOp_realSymPhi4 (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv, dy_eq_pderiv,
    pderiv_eulerEqOp_eq_zero hU hzero hz 1, pderiv_eulerEqOp_eq_zero hU hzero hz 2]
  ring

/-- Off-shell linearization identity for `\tilde{\varphi}_5 = -x u_x - y u_y + 2 u`:
`\tilde{\ell}(\tilde{\varphi}_5[u]) = -x D_x(F[u]) - y D_y(F[u])`. -/
theorem linEulerOp_realSymPhi5 {u : Spacetime → ℝ} {z : Spacetime} (hu : ContDiffAt ℝ 4 u z) :
    linEulerOp u (evalJet1 realSymPhi5 u) z =
      -z 1 * dx (eulerEqOp u) z - z 2 * dy (eulerEqOp u) z := by
  have heq : evalJet1 realSymPhi5 u = fun w ↦ -eulerScale u w := by
    ext w; rw [evalJet1_def, realSymPhi5_def, eulerScale_def, jet1Lift_def]; dsimp; ring
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hlu2 : ContDiffAt ℝ 2 (lap u) z := contDiffAt_lap hu (by norm_num)
  have heul_cd : ContDiffAt ℝ 3 (eulerScale u) z := contDiffAt_eulerScale hu (by norm_num)
  have hdt_ev : dt (eulerScale u) =ᶠ[𝓝 z] eulerScale (dt u) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact dt_eulerScale (hw.of_le (by norm_num))
  have hlap_ev : lap (eulerScale u) =ᶠ[𝓝 z] fun w ↦ eulerScale (lap u) w + 2 * lap u w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact lap_eulerScale (hw.of_le (by norm_num))
  have hlap_dt : lap (dt (eulerScale u)) z = eulerScale (lap (dt u)) z + 2 * lap (dt u) z := by
    rw [lap_congr_of_eventuallyEq hdt_ev, lap_eulerScale (contDiffAt_pderiv hu (by norm_num))]
  have hjac_lap : jacobi u (lap (eulerScale u)) z =
      jacobi u (eulerScale (lap u)) z + 2 * jacobi u (lap u) z := by
    rw [show jacobi u (lap (eulerScale u)) z =
        jacobi u (fun w ↦ eulerScale (lap u) w + 2 * lap u w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hlap_ev],
      jacobi_add_right u (eulerScale (lap u)) (fun w ↦ 2 * lap u w)
        ((contDiffAt_eulerScale hlu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((differentiableAt_const 2).fun_mul (diffAt_lap hu3 le_rfl)),
      jacobi_const_mul_right 2 u (lap u) (diffAt_lap hu3 le_rfl)]
  have hd_lut := diffAt_lap (contDiffAt_pderiv hu (i := 0) (m := 3) (by norm_num)) le_rfl
  have hd_julu := (contDiffAt_jacobi hu2 hlu2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_eul_F : eulerScale (eulerEqOp u) z =
      eulerScale (lap (dt u)) z - eulerScale (jacobi u (lap u)) z := by
    rw [show eulerEqOp u = _ from funext (eulerEqOp_def u), eulerScale_def, eulerScale_def,
      eulerScale_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_sub hd_lut hd_julu,
      pderiv_sub hd_lut hd_julu]
    ring
  have h_eul_id : eulerScale (eulerEqOp u) z + 2 * eulerEqOp u z =
      z 1 * dx (eulerEqOp u) z + z 2 * dy (eulerEqOp u) z := by
    rw [eulerScale_def, eulerEqOp_def]; ring
  rw [heq, linEulerOp_neg heul_cd, linEulerOp_def, hlap_dt, hjac_lap]
  linear_combination h_eul_F - eulerScale_jacobi_c2 hu2 hlu2 - h_eul_id + 2 * eulerEqOp_def u z

/-- `\tilde{\varphi}_5 = -x u_x - y u_y + 2 u` is an infinitesimal contact symmetry of
`eulerEqOp u = 0`. -/
theorem isRealContactSymmetry_realSymPhi5 : IsRealContactSymmetry realSymPhi5 := by
  refine (isRealContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linEulerOp_realSymPhi5 (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv, dy_eq_pderiv,
    pderiv_eulerEqOp_eq_zero hU hzero hz 1, pderiv_eulerEqOp_eq_zero hU hzero hz 2]
  ring

/-- Off-shell linearization identity for `\tilde{\varphi}_6(A) = -A(t) u_x + A'(t) y`:
`\tilde{\ell}(\tilde{\varphi}_6(A)[u]) = -A(t) D_x(F[u])`. -/
theorem linEulerOp_realSymPhi6 {A : ℝ → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hA : ContDiffAt ℝ 4 A (z 0)) (hu : ContDiffAt ℝ 4 u z) :
    linEulerOp u (evalJet1 (realSymPhi6 A) u) z = -A (z 0) * dx (eulerEqOp u) z := by
  have heq : evalJet1 (realSymPhi6 A) u =
      fun w ↦ (-A (w 0)) * dx u w + deriv A (w 0) * w 2 := by
    ext w; rw [evalJet1_def, realSymPhi6_def, jet1Lift_def]; dsimp
  have hAn : ContDiffAt ℝ 3 (fun t ↦ -A t) (z 0) := (hA.of_le (by norm_num)).neg
  have hAp : ContDiffAt ℝ 3 (deriv A) (z 0) := contDiffAt_deriv_of hA (by norm_num)
  have hq1 : ContDiffAt ℝ 3 (fun w ↦ (-A (w 0)) * dx u w) z :=
    ((hAn.comp z (contDiffAt_coord 0 z))).mul (contDiffAt_pderiv hu (by norm_num))
  have hq2 : ContDiffAt ℝ 3 (fun w ↦ deriv A (w 0) * w 2) z :=
    (hAp.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 2 z)
  have hlin_dxu : linEulerOp u (dx u) z = dx (eulerEqOp u) z := by
    have h_dt_dx : dt (dx u) =ᶠ[𝓝 z] dx (dt u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact pderiv_comm (hw.of_le (by norm_num)) 0 1
    have h_dx_lap : pderiv 1 (lap u) =ᶠ[𝓝 z] lap (dx u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact dx_lap_eq_lap_dx (hw.of_le (by norm_num))
    rw [dx_eq_pderiv (eulerEqOp u), pderiv_eulerEqOp hu 1, linEulerOp_def,
      lap_congr_of_eventuallyEq h_dt_dx]
    simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv]
    simp_rw [pderiv_congr_of_eventuallyEq h_dx_lap]
  have hderiv_neg : deriv (fun t ↦ -A t) (z 0) = -deriv A (z 0) := deriv.neg
  rw [heq, linEulerOp_add hq1 hq2, linEulerOp_timeOnly_mul hAn (contDiffAt_pderiv hu (by norm_num)),
    linEulerOp_timeOnly_mul_coord (hAp.of_le (by norm_num)) 2 (by decide), hderiv_neg, hlin_dxu,
    dx_lap_eq_lap_dx (hu.of_le (by norm_num))]
  simp

/-- For `C^4` `A`, `\tilde{\varphi}_6(A) = -A(t) u_x + A'(t) y` is an infinitesimal contact
symmetry of `eulerEqOp u = 0`. -/
theorem isRealContactSymmetry_realSymPhi6 {A : ℝ → ℝ} (hA : ContDiff ℝ 4 A) :
    IsRealContactSymmetry (realSymPhi6 A) := by
  refine (isRealContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linEulerOp_realSymPhi6 hA.contDiffAt (hu4.contDiffAt (hU.mem_nhds hz)), dx_eq_pderiv,
    pderiv_eulerEqOp_eq_zero hU hzero hz 1, mul_zero]

/-- Off-shell linearization identity for `\tilde{\varphi}_7(A) = -A(t) u_y - A'(t) x`:
`\tilde{\ell}(\tilde{\varphi}_7(A)[u]) = -A(t) D_y(F[u])`. -/
theorem linEulerOp_realSymPhi7 {A : ℝ → ℝ} {u : Spacetime → ℝ} {z : Spacetime}
    (hA : ContDiffAt ℝ 4 A (z 0)) (hu : ContDiffAt ℝ 4 u z) :
    linEulerOp u (evalJet1 (realSymPhi7 A) u) z = -A (z 0) * dy (eulerEqOp u) z := by
  have heq : evalJet1 (realSymPhi7 A) u =
      fun w ↦ (-A (w 0)) * dy u w - deriv A (w 0) * w 1 := by
    ext w; rw [evalJet1_def, realSymPhi7_def, jet1Lift_def]; dsimp
  have hAn : ContDiffAt ℝ 3 (fun t ↦ -A t) (z 0) := (hA.of_le (by norm_num)).neg
  have hAp : ContDiffAt ℝ 3 (deriv A) (z 0) := contDiffAt_deriv_of hA (by norm_num)
  have hq1 : ContDiffAt ℝ 3 (fun w ↦ (-A (w 0)) * dy u w) z :=
    ((hAn.comp z (contDiffAt_coord 0 z))).mul (contDiffAt_pderiv hu (by norm_num))
  have hq2 : ContDiffAt ℝ 3 (fun w ↦ deriv A (w 0) * w 1) z :=
    (hAp.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 1 z)
  have hlin_dyu : linEulerOp u (dy u) z = dy (eulerEqOp u) z := by
    have h_dt_dy : dt (dy u) =ᶠ[𝓝 z] dy (dt u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact pderiv_comm (hw.of_le (by norm_num)) 0 2
    have h_dy_lap : pderiv 2 (lap u) =ᶠ[𝓝 z] lap (dy u) := by
      filter_upwards [hu.eventually (by simp)] with w hw
      exact dy_lap_eq_lap_dy (hw.of_le (by norm_num))
    rw [dy_eq_pderiv (eulerEqOp u), pderiv_eulerEqOp hu 2, linEulerOp_def,
      lap_congr_of_eventuallyEq h_dt_dy]
    simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv]
    simp_rw [pderiv_congr_of_eventuallyEq h_dy_lap]
  have hderiv_neg : deriv (fun t ↦ -A t) (z 0) = -deriv A (z 0) := deriv.neg
  rw [heq, linEulerOp_sub hq1 hq2, linEulerOp_timeOnly_mul hAn (contDiffAt_pderiv hu (by norm_num)),
    linEulerOp_timeOnly_mul_coord (hAp.of_le (by norm_num)) 1 (by decide), hderiv_neg, hlin_dyu,
    dy_lap_eq_lap_dy (hu.of_le (by norm_num))]
  simp

/-- For `C^4` `A`, `\tilde{\varphi}_7(A) = -A(t) u_y - A'(t) x` is an infinitesimal contact
symmetry of `eulerEqOp u = 0`. -/
theorem isRealContactSymmetry_realSymPhi7 {A : ℝ → ℝ} (hA : ContDiff ℝ 4 A) :
    IsRealContactSymmetry (realSymPhi7 A) := by
  refine (isRealContactSymmetry_iff _).2 fun _ _ hu z hz ↦ ?_
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, hzero⟩
  rw [linEulerOp_realSymPhi7 hA.contDiffAt (hu4.contDiffAt (hU.mem_nhds hz)), dy_eq_pderiv,
    pderiv_eulerEqOp_eq_zero hU hzero hz 2, mul_zero]

/-- Off-shell linearization identity for `\tilde{\varphi}_8(A) = A(t)`:
`\tilde{\ell}(A(t)) = 0` identically for every function `A : ℝ → ℝ`. -/
theorem linEulerOp_realSymPhi8 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    linEulerOp u (evalJet1 (realSymPhi8 A) u) z = 0 := by
  have heq : evalJet1 (realSymPhi8 A) u = fun w ↦ A (w 0) := by
    ext w; rw [evalJet1_def, realSymPhi8_def, jet1Lift_def]; dsimp
  rw [heq, linEulerOp_timeOnly]

/-- Every function `A : ℝ → ℝ` defines an infinitesimal gauge contact symmetry
`\tilde{\varphi}_8(A) = A(t)` of `eulerEqOp u = 0`. -/
theorem isRealContactSymmetry_realSymPhi8 (A : ℝ → ℝ) : IsRealContactSymmetry (realSymPhi8 A) := by
  rw [isRealContactSymmetry_iff]
  intro U u _ z _
  exact linEulerOp_realSymPhi8 A u z

/-- Any linear combination of `realSymPhi1`..`realSymPhi5` together with `realSymPhi6 A₁`,
`realSymPhi7 A₂`, and `realSymPhi8 A₃` for `C^4` parameter functions `A₁, A₂, A₃` defines an
infinitesimal contact symmetry of `\Delta u_t = J(u, \Delta u)`. -/
theorem isRealContactSymmetry_of_eq_generators {Φ : Jet1 → ℝ}
    {c₁ c₂ c₃ c₄ c₅ : ℝ} {A₁ A₂ A₃ : ℝ → ℝ}
    (hA₁ : ContDiff ℝ 4 A₁) (hA₂ : ContDiff ℝ 4 A₂) (hA₃ : ContDiff ℝ 4 A₃)
    (hEq : ∀ ξ : Jet1, Φ ξ =
      c₁ * realSymPhi1 ξ + c₂ * realSymPhi2 ξ + c₃ * realSymPhi3 ξ +
        c₄ * realSymPhi4 ξ + c₅ * realSymPhi5 ξ +
        realSymPhi6 A₁ ξ + realSymPhi7 A₂ ξ + realSymPhi8 A₃ ξ) :
    IsRealContactSymmetry Φ := by
  rw [isRealContactSymmetry_iff]
  intro U u hu z hz
  rcases isEulerEqSolutionOn_iff.mp hu with ⟨hU, hu4, -⟩
  have hu4z : ContDiffAt ℝ 4 u z := hu4.contDiffAt (hU.mem_nhds hz)
  have hj1_cd : ContDiffAt ℝ 3 (jet1Lift u) z := contDiffAt_jet1Lift_real hu4z
  have h1 : ContDiffAt ℝ 3 (evalJet1 realSymPhi1 u) z :=
    (((contDiffAt_jcoord 0 _).neg.mul (contDiffAt_jcoord 4 _)).sub
      (contDiffAt_jcoord 3 _)).comp z hj1_cd
  have h2 : ContDiffAt ℝ 3 (evalJet1 realSymPhi2 u) z :=
    ((contDiffAt_jcoord 4 _).neg).comp z hj1_cd
  have h3 : ContDiffAt ℝ 3 (evalJet1 realSymPhi3 u) z :=
    (((contDiffAt_jcoord 2 _).mul (contDiffAt_jcoord 5 _)).sub
      ((contDiffAt_jcoord 1 _).mul (contDiffAt_jcoord 6 _))).comp z hj1_cd
  have h4 : ContDiffAt ℝ 3 (evalJet1 realSymPhi4 u) z :=
    (((contDiffAt_jcoord 0 _).mul
      (((contDiffAt_jcoord 2 _).mul (contDiffAt_jcoord 5 _)).sub
        ((contDiffAt_jcoord 1 _).mul (contDiffAt_jcoord 6 _)))).sub
      (contDiffAt_const.mul
        (((contDiffAt_jcoord 1 _).pow 2).add ((contDiffAt_jcoord 2 _).pow 2)))).comp z hj1_cd
  have h5 : ContDiffAt ℝ 3 (evalJet1 realSymPhi5 u) z :=
    ((((contDiffAt_jcoord 1 _).neg.mul (contDiffAt_jcoord 5 _)).sub
      ((contDiffAt_jcoord 2 _).mul (contDiffAt_jcoord 6 _))).add
      (contDiffAt_const.mul (contDiffAt_jcoord 3 _))).comp z hj1_cd
  have h6 : ContDiffAt ℝ 3 (evalJet1 (realSymPhi6 A₁) u) z := by
    have heq6 : evalJet1 (realSymPhi6 A₁) u =
      fun w ↦ -A₁ (w 0) * dx u w + deriv A₁ (w 0) * w 2 := by
      ext w; rw [evalJet1_def, realSymPhi6_def, jet1Lift_def]; dsimp
    rw [heq6]
    have hA1_3 : ContDiffAt ℝ 3 (fun t ↦ -A₁ t) (z 0) :=
      ((hA₁.contDiffAt : ContDiffAt ℝ 4 A₁ (z 0)).of_le (by norm_num)).neg
    have hA1p_3 : ContDiffAt ℝ 3 (deriv A₁) (z 0) :=
      contDiffAt_deriv_of (hA₁.contDiffAt : ContDiffAt ℝ 4 A₁ (z 0)) (by norm_num)
    exact ((hA1_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_pderiv hu4z (by norm_num))).add
      ((hA1p_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 2 z))
  have h7 : ContDiffAt ℝ 3 (evalJet1 (realSymPhi7 A₂) u) z := by
    have heq7 : evalJet1 (realSymPhi7 A₂) u =
      fun w ↦ -A₂ (w 0) * dy u w - deriv A₂ (w 0) * w 1 := by
      ext w; rw [evalJet1_def, realSymPhi7_def, jet1Lift_def]; dsimp
    rw [heq7]
    have hA2_3 : ContDiffAt ℝ 3 (fun t ↦ -A₂ t) (z 0) :=
      ((hA₂.contDiffAt : ContDiffAt ℝ 4 A₂ (z 0)).of_le (by norm_num)).neg
    have hA2p_3 : ContDiffAt ℝ 3 (deriv A₂) (z 0) :=
      contDiffAt_deriv_of (hA₂.contDiffAt : ContDiffAt ℝ 4 A₂ (z 0)) (by norm_num)
    exact ((hA2_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_pderiv hu4z (by norm_num))).sub
      ((hA2p_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 1 z))
  have h8 : ContDiffAt ℝ 3 (evalJet1 (realSymPhi8 A₃) u) z := by
    have heq8 : evalJet1 (realSymPhi8 A₃) u = fun w ↦ A₃ (w 0) := by
      ext w; rw [evalJet1_def, realSymPhi8_def, jet1Lift_def]; dsimp
    rw [heq8]
    exact ((hA₃.contDiffAt : ContDiffAt ℝ 4 A₃ (z 0)).of_le (by norm_num)).comp z
      (contDiffAt_coord 0 z)
  have hev : evalJet1 Φ u =ᶠ[𝓝 z] fun w ↦
      c₁ * evalJet1 realSymPhi1 u w + c₂ * evalJet1 realSymPhi2 u w +
        c₃ * evalJet1 realSymPhi3 u w + c₄ * evalJet1 realSymPhi4 u w +
        c₅ * evalJet1 realSymPhi5 u w + evalJet1 (realSymPhi6 A₁) u w +
        evalJet1 (realSymPhi7 A₂) u w + evalJet1 (realSymPhi8 A₃) u w := by
    filter_upwards with w
    simp only [evalJet1_def, hEq]
  have hs1 := (isRealContactSymmetry_iff _).mp isRealContactSymmetry_realSymPhi1 U u hu z hz
  have hs2 := (isRealContactSymmetry_iff _).mp isRealContactSymmetry_realSymPhi2 U u hu z hz
  have hs3 := (isRealContactSymmetry_iff _).mp isRealContactSymmetry_realSymPhi3 U u hu z hz
  have hs4 := (isRealContactSymmetry_iff _).mp isRealContactSymmetry_realSymPhi4 U u hu z hz
  have hs5 := (isRealContactSymmetry_iff _).mp isRealContactSymmetry_realSymPhi5 U u hu z hz
  have hs6 := (isRealContactSymmetry_iff _).mp (isRealContactSymmetry_realSymPhi6 hA₁) U u hu z hz
  have hs7 := (isRealContactSymmetry_iff _).mp (isRealContactSymmetry_realSymPhi7 hA₂) U u hu z hz
  have hs8 := (isRealContactSymmetry_iff _).mp (isRealContactSymmetry_realSymPhi8 A₃) U u hu z hz
  have hc1 := contDiffAt_const (c := c₁) |>.mul h1
  have hc2 := contDiffAt_const (c := c₂) |>.mul h2
  have hc3 := contDiffAt_const (c := c₃) |>.mul h3
  have hc4 := contDiffAt_const (c := c₄) |>.mul h4
  have hc5 := contDiffAt_const (c := c₅) |>.mul h5
  rw [linEulerOp_congr_of_eventuallyEq hev,
    linEulerOp_add ((((((hc1.add hc2).add hc3).add hc4).add hc5).add h6).add h7) h8,
    linEulerOp_add (((((hc1.add hc2).add hc3).add hc4).add hc5).add h6) h7,
    linEulerOp_add ((((hc1.add hc2).add hc3).add hc4).add hc5) h6,
    linEulerOp_add (((hc1.add hc2).add hc3).add hc4) hc5,
    linEulerOp_add ((hc1.add hc2).add hc3) hc4,
    linEulerOp_add (hc1.add hc2) hc3,
    linEulerOp_add hc1 hc2,
    linEulerOp_const_mul h1, linEulerOp_const_mul h2, linEulerOp_const_mul h3,
    linEulerOp_const_mul h4, linEulerOp_const_mul h5,
    hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

end OffShellAndGenerators

/-! ### 3. The Eight Reduced Real-Variable NCLs and Non-Degenerate Witness -/

/-- The eight infinitesimal contact symmetry generators `\tilde{\varphi}_1, \dots,
\tilde{\varphi}_8` of `\Delta u_t = J(u, \Delta u)` indexed by `Fin 8`. -/
def realSymPhiFamily (A : ℝ → ℝ) : Fin 8 → (Jet1 → ℝ) :=
  ![realSymPhi1, realSymPhi2, realSymPhi3, realSymPhi4, realSymPhi5,
    realSymPhi6 A, realSymPhi7 A, realSymPhi8 A]

theorem realSymPhiFamily_def (A : ℝ → ℝ) :
    realSymPhiFamily A =
      ![realSymPhi1, realSymPhi2, realSymPhi3, realSymPhi4, realSymPhi5,
        realSymPhi6 A, realSymPhi7 A, realSymPhi8 A] := rfl

/-- The reduced real-variable nonlocal conservation law 2-form `\tilde{\omega}_i` (`i : Fin 8`)
obtained by substituting `q = \tilde{\varphi}_i[u]` and `p = p_0` into `realReducedCL`
(`Morozov_ncls_for_Euler_eq.tex`, lines 598–600). -/
def realOmegaNCL (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℝ :=
  realReducedCL lam mu eps u (evalJet1 (realSymPhiFamily A i) u) s

theorem realOmegaNCL_def (i : Fin 8) (A : ℝ → ℝ) (lam mu eps : ℝ) (u s : Spacetime → ℝ) :
    realOmegaNCL i A lam mu eps u s =
      realReducedCL lam mu eps u (evalJet1 (realSymPhiFamily A i) u) s := rfl

private lemma contDiffOn_evalJet1_realSymPhi {U : Set Spacetime} (i : Fin 8) {A : ℝ → ℝ}
    {u : Spacetime → ℝ} (hA : ContDiff ℝ 5 A) (hu5 : ContDiffOn ℝ 5 u U) (hU : IsOpen U) :
    ContDiffOn ℝ 4 (evalJet1 (realSymPhiFamily A i) u) U := by
  have hu4 : ContDiffOn ℝ 4 u U := hu5.of_le (by norm_num)
  have hA4 : ContDiffOn ℝ 4 (fun w : Spacetime ↦ A (w 0)) U :=
    ((hA.of_le (by norm_num)).comp (contDiff_coord 0)).contDiffOn
  have hAp4 : ContDiffOn ℝ 4 (fun w : Spacetime ↦ deriv A (w 0)) U :=
    (((hA.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const).comp
      (contDiff_coord 0)).contDiffOn
  fin_cases i
  · suffices ContDiffOn ℝ 4 (fun w ↦ -w 0 * dt u w - u w) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi1_def, jet1Lift_def]
    exact ((contDiffOn_coord 0 U).neg.mul (contDiffOn_pderiv hu5 hU (by norm_num))).sub hu4
  · suffices ContDiffOn ℝ 4 (fun w ↦ -dt u w) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi2_def, jet1Lift_def]
    exact (contDiffOn_pderiv hu5 hU (by norm_num)).neg
  · suffices ContDiffOn ℝ 4 (fun w ↦ w 2 * dx u w - w 1 * dy u w) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi3_def, jet1Lift_def]
    exact ((contDiffOn_coord 2 U).mul (contDiffOn_pderiv hu5 hU (by norm_num))).sub
      ((contDiffOn_coord 1 U).mul (contDiffOn_pderiv hu5 hU (by norm_num)))
  · suffices ContDiffOn ℝ 4
        (fun w ↦ w 0 * (w 2 * dx u w - w 1 * dy u w) - (1 / 2 : ℝ) * (w 1 ^ 2 + w 2 ^ 2)) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi4_def, jet1Lift_def]
    exact ((contDiffOn_coord 0 U).mul
      (((contDiffOn_coord 2 U).mul (contDiffOn_pderiv hu5 hU (by norm_num))).sub
        ((contDiffOn_coord 1 U).mul (contDiffOn_pderiv hu5 hU (by norm_num))))).sub
      (contDiffOn_const.mul (((contDiffOn_coord 1 U).pow 2).add ((contDiffOn_coord 2 U).pow 2)))
  · suffices ContDiffOn ℝ 4 (fun w ↦ -w 1 * dx u w - w 2 * dy u w + 2 * u w) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi5_def, jet1Lift_def]
    exact (((contDiffOn_coord 1 U).neg.mul (contDiffOn_pderiv hu5 hU (by norm_num))).sub
      ((contDiffOn_coord 2 U).mul (contDiffOn_pderiv hu5 hU (by norm_num)))).add
      (contDiffOn_const.mul hu4)
  · suffices ContDiffOn ℝ 4 (fun w ↦ -A (w 0) * dx u w + deriv A (w 0) * w 2) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi6_def, jet1Lift_def]
    exact (hA4.neg.mul (contDiffOn_pderiv hu5 hU (by norm_num))).add
      (hAp4.mul (contDiffOn_coord 2 U))
  · suffices ContDiffOn ℝ 4 (fun w ↦ -A (w 0) * dy u w - deriv A (w 0) * w 1) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi7_def, jet1Lift_def]
    exact (hA4.neg.mul (contDiffOn_pderiv hu5 hU (by norm_num))).sub
      (hAp4.mul (contDiffOn_coord 1 U))
  · suffices ContDiffOn ℝ 4 (fun w ↦ A (w 0)) U by
      convert this using 1
      ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi8_def, jet1Lift_def]
    exact hA4

/-- On-shell closure of all eight reduced real-variable NCLs `\tilde{\omega}_1..\tilde{\omega}_8`
on any Laplacian covering solution `(u, s)` with `u ∈ C^5(U)`, `A ∈ C^5`, and
`\Delta u_x \neq 0` on `U`. -/
theorem realOmegaNCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn {U : Set Spacetime}
    (i : Fin 8) {A : ℝ → ℝ} {lam mu eps : ℝ} {u s : Spacetime → ℝ}
    (hcov : IsRealCoveringSolutionOn U lam mu eps u s)
    (hA : ContDiff ℝ 5 A) (hu5 : ContDiffOn ℝ 5 u U)
    (hdux : ∀ z ∈ U, dx (lap u) z ≠ 0) :
    ∀ z ∈ U, extDeriv (realOmegaNCL i A lam mu eps u s) z = 0 := by
  have heu := (isRealCoveringSolutionOn_iff.mp hcov).1
  have hU : IsOpen U := (isEulerEqSolutionOn_iff.mp heu).1
  have hA4 : ContDiff ℝ 4 A := hA.of_le (by norm_num)
  have hsym : IsRealContactSymmetry (realSymPhiFamily A i) := by
    fin_cases i
    · exact isRealContactSymmetry_realSymPhi1
    · exact isRealContactSymmetry_realSymPhi2
    · exact isRealContactSymmetry_realSymPhi3
    · exact isRealContactSymmetry_realSymPhi4
    · exact isRealContactSymmetry_realSymPhi5
    · exact isRealContactSymmetry_realSymPhi6 hA4
    · exact isRealContactSymmetry_realSymPhi7 hA4
    · exact isRealContactSymmetry_realSymPhi8 A
  rw [realOmegaNCL_def]
  exact realReducedCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn hcov
    (contDiffOn_evalJet1_realSymPhi i hA hu5 hU)
    (fun z hz ↦ (isRealContactSymmetry_iff _).mp hsym U u heu z hz) hdux

/-- Unconditional non-degenerate witness showing that the reduced real-variable nonlocal
conservation law `realOmegaNCL 7` is simultaneously closed and nonvanishing on a global smooth
Laplacian covering solution with `\Delta u_x \neq 0`. -/
theorem realEulerNCL_covering_witness :
    ∃ U lam mu eps A u s, ∃ z ∈ U,
      IsRealCoveringSolutionOn U lam mu eps u s ∧
      ContDiff ℝ 4 A ∧
      dx (lap u) z ≠ 0 ∧
      extDeriv (realOmegaNCL 7 A lam mu eps u s) z = 0 ∧
      realOmegaNCL 7 A lam mu eps u s z ≠ 0 := by
  let u : Spacetime → ℝ := fun w ↦ w 1 ^ 3
  let s : Spacetime → ℝ := fun w ↦ (1 / 2 : ℝ) * w 0 * w 1 ^ 2 + (1 / 6 : ℝ) * w 2
  let A : ℝ → ℝ := fun _ ↦ 1
  let z : Spacetime := ![1, 1, 0]
  have hu_cd : ∀ {n : ℕ∞ω}, ContDiff ℝ n u := fun {n} ↦ (contDiff_coord 1).pow 3
  have hs_cd : ContDiff ℝ 4 s :=
    ((contDiff_const.mul (contDiff_coord 0)).mul ((contDiff_coord 1).pow 2)).add
      (contDiff_const.mul (contDiff_coord 2))
  have hA_cd : ∀ {n : ℕ∞ω}, ContDiff ℝ n A := fun {n} ↦ contDiff_const
  have hp_u : ∀ (i : Fin 3) (w : Spacetime),
      pderiv i u w = if (1 : Fin 3) = i then 3 * w 1 ^ 2 else 0 := fun i w ↦ by
    have hc : (fun v : Spacetime ↦ v 1 ^ 3) = fun v ↦ v 1 ^ 2 * v 1 := by ext v; ring
    have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1 ^ 2) w :=
      diffAt_pow (diffAt_coord 1 w) 2
    have hsq : (fun v : Spacetime ↦ v 1 ^ 2) = fun v ↦ v 1 * v 1 := by ext v; ring
    change pderiv i (fun v : Spacetime ↦ v 1 ^ 3) w = _
    rw [hc, pderiv_mul hd2 (diffAt_coord 1 w), hsq,
      pderiv_mul (diffAt_coord 1 w) (diffAt_coord 1 w), pderiv_coord]
    fin_cases i <;> simp ; ring
  have hdt_u : dt u = fun _ ↦ 0 := by ext w; rw [dt_eq_pderiv, hp_u]; norm_num
  have hdx_u : dx u = fun w ↦ 3 * w 1 ^ 2 := by ext w; rw [dx_eq_pderiv, hp_u]; norm_num
  have hdy_u : dy u = fun _ ↦ 0 := by ext w; rw [dy_eq_pderiv, hp_u]; norm_num
  have hdxx_u : dx (dx u) = fun w ↦ 6 * w 1 := by
    ext w
    have hsq : (fun v : Spacetime ↦ v 1 ^ 2) = fun v ↦ v 1 * v 1 := by ext v; ring
    rw [hdx_u, dx_eq_pderiv, pderiv_const_mul 3 (diffAt_pow (diffAt_coord 1 w) 2), hsq,
      pderiv_mul (diffAt_coord 1 w) (diffAt_coord 1 w), pderiv_coord]
    norm_num; ring
  have hdxy_u : dxy u = fun _ ↦ 0 := by
    ext w
    change pderiv 1 (dy u) w = 0
    rw [hdy_u, pderiv_const]
  have hlap_u : lap u = fun w ↦ 6 * w 1 := by
    ext w; rw [lap_def, hdxx_u, hdy_u, dy_eq_pderiv, pderiv_const]; ring
  have hdux_u : dx (lap u) = fun _ ↦ 6 := by
    ext w; rw [hlap_u, dx_eq_pderiv, pderiv_const_mul 6 (diffAt_coord 1 w), pderiv_coord]; norm_num
  have hduy_u : dy (lap u) = fun _ ↦ 0 := by
    ext w; rw [hlap_u, dy_eq_pderiv, pderiv_const_mul 6 (diffAt_coord 1 w), pderiv_coord]; norm_num
  have hp_s : ∀ (i : Fin 3) (w : Spacetime),
      pderiv i s w =
        (if (0 : Fin 3) = i then (1 / 2 : ℝ) * w 1 ^ 2 else 0) +
          (if (1 : Fin 3) = i then w 0 * w 1 else 0) +
          (if (2 : Fin 3) = i then (1 / 6 : ℝ) else 0) := fun i w ↦ by
    have hd2 := diffAt_pow (diffAt_coord 1 w) 2
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ (1 / 2 : ℝ) * v 0 * v 1 ^ 2) w :=
      ((differentiableAt_const (1 / 2 : ℝ)).fun_mul (diffAt_coord 0 w)).fun_mul hd2
    have hsq : (fun v : Spacetime ↦ v 1 ^ 2) = fun v ↦ v 1 * v 1 := by ext v; ring
    rw [show s = fun v ↦ (1 / 2 : ℝ) * v 0 * v 1 ^ 2 + (1 / 6 : ℝ) * v 2 from rfl,
      pderiv_add hd1 ((differentiableAt_const (1 / 6 : ℝ)).fun_mul (diffAt_coord 2 w)),
      pderiv_mul ((differentiableAt_const (1 / 2 : ℝ)).fun_mul (diffAt_coord 0 w)) hd2,
      pderiv_const_mul (1 / 2 : ℝ) (diffAt_coord 0 w),
      pderiv_const_mul (1 / 6 : ℝ) (diffAt_coord 2 w), hsq,
      pderiv_mul (diffAt_coord 1 w) (diffAt_coord 1 w), pderiv_coord, pderiv_coord, pderiv_coord]
    fin_cases i <;> simp ; ring
  have hdt_s : dt s = fun w ↦ (1 / 2 : ℝ) * w 1 ^ 2 := by
    ext w; rw [dt_eq_pderiv, hp_s]; norm_num
  have hdx_s : dx s = fun w ↦ w 0 * w 1 := by
    ext w; rw [dx_eq_pderiv, hp_s]; norm_num
  have hdy_s : dy s = fun _ ↦ (1 / 6 : ℝ) := by
    ext w; rw [dy_eq_pderiv, hp_s]; norm_num
  have hcov : IsRealCoveringSolutionOn Set.univ 1 0 0 u s := by
    refine isRealCoveringSolutionOn_iff.mpr
      ⟨isEulerEqSolutionOn_iff.mpr ⟨isOpen_univ, hu_cd.contDiffOn, fun w _ ↦ ?_⟩,
        hs_cd.contDiffOn, fun w _ ↦ ⟨?_, ?_⟩⟩
    · rw [eulerEqOp_def, hdt_u, lap_const_zero, jacobi_def, hdy_u, hduy_u]; ring
    · rw [realCoveringOp₁_def, hdt_s, jacobi_def, hdx_u, hdy_u, hdy_s]; ring
    · rw [realCoveringOp₂_def, hlap_u, jacobi_def, hdy_s]
      simp only [dx_eq_pderiv, pderiv_const_mul 6 (diffAt_coord 1 w), pderiv_coord]
      norm_num
  have hq_eq : evalJet1 (realSymPhiFamily A 7) u = fun _ ↦ (1 : ℝ) := by
    ext w; simp [realSymPhiFamily_def, evalJet1_def, realSymPhi8_def, jet1Lift_def, A]
  have hsh_eq : realCosymShift 1 0 0 u = fun w ↦ (1 / 4 : ℝ) * w 0 * (w 1 ^ 2 + w 2 ^ 2) := by
    ext w
    change (0 + 2 * 0) * w 0 * u w + (1 / 4 : ℝ) * 1 * w 0 * (w 1 ^ 2 + w 2 ^ 2) = _
    ring
  have hp_sh : ∀ (i : Fin 3) (w : Spacetime),
      pderiv i (realCosymShift 1 0 0 u) w =
        (if (0 : Fin 3) = i then (1 / 4 : ℝ) * (w 1 ^ 2 + w 2 ^ 2) else 0) +
          (if (1 : Fin 3) = i then (1 / 2 : ℝ) * w 0 * w 1 else 0) +
          (if (2 : Fin 3) = i then (1 / 2 : ℝ) * w 0 * w 2 else 0) := fun i w ↦ by
    have hd1 := (differentiableAt_const (1 / 4 : ℝ)).fun_mul (diffAt_coord 0 w)
    have hd_sq1 := diffAt_pow (diffAt_coord 1 w) 2
    have hd_sq2 := diffAt_pow (diffAt_coord 2 w) 2
    have hsq1 : (fun v : Spacetime ↦ v 1 ^ 2) = fun v ↦ v 1 * v 1 := by ext v; ring
    have hsq2 : (fun v : Spacetime ↦ v 2 ^ 2) = fun v ↦ v 2 * v 2 := by ext v; ring
    rw [hsh_eq, pderiv_mul hd1 (hd_sq1.fun_add hd_sq2),
      pderiv_const_mul (1 / 4 : ℝ) (diffAt_coord 0 w), pderiv_add hd_sq1 hd_sq2,
      hsq1, hsq2, pderiv_mul (diffAt_coord 1 w) (diffAt_coord 1 w),
      pderiv_mul (diffAt_coord 2 w) (diffAt_coord 2 w), pderiv_coord, pderiv_coord, pderiv_coord]
    fin_cases i <;> simp <;> ring
  have hdx_sh : dx (realCosymShift 1 0 0 u) z = 1 / 2 := by
    rw [dx_eq_pderiv, hp_sh]; dsimp [z]; norm_num
  have hdy_sh : dy (realCosymShift 1 0 0 u) = fun w ↦ (1 / 2 : ℝ) * w 0 * w 2 := by
    ext w; rw [dy_eq_pderiv, hp_sh]; norm_num
  have hdyy_sh : dy (dy (realCosymShift 1 0 0 u)) z = 1 / 2 := by
    rw [hdy_sh, dy_eq_pderiv,
      pderiv_mul ((differentiableAt_const (1 / 2 : ℝ)).fun_mul (diffAt_coord 0 z))
        (diffAt_coord 2 z),
      pderiv_const_mul (1 / 2 : ℝ) (diffAt_coord 0 z), pderiv_coord, pderiv_coord]
    dsimp [z]; norm_num
  have hdty_sh : dy (dt (realCosymShift 1 0 0 u)) z = 0 := by
    have hdt_sh : dt (realCosymShift 1 0 0 u) = fun w ↦ (1 / 4 : ℝ) * (w 1 ^ 2 + w 2 ^ 2) := by
      ext w; rw [dt_eq_pderiv, hp_sh]; norm_num
    have hd_sq1 := diffAt_pow (diffAt_coord 1 z) 2
    have hd_sq2 := diffAt_pow (diffAt_coord 2 z) 2
    have hsq1 : (fun v : Spacetime ↦ v 1 ^ 2) = fun v ↦ v 1 * v 1 := by ext v; ring
    have hsq2 : (fun v : Spacetime ↦ v 2 ^ 2) = fun v ↦ v 2 * v 2 := by ext v; ring
    rw [hdt_sh, dy_eq_pderiv, pderiv_const_mul (1 / 4 : ℝ) (hd_sq1.fun_add hd_sq2),
      pderiv_add hd_sq1 hd_sq2, hsq1, hsq2,
      pderiv_mul (diffAt_coord 1 z) (diffAt_coord 1 z),
      pderiv_mul (diffAt_coord 2 z) (diffAt_coord 2 z), pderiv_coord, pderiv_coord]
    dsimp [z]; norm_num
  have hK2 : realReducedK₂ 1 0 0 u (evalJet1 (realSymPhiFamily A 7) u) s z = -3 / 2 := by
    rw [realReducedK₂_def, realCanonicalK₂_def, hq_eq, hdx_s, hdxx_u, hdxy_u, hdx_u, hdy_u, hlap_u,
      hdyy_sh, hdx_sh, hdy_sh, hdty_sh,
      show dx (fun _ : Spacetime ↦ (1 : ℝ)) z = 0 by rw [dx_eq_pderiv, pderiv_const],
      show dy (fun _ : Spacetime ↦ (1 : ℝ)) z = 0 by rw [dy_eq_pderiv, pderiv_const],
      show dy (dy (fun _ : Spacetime ↦ (1 : ℝ))) z = 0 by
        change pderiv 2 (dy (fun _ : Spacetime ↦ (1 : ℝ))) z = 0
        rw [show dy (fun _ : Spacetime ↦ (1 : ℝ)) = fun _ ↦ 0 by
            ext w; rw [dy_eq_pderiv, pderiv_const],
          pderiv_const]]
    dsimp [z]; norm_num
  have hne : realOmegaNCL 7 A 1 0 0 u s z ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg DFunLike.coe h0) ![basisVec 0, basisVec 1]
    rw [realOmegaNCL_def, realReducedCL_def, twoForm_apply_e01, hK2] at hval
    norm_num at hval
  refine ⟨Set.univ, 1, 0, 0, A, u, s, z, mem_univ z, hcov, hA_cd,
    by rw [hdux_u]; norm_num, ?_, hne⟩
  exact realOmegaNCL_extDeriv_eq_zero_of_isRealCoveringSolutionOn 7 hcov hA_cd hu_cd.contDiffOn
    (fun w _ ↦ by rw [hdux_u]; norm_num) z (mem_univ z)

end EulerVorticity

end Papers.arxiv_2507_22578

end
