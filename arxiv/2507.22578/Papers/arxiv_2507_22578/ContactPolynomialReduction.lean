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

public import Papers.arxiv_2507_22578.ContactLinearSpatialTests

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bilinear Spatial Polynomial Reduction of Infinitesimal Contact Symmetries

Starting from `symBase_linear_in_u` and `symBase_linear_spatial_tests`, this module evaluates the
linearized PDE condition `\ell_F(\Phi[u]) = 0` on the bilinear spatial polynomial solutions
`u(t, x, y) = (x - x_0)(y - y_0 + 1)` and `u(t, x, y) = (x - x_0 + 1)(y - y_0)` (`u_{xy} = 1`)
to prove `symBase_bilinear_spatial_tests`:
* `C(t, x, y) = c_0(t) + c_x(t) x + c_y(t) y`,
* `\alpha(t, x) = \alpha_0(t) + \alpha_1(t) x - c_x(t) x^2`,
* `\beta(t, y) = \beta_0(t) + \beta_1(t) y - c_y(t) y^2`,
* `D_{xy}(t, x, y) = c_4(t) - c_x'(t) x + c_y'(t) y` with `c_4' = c_x'' = c_y'' = 0`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.symBase_bilinear_spatial_tests`

## Source correspondence

* Proposition 3 (`\varphi_1, \dots, \varphi_8` completeness) in `Morozov_ncls_for_Euler_eq.tex`
  (lines 288–314).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open Filter Set
open scoped ContDiff Topology

theorem comm_deriv_two_var {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (a b : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ F r s) a) b = deriv (fun s ↦ deriv (fun r ↦ F s r) b) a := by
  let G : ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2
  have hpG := hF.differentiable (by norm_num)
  have h1 : ∀ u v, deriv (fun r ↦ F r v) u = fderiv ℝ G (u, v) (1, 0) := fun u v ↦ by
    have hline : HasDerivAt (fun x : ℝ ↦ (x, v)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    change deriv (G ∘ fun x : ℝ ↦ (x, v)) u = _
    exact ((hpG (u, v)).hasFDerivAt.comp_hasDerivAt u hline).deriv
  have h2 : ∀ u v, deriv (fun r ↦ F u r) v = fderiv ℝ G (u, v) (0, 1) := fun u v ↦ by
    have hline : HasDerivAt (fun y : ℝ ↦ (u, y)) (0, 1) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    change deriv (G ∘ fun y : ℝ ↦ (u, y)) v = _
    exact ((hpG (u, v)).hasFDerivAt.comp_hasDerivAt v hline).deriv
  have hsym := (hF.contDiffAt : ContDiffAt ℝ 2 G (a, b)).isSymmSndFDerivAt (by norm_num)
  have hdG1 := (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (a, b)
  have hcd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) (a, b) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero (a, b)
  have hcd2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) (a, b) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero (a, b)
  have hclm1 : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) (a, b) (0, 1) =
      fderiv ℝ (fderiv ℝ G) (a, b) (0, 1) (1, 0) := by
    simpa using congrFun (congrArg DFunLike.coe
      (hdG1.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (a, b))).fderiv)
      ((0 : ℝ), (1 : ℝ))
  have hclm2 : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) (a, b) (1, 0) =
      fderiv ℝ (fderiv ℝ G) (a, b) (1, 0) (0, 1) := by
    simpa using congrFun (congrArg DFunLike.coe
      (hdG1.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (a, b))).fderiv)
      ((1 : ℝ), (0 : ℝ))
  have hl1 : HasDerivAt (fun s : ℝ ↦ (a, s)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hl2 : HasDerivAt (fun s : ℝ ↦ (s, b)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  rw [show (fun s ↦ deriv (fun r ↦ F r s) a) =
        (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) ∘ (fun s ↦ (a, s)) from funext fun s ↦ h1 a s,
      show (fun s ↦ deriv (fun r ↦ F s r) b) =
        (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) ∘ (fun s ↦ (s, b)) from funext fun s ↦ h2 s b,
      (hcd1.hasFDerivAt.comp_hasDerivAt b hl1).deriv,
      (hcd2.hasFDerivAt.comp_hasDerivAt a hl2).deriv,
      hclm1, hclm2]
  exact hsym.eq (0, 1) (1, 0)

/-! ### 1. Bilinear Spatial Polynomial Reduction -/

/-- Step 2 of the polynomial test hierarchy: testing `u(w) = (w 1 - x₀) * (w 2 - y₀ + 1)` and
`u(w) = (w 1 - x₀ + 1) * (w 2 - y₀)` (`dxy u = 1`) proves `C(t, x, y) = c₀(t) + cx(t) x + cy(t) y`,
reduces `α` and `β` to quadratics in `x` and `y`, and determines `D_xy(t, x, y)`. -/
theorem symBase_bilinear_spatial_tests {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) :
    ∃ (c₀ cx cy c₄ : ℝ → ℝ),
      ContDiff ℝ 3 c₀ ∧ ContDiff ℝ 2 cx ∧ ContDiff ℝ 2 cy ∧ ContDiff ℝ 2 c₄ ∧
      (∀ t x y, deriv (fun s ↦ symBase Φ t x y s) 0 = c₀ t + cx t * x + cy t * y) ∧
      (∀ t x, symAlpha Φ t x =
        symAlpha Φ t 0 + deriv (fun s ↦ symAlpha Φ t s) 0 * x - cx t * x ^ 2) ∧
      (∀ t y, symBeta Φ t y =
        symBeta Φ t 0 + deriv (fun s ↦ symBeta Φ t s) 0 * y - cy t * y ^ 2) ∧
      (∀ t x y, deriv (fun r ↦ deriv (fun s ↦ symBase Φ t r s 0) y) x =
        c₄ t - deriv cx t * x + deriv cy t * y) ∧
      (∀ t, deriv c₄ t = 0) ∧
      (∀ t, deriv (deriv cx) t = 0) ∧
      (∀ t, deriv (deriv cy) t = 0) := by
  rcases symBase_linear_in_u hΦ hSym with ⟨hϕ_lin, hD_txy, h_eqA⟩
  rcases symBase_linear_spatial_tests hΦ hSym with ⟨hC_yy, hC_xx, hD_xyy, hD_xyx⟩
  let α := symAlpha Φ
  let β := symBeta Φ
  let C (t x y : ℝ) := deriv (fun s ↦ symBase Φ t x y s) 0
  let D (t x y : ℝ) := symBase Φ t x y 0
  let D_xy (t x y : ℝ) := deriv (fun r ↦ deriv (fun s ↦ D t r s) y) x
  have hα_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ α p.1 p.2) := contDiff_symAlpha hΦ (by norm_num)
  have hβ_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ β p.1 p.2) := contDiff_symBeta hΦ (by norm_num)
  have hD_cd : ContDiff ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ D p.1 p.2.1 p.2.2) :=
    (contDiff_symBase hΦ).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)))
  have hC_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ C p.1 p.2.1 p.2.2) := by
    have hϕu_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦
        deriv (fun s ↦ symBase Φ q.1 q.2.1 q.2.2.1 s) q.2.2.2) := by
      have hf : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦
          fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ symBase Φ r.1 r.2.1 r.2.2.1 r.2.2.2) q (0, 0, 0, 1)) :=
        ((contDiff_symBase hΦ).fderiv_right le_rfl).clm_apply contDiff_const
      have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦
          deriv (fun s ↦ symBase Φ q.1 q.2.1 q.2.2.1 s) q.2.2.2) =
          fun q : ℝ × ℝ × ℝ × ℝ ↦
            fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ symBase Φ r.1 r.2.1 r.2.2.1 r.2.2.2)
              q (0, 0, 0, 1) := by
        ext q; have hp := (contDiff_symBase hΦ).differentiable (by norm_num) q
        have hline : HasDerivAt (fun s ↦ (q.1, q.2.1, q.2.2.1, s)) (0, 0, 0, 1) q.2.2.2 :=
          (hasDerivAt_const (x := q.2.2.2) q.1).prodMk
            ((hasDerivAt_const (x := q.2.2.2) q.2.1).prodMk
              ((hasDerivAt_const (x := q.2.2.2) q.2.2.1).prodMk (hasDerivAt_id q.2.2.2)))
        exact (hp.hasFDerivAt.comp_hasDerivAt q.2.2.2 hline).deriv
      rwa [heq]
    exact hϕu_cd.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)))
  let C_x (t x y : ℝ) := deriv (fun s ↦ C t s y) x
  let C_y (t x y : ℝ) := deriv (fun s ↦ C t x s) y
  let C_xy (t x y : ℝ) := deriv (fun r ↦ C_y t r y) x
  let α_x (t x : ℝ) := deriv (fun s ↦ α t s) x
  let β_y (t y : ℝ) := deriv (fun s ↦ β t s) y
  have hCx_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ C_x p.1 p.2.1 p.2.2) :=
    contDiff_partial_three1 hC_cd
  have hCy_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ C_y p.1 p.2.1 p.2.2) :=
    contDiff_partial_three2 hC_cd
  have hCxy_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ C_xy p.1 p.2.1 p.2.2) :=
    contDiff_partial_three1 hCy_cd
  have hαx_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ α_x p.1 p.2) := contDiff_partial_two1 hα_cd
  have hβy_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ β_y p.1 p.2) := contDiff_partial_two1 hβ_cd
  let Dy (t x y : ℝ) := deriv (fun s ↦ D t x s) y
  have hDy_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ Dy p.1 p.2.1 p.2.2) :=
    contDiff_partial_three2 hD_cd
  have hDxy_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ D_xy p.1 p.2.1 p.2.2) :=
    contDiff_partial_three1 (F := Dy) (hDy_cd.of_le (by norm_num))
  have hDxyt_zero : ∀ t x y, deriv (fun q ↦ D_xy q x y) t = 0 := fun t x y ↦ by
    let uD : Spacetime → ℝ := fun w ↦ D (w 0) (w 1) (w 2)
    have huD_cd : ContDiff ℝ 4 uD :=
      hD_cd.comp ((contDiff_coord'' 0).prodMk ((contDiff_coord'' 1).prodMk (contDiff_coord'' 2)))
    let Dt (r a b : ℝ) := deriv (fun q ↦ D q a b) r
    have hDt_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ Dt p.1 p.2.1 p.2.2) :=
      contDiff_partial_three0 hD_cd
    have hcomm := dt_dxy_eq_dxy_dt (huD_cd.contDiffAt.of_le (by norm_num)) (z := ![t, x, y])
    rw [show dxy uD = fun w ↦ D_xy (w 0) (w 1) (w 2) from
          funext fun w ↦ dxy_three_var (hD_cd.of_le (by norm_num)) w,
        show dt uD = fun w ↦ Dt (w 0) (w 1) (w 2) from by
          ext w; change pderiv 0 uD w = _
          rw [pderiv_three_var (hD_cd.of_le (by norm_num)) 0 w]; simp [Dt]] at hcomm
    change pderiv 0 (fun w ↦ D_xy (w 0) (w 1) (w 2)) ![t, x, y] =
      dxy (fun w ↦ Dt (w 0) (w 1) (w 2)) ![t, x, y] at hcomm
    rw [pderiv_three_var (hDxy_cd.of_le (by norm_num)) 0 ![t, x, y],
      dxy_three_var (hDt_cd.of_le (by norm_num)) ![t, x, y]] at hcomm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte, add_zero, Dt, D] at hcomm
    rw [hD_txy t x y] at hcomm; exact hcomm
  -- Test 3: `u(w) = (w 1 - x₀) * (w 2 - y₀ + 1)` (`dxy u = 1`) at `![t, x₀, y₀]`
  have hβ_cy : ∀ t x₀ y₀, deriv (fun s ↦ β_y t s) y₀ + 2 * C_y t x₀ y₀ = 0 := by
    intro t x₀ y₀
    let u1 : Spacetime → ℝ := fun w ↦ (w 1 - x₀) * (w 2 - y₀ + 1)
    have hu1_cd : ContDiff ℝ 4 u1 :=
      ((contDiff_coord'' 1).sub contDiff_const).mul
        (((contDiff_coord'' 2).sub contDiff_const).add contDiff_const)
    have hdu1_t : dt u1 = fun _ ↦ 0 := by
      ext w
      change pderiv 0 (fun w : Spacetime ↦ (w 1 - x₀) * (w 2 - y₀ + 1)) w = 0
      rw [pderiv_mul ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
          (((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)).fun_add
            (differentiableAt_const 1)),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_add ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ)]
      norm_num
    have hdu1_x : dx u1 = fun w ↦ w 2 - y₀ + 1 := by
      ext w
      change pderiv 1 (fun w : Spacetime ↦ (w 1 - x₀) * (w 2 - y₀ + 1)) w = w 2 - y₀ + 1
      rw [pderiv_mul ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
          (((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)).fun_add
            (differentiableAt_const 1)),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_add ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ)]
      norm_num
    have hdu1_y : dy u1 = fun w ↦ w 1 - x₀ := by
      ext w
      change pderiv 2 (fun w : Spacetime ↦ (w 1 - x₀) * (w 2 - y₀ + 1)) w = w 1 - x₀
      rw [pderiv_mul ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
          (((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)).fun_add
            (differentiableAt_const 1)),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_add ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ)]
      norm_num
    have hdxy_u1 : ∀ w, dxy u1 w = 1 := fun w ↦ by
      rw [dxy_def, hdu1_y]
      change pderiv 1 (fun w : Spacetime ↦ w 1 - x₀) w = 1
      rw [pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_coord, pderiv_const x₀]
      norm_num
    have hlin := (isContactSymmetry_iff Φ).mp hSym Set.univ u1
      (isMainEqSolutionOn_const_dxy 1 hu1_cd hdxy_u1) ![t, x₀, y₀] (mem_univ _)
    have hq_eq : evalJet1 Φ u1 = fun w : Spacetime ↦
        α (w 0) (w 1) * (w 2 - y₀ + 1) + β (w 0) (w 2) * (w 1 - x₀) +
        C (w 0) (w 1) (w 2) * u1 w + D (w 0) (w 1) (w 2) := by
      ext w; rw [evalJet1_def, contactSymmetry_fiber_affine hΦ hSym, jet1Lift_def,
        hdu1_t, hdu1_x, hdu1_y]
      dsimp only [u1, α, β, C, D]; rw [hϕ_lin]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hdxy_q : dxy (evalJet1 Φ u1) = fun w : Spacetime ↦
        α_x (w 0) (w 1) + β_y (w 0) (w 2) +
        (C_xy (w 0) (w 1) (w 2) * u1 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀) +
          C_y (w 0) (w 1) (w 2) * (w 2 - y₀ + 1) + C (w 0) (w 1) (w 2)) +
        D_xy (w 0) (w 1) (w 2) := by
      ext w; rw [hq_eq]
      have h1 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀ + 1)) w :=
        ((hα_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 1).contDiffAt)).mul
          (((contDiff_coord'' 2).contDiffAt.sub contDiffAt_const).add contDiffAt_const)
      have h2 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀)) w :=
        ((hβ_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 2).contDiffAt)).mul
          ((contDiff_coord'' 1).contDiffAt.sub contDiffAt_const)
      have h3 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * u1 v) w :=
        ((hC_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (hu1_cd.of_le (by norm_num)).contDiffAt
      have h4 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) w :=
        (hD_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      have hdxy_1 :
          dxy (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀ + 1)) w = α_x (w 0) (w 1) := by
        have hy_eq : dy (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀ + 1)) =
            fun v : Spacetime ↦ α (v 0) (v 1) := by
          ext v
          have hd_αv : DifferentiableAt ℝ (fun v : Spacetime ↦ α (v 0) (v 1)) v :=
            DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α p.1 p.2) v
              (hα_cd.differentiable (by norm_num) (v 0, v 1))
              ((diffAt_coord'' 0 v).prodMk (diffAt_coord'' 1 v))
          change pderiv 2 (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀ + 1)) v = _
          rw [pderiv_mul hd_αv
              (((diffAt_coord'' 2 v).fun_sub (differentiableAt_const y₀)).fun_add
                (differentiableAt_const 1)),
            pderiv_two_var (hα_cd.of_le (by norm_num)) 0 1 2 (by decide) v,
            pderiv_add ((diffAt_coord'' 2 v).fun_sub (differentiableAt_const y₀))
              (differentiableAt_const 1),
            pderiv_sub (diffAt_coord'' 2 v) (differentiableAt_const y₀),
            pderiv_coord, pderiv_const y₀, pderiv_const (1 : ℝ)]
          norm_num
        rw [dxy_def, hy_eq]
        change pderiv 1 (fun v ↦ α (v 0) (v 1)) w = α_x (w 0) (w 1)
        rw [pderiv_two_var (hα_cd.of_le (by norm_num)) 0 1 1 (by decide) w]
        simp [α_x]
      have hdxy_2 : dxy (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀)) w = β_y (w 0) (w 2) := by
        have hy_eq : dy (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀)) =
            fun v : Spacetime ↦ β_y (v 0) (v 2) * (v 1 - x₀) := by
          ext v
          have hd_βv : DifferentiableAt ℝ (fun v : Spacetime ↦ β (v 0) (v 2)) v :=
            DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β p.1 p.2) v
              (hβ_cd.differentiable (by norm_num) (v 0, v 2))
              ((diffAt_coord'' 0 v).prodMk (diffAt_coord'' 2 v))
          change pderiv 2 (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀)) v = _
          rw [pderiv_mul hd_βv ((diffAt_coord'' 1 v).fun_sub (differentiableAt_const x₀)),
            pderiv_two_var (hβ_cd.of_le (by norm_num)) 0 2 2 (by decide) v,
            pderiv_sub (diffAt_coord'' 1 v) (differentiableAt_const x₀),
            pderiv_coord, pderiv_const x₀]
          simp [β_y]
        have hd_βy' : DifferentiableAt ℝ (fun v : Spacetime ↦ β_y (v 0) (v 2)) w :=
          DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β_y p.1 p.2) w
            (hβy_cd.differentiable (by norm_num) (w 0, w 2))
            ((diffAt_coord'' 0 w).prodMk (diffAt_coord'' 2 w))
        rw [dxy_def, hy_eq]
        change pderiv 1 (fun v : Spacetime ↦ β_y (v 0) (v 2) * (v 1 - x₀)) w = β_y (w 0) (w 2)
        rw [pderiv_mul hd_βy' ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)),
          pderiv_two_var (hβy_cd.of_le (by norm_num)) 0 2 1 (by decide) w,
          pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
          pderiv_coord, pderiv_const x₀]
        norm_num
      have hdxy_3 : dxy (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * u1 v) w =
          C_xy (w 0) (w 1) (w 2) * u1 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀) +
          C_y (w 0) (w 1) (w 2) * (w 2 - y₀ + 1) + C (w 0) (w 1) (w 2) := by
        have hc_C' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w :=
          ContDiffAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C p.1 p.2.1 p.2.2) w
            (hC_cd.of_le (by norm_num)).contDiffAt
            ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
              (contDiff_coord'' 2).contDiffAt))
        rw [dxy_mul hc_C' (hu1_cd.of_le (by norm_num)).contDiffAt,
          dxy_three_var (hC_cd.of_le (by norm_num)) w, hdu1_x, hdu1_y, hdxy_u1 w]
        change deriv (fun r ↦ deriv (fun s ↦ C (w 0) r s) (w 2)) (w 1) * u1 w +
          pderiv 1 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w * (w 1 - x₀) +
          pderiv 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w * (w 2 - y₀ + 1) +
          C (w 0) (w 1) (w 2) * 1 = _
        rw [pderiv_three_var (hC_cd.of_le (by norm_num)) 1 w,
          pderiv_three_var (hC_cd.of_le (by norm_num)) 2 w]
        simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero, C_x, C_y, C_xy]
        ring
      rw [dxy_add ((h1.add h2).add h3) h4, dxy_add (h1.add h2) h3, dxy_add h1 h2,
        hdxy_1, hdxy_2, hdxy_3, dxy_three_var (hD_cd.of_le (by norm_num)) w]
    have hq_cd3 : ContDiffAt ℝ 3 (evalJet1 Φ u1) ![t, x₀, y₀] := by
      rw [hq_eq]
      have h1 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀ + 1)) ![t, x₀, y₀] :=
        (hα_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 1).contDiffAt)).mul
          (((contDiff_coord'' 2).contDiffAt.sub contDiffAt_const).add contDiffAt_const)
      have h2 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀)) ![t, x₀, y₀] :=
        (hβ_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 2).contDiffAt)).mul
          ((contDiff_coord'' 1).contDiffAt.sub contDiffAt_const)
      have h3 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * u1 v) ![t, x₀, y₀] :=
        (hC_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (hu1_cd.of_le (by norm_num)).contDiffAt
      have h4 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
        ((hD_cd.of_le (by norm_num)).contDiffAt).comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      exact ((h1.add h2).add h3).add h4
    have hd_αx : DifferentiableAt ℝ (fun v : Spacetime ↦ α_x (v 0) (v 1)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α_x p.1 p.2) ![t, x₀, y₀]
        (hαx_cd.differentiable (by norm_num) (t, x₀))
        ((diffAt_coord'' 0 _).prodMk (diffAt_coord'' 1 _))
    have hd_βy : DifferentiableAt ℝ (fun v : Spacetime ↦ β_y (v 0) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β_y p.1 p.2) ![t, x₀, y₀]
        (hβy_cd.differentiable (by norm_num) (t, y₀))
        ((diffAt_coord'' 0 _).prodMk (diffAt_coord'' 2 _))
    have hd_Cxy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Cx0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_x (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_x p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCx_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Cy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_y (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_y p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_m1 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2) * u1 v)
        ![t, x₀, y₀] := hd_Cxy0.fun_mul (hu1_cd.differentiable (by norm_num) _)
    have hd_m2 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_x (v 0) (v 1) (v 2) * (v 1 - x₀))
        ![t, x₀, y₀] :=
      hd_Cx0.fun_mul ((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀))
    have hd_m3 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_y (v 0) (v 1) (v 2) * (v 2 - y₀ + 1))
        ![t, x₀, y₀] :=
      hd_Cy0.fun_mul (((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀)).fun_add
        (differentiableAt_const 1))
    have hd_C : DifferentiableAt ℝ (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hC_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Dxy : DifferentiableAt ℝ (fun v : Spacetime ↦ D_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ D_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hDxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hdt_dxy : dxy (dt (evalJet1 Φ u1)) ![t, x₀, y₀] = deriv (fun q ↦ C_y q x₀ y₀) t := by
      rw [← dt_dxy_eq_dxy_dt hq_cd3, hdxy_q]
      change pderiv 0 (fun w : Spacetime ↦
        α_x (w 0) (w 1) + β_y (w 0) (w 2) +
          (C_xy (w 0) (w 1) (w 2) * u1 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀) +
            C_y (w 0) (w 1) (w 2) * (w 2 - y₀ + 1) + C (w 0) (w 1) (w 2)) +
          D_xy (w 0) (w 1) (w 2)) ![t, x₀, y₀] = _
      rw [pderiv_add ((hd_αx.fun_add hd_βy).fun_add
            (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C)) hd_Dxy,
        pderiv_add (hd_αx.fun_add hd_βy) (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C),
        pderiv_add hd_αx hd_βy,
        pderiv_add ((hd_m1.fun_add hd_m2).fun_add hd_m3) hd_C,
        pderiv_add (hd_m1.fun_add hd_m2) hd_m3, pderiv_add hd_m1 hd_m2,
        pderiv_two_var (hαx_cd.of_le (by norm_num)) 0 1 0 (by decide) ![t, x₀, y₀],
        pderiv_two_var (hβy_cd.of_le (by norm_num)) 0 2 0 (by decide) ![t, x₀, y₀],
        pderiv_mul hd_Cxy0 (hu1_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cx0 ((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀)),
        pderiv_sub (diffAt_coord'' 1 _) (differentiableAt_const x₀),
        pderiv_mul hd_Cy0 (((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀)).fun_add
          (differentiableAt_const 1)),
        pderiv_add ((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 2 _) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ),
        pderiv_three_var (hCy_cd.of_le (by norm_num)) 0 ![t, x₀, y₀],
        pderiv_three_var (hC_cd.of_le (by norm_num)) 0 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 0 ![t, x₀, y₀]]
      have hu1_0 : u1 ![t, x₀, y₀] = 0 := by simp [u1]
      have hdt_u1_0 : pderiv 0 u1 ![t, x₀, y₀] = 0 := congrFun hdu1_t ![t, x₀, y₀]
      rw [hu1_0, hdt_u1_0]
      have hα_comm : deriv (fun s ↦ deriv (fun r ↦ symAlpha Φ r s) t) x₀ =
          deriv (fun s ↦ deriv (fun r ↦ symAlpha Φ s r) x₀) t :=
        comm_deriv_two_var (hα_cd.of_le (by norm_num)) t x₀
      have hβ_comm : deriv (fun s ↦ deriv (fun r ↦ symBeta Φ r s) t) y₀ =
          deriv (fun s ↦ deriv (fun r ↦ symBeta Φ s r) y₀) t :=
        comm_deriv_two_var (hβ_cd.of_le (by norm_num)) t y₀
      have hA0 := h_eqA t x₀ y₀
      rw [hα_comm, hβ_comm] at hA0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, add_zero, sub_self, mul_zero, zero_add, mul_one,
        hDxyt_zero t x₀ y₀, α_x, β_y]
      dsimp only [C_y, C, α, β] at hA0 ⊢
      linarith
    have hdy_dxy : dy (dxy (evalJet1 Φ u1)) ![t, x₀, y₀] =
        deriv (fun s ↦ β_y t s) y₀ + 2 * C_y t x₀ y₀ + deriv (fun q ↦ C_y q x₀ y₀) t := by
      rw [hdxy_q]
      change pderiv 2 (fun w : Spacetime ↦
        α_x (w 0) (w 1) + β_y (w 0) (w 2) +
          (C_xy (w 0) (w 1) (w 2) * u1 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀) +
            C_y (w 0) (w 1) (w 2) * (w 2 - y₀ + 1) + C (w 0) (w 1) (w 2)) +
          D_xy (w 0) (w 1) (w 2)) ![t, x₀, y₀] = _
      rw [pderiv_add ((hd_αx.fun_add hd_βy).fun_add
            (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C)) hd_Dxy,
        pderiv_add (hd_αx.fun_add hd_βy) (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C),
        pderiv_add hd_αx hd_βy,
        pderiv_add ((hd_m1.fun_add hd_m2).fun_add hd_m3) hd_C,
        pderiv_add (hd_m1.fun_add hd_m2) hd_m3, pderiv_add hd_m1 hd_m2,
        pderiv_two_var (hαx_cd.of_le (by norm_num)) 0 1 2 (by decide) ![t, x₀, y₀],
        pderiv_two_var (hβy_cd.of_le (by norm_num)) 0 2 2 (by decide) ![t, x₀, y₀],
        pderiv_mul hd_Cxy0 (hu1_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cx0 ((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀)),
        pderiv_sub (diffAt_coord'' 1 _) (differentiableAt_const x₀),
        pderiv_mul hd_Cy0 (((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀)).fun_add
          (differentiableAt_const 1)),
        pderiv_add ((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 2 _) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ),
        pderiv_three_var (hCy_cd.of_le (by norm_num)) 2 ![t, x₀, y₀],
        pderiv_three_var (hC_cd.of_le (by norm_num)) 2 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 2 ![t, x₀, y₀]]
      have hu1_0 : u1 ![t, x₀, y₀] = 0 := by simp [u1]
      have hdy_u1_0 : pderiv 2 u1 ![t, x₀, y₀] = 0 := by
        change dy u1 ![t, x₀, y₀] = 0
        rw [congrFun hdu1_y ![t, x₀, y₀]]; simp
      rw [hu1_0, hdy_u1_0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_add, add_zero, sub_self, mul_zero, mul_one]
      rw [hD_xyy t x₀ y₀]
      dsimp only [D_xy, D, C_y]
      rw [hC_yy t x₀ y₀]
      ring
    rw [linMainOp_def, hdt_dxy, jacobi_def, jacobi_def,
      show dxy u1 = fun _ ↦ 1 from funext hdxy_u1] at hlin
    change _ - (dx (evalJet1 Φ u1) ![t, x₀, y₀] *
        pderiv 2 (fun _ : Spacetime ↦ (1 : ℝ)) ![t, x₀, y₀] -
      dy (evalJet1 Φ u1) ![t, x₀, y₀] *
        pderiv 1 (fun _ : Spacetime ↦ (1 : ℝ)) ![t, x₀, y₀]) - _ = 0 at hlin
    rw [pderiv_const (1 : ℝ), pderiv_const (1 : ℝ), hdu1_x, hdu1_y, hdy_dxy] at hlin
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_self, zero_mul, sub_zero] at hlin
    linarith
  -- Test 4: `u(w) = (w 1 - x₀ + 1) * (w 2 - y₀)` (`dxy u = 1`) at `![t, x₀, y₀]`
  have hα_cx : ∀ t x₀ y₀, deriv (fun s ↦ α_x t s) x₀ + 2 * C_x t x₀ y₀ = 0 := by
    intro t x₀ y₀
    let u2 : Spacetime → ℝ := fun w ↦ (w 1 - x₀ + 1) * (w 2 - y₀)
    have hu2_cd : ContDiff ℝ 4 u2 :=
      (((contDiff_coord'' 1).sub contDiff_const).add contDiff_const).mul
        ((contDiff_coord'' 2).sub contDiff_const)
    have hdu2_t : dt u2 = fun _ ↦ 0 := by
      ext w
      change pderiv 0 (fun w : Spacetime ↦ (w 1 - x₀ + 1) * (w 2 - y₀)) w = _
      rw [pderiv_mul (((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)).fun_add
            (differentiableAt_const 1))
          ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)),
        pderiv_add ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ)]
      norm_num
    have hdu2_x : dx u2 = fun w ↦ w 2 - y₀ := by
      ext w
      change pderiv 1 (fun w : Spacetime ↦ (w 1 - x₀ + 1) * (w 2 - y₀)) w = _
      rw [pderiv_mul (((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)).fun_add
            (differentiableAt_const 1))
          ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)),
        pderiv_add ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ)]
      norm_num
    have hdu2_y : dy u2 = fun w ↦ w 1 - x₀ + 1 := by
      ext w
      change pderiv 2 (fun w : Spacetime ↦ (w 1 - x₀ + 1) * (w 2 - y₀)) w = _
      rw [pderiv_mul (((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)).fun_add
            (differentiableAt_const 1))
          ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)),
        pderiv_add ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ)]
      norm_num
    have hdxy_u2 : ∀ w, dxy u2 w = 1 := fun w ↦ by
      rw [dxy_def, hdu2_y]
      change pderiv 1 (fun w : Spacetime ↦ w 1 - x₀ + 1) w = _
      rw [pderiv_add ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
        pderiv_coord, pderiv_const x₀, pderiv_const (1 : ℝ)]
      norm_num
    have hlin := (isContactSymmetry_iff Φ).mp hSym Set.univ u2
      (isMainEqSolutionOn_const_dxy 1 hu2_cd hdxy_u2) ![t, x₀, y₀] (mem_univ _)
    have hq_eq : evalJet1 Φ u2 = fun w : Spacetime ↦
        α (w 0) (w 1) * (w 2 - y₀) + β (w 0) (w 2) * (w 1 - x₀ + 1) +
        C (w 0) (w 1) (w 2) * u2 w + D (w 0) (w 1) (w 2) := by
      ext w; rw [evalJet1_def, contactSymmetry_fiber_affine hΦ hSym, jet1Lift_def]
      have h0 := hϕ_lin (w 0) (w 1) (w 2) (u2 w)
      dsimp only [α, β, C, D] at h0 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hdu2_t, hdu2_x, hdu2_y, mul_zero, zero_add]
      linarith
    have hdxy_q : dxy (evalJet1 Φ u2) = fun w : Spacetime ↦
        α_x (w 0) (w 1) + β_y (w 0) (w 2) +
        (C_xy (w 0) (w 1) (w 2) * u2 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀ + 1) +
          C_y (w 0) (w 1) (w 2) * (w 2 - y₀) + C (w 0) (w 1) (w 2)) +
        D_xy (w 0) (w 1) (w 2) := by
      ext w; rw [hq_eq]
      have h1 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀)) w :=
        ((hα_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 1).contDiffAt)).mul
          ((contDiff_coord'' 2).contDiffAt.sub contDiffAt_const)
      have h2 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀ + 1)) w :=
        ((hβ_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 2).contDiffAt)).mul
          (((contDiff_coord'' 1).contDiffAt.sub contDiffAt_const).add contDiffAt_const)
      have h3 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * u2 v) w :=
        ((hC_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (hu2_cd.of_le (by norm_num)).contDiffAt
      have h4 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) w :=
        (hD_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      have hdxy_1 : dxy (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀)) w = α_x (w 0) (w 1) := by
        have hy_eq : dy (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀)) =
            fun v : Spacetime ↦ α (v 0) (v 1) := by
          ext v
          have hd_αv : DifferentiableAt ℝ (fun v : Spacetime ↦ α (v 0) (v 1)) v :=
            DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α p.1 p.2) v
              (hα_cd.differentiable (by norm_num) (v 0, v 1))
              ((diffAt_coord'' 0 v).prodMk (diffAt_coord'' 1 v))
          change pderiv 2 (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀)) v = _
          rw [pderiv_mul hd_αv
              ((diffAt_coord'' 2 v).fun_sub (differentiableAt_const y₀)),
            pderiv_two_var (hα_cd.of_le (by norm_num)) 0 1 2 (by decide) v,
            pderiv_sub (diffAt_coord'' 2 v) (differentiableAt_const y₀),
            pderiv_coord, pderiv_const y₀]
          norm_num
        rw [dxy_def, hy_eq]
        change pderiv 1 (fun v : Spacetime ↦ α (v 0) (v 1)) w = _
        rw [pderiv_two_var (hα_cd.of_le (by norm_num)) 0 1 1 (by decide) w]
        simp [α_x]
      have hdxy_2 :
          dxy (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀ + 1)) w = β_y (w 0) (w 2) := by
        have hy_eq : dy (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀ + 1)) =
            fun v : Spacetime ↦ β_y (v 0) (v 2) * (v 1 - x₀ + 1) := by
          ext v
          have hd_βv : DifferentiableAt ℝ (fun v : Spacetime ↦ β (v 0) (v 2)) v :=
            DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β p.1 p.2) v
              (hβ_cd.differentiable (by norm_num) (v 0, v 2))
              ((diffAt_coord'' 0 v).prodMk (diffAt_coord'' 2 v))
          change pderiv 2 (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀ + 1)) v = _
          rw [pderiv_mul hd_βv
              (((diffAt_coord'' 1 v).fun_sub (differentiableAt_const x₀)).fun_add
                (differentiableAt_const 1)),
            pderiv_two_var (hβ_cd.of_le (by norm_num)) 0 2 2 (by decide) v,
            pderiv_add ((diffAt_coord'' 1 v).fun_sub (differentiableAt_const x₀))
              (differentiableAt_const 1),
            pderiv_sub (diffAt_coord'' 1 v) (differentiableAt_const x₀),
            pderiv_coord, pderiv_const x₀, pderiv_const (1 : ℝ)]
          simp [β_y]
        have hd_βy' : DifferentiableAt ℝ (fun v : Spacetime ↦ β_y (v 0) (v 2)) w :=
          DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β_y p.1 p.2) w
            (hβy_cd.differentiable (by norm_num) (w 0, w 2))
            ((diffAt_coord'' 0 w).prodMk (diffAt_coord'' 2 w))
        rw [dxy_def, hy_eq]
        change pderiv 1 (fun v : Spacetime ↦ β_y (v 0) (v 2) * (v 1 - x₀ + 1)) w = _
        rw [pderiv_mul hd_βy'
              (((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)).fun_add
                (differentiableAt_const 1)),
          pderiv_two_var (hβy_cd.of_le (by norm_num)) 0 2 1 (by decide) w,
          pderiv_add ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀))
            (differentiableAt_const 1),
          pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀),
          pderiv_coord, pderiv_const x₀, pderiv_const (1 : ℝ)]
        norm_num
      have hdxy_3 : dxy (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * u2 v) w =
          C_xy (w 0) (w 1) (w 2) * u2 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀ + 1) +
          C_y (w 0) (w 1) (w 2) * (w 2 - y₀) + C (w 0) (w 1) (w 2) := by
        have hc_C' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w :=
          ContDiffAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C p.1 p.2.1 p.2.2) w
            (hC_cd.of_le (by norm_num)).contDiffAt
            ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
              (contDiff_coord'' 2).contDiffAt))
        rw [dxy_mul hc_C' (hu2_cd.of_le (by norm_num)).contDiffAt,
          dxy_three_var (hC_cd.of_le (by norm_num)) w, hdu2_x, hdu2_y, hdxy_u2 w]
        change deriv (fun r ↦ deriv (fun s ↦ C (w 0) r s) (w 2)) (w 1) * u2 w +
          pderiv 1 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w * (w 1 - x₀ + 1) +
          pderiv 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w * (w 2 - y₀) +
          C (w 0) (w 1) (w 2) * 1 = _
        rw [pderiv_three_var (hC_cd.of_le (by norm_num)) 1 w,
          pderiv_three_var (hC_cd.of_le (by norm_num)) 2 w]
        simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero, C_x, C_y, C_xy]
        ring
      rw [dxy_add ((h1.add h2).add h3) h4, dxy_add (h1.add h2) h3, dxy_add h1 h2,
        hdxy_1, hdxy_2, hdxy_3, dxy_three_var (hD_cd.of_le (by norm_num)) w]
    have hq_cd3 : ContDiffAt ℝ 3 (evalJet1 Φ u2) ![t, x₀, y₀] := by
      rw [hq_eq]
      have h1 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ α (v 0) (v 1) * (v 2 - y₀)) ![t, x₀, y₀] :=
        (hα_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 1).contDiffAt)).mul
          ((contDiff_coord'' 2).contDiffAt.sub contDiffAt_const)
      have h2 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ β (v 0) (v 2) * (v 1 - x₀ + 1)) ![t, x₀, y₀] :=
        (hβ_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 2).contDiffAt)).mul
          (((contDiff_coord'' 1).contDiffAt.sub contDiffAt_const).add contDiffAt_const)
      have h3 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * u2 v) ![t, x₀, y₀] :=
        (hC_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (hu2_cd.of_le (by norm_num)).contDiffAt
      have h4 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
        ((hD_cd.of_le (by norm_num)).contDiffAt).comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      exact ((h1.add h2).add h3).add h4
    have hd_αx : DifferentiableAt ℝ (fun v : Spacetime ↦ α_x (v 0) (v 1)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α_x p.1 p.2) ![t, x₀, y₀]
        (hαx_cd.differentiable (by norm_num) (t, x₀))
        ((diffAt_coord'' 0 _).prodMk (diffAt_coord'' 1 _))
    have hd_βy : DifferentiableAt ℝ (fun v : Spacetime ↦ β_y (v 0) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β_y p.1 p.2) ![t, x₀, y₀]
        (hβy_cd.differentiable (by norm_num) (t, y₀))
        ((diffAt_coord'' 0 _).prodMk (diffAt_coord'' 2 _))
    have hd_Cxy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Cx0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_x (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_x p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCx_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Cy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_y (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_y p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_m1 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2) * u2 v)
        ![t, x₀, y₀] := hd_Cxy0.fun_mul (hu2_cd.differentiable (by norm_num) _)
    have hd_m2 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_x (v 0) (v 1) (v 2) * (v 1 - x₀ + 1))
        ![t, x₀, y₀] :=
      hd_Cx0.fun_mul (((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀)).fun_add
        (differentiableAt_const 1))
    have hd_m3 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_y (v 0) (v 1) (v 2) * (v 2 - y₀))
        ![t, x₀, y₀] :=
      hd_Cy0.fun_mul ((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀))
    have hd_C : DifferentiableAt ℝ (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hC_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Dxy : DifferentiableAt ℝ (fun v : Spacetime ↦ D_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ D_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hDxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hdt_dxy : dxy (dt (evalJet1 Φ u2)) ![t, x₀, y₀] = deriv (fun q ↦ C_x q x₀ y₀) t := by
      rw [← dt_dxy_eq_dxy_dt hq_cd3, hdxy_q]
      change pderiv 0 (fun w : Spacetime ↦
        α_x (w 0) (w 1) + β_y (w 0) (w 2) +
          (C_xy (w 0) (w 1) (w 2) * u2 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀ + 1) +
            C_y (w 0) (w 1) (w 2) * (w 2 - y₀) + C (w 0) (w 1) (w 2)) +
          D_xy (w 0) (w 1) (w 2)) ![t, x₀, y₀] = _
      rw [pderiv_add ((hd_αx.fun_add hd_βy).fun_add
            (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C)) hd_Dxy,
        pderiv_add (hd_αx.fun_add hd_βy) (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C),
        pderiv_add hd_αx hd_βy,
        pderiv_add ((hd_m1.fun_add hd_m2).fun_add hd_m3) hd_C,
        pderiv_add (hd_m1.fun_add hd_m2) hd_m3, pderiv_add hd_m1 hd_m2,
        pderiv_two_var (hαx_cd.of_le (by norm_num)) 0 1 0 (by decide) ![t, x₀, y₀],
        pderiv_two_var (hβy_cd.of_le (by norm_num)) 0 2 0 (by decide) ![t, x₀, y₀],
        pderiv_mul hd_Cxy0 (hu2_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cx0 (((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀)).fun_add
          (differentiableAt_const 1)),
        pderiv_add ((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 1 _) (differentiableAt_const x₀),
        pderiv_mul hd_Cy0 ((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀)),
        pderiv_sub (diffAt_coord'' 2 _) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ),
        pderiv_three_var (hCx_cd.of_le (by norm_num)) 0 ![t, x₀, y₀],
        pderiv_three_var (hC_cd.of_le (by norm_num)) 0 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 0 ![t, x₀, y₀]]
      have hu2_0 : u2 ![t, x₀, y₀] = 0 := by simp [u2]
      have hdt_u2_0 : pderiv 0 u2 ![t, x₀, y₀] = 0 := congrFun hdu2_t ![t, x₀, y₀]
      rw [hu2_0, hdt_u2_0]
      have hα_comm : deriv (fun s ↦ deriv (fun r ↦ symAlpha Φ r s) t) x₀ =
          deriv (fun s ↦ deriv (fun r ↦ symAlpha Φ s r) x₀) t :=
        comm_deriv_two_var (hα_cd.of_le (by norm_num)) t x₀
      have hβ_comm : deriv (fun s ↦ deriv (fun r ↦ symBeta Φ r s) t) y₀ =
          deriv (fun s ↦ deriv (fun r ↦ symBeta Φ s r) y₀) t :=
        comm_deriv_two_var (hβ_cd.of_le (by norm_num)) t y₀
      have hA0 := h_eqA t x₀ y₀
      rw [hα_comm, hβ_comm] at hA0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, add_zero, sub_self, mul_zero, zero_add, mul_one,
        hDxyt_zero t x₀ y₀, α_x, β_y]
      dsimp only [C_x, C, α, β] at hA0 ⊢
      linarith
    have hdx_dxy : dx (dxy (evalJet1 Φ u2)) ![t, x₀, y₀] =
        deriv (fun s ↦ α_x t s) x₀ + 2 * C_x t x₀ y₀ - deriv (fun q ↦ C_x q x₀ y₀) t := by
      rw [hdxy_q]
      change pderiv 1 (fun w : Spacetime ↦
        α_x (w 0) (w 1) + β_y (w 0) (w 2) +
          (C_xy (w 0) (w 1) (w 2) * u2 w + C_x (w 0) (w 1) (w 2) * (w 1 - x₀ + 1) +
            C_y (w 0) (w 1) (w 2) * (w 2 - y₀) + C (w 0) (w 1) (w 2)) +
          D_xy (w 0) (w 1) (w 2)) ![t, x₀, y₀] = _
      rw [pderiv_add ((hd_αx.fun_add hd_βy).fun_add
            (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C)) hd_Dxy,
        pderiv_add (hd_αx.fun_add hd_βy) (((hd_m1.fun_add hd_m2).fun_add hd_m3).fun_add hd_C),
        pderiv_add hd_αx hd_βy,
        pderiv_add ((hd_m1.fun_add hd_m2).fun_add hd_m3) hd_C,
        pderiv_add (hd_m1.fun_add hd_m2) hd_m3, pderiv_add hd_m1 hd_m2,
        pderiv_two_var (hαx_cd.of_le (by norm_num)) 0 1 1 (by decide) ![t, x₀, y₀],
        pderiv_two_var (hβy_cd.of_le (by norm_num)) 0 2 1 (by decide) ![t, x₀, y₀],
        pderiv_mul hd_Cxy0 (hu2_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cx0 (((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀)).fun_add
          (differentiableAt_const 1)),
        pderiv_add ((diffAt_coord'' 1 _).fun_sub (differentiableAt_const x₀))
          (differentiableAt_const 1),
        pderiv_sub (diffAt_coord'' 1 _) (differentiableAt_const x₀),
        pderiv_mul hd_Cy0 ((diffAt_coord'' 2 _).fun_sub (differentiableAt_const y₀)),
        pderiv_sub (diffAt_coord'' 2 _) (differentiableAt_const y₀),
        pderiv_coord, pderiv_coord, pderiv_const x₀, pderiv_const y₀, pderiv_const (1 : ℝ),
        pderiv_three_var (hCx_cd.of_le (by norm_num)) 1 ![t, x₀, y₀],
        pderiv_three_var (hC_cd.of_le (by norm_num)) 1 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 1 ![t, x₀, y₀]]
      have hu2_0 : u2 ![t, x₀, y₀] = 0 := by simp [u2]
      have hdx_u2_0 : pderiv 1 u2 ![t, x₀, y₀] = 0 := by
        change dx u2 ![t, x₀, y₀] = 0
        rw [congrFun hdu2_x ![t, x₀, y₀]]; simp
      rw [hu2_0, hdx_u2_0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_add, add_zero, sub_self, mul_zero, mul_one]
      rw [hD_xyx t x₀ y₀]
      dsimp only [D_xy, D, C_x]
      rw [hC_xx t x₀ y₀]
      ring
    rw [linMainOp_def, hdt_dxy, jacobi_def, jacobi_def,
      show dxy u2 = fun _ ↦ 1 from funext hdxy_u2] at hlin
    change _ - (dx (evalJet1 Φ u2) ![t, x₀, y₀] *
        pderiv 2 (fun _ : Spacetime ↦ (1 : ℝ)) ![t, x₀, y₀] -
      dy (evalJet1 Φ u2) ![t, x₀, y₀] *
        pderiv 1 (fun _ : Spacetime ↦ (1 : ℝ)) ![t, x₀, y₀]) - _ = 0 at hlin
    rw [pderiv_const (1 : ℝ), pderiv_const (1 : ℝ), hdu2_x, hdu2_y, hdx_dxy] at hlin
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self] at hlin
    linarith
  -- Integrate `C`, `α`, `β`, and `D_xy`
  let c₀ (t : ℝ) := C t 0 0
  let cx (t : ℝ) := C_x t 0 0
  let cy (t : ℝ) := C_y t 0 0
  let c₄ (t : ℝ) := D_xy t 0 0
  have hc₀_cd : ContDiff ℝ 3 c₀ :=
    hC_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hcx_cd : ContDiff ℝ 2 cx :=
    hCx_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hcy_cd : ContDiff ℝ 2 cy :=
    hCy_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hc₄_cd : ContDiff ℝ 2 c₄ :=
    hDxy_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hCy_const : ∀ t x y, C_y t x y = cy t := fun t x y ↦ by
    have h1 := hβ_cy t x y
    have h2 := hβ_cy t 0 y
    have hCy_s : C_y t 0 y = C_y t 0 0 := by
      have hdf : Differentiable ℝ (fun r ↦ C_y t 0 r) :=
        (hCy_cd.differentiable (by norm_num)).comp
          ((differentiable_const t).prodMk ((differentiable_const 0).prodMk differentiable_id))
      exact real_eq_const_of_deriv_zero hdf (fun r ↦ hC_yy t 0 r) y
    dsimp only [cy]; linarith
  have hCx_const : ∀ t x y, C_x t x y = cx t := fun t x y ↦ by
    have h1 := hα_cx t x y
    have h2 := hα_cx t x 0
    have hCx_s : C_x t x 0 = C_x t 0 0 := by
      have hdf : Differentiable ℝ (fun r ↦ C_x t r 0) :=
        (hCx_cd.differentiable (by norm_num)).comp
          ((differentiable_const t).prodMk (differentiable_id.prodMk (differentiable_const 0)))
      exact real_eq_const_of_deriv_zero hdf (fun r ↦ hC_xx t r 0) x
    dsimp only [cx]; linarith
  have hC_eq : ∀ t x y, C t x y = c₀ t + cx t * x + cy t * y := fun t x y ↦ by
    have hx_diff : Differentiable ℝ (fun r ↦ C t r y) :=
      (hC_cd.differentiable (by norm_num)).comp
        ((differentiable_const t).prodMk (differentiable_id.prodMk (differentiable_const y)))
    have hy_diff : Differentiable ℝ (fun s ↦ C t 0 s) :=
      (hC_cd.differentiable (by norm_num)).comp
        ((differentiable_const t).prodMk ((differentiable_const 0).prodMk differentiable_id))
    have h1 := real_eq_affine_of_deriv_const hx_diff (fun r ↦ hCx_const t r y) x
    have h2 := real_eq_affine_of_deriv_const hy_diff (fun s ↦ hCy_const t 0 s) y
    dsimp only [c₀]; linarith
  have hα_eq : ∀ t x, α t x = α t 0 + α_x t 0 * x - cx t * x ^ 2 := fun t x ↦ by
    have h := real_eq_quadratic_of_deriv2_const (f := fun s ↦ α t s)
      ((hα_cd.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)) (fun s ↦ by
      have h1 := hα_cx t s 0; rw [hCx_const t s 0] at h1; exact eq_neg_of_add_eq_zero_left h1) x
    dsimp only [α_x]; linarith
  have hβ_eq : ∀ t y, β t y = β t 0 + β_y t 0 * y - cy t * y ^ 2 := fun t y ↦ by
    have h := real_eq_quadratic_of_deriv2_const (f := fun s ↦ β t s)
      ((hβ_cd.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)) (fun s ↦ by
      have h1 := hβ_cy t 0 s; rw [hCy_const t 0 s] at h1; exact eq_neg_of_add_eq_zero_left h1) y
    dsimp only [β_y]; linarith
  have hDxy_eq : ∀ t x y, D_xy t x y = c₄ t - deriv cx t * x + deriv cy t * y := fun t x y ↦ by
    have hCx_t : ∀ r, deriv (fun q ↦ C_x q r y) t = deriv cx t := fun r ↦ by
      rw [show (fun q ↦ C_x q r y) = cx from funext fun q ↦ hCx_const q r y]
    have hCy_t : ∀ s, deriv (fun q ↦ C_y q 0 s) t = deriv cy t := fun s ↦ by
      rw [show (fun q ↦ C_y q 0 s) = cy from funext fun q ↦ hCy_const q 0 s]
    have hx_diff : Differentiable ℝ (fun r ↦ D_xy t r y) :=
      (hDxy_cd.differentiable (by norm_num)).comp
        ((differentiable_const t).prodMk (differentiable_id.prodMk (differentiable_const y)))
    have hy_diff : Differentiable ℝ (fun s ↦ D_xy t 0 s) :=
      (hDxy_cd.differentiable (by norm_num)).comp
        ((differentiable_const t).prodMk ((differentiable_const 0).prodMk differentiable_id))
    have h1 := real_eq_affine_of_deriv_const hx_diff (fun r ↦ by rw [hD_xyx t r y, hCx_t r]) x
    have h2 := real_eq_affine_of_deriv_const hy_diff (fun s ↦ by rw [hD_xyy t 0 s, hCy_t s]) y
    dsimp only [c₄]; linarith
  have hc_t : (∀ t, deriv c₄ t = 0) ∧ (∀ t, deriv (deriv cx) t = 0) ∧
      (∀ t, deriv (deriv cy) t = 0) := by
    have hc4_d : ∀ t, deriv c₄ t = 0 := fun t ↦ hDxyt_zero t 0 0
    have hdc4 : ∀ t, DifferentiableAt ℝ c₄ t := fun t ↦ hc₄_cd.differentiable (by norm_num) t
    have hdiff_d {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) : DifferentiableAt ℝ (deriv f) t :=
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero t
    have hcx_d2 : ∀ t, deriv (deriv cx) t = 0 := fun t ↦ by
      have h10 := hDxyt_zero t 1 0
      rw [show (fun q ↦ D_xy q 1 0) = fun q ↦ c₄ q - deriv cx q from
        funext fun q ↦ by rw [hDxy_eq q 1 0]; ring] at h10
      rw [show deriv (fun q ↦ c₄ q - deriv cx q) t = deriv c₄ t - deriv (deriv cx) t from
        ((hdc4 t).hasDerivAt.sub (hdiff_d hcx_cd t).hasDerivAt).deriv, hc4_d t] at h10; linarith
    have hcy_d2 : ∀ t, deriv (deriv cy) t = 0 := fun t ↦ by
      have h01 := hDxyt_zero t 0 1
      rw [show (fun q ↦ D_xy q 0 1) = fun q ↦ c₄ q + deriv cy q from
        funext fun q ↦ by rw [hDxy_eq q 0 1]; ring] at h01
      rw [show deriv (fun q ↦ c₄ q + deriv cy q) t = deriv c₄ t + deriv (deriv cy) t from
        ((hdc4 t).hasDerivAt.add (hdiff_d hcy_cd t).hasDerivAt).deriv, hc4_d t] at h01; linarith
    exact ⟨hc4_d, hcx_d2, hcy_d2⟩
  exact ⟨c₀, cx, cy, c₄, hc₀_cd, hcx_cd, hcy_cd, hc₄_cd,
    hC_eq, hα_eq, hβ_eq, hDxy_eq, hc_t.1, hc_t.2.1, hc_t.2.2⟩

end EulerVorticity
end Papers.arxiv_2507_22578
end
