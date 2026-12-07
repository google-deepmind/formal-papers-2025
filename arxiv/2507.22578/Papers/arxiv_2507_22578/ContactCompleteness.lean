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

public import Papers.arxiv_2507_22578.ContactClassification
public import Papers.arxiv_2507_22578.ContactPolynomialReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constructive Completeness of Infinitesimal Contact Symmetries (Proposition 3)

Evaluating `\ell_F(\Phi[u]) = 0` on the family of global smooth exponential traveling-wave
solutions `u_{p,s}(t, x, y) = \exp(p x + y - s p t) + s y` of `\mathcal{D}(u_t) = J(u,
\mathcal{D}u)`, this module completes the polynomial normal form from
`symBase_bilinear_spatial_tests` to prove Proposition 3 of Oleg I. Morozov, *Nonlocal conservation
laws for the two-dimensional Euler equation in vorticity form* (`arXiv:2507.22578v1`,
lines 288–314):

* `contactSymmetry_normal_form`: every `C^4` infinitesimal contact symmetry `\Phi : Jet1 → ℝ`
  decomposes into `symPhi1`..`symPhi5` (with repaired fourth generator `\varphi_4 = -t x u_x +
  t y u_y + x y`) and `symPhi6 A₁`, `symPhi7 A₂`, `symPhi8 A₃`.
* `contactSymmetry_classification_c4`, `contactSymmetry_classification_c5`,
  `isContactSymmetry_iff_generators_c5`, `contactSymmetry_classification_smooth`, and
  `isContactSymmetry_iff_generators`: full constructive completeness and iff characterizations
  in the `C^4`, `C^5`, and `C^\infty` categories.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.contactSymmetry_normal_form`
* `Papers.arxiv_2507_22578.EulerVorticity.contactSymmetry_classification_c4`
* `Papers.arxiv_2507_22578.EulerVorticity.contactSymmetry_classification_c5`
* `Papers.arxiv_2507_22578.EulerVorticity.isContactSymmetry_iff_generators_c5`
* `Papers.arxiv_2507_22578.EulerVorticity.contactSymmetry_classification_smooth`
* `Papers.arxiv_2507_22578.EulerVorticity.isContactSymmetry_iff_generators`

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

/-! ### 1. Exponential Traveling-Wave Solutions -/

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl
private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl
private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private def expWave (p s : ℝ) (w : Spacetime) : ℝ :=
  Real.exp (p * w 1 + w 2 - s * p * w 0)

private def expTestSol (p s : ℝ) (w : Spacetime) : ℝ :=
  expWave p s w + s * w 2

private lemma contDiff_expWave (p s : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (expWave p s) :=
  Real.contDiff_exp.comp (((contDiff_const.mul (contDiff_coord'' 1)).add
    (contDiff_coord'' 2)).sub (contDiff_const.mul (contDiff_coord'' 0)))

private lemma contDiff_expTestSol (p s : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (expTestSol p s) :=
  (contDiff_expWave p s).add (contDiff_const.mul (contDiff_coord'' 2))

private lemma pderiv_expWave (p s : ℝ) :
    dt (expWave p s) = (fun w ↦ -s * p * expWave p s w) ∧
    dx (expWave p s) = (fun w ↦ p * expWave p s w) ∧
    dy (expWave p s) = expWave p s := by
  have hp_all : ∀ (w : Spacetime) (i : Fin 3),
      pderiv i (expWave p s) w =
        expWave p s w *
          (p * (if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0) -
            s * p * (if (0 : Fin 3) = i then 1 else 0)) := fun w i ↦ by
    let arg : Spacetime → ℝ := fun v ↦ p * v 1 + v 2 - s * p * v 0
    have hd_arg : DifferentiableAt ℝ arg w :=
      (((differentiableAt_const p).fun_mul (diffAt_coord'' 1 w)).fun_add
        (diffAt_coord'' 2 w)).fun_sub
        ((differentiableAt_const (s * p)).fun_mul (diffAt_coord'' 0 w))
    have hp_arg : pderiv i arg w =
        p * (if (1 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0) -
          s * p * (if (0 : Fin 3) = i then 1 else 0) := by
      rw [pderiv_sub (((differentiableAt_const p).fun_mul (diffAt_coord'' 1 w)).fun_add
            (diffAt_coord'' 2 w))
          ((differentiableAt_const (s * p)).fun_mul (diffAt_coord'' 0 w)),
        pderiv_add ((differentiableAt_const p).fun_mul (diffAt_coord'' 1 w)) (diffAt_coord'' 2 w),
        pderiv_const_mul p (diffAt_coord'' 1 w),
        pderiv_const_mul (s * p) (diffAt_coord'' 0 w),
        pderiv_coord, pderiv_coord, pderiv_coord]
    have hcomp : HasFDerivAt (Real.exp ∘ arg) (Real.exp (arg w) • fderiv ℝ arg w) w :=
      (Real.hasDerivAt_exp (arg w)).comp_hasFDerivAt w hd_arg.hasFDerivAt
    change fderiv ℝ (Real.exp ∘ arg) w (basisVec i) = _
    rw [hcomp.fderiv, smul_apply, smul_eq_mul,
      show fderiv ℝ arg w (basisVec i) = pderiv i arg w from rfl, hp_arg]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · ext w; change pderiv 0 (expWave p s) w = _; rw [hp_all]; norm_num; ring
  · ext w; change pderiv 1 (expWave p s) w = _; rw [hp_all]; norm_num; ring
  · ext w; change pderiv 2 (expWave p s) w = _; rw [hp_all]; norm_num

private lemma pderiv_expTestSol (p s : ℝ) :
    dt (expTestSol p s) = (fun w ↦ -s * p * expWave p s w) ∧
    dx (expTestSol p s) = (fun w ↦ p * expWave p s w) ∧
    dy (expTestSol p s) = (fun w ↦ expWave p s w + s) := by
  have hdE : Differentiable ℝ (expWave p s) :=
    (contDiff_expWave p s (n := 2)).differentiable (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · ext w; change pderiv 0 (fun v ↦ expWave p s v + s * v 2) w = _
    rw [pderiv_add (hdE w) ((differentiableAt_const s).fun_mul (diffAt_coord'' 2 w)),
      pderiv_const_mul s (diffAt_coord'' 2 w), pderiv_coord]
    have h0 := congrFun (pderiv_expWave p s).1 w
    rw [dt_eq_pderiv] at h0; rw [h0]; norm_num
  · ext w; change pderiv 1 (fun v ↦ expWave p s v + s * v 2) w = _
    rw [pderiv_add (hdE w) ((differentiableAt_const s).fun_mul (diffAt_coord'' 2 w)),
      pderiv_const_mul s (diffAt_coord'' 2 w), pderiv_coord]
    have h1 := congrFun (pderiv_expWave p s).2.1 w
    rw [dx_eq_pderiv] at h1; rw [h1]; norm_num
  · ext w; change pderiv 2 (fun v ↦ expWave p s v + s * v 2) w = _
    rw [pderiv_add (hdE w) ((differentiableAt_const s).fun_mul (diffAt_coord'' 2 w)),
      pderiv_const_mul s (diffAt_coord'' 2 w), pderiv_coord]
    have h2 := congrFun (pderiv_expWave p s).2.2 w
    rw [dy_eq_pderiv] at h2; rw [h2]; norm_num

private lemma dxy_expTestSol (p s : ℝ) :
    dxy (expTestSol p s) = (fun w ↦ p * expWave p s w) := by
  ext w; rw [dxy_def, (pderiv_expTestSol p s).2.2]
  have hdE := (contDiff_expWave p s (n := 2)).differentiable (by norm_num) w
  change pderiv 1 (fun v ↦ expWave p s v + s) w = _
  rw [pderiv_add hdE (differentiableAt_const s), pderiv_const s, add_zero]
  exact congrFun (pderiv_expWave p s).2.1 w

private lemma isMainEqSolutionOn_expTestSol (p s : ℝ) :
    IsMainEqSolutionOn Set.univ (expTestSol p s) := by
  refine isMainEqSolutionOn_iff.mpr
    ⟨isOpen_univ, (contDiff_expTestSol p s).contDiffOn, fun w _ ↦ ?_⟩
  have hdx_eq : (fun v ↦ p * expWave p s v) = dx (expTestSol p s) :=
    (pderiv_expTestSol p s).2.1.symm
  have hdxy_dt : dxy (dt (expTestSol p s)) w = -s * p ^ 2 * expWave p s w := by
    rw [← dt_dxy_eq_dxy_dt ((contDiff_expTestSol p s (n := 4)).contDiffAt.of_le (by norm_num)),
      dxy_expTestSol]
    change pderiv 0 (fun v ↦ p * expWave p s v) w = _
    have hdE := (contDiff_expWave p s (n := 2)).differentiable (by norm_num) w
    have hE0 := congrFun (pderiv_expWave p s).1 w
    rw [dt_eq_pderiv] at hE0
    rw [pderiv_const_mul p hdE, hE0]
    ring
  have hx_dxy : dx (dxy (expTestSol p s)) w = p ^ 2 * expWave p s w := by
    rw [dxy_expTestSol]
    have hdE := (contDiff_expWave p s (n := 2)).differentiable (by norm_num) w
    change pderiv 1 (fun v ↦ p * expWave p s v) w = _
    have hE1 := congrFun (pderiv_expWave p s).2.1 w
    rw [dx_eq_pderiv] at hE1
    rw [pderiv_const_mul p hdE, hE1]
    ring
  have hy_dxy : dy (dxy (expTestSol p s)) w = p * expWave p s w := by
    rw [dxy_expTestSol]
    have hdE := (contDiff_expWave p s (n := 2)).differentiable (by norm_num) w
    change pderiv 2 (fun v ↦ p * expWave p s v) w = _
    have hE2 := congrFun (pderiv_expWave p s).2.2 w
    rw [dy_eq_pderiv] at hE2
    rw [pderiv_const_mul p hdE, hE2]
  rw [mainEqOp_def, hdxy_dt, jacobi_def,
    congrFun (pderiv_expTestSol p s).2.1 w, congrFun (pderiv_expTestSol p s).2.2 w,
    hx_dxy, hy_dxy]
  ring

/-! ### 2. Elimination of Quadratic `x^2`/`y^2` Terms via `u_{p,s}` at `(t, 0, 0)` -/

private lemma expTest_origin_elim_cx_cy {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) :
    ∃ (c₀ c₄ : ℝ → ℝ),
      ContDiff ℝ 3 c₀ ∧ ContDiff ℝ 2 c₄ ∧
      (∀ t x y, deriv (fun s ↦ symBase Φ t x y s) 0 = c₀ t) ∧
      (∀ t x, symAlpha Φ t x = symAlpha Φ t 0 + deriv (fun s ↦ symAlpha Φ t s) 0 * x) ∧
      (∀ t y, symBeta Φ t y = symBeta Φ t 0 + deriv (fun s ↦ symBeta Φ t s) 0 * y) ∧
      (∀ t x y, deriv (fun r ↦ deriv (fun s ↦ symBase Φ t r s 0) y) x = c₄ t) ∧
      (∀ t, deriv c₄ t = 0) ∧
      (∀ t, deriv (symB Φ) t =
        deriv (fun r ↦ symAlpha Φ t r) 0 + deriv (fun r ↦ symBeta Φ t r) 0 + c₀ t) := by
  rcases symBase_linear_in_u hΦ hSym with ⟨hϕ_lin, hD_txy, _⟩
  rcases symBase_bilinear_spatial_tests hΦ hSym with
    ⟨c₀, cx, cy, c₄, hc₀_cd, hcx_cd, hcy_cd, hc₄_cd,
     hC_eq, hα_eq, hβ_eq, hDxy_eq, hc4_d, hcx_d2, hcy_d2⟩
  let b := symB Φ
  let α := symAlpha Φ
  let β := symBeta Φ
  let α₀ (q : ℝ) := α q 0
  let α₁ (q : ℝ) := deriv (fun r ↦ α q r) 0
  let β₀ (q : ℝ) := β q 0
  let β₁ (q : ℝ) := deriv (fun r ↦ β q r) 0
  let C (q a r : ℝ) := deriv (fun u ↦ symBase Φ q a r u) 0
  let D (q a r : ℝ) := symBase Φ q a r 0
  have hb_cd : ContDiff ℝ 3 b := contDiff_symB hΦ (by norm_num)
  have hα_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ α q.1 q.2) := contDiff_symAlpha hΦ (by norm_num)
  have hβ_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ β q.1 q.2) := contDiff_symBeta hΦ (by norm_num)
  have hD_cd : ContDiff ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ D q.1 q.2.1 q.2.2) :=
    (contDiff_symBase hΦ).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)))
  have hα₀_cd : ContDiff ℝ 3 α₀ := hα_cd.comp (contDiff_id.prodMk contDiff_const)
  have hα₁_cd : ContDiff ℝ 2 α₁ :=
    (contDiff_partial_two1 hα_cd).comp (contDiff_id.prodMk contDiff_const)
  have hβ₀_cd : ContDiff ℝ 3 β₀ := hβ_cd.comp (contDiff_id.prodMk contDiff_const)
  have hβ₁_cd : ContDiff ℝ 2 β₁ :=
    (contDiff_partial_two1 hβ_cd).comp (contDiff_id.prodMk contDiff_const)
  -- Master identity at `(t, 0, 0)` for arbitrary `(p, s)`.
  have horigin : ∀ p s t : ℝ,
      (-2 * p * cx t + 2 * p ^ 2 * cy t) * Real.exp (-s * p * t) +
        (p * (deriv α₁ t + deriv β₁ t + deriv c₀ t + deriv β₀ t - deriv (fun r ↦ D t r 0) 0) +
         p ^ 2 * (deriv α₀ t + deriv (fun r ↦ D t 0 r) 0) +
         s * (-p * cx t + p ^ 2 * (-deriv b t + α₁ t + β₁ t + c₀ t))) = 0 := by
    intro p s t
    let u := expTestSol p s
    let E := expWave p s
    let M (q a r : ℝ) : ℝ :=
      -s * p * b q + p * (α₀ q + α₁ q * a - cx q * a ^ 2) +
        (β₀ q + β₁ q * r - cy q * r ^ 2) + (c₀ q + cx q * a + cy q * r)
    let M_x (q a : ℝ) : ℝ := p * (α₁ q - 2 * cx q * a) + cx q
    let M_y (q r : ℝ) : ℝ := β₁ q - 2 * cy q * r + cy q
    let Q_exp (w : Spacetime) : ℝ := M (w 0) (w 1) (w 2) * E w
    let Q_lin (w : Spacetime) : ℝ :=
      s * (β₀ (w 0) + β₁ (w 0) * w 2 - cy (w 0) * w 2 ^ 2) +
        s * w 2 * (c₀ (w 0) + cx (w 0) * w 1 + cy (w 0) * w 2) + D (w 0) (w 1) (w 2)
    have hM_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ M q.1 q.2.1 q.2.2) := by
      dsimp only [M]
      have hx : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
      have hy : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
      exact (((contDiff_const.mul ((hb_cd.of_le (by norm_num)).comp contDiff_fst)).add
        (contDiff_const.mul ((((hα₀_cd.of_le (by norm_num)).comp contDiff_fst).add
          ((hα₁_cd.comp contDiff_fst).mul hx)).sub
          ((hcx_cd.comp contDiff_fst).mul (hx.pow 2))))).add
        ((((hβ₀_cd.of_le (by norm_num)).comp contDiff_fst).add
          ((hβ₁_cd.comp contDiff_fst).mul hy)).sub ((hcy_cd.comp contDiff_fst).mul (hy.pow 2)))).add
        ((((hc₀_cd.of_le (by norm_num)).comp contDiff_fst).add
          ((hcx_cd.comp contDiff_fst).mul hx)).add ((hcy_cd.comp contDiff_fst).mul hy))
    have hMx_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M_x q.1 q.2) := by
      dsimp only [M_x]
      exact (contDiff_const.mul (((hα₁_cd.of_le (by norm_num)).comp contDiff_fst).sub
        ((contDiff_const.mul ((hcx_cd.of_le (by norm_num)).comp contDiff_fst)).mul
          contDiff_snd))).add
        ((hcx_cd.of_le (by norm_num)).comp contDiff_fst)
    have hMy_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M_y q.1 q.2) := by
      dsimp only [M_y]
      exact (((hβ₁_cd.of_le (by norm_num)).comp contDiff_fst).sub
        ((contDiff_const.mul ((hcy_cd.of_le (by norm_num)).comp contDiff_fst)).mul
          contDiff_snd)).add
        ((hcy_cd.of_le (by norm_num)).comp contDiff_fst)
    have hM3 : ContDiff ℝ 2 (fun v : Spacetime ↦ M (v 0) (v 1) (v 2)) :=
      hM_cd.comp ((contDiff_coord'' 0).prodMk ((contDiff_coord'' 1).prodMk (contDiff_coord'' 2)))
    have hMx3 : ContDiff ℝ 1 (fun v : Spacetime ↦ M_x (v 0) (v 1)) :=
      hMx_cd.comp ((contDiff_coord'' 0).prodMk (contDiff_coord'' 1))
    have hMy3 : ContDiff ℝ 1 (fun v : Spacetime ↦ M_y (v 0) (v 2)) :=
      hMy_cd.comp ((contDiff_coord'' 0).prodMk (contDiff_coord'' 2))
    have hD3 : ContDiff ℝ 4 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) :=
      hD_cd.comp ((contDiff_coord'' 0).prodMk ((contDiff_coord'' 1).prodMk (contDiff_coord'' 2)))
    have hq_eq : evalJet1 Φ u = fun w ↦ Q_exp w + Q_lin w := by
      ext w; rw [evalJet1_def, contactSymmetry_fiber_affine hΦ hSym, jet1Lift_def,
        congrFun (pderiv_expTestSol p s).1 w,
        congrFun (pderiv_expTestSol p s).2.1 w,
        congrFun (pderiv_expTestSol p s).2.2 w]
      dsimp only [u, E, Q_exp, Q_lin, M, b, α, β, D, α₀, α₁, β₀, β₁, expTestSol]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hϕ_lin, hC_eq, hα_eq, hβ_eq]; ring
    have hdxy_Q_exp : dxy Q_exp = fun w : Spacetime ↦
        (M_x (w 0) (w 1) + p * M_y (w 0) (w 2) + p * M (w 0) (w 1) (w 2)) * E w := by
      have hy_eq : dy Q_exp = fun v : Spacetime ↦
          (M_y (v 0) (v 2) + M (v 0) (v 1) (v 2)) * E v := by
        ext v; change pderiv 2 (fun z ↦ M (z 0) (z 1) (z 2) * E z) v = _
        rw [pderiv_mul (hM3.differentiable (by norm_num) v)
            ((contDiff_expWave p s (n := 2)).differentiable (by norm_num) v),
          pderiv_three_var (hM_cd.of_le (by norm_num)) 2 v]
        have hE2 := congrFun (pderiv_expWave p s).2.2 v
        rw [dy_eq_pderiv] at hE2; rw [hE2]
        have hMy : deriv (fun r ↦ M (v 0) (v 1) r) (v 2) = M_y (v 0) (v 2) := by
          have hd : HasDerivAt (fun r ↦ M (v 0) (v 1) r) (M_y (v 0) (v 2)) (v 2) := by
            dsimp only [M, M_y]
            have h1 : HasDerivAt (fun r : ℝ ↦ β₀ (v 0) + β₁ (v 0) * r - cy (v 0) * r ^ 2)
                (β₁ (v 0) - 2 * cy (v 0) * v 2) (v 2) := by
              have hsq : HasDerivAt (fun r : ℝ ↦ r * r) (2 * v 2) (v 2) :=
                ((hasDerivAt_id (v 2)).mul (hasDerivAt_id (v 2))).congr_deriv
                  (show 1 * id (v 2) + id (v 2) * 1 = 2 * v 2 by dsimp; ring)
              have hb : HasDerivAt (fun r : ℝ ↦ cy (v 0) * r ^ 2)
                  (2 * cy (v 0) * v 2) (v 2) := by
                convert (by simpa only [sq] using hsq :
                  HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * v 2) (v 2)).const_mul (cy (v 0)) using 1
                ring
              have hlin := ((hasDerivAt_const (v 2) (β₀ (v 0))).add
                ((hasDerivAt_id (v 2)).const_mul (β₁ (v 0)))).sub hb
              exact hlin.congr_deriv (by ring)
            have h2 : HasDerivAt (fun r : ℝ ↦ c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * r)
                (cy (v 0)) (v 2) := by
              have hlin := ((hasDerivAt_id (v 2)).const_mul (cy (v 0))).const_add
                (c₀ (v 0) + cx (v 0) * v 1)
              exact hlin.congr_deriv (by ring)
            convert (((hasDerivAt_const (v 2) (-s * p * b (v 0) +
              p * (α₀ (v 0) + α₁ (v 0) * v 1 - cx (v 0) * v 1 ^ 2))).add h1).add h2) using 1
            ring
          exact hd.deriv
        simp only [Fin.reduceEq, ↓reduceIte, zero_add, hMy]; ring
      ext w; rw [dxy_def, hy_eq]
      change pderiv 1 (fun v ↦ (M_y (v 0) (v 2) + M (v 0) (v 1) (v 2)) * E v) w = _
      rw [pderiv_mul ((hMy3.differentiable one_ne_zero w).fun_add
            (hM3.differentiable (by norm_num) w))
          ((contDiff_expWave p s (n := 2)).differentiable (by norm_num) w),
        pderiv_add (hMy3.differentiable one_ne_zero w) (hM3.differentiable (by norm_num) w),
        pderiv_two_var hMy_cd 0 2 1 (by decide) w,
        pderiv_three_var (hM_cd.of_le (by norm_num)) 1 w]
      have hE1 := congrFun (pderiv_expWave p s).2.1 w
      rw [dx_eq_pderiv] at hE1; rw [hE1]
      have hMx : deriv (fun a ↦ M (w 0) a (w 2)) (w 1) = M_x (w 0) (w 1) := by
        have hd : HasDerivAt (fun a ↦ M (w 0) a (w 2)) (M_x (w 0) (w 1)) (w 1) := by
          dsimp only [M, M_x]
          have h1 : HasDerivAt (fun a : ℝ ↦ α₀ (w 0) + α₁ (w 0) * a - cx (w 0) * a ^ 2)
              (α₁ (w 0) - 2 * cx (w 0) * w 1) (w 1) := by
            have hsq : HasDerivAt (fun a : ℝ ↦ a * a) (2 * w 1) (w 1) :=
              ((hasDerivAt_id (w 1)).mul (hasDerivAt_id (w 1))).congr_deriv
                (show 1 * id (w 1) + id (w 1) * 1 = 2 * w 1 by dsimp; ring)
            have hb : HasDerivAt (fun a : ℝ ↦ cx (w 0) * a ^ 2)
                (2 * cx (w 0) * w 1) (w 1) := by
              convert (by simpa only [sq] using hsq :
                HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * w 1) (w 1)).const_mul (cx (w 0)) using 1
              ring
            have hlin := ((hasDerivAt_const (w 1) (α₀ (w 0))).add
              ((hasDerivAt_id (w 1)).const_mul (α₁ (w 0)))).sub hb
            exact hlin.congr_deriv (by ring)
          have h2 : HasDerivAt (fun a : ℝ ↦ c₀ (w 0) + cx (w 0) * a + cy (w 0) * w 2)
              (cx (w 0)) (w 1) := by
            have hlin := (((hasDerivAt_id (w 1)).const_mul (cx (w 0))).const_add
              (c₀ (w 0))).add_const (cy (w 0) * w 2)
            exact hlin.congr_deriv (by ring)
          convert ((((hasDerivAt_const (w 1) (-s * p * b (w 0))).add
            (h1.const_mul p)).add_const
            (β₀ (w 0) + β₁ (w 0) * w 2 - cy (w 0) * w 2 ^ 2)).add h2)
            using 1; ring
        exact hd.deriv
      simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero, hMx]; ring
    let D_y (q a r : ℝ) := deriv (fun v ↦ D q a v) r
    let D_xy (q a r : ℝ) := deriv (fun u ↦ D_y q u r) a
    have hDy_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ D_y q.1 q.2.1 q.2.2) :=
      contDiff_partial_three2 hD_cd
    have hDxy_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ D_xy q.1 q.2.1 q.2.2) :=
      contDiff_partial_three1 (F := D_y) (hDy_cd.of_le (by norm_num))
    have hd_α₁_sp : ∀ v : Spacetime, DifferentiableAt ℝ (fun z : Spacetime ↦ α₁ (z 0)) v :=
      fun v ↦ ((hα₁_cd.differentiable (by norm_num)).comp (f := fun z : Spacetime ↦ z 0)
        (differentiable_apply 0)) v
    have hd_β₀_sp : ∀ v : Spacetime, DifferentiableAt ℝ (fun z : Spacetime ↦ β₀ (z 0)) v :=
      fun v ↦ ((hβ₀_cd.differentiable (by norm_num)).comp (f := fun z : Spacetime ↦ z 0)
        (differentiable_apply 0)) v
    have hd_β₁_sp : ∀ v : Spacetime, DifferentiableAt ℝ (fun z : Spacetime ↦ β₁ (z 0)) v :=
      fun v ↦ ((hβ₁_cd.differentiable (by norm_num)).comp (f := fun z : Spacetime ↦ z 0)
        (differentiable_apply 0)) v
    have hd_c₀_sp : ∀ v : Spacetime, DifferentiableAt ℝ (fun z : Spacetime ↦ c₀ (z 0)) v :=
      fun v ↦ ((hc₀_cd.differentiable (by norm_num)).comp (f := fun z : Spacetime ↦ z 0)
        (differentiable_apply 0)) v
    have hd_cx_sp : ∀ v : Spacetime, DifferentiableAt ℝ (fun z : Spacetime ↦ cx (z 0)) v :=
      fun v ↦ ((hcx_cd.differentiable (by norm_num)).comp (f := fun z : Spacetime ↦ z 0)
        (differentiable_apply 0)) v
    have hd_cy_sp : ∀ v : Spacetime, DifferentiableAt ℝ (fun z : Spacetime ↦ cy (z 0)) v :=
      fun v ↦ ((hcy_cd.differentiable (by norm_num)).comp (f := fun z : Spacetime ↦ z 0)
        (differentiable_apply 0)) v
    have hd_coord2_sq : ∀ v : Spacetime, DifferentiableAt ℝ (fun z : Spacetime ↦ z 2 ^ 2) v :=
      fun v ↦ by
        rw [show (fun z : Spacetime ↦ z 2 ^ 2) = fun z : Spacetime ↦ z 2 * z 2 from
          funext fun z ↦ sq (z 2)]
        exact (diffAt_coord'' 2 v).fun_mul (diffAt_coord'' 2 v)
    have pderiv_coord2_sq : ∀ (i : Fin 3) (v : Spacetime),
        pderiv i (fun z : Spacetime ↦ z 2 ^ 2) v =
          2 * v 2 * (if (2 : Fin 3) = i then 1 else 0) := fun i v ↦ by
      rw [show (fun z : Spacetime ↦ z 2 ^ 2) = fun z : Spacetime ↦ z 2 * z 2 from
          funext fun z ↦ sq (z 2),
        pderiv_mul (diffAt_coord'' 2 v) (diffAt_coord'' 2 v), pderiv_coord]; ring
    have hdxy_Q_lin : dxy Q_lin = fun w : Spacetime ↦ s * cx (w 0) + D_xy (w 0) (w 1) (w 2) := by
      ext w
      have hQ1 : ContDiffAt ℝ 2 (fun v : Spacetime ↦
          s * (β₀ (v 0) + β₁ (v 0) * v 2 - cy (v 0) * v 2 ^ 2) +
            s * v 2 * (c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2)) w := by
        have hβ₀' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ β₀ (v 0)) w :=
          (hβ₀_cd.of_le (by norm_num)).contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hβ₁' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ β₁ (v 0)) w :=
          hβ₁_cd.contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hc₀' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ c₀ (v 0)) w :=
          (hc₀_cd.of_le (by norm_num)).contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hcx' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ cx (v 0)) w :=
          hcx_cd.contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hcy' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ cy (v 0)) w :=
          hcy_cd.contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        exact (contDiffAt_const.mul ((hβ₀'.add (hβ₁'.mul (contDiff_coord'' 2).contDiffAt)).sub
          (hcy'.mul ((contDiff_coord'' 2).contDiffAt.pow 2)))).add
          ((contDiffAt_const.mul (contDiff_coord'' 2).contDiffAt).mul
            ((hc₀'.add (hcx'.mul (contDiff_coord'' 1).contDiffAt)).add
              (hcy'.mul (contDiff_coord'' 2).contDiffAt)))
      change dxy (fun v : Spacetime ↦
        (s * (β₀ (v 0) + β₁ (v 0) * v 2 - cy (v 0) * v 2 ^ 2) +
          s * v 2 * (c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2)) + D (v 0) (v 1) (v 2)) w = _
      rw [dxy_add hQ1 (hD3.of_le (by norm_num)).contDiffAt,
        dxy_three_var (hD_cd.of_le (by norm_num)) w]
      have hy_lin : dy (fun v : Spacetime ↦
          s * (β₀ (v 0) + β₁ (v 0) * v 2 - cy (v 0) * v 2 ^ 2) +
            s * v 2 * (c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2)) =
          fun v : Spacetime ↦
            s * (β₁ (v 0) - 2 * cy (v 0) * v 2) +
              s * (c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2) + s * v 2 * cy (v 0) := by
        ext v
        have h1 : DifferentiableAt ℝ (fun z : Spacetime ↦
            β₀ (z 0) + β₁ (z 0) * z 2 - cy (z 0) * z 2 ^ 2) v :=
          ((hd_β₀_sp v).fun_add ((hd_β₁_sp v).fun_mul (diffAt_coord'' 2 v))).fun_sub
            ((hd_cy_sp v).fun_mul (hd_coord2_sq v))
        have h2 : DifferentiableAt ℝ (fun z : Spacetime ↦
            c₀ (z 0) + cx (z 0) * z 1 + cy (z 0) * z 2) v :=
          ((hd_c₀_sp v).fun_add ((hd_cx_sp v).fun_mul (diffAt_coord'' 1 v))).fun_add
            ((hd_cy_sp v).fun_mul (diffAt_coord'' 2 v))
        change pderiv 2 (fun z : Spacetime ↦
          s * (β₀ (z 0) + β₁ (z 0) * z 2 - cy (z 0) * z 2 ^ 2) +
            s * z 2 * (c₀ (z 0) + cx (z 0) * z 1 + cy (z 0) * z 2)) v = _
        rw [pderiv_add ((differentiableAt_const s).fun_mul h1)
              (((differentiableAt_const s).fun_mul (diffAt_coord'' 2 v)).fun_mul h2),
          pderiv_const_mul s h1,
          pderiv_sub ((hd_β₀_sp v).fun_add ((hd_β₁_sp v).fun_mul (diffAt_coord'' 2 v)))
            ((hd_cy_sp v).fun_mul (hd_coord2_sq v)),
          pderiv_add (hd_β₀_sp v) ((hd_β₁_sp v).fun_mul (diffAt_coord'' 2 v)),
          pderiv_mul (hd_β₁_sp v) (diffAt_coord'' 2 v),
          pderiv_mul (hd_cy_sp v) (hd_coord2_sq v),
          pderiv_mul ((differentiableAt_const s).fun_mul (diffAt_coord'' 2 v)) h2,
          pderiv_const_mul s (diffAt_coord'' 2 v),
          pderiv_add ((hd_c₀_sp v).fun_add ((hd_cx_sp v).fun_mul (diffAt_coord'' 1 v)))
            ((hd_cy_sp v).fun_mul (diffAt_coord'' 2 v)),
          pderiv_add (hd_c₀_sp v) ((hd_cx_sp v).fun_mul (diffAt_coord'' 1 v)),
          pderiv_mul (hd_cx_sp v) (diffAt_coord'' 1 v),
          pderiv_mul (hd_cy_sp v) (diffAt_coord'' 2 v),
          pderiv_one_var (hβ₀_cd.differentiable (by norm_num)) 0 2 v,
          pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 2 v,
          pderiv_one_var (hcy_cd.differentiable (by norm_num)) 0 2 v,
          pderiv_one_var (hc₀_cd.differentiable (by norm_num)) 0 2 v,
          pderiv_one_var (hcx_cd.differentiable (by norm_num)) 0 2 v,
          pderiv_coord2_sq 2 v,
          pderiv_coord, pderiv_coord]
        simp only [Fin.reduceEq, ↓reduceIte, zero_mul, mul_one, mul_zero,
          add_zero, zero_add]; ring
      rw [dxy_def, hy_lin]
      change pderiv 1 (fun v : Spacetime ↦
        s * (β₁ (v 0) - 2 * cy (v 0) * v 2) +
          s * (c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2) + s * v 2 * cy (v 0)) w + _ = _
      have ha1 : DifferentiableAt ℝ (fun z : Spacetime ↦ β₁ (z 0) - 2 * cy (z 0) * z 2) w :=
        (hd_β₁_sp w).fun_sub
          (((differentiableAt_const 2).fun_mul (hd_cy_sp w)).fun_mul (diffAt_coord'' 2 w))
      have ha2 : DifferentiableAt ℝ (fun z : Spacetime ↦
          c₀ (z 0) + cx (z 0) * z 1 + cy (z 0) * z 2) w :=
        ((hd_c₀_sp w).fun_add ((hd_cx_sp w).fun_mul (diffAt_coord'' 1 w))).fun_add
          ((hd_cy_sp w).fun_mul (diffAt_coord'' 2 w))
      rw [pderiv_add (((differentiableAt_const s).fun_mul ha1).fun_add
            ((differentiableAt_const s).fun_mul ha2))
            (((differentiableAt_const s).fun_mul (diffAt_coord'' 2 w)).fun_mul (hd_cy_sp w)),
        pderiv_add ((differentiableAt_const s).fun_mul ha1)
          ((differentiableAt_const s).fun_mul ha2),
        pderiv_const_mul s ha1, pderiv_const_mul s ha2,
        pderiv_sub (hd_β₁_sp w)
          (((differentiableAt_const 2).fun_mul (hd_cy_sp w)).fun_mul (diffAt_coord'' 2 w)),
        pderiv_mul ((differentiableAt_const 2).fun_mul (hd_cy_sp w)) (diffAt_coord'' 2 w),
        pderiv_const_mul 2 (hd_cy_sp w),
        pderiv_add ((hd_c₀_sp w).fun_add ((hd_cx_sp w).fun_mul (diffAt_coord'' 1 w)))
          ((hd_cy_sp w).fun_mul (diffAt_coord'' 2 w)),
        pderiv_add (hd_c₀_sp w) ((hd_cx_sp w).fun_mul (diffAt_coord'' 1 w)),
        pderiv_mul (hd_cx_sp w) (diffAt_coord'' 1 w),
        pderiv_mul (hd_cy_sp w) (diffAt_coord'' 2 w),
        pderiv_mul ((differentiableAt_const s).fun_mul (diffAt_coord'' 2 w)) (hd_cy_sp w),
        pderiv_const_mul s (diffAt_coord'' 2 w),
        pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 1 w,
        pderiv_one_var (hcy_cd.differentiable (by norm_num)) 0 1 w,
        pderiv_one_var (hc₀_cd.differentiable (by norm_num)) 0 1 w,
        pderiv_one_var (hcx_cd.differentiable (by norm_num)) 0 1 w,
        pderiv_coord, pderiv_coord]
      simp only [Fin.reduceEq, ↓reduceIte, zero_mul, mul_one, mul_zero,
        sub_zero, add_zero, zero_add]
      rfl
    -- Now assemble `dxy (evalJet1 Φ u)` and evaluate `linMainOp u (evalJet1 Φ u) ![t, 0, 0] = 0`.
    have hdxy_q : dxy (evalJet1 Φ u) = fun w : Spacetime ↦
        (M_x (w 0) (w 1) + p * M_y (w 0) (w 2) + p * M (w 0) (w 1) (w 2)) * E w +
          (s * cx (w 0) + D_xy (w 0) (w 1) (w 2)) := by
      ext w
      have hQ_exp_cd : ContDiffAt ℝ 2 Q_exp w :=
        (hM3.contDiffAt).mul (contDiff_expWave p s (n := 2)).contDiffAt
      have hQ_lin_cd : ContDiffAt ℝ 2 Q_lin w := by
        dsimp only [Q_lin]
        have hβ₀' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ β₀ (v 0)) w :=
          (hβ₀_cd.of_le (by norm_num)).contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hβ₁' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ β₁ (v 0)) w :=
          hβ₁_cd.contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hc₀' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ c₀ (v 0)) w :=
          (hc₀_cd.of_le (by norm_num)).contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hcx' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ cx (v 0)) w :=
          hcx_cd.contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        have hcy' : ContDiffAt ℝ 2 (fun v : Spacetime ↦ cy (v 0)) w :=
          hcy_cd.contDiffAt.comp w (contDiff_coord'' 0).contDiffAt
        exact ((contDiffAt_const.mul ((hβ₀'.add (hβ₁'.mul (contDiff_coord'' 2).contDiffAt)).sub
          (hcy'.mul ((contDiff_coord'' 2).contDiffAt.pow 2)))).add
          ((contDiffAt_const.mul (contDiff_coord'' 2).contDiffAt).mul
            ((hc₀'.add (hcx'.mul (contDiff_coord'' 1).contDiffAt)).add
              (hcy'.mul (contDiff_coord'' 2).contDiffAt)))).add
          (hD3.of_le (by norm_num)).contDiffAt
      rw [hq_eq, dxy_add hQ_exp_cd hQ_lin_cd, congrFun hdxy_Q_exp w, congrFun hdxy_Q_lin w]
    let z₀ : Spacetime := ![t, 0, 0]
    have hq_cd3 : ContDiffAt ℝ 3 (evalJet1 Φ u) z₀ := by
      have hlift : ContDiffAt ℝ 3 (jet1Lift u) z₀ := by
        rw [contDiffAt_pi]; intro k; fin_cases k
        · exact (contDiff_coord'' 0).contDiffAt
        · exact (contDiff_coord'' 1).contDiffAt
        · exact (contDiff_coord'' 2).contDiffAt
        · exact (contDiff_expTestSol p s (n := 3)).contDiffAt
        · exact (contDiff_pderiv (contDiff_expTestSol p s (n := 4)) (by norm_num)).contDiffAt
        · exact (contDiff_pderiv (contDiff_expTestSol p s (n := 4)) (by norm_num)).contDiffAt
        · exact (contDiff_pderiv (contDiff_expTestSol p s (n := 4)) (by norm_num)).contDiffAt
      exact (hΦ.of_le (by norm_num)).contDiffAt.comp z₀ hlift
    have hdt_dxy : dxy (dt (evalJet1 Φ u)) z₀ =
        pderiv 0 (dxy (evalJet1 Φ u)) z₀ :=
      (dt_dxy_eq_dxy_dt hq_cd3).symm
    -- Differentiate `dxy (evalJet1 Φ u)` at `z₀ = ![t, 0, 0]` in `t, x, y` and `evalJet1 Φ u`
    -- in `x, y`.
    let S (w : Spacetime) : ℝ :=
      M_x (w 0) (w 1) + p * M_y (w 0) (w 2) + p * M (w 0) (w 1) (w 2)
    have hS_cd : ContDiff ℝ 1 S :=
      (hMx3.add (contDiff_const.mul hMy3)).add (contDiff_const.mul (hM3.of_le (by norm_num)))
    have ha1_d : DifferentiableAt ℝ (fun v : Spacetime ↦
        p * (α₁ (v 0) - 2 * cx (v 0) * v 1) + cx (v 0)) z₀ :=
      ((differentiableAt_const p).fun_mul
        ((hd_α₁_sp z₀).fun_sub (((differentiableAt_const 2).fun_mul
          (hd_cx_sp z₀)).fun_mul (diffAt_coord'' 1 z₀)))).fun_add (hd_cx_sp z₀)
    have ha2_d : DifferentiableAt ℝ (fun v : Spacetime ↦
        p * (β₁ (v 0) - 2 * cy (v 0) * v 2 + cy (v 0))) z₀ :=
      (differentiableAt_const p).fun_mul
        (((hd_β₁_sp z₀).fun_sub (((differentiableAt_const 2).fun_mul
          (hd_cy_sp z₀)).fun_mul (diffAt_coord'' 2 z₀))).fun_add (hd_cy_sp z₀))
    have ha3_d : DifferentiableAt ℝ (fun v : Spacetime ↦
        p * (-s * p * b (v 0) + p * (α₀ (v 0) + α₁ (v 0) * v 1 - cx (v 0) * v 1 ^ 2) +
          (β₀ (v 0) + β₁ (v 0) * v 2 - cy (v 0) * v 2 ^ 2) +
          (c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2))) z₀ :=
      (differentiableAt_const p).fun_mul (hM3.differentiable (by norm_num) z₀)
    have hS_rw : ∀ i : Fin 3, pderiv i S z₀ =
        p * ((if (0 : Fin 3) = i then deriv α₁ (z₀ 0) else 0) -
          2 * ((if (0 : Fin 3) = i then deriv cx (z₀ 0) else 0) * z₀ 1 +
            cx (z₀ 0) * (if (1 : Fin 3) = i then 1 else 0))) +
          (if (0 : Fin 3) = i then deriv cx (z₀ 0) else 0) +
        p * ((if (0 : Fin 3) = i then deriv β₁ (z₀ 0) else 0) -
          2 * ((if (0 : Fin 3) = i then deriv cy (z₀ 0) else 0) * z₀ 2 +
            cy (z₀ 0) * (if (2 : Fin 3) = i then 1 else 0)) +
          (if (0 : Fin 3) = i then deriv cy (z₀ 0) else 0)) +
        p * ((if (0 : Fin 3) = i then deriv (fun q ↦ M q (z₀ 1) (z₀ 2)) (z₀ 0) else 0) +
          (if (1 : Fin 3) = i then deriv (fun q ↦ M (z₀ 0) q (z₀ 2)) (z₀ 1) else 0) +
          (if (2 : Fin 3) = i then deriv (fun q ↦ M (z₀ 0) (z₀ 1) q) (z₀ 2) else 0)) := by
      intro i
      dsimp only [S, M_x, M_y, M]
      have hd_x1 : DifferentiableAt ℝ (fun v : Spacetime ↦
          α₁ (v 0) - 2 * cx (v 0) * v 1) z₀ :=
        (hd_α₁_sp z₀).fun_sub
          (((differentiableAt_const 2).fun_mul (hd_cx_sp z₀)).fun_mul (diffAt_coord'' 1 z₀))
      have hd_y1 : DifferentiableAt ℝ (fun v : Spacetime ↦
          β₁ (v 0) - 2 * cy (v 0) * v 2 + cy (v 0)) z₀ :=
        ((hd_β₁_sp z₀).fun_sub
          (((differentiableAt_const 2).fun_mul
            (hd_cy_sp z₀)).fun_mul (diffAt_coord'' 2 z₀))).fun_add (hd_cy_sp z₀)
      have hd_y2 : DifferentiableAt ℝ (fun v : Spacetime ↦
          β₁ (v 0) - 2 * cy (v 0) * v 2) z₀ :=
        (hd_β₁_sp z₀).fun_sub
          (((differentiableAt_const 2).fun_mul (hd_cy_sp z₀)).fun_mul (diffAt_coord'' 2 z₀))
      rw [pderiv_add (ha1_d.fun_add ha2_d) ha3_d, pderiv_add ha1_d ha2_d,
        pderiv_add ((differentiableAt_const p).fun_mul hd_x1) (hd_cx_sp z₀),
        pderiv_const_mul p hd_x1, pderiv_const_mul p hd_y1,
        pderiv_const_mul p (hM3.differentiable (by norm_num) z₀),
        pderiv_sub (hd_α₁_sp z₀)
          (((differentiableAt_const 2).fun_mul (hd_cx_sp z₀)).fun_mul (diffAt_coord'' 1 z₀)),
        pderiv_mul ((differentiableAt_const 2).fun_mul (hd_cx_sp z₀)) (diffAt_coord'' 1 z₀),
        pderiv_const_mul 2 (hd_cx_sp z₀),
        pderiv_add hd_y2 (hd_cy_sp z₀),
        pderiv_sub (hd_β₁_sp z₀)
          (((differentiableAt_const 2).fun_mul (hd_cy_sp z₀)).fun_mul (diffAt_coord'' 2 z₀)),
        pderiv_mul ((differentiableAt_const 2).fun_mul (hd_cy_sp z₀)) (diffAt_coord'' 2 z₀),
        pderiv_const_mul 2 (hd_cy_sp z₀),
        pderiv_three_var (F := M) (hM_cd.of_le (by norm_num)) i z₀,
        pderiv_one_var (hα₁_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_one_var (hcx_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_one_var (hcy_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_coord, pderiv_coord]
      ring
    have hdt_S : pderiv 0 S z₀ =
        p * deriv α₁ t + deriv cx t + p * (deriv β₁ t + deriv cy t) +
          p * (-s * p * deriv b t + p * deriv α₀ t + deriv β₀ t + deriv c₀ t) := by
      rw [hS_rw 0]
      have hMt : deriv (fun q ↦ M q 0 0) t =
          -s * p * deriv b t + p * deriv α₀ t + deriv β₀ t + deriv c₀ t := by
        have hd : HasDerivAt (fun q ↦ M q 0 0)
            (-s * p * deriv b t + p * deriv α₀ t + deriv β₀ t + deriv c₀ t) t := by
          have heq : (fun q ↦ M q 0 0) = fun q ↦ -s * p * b q + p * α₀ q + β₀ q + c₀ q := by
            ext q; simp [M]
          rw [heq]
          exact (((((hb_cd.differentiable (by norm_num) t).hasDerivAt.const_mul (-s * p)).add
            (((hα₀_cd.differentiable (by norm_num) t).hasDerivAt.const_mul p))).add
            (hβ₀_cd.differentiable (by norm_num) t).hasDerivAt).add
            (hc₀_cd.differentiable (by norm_num) t).hasDerivAt)
        exact hd.deriv
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero, add_zero, hMt]
    have hMx0 : deriv (fun a ↦ M t a 0) 0 = p * α₁ t + cx t := by
      have hd : HasDerivAt (fun a ↦ M t a 0) (p * α₁ t + cx t) 0 := by
        have heq : (fun a ↦ M t a 0) = fun a ↦
            (-s * p * b t + p * α₀ t + β₀ t + c₀ t) + (p * α₁ t + cx t) * a -
              (p * cx t) * a ^ 2 := by ext a; dsimp only [M]; ring
        rw [heq]
        have hsq : HasDerivAt (fun a : ℝ ↦ a * a) (2 * (0 : ℝ)) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).congr_deriv
            (show 1 * id (0 : ℝ) + id (0 : ℝ) * 1 = 2 * (0 : ℝ) by dsimp; ring)
        have hb : HasDerivAt (fun a : ℝ ↦ (p * cx t) * a ^ 2) ((p * cx t) * (2 * (0 : ℝ))) 0 :=
          (by simpa only [sq] using hsq :
            HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * (0 : ℝ)) 0).const_mul (p * cx t)
        have hlin := ((hasDerivAt_const (0 : ℝ) (-s * p * b t + p * α₀ t + β₀ t + c₀ t)).add
          ((hasDerivAt_id (0 : ℝ)).const_mul (p * α₁ t + cx t))).sub hb
        exact hlin.congr_deriv (by ring)
      exact hd.deriv
    have hMy0 : deriv (fun r ↦ M t 0 r) 0 = β₁ t + cy t := by
      have hd : HasDerivAt (fun r ↦ M t 0 r) (β₁ t + cy t) 0 := by
        have heq : (fun r ↦ M t 0 r) = fun r ↦
            (-s * p * b t + p * α₀ t + β₀ t + c₀ t) + (β₁ t + cy t) * r - cy t * r ^ 2 := by
          ext r; dsimp only [M]; ring
        rw [heq]
        have hsq : HasDerivAt (fun r : ℝ ↦ r * r) (2 * (0 : ℝ)) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).congr_deriv
            (show 1 * id (0 : ℝ) + id (0 : ℝ) * 1 = 2 * (0 : ℝ) by dsimp; ring)
        have hb : HasDerivAt (fun r : ℝ ↦ cy t * r ^ 2) (cy t * (2 * (0 : ℝ))) 0 :=
          (by simpa only [sq] using hsq :
            HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (0 : ℝ)) 0).const_mul (cy t)
        have hlin := ((hasDerivAt_const (0 : ℝ) (-s * p * b t + p * α₀ t + β₀ t + c₀ t)).add
          ((hasDerivAt_id (0 : ℝ)).const_mul (β₁ t + cy t))).sub hb
        exact hlin.congr_deriv (by ring)
      exact hd.deriv
    have hdx_S : pderiv 1 S z₀ = -2 * p * cx t + p * (p * α₁ t + cx t) := by
      rw [hS_rw 1]
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero, zero_add, hMx0]; ring
    have hdy_S : pderiv 2 S z₀ = -2 * p * cy t + p * (β₁ t + cy t) := by
      rw [hS_rw 2]
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero, zero_add, hMy0]; ring
    have hd_Dxy_sp : DifferentiableAt ℝ (fun v : Spacetime ↦ D_xy (v 0) (v 1) (v 2)) z₀ :=
      ((hDxy_cd.differentiable (by norm_num)).comp (f := fun v : Spacetime ↦ (v 0, v 1, v 2))
        ((differentiable_apply 0).prodMk
          ((differentiable_apply 1).prodMk (differentiable_apply 2)))) z₀
    have hd_lin : ∀ i : Fin 3, DifferentiableAt ℝ (fun v : Spacetime ↦
        s * cx (v 0) + D_xy (v 0) (v 1) (v 2)) z₀ := fun _ ↦
      ((differentiableAt_const s).fun_mul (hd_cx_sp z₀)).fun_add hd_Dxy_sp
    have hd_SE : ∀ i : Fin 3, DifferentiableAt ℝ (fun v : Spacetime ↦ S v * E v) z₀ := fun _ ↦
      (hS_cd.differentiable one_ne_zero z₀).fun_mul
        ((contDiff_expWave p s (n := 2)).differentiable (by norm_num) z₀)
    have hDxyt0 : deriv (fun q ↦ D_xy q 0 0) t = 0 := by
      have hcomm := dt_dxy_eq_dxy_dt (hD3.contDiffAt.of_le (by norm_num)) (z := z₀)
      let Dt (q a r : ℝ) := deriv (fun u ↦ D u a r) q
      have hDt_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ Dt q.1 q.2.1 q.2.2) :=
        contDiff_partial_three0 hD_cd
      rw [show dxy (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) =
            fun v : Spacetime ↦ D_xy (v 0) (v 1) (v 2) from
            funext fun v ↦ dxy_three_var (hD_cd.of_le (by norm_num)) v,
          show dt (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) =
            fun v : Spacetime ↦ Dt (v 0) (v 1) (v 2) from by
            ext v; change pderiv 0 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) v = _
            rw [pderiv_three_var (hD_cd.of_le (by norm_num)) 0 v]; simp [Dt]] at hcomm
      change pderiv 0 (fun v : Spacetime ↦ D_xy (v 0) (v 1) (v 2)) z₀ =
        dxy (fun v : Spacetime ↦ Dt (v 0) (v 1) (v 2)) z₀ at hcomm
      rw [pderiv_three_var (hDxy_cd.of_le (by norm_num)) 0 z₀,
        dxy_three_var (hDt_cd.of_le (by norm_num)) z₀] at hcomm
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, add_zero, Dt, D] at hcomm
      rw [hD_txy t 0 0] at hcomm; exact hcomm
    have hp_dxy_rw : ∀ i : Fin 3, pderiv i (dxy (evalJet1 Φ u)) z₀ =
        pderiv i S z₀ * E z₀ + S z₀ * pderiv i E z₀ +
          ((if (0 : Fin 3) = i then s * deriv cx (z₀ 0) else 0) +
           (if (0 : Fin 3) = i then deriv (fun q ↦ D_xy q (z₀ 1) (z₀ 2)) (z₀ 0) else 0) +
           (if (1 : Fin 3) = i then deriv (fun q ↦ D_xy (z₀ 0) q (z₀ 2)) (z₀ 1) else 0) +
           (if (2 : Fin 3) = i then deriv (fun q ↦ D_xy (z₀ 0) (z₀ 1) q) (z₀ 2) else 0)) := by
      intro i
      rw [hdxy_q]
      change pderiv i (fun v : Spacetime ↦
        S v * E v + (s * cx (v 0) + D_xy (v 0) (v 1) (v 2))) z₀ = _
      rw [pderiv_add (hd_SE i) (hd_lin i),
        pderiv_mul (hS_cd.differentiable one_ne_zero z₀)
          ((contDiff_expWave p s (n := 2)).differentiable (by norm_num) z₀),
        pderiv_add ((differentiableAt_const s).fun_mul (hd_cx_sp z₀)) hd_Dxy_sp,
        pderiv_const_mul s (hd_cx_sp z₀),
        pderiv_one_var (hcx_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) i z₀]
      simp only [mul_ite, mul_zero]; dsimp only [E]; ring
    have hp0_dxy : pderiv 0 (dxy (evalJet1 Φ u)) z₀ =
        ((p * deriv α₁ t + deriv cx t + p * (deriv β₁ t + deriv cy t) +
          p * (-s * p * deriv b t + p * deriv α₀ t + deriv β₀ t + deriv c₀ t)) +
         (-s * p) * (p * α₁ t + cx t + p * (β₁ t + cy t) +
           p * (-s * p * b t + p * α₀ t + β₀ t + c₀ t))) * Real.exp (-s * p * t) +
        s * deriv cx t := by
      have hE0 := congrFun (pderiv_expWave p s).1 z₀; rw [dt_eq_pderiv] at hE0
      rw [hp_dxy_rw 0, hdt_S, hE0]
      have hexp : Real.exp (0 - s * p * t) = Real.exp (-s * p * t) := by congr 1; ring
      dsimp only [S, M_x, M_y, M]
      simp only [z₀, E, expWave, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, hDxyt0, hexp]; ring
    have hp1_dxy : pderiv 1 (dxy (evalJet1 Φ u)) z₀ =
        ((-2 * p * cx t + p * (p * α₁ t + cx t)) +
         p * (p * α₁ t + cx t + p * (β₁ t + cy t) +
           p * (-s * p * b t + p * α₀ t + β₀ t + c₀ t))) * Real.exp (-s * p * t) -
        deriv cx t := by
      have hE1 := congrFun (pderiv_expWave p s).2.1 z₀; rw [dx_eq_pderiv] at hE1
      rw [hp_dxy_rw 1, hdx_S, hE1]
      have hDxy1 : deriv (fun a ↦ D_xy t a 0) 0 = -deriv cx t := by
        have hd : HasDerivAt (fun a ↦ D_xy t a 0) (-deriv cx t) 0 := by
          have heq : (fun a ↦ D_xy t a 0) = fun a ↦ c₄ t - deriv cx t * a := by
            ext a; dsimp only [D_xy, D_y, D]; rw [hDxy_eq t a 0]; ring
          rw [heq]
          have hlin := (hasDerivAt_const (0 : ℝ) (c₄ t)).sub
            ((hasDerivAt_id (0 : ℝ)).const_mul (deriv cx t))
          exact hlin.congr_deriv (by ring)
        exact hd.deriv
      have hexp : Real.exp (0 - s * p * t) = Real.exp (-s * p * t) := by congr 1; ring
      dsimp only [S, M_x, M_y, M]
      simp only [z₀, E, expWave, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, hexp]
      rw [hDxy1]; ring
    have hp2_dxy : pderiv 2 (dxy (evalJet1 Φ u)) z₀ =
        ((-2 * p * cy t + p * (β₁ t + cy t)) +
         (p * α₁ t + cx t + p * (β₁ t + cy t) +
           p * (-s * p * b t + p * α₀ t + β₀ t + c₀ t))) * Real.exp (-s * p * t) +
        deriv cy t := by
      have hE2 := congrFun (pderiv_expWave p s).2.2 z₀; rw [dy_eq_pderiv] at hE2
      rw [hp_dxy_rw 2, hdy_S, hE2]
      have hDxy2 : deriv (fun r ↦ D_xy t 0 r) 0 = deriv cy t := by
        have hd : HasDerivAt (fun r ↦ D_xy t 0 r) (deriv cy t) 0 := by
          have heq : (fun r ↦ D_xy t 0 r) = fun r ↦ c₄ t + deriv cy t * r := by
            ext r; dsimp only [D_xy, D_y, D]; rw [hDxy_eq t 0 r]; ring
          rw [heq]
          have hlin := (hasDerivAt_const (0 : ℝ) (c₄ t)).add
            ((hasDerivAt_id (0 : ℝ)).const_mul (deriv cy t))
          exact hlin.congr_deriv (by ring)
        exact hd.deriv
      have hexp : Real.exp (0 - s * p * t) = Real.exp (-s * p * t) := by congr 1; ring
      dsimp only [S, M_x, M_y, M]
      simp only [z₀, E, expWave, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, hexp]
      rw [hDxy2]; ring
    have hQ_exp_d : DifferentiableAt ℝ Q_exp z₀ :=
      (hM3.differentiable (by norm_num) z₀).fun_mul
        ((contDiff_expWave p s (n := 2)).differentiable (by norm_num) z₀)
    have hQ_lin_d : DifferentiableAt ℝ Q_lin z₀ := by
      dsimp only [Q_lin]
      exact (((differentiableAt_const s).fun_mul
        (((hd_β₀_sp z₀).fun_add ((hd_β₁_sp z₀).fun_mul (diffAt_coord'' 2 z₀))).fun_sub
          ((hd_cy_sp z₀).fun_mul (hd_coord2_sq z₀)))).fun_add
        (((differentiableAt_const s).fun_mul (diffAt_coord'' 2 z₀)).fun_mul
          (((hd_c₀_sp z₀).fun_add ((hd_cx_sp z₀).fun_mul (diffAt_coord'' 1 z₀))).fun_add
            ((hd_cy_sp z₀).fun_mul (diffAt_coord'' 2 z₀))))).fun_add
        (hD3.differentiable (by norm_num) z₀)
    have hQ_rw : ∀ i : Fin 3, pderiv i (evalJet1 Φ u) z₀ =
        ((if (0 : Fin 3) = i then deriv (fun q ↦ M q (z₀ 1) (z₀ 2)) (z₀ 0) else 0) +
         (if (1 : Fin 3) = i then deriv (fun q ↦ M (z₀ 0) q (z₀ 2)) (z₀ 1) else 0) +
         (if (2 : Fin 3) = i then deriv (fun q ↦ M (z₀ 0) (z₀ 1) q) (z₀ 2) else 0)) * E z₀ +
          M (z₀ 0) (z₀ 1) (z₀ 2) * pderiv i E z₀ +
        (s * ((if (0 : Fin 3) = i then deriv β₀ (z₀ 0) else 0) +
          ((if (0 : Fin 3) = i then deriv β₁ (z₀ 0) else 0) * z₀ 2 +
            β₁ (z₀ 0) * (if (2 : Fin 3) = i then 1 else 0)) -
          ((if (0 : Fin 3) = i then deriv cy (z₀ 0) else 0) * z₀ 2 ^ 2 +
            cy (z₀ 0) * (2 * z₀ 2 * (if (2 : Fin 3) = i then 1 else 0)))) +
         ((s * (if (2 : Fin 3) = i then 1 else 0)) *
            (c₀ (z₀ 0) + cx (z₀ 0) * z₀ 1 + cy (z₀ 0) * z₀ 2) +
          s * z₀ 2 * ((if (0 : Fin 3) = i then deriv c₀ (z₀ 0) else 0) +
            ((if (0 : Fin 3) = i then deriv cx (z₀ 0) else 0) * z₀ 1 +
              cx (z₀ 0) * (if (1 : Fin 3) = i then 1 else 0)) +
            ((if (0 : Fin 3) = i then deriv cy (z₀ 0) else 0) * z₀ 2 +
              cy (z₀ 0) * (if (2 : Fin 3) = i then 1 else 0)))) +
         ((if (0 : Fin 3) = i then deriv (fun q ↦ D q (z₀ 1) (z₀ 2)) (z₀ 0) else 0) +
          (if (1 : Fin 3) = i then deriv (fun q ↦ D (z₀ 0) q (z₀ 2)) (z₀ 1) else 0) +
          (if (2 : Fin 3) = i then deriv (fun q ↦ D (z₀ 0) (z₀ 1) q) (z₀ 2) else 0))) := by
      intro i
      rw [hq_eq]
      change pderiv i (fun v : Spacetime ↦ Q_exp v + Q_lin v) z₀ = _
      rw [pderiv_add hQ_exp_d hQ_lin_d]
      change pderiv i (fun v : Spacetime ↦ M (v 0) (v 1) (v 2) * E v) z₀ +
        pderiv i (fun v : Spacetime ↦
          s * (β₀ (v 0) + β₁ (v 0) * v 2 - cy (v 0) * v 2 ^ 2) +
            s * v 2 * (c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2) + D (v 0) (v 1) (v 2)) z₀ = _
      have hd_lin1 : DifferentiableAt ℝ (fun v : Spacetime ↦
          β₀ (v 0) + β₁ (v 0) * v 2 - cy (v 0) * v 2 ^ 2) z₀ :=
        ((hd_β₀_sp z₀).fun_add ((hd_β₁_sp z₀).fun_mul (diffAt_coord'' 2 z₀))).fun_sub
          ((hd_cy_sp z₀).fun_mul (hd_coord2_sq z₀))
      have hd_lin2 : DifferentiableAt ℝ (fun v : Spacetime ↦
          c₀ (v 0) + cx (v 0) * v 1 + cy (v 0) * v 2) z₀ :=
        ((hd_c₀_sp z₀).fun_add ((hd_cx_sp z₀).fun_mul (diffAt_coord'' 1 z₀))).fun_add
          ((hd_cy_sp z₀).fun_mul (diffAt_coord'' 2 z₀))
      rw [pderiv_mul (hM3.differentiable (by norm_num) z₀)
            ((contDiff_expWave p s (n := 2)).differentiable (by norm_num) z₀),
        pderiv_three_var (hM_cd.of_le (by norm_num)) i z₀,
        pderiv_add (((differentiableAt_const s).fun_mul hd_lin1).fun_add
            (((differentiableAt_const s).fun_mul (diffAt_coord'' 2 z₀)).fun_mul hd_lin2))
          (hD3.differentiable (by norm_num) z₀),
        pderiv_add ((differentiableAt_const s).fun_mul hd_lin1)
          (((differentiableAt_const s).fun_mul (diffAt_coord'' 2 z₀)).fun_mul hd_lin2),
        pderiv_const_mul s hd_lin1,
        pderiv_sub ((hd_β₀_sp z₀).fun_add ((hd_β₁_sp z₀).fun_mul (diffAt_coord'' 2 z₀)))
          ((hd_cy_sp z₀).fun_mul (hd_coord2_sq z₀)),
        pderiv_add (hd_β₀_sp z₀) ((hd_β₁_sp z₀).fun_mul (diffAt_coord'' 2 z₀)),
        pderiv_mul (hd_β₁_sp z₀) (diffAt_coord'' 2 z₀),
        pderiv_mul (hd_cy_sp z₀) (hd_coord2_sq z₀),
        pderiv_mul ((differentiableAt_const s).fun_mul (diffAt_coord'' 2 z₀)) hd_lin2,
        pderiv_const_mul s (diffAt_coord'' 2 z₀),
        pderiv_add ((hd_c₀_sp z₀).fun_add ((hd_cx_sp z₀).fun_mul (diffAt_coord'' 1 z₀)))
          ((hd_cy_sp z₀).fun_mul (diffAt_coord'' 2 z₀)),
        pderiv_add (hd_c₀_sp z₀) ((hd_cx_sp z₀).fun_mul (diffAt_coord'' 1 z₀)),
        pderiv_mul (hd_cx_sp z₀) (diffAt_coord'' 1 z₀),
        pderiv_mul (hd_cy_sp z₀) (diffAt_coord'' 2 z₀),
        pderiv_one_var (hβ₀_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_one_var (hcy_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_one_var (hc₀_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_one_var (hcx_cd.differentiable (by norm_num)) 0 i z₀,
        pderiv_coord2_sq i z₀,
        pderiv_three_var (hD_cd.of_le (by norm_num)) i z₀,
        pderiv_coord, pderiv_coord]
    have hp1_q : pderiv 1 (evalJet1 Φ u) z₀ =
        (p * α₁ t + cx t + p * (-s * p * b t + p * α₀ t + β₀ t + c₀ t)) *
          Real.exp (-s * p * t) + deriv (fun r ↦ D t r 0) 0 := by
      have hE1 := congrFun (pderiv_expWave p s).2.1 z₀; rw [dx_eq_pderiv] at hE1
      rw [hQ_rw 1, hE1]
      have hexp : Real.exp (0 - s * p * t) = Real.exp (-s * p * t) := by congr 1; ring
      simp only [z₀, E, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, sub_zero, add_zero, zero_add, hexp]
      rw [hMx0]; dsimp only [M]; ring
    have hp2_q : pderiv 2 (evalJet1 Φ u) z₀ =
        (β₁ t + cy t + (-s * p * b t + p * α₀ t + β₀ t + c₀ t)) * Real.exp (-s * p * t) +
          (s * (β₁ t + c₀ t) + deriv (fun r ↦ D t 0 r) 0) := by
      have hE2 := congrFun (pderiv_expWave p s).2.2 z₀; rw [dy_eq_pderiv] at hE2
      rw [hQ_rw 2, hE2]
      have hexp : Real.exp (0 - s * p * t) = Real.exp (-s * p * t) := by congr 1; ring
      simp only [z₀, E, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, hexp]
      rw [hMy0]; dsimp only [M]; ring
    -- Substitute into `linMainOp_def` and divide by `Real.exp (-s * p * t) > 0`.
    have hlin := (isContactSymmetry_iff Φ).mp hSym Set.univ u
      (isMainEqSolutionOn_expTestSol p s) z₀ (mem_univ _)
    dsimp only [u] at hlin ⊢
    rw [linMainOp_def, hdt_dxy, hp0_dxy, jacobi_def, jacobi_def, dxy_expTestSol] at hlin
    have hdx_dxyu : dx (fun w : Spacetime ↦ p * expWave p s w) z₀ =
        p ^ 2 * Real.exp (-s * p * t) := by
      change pderiv 1 (fun w : Spacetime ↦ p * expWave p s w) z₀ = _
      have hdE := (contDiff_expWave p s (n := 2)).differentiable (by norm_num) z₀
      have hE1 := congrFun (pderiv_expWave p s).2.1 z₀; rw [dx_eq_pderiv] at hE1
      rw [pderiv_const_mul p hdE, hE1]
      simp [z₀, expWave]; ring
    have hdy_dxyu : dy (fun w : Spacetime ↦ p * expWave p s w) z₀ =
        p * Real.exp (-s * p * t) := by
      change pderiv 2 (fun w : Spacetime ↦ p * expWave p s w) z₀ = _
      have hdE := (contDiff_expWave p s (n := 2)).differentiable (by norm_num) z₀
      have hE2 := congrFun (pderiv_expWave p s).2.2 z₀; rw [dy_eq_pderiv] at hE2
      rw [pderiv_const_mul p hdE, hE2]
      simp [z₀, expWave]
    change _ - (pderiv 1 (evalJet1 Φ u) z₀ * dy (fun w ↦ p * expWave p s w) z₀ -
      pderiv 2 (evalJet1 Φ u) z₀ * dx (fun w ↦ p * expWave p s w) z₀) -
      (dx u z₀ * pderiv 2 (dxy (evalJet1 Φ u)) z₀ -
        dy u z₀ * pderiv 1 (dxy (evalJet1 Φ u)) z₀) = 0 at hlin
    rw [hp1_q, hp2_q, hdx_dxyu, hdy_dxyu, congrFun (pderiv_expTestSol p s).2.1 z₀,
      congrFun (pderiv_expTestSol p s).2.2 z₀, hp1_dxy, hp2_dxy] at hlin
    simp only [z₀, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_add] at hlin
    have hfactor : Real.exp (-s * p * t) *
        ((-2 * p * cx t + 2 * p ^ 2 * cy t) * Real.exp (-s * p * t) +
          (p * (deriv α₁ t + deriv β₁ t + deriv c₀ t + deriv β₀ t - deriv (fun r ↦ D t r 0) 0) +
           p ^ 2 * (deriv α₀ t + deriv (fun r ↦ D t 0 r) 0) +
           s * (-p * cx t + p ^ 2 * (-deriv b t + α₁ t + β₁ t + c₀ t)))) = 0 := by
      have hexp : Real.exp (-(s * p * t)) = Real.exp (-s * p * t) := by congr 1; ring
      simp only [zero_sub, hexp] at hlin
      linear_combination hlin
    exact (mul_eq_zero.mp hfactor).resolve_left (Real.exp_ne_zero _)
  -- Step 1: Vary `s ∈ {0, 1, 2}` at `p = 1` and `p = -1` to prove `cx = 0` and `cy = 0`.
  have hcx_cy_zero : ∀ t, cx t = 0 ∧ cy t = 0 := by
    have hne : ∀ t ≠ 0, cx t = 0 ∧ cy t = 0 := fun t ht ↦ by
      have hp0 := horigin 1 0 t
      have hp1 := horigin 1 1 t
      have hp2 := horigin 1 2 t
      have hm0 := horigin (-1) 0 t
      have hm1 := horigin (-1) 1 t
      have hm2 := horigin (-1) 2 t
      simp only [neg_mul, zero_mul, one_mul, mul_one, mul_neg, neg_neg, one_pow, neg_sq,
        Real.exp_zero, neg_zero] at hp0 hp1 hp2 hm0 hm1 hm2
      have hsub_p : (-2 * cx t + 2 * cy t) * (Real.exp (-t) - 1) ^ 2 = 0 := by
        have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hexp2] at hp2
        linear_combination hp0 - 2 * hp1 + hp2
      have hsub_m : (2 * cx t + 2 * cy t) * (Real.exp t - 1) ^ 2 = 0 := by
        have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hexp2] at hm2
        linear_combination hm0 - 2 * hm1 + hm2
      have he1 : Real.exp (-t) - 1 ≠ 0 := sub_ne_zero.mpr (by
        intro h
        have := Real.exp_injective (h.trans Real.exp_zero.symm)
        exact ht (neg_eq_zero.mp this))
      have he2 : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (by
        intro h; exact ht (Real.exp_injective (h.trans Real.exp_zero.symm)))
      have h1 : -2 * cx t + 2 * cy t = 0 :=
        (mul_eq_zero.mp hsub_p).resolve_right (pow_ne_zero 2 he1)
      have h2 : 2 * cx t + 2 * cy t = 0 :=
        (mul_eq_zero.mp hsub_m).resolve_right (pow_ne_zero 2 he2)
      exact ⟨by linarith, by linarith⟩
    exact fun t ↦
      ⟨real_eq_zero_of_ne_zero_dense (hcx_cd.continuous) (fun r hr ↦ (hne r hr).1) t,
       real_eq_zero_of_ne_zero_dense (hcy_cd.continuous) (fun r hr ↦ (hne r hr).2) t⟩
  -- Step 2: Plug `cx = 0, cy = 0` into `horigin 1 0 t` and `horigin 1 1 t` to get `b'(t)`.
  have hb_deriv : ∀ t, deriv b t = α₁ t + β₁ t + c₀ t := fun t ↦ by
    have h0 := horigin 1 0 t
    have h1 := horigin 1 1 t
    rw [(hcx_cy_zero t).1, (hcx_cy_zero t).2] at h0 h1
    simp only [mul_zero, zero_mul, neg_zero, add_zero, zero_add, one_mul, one_pow] at h0 h1
    linarith
  refine ⟨c₀, c₄, hc₀_cd, hc₄_cd, ?_, ?_, ?_, ?_, hc4_d, hb_deriv⟩
  · intro t x y; rw [hC_eq t x y, (hcx_cy_zero t).1, (hcx_cy_zero t).2]; ring
  · intro t x; rw [hα_eq t x, (hcx_cy_zero t).1]; ring
  · intro t y; rw [hβ_eq t y, (hcx_cy_zero t).2]; ring
  · intro t x y
    have hcx' : deriv cx t = 0 := by
      rw [show cx = fun _ ↦ (0 : ℝ) from funext fun q ↦ (hcx_cy_zero q).1]; exact deriv_const t 0
    have hcy' : deriv cy t = 0 := by
      rw [show cy = fun _ ↦ (0 : ℝ) from funext fun q ↦ (hcx_cy_zero q).2]; exact deriv_const t 0
    rw [hDxy_eq t x y, hcx', hcy']; ring

/-! ### 3. Spatial Integration via `s = 0` Exponential Solutions and Normal Form -/

/-- **Proposition 3 (`C^4` explicit normal form)**: Every `C^4` infinitesimal contact symmetry
`\Phi : Jet1 → ℝ` of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` equals the explicit linear
combination of `symPhi1`..`symPhi5` (with repaired fourth generator `\varphi_4 = -t x u_x +
t y u_y + x y`) and `symPhi6 A₁`, `symPhi7 A₂`, `symPhi8 A₃` determined by `A₁(t) = -\alpha(t, 0)`,
`A₂(t) = -\beta(t, 0)`, and `A₃(t) = \phi_0(t, 0, 0, 0)`. -/
theorem contactSymmetry_normal_form {Φ : Jet1 → ℝ}
    (hΦ : ContDiff ℝ 4 Φ) (hSym : IsContactSymmetry Φ) :
    ∃ (c₁ c₂ c₃ c₄ c₅ : ℝ),
      ∀ ξ : Jet1, Φ ξ =
        c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
          symPhi6 (fun t ↦ -symAlpha Φ t 0) ξ +
          symPhi7 (fun t ↦ -symBeta Φ t 0) ξ +
          symPhi8 (fun t ↦ symBase Φ t 0 0 0) ξ := by
  rcases symBase_linear_in_u hΦ hSym with ⟨hϕ_lin, _, h_eqA⟩
  rcases expTest_origin_elim_cx_cy hΦ hSym with
    ⟨c₀, c₄f, hc₀_cd, hc₄_cd, hC_eq, hα_eq, hβ_eq, hDxy_eq, hc4_d, hb_deriv⟩
  let b := symB Φ
  let α := symAlpha Φ
  let β := symBeta Φ
  let α₀ (q : ℝ) := α q 0
  let α₁ (q : ℝ) := deriv (fun r ↦ α q r) 0
  let β₀ (q : ℝ) := β q 0
  let β₁ (q : ℝ) := deriv (fun r ↦ β q r) 0
  let D (q a r : ℝ) := symBase Φ q a r 0
  have hb_cd : ContDiff ℝ 3 b := contDiff_symB hΦ (by norm_num)
  have hα_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ α q.1 q.2) := contDiff_symAlpha hΦ (by norm_num)
  have hβ_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ β q.1 q.2) := contDiff_symBeta hΦ (by norm_num)
  have hD_cd : ContDiff ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ D q.1 q.2.1 q.2.2) :=
    (contDiff_symBase hΦ).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)))
  have hα₀_cd : ContDiff ℝ 3 α₀ := hα_cd.comp (contDiff_id.prodMk contDiff_const)
  have hα₁_cd : ContDiff ℝ 2 α₁ :=
    (contDiff_partial_two1 hα_cd).comp (contDiff_id.prodMk contDiff_const)
  have hβ₀_cd : ContDiff ℝ 3 β₀ := hβ_cd.comp (contDiff_id.prodMk contDiff_const)
  have hβ₁_cd : ContDiff ℝ 2 β₁ :=
    (contDiff_partial_two1 hβ_cd).comp (contDiff_id.prodMk contDiff_const)
  have hD3 : ContDiff ℝ 4 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) :=
    hD_cd.comp ((contDiff_coord'' 0).prodMk ((contDiff_coord'' 1).prodMk (contDiff_coord'' 2)))
  have hs0_spatial : ∀ p t x₀ y₀ : ℝ,
      p * (deriv α₁ t + deriv β₁ t + deriv c₀ t + deriv β₀ t + deriv β₁ t * y₀ -
            deriv (fun r ↦ D t r y₀) x₀) +
        p ^ 2 * (deriv α₀ t + deriv α₁ t * x₀ + deriv (fun r ↦ D t x₀ r) y₀) = 0 := by
    intro p t x₀ y₀
    let u := expTestSol p 0
    let E := expWave p 0
    let M (q a r : ℝ) : ℝ := p * (α₀ q + α₁ q * a) + (β₀ q + β₁ q * r) + c₀ q
    let Q (w : Spacetime) : ℝ := M (w 0) (w 1) (w 2) * E w + D (w 0) (w 1) (w 2)
    have hM_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ M q.1 q.2.1 q.2.2) := by
      dsimp only [M]
      have hx : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
      have hy : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
      exact ((contDiff_const.mul (((hα₀_cd.of_le (by norm_num)).comp contDiff_fst).add
        ((hα₁_cd.comp contDiff_fst).mul hx))).add
        (((hβ₀_cd.of_le (by norm_num)).comp contDiff_fst).add
          ((hβ₁_cd.comp contDiff_fst).mul hy))).add
        ((hc₀_cd.of_le (by norm_num)).comp contDiff_fst)
    have hM3 : ContDiff ℝ 2 (fun v : Spacetime ↦ M (v 0) (v 1) (v 2)) :=
      hM_cd.comp ((contDiff_coord'' 0).prodMk ((contDiff_coord'' 1).prodMk (contDiff_coord'' 2)))
    have hq_eq : evalJet1 Φ u = Q := by
      ext w; rw [evalJet1_def, contactSymmetry_fiber_affine hΦ hSym, jet1Lift_def,
        congrFun (pderiv_expTestSol p 0).1 w,
        congrFun (pderiv_expTestSol p 0).2.1 w,
        congrFun (pderiv_expTestSol p 0).2.2 w]
      dsimp only [u, E, Q, M, α, β, D, α₀, α₁, β₀, β₁, expTestSol]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hϕ_lin, hC_eq, hα_eq, hβ_eq]; ring
    have hdxy_Q : dxy Q = fun w : Spacetime ↦
        (p * α₁ (w 0) + p * β₁ (w 0) + p * M (w 0) (w 1) (w 2)) * E w + c₄f (w 0) := by
      ext w
      have hME_cd : ContDiffAt ℝ 2 (fun v : Spacetime ↦ M (v 0) (v 1) (v 2) * E v) w :=
        (hM3.contDiffAt).mul (contDiff_expWave p 0 (n := 2)).contDiffAt
      change dxy (fun v : Spacetime ↦ M (v 0) (v 1) (v 2) * E v + D (v 0) (v 1) (v 2)) w = _
      rw [dxy_add hME_cd (hD3.of_le (by norm_num)).contDiffAt,
        dxy_three_var (hD_cd.of_le (by norm_num)) w, hDxy_eq (w 0) (w 1) (w 2)]
      have hy_ME : dy (fun v : Spacetime ↦ M (v 0) (v 1) (v 2) * E v) =
          fun v : Spacetime ↦ (β₁ (v 0) + M (v 0) (v 1) (v 2)) * E v := by
        ext v; change pderiv 2 (fun z ↦ M (z 0) (z 1) (z 2) * E z) v = _
        rw [pderiv_mul (hM3.differentiable (by norm_num) v)
            ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) v),
          pderiv_three_var (hM_cd.of_le (by norm_num)) 2 v]
        have hE2 := congrFun (pderiv_expWave p 0).2.2 v
        rw [dy_eq_pderiv] at hE2; rw [hE2]
        have hMy : deriv (fun r ↦ M (v 0) (v 1) r) (v 2) = β₁ (v 0) := by
          have hd : HasDerivAt (fun r ↦ M (v 0) (v 1) r) (β₁ (v 0)) (v 2) := by
            have heq : (fun r ↦ M (v 0) (v 1) r) =
                fun r ↦ (p * (α₀ (v 0) + α₁ (v 0) * v 1) + β₀ (v 0) + c₀ (v 0)) + β₁ (v 0) * r := by
              ext r; dsimp only [M]; ring
            rw [heq]
            have hlin := (hasDerivAt_const (v 2)
              (p * (α₀ (v 0) + α₁ (v 0) * v 1) + β₀ (v 0) + c₀ (v 0))).add
              ((hasDerivAt_id (v 2)).const_mul (β₁ (v 0)))
            exact hlin.congr_deriv (by ring)
          exact hd.deriv
        simp only [Fin.reduceEq, ↓reduceIte, zero_add, hMy]; ring
      rw [dxy_def, hy_ME]
      change pderiv 1 (fun v : Spacetime ↦ (β₁ (v 0) + M (v 0) (v 1) (v 2)) * E v) w + _ = _
      have hd_β1 : DifferentiableAt ℝ (fun v : Spacetime ↦ β₁ (v 0)) w :=
        ((hβ₁_cd.differentiable (by norm_num)).comp (f := fun v : Spacetime ↦ v 0)
          (differentiable_apply 0)) w
      rw [pderiv_mul (hd_β1.fun_add (hM3.differentiable (by norm_num) w))
          ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) w),
        pderiv_add hd_β1 (hM3.differentiable (by norm_num) w),
        pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 1 w,
        pderiv_three_var (hM_cd.of_le (by norm_num)) 1 w]
      have hE1 := congrFun (pderiv_expWave p 0).2.1 w
      rw [dx_eq_pderiv] at hE1; rw [hE1]
      have hMx : deriv (fun a ↦ M (w 0) a (w 2)) (w 1) = p * α₁ (w 0) := by
        have hd : HasDerivAt (fun a ↦ M (w 0) a (w 2)) (p * α₁ (w 0)) (w 1) := by
          have heq : (fun a ↦ M (w 0) a (w 2)) = fun a ↦
              (p * α₀ (w 0) + β₀ (w 0) + β₁ (w 0) * w 2 + c₀ (w 0)) + (p * α₁ (w 0)) * a := by
            ext a; dsimp only [M]; ring
          rw [heq]
          have hlin := (hasDerivAt_const (w 1)
            (p * α₀ (w 0) + β₀ (w 0) + β₁ (w 0) * w 2 + c₀ (w 0))).add
            ((hasDerivAt_id (w 1)).const_mul (p * α₁ (w 0)))
          exact hlin.congr_deriv (by ring)
        exact hd.deriv
      simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero, hMx]; ring
    let z : Spacetime := ![t, x₀, y₀]
    let S (w : Spacetime) : ℝ := p * α₁ (w 0) + p * β₁ (w 0) + p * M (w 0) (w 1) (w 2)
    have hS_cd : ContDiff ℝ 2 S := by
      dsimp only [S]
      exact ((contDiff_const.mul (hα₁_cd.comp (contDiff_coord'' 0))).add
        (contDiff_const.mul (hβ₁_cd.comp (contDiff_coord'' 0)))).add (contDiff_const.mul hM3)
    have hlin := (isContactSymmetry_iff Φ).mp hSym Set.univ u
      (isMainEqSolutionOn_expTestSol p 0) z (mem_univ _)
    rw [hq_eq] at hlin
    have hQ_cd3 : ContDiffAt ℝ 3 Q z := by
      rw [← hq_eq]
      have hlift : ContDiffAt ℝ 3 (jet1Lift u) z := by
        rw [contDiffAt_pi]; intro k; fin_cases k
        · exact (contDiff_coord'' 0).contDiffAt
        · exact (contDiff_coord'' 1).contDiffAt
        · exact (contDiff_coord'' 2).contDiffAt
        · exact (contDiff_expTestSol p 0 (n := 3)).contDiffAt
        · exact (contDiff_pderiv (contDiff_expTestSol p 0 (n := 4)) (by norm_num)).contDiffAt
        · exact (contDiff_pderiv (contDiff_expTestSol p 0 (n := 4)) (by norm_num)).contDiffAt
        · exact (contDiff_pderiv (contDiff_expTestSol p 0 (n := 4)) (by norm_num)).contDiffAt
      exact (hΦ.of_le (by norm_num)).contDiffAt.comp z hlift
    have hdt_dxy : dxy (dt Q) z = pderiv 0 (dxy Q) z := (dt_dxy_eq_dxy_dt hQ_cd3).symm
    have hd_α1z : DifferentiableAt ℝ (fun v : Spacetime ↦ α₁ (v 0)) z :=
      ((hα₁_cd.differentiable (by norm_num)).comp (f := fun v : Spacetime ↦ v 0)
        (differentiable_apply 0)) z
    have hd_β1z : DifferentiableAt ℝ (fun v : Spacetime ↦ β₁ (v 0)) z :=
      ((hβ₁_cd.differentiable (by norm_num)).comp (f := fun v : Spacetime ↦ v 0)
        (differentiable_apply 0)) z
    have hd_c4z : DifferentiableAt ℝ (fun v : Spacetime ↦ c₄f (v 0)) z :=
      ((hc₄_cd.differentiable (by norm_num)).comp (f := fun v : Spacetime ↦ v 0)
        (differentiable_apply 0)) z
    have hd_SE : DifferentiableAt ℝ (fun v : Spacetime ↦ S v * E v) z :=
      (hS_cd.differentiable (by norm_num) z).fun_mul
        ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z)
    have hp0_dxy : pderiv 0 (dxy Q) z =
        (p * deriv α₁ t + p * deriv β₁ t +
          p * (p * (deriv α₀ t + deriv α₁ t * x₀) + (deriv β₀ t + deriv β₁ t * y₀) + deriv c₀ t)) *
          Real.exp (p * x₀ + y₀) := by
      rw [hdxy_Q]
      change pderiv 0 (fun v : Spacetime ↦ S v * E v + c₄f (v 0)) z = _
      rw [pderiv_add hd_SE hd_c4z,
        pderiv_mul (hS_cd.differentiable (by norm_num) z)
          ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z),
        pderiv_one_var (hc₄_cd.differentiable (by norm_num)) 0 0 z]
      simp only [z, Matrix.cons_val_zero, ↓reduceIte, hc4_d t]
      have hE0 := congrFun (pderiv_expWave p 0).1 z
      rw [dt_eq_pderiv] at hE0; rw [hE0]
      have hp0_S : pderiv 0 S z = p * deriv α₁ t + p * deriv β₁ t +
          p * (p * (deriv α₀ t + deriv α₁ t * x₀) +
            (deriv β₀ t + deriv β₁ t * y₀) + deriv c₀ t) := by
        dsimp only [S]
        rw [pderiv_add (((differentiableAt_const p).fun_mul hd_α1z).fun_add
              ((differentiableAt_const p).fun_mul hd_β1z))
            ((differentiableAt_const p).fun_mul (hM3.differentiable (by norm_num) z)),
          pderiv_add ((differentiableAt_const p).fun_mul hd_α1z)
            ((differentiableAt_const p).fun_mul hd_β1z),
          pderiv_const_mul p hd_α1z, pderiv_const_mul p hd_β1z,
          pderiv_const_mul p (hM3.differentiable (by norm_num) z),
          pderiv_one_var (hα₁_cd.differentiable (by norm_num)) 0 0 z,
          pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 0 z,
          pderiv_three_var (F := M) (hM_cd.of_le (by norm_num)) 0 z]
        have hMt : deriv (fun q ↦ M q x₀ y₀) t =
            p * (deriv α₀ t + deriv α₁ t * x₀) + (deriv β₀ t + deriv β₁ t * y₀) + deriv c₀ t := by
          have hd : HasDerivAt (fun q ↦ M q x₀ y₀)
              (p * (deriv α₀ t + deriv α₁ t * x₀) +
                (deriv β₀ t + deriv β₁ t * y₀) + deriv c₀ t) t := by
            dsimp only [M]
            exact (((((hα₀_cd.differentiable (by norm_num) t).hasDerivAt.add
              ((hα₁_cd.differentiable (by norm_num) t).hasDerivAt.mul_const x₀)).const_mul p).add
              ((hβ₀_cd.differentiable (by norm_num) t).hasDerivAt.add
                ((hβ₁_cd.differentiable (by norm_num) t).hasDerivAt.mul_const y₀))).add
              (hc₀_cd.differentiable (by norm_num) t).hasDerivAt)
          exact hd.deriv
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte, add_zero, hMt]
      rw [hp0_S]
      simp only [z, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, sub_zero, add_zero]; ring
    have hp1_dxy : pderiv 1 (dxy Q) z =
        (p ^ 2 * α₁ t + p * S z) * Real.exp (p * x₀ + y₀) := by
      rw [hdxy_Q]
      change pderiv 1 (fun v : Spacetime ↦ S v * E v + c₄f (v 0)) z = _
      rw [pderiv_add hd_SE hd_c4z,
        pderiv_mul (hS_cd.differentiable (by norm_num) z)
          ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z),
        pderiv_one_var (hc₄_cd.differentiable (by norm_num)) 0 1 z]
      have hE1 := congrFun (pderiv_expWave p 0).2.1 z
      rw [dx_eq_pderiv] at hE1; rw [hE1]
      have hp1_S : pderiv 1 S z = p ^ 2 * α₁ t := by
        dsimp only [S]
        rw [pderiv_add (((differentiableAt_const p).fun_mul hd_α1z).fun_add
              ((differentiableAt_const p).fun_mul hd_β1z))
            ((differentiableAt_const p).fun_mul (hM3.differentiable (by norm_num) z)),
          pderiv_add ((differentiableAt_const p).fun_mul hd_α1z)
            ((differentiableAt_const p).fun_mul hd_β1z),
          pderiv_const_mul p hd_α1z, pderiv_const_mul p hd_β1z,
          pderiv_const_mul p (hM3.differentiable (by norm_num) z),
          pderiv_one_var (hα₁_cd.differentiable (by norm_num)) 0 1 z,
          pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 1 z,
          pderiv_three_var (F := M) (hM_cd.of_le (by norm_num)) 1 z]
        have hMx : deriv (fun a ↦ M t a y₀) x₀ = p * α₁ t := by
          have hd : HasDerivAt (fun a ↦ M t a y₀) (p * α₁ t) x₀ := by
            have heq : (fun a ↦ M t a y₀) =
                fun a ↦ (p * α₀ t + β₀ t + β₁ t * y₀ + c₀ t) + (p * α₁ t) * a := by
              ext a; dsimp only [M]; ring
            rw [heq]
            have hlin := (hasDerivAt_const x₀
              (p * α₀ t + β₀ t + β₁ t * y₀ + c₀ t)).add
              ((hasDerivAt_id x₀).const_mul (p * α₁ t))
            exact hlin.congr_deriv (by ring)
          exact hd.deriv
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte, zero_add, add_zero, hMx]; ring
      rw [hp1_S]
      simp only [z, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero, add_zero]; ring
    have hp2_dxy : pderiv 2 (dxy Q) z =
        (p * β₁ t + S z) * Real.exp (p * x₀ + y₀) := by
      rw [hdxy_Q]
      change pderiv 2 (fun v : Spacetime ↦ S v * E v + c₄f (v 0)) z = _
      rw [pderiv_add hd_SE hd_c4z,
        pderiv_mul (hS_cd.differentiable (by norm_num) z)
          ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z),
        pderiv_one_var (hc₄_cd.differentiable (by norm_num)) 0 2 z]
      have hE2 := congrFun (pderiv_expWave p 0).2.2 z
      rw [dy_eq_pderiv] at hE2; rw [hE2]
      have hp2_S : pderiv 2 S z = p * β₁ t := by
        dsimp only [S]
        rw [pderiv_add (((differentiableAt_const p).fun_mul hd_α1z).fun_add
              ((differentiableAt_const p).fun_mul hd_β1z))
            ((differentiableAt_const p).fun_mul (hM3.differentiable (by norm_num) z)),
          pderiv_add ((differentiableAt_const p).fun_mul hd_α1z)
            ((differentiableAt_const p).fun_mul hd_β1z),
          pderiv_const_mul p hd_α1z, pderiv_const_mul p hd_β1z,
          pderiv_const_mul p (hM3.differentiable (by norm_num) z),
          pderiv_one_var (hα₁_cd.differentiable (by norm_num)) 0 2 z,
          pderiv_one_var (hβ₁_cd.differentiable (by norm_num)) 0 2 z,
          pderiv_three_var (F := M) (hM_cd.of_le (by norm_num)) 2 z]
        have hMy : deriv (fun r ↦ M t x₀ r) y₀ = β₁ t := by
          have hd : HasDerivAt (fun r ↦ M t x₀ r) (β₁ t) y₀ := by
            have heq : (fun r ↦ M t x₀ r) =
                fun r ↦ (p * (α₀ t + α₁ t * x₀) + β₀ t + c₀ t) + β₁ t * r := by
              ext r; dsimp only [M]; ring
            rw [heq]
            have hlin := (hasDerivAt_const y₀
              (p * (α₀ t + α₁ t * x₀) + β₀ t + c₀ t)).add
              ((hasDerivAt_id y₀).const_mul (β₁ t))
            exact hlin.congr_deriv (by ring)
          exact hd.deriv
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte, zero_add, add_zero, hMy]; ring
      rw [hp2_S]
      simp only [z, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero, add_zero]; ring
    have hp1_Q : pderiv 1 Q z =
        (p * α₁ t + p * M t x₀ y₀) * Real.exp (p * x₀ + y₀) + deriv (fun r ↦ D t r y₀) x₀ := by
      change pderiv 1 (fun v : Spacetime ↦ M (v 0) (v 1) (v 2) * E v + D (v 0) (v 1) (v 2)) z = _
      rw [pderiv_add ((hM3.differentiable (by norm_num) z).fun_mul
            ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z))
          (hD3.differentiable (by norm_num) z),
        pderiv_mul (hM3.differentiable (by norm_num) z)
          ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z),
        pderiv_three_var (hM_cd.of_le (by norm_num)) 1 z,
        pderiv_three_var (hD_cd.of_le (by norm_num)) 1 z]
      have hE1 := congrFun (pderiv_expWave p 0).2.1 z
      rw [dx_eq_pderiv] at hE1; rw [hE1]
      have hMx : deriv (fun a ↦ M t a y₀) x₀ = p * α₁ t := by
        have hd : HasDerivAt (fun a ↦ M t a y₀) (p * α₁ t) x₀ := by
          have heq : (fun a ↦ M t a y₀) =
              fun a ↦ (p * α₀ t + β₀ t + β₁ t * y₀ + c₀ t) + (p * α₁ t) * a := by
            ext a; dsimp only [M]; ring
          rw [heq]
          have hlin := (hasDerivAt_const x₀
            (p * α₀ t + β₀ t + β₁ t * y₀ + c₀ t)).add
            ((hasDerivAt_id x₀).const_mul (p * α₁ t))
          exact hlin.congr_deriv (by ring)
        exact hd.deriv
      simp only [z, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero, add_zero, zero_add, hMx]; ring
    have hp2_Q : pderiv 2 Q z =
        (β₁ t + M t x₀ y₀) * Real.exp (p * x₀ + y₀) + deriv (fun r ↦ D t x₀ r) y₀ := by
      change pderiv 2 (fun v : Spacetime ↦ M (v 0) (v 1) (v 2) * E v + D (v 0) (v 1) (v 2)) z = _
      rw [pderiv_add ((hM3.differentiable (by norm_num) z).fun_mul
            ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z))
          (hD3.differentiable (by norm_num) z),
        pderiv_mul (hM3.differentiable (by norm_num) z)
          ((contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z),
        pderiv_three_var (hM_cd.of_le (by norm_num)) 2 z,
        pderiv_three_var (hD_cd.of_le (by norm_num)) 2 z]
      have hE2 := congrFun (pderiv_expWave p 0).2.2 z
      rw [dy_eq_pderiv] at hE2; rw [hE2]
      have hMy : deriv (fun r ↦ M t x₀ r) y₀ = β₁ t := by
        have hd : HasDerivAt (fun r ↦ M t x₀ r) (β₁ t) y₀ := by
          have heq : (fun r ↦ M t x₀ r) =
              fun r ↦ (p * (α₀ t + α₁ t * x₀) + β₀ t + c₀ t) + β₁ t * r := by
            ext r; dsimp only [M]; ring
          rw [heq]
          have hlin := (hasDerivAt_const y₀
            (p * (α₀ t + α₁ t * x₀) + β₀ t + c₀ t)).add
            ((hasDerivAt_id y₀).const_mul (β₁ t))
          exact hlin.congr_deriv (by ring)
        exact hd.deriv
      simp only [z, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero, add_zero, zero_add, hMy]; ring
    dsimp only [u] at hlin ⊢
    rw [linMainOp_def, hdt_dxy, hp0_dxy, jacobi_def, jacobi_def, dxy_expTestSol] at hlin
    have hdx_dxyu : dx (fun w : Spacetime ↦ p * expWave p 0 w) z =
        p ^ 2 * Real.exp (p * x₀ + y₀) := by
      change pderiv 1 (fun w : Spacetime ↦ p * expWave p 0 w) z = _
      have hdE := (contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z
      rw [pderiv_const_mul p hdE]
      have hE1 := congrFun (pderiv_expWave p 0).2.1 z
      rw [dx_eq_pderiv] at hE1; rw [hE1]
      simp [z, expWave]; ring
    have hdy_dxyu : dy (fun w : Spacetime ↦ p * expWave p 0 w) z =
        p * Real.exp (p * x₀ + y₀) := by
      change pderiv 2 (fun w : Spacetime ↦ p * expWave p 0 w) z = _
      have hdE := (contDiff_expWave p 0 (n := 2)).differentiable (by norm_num) z
      rw [pderiv_const_mul p hdE]
      have hE2 := congrFun (pderiv_expWave p 0).2.2 z
      rw [dy_eq_pderiv] at hE2; rw [hE2]
      simp [z, expWave]
    change _ - (pderiv 1 Q z * dy (fun w ↦ p * expWave p 0 w) z -
      pderiv 2 Q z * dx (fun w ↦ p * expWave p 0 w) z) -
      (dx u z * pderiv 2 (dxy Q) z - dy u z * pderiv 1 (dxy Q) z) = 0 at hlin
    rw [hp1_Q, hp2_Q, hdx_dxyu, hdy_dxyu, congrFun (pderiv_expTestSol p 0).2.1 z,
      congrFun (pderiv_expTestSol p 0).2.2 z, hp1_dxy, hp2_dxy] at hlin
    simp only [z, expWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero, add_zero] at hlin
    have hfactor : Real.exp (p * x₀ + y₀) *
        (p * (deriv α₁ t + deriv β₁ t + deriv c₀ t + deriv β₀ t + deriv β₁ t * y₀ -
              deriv (fun r ↦ D t r y₀) x₀) +
         p ^ 2 * (deriv α₀ t + deriv α₁ t * x₀ + deriv (fun r ↦ D t x₀ r) y₀)) = 0 := by
      convert hlin using 1; ring
    exact (mul_eq_zero.mp hfactor).resolve_left (Real.exp_ne_zero _)
  -- Extract the `p` and `p ^ 2` coefficient equations from `p = 1` and `p = -1`.
  have hB_eq : ∀ t x₀ y₀, deriv α₀ t + deriv α₁ t * x₀ + deriv (fun r ↦ D t x₀ r) y₀ = 0 :=
    fun t x₀ y₀ ↦ by
      have hp := hs0_spatial 1 t x₀ y₀; have hm := hs0_spatial (-1) t x₀ y₀; linarith
  have hA_eq : ∀ t x₀ y₀, deriv α₁ t + deriv β₁ t + deriv c₀ t + deriv β₀ t +
      deriv β₁ t * y₀ - deriv (fun r ↦ D t r y₀) x₀ = 0 := fun t x₀ y₀ ↦ by
    have hp := hs0_spatial 1 t x₀ y₀; have hm := hs0_spatial (-1) t x₀ y₀; linarith
  -- Integrate `D` in `y₀` and `x₀` and determine `α₁'(t)`, `β₁'(t)`, `c₀'(t)`, and `b'(t)`.
  have hDy_eq : ∀ t x₀ y₀, deriv (fun r ↦ D t x₀ r) y₀ = -deriv α₀ t - deriv α₁ t * x₀ :=
    fun t x₀ y₀ ↦ by linarith [hB_eq t x₀ y₀]
  have hα₁_d : ∀ t, deriv α₁ t = -c₄f 0 := fun t ↦ by
    have hxy := hDxy_eq t 0 0
    have heq : (fun r ↦ deriv (fun s ↦ D t r s) 0) = fun r ↦ -deriv α₀ t - deriv α₁ t * r :=
      funext fun r ↦ hDy_eq t r 0
    rw [heq] at hxy
    have hd : HasDerivAt (fun r ↦ -deriv α₀ t - deriv α₁ t * r) (-deriv α₁ t) 0 := by
      have hm : HasDerivAt (fun r : ℝ ↦ deriv α₁ t * r) (deriv α₁ t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (deriv α₁ t)
      convert (hasDerivAt_const (0 : ℝ) (-deriv α₀ t)).sub hm using 1; ring
    rw [hd.deriv, real_eq_const_of_deriv_zero (hc₄_cd.differentiable (by norm_num)) hc4_d t] at hxy
    linarith
  have hβ₁_d : ∀ t, deriv β₁ t = c₄f 0 := fun t ↦ by
    have hA1 := hA_eq t 0 1; have hA0 := hA_eq t 0 0
    have hD10 : deriv (fun r ↦ D t r 1) 0 - deriv (fun r ↦ D t r 0) 0 = c₄f 0 := by
      let Dx (y : ℝ) := deriv (fun r ↦ D t r y) 0
      have hDx_cd : ContDiff ℝ 3 Dx :=
        (contDiff_partial_three1 hD_cd).comp
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have hd1 : ∀ y, deriv Dx y = c₄f 0 := fun y ↦ by
        have hcomm := comm_deriv_two_var (F := fun a b ↦ D t a b)
          ((hD_cd.of_le (by norm_num)).comp (contDiff_const.prodMk
            (contDiff_fst.prodMk contDiff_snd))) 0 y
        change deriv (fun s ↦ deriv (fun r ↦ D t r s) 0) y = _
        rw [hcomm, hDxy_eq t 0 y,
          real_eq_const_of_deriv_zero (hc₄_cd.differentiable (by norm_num)) hc4_d t]
      have haff := real_eq_affine_of_deriv_const (hDx_cd.differentiable (by norm_num)) hd1 1
      dsimp only [Dx] at haff; linarith
    linarith
  have hc₀_d : ∀ t, deriv c₀ t = 0 := fun t ↦ by
    have hA := h_eqA t 0 0
    have heqC : (fun q ↦ deriv (fun s ↦ symBase Φ q 0 0 s) 0) = c₀ := funext fun q ↦ by
      rw [hC_eq q 0 0]
    have hα_comm := comm_deriv_two_var (hα_cd.of_le (by norm_num)) t 0
    have hβ_comm := comm_deriv_two_var (hβ_cd.of_le (by norm_num)) t 0
    rw [heqC, hα_comm, hβ_comm] at hA
    change deriv α₁ t + deriv β₁ t + deriv c₀ t = 0 at hA
    rw [hα₁_d t, hβ₁_d t] at hA; linarith
  have hc₀_const : ∀ t, c₀ t = c₀ 0 := fun t ↦
    real_eq_const_of_deriv_zero (hc₀_cd.differentiable (by norm_num)) hc₀_d t
  have hα₁_aff : ∀ t, α₁ t = α₁ 0 - c₄f 0 * t := fun t ↦ by
    have h := real_eq_affine_of_deriv_const (hα₁_cd.differentiable (by norm_num)) hα₁_d t
    linarith
  have hβ₁_aff : ∀ t, β₁ t = β₁ 0 + c₄f 0 * t := fun t ↦ by
    have h := real_eq_affine_of_deriv_const (hβ₁_cd.differentiable (by norm_num)) hβ₁_d t
    linarith
  have hb_aff : ∀ t, b t = b 0 + (α₁ 0 + β₁ 0 + c₀ 0) * t := fun t ↦ by
    have hd : ∀ q, deriv b q = α₁ 0 + β₁ 0 + c₀ 0 := fun q ↦ by
      rw [hb_deriv q]
      change α₁ q + β₁ q + c₀ q = _
      rw [hα₁_aff q, hβ₁_aff q, hc₀_const q]; ring
    exact real_eq_affine_of_deriv_const (hb_cd.differentiable (by norm_num)) hd t
  have hD_eq : ∀ t x y, D t x y = D t 0 0 + deriv β₀ t * x - deriv α₀ t * y + c₄f 0 * x * y :=
    fun t x y ↦ by
      have hy_diff : Differentiable ℝ (fun r ↦ D t x r) :=
        (hD_cd.differentiable (by norm_num)).comp
          ((differentiable_const t).prodMk ((differentiable_const x).prodMk differentiable_id))
      have hx_diff : Differentiable ℝ (fun r ↦ D t r 0) :=
        (hD_cd.differentiable (by norm_num)).comp
          ((differentiable_const t).prodMk (differentiable_id.prodMk (differentiable_const 0)))
      have hy := real_eq_affine_of_deriv_const hy_diff (fun r ↦ by rw [hDy_eq t x r, hα₁_d t]) y
      have hx := real_eq_affine_of_deriv_const hx_diff (fun r ↦ by
        have h0 := hA_eq t r 0; rw [hα₁_d t, hβ₁_d t, hc₀_d t] at h0; linarith) x
      linarith
  -- Assemble the exact linear combination of `symPhi1`..`symPhi8`.
  refine ⟨-(α₁ 0 + β₁ 0 + c₀ 0), -b 0, -(α₁ 0 - β₁ 0) / 2, c₄f 0, -(α₁ 0 + β₁ 0) / 2, ?_⟩
  intro ξ
  have hA₁_d : deriv (fun t ↦ -α₀ t) (ξ 0) = -deriv α₀ (ξ 0) :=
    ((hα₀_cd.differentiable (by norm_num) (ξ 0)).hasDerivAt.neg).deriv
  have hA₂_d : deriv (fun t ↦ -β₀ t) (ξ 0) = -deriv β₀ (ξ 0) :=
    ((hβ₀_cd.differentiable (by norm_num) (ξ 0)).hasDerivAt.neg).deriv
  rw [contactSymmetry_fiber_affine hΦ hSym, hϕ_lin, hC_eq, hα_eq, hβ_eq]
  change b (ξ 0) * ξ 4 + (α₀ (ξ 0) + α₁ (ξ 0) * ξ 1) * ξ 5 + (β₀ (ξ 0) + β₁ (ξ 0) * ξ 2) * ξ 6 +
      (c₀ (ξ 0) * ξ 3 + D (ξ 0) (ξ 1) (ξ 2)) = _
  rw [hD_eq, hc₀_const, hα₁_aff, hβ₁_aff, hb_aff,
    symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def,
    symPhi6_def, symPhi7_def, symPhi8_def, hA₁_d, hA₂_d]
  dsimp only [b, α, β, α₀, β₀, D]; ring

/-! ### 4. Public Classification & Characterization Theorems (Proposition 3) -/

/-- **Proposition 3 (`C^4` constructive completeness)**: Every `C^4` infinitesimal contact
symmetry `\Phi : Jet1 → ℝ` of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` decomposes into
`symPhi1`..`symPhi8` with `C^3` functions `A₁, A₂` and a `C^4` function `A₃`. -/
theorem contactSymmetry_classification_c4 {Φ : Jet1 → ℝ}
    (hΦ : ContDiff ℝ 4 Φ) (hSym : IsContactSymmetry Φ) :
    ∃ (c₁ c₂ c₃ c₄ c₅ : ℝ) (A₁ A₂ A₃ : ℝ → ℝ),
      ContDiff ℝ 3 A₁ ∧ ContDiff ℝ 3 A₂ ∧ ContDiff ℝ 4 A₃ ∧
      ∀ ξ : Jet1, Φ ξ =
        c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
          symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ := by
  rcases contactSymmetry_normal_form hΦ hSym with ⟨c₁, c₂, c₃, c₄, c₅, hEq⟩
  refine ⟨c₁, c₂, c₃, c₄, c₅,
    fun t ↦ -symAlpha Φ t 0, fun t ↦ -symBeta Φ t 0, fun t ↦ symBase Φ t 0 0 0,
    ((contDiff_symAlpha hΦ (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).neg,
    ((contDiff_symBeta hΦ (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).neg,
    (contDiff_symBase hΦ).comp
      (contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))), hEq⟩

/-- **Proposition 3 (`C^5` constructive completeness)**: Every `C^5` infinitesimal contact
symmetry decomposes into `symPhi1`..`symPhi8` with `C^4` functions `A₁, A₂` and a `C^5`
function `A₃`. -/
theorem contactSymmetry_classification_c5 {Φ : Jet1 → ℝ}
    (hΦ : ContDiff ℝ 5 Φ) (hSym : IsContactSymmetry Φ) :
    ∃ (c₁ c₂ c₃ c₄ c₅ : ℝ) (A₁ A₂ A₃ : ℝ → ℝ),
      ContDiff ℝ 4 A₁ ∧ ContDiff ℝ 4 A₂ ∧ ContDiff ℝ 5 A₃ ∧
      ∀ ξ : Jet1, Φ ξ =
        c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
          symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ := by
  rcases contactSymmetry_normal_form (hΦ.of_le (by norm_num)) hSym with ⟨c₁, c₂, c₃, c₄, c₅, hEq⟩
  refine ⟨c₁, c₂, c₃, c₄, c₅,
    fun t ↦ -symAlpha Φ t 0, fun t ↦ -symBeta Φ t 0, fun t ↦ symBase Φ t 0 0 0,
    ((contDiff_symAlpha hΦ (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).neg,
    ((contDiff_symBeta hΦ (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).neg,
    (contDiff_symBase hΦ).comp
      (contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))), hEq⟩

/-- **Proposition 3 (`C^5` iff characterization)**: A `C^5` jet function `\Phi : Jet1 → ℝ` is an
infinitesimal contact symmetry of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` iff it is a linear
combination of `symPhi1`..`symPhi8` for `C^4` functions `A₁, A₂` and a `C^5` function `A₃`. -/
theorem isContactSymmetry_iff_generators_c5 {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 5 Φ) :
    IsContactSymmetry Φ ↔
      ∃ (c₁ c₂ c₃ c₄ c₅ : ℝ) (A₁ A₂ A₃ : ℝ → ℝ),
        ContDiff ℝ 4 A₁ ∧ ContDiff ℝ 4 A₂ ∧ ContDiff ℝ 5 A₃ ∧
        ∀ ξ : Jet1, Φ ξ =
          c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
            symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ := by
  refine ⟨contactSymmetry_classification_c5 hΦ, ?_⟩
  rintro ⟨c₁, c₂, c₃, c₄, c₅, A₁, A₂, A₃, hA₁, hA₂, hA₃, hEq⟩
  exact isContactSymmetry_of_eq_generators hA₁ hA₂ (hA₃.of_le (by norm_num)) hEq

/-- **Proposition 3 (`C^∞` constructive completeness)**: Every smooth (`C^∞`) infinitesimal contact
symmetry `\Phi : Jet1 → ℝ` decomposes into `symPhi1`..`symPhi8` with smooth functions
`A₁, A₂, A₃ : ℝ → ℝ`. -/
theorem contactSymmetry_classification_smooth {Φ : Jet1 → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hSym : IsContactSymmetry Φ) :
    ∃ (c₁ c₂ c₃ c₄ c₅ : ℝ) (A₁ A₂ A₃ : ℝ → ℝ),
      ContDiff ℝ ∞ A₁ ∧ ContDiff ℝ ∞ A₂ ∧ ContDiff ℝ ∞ A₃ ∧
      ∀ ξ : Jet1, Φ ξ =
        c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
          symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ := by
  rcases contactSymmetry_normal_form (hΦ.of_le (by simp)) hSym with ⟨c₁, c₂, c₃, c₄, c₅, hEq⟩
  refine ⟨c₁, c₂, c₃, c₄, c₅,
    fun t ↦ -symAlpha Φ t 0, fun t ↦ -symBeta Φ t 0, fun t ↦ symBase Φ t 0 0 0,
    ((contDiff_symAlpha hΦ (by simp)).comp (contDiff_id.prodMk contDiff_const)).neg,
    ((contDiff_symBeta hΦ (by simp)).comp (contDiff_id.prodMk contDiff_const)).neg,
    (contDiff_symBase hΦ).comp
      (contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))), hEq⟩

/-- **Proposition 3 (`C^∞` iff characterization)**: A smooth jet function `\Phi : Jet1 → ℝ` is an
infinitesimal contact symmetry of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` iff it is a linear
combination of `symPhi1`..`symPhi8` for smooth functions `A₁, A₂, A₃ : ℝ → ℝ`. -/
theorem isContactSymmetry_iff_generators {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    IsContactSymmetry Φ ↔
      ∃ (c₁ c₂ c₃ c₄ c₅ : ℝ) (A₁ A₂ A₃ : ℝ → ℝ),
        ContDiff ℝ ∞ A₁ ∧ ContDiff ℝ ∞ A₂ ∧ ContDiff ℝ ∞ A₃ ∧
        ∀ ξ : Jet1, Φ ξ =
          c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
            symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ := by
  refine ⟨contactSymmetry_classification_smooth hΦ, ?_⟩
  rintro ⟨c₁, c₂, c₃, c₄, c₅, A₁, A₂, A₃, hA₁, hA₂, hA₃, hEq⟩
  exact isContactSymmetry_of_eq_generators
    (hA₁.of_le (by simp)) (hA₂.of_le (by simp)) (hA₃.of_le (by simp)) hEq

end EulerVorticity
end Papers.arxiv_2507_22578
end
