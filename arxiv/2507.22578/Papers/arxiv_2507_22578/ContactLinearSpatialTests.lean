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

public import Papers.arxiv_2507_22578.ContactNormalForm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear Spatial Polynomial Reduction of Infinitesimal Contact Symmetries

Starting from `symBase_linear_in_u` (`\phi_0(t, x, y, u) = C(t, x, y) u + D(t, x, y)`), this
module establishes coordinate partial-derivative and ODE integration helpers for the reduced
coefficient functions and evaluates `\ell_F(\Phi[u]) = 0` on linear spatial test solutions
`u(t, x, y) = r (x - x_0)` and `u(t, x, y) = r (y - y_0)` to prove
`symBase_linear_spatial_tests`:
* `C_{yy} = 0` and `C_{xx} = 0`,
* `D_{xyy} = C_{ty}` and `D_{xyx} = -C_{tx}`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.diffAt_coord''`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_coord''`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_symB`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_symAlpha`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_symBeta`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_symBase`
* `Papers.arxiv_2507_22578.EulerVorticity.real_eq_const_of_deriv_zero`
* `Papers.arxiv_2507_22578.EulerVorticity.real_eq_affine_of_deriv2_zero`
* `Papers.arxiv_2507_22578.EulerVorticity.real_eq_quadratic_of_deriv2_const`
* `Papers.arxiv_2507_22578.EulerVorticity.pderiv_one_var`
* `Papers.arxiv_2507_22578.EulerVorticity.pderiv_two_var`
* `Papers.arxiv_2507_22578.EulerVorticity.pderiv_three_var`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_partial_three0`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_partial_three1`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_partial_three2`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_partial_two0`
* `Papers.arxiv_2507_22578.EulerVorticity.contDiff_partial_two1`
* `Papers.arxiv_2507_22578.EulerVorticity.dxy_three_var`
* `Papers.arxiv_2507_22578.EulerVorticity.isMainEqSolutionOn_const_dxy`
* `Papers.arxiv_2507_22578.EulerVorticity.symBase_linear_spatial_tests`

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

/-! ### 1. Differentiability and Integration Helpers for Reduced Coefficient Functions -/

theorem diffAt_coord'' (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

theorem contDiff_coord'' {n : ℕ∞ω} (i : Fin 3) :
    ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

theorem contDiff_symB {Φ : Jet1 → ℝ} {n m : ℕ∞ω} (hΦ : ContDiff ℝ n Φ)
    (hm : m + 1 ≤ n) : ContDiff ℝ m (symB Φ) := by
  have h4 : ContDiff ℝ m (jpderiv 4 Φ) := contDiff_jpderiv hΦ hm
  have hline : ContDiff ℝ m (fun t : ℝ ↦ (![t, 0, 0, 0, 0, 0, 0] : Jet1)) := by
    rw [contDiff_pi]; intro k
    fin_cases k
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  exact h4.comp hline

theorem contDiff_symAlpha {Φ : Jet1 → ℝ} {n m : ℕ∞ω} (hΦ : ContDiff ℝ n Φ)
    (hm : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ symAlpha Φ p.1 p.2) := by
  have h5 : ContDiff ℝ m (jpderiv 5 Φ) := contDiff_jpderiv hΦ hm
  have hline : ContDiff ℝ m (fun p : ℝ × ℝ ↦ (![p.1, p.2, 0, 0, 0, 0, 0] : Jet1)) := by
    rw [contDiff_pi]; intro k
    fin_cases k <;> simp [contDiff_fst, contDiff_snd, contDiff_const]
  exact h5.comp hline

theorem contDiff_symBeta {Φ : Jet1 → ℝ} {n m : ℕ∞ω} (hΦ : ContDiff ℝ n Φ)
    (hm : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ symBeta Φ p.1 p.2) := by
  have h6 : ContDiff ℝ m (jpderiv 6 Φ) := contDiff_jpderiv hΦ hm
  have hline : ContDiff ℝ m (fun p : ℝ × ℝ ↦ (![p.1, 0, p.2, 0, 0, 0, 0] : Jet1)) := by
    rw [contDiff_pi]; intro k
    fin_cases k <;> simp [contDiff_fst, contDiff_snd, contDiff_const]
  exact h6.comp hline

theorem contDiff_symBase {Φ : Jet1 → ℝ} {n : ℕ∞ω} (hΦ : ContDiff ℝ n Φ) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ × ℝ ↦ symBase Φ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hline : ContDiff ℝ n
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ (![q.1, q.2.1, q.2.2.1, q.2.2.2, 0, 0, 0] : Jet1)) := by
    rw [contDiff_pi]; intro k
    fin_cases k
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    · exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  exact hΦ.comp hline

theorem real_eq_const_of_deriv_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : ∀ x, deriv f x = 0) (x : ℝ) : f x = f 0 := by
  have h := real_eq_affine_of_deriv_const hf hd x
  linarith

theorem real_eq_affine_of_deriv2_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hd2 : ∀ x, deriv (deriv f) x = 0) (x : ℝ) : f x = f 0 + deriv f 0 * x := by
  have hdf : Differentiable ℝ (deriv f) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hd1 : ∀ s, deriv f s = deriv f 0 := fun s ↦ real_eq_const_of_deriv_zero hdf hd2 s
  exact real_eq_affine_of_deriv_const (hf.differentiable (by norm_num)) hd1 x

theorem real_eq_quadratic_of_deriv2_const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {c : ℝ}
    (hd2 : ∀ x, deriv (deriv f) x = c) (x : ℝ) :
    f x = f 0 + deriv f 0 * x + (c / 2) * x ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ f s - (c / 2) * s ^ 2
  have hg : ContDiff ℝ 2 g := hf.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hd_g : ∀ s, deriv g s = deriv f s - c * s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (c / 2) * r ^ 2) (c * s) s := by
      have hm : HasDerivAt (fun r : ℝ ↦ r * r) (2 * s) s :=
        ((hasDerivAt_id s).mul (hasDerivAt_id s)).congr_deriv
          (show 1 * id s + id s * 1 = 2 * s by dsimp; ring)
      have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
        simpa only [sq] using hm
      convert hp.const_mul (c / 2) using 1; ring
    have h2 : HasDerivAt g (deriv f s - c * s) s :=
      ((hf.differentiable (by norm_num) s).hasDerivAt).sub h1
    exact h2.deriv
  have hd2_g : ∀ s, deriv (deriv g) s = 0 := fun s ↦ by
    have heq : deriv g = fun r ↦ deriv f r - c * r := funext hd_g
    have hdf : DifferentiableAt ℝ (deriv f) s :=
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero s
    have hlin : HasDerivAt (fun r : ℝ ↦ c * r) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have hsub : deriv (fun r ↦ deriv f r - c * r) s = deriv (deriv f) s - c :=
      (hdf.hasDerivAt.sub hlin).deriv
    rw [heq, hsub, hd2 s, sub_self]
  have haff := real_eq_affine_of_deriv2_zero hg hd2_g x
  have hg0 : g 0 = f 0 := by simp [g]
  have hdg0 : deriv g 0 = deriv f 0 := by simp [hd_g 0]
  change g x = g 0 + deriv g 0 * x at haff
  rw [hg0, hdg0] at haff
  dsimp only [g] at haff
  linarith

private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl
private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

theorem hasFDerivAt_coord'' (k : Fin 3) (w : Spacetime) :
    HasFDerivAt (fun v : Spacetime ↦ v k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) w :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt

theorem pderiv_one_var {g : ℝ → ℝ} (hg : Differentiable ℝ g) (k i : Fin 3) (w : Spacetime) :
    pderiv i (fun v : Spacetime ↦ g (v k)) w = if k = i then deriv g (w k) else 0 := by
  have h : HasFDerivAt (fun v : Spacetime ↦ g (v k))
      ((deriv g (w k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) w :=
    (hg (w k)).hasDerivAt.comp_hasFDerivAt w (hasFDerivAt_coord'' k w)
  change fderiv ℝ (fun v : Spacetime ↦ g (v k)) w (basisVec i) = _
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, basisVec_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem pderiv_two_var {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (k₁ k₂ i : Fin 3) (hk : k₁ ≠ k₂) (w : Spacetime) :
    pderiv i (fun v : Spacetime ↦ F (v k₁) (v k₂)) w =
      (if k₁ = i then deriv (fun s ↦ F s (w k₂)) (w k₁) else 0) +
      (if k₂ = i then deriv (fun s ↦ F (w k₁) s) (w k₂) else 0) := by
  have hp : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (w k₁, w k₂) :=
    hF.contDiffAt.differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun v : Spacetime ↦ (v k₁, v k₂))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k₁).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k₂)) w :=
    (hasFDerivAt_coord'' k₁ w).prodMk (hasFDerivAt_coord'' k₂ w)
  have hcomp : HasFDerivAt (fun v : Spacetime ↦ F (v k₁) (v k₂))
      ((fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (w k₁, w k₂)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k₁).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k₂))) w :=
    HasFDerivAt.comp (g := fun p : ℝ × ℝ ↦ F p.1 p.2) w hp.hasFDerivAt hc
  have hd1 : deriv (fun s ↦ F s (w k₂)) (w k₁) = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (w k₁, w k₂) (1, 0) := by
    have hline : HasDerivAt (fun s ↦ (s, w k₂)) (1, 0) (w k₁) :=
      (hasDerivAt_id (w k₁)).prodMk (hasDerivAt_const (x := w k₁) (w k₂))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w k₁) hline).deriv
  have hd2 : deriv (fun s ↦ F (w k₁) s) (w k₂) = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (w k₁, w k₂) (0, 1) := by
    have hline : HasDerivAt (fun s ↦ (w k₁, s)) (0, 1) (w k₂) :=
      (hasDerivAt_const (x := w k₂) (w k₁)).prodMk (hasDerivAt_id (w k₂))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w k₂) hline).deriv
  have hvec : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k₁).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k₂)) (basisVec i) =
      (if k₁ = i then (1 : ℝ) else 0) • (1, 0) +
      (if k₂ = i then (1 : ℝ) else 0) • (0, 1) := by
    ext <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases i <;> simp [basisVec_apply]
  change fderiv ℝ (fun v : Spacetime ↦ F (v k₁) (v k₂)) w (basisVec i) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, hd1, hd2]
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, one_mul, add_zero, zero_add] at hk ⊢

theorem pderiv_three_var {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    (i : Fin 3) (w : Spacetime) :
    pderiv i (fun v : Spacetime ↦ F (v 0) (v 1) (v 2)) w =
      (if (0 : Fin 3) = i then deriv (fun s ↦ F s (w 1) (w 2)) (w 0) else 0) +
      (if (1 : Fin 3) = i then deriv (fun s ↦ F (w 0) s (w 2)) (w 1) else 0) +
      (if (2 : Fin 3) = i then deriv (fun s ↦ F (w 0) (w 1) s) (w 2) else 0) := by
  let q₀ : ℝ × ℝ × ℝ := (w 0, w 1, w 2)
  have hp : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) q₀ :=
    hF.contDiffAt.differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun v : Spacetime ↦ (v 0, v 1, v 2))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).prod
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2))) w :=
    (hasFDerivAt_coord'' 0 w).prodMk
      ((hasFDerivAt_coord'' 1 w).prodMk (hasFDerivAt_coord'' 2 w))
  have hcomp : HasFDerivAt (fun v : Spacetime ↦ F (v 0) (v 1) (v 2))
      ((fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) q₀).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).prod
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).prod
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)))) w :=
    HasFDerivAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) w hp.hasFDerivAt hc
  have hd0 : deriv (fun s ↦ F s (w 1) (w 2)) (w 0) =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) q₀ (1, 0, 0) := by
    have hline : HasDerivAt (fun s ↦ (s, w 1, w 2)) (1, 0, 0) (w 0) :=
      (hasDerivAt_id (w 0)).prodMk
        ((hasDerivAt_const (x := w 0) (w 1)).prodMk (hasDerivAt_const (x := w 0) (w 2)))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w 0) hline).deriv
  have hd1 : deriv (fun s ↦ F (w 0) s (w 2)) (w 1) =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) q₀ (0, 1, 0) := by
    have hline : HasDerivAt (fun s ↦ (w 0, s, w 2)) (0, 1, 0) (w 1) :=
      (hasDerivAt_const (x := w 1) (w 0)).prodMk
        ((hasDerivAt_id (w 1)).prodMk (hasDerivAt_const (x := w 1) (w 2)))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w 1) hline).deriv
  have hd2 : deriv (fun s ↦ F (w 0) (w 1) s) (w 2) =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) q₀ (0, 0, 1) := by
    have hline : HasDerivAt (fun s ↦ (w 0, w 1, s)) (0, 0, 1) (w 2) :=
      (hasDerivAt_const (x := w 2) (w 0)).prodMk
        ((hasDerivAt_const (x := w 2) (w 1)).prodMk (hasDerivAt_id (w 2)))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w 2) hline).deriv
  have hvec : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2))) (basisVec i) =
      (if (0 : Fin 3) = i then (1 : ℝ) else 0) • (1, 0, 0) +
      (if (1 : Fin 3) = i then (1 : ℝ) else 0) • (0, 1, 0) +
      (if (2 : Fin 3) = i then (1 : ℝ) else 0) • (0, 0, 1) := by
    ext <;> fin_cases i <;> simp [basisVec_apply]
  change fderiv ℝ (fun v : Spacetime ↦ F (v 0) (v 1) (v 2)) w (basisVec i) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_add, map_add,
    map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hd0, hd1, hd2]
  fin_cases i <;> simp

theorem contDiff_partial_three0 {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) :
    ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F s p.2.1 p.2.2) p.1) := by
  have hf : ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) p (1, 0, 0)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F s p.2.1 p.2.2) p.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) p (1, 0, 0) := by
    ext p; have hp := hF.differentiable (by norm_num) p
    have hline : HasDerivAt (fun s ↦ (s, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const (x := p.1) p.2.1).prodMk (hasDerivAt_const (x := p.1) p.2.2))
    exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  rwa [heq]

theorem contDiff_partial_three1 {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) :
    ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F p.1 s p.2.2) p.2.1) := by
  have hf : ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) p (0, 1, 0)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F p.1 s p.2.2) p.2.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) p (0, 1, 0) := by
    ext p; have hp := hF.differentiable (by norm_num) p
    have hline : HasDerivAt (fun s ↦ (p.1, s, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const (x := p.2.1) p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const (x := p.2.1) p.2.2))
    exact (hp.hasFDerivAt.comp_hasDerivAt p.2.1 hline).deriv
  rwa [heq]

theorem contDiff_partial_three2 {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) :
    ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F p.1 p.2.1 s) p.2.2) := by
  have hf : ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) p (0, 0, 1)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F p.1 p.2.1 s) p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) p (0, 0, 1) := by
    ext p; have hp := hF.differentiable (by norm_num) p
    have hline : HasDerivAt (fun s ↦ (p.1, p.2.1, s)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const (x := p.2.2) p.1).prodMk
        ((hasDerivAt_const (x := p.2.2) p.2.1).prodMk (hasDerivAt_id p.2.2))
    exact (hp.hasFDerivAt.comp_hasDerivAt p.2.2 hline).deriv
  rwa [heq]

theorem contDiff_partial_two0 {F : ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F s p.2) p.1) := by
  have hf : ContDiff ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) p (1, 0)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F s p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) p (1, 0) := by
    ext p; have hp := hF.differentiable (by norm_num) p
    have hline : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const (x := p.1) p.2)
    exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  rwa [heq]

theorem contDiff_partial_two1 {F : ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F p.1 s) p.2) := by
  have hf : ContDiff ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) p (0, 1)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F p.1 s) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) p (0, 1) := by
    ext p; have hp := hF.differentiable (by norm_num) p
    have hline : HasDerivAt (fun s ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const (x := p.2) p.1).prodMk (hasDerivAt_id p.2)
    exact (hp.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
  rwa [heq]

theorem dxy_three_var {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) (w : Spacetime) :
    dxy (fun v : Spacetime ↦ F (v 0) (v 1) (v 2)) w =
      deriv (fun r ↦ deriv (fun s ↦ F (w 0) r s) (w 2)) (w 1) := by
  let Fy (t x y : ℝ) := deriv (fun s ↦ F t x s) y
  have hFy_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ Fy p.1 p.2.1 p.2.2) :=
    contDiff_partial_three2 hF
  have hy_eq : dy (fun v : Spacetime ↦ F (v 0) (v 1) (v 2)) =
      fun v : Spacetime ↦ Fy (v 0) (v 1) (v 2) := by
    ext v; change pderiv 2 (fun v : Spacetime ↦ F (v 0) (v 1) (v 2)) v = _
    rw [pderiv_three_var (hF.of_le (by norm_num)) 2 v]; simp [Fy]
  rw [dxy_def, hy_eq]
  change pderiv 1 (fun v : Spacetime ↦ Fy (v 0) (v 1) (v 2)) w = _
  rw [pderiv_three_var (F := Fy) hFy_cd 1 w]
  simp [Fy]

theorem isMainEqSolutionOn_const_dxy {u : Spacetime → ℝ} (c : ℝ)
    (hu : ContDiff ℝ 4 u) (hdxy : ∀ w, dxy u w = c) :
    IsMainEqSolutionOn Set.univ u := by
  refine isMainEqSolutionOn_iff.mpr ⟨isOpen_univ, hu.contDiffOn, fun w _ ↦ ?_⟩
  have hdt_dxy : dxy (dt u) w = 0 := by
    rw [← dt_dxy_eq_dxy_dt (hu.contDiffAt.of_le (by norm_num)),
      show dxy u = fun _ ↦ c from funext hdxy]
    exact pderiv_const c
  rw [mainEqOp_def, hdt_dxy, jacobi_def, show dxy u = fun _ ↦ c from funext hdxy]
  simp [pderiv_const]

/-! ### 2. Linear Spatial Polynomial Test Reduction -/

/-- Step 1 of the polynomial test hierarchy: testing `u(w) = r * (w 1 - x₀)` and
`u(w) = r * (w 2 - y₀)` (`dxy u = 0`) eliminates pure `x²` and `y²` dependence in `C` and links
`D_xyy, D_xyx` to `C_ty, -C_tx`. -/
theorem symBase_linear_spatial_tests {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) :
    let C : ℝ → ℝ → ℝ → ℝ := fun t x y ↦ deriv (fun s ↦ symBase Φ t x y s) 0
    let D : ℝ → ℝ → ℝ → ℝ := fun t x y ↦ symBase Φ t x y 0
    let D_xy : ℝ → ℝ → ℝ → ℝ := fun t x y ↦ deriv (fun r ↦ deriv (fun s ↦ D t r s) y) x
    (∀ t x y, deriv (fun r ↦ deriv (fun s ↦ C t x s) r) y = 0) ∧
    (∀ t x y, deriv (fun r ↦ deriv (fun s ↦ C t s y) r) x = 0) ∧
    (∀ t x y, deriv (fun r ↦ D_xy t x r) y = deriv (fun q ↦ deriv (fun s ↦ C q x s) y) t) ∧
    (∀ t x y, deriv (fun r ↦ D_xy t r y) x = -deriv (fun q ↦ deriv (fun s ↦ C q s y) x) t) := by
  intro C D D_xy
  rcases symBase_linear_in_u hΦ hSym with ⟨hϕ_lin, hD_txy, _⟩
  let α := symAlpha Φ
  let β := symBeta Φ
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
  have hCx_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ C_x p.1 p.2.1 p.2.2) :=
    contDiff_partial_three1 hC_cd
  have hCy_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ C_y p.1 p.2.1 p.2.2) :=
    contDiff_partial_three2 hC_cd
  have hCxy_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ C_xy p.1 p.2.1 p.2.2) :=
    contDiff_partial_three1 hCy_cd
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
  -- Test 1: `u(w) = r * (w 1 - x₀)` at `![t, x₀, y₀]`
  have htest1 : ∀ t x₀ y₀ r : ℝ,
      deriv (fun q ↦ C_y q x₀ y₀) t * r -
      r * (deriv (fun s ↦ C_y t x₀ s) y₀ * r + deriv (fun s ↦ D_xy t x₀ s) y₀) = 0 := by
    intro t x₀ y₀ r
    let ux : Spacetime → ℝ := fun w ↦ r * (w 1 - x₀)
    have hux_cd : ContDiff ℝ 4 ux :=
      contDiff_const.mul ((contDiff_coord'' 1).sub contDiff_const)
    have hdux_t : dt ux = fun _ ↦ 0 := by
      ext w; change pderiv 0 (fun w : Spacetime ↦ r * (w 1 - x₀)) w = 0
      rw [pderiv_const_mul r ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀), pderiv_coord, pderiv_const x₀]
      norm_num
    have hdux_x : dx ux = fun _ ↦ r := by
      ext w; change pderiv 1 (fun w : Spacetime ↦ r * (w 1 - x₀)) w = r
      rw [pderiv_const_mul r ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀), pderiv_coord, pderiv_const x₀]
      norm_num
    have hdux_y : dy ux = fun _ ↦ 0 := by
      ext w; change pderiv 2 (fun w : Spacetime ↦ r * (w 1 - x₀)) w = 0
      rw [pderiv_const_mul r ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x₀)),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x₀), pderiv_coord, pderiv_const x₀]
      norm_num
    have hdxy_ux : ∀ w, dxy ux w = 0 := fun w ↦ by
      rw [dxy_def, hdux_y]; change pderiv 1 (fun _ : Spacetime ↦ (0 : ℝ)) w = 0
      rw [pderiv_const (0 : ℝ)]
    have hlin := (isContactSymmetry_iff Φ).mp hSym Set.univ ux
      (isMainEqSolutionOn_const_dxy 0 hux_cd hdxy_ux) ![t, x₀, y₀] (mem_univ _)
    have hq_eq : evalJet1 Φ ux = fun w : Spacetime ↦
        α (w 0) (w 1) * r + C (w 0) (w 1) (w 2) * ux w + D (w 0) (w 1) (w 2) := by
      ext w; rw [evalJet1_def, contactSymmetry_fiber_affine hΦ hSym, jet1Lift_def,
        hdux_t, hdux_x, hdux_y]
      dsimp only [ux, α, C, D]; rw [hϕ_lin]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hdxy_q : dxy (evalJet1 Φ ux) = fun w : Spacetime ↦
        C_xy (w 0) (w 1) (w 2) * ux w + C_y (w 0) (w 1) (w 2) * r + D_xy (w 0) (w 1) (w 2) := by
      ext w; rw [hq_eq]
      have h1 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ α (v 0) (v 1) * r) w :=
        ((hα_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 1).contDiffAt)).mul
          contDiffAt_const
      have h2 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * ux v) w :=
        ((hC_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (hux_cd.of_le (by norm_num)).contDiffAt
      have h3 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) w :=
        (hD_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      have hdxy_1 : dxy (fun v : Spacetime ↦ α (v 0) (v 1) * r) w = 0 := by
        have hy0 : dy (fun v : Spacetime ↦ α (v 0) (v 1) * r) = fun _ ↦ 0 := by
          ext v
          have hd_αv : DifferentiableAt ℝ (fun v : Spacetime ↦ α (v 0) (v 1)) v :=
            DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α p.1 p.2) v
              (hα_cd.differentiable (by norm_num) (v 0, v 1))
              ((diffAt_coord'' 0 v).prodMk (diffAt_coord'' 1 v))
          change pderiv 2 (fun v : Spacetime ↦ α (v 0) (v 1) * r) v = 0
          rw [pderiv_mul hd_αv (differentiableAt_const r),
            pderiv_const r, pderiv_two_var (hα_cd.of_le (by norm_num)) 0 1 2 (by decide) v]
          norm_num
        rw [dxy_def, hy0]; change pderiv 1 (fun _ : Spacetime ↦ (0 : ℝ)) w = 0
        rw [pderiv_const (0 : ℝ)]
      have hdxy_2 : dxy (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * ux v) w =
          C_xy (w 0) (w 1) (w 2) * ux w + C_y (w 0) (w 1) (w 2) * r := by
        have hC_w : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w :=
          ((hC_cd.of_le (by norm_num)).contDiffAt).comp
            (g := fun p : ℝ × ℝ × ℝ ↦ C p.1 p.2.1 p.2.2) w
            ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
              (contDiff_coord'' 2).contDiffAt))
        rw [dxy_mul hC_w (hux_cd.of_le (by norm_num)).contDiffAt,
          dxy_three_var (hC_cd.of_le (by norm_num)) w, hdux_x, hdux_y, hdxy_ux w,
          dx_eq_pderiv, dy_eq_pderiv,
          pderiv_three_var (hC_cd.of_le (by norm_num)) 2 w]
        simp only [Fin.reduceEq, ↓reduceIte, zero_add, C_y, C_xy]
        ring
      rw [dxy_add (h1.add h2) h3, dxy_add h1 h2, hdxy_1, hdxy_2,
        dxy_three_var (hD_cd.of_le (by norm_num)) w]
      dsimp only [D_xy]; ring
    have hq_cd3 : ContDiffAt ℝ 3 (evalJet1 Φ ux) ![t, x₀, y₀] := by
      rw [hq_eq]
      have h1 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ α (v 0) (v 1) * r) ![t, x₀, y₀] :=
        (hα_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 1).contDiffAt)).mul
          contDiffAt_const
      have h2 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * ux v) ![t, x₀, y₀] :=
        (hC_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (hux_cd.of_le (by norm_num)).contDiffAt
      have h3 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
        ((hD_cd.of_le (by norm_num)).contDiffAt).comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      exact (h1.add h2).add h3
    have hd_Cxy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Cy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_y (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_y p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2) * ux v)
        ![t, x₀, y₀] := hd_Cxy0.fun_mul (hux_cd.differentiable (by norm_num) _)
    have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_y (v 0) (v 1) (v 2) * r) ![t, x₀, y₀] :=
      hd_Cy0.fun_mul (differentiableAt_const r)
    have hd3 : DifferentiableAt ℝ (fun v : Spacetime ↦ D_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ D_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hDxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hdt_dxy : dxy (dt (evalJet1 Φ ux)) ![t, x₀, y₀] = deriv (fun q ↦ C_y q x₀ y₀) t * r := by
      rw [← dt_dxy_eq_dxy_dt hq_cd3, hdxy_q]
      change pderiv 0 (fun w : Spacetime ↦
        C_xy (w 0) (w 1) (w 2) * ux w + C_y (w 0) (w 1) (w 2) * r + D_xy (w 0) (w 1) (w 2))
        ![t, x₀, y₀] = _
      rw [pderiv_add (hd1.fun_add hd2) hd3, pderiv_add hd1 hd2,
        pderiv_mul hd_Cxy0 (hux_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cy0 (differentiableAt_const r),
        pderiv_const r, pderiv_three_var (hCy_cd.of_le (by norm_num)) 0 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 0 ![t, x₀, y₀]]
      have hux0 : ux ![t, x₀, y₀] = 0 := by simp [ux]
      have hdt_ux0 : pderiv 0 ux ![t, x₀, y₀] = 0 := congrFun hdux_t ![t, x₀, y₀]
      rw [hux0, hdt_ux0]
      have h0 := hDxyt_zero t x₀ y₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, D_xy, D] at h0 ⊢
      rw [h0, add_zero]
    have hdy_dxy : dy (dxy (evalJet1 Φ ux)) ![t, x₀, y₀] =
        deriv (fun s ↦ C_y t x₀ s) y₀ * r + deriv (fun s ↦ D_xy t x₀ s) y₀ := by
      rw [hdxy_q]
      change pderiv 2 (fun w : Spacetime ↦
        C_xy (w 0) (w 1) (w 2) * ux w + C_y (w 0) (w 1) (w 2) * r + D_xy (w 0) (w 1) (w 2))
        ![t, x₀, y₀] = _
      rw [pderiv_add (hd1.fun_add hd2) hd3, pderiv_add hd1 hd2,
        pderiv_mul hd_Cxy0 (hux_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cy0 (differentiableAt_const r),
        pderiv_const r, pderiv_three_var (hCy_cd.of_le (by norm_num)) 2 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 2 ![t, x₀, y₀]]
      have hux0 : ux ![t, x₀, y₀] = 0 := by simp [ux]
      have hdy_ux0 : pderiv 2 ux ![t, x₀, y₀] = 0 := congrFun hdux_y ![t, x₀, y₀]
      rw [hux0, hdy_ux0]
      simp
    have hdx0 : dx (fun _ : Spacetime ↦ (0 : ℝ)) ![t, x₀, y₀] = 0 := by
      rw [dx_eq_pderiv, pderiv_const]
    have hdy0 : dy (fun _ : Spacetime ↦ (0 : ℝ)) ![t, x₀, y₀] = 0 := by
      rw [dy_eq_pderiv, pderiv_const]
    rw [linMainOp_def, hdt_dxy, jacobi_def, jacobi_def,
      show dxy ux = fun _ ↦ 0 from funext hdxy_ux, hdux_x, hdux_y, hdy_dxy, hdx0, hdy0] at hlin
    linarith
  -- Test 2: `u(w) = r * (w 2 - y₀)` at `![t, x₀, y₀]`
  have htest2 : ∀ t x₀ y₀ r : ℝ,
      deriv (fun q ↦ C_x q x₀ y₀) t * r +
      r * (deriv (fun s ↦ C_x t s y₀) x₀ * r + deriv (fun s ↦ D_xy t s y₀) x₀) = 0 := by
    intro t x₀ y₀ r
    let uy : Spacetime → ℝ := fun w ↦ r * (w 2 - y₀)
    have huy_cd : ContDiff ℝ 4 uy :=
      contDiff_const.mul ((contDiff_coord'' 2).sub contDiff_const)
    have hduy_t : dt uy = fun _ ↦ 0 := by
      ext w; change pderiv 0 (fun w : Spacetime ↦ r * (w 2 - y₀)) w = 0
      rw [pderiv_const_mul r ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀), pderiv_coord, pderiv_const y₀]
      norm_num
    have hduy_x : dx uy = fun _ ↦ 0 := by
      ext w; change pderiv 1 (fun w : Spacetime ↦ r * (w 2 - y₀)) w = 0
      rw [pderiv_const_mul r ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀), pderiv_coord, pderiv_const y₀]
      norm_num
    have hduy_y : dy uy = fun _ ↦ r := by
      ext w; change pderiv 2 (fun w : Spacetime ↦ r * (w 2 - y₀)) w = r
      rw [pderiv_const_mul r ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y₀)),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y₀), pderiv_coord, pderiv_const y₀]
      norm_num
    have hdxy_uy : ∀ w, dxy uy w = 0 := fun w ↦ by
      rw [dxy_def, hduy_y]; change pderiv 1 (fun _ : Spacetime ↦ r) w = 0; rw [pderiv_const r]
    have hlin := (isContactSymmetry_iff Φ).mp hSym Set.univ uy
      (isMainEqSolutionOn_const_dxy 0 huy_cd hdxy_uy) ![t, x₀, y₀] (mem_univ _)
    have hq_eq : evalJet1 Φ uy = fun w : Spacetime ↦
        β (w 0) (w 2) * r + C (w 0) (w 1) (w 2) * uy w + D (w 0) (w 1) (w 2) := by
      ext w; rw [evalJet1_def, contactSymmetry_fiber_affine hΦ hSym, jet1Lift_def,
        hduy_t, hduy_x, hduy_y]
      dsimp only [uy, β, C, D]; rw [hϕ_lin]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hdxy_q : dxy (evalJet1 Φ uy) = fun w : Spacetime ↦
        C_xy (w 0) (w 1) (w 2) * uy w + C_x (w 0) (w 1) (w 2) * r + D_xy (w 0) (w 1) (w 2) := by
      ext w; rw [hq_eq]
      have h1 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ β (v 0) (v 2) * r) w :=
        ((hβ_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 2).contDiffAt)).mul
          contDiffAt_const
      have h2 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * uy v) w :=
        ((hC_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (huy_cd.of_le (by norm_num)).contDiffAt
      have h3 : ContDiffAt ℝ 2 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) w :=
        (hD_cd.of_le (by norm_num)).contDiffAt.comp w
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      have hdxy_1 : dxy (fun v : Spacetime ↦ β (v 0) (v 2) * r) w = 0 := by
        have hy_eq : dy (fun v : Spacetime ↦ β (v 0) (v 2) * r) =
            fun v : Spacetime ↦ deriv (fun s ↦ β (v 0) s) (v 2) * r := by
          ext v
          have hd_βv : DifferentiableAt ℝ (fun v : Spacetime ↦ β (v 0) (v 2)) v :=
            DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β p.1 p.2) v
              (hβ_cd.differentiable (by norm_num) (v 0, v 2))
              ((diffAt_coord'' 0 v).prodMk (diffAt_coord'' 2 v))
          change pderiv 2 (fun v : Spacetime ↦ β (v 0) (v 2) * r) v = _
          rw [pderiv_mul hd_βv (differentiableAt_const r),
            pderiv_const r, pderiv_two_var (hβ_cd.of_le (by norm_num)) 0 2 2 (by decide) v]
          norm_num
        have hβy_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ β p.1 s) p.2) :=
          contDiff_partial_two1 hβ_cd
        have hd_βyv : DifferentiableAt ℝ (fun v : Spacetime ↦ deriv (fun s ↦ β (v 0) s) (v 2)) w :=
          DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ deriv (fun s ↦ β p.1 s) p.2) w
            (hβy_cd.differentiable (by norm_num) (w 0, w 2))
            ((diffAt_coord'' 0 w).prodMk (diffAt_coord'' 2 w))
        rw [dxy_def, hy_eq]
        change pderiv 1 (fun v : Spacetime ↦ deriv (fun s ↦ β (v 0) s) (v 2) * r) w = 0
        rw [pderiv_mul hd_βyv (differentiableAt_const r), pderiv_const r,
          pderiv_two_var (F := fun t y ↦ deriv (fun s ↦ β t s) y)
            (hβy_cd.of_le (by norm_num)) 0 2 1 (by decide) w]
        norm_num
      have hdxy_2 : dxy (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * uy v) w =
          C_xy (w 0) (w 1) (w 2) * uy w + C_x (w 0) (w 1) (w 2) * r := by
        have hC_w : ContDiffAt ℝ 2 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2)) w :=
          ((hC_cd.of_le (by norm_num)).contDiffAt).comp
            (g := fun p : ℝ × ℝ × ℝ ↦ C p.1 p.2.1 p.2.2) w
            ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
              (contDiff_coord'' 2).contDiffAt))
        rw [dxy_mul hC_w (huy_cd.of_le (by norm_num)).contDiffAt,
          dxy_three_var (hC_cd.of_le (by norm_num)) w, hduy_x, hduy_y, hdxy_uy w,
          dx_eq_pderiv, dy_eq_pderiv,
          pderiv_three_var (hC_cd.of_le (by norm_num)) 1 w]
        simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero, C_x, C_xy]
        ring
      rw [dxy_add (h1.add h2) h3, dxy_add h1 h2, hdxy_1, hdxy_2,
        dxy_three_var (hD_cd.of_le (by norm_num)) w]
      dsimp only [D_xy]; ring
    have hq_cd3 : ContDiffAt ℝ 3 (evalJet1 Φ uy) ![t, x₀, y₀] := by
      rw [hq_eq]
      have h1 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ β (v 0) (v 2) * r) ![t, x₀, y₀] :=
        (hβ_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 2).contDiffAt)).mul
          contDiffAt_const
      have h2 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ C (v 0) (v 1) (v 2) * uy v) ![t, x₀, y₀] :=
        (hC_cd.contDiffAt.comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))).mul (huy_cd.of_le (by norm_num)).contDiffAt
      have h3 : ContDiffAt ℝ 3 (fun v : Spacetime ↦ D (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
        ((hD_cd.of_le (by norm_num)).contDiffAt).comp ![t, x₀, y₀]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            (contDiff_coord'' 2).contDiffAt))
      exact (h1.add h2).add h3
    have hd_Cxy0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd_Cx0 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_x (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ C_x p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hCx_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_xy (v 0) (v 1) (v 2) * uy v)
        ![t, x₀, y₀] := hd_Cxy0.fun_mul (huy_cd.differentiable (by norm_num) _)
    have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ C_x (v 0) (v 1) (v 2) * r) ![t, x₀, y₀] :=
      hd_Cx0.fun_mul (differentiableAt_const r)
    have hd3 : DifferentiableAt ℝ (fun v : Spacetime ↦ D_xy (v 0) (v 1) (v 2)) ![t, x₀, y₀] :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ × ℝ ↦ D_xy p.1 p.2.1 p.2.2) ![t, x₀, y₀]
        (hDxy_cd.differentiable (by norm_num) (t, x₀, y₀))
        ((diffAt_coord'' 0 _).prodMk ((diffAt_coord'' 1 _).prodMk (diffAt_coord'' 2 _)))
    have hdt_dxy : dxy (dt (evalJet1 Φ uy)) ![t, x₀, y₀] = deriv (fun q ↦ C_x q x₀ y₀) t * r := by
      rw [← dt_dxy_eq_dxy_dt hq_cd3, hdxy_q]
      change pderiv 0 (fun w : Spacetime ↦
        C_xy (w 0) (w 1) (w 2) * uy w + C_x (w 0) (w 1) (w 2) * r + D_xy (w 0) (w 1) (w 2))
        ![t, x₀, y₀] = _
      rw [pderiv_add (hd1.fun_add hd2) hd3, pderiv_add hd1 hd2,
        pderiv_mul hd_Cxy0 (huy_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cx0 (differentiableAt_const r),
        pderiv_const r, pderiv_three_var (hCx_cd.of_le (by norm_num)) 0 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 0 ![t, x₀, y₀]]
      have huy0 : uy ![t, x₀, y₀] = 0 := by simp [uy]
      have hdt_uy0 : pderiv 0 uy ![t, x₀, y₀] = 0 := congrFun hduy_t ![t, x₀, y₀]
      rw [huy0, hdt_uy0]
      have h0 := hDxyt_zero t x₀ y₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, D_xy, D] at h0 ⊢
      rw [h0, add_zero]
    have hdx_dxy : dx (dxy (evalJet1 Φ uy)) ![t, x₀, y₀] =
        deriv (fun s ↦ C_x t s y₀) x₀ * r + deriv (fun s ↦ D_xy t s y₀) x₀ := by
      rw [hdxy_q]
      change pderiv 1 (fun w : Spacetime ↦
        C_xy (w 0) (w 1) (w 2) * uy w + C_x (w 0) (w 1) (w 2) * r + D_xy (w 0) (w 1) (w 2))
        ![t, x₀, y₀] = _
      rw [pderiv_add (hd1.fun_add hd2) hd3, pderiv_add hd1 hd2,
        pderiv_mul hd_Cxy0 (huy_cd.differentiable (by norm_num) _),
        pderiv_mul hd_Cx0 (differentiableAt_const r),
        pderiv_const r, pderiv_three_var (hCx_cd.of_le (by norm_num)) 1 ![t, x₀, y₀],
        pderiv_three_var (hDxy_cd.of_le (by norm_num)) 1 ![t, x₀, y₀]]
      have huy0 : uy ![t, x₀, y₀] = 0 := by simp [uy]
      have hdx_uy0 : pderiv 1 uy ![t, x₀, y₀] = 0 := congrFun hduy_x ![t, x₀, y₀]
      rw [huy0, hdx_uy0]
      simp
    have hdx0 : dx (fun _ : Spacetime ↦ (0 : ℝ)) ![t, x₀, y₀] = 0 := by
      rw [dx_eq_pderiv, pderiv_const]
    have hdy0 : dy (fun _ : Spacetime ↦ (0 : ℝ)) ![t, x₀, y₀] = 0 := by
      rw [dy_eq_pderiv, pderiv_const]
    rw [linMainOp_def, hdt_dxy, jacobi_def, jacobi_def,
      show dxy uy = fun _ ↦ 0 from funext hdxy_uy, hduy_x, hduy_y, hdx_dxy, hdx0, hdy0] at hlin
    linarith
  exact ⟨fun t x y ↦ by
      have hp := htest1 t x y 1; have hm := htest1 t x y (-1); dsimp only [C_y] at hp hm; linarith,
    fun t x y ↦ by
      have hp := htest2 t x y 1; have hm := htest2 t x y (-1); dsimp only [C_x] at hp hm; linarith,
    fun t x y ↦ by
      have hp := htest1 t x y 1; have hm := htest1 t x y (-1); dsimp only [C_y] at hp hm; linarith,
    fun t x y ↦ by
      have hp := htest2 t x y 1; have hm := htest2 t x y (-1); dsimp only [C_x] at hp hm; linarith⟩

end EulerVorticity
end Papers.arxiv_2507_22578
end
