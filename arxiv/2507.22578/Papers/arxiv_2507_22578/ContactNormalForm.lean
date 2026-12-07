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

public import Papers.arxiv_2507_22578.ContactJetReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial Normal Form of Infinitesimal Contact Symmetries

Starting from the fiber-affine representation `contactSymmetry_fiber_affine`
(`\Phi = b(t) u_t + \alpha(t, x) u_x + \beta(t, y) u_y + \phi_0(t, x, y, u)`), this module
evaluates the linearized PDE condition `\ell_F(\Phi[u]) = 0` on polynomial and exponential test
solutions (`arXiv:2507.22578v1`, Proposition 3, lines 288–314) to establish the separated
polynomial normal form `contactSymmetry_polynomial_normal_form`:
* `\phi_0(t, x, y, u) = c_0 u + c_4 x y + g_1(t, x) + g_2(t, y) + f_0(t)`,
* `\alpha(t, x) = \alpha_1(t) x + \alpha_0(t)` and `\beta(t, y) = \beta_1(t) y + \beta_0(t)`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.symBase_linear_in_u`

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

/-! ### 1. Calculus and Integration Helpers for Separated Coefficients -/

private lemma dt_eq_pderiv' (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl
private lemma dx_eq_pderiv' (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl
private lemma dy_eq_pderiv' (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma diffAt_coord'' (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma contDiff_coord'' {n : ℕ∞ω} (i : Fin 3) :
    ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma contDiff_symB {Φ : Jet1 → ℝ} {n m : ℕ∞ω} (hΦ : ContDiff ℝ n Φ)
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

private lemma contDiff_symAlpha {Φ : Jet1 → ℝ} {n m : ℕ∞ω} (hΦ : ContDiff ℝ n Φ)
    (hm : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ symAlpha Φ p.1 p.2) := by
  have h5 : ContDiff ℝ m (jpderiv 5 Φ) := contDiff_jpderiv hΦ hm
  have hline : ContDiff ℝ m (fun p : ℝ × ℝ ↦ (![p.1, p.2, 0, 0, 0, 0, 0] : Jet1)) := by
    rw [contDiff_pi]; intro k; fin_cases k <;> simp [contDiff_fst, contDiff_snd, contDiff_const]
  exact h5.comp hline

private lemma contDiff_symBeta {Φ : Jet1 → ℝ} {n m : ℕ∞ω} (hΦ : ContDiff ℝ n Φ)
    (hm : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ symBeta Φ p.1 p.2) := by
  have h6 : ContDiff ℝ m (jpderiv 6 Φ) := contDiff_jpderiv hΦ hm
  have hline : ContDiff ℝ m (fun p : ℝ × ℝ ↦ (![p.1, 0, p.2, 0, 0, 0, 0] : Jet1)) := by
    rw [contDiff_pi]; intro k; fin_cases k <;> simp [contDiff_fst, contDiff_snd, contDiff_const]
  exact h6.comp hline

private lemma contDiff_symBase {Φ : Jet1 → ℝ} {n : ℕ∞ω} (hΦ : ContDiff ℝ n Φ) :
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

private lemma real_eq_const_of_deriv_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : ∀ x, deriv f x = 0) (x : ℝ) : f x = f 0 := by
  have h := real_eq_affine_of_deriv_const hf hd x
  linarith

private lemma real_eq_affine_of_deriv2_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hd2 : ∀ x, deriv (deriv f) x = 0) (x : ℝ) : f x = f 0 + deriv f 0 * x := by
  have hdf : Differentiable ℝ (deriv f) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hd1 : ∀ s, deriv f s = deriv f 0 := fun s ↦ real_eq_const_of_deriv_zero hdf hd2 s
  exact real_eq_affine_of_deriv_const (hf.differentiable (by norm_num)) hd1 x

private lemma hasFDerivAt_coord'' (k : Fin 3) (w : Spacetime) :
    HasFDerivAt (fun v : Spacetime ↦ v k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) w :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt

private lemma pderiv_one_var {g : ℝ → ℝ} (hg : Differentiable ℝ g) (k i : Fin 3) (w : Spacetime) :
    pderiv i (fun v : Spacetime ↦ g (v k)) w = if k = i then deriv g (w k) else 0 := by
  have h : HasFDerivAt (fun v : Spacetime ↦ g (v k))
      ((deriv g (w k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) w :=
    (hg (w k)).hasDerivAt.comp_hasFDerivAt w (hasFDerivAt_coord'' k w)
  change fderiv ℝ (fun v : Spacetime ↦ g (v k)) w (basisVec i) = _
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, basisVec_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma pderiv_two_var {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2))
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

private lemma pderiv_four_var {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    {u : Spacetime → ℝ} {w : Spacetime} (hu : DifferentiableAt ℝ u w) (i : Fin 3) :
    pderiv i (fun v : Spacetime ↦ F (v 0) (v 1) (v 2) (u v)) w =
      (if (0 : Fin 3) = i then deriv (fun s ↦ F s (w 1) (w 2) (u w)) (w 0) else 0) +
      (if (1 : Fin 3) = i then deriv (fun s ↦ F (w 0) s (w 2) (u w)) (w 1) else 0) +
      (if (2 : Fin 3) = i then deriv (fun s ↦ F (w 0) (w 1) s (u w)) (w 2) else 0) +
      deriv (fun s ↦ F (w 0) (w 1) (w 2) s) (u w) * pderiv i u w := by
  let q₀ : ℝ × ℝ × ℝ × ℝ := (w 0, w 1, w 2, u w)
  have hp : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) q₀ :=
    hF.contDiffAt.differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun v : Spacetime ↦ (v 0, v 1, v 2, u v))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).prod
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).prod
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).prod
            (fderiv ℝ u w)))) w :=
    (hasFDerivAt_coord'' 0 w).prodMk
      ((hasFDerivAt_coord'' 1 w).prodMk
        ((hasFDerivAt_coord'' 2 w).prodMk hu.hasFDerivAt))
  have hcomp : HasFDerivAt (fun v : Spacetime ↦ F (v 0) (v 1) (v 2) (u v))
      ((fderiv ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) q₀).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).prod
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).prod
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).prod
              (fderiv ℝ u w))))) w :=
    HasFDerivAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) w
      hp.hasFDerivAt hc
  have hd0 : deriv (fun s ↦ F s (w 1) (w 2) (u w)) (w 0) =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) q₀ (1, 0, 0, 0) := by
    have hline : HasDerivAt (fun s ↦ (s, w 1, w 2, u w)) (1, 0, 0, 0) (w 0) :=
      (hasDerivAt_id (w 0)).prodMk ((hasDerivAt_const (x := w 0) (w 1)).prodMk
        ((hasDerivAt_const (x := w 0) (w 2)).prodMk (hasDerivAt_const (x := w 0) (u w))))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w 0) hline).deriv
  have hd1 : deriv (fun s ↦ F (w 0) s (w 2) (u w)) (w 1) =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) q₀ (0, 1, 0, 0) := by
    have hline : HasDerivAt (fun s ↦ (w 0, s, w 2, u w)) (0, 1, 0, 0) (w 1) :=
      (hasDerivAt_const (x := w 1) (w 0)).prodMk ((hasDerivAt_id (w 1)).prodMk
        ((hasDerivAt_const (x := w 1) (w 2)).prodMk (hasDerivAt_const (x := w 1) (u w))))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w 1) hline).deriv
  have hd2 : deriv (fun s ↦ F (w 0) (w 1) s (u w)) (w 2) =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) q₀ (0, 0, 1, 0) := by
    have hline : HasDerivAt (fun s ↦ (w 0, w 1, s, u w)) (0, 0, 1, 0) (w 2) :=
      (hasDerivAt_const (x := w 2) (w 0)).prodMk ((hasDerivAt_const (x := w 2) (w 1)).prodMk
        ((hasDerivAt_id (w 2)).prodMk (hasDerivAt_const (x := w 2) (u w))))
    exact (hp.hasFDerivAt.comp_hasDerivAt (w 2) hline).deriv
  have hd3 : deriv (fun s ↦ F (w 0) (w 1) (w 2) s) (u w) =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) q₀ (0, 0, 0, 1) := by
    have hline : HasDerivAt (fun s ↦ (w 0, w 1, w 2, s)) (0, 0, 0, 1) (u w) :=
      (hasDerivAt_const (x := u w) (w 0)).prodMk ((hasDerivAt_const (x := u w) (w 1)).prodMk
        ((hasDerivAt_const (x := u w) (w 2)).prodMk (hasDerivAt_id (u w))))
    exact (hp.hasFDerivAt.comp_hasDerivAt (u w) hline).deriv
  have hvec : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).prod
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).prod
          (fderiv ℝ u w)))) (basisVec i) =
      (if (0 : Fin 3) = i then (1 : ℝ) else 0) • (1, 0, 0, 0) +
      (if (1 : Fin 3) = i then (1 : ℝ) else 0) • (0, 1, 0, 0) +
      (if (2 : Fin 3) = i then (1 : ℝ) else 0) • (0, 0, 1, 0) +
      (pderiv i u w) • (0, 0, 0, (1 : ℝ)) := by
    ext <;> fin_cases i <;> simp [basisVec_apply, pderiv_def]
  change fderiv ℝ (fun v : Spacetime ↦ F (v 0) (v 1) (v 2) (u v)) w (basisVec i) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hd0, hd1, hd2, hd3]
  fin_cases i <;> simp <;> ring

private lemma contDiff_partial_four0 {F : ℝ → ℝ → ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ContDiff ℝ m (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F s q.2.1 q.2.2.1 q.2.2.2) q.1) := by
  have hf : ContDiff ℝ m (fun q : ℝ × ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2.1 r.2.2.2) q (1, 0, 0, 0)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F s q.2.1 q.2.2.1 q.2.2.2) q.1) =
      fun q : ℝ × ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2.1 r.2.2.2) q (1, 0, 0, 0) := by
    ext q; have hp := hF.differentiable (by norm_num) q
    have hline : HasDerivAt (fun s ↦ (s, q.2.1, q.2.2.1, q.2.2.2)) (1, 0, 0, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk ((hasDerivAt_const (x := q.1) q.2.1).prodMk
        ((hasDerivAt_const (x := q.1) q.2.2.1).prodMk (hasDerivAt_const (x := q.1) q.2.2.2)))
    exact (hp.hasFDerivAt.comp_hasDerivAt q.1 hline).deriv
  rwa [heq]

private lemma contDiff_partial_four2 {F : ℝ → ℝ → ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ContDiff ℝ m (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F q.1 q.2.1 s q.2.2.2) q.2.2.1) := by
  have hf : ContDiff ℝ m (fun q : ℝ × ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2.1 r.2.2.2) q (0, 0, 1, 0)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F q.1 q.2.1 s q.2.2.2) q.2.2.1) =
      fun q : ℝ × ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2.1 r.2.2.2) q (0, 0, 1, 0) := by
    ext q; have hp := hF.differentiable (by norm_num) q
    have hline : HasDerivAt (fun s ↦ (q.1, q.2.1, s, q.2.2.2)) (0, 0, 1, 0) q.2.2.1 :=
      (hasDerivAt_const (x := q.2.2.1) q.1).prodMk ((hasDerivAt_const (x := q.2.2.1) q.2.1).prodMk
        ((hasDerivAt_id q.2.2.1).prodMk (hasDerivAt_const (x := q.2.2.1) q.2.2.2)))
    exact (hp.hasFDerivAt.comp_hasDerivAt q.2.2.1 hline).deriv
  rwa [heq]

private lemma contDiff_partial_four3 {F : ℝ → ℝ → ℝ → ℝ → ℝ} {m : ℕ∞ω}
    (hF : ContDiff ℝ (m + 1) (fun q : ℝ × ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ContDiff ℝ m (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F q.1 q.2.1 q.2.2.1 s) q.2.2.2) := by
  have hf : ContDiff ℝ m (fun q : ℝ × ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2.1 r.2.2.2) q (0, 0, 0, 1)) :=
    (hF.fderiv_right le_rfl).clm_apply contDiff_const
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F q.1 q.2.1 q.2.2.1 s) q.2.2.2) =
      fun q : ℝ × ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2.1 r.2.2.2) q (0, 0, 0, 1) := by
    ext q; have hp := hF.differentiable (by norm_num) q
    have hline : HasDerivAt (fun s ↦ (q.1, q.2.1, q.2.2.1, s)) (0, 0, 0, 1) q.2.2.2 :=
      (hasDerivAt_const (x := q.2.2.2) q.1).prodMk ((hasDerivAt_const (x := q.2.2.2) q.2.1).prodMk
        ((hasDerivAt_const (x := q.2.2.2) q.2.2.1).prodMk (hasDerivAt_id q.2.2.2)))
    exact (hp.hasFDerivAt.comp_hasDerivAt q.2.2.2 hline).deriv
  rwa [heq]

private lemma dxy_four_var_of_grad_zero {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2))
    {u : Spacetime → ℝ} (hu : ContDiff ℝ 2 u) {z₀ : Spacetime}
    (hux : dx u z₀ = 0) (huy : dy u z₀ = 0) :
    dxy (fun w : Spacetime ↦ G (w 0) (w 1) (w 2) (u w)) z₀ =
      deriv (fun r ↦ deriv (fun s ↦ G (z₀ 0) r s (u z₀)) (z₀ 2)) (z₀ 1) +
      deriv (fun s ↦ G (z₀ 0) (z₀ 1) (z₀ 2) s) (u z₀) * dxy u z₀ := by
  let Gy (t x y s : ℝ) := deriv (fun r ↦ G t x r s) y
  let Gu (t x y s : ℝ) := deriv (fun r ↦ G t x y r) s
  have hGy_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ Gy q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    contDiff_partial_four2 hG
  have hGu_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ Gu q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    contDiff_partial_four3 hG
  have hy_eq : dy (fun w : Spacetime ↦ G (w 0) (w 1) (w 2) (u w)) =
      fun w : Spacetime ↦ Gy (w 0) (w 1) (w 2) (u w) + Gu (w 0) (w 1) (w 2) (u w) * dy u w := by
    ext w; rw [dy_eq_pderiv', pderiv_four_var (hG.of_le (by norm_num))
      (hu.differentiable (by norm_num) w) 2]
    simp [Gy, Gu, dy_eq_pderiv']
  have hd_Gy : DifferentiableAt ℝ (fun w : Spacetime ↦ Gy (w 0) (w 1) (w 2) (u w)) z₀ :=
    DifferentiableAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ ↦ Gy q.1 q.2.1 q.2.2.1 q.2.2.2) z₀
      (hGy_cd.differentiable (by norm_num) (z₀ 0, z₀ 1, z₀ 2, u z₀))
      ((diffAt_coord'' 0 z₀).prodMk ((diffAt_coord'' 1 z₀).prodMk
        ((diffAt_coord'' 2 z₀).prodMk (hu.differentiable (by norm_num) z₀))))
  have hd_Gu : DifferentiableAt ℝ (fun w : Spacetime ↦ Gu (w 0) (w 1) (w 2) (u w)) z₀ :=
    DifferentiableAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ ↦ Gu q.1 q.2.1 q.2.2.1 q.2.2.2) z₀
      (hGu_cd.differentiable (by norm_num) (z₀ 0, z₀ 1, z₀ 2, u z₀))
      ((diffAt_coord'' 0 z₀).prodMk ((diffAt_coord'' 1 z₀).prodMk
        ((diffAt_coord'' 2 z₀).prodMk (hu.differentiable (by norm_num) z₀))))
  have hd_dyu : DifferentiableAt ℝ (dy u) z₀ :=
    (contDiffAt_pderiv hu.contDiffAt (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [dxy_def, hy_eq, dx_eq_pderiv', pderiv_add hd_Gy (hd_Gu.fun_mul hd_dyu),
    pderiv_four_var hGy_cd (hu.differentiable (by norm_num) z₀) 1,
    pderiv_mul hd_Gu hd_dyu]
  rw [dx_eq_pderiv'] at hux
  rw [hux, huy]
  simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero, mul_zero]
  change deriv (fun s ↦ Gy (z₀ 0) s (z₀ 2) (u z₀)) (z₀ 1) +
    Gu (z₀ 0) (z₀ 1) (z₀ 2) (u z₀) * dxy u z₀ = _
  simp [Gy, Gu, dxy_def, dx_eq_pderiv']

private lemma isMainEqSolutionOn_const_dxy {u : Spacetime → ℝ} (c : ℝ)
    (hu : ContDiff ℝ 4 u) (hdxy : ∀ w, dxy u w = c) :
    IsMainEqSolutionOn Set.univ u := by
  refine isMainEqSolutionOn_iff.mpr ⟨isOpen_univ, hu.contDiffOn, fun w _ ↦ ?_⟩
  have hdt_dxy : dxy (dt u) w = 0 := by
    rw [← dt_dxy_eq_dxy_dt (hu.contDiffAt.of_le (by norm_num)),
      show dxy u = fun _ ↦ c from funext hdxy, dt_eq_pderiv', pderiv_const c]
  rw [mainEqOp_def, hdt_dxy, jacobi_def, show dxy u = fun _ ↦ c from funext hdxy]
  simp [pderiv_def]

/-! ### 2. Affine Dependence of `symBase` on `u` -/

/-- For any `C^4` infinitesimal contact symmetry `\Phi`, the base term `symBase Φ t x y u` is
affine in `u`, with `D_txy = 0` and `\alpha_tx + \beta_ty + C_t = 0`. -/
theorem symBase_linear_in_u {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) :
    (∀ t x y u : ℝ,
      symBase Φ t x y u = deriv (fun s ↦ symBase Φ t x y s) 0 * u + symBase Φ t x y 0) ∧
    (∀ t x y : ℝ,
      deriv (fun r ↦ deriv (fun s ↦ deriv (fun q ↦ symBase Φ q r s 0) t) y) x = 0) ∧
    (∀ t x y : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ symAlpha Φ r s) t) x +
      deriv (fun s ↦ deriv (fun r ↦ symBeta Φ r s) t) y +
      deriv (fun q ↦ deriv (fun s ↦ symBase Φ q x y s) 0) t = 0) := by
  let b := symB Φ
  let α := symAlpha Φ
  let β := symBeta Φ
  let ϕ := symBase Φ
  have hb_cd : ContDiff ℝ 3 b := contDiff_symB hΦ (by norm_num)
  have hα_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ α p.1 p.2) := contDiff_symAlpha hΦ (by norm_num)
  have hβ_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ β p.1 p.2) := contDiff_symBeta hΦ (by norm_num)
  have hϕ_cd : ContDiff ℝ 4 (fun q : ℝ × ℝ × ℝ × ℝ ↦ ϕ q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    contDiff_symBase hΦ
  let α_t (t x : ℝ) := deriv (fun s ↦ α s x) t
  let α_tx (t x : ℝ) := deriv (fun s ↦ α_t t s) x
  let β_t (t y : ℝ) := deriv (fun s ↦ β s y) t
  let β_ty (t y : ℝ) := deriv (fun s ↦ β_t t s) y
  let ϕ_t (t x y u : ℝ) := deriv (fun s ↦ ϕ s x y u) t
  let ϕ_u (t x y u : ℝ) := deriv (fun s ↦ ϕ t x y s) u
  have hϕt_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦ ϕ_t q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    contDiff_partial_four0 hϕ_cd
  have hϕu_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦ ϕ_u q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    contDiff_partial_four3 hϕ_cd
  have hαt_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ α_t p.1 p.2) := by
    have hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ α q.1 q.2) p (1, 0)) :=
      (hα_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have heq : (fun p : ℝ × ℝ ↦ α_t p.1 p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ α q.1 q.2) p (1, 0) := by
      ext p; have hp := hα_cd.differentiable (by norm_num) p
      have hline : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const (x := p.1) p.2)
      exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
    rwa [heq]
  have hβt_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ β_t p.1 p.2) := by
    have hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ β q.1 q.2) p (1, 0)) :=
      (hβ_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have heq : (fun p : ℝ × ℝ ↦ β_t p.1 p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ β q.1 q.2) p (1, 0) := by
      ext p; have hp := hβ_cd.differentiable (by norm_num) p
      have hline : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const (x := p.1) p.2)
      exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
    rwa [heq]
  have hmain0 : ∀ (t x y u p_t c : ℝ),
      c * α_tx t x + c * β_ty t y +
        (deriv (fun r ↦ deriv (fun s ↦ ϕ_t t r s u) y) x +
          deriv (fun s ↦ ϕ_t t x y s) u * c) +
        p_t * (deriv (fun r ↦ deriv (fun s ↦ ϕ_u t r s u) y) x +
          deriv (fun s ↦ ϕ_u t x y s) u * c) = 0 := by
    intro t x y u p_t c
    let ξ : Jet1 := ![t, x, y, u, p_t, 0, 0]
    let u₀ : Spacetime → ℝ := polyBase ξ c 0 0
    have hu₀_cd : ContDiff ℝ 4 u₀ := by
      have heq : u₀ = fun w : Spacetime ↦
          ξ 3 + ξ 4 * (w 0 - ξ 0) + ξ 5 * (w 1 - ξ 1) + ξ 6 * (w 2 - ξ 2) +
            c * (w 1 - ξ 1) * (w 2 - ξ 2) + (0 / 2 : ℝ) * (w 2 - ξ 2) ^ 2 +
            0 * (w 0 - ξ 0) * (w 2 - ξ 2) := funext fun w ↦ polyBase_def ξ c 0 0 w
      rw [heq]; fun_prop
    have hlin := (isContactSymmetry_iff Φ).mp hSym Set.univ u₀
      (isMainEqSolutionOn_const_dxy c hu₀_cd (dxy_polyBase ξ c 0 0)) ![t, x, y] (mem_univ _)
    have hjac1 : jacobi (evalJet1 Φ u₀) (dxy u₀) ![t, x, y] = 0 := by
      rw [jacobi_def, show dxy u₀ = fun _ ↦ c from funext (dxy_polyBase ξ c 0 0)]
      simp [pderiv_def]
    have hjac2 : jacobi u₀ (dxy (evalJet1 Φ u₀)) ![t, x, y] = 0 := by
      rw [jacobi_def]
      have hux : dx u₀ ![t, x, y] = 0 := by simp [(pderiv_polyBase ξ c 0 0).2.1, u₀, ξ]
      have huy : dy u₀ ![t, x, y] = 0 := by simp [(pderiv_polyBase ξ c 0 0).2.2, u₀, ξ]
      rw [hux, huy]; ring
    rw [linMainOp_def, hjac1, hjac2, sub_zero, sub_zero] at hlin
    have hq_eq : evalJet1 Φ u₀ = fun w : Spacetime ↦
        b (w 0) * p_t + α (w 0) (w 1) * (c * (w 2 - y)) +
        β (w 0) (w 2) * (c * (w 1 - x)) + ϕ (w 0) (w 1) (w 2) (u₀ w) := by
      ext w
      rw [evalJet1_def, contactSymmetry_fiber_affine hΦ hSym, jet1Lift_def]
      rcases pderiv_polyBase ξ c 0 0 with ⟨hdt, hdx, hdy⟩
      simp [ξ, u₀, b, α, β, ϕ, hdt, hdx, hdy]
    have hdt_q : dt (evalJet1 Φ u₀) = fun w : Spacetime ↦
        deriv b (w 0) * p_t + α_t (w 0) (w 1) * (c * (w 2 - y)) +
        β_t (w 0) (w 2) * (c * (w 1 - x)) +
        ϕ_t (w 0) (w 1) (w 2) (u₀ w) + ϕ_u (w 0) (w 1) (w 2) (u₀ w) * p_t := by
      ext w; rw [hq_eq, dt_eq_pderiv']
      have hd_b0 : DifferentiableAt ℝ (fun v : Spacetime ↦ b (v 0)) w :=
        DifferentiableAt.comp (g := b) w (hb_cd.differentiable (by norm_num) (w 0))
          (diffAt_coord'' 0 w)
      have hd_b : DifferentiableAt ℝ (fun v : Spacetime ↦ b (v 0) * p_t) w :=
        hd_b0.fun_mul (differentiableAt_const _)
      have hd_α0 : DifferentiableAt ℝ (fun v : Spacetime ↦ α (v 0) (v 1)) w :=
        DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α p.1 p.2) w
          (hα_cd.differentiable (by norm_num) (w 0, w 1))
          ((diffAt_coord'' 0 w).prodMk (diffAt_coord'' 1 w))
      have hd_α : DifferentiableAt ℝ (fun v : Spacetime ↦ α (v 0) (v 1) * (c * (v 2 - y))) w :=
        hd_α0.fun_mul ((differentiableAt_const _).fun_mul
          ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const _)))
      have hd_β0 : DifferentiableAt ℝ (fun v : Spacetime ↦ β (v 0) (v 2)) w :=
        DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β p.1 p.2) w
          (hβ_cd.differentiable (by norm_num) (w 0, w 2))
          ((diffAt_coord'' 0 w).prodMk (diffAt_coord'' 2 w))
      have hd_β : DifferentiableAt ℝ (fun v : Spacetime ↦ β (v 0) (v 2) * (c * (v 1 - x))) w :=
        hd_β0.fun_mul ((differentiableAt_const _).fun_mul
          ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const _)))
      have hd_ϕ : DifferentiableAt ℝ (fun v : Spacetime ↦ ϕ (v 0) (v 1) (v 2) (u₀ v)) w :=
        DifferentiableAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ ↦ ϕ q.1 q.2.1 q.2.2.1 q.2.2.2) w
          (hϕ_cd.differentiable (by norm_num) (w 0, w 1, w 2, u₀ w))
          ((diffAt_coord'' 0 w).prodMk ((diffAt_coord'' 1 w).prodMk
            ((diffAt_coord'' 2 w).prodMk (hu₀_cd.differentiable (by norm_num) w))))
      rw [pderiv_add ((hd_b.fun_add hd_α).fun_add hd_β) hd_ϕ,
        pderiv_add (hd_b.fun_add hd_α) hd_β, pderiv_add hd_b hd_α,
        pderiv_mul hd_b0 (differentiableAt_const p_t),
        pderiv_const p_t, mul_zero, add_zero,
        pderiv_one_var (hb_cd.differentiable (by norm_num)) 0 0 w,
        pderiv_mul hd_α0 ((differentiableAt_const _).fun_mul
          ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const _))),
        pderiv_two_var (hα_cd.of_le (by norm_num)) 0 1 0 (by decide) w,
        pderiv_const_mul _ ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const _)),
        pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const _), pderiv_coord, pderiv_const _,
        pderiv_mul hd_β0 ((differentiableAt_const _).fun_mul
          ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const _))),
        pderiv_two_var (hβ_cd.of_le (by norm_num)) 0 2 0 (by decide) w,
        pderiv_const_mul _ ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const _)),
        pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const _), pderiv_coord, pderiv_const _,
        pderiv_four_var (hϕ_cd.of_le (by norm_num)) (hu₀_cd.differentiable (by norm_num) w) 0]
      have hdt_u₀ := congrFun (pderiv_polyBase ξ c 0 0).1 w
      rw [dt_eq_pderiv'] at hdt_u₀
      rw [hdt_u₀]
      simp only [↓reduceIte, Fin.reduceEq, α_t, β_t, ϕ_t, ϕ_u, ξ]
      norm_num; ring
    have hdxy_b : dxy (fun w : Spacetime ↦ deriv b (w 0) * p_t) ![t, x, y] = 0 := by
      have hb1_d : Differentiable ℝ (deriv b) :=
        ((hb_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero
      have hy0 : dy (fun w : Spacetime ↦ deriv b (w 0) * p_t) = fun _ ↦ 0 := by
        ext w
        have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ deriv b (v 0)) w :=
          DifferentiableAt.comp (g := deriv b) w (hb1_d (w 0)) (diffAt_coord'' 0 w)
        rw [dy_eq_pderiv', pderiv_mul hd1 (differentiableAt_const p_t), pderiv_const p_t,
          pderiv_one_var hb1_d 0 2 w]; norm_num
      rw [dxy_def, hy0, dx_eq_pderiv', pderiv_const (0 : ℝ)]
    have hdxy_α : dxy (fun w : Spacetime ↦ α_t (w 0) (w 1) * (c * (w 2 - y))) ![t, x, y] =
        c * α_tx t x := by
      have hy_eq : dy (fun w : Spacetime ↦ α_t (w 0) (w 1) * (c * (w 2 - y))) =
          fun w : Spacetime ↦ c * α_t (w 0) (w 1) := by
        ext w; rw [dy_eq_pderiv']
        have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ α_t (v 0) (v 1)) w :=
          DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α_t p.1 p.2) w
            (hαt_cd.differentiable (by norm_num) (w 0, w 1))
            ((diffAt_coord'' 0 w).prodMk (diffAt_coord'' 1 w))
        have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ c * (v 2 - y)) w :=
          (differentiableAt_const c).fun_mul
            ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y))
        rw [pderiv_mul hd1 hd2,
          pderiv_two_var (hαt_cd.of_le (by norm_num)) 0 1 2 (by decide) w,
          pderiv_const_mul c ((diffAt_coord'' 2 w).fun_sub (differentiableAt_const y)),
          pderiv_sub (diffAt_coord'' 2 w) (differentiableAt_const y), pderiv_coord, pderiv_const y]
        norm_num; ring
      have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ α_t (v 0) (v 1)) ![t, x, y] :=
        DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ α_t p.1 p.2) ![t, x, y]
          (hαt_cd.differentiable (by norm_num) (t, x))
          ((diffAt_coord'' 0 ![t, x, y]).prodMk (diffAt_coord'' 1 ![t, x, y]))
      rw [dxy_def, hy_eq, dx_eq_pderiv', pderiv_const_mul c hd1,
        pderiv_two_var (hαt_cd.of_le (by norm_num)) 0 1 1 (by decide) ![t, x, y]]
      simp [α_tx]
    have hdxy_β : dxy (fun w : Spacetime ↦ β_t (w 0) (w 2) * (c * (w 1 - x))) ![t, x, y] =
        c * β_ty t y := by
      have hy_eq : dy (fun w : Spacetime ↦ β_t (w 0) (w 2) * (c * (w 1 - x))) =
          fun w : Spacetime ↦ β_ty (w 0) (w 2) * (c * (w 1 - x)) := by
        ext w; rw [dy_eq_pderiv']
        have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ β_t (v 0) (v 2)) w :=
          DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β_t p.1 p.2) w
            (hβt_cd.differentiable (by norm_num) (w 0, w 2))
            ((diffAt_coord'' 0 w).prodMk (diffAt_coord'' 2 w))
        have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ c * (v 1 - x)) w :=
          (differentiableAt_const c).fun_mul
            ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x))
        rw [pderiv_mul hd1 hd2,
          pderiv_two_var (hβt_cd.of_le (by norm_num)) 0 2 2 (by decide) w,
          pderiv_const_mul c ((diffAt_coord'' 1 w).fun_sub (differentiableAt_const x)),
          pderiv_sub (diffAt_coord'' 1 w) (differentiableAt_const x), pderiv_coord, pderiv_const x]
        simp [β_ty]
      have hβty_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ β_ty p.1 p.2) := by
        have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ β_t q.1 q.2) p (0, 1)) :=
          (hβt_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        have heq : (fun p : ℝ × ℝ ↦ β_ty p.1 p.2) =
            fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ β_t q.1 q.2) p (0, 1) := by
          ext p; have hp := hβt_cd.differentiable (by norm_num) p
          have hline : HasDerivAt (fun s ↦ (p.1, s)) (0, 1) p.2 :=
            (hasDerivAt_const (x := p.2) p.1).prodMk (hasDerivAt_id p.2)
          exact (hp.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
        rwa [heq]
      rw [dxy_def, hy_eq, dx_eq_pderiv']
      have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ β_ty (v 0) (v 2)) ![t, x, y] :=
        DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ β_ty p.1 p.2) ![t, x, y]
          (hβty_cd.differentiable (by norm_num) (t, y))
          ((diffAt_coord'' 0 ![t, x, y]).prodMk (diffAt_coord'' 2 ![t, x, y]))
      have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ c * (v 1 - x)) ![t, x, y] :=
        (differentiableAt_const c).fun_mul
          ((diffAt_coord'' 1 ![t, x, y]).fun_sub (differentiableAt_const x))
      rw [pderiv_mul hd1 hd2,
        pderiv_two_var hβty_cd 0 2 1 (by decide) ![t, x, y],
        pderiv_const_mul c ((diffAt_coord'' 1 ![t, x, y]).fun_sub (differentiableAt_const x)),
        pderiv_sub (diffAt_coord'' 1 ![t, x, y]) (differentiableAt_const x), pderiv_coord,
        pderiv_const x]
      simp; ring
    have hu₀x : dx u₀ ![t, x, y] = 0 := by simp [(pderiv_polyBase ξ c 0 0).2.1, u₀, ξ]
    have hu₀y : dy u₀ ![t, x, y] = 0 := by simp [(pderiv_polyBase ξ c 0 0).2.2, u₀, ξ]
    have hu₀0 : u₀ ![t, x, y] = u := by
      have h := congrFun (jet1Lift_polyBase_at ξ c 0 0) 3
      simpa [u₀, ξ] using h
    have hdxy_ϕt : dxy (fun w : Spacetime ↦ ϕ_t (w 0) (w 1) (w 2) (u₀ w)) ![t, x, y] =
        deriv (fun r ↦ deriv (fun s ↦ ϕ_t t r s u) y) x + deriv (fun s ↦ ϕ_t t x y s) u * c := by
      rw [dxy_four_var_of_grad_zero (hϕt_cd.of_le (by norm_num))
        (hu₀_cd.of_le (by norm_num)) hu₀x hu₀y, dxy_polyBase]
      simp [hu₀0]
    have hdxy_ϕu : dxy (fun w : Spacetime ↦ ϕ_u (w 0) (w 1) (w 2) (u₀ w) * p_t) ![t, x, y] =
        p_t * (deriv (fun r ↦ deriv (fun s ↦ ϕ_u t r s u) y) x +
          deriv (fun s ↦ ϕ_u t x y s) u * c) := by
      have hcd : ContDiffAt ℝ 2 (fun w : Spacetime ↦ ϕ_u (w 0) (w 1) (w 2) (u₀ w)) ![t, x, y] :=
        (hϕu_cd.of_le (by norm_num)).contDiffAt.comp ![t, x, y]
          ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
            ((contDiff_coord'' 2).contDiffAt.prodMk (hu₀_cd.of_le (by norm_num)).contDiffAt)))
      rw [show (fun w : Spacetime ↦ ϕ_u (w 0) (w 1) (w 2) (u₀ w) * p_t) =
          fun w : Spacetime ↦ p_t * ϕ_u (w 0) (w 1) (w 2) (u₀ w) by ext w; ring,
        dxy_const_mul p_t hcd,
        dxy_four_var_of_grad_zero (hϕu_cd.of_le (by norm_num))
          (hu₀_cd.of_le (by norm_num)) hu₀x hu₀y, dxy_polyBase]
      simp [hu₀0]
    have hcd1 : ContDiffAt ℝ 2 (fun w : Spacetime ↦ deriv b (w 0) * p_t) ![t, x, y] :=
      (((hb_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).contDiffAt.comp
        ![t, x, y] (contDiff_coord'' 0).contDiffAt).mul contDiffAt_const
    have hcd2 : ContDiffAt ℝ 2 (fun w : Spacetime ↦ α_t (w 0) (w 1) * (c * (w 2 - y))) ![t, x, y] :=
      (hαt_cd.contDiffAt.comp ![t, x, y]
        ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 1).contDiffAt)).mul
        (contDiffAt_const.mul ((contDiff_coord'' 2).contDiffAt.sub contDiffAt_const))
    have hcd3 : ContDiffAt ℝ 2 (fun w : Spacetime ↦ β_t (w 0) (w 2) * (c * (w 1 - x))) ![t, x, y] :=
      (hβt_cd.contDiffAt.comp ![t, x, y]
        ((contDiff_coord'' 0).contDiffAt.prodMk (contDiff_coord'' 2).contDiffAt)).mul
        (contDiffAt_const.mul ((contDiff_coord'' 1).contDiffAt.sub contDiffAt_const))
    have hcd4a : ContDiffAt ℝ 2 (fun w : Spacetime ↦ ϕ_t (w 0) (w 1) (w 2) (u₀ w)) ![t, x, y] :=
      (hϕt_cd.of_le (by norm_num)).contDiffAt.comp ![t, x, y]
        ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
          ((contDiff_coord'' 2).contDiffAt.prodMk (hu₀_cd.of_le (by norm_num)).contDiffAt)))
    have hcd4b : ContDiffAt ℝ 2
        (fun w : Spacetime ↦ ϕ_u (w 0) (w 1) (w 2) (u₀ w) * p_t) ![t, x, y] :=
      ((hϕu_cd.of_le (by norm_num)).contDiffAt.comp ![t, x, y]
        ((contDiff_coord'' 0).contDiffAt.prodMk ((contDiff_coord'' 1).contDiffAt.prodMk
          ((contDiff_coord'' 2).contDiffAt.prodMk (hu₀_cd.of_le (by norm_num)).contDiffAt)))).mul
        contDiffAt_const
    rw [hdt_q] at hlin
    rw [dxy_add (((hcd1.add hcd2).add hcd3).add hcd4a) hcd4b,
      dxy_add ((hcd1.add hcd2).add hcd3) hcd4a, dxy_add (hcd1.add hcd2) hcd3, dxy_add hcd1 hcd2,
      hdxy_b, hdxy_α, hdxy_β, hdxy_ϕt, hdxy_ϕu, zero_add] at hlin
    exact hlin
  have hϕ_txy : ∀ t x y u, deriv (fun r ↦ deriv (fun s ↦ ϕ_t t r s u) y) x = 0 := fun t x y u ↦ by
    simpa using hmain0 t x y u 0 0
  have hϕ_uxy : ∀ t x y u, deriv (fun r ↦ deriv (fun s ↦ ϕ_u t r s u) y) x = 0 := fun t x y u ↦ by
    have h0 := hmain0 t x y u 0 0; have h1 := hmain0 t x y u 1 0; linarith
  have hϕ_uu : ∀ t x y u, deriv (fun s ↦ ϕ_u t x y s) u = 0 := fun t x y u ↦ by
    have h0 := hmain0 t x y u 0 1; have h1 := hmain0 t x y u 1 1
    rw [hϕ_txy t x y u, hϕ_uxy t x y u] at h0 h1
    linarith
  have h_eqA : ∀ t x y u, α_tx t x + β_ty t y + deriv (fun s ↦ ϕ_t t x y s) u = 0 :=
    fun t x y u ↦ by
      have h := hmain0 t x y u 0 1; rw [hϕ_txy t x y u] at h; linarith
  have hϕ_lin : ∀ t x y u, ϕ t x y u = ϕ_u t x y 0 * u + ϕ t x y 0 := fun t x y u ↦ by
    have hf : ContDiff ℝ 2 (fun s ↦ ϕ t x y s) :=
      (hϕ_cd.of_le (by norm_num)).comp (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id)))
    have h := real_eq_affine_of_deriv2_zero hf (hϕ_uu t x y) u
    dsimp only [ϕ_u]; linarith
  have htu_comm : ∀ t x y, deriv (fun s ↦ ϕ_t t x y s) 0 = deriv (fun q ↦ ϕ_u q x y 0) t := by
    intro t x y
    let G : ℝ × ℝ → ℝ := fun p ↦ ϕ p.1 x y p.2
    have hG : ContDiff ℝ 2 G :=
      (hϕ_cd.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_snd)))
    have hp := hG.differentiable (by norm_num)
    have h1 : ∀ q s, deriv (fun r ↦ ϕ r x y s) q = fderiv ℝ G (q, s) (1, 0) := fun q s ↦ by
      have hline : HasDerivAt (fun r ↦ (r, s)) (1, 0) q :=
        (hasDerivAt_id q).prodMk (hasDerivAt_const (x := q) s)
      exact ((hp (q, s)).hasFDerivAt.comp_hasDerivAt q hline).deriv
    have h2 : ∀ q s, deriv (fun r ↦ ϕ q x y r) s = fderiv ℝ G (q, s) (0, 1) := fun q s ↦ by
      have hline : HasDerivAt (fun r ↦ (q, r)) (0, 1) s :=
        (hasDerivAt_const (x := s) q).prodMk (hasDerivAt_id s)
      exact ((hp (q, s)).hasFDerivAt.comp_hasDerivAt s hline).deriv
    have hsym := (hG.contDiffAt : ContDiffAt ℝ 2 G (t, 0)).isSymmSndFDerivAt (by norm_num)
    have hcd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) (t, 0) :=
      ((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero (t, 0)
    have hcd2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) (t, 0) :=
      ((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero (t, 0)
    have hd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (t, s) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) (t, 0) (0, 1)) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (x := (0 : ℝ)) t).prodMk (hasDerivAt_id (0 : ℝ))
      exact hcd1.hasFDerivAt.comp_hasDerivAt 0 hline
    have hd2 : HasDerivAt (fun q : ℝ ↦ fderiv ℝ G (q, 0) (0, 1))
        (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) (t, 0) (1, 0)) t := by
      have hline : HasDerivAt (fun q : ℝ ↦ (q, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const (x := t) (0 : ℝ))
      exact hcd2.hasFDerivAt.comp_hasDerivAt t hline
    have hclm1 : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) (t, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ G) (t, 0) (0, 1) (1, 0) := by
      have h := (((hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        (t, 0)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (t, 0))).fderiv
      simpa using congrFun (congrArg DFunLike.coe h) ((0 : ℝ), (1 : ℝ))
    have hclm2 : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) (t, 0) (1, 0) =
        fderiv ℝ (fderiv ℝ G) (t, 0) (1, 0) (0, 1) := by
      have h := (((hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        (t, 0)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (t, 0))).fderiv
      simpa using congrFun (congrArg DFunLike.coe h) ((1 : ℝ), (0 : ℝ))
    have heq1 : (fun s ↦ ϕ_t t x y s) = fun s ↦ fderiv ℝ G (t, s) (1, 0) := funext (h1 t)
    have heq2 : (fun q ↦ ϕ_u q x y 0) = fun q ↦ fderiv ℝ G (q, 0) (0, 1) :=
      funext fun q ↦ h2 q 0
    rw [heq1, heq2, hd1.deriv, hd2.deriv, hclm1, hclm2]
    exact hsym.eq (0, 1) (1, 0)
  refine ⟨hϕ_lin, fun t x y ↦ hϕ_txy t x y 0, fun t x y ↦ ?_⟩
  have h := h_eqA t x y 0
  rw [htu_comm t x y] at h
  exact h

end EulerVorticity

end Papers.arxiv_2507_22578

end
