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

public import Papers.arxiv_2507_22578.ContactJetPerturbation

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Fiber-Affine Reduction of Infinitesimal Contact Symmetries

This module carries out the third-order cubic jet perturbation analysis and derives the
fiber-affine normal form `contactSymmetry_fiber_affine` for any `C^4` infinitesimal contact
symmetry `\Phi : Jet1 → ℝ` of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` (`arXiv:2507.22578v1`,
Proposition 3, lines 288–314):
`\Phi(t, x, y, u, u_t, u_x, u_y) =`
`b(t) u_t + \alpha(t, x) u_x + \beta(t, y) u_y + \phi_0(t, x, y, u)`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.symB`
* `Papers.arxiv_2507_22578.EulerVorticity.symAlpha`
* `Papers.arxiv_2507_22578.EulerVorticity.symBeta`
* `Papers.arxiv_2507_22578.EulerVorticity.symBase`
* `Papers.arxiv_2507_22578.EulerVorticity.contactSymmetry_fiber_affine`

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

/-! ### 1. Cubic Jet Perturbations -/

private def cubicPerturb (ξ : Jet1) (b_ttx b_tty b_txx b_tyy : ℝ) (w : Spacetime) : ℝ :=
  (b_ttx / 2) * (w 0 - ξ 0) ^ 2 * (w 1 - ξ 1) +
  (b_tty / 2) * (w 0 - ξ 0) ^ 2 * (w 2 - ξ 2) +
  (b_txx / 2) * (w 0 - ξ 0) * (w 1 - ξ 1) ^ 2 +
  (b_tyy / 2) * (w 0 - ξ 0) * (w 2 - ξ 2) ^ 2

private lemma contDiff_cubicPerturb (ξ : Jet1) (b_ttx b_tty b_txx b_tyy : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) := by
  unfold cubicPerturb; fun_prop

private lemma diffAt_coord' (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma contDiff_coord' {n : ℕ∞ω} (i : Fin 3) :
    ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma contDiffAt_jcoord' {n : ℕ∞ω} (k : Fin 7) (ξ : Jet1) :
    ContDiffAt ℝ n (fun η : Jet1 ↦ η k) ξ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).contDiff.contDiffAt

private lemma diffAt_of_contDiff4 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : Spacetime → α} (hf : ContDiff ℝ 4 f) (z : Spacetime) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt : ContDiffAt ℝ 4 f z).differentiableAt (by norm_num)

private lemma diffAt_of_contDiff5 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : Spacetime → α} (hf : ContDiff ℝ 5 f) (z : Spacetime) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt : ContDiffAt ℝ 5 f z).differentiableAt (by norm_num)

private lemma diffAt_pderiv5 {f : Spacetime → ℝ} (hf : ContDiff ℝ 5 f) (i : Fin 3) (w : Spacetime) :
    DifferentiableAt ℝ (pderiv i f) w :=
  (contDiffAt_pderiv hf.contDiffAt (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma diffAt_pderiv_pderiv5 {f : Spacetime → ℝ} (hf : ContDiff ℝ 5 f) (i j : Fin 3)
    (w : Spacetime) : DifferentiableAt ℝ (pderiv i (pderiv j f)) w :=
  (contDiffAt_pderiv (contDiffAt_pderiv hf.contDiffAt (m := 3) (by norm_num)) (m := 1)
    (by norm_num)).differentiableAt one_ne_zero

private lemma pderiv_sub_coord (i : Fin 3) (k : Fin 3) (r : ℝ) (w : Spacetime) :
    pderiv i (fun v : Spacetime ↦ v k - r) w = if k = i then 1 else 0 := by
  rw [pderiv_sub (diffAt_coord' k w) (differentiableAt_const _), pderiv_coord, pderiv_const,
    sub_zero]

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl
private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl
private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiff_polyBase' (ξ : Jet1) (c a_yy a_ty : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (polyBase ξ c a_yy a_ty) := by
  have heq : polyBase ξ c a_yy a_ty = fun w : Spacetime ↦
      ξ 3 + ξ 4 * (w 0 - ξ 0) + ξ 5 * (w 1 - ξ 1) + ξ 6 * (w 2 - ξ 2) +
        c * (w 1 - ξ 1) * (w 2 - ξ 2) + (a_yy / 2) * (w 2 - ξ 2) ^ 2 +
        a_ty * (w 0 - ξ 0) * (w 2 - ξ 2) := funext fun w ↦ polyBase_def ξ c a_yy a_ty w
  rw [heq]; fun_prop

private lemma pderiv_cubicPerturb (ξ : Jet1) (b_ttx b_tty b_txx b_tyy : ℝ) :
    dt (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) =
      (fun w ↦ b_ttx * (w 0 - ξ 0) * (w 1 - ξ 1) + b_tty * (w 0 - ξ 0) * (w 2 - ξ 2) +
        (b_txx / 2) * (w 1 - ξ 1) ^ 2 + (b_tyy / 2) * (w 2 - ξ 2) ^ 2) ∧
    dx (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) =
      (fun w ↦ (b_ttx / 2) * (w 0 - ξ 0) ^ 2 + b_txx * (w 0 - ξ 0) * (w 1 - ξ 1)) ∧
    dy (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) =
      (fun w ↦ (b_tty / 2) * (w 0 - ξ 0) ^ 2 + b_tyy * (w 0 - ξ 0) * (w 2 - ξ 2)) := by
  have hp_all : ∀ (w : Spacetime) (i : Fin 3),
      pderiv i (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) w =
        (b_ttx * (w 0 - ξ 0) * (w 1 - ξ 1) + b_tty * (w 0 - ξ 0) * (w 2 - ξ 2) +
          (b_txx / 2) * (w 1 - ξ 1) ^ 2 + (b_tyy / 2) * (w 2 - ξ 2) ^ 2) *
          (if (0 : Fin 3) = i then 1 else 0) +
        ((b_ttx / 2) * (w 0 - ξ 0) ^ 2 + b_txx * (w 0 - ξ 0) * (w 1 - ξ 1)) *
          (if (1 : Fin 3) = i then 1 else 0) +
        ((b_tty / 2) * (w 0 - ξ 0) ^ 2 + b_tyy * (w 0 - ξ 0) * (w 2 - ξ 2)) *
          (if (2 : Fin 3) = i then 1 else 0) := by
    intro w i
    have hd0 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 0 - ξ 0) w :=
      (diffAt_coord' 0 w).fun_sub (differentiableAt_const _)
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1 - ξ 1) w :=
      (diffAt_coord' 1 w).fun_sub (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2 - ξ 2) w :=
      (diffAt_coord' 2 w).fun_sub (differentiableAt_const _)
    let g1 : Spacetime → ℝ := fun v ↦ (b_ttx / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0)) * (v 1 - ξ 1)
    let g2 : Spacetime → ℝ := fun v ↦ (b_tty / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0)) * (v 2 - ξ 2)
    let g3 : Spacetime → ℝ := fun v ↦ (b_txx / 2) * (v 0 - ξ 0) * ((v 1 - ξ 1) * (v 1 - ξ 1))
    let g4 : Spacetime → ℝ := fun v ↦ (b_tyy / 2) * (v 0 - ξ 0) * ((v 2 - ξ 2) * (v 2 - ξ 2))
    have hdg1 : DifferentiableAt ℝ g1 w :=
      ((differentiableAt_const _).fun_mul (hd0.fun_mul hd0)).fun_mul hd1
    have hdg2 : DifferentiableAt ℝ g2 w :=
      ((differentiableAt_const _).fun_mul (hd0.fun_mul hd0)).fun_mul hd2
    have hdg3 : DifferentiableAt ℝ g3 w :=
      ((differentiableAt_const _).fun_mul hd0).fun_mul (hd1.fun_mul hd1)
    have hdg4 : DifferentiableAt ℝ g4 w :=
      ((differentiableAt_const _).fun_mul hd0).fun_mul (hd2.fun_mul hd2)
    have heq : cubicPerturb ξ b_ttx b_tty b_txx b_tyy =
        fun v ↦ ((g1 v + g2 v) + g3 v) + g4 v := by
      ext v; simp only [cubicPerturb, g1, g2, g3, g4]; ring
    rw [heq, pderiv_add ((hdg1.fun_add hdg2).fun_add hdg3) hdg4,
      pderiv_add (hdg1.fun_add hdg2) hdg3, pderiv_add hdg1 hdg2]
    have hg1_p : pderiv i g1 w =
        b_ttx * (w 0 - ξ 0) * (w 1 - ξ 1) * (if (0 : Fin 3) = i then 1 else 0) +
        (b_ttx / 2) * (w 0 - ξ 0) ^ 2 * (if (1 : Fin 3) = i then 1 else 0) := by
      rw [show g1 = fun v ↦ ((b_ttx / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0))) * (v 1 - ξ 1) from rfl,
        pderiv_mul ((differentiableAt_const _).fun_mul (hd0.fun_mul hd0)) hd1,
        pderiv_const_mul _ (hd0.fun_mul hd0), pderiv_mul hd0 hd0,
        pderiv_sub_coord i 0, pderiv_sub_coord i 1]
      simp only [eq_comm]; ring
    have hg2_p : pderiv i g2 w =
        b_tty * (w 0 - ξ 0) * (w 2 - ξ 2) * (if (0 : Fin 3) = i then 1 else 0) +
        (b_tty / 2) * (w 0 - ξ 0) ^ 2 * (if (2 : Fin 3) = i then 1 else 0) := by
      rw [show g2 = fun v ↦ ((b_tty / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0))) * (v 2 - ξ 2) from rfl,
        pderiv_mul ((differentiableAt_const _).fun_mul (hd0.fun_mul hd0)) hd2,
        pderiv_const_mul _ (hd0.fun_mul hd0), pderiv_mul hd0 hd0,
        pderiv_sub_coord i 0, pderiv_sub_coord i 2]
      simp only [eq_comm]; ring
    have hg3_p : pderiv i g3 w =
        (b_txx / 2) * (w 1 - ξ 1) ^ 2 * (if (0 : Fin 3) = i then 1 else 0) +
        b_txx * (w 0 - ξ 0) * (w 1 - ξ 1) * (if (1 : Fin 3) = i then 1 else 0) := by
      rw [show g3 = fun v ↦ ((b_txx / 2) * (v 0 - ξ 0)) * ((v 1 - ξ 1) * (v 1 - ξ 1)) from rfl,
        pderiv_mul ((differentiableAt_const _).fun_mul hd0) (hd1.fun_mul hd1),
        pderiv_const_mul _ hd0, pderiv_mul hd1 hd1,
        pderiv_sub_coord i 0, pderiv_sub_coord i 1]
      simp only [eq_comm]; ring
    have hg4_p : pderiv i g4 w =
        (b_tyy / 2) * (w 2 - ξ 2) ^ 2 * (if (0 : Fin 3) = i then 1 else 0) +
        b_tyy * (w 0 - ξ 0) * (w 2 - ξ 2) * (if (2 : Fin 3) = i then 1 else 0) := by
      rw [show g4 = fun v ↦ ((b_tyy / 2) * (v 0 - ξ 0)) * ((v 2 - ξ 2) * (v 2 - ξ 2)) from rfl,
        pderiv_mul ((differentiableAt_const _).fun_mul hd0) (hd2.fun_mul hd2),
        pderiv_const_mul _ hd0, pderiv_mul hd2 hd2,
        pderiv_sub_coord i 0, pderiv_sub_coord i 2]
      simp only [eq_comm]; ring
    rw [hg1_p, hg2_p, hg3_p, hg4_p]; ring
  refine ⟨?_, ?_, ?_⟩
  · ext w; rw [dt_eq_pderiv, hp_all]; norm_num
  · ext w; rw [dx_eq_pderiv, hp_all]; norm_num
  · ext w; rw [dy_eq_pderiv, hp_all]; norm_num

private lemma dxy_cubicPerturb (ξ : Jet1) (b_ttx b_tty b_txx b_tyy : ℝ) (w : Spacetime) :
    dxy (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) w = 0 := by
  have hd0 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 0 - ξ 0) w :=
    (diffAt_coord' 0 w).fun_sub (differentiableAt_const _)
  have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2 - ξ 2) w :=
    (diffAt_coord' 2 w).fun_sub (differentiableAt_const _)
  have hrew : (fun v : Spacetime ↦
      (b_tty / 2) * (v 0 - ξ 0) ^ 2 + b_tyy * (v 0 - ξ 0) * (v 2 - ξ 2)) =
      fun v ↦ (b_tty / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0)) +
        (b_tyy * (v 0 - ξ 0)) * (v 2 - ξ 2) := by ext v; ring
  rw [dxy_def, (pderiv_cubicPerturb ξ b_ttx b_tty b_txx b_tyy).2.2, hrew, dx_eq_pderiv,
    pderiv_add ((differentiableAt_const _).fun_mul (hd0.fun_mul hd0))
      (((differentiableAt_const _).fun_mul hd0).fun_mul hd2),
    pderiv_const_mul _ (hd0.fun_mul hd0), pderiv_mul hd0 hd0,
    pderiv_mul ((differentiableAt_const _).fun_mul hd0) hd2, pderiv_const_mul _ hd0,
    pderiv_sub_coord 1 0, pderiv_sub_coord 1 2]
  norm_num

private lemma cubicPerturb_vanish_ord2 (ξ : Jet1) (b_ttx b_tty b_txx b_tyy : ℝ) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let h := cubicPerturb ξ b_ttx b_tty b_txx b_tyy
    h z₀ = 0 ∧
    (∀ i : Fin 3, pderiv i h z₀ = 0) ∧
    (∀ a b : Fin 3, pderiv a (pderiv b h) z₀ = 0) := by
  intro z₀ h
  rcases pderiv_cubicPerturb ξ b_ttx b_tty b_txx b_tyy with ⟨hdt, hdx, hdy⟩
  have hh0 : h z₀ = 0 := by simp [h, cubicPerturb, z₀]
  have hh1 : ∀ i : Fin 3, pderiv i h z₀ = 0 := by
    intro i; fin_cases i
    · dsimp only [h]; change dt (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) z₀ = 0; simp [hdt, z₀]
    · dsimp only [h]; change dx (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) z₀ = 0; simp [hdx, z₀]
    · dsimp only [h]; change dy (cubicPerturb ξ b_ttx b_tty b_txx b_tyy) z₀ = 0; simp [hdy, z₀]
  have hd0 : ∀ w, DifferentiableAt ℝ (fun v : Spacetime ↦ v 0 - ξ 0) w := fun w ↦
    (diffAt_coord' 0 w).fun_sub (differentiableAt_const _)
  have hd1 : ∀ w, DifferentiableAt ℝ (fun v : Spacetime ↦ v 1 - ξ 1) w := fun w ↦
    (diffAt_coord' 1 w).fun_sub (differentiableAt_const _)
  have hd2 : ∀ w, DifferentiableAt ℝ (fun v : Spacetime ↦ v 2 - ξ 2) w := fun w ↦
    (diffAt_coord' 2 w).fun_sub (differentiableAt_const _)
  have hh2 : ∀ a b : Fin 3, pderiv a (pderiv b h) z₀ = 0 := by
    intro a b
    fin_cases b
    · dsimp only [h]; change pderiv a (dt (cubicPerturb ξ b_ttx b_tty b_txx b_tyy)) z₀ = 0
      rw [hdt, show (fun w : Spacetime ↦ b_ttx * (w 0 - ξ 0) * (w 1 - ξ 1) +
          b_tty * (w 0 - ξ 0) * (w 2 - ξ 2) + (b_txx / 2) * (w 1 - ξ 1) ^ 2 +
          (b_tyy / 2) * (w 2 - ξ 2) ^ 2) = fun w ↦
          (((b_ttx * (w 0 - ξ 0)) * (w 1 - ξ 1) + (b_tty * (w 0 - ξ 0)) * (w 2 - ξ 2)) +
            (b_txx / 2) * ((w 1 - ξ 1) * (w 1 - ξ 1))) +
            (b_tyy / 2) * ((w 2 - ξ 2) * (w 2 - ξ 2)) by ext w; ring]
      have h1 := ((differentiableAt_const (x := z₀) b_ttx).fun_mul (hd0 z₀)).fun_mul (hd1 z₀)
      have h2 := ((differentiableAt_const (x := z₀) b_tty).fun_mul (hd0 z₀)).fun_mul (hd2 z₀)
      have h3 := (differentiableAt_const (x := z₀) (b_txx / 2)).fun_mul ((hd1 z₀).fun_mul (hd1 z₀))
      have h4 := (differentiableAt_const (x := z₀) (b_tyy / 2)).fun_mul ((hd2 z₀).fun_mul (hd2 z₀))
      rw [pderiv_add ((h1.fun_add h2).fun_add h3) h4, pderiv_add (h1.fun_add h2) h3,
        pderiv_add h1 h2,
        pderiv_mul ((differentiableAt_const b_ttx).fun_mul (hd0 z₀)) (hd1 z₀),
        pderiv_mul ((differentiableAt_const b_tty).fun_mul (hd0 z₀)) (hd2 z₀),
        pderiv_const_mul (b_txx / 2) ((hd1 z₀).fun_mul (hd1 z₀)), pderiv_mul (hd1 z₀) (hd1 z₀),
        pderiv_const_mul (b_tyy / 2) ((hd2 z₀).fun_mul (hd2 z₀)), pderiv_mul (hd2 z₀) (hd2 z₀)]
      simp [z₀]
    · dsimp only [h]; change pderiv a (dx (cubicPerturb ξ b_ttx b_tty b_txx b_tyy)) z₀ = 0
      rw [hdx, show (fun w : Spacetime ↦ (b_ttx / 2) * (w 0 - ξ 0) ^ 2 +
          b_txx * (w 0 - ξ 0) * (w 1 - ξ 1)) = fun w ↦
          (b_ttx / 2) * ((w 0 - ξ 0) * (w 0 - ξ 0)) + (b_txx * (w 0 - ξ 0)) * (w 1 - ξ 1) by
        ext w; ring]
      have h1 := (differentiableAt_const (x := z₀) (b_ttx / 2)).fun_mul ((hd0 z₀).fun_mul (hd0 z₀))
      have h2 := ((differentiableAt_const (x := z₀) b_txx).fun_mul (hd0 z₀)).fun_mul (hd1 z₀)
      rw [pderiv_add h1 h2,
        pderiv_const_mul (b_ttx / 2) ((hd0 z₀).fun_mul (hd0 z₀)), pderiv_mul (hd0 z₀) (hd0 z₀),
        pderiv_mul ((differentiableAt_const b_txx).fun_mul (hd0 z₀)) (hd1 z₀)]
      simp [z₀]
    · dsimp only [h]; change pderiv a (dy (cubicPerturb ξ b_ttx b_tty b_txx b_tyy)) z₀ = 0
      rw [hdy, show (fun w : Spacetime ↦ (b_tty / 2) * (w 0 - ξ 0) ^ 2 +
          b_tyy * (w 0 - ξ 0) * (w 2 - ξ 2)) = fun w ↦
          (b_tty / 2) * ((w 0 - ξ 0) * (w 0 - ξ 0)) + (b_tyy * (w 0 - ξ 0)) * (w 2 - ξ 2) by
        ext w; ring]
      have h1 := (differentiableAt_const (x := z₀) (b_tty / 2)).fun_mul ((hd0 z₀).fun_mul (hd0 z₀))
      have h2 := ((differentiableAt_const (x := z₀) b_tyy).fun_mul (hd0 z₀)).fun_mul (hd2 z₀)
      rw [pderiv_add h1 h2,
        pderiv_const_mul (b_tty / 2) ((hd0 z₀).fun_mul (hd0 z₀)), pderiv_mul (hd0 z₀) (hd0 z₀),
        pderiv_mul ((differentiableAt_const b_tyy).fun_mul (hd0 z₀)) (hd2 z₀)]
      simp [z₀]
  exact ⟨hh0, hh1, hh2⟩

private lemma dxy_mul_of_vanish_zero {f G : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ 2 f z) (hG : ContDiffAt ℝ 2 G z)
    (hf0 : f z = 0) (hfdxy : dxy f z = 0) :
    dxy (fun w ↦ f w * G w) z = dx f z * dy G z + dy f z * dx G z := by
  rw [dxy_mul hf hG, hf0, hfdxy]; ring

private lemma pderiv_comp_jet1_sub' {G : Jet1 → ℝ} {γ₁ γ₀ : Spacetime → Jet1} {z : Spacetime}
    {i : Fin 3} (hG : DifferentiableAt ℝ G (γ₀ z)) (hγ₁ : DifferentiableAt ℝ γ₁ z)
    (hγ₀ : DifferentiableAt ℝ γ₀ z) (h0 : γ₁ z = γ₀ z)
    (h1 : ∀ k : Fin 7, pderiv i (fun w ↦ γ₁ w k) z = pderiv i (fun w ↦ γ₀ w k) z) :
    pderiv i (G ∘ γ₁) z = pderiv i (G ∘ γ₀) z := by
  have hG1 : DifferentiableAt ℝ G (γ₁ z) := h0 ▸ hG
  rw [pderiv_comp_jet1 hG1 hγ₁ i, pderiv_comp_jet1 hG hγ₀ i, h0]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h1 k]

private lemma contDiff_jet1Lift4 {u : Spacetime → ℝ} (hu : ContDiff ℝ 5 u) :
    ContDiff ℝ 4 (jet1Lift u) := by
  rw [contDiff_pi]; intro k; fin_cases k <;>
    [exact contDiff_coord' 0; exact contDiff_coord' 1; exact contDiff_coord' 2;
     exact hu.of_le (by norm_num); exact contDiff_pderiv hu le_rfl;
     exact contDiff_pderiv hu le_rfl; exact contDiff_pderiv hu le_rfl]

private lemma jet1Lift_perturb_zero_first {u0 h : Spacetime → ℝ} (hu0 : ContDiff ℝ 5 u0)
    (hh : ContDiff ℝ 5 h) {z₀ : Spacetime} (hh0 : h z₀ = 0)
    (hh1 : ∀ i : Fin 3, pderiv i h z₀ = 0)
    (hh2 : ∀ a b : Fin 3, pderiv a (pderiv b h) z₀ = 0) :
    let γ₀ := jet1Lift u0
    let γ₁ := jet1Lift (fun w ↦ u0 w + h w)
    γ₁ z₀ = γ₀ z₀ ∧
    (∀ j k, pderiv j (fun w ↦ γ₁ w k) z₀ = pderiv j (fun w ↦ γ₀ w k) z₀) := by
  intro γ₀ γ₁
  have hγ₀_cd : ContDiff ℝ 4 γ₀ := contDiff_jet1Lift4 hu0
  have h0_γ : γ₁ z₀ = γ₀ z₀ := by
    have hu0d := diffAt_of_contDiff5 hu0 z₀
    have hhd := diffAt_of_contDiff5 hh z₀
    ext k; fin_cases k
    · rfl
    · rfl
    · rfl
    · change u0 z₀ + h z₀ = u0 z₀; exact add_eq_left.mpr hh0
    · change pderiv 0 (fun w ↦ u0 w + h w) z₀ = pderiv 0 u0 z₀
      rw [pderiv_add hu0d hhd, hh1 0, add_zero]
    · change pderiv 1 (fun w ↦ u0 w + h w) z₀ = pderiv 1 u0 z₀
      rw [pderiv_add hu0d hhd, hh1 1, add_zero]
    · change pderiv 2 (fun w ↦ u0 w + h w) z₀ = pderiv 2 u0 z₀
      rw [pderiv_add hu0d hhd, hh1 2, add_zero]
  have h1_γ : ∀ j k, pderiv j (fun w ↦ γ₁ w k) z₀ = pderiv j (fun w ↦ γ₀ w k) z₀ := by
    intro j k
    have heq : (fun w ↦ γ₁ w k) = fun w ↦ γ₀ w k + ![0, 0, 0, h w, dt h w, dx h w, dy h w] k := by
      ext w; fin_cases k
      · change w 0 = w 0 + 0; ring
      · change w 1 = w 1 + 0; ring
      · change w 2 = w 2 + 0; ring
      · rfl
      · change pderiv 0 (fun v ↦ u0 v + h v) w = pderiv 0 u0 w + dt h w
        rw [pderiv_add (diffAt_of_contDiff5 hu0 w) (diffAt_of_contDiff5 hh w)]
      · change pderiv 1 (fun v ↦ u0 v + h v) w = pderiv 1 u0 w + dx h w
        rw [pderiv_add (diffAt_of_contDiff5 hu0 w) (diffAt_of_contDiff5 hh w)]
      · change pderiv 2 (fun v ↦ u0 v + h v) w = pderiv 2 u0 w + dy h w
        rw [pderiv_add (diffAt_of_contDiff5 hu0 w) (diffAt_of_contDiff5 hh w)]
    have hdk : DifferentiableAt ℝ (fun w ↦ ![0, 0, 0, h w, dt h w, dx h w, dy h w] k) z₀ := by
      fin_cases k
      · exact differentiableAt_const 0
      · exact differentiableAt_const 0
      · exact differentiableAt_const 0
      · exact diffAt_of_contDiff5 hh z₀
      · exact diffAt_pderiv5 hh 0 z₀
      · exact diffAt_pderiv5 hh 1 z₀
      · exact diffAt_pderiv5 hh 2 z₀
    have hpk0 : pderiv j (fun w ↦ ![0, 0, 0, h w, dt h w, dx h w, dy h w] k) z₀ = 0 := by
      fin_cases k
      · exact pderiv_const 0
      · exact pderiv_const 0
      · exact pderiv_const 0
      · exact hh1 j
      · exact hh2 j 0
      · exact hh2 j 1
      · exact hh2 j 2
    have hk0 : DifferentiableAt ℝ (fun w ↦ γ₀ w k) z₀ :=
      ((contDiffAt_jcoord' (n := 1) k (γ₀ z₀)).differentiableAt one_ne_zero).comp z₀
        (diffAt_of_contDiff4 hγ₀_cd z₀)
    rw [heq]; exact (pderiv_add hk0 hdk).trans (by rw [hpk0, add_zero])
  exact ⟨h0_γ, h1_γ⟩

private lemma dxy_cubicPerturb_rem {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (ξ : Jet1) (c a_yy a_ty b_ttx b_tty b_txx b_tyy : ℝ) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let u0 := polyBase ξ c a_yy a_ty
    let h := cubicPerturb ξ b_ttx b_tty b_txx b_tyy
    let γ₀ := jet1Lift u0
    let γ₁ := jet1Lift (fun w ↦ u0 w + h w)
    dxy (fun w ↦ dt h w * jpderiv 3 Φ (γ₁ w) + dt (dt h) w * jpderiv 4 Φ (γ₁ w) +
        dt (dx h) w * jpderiv 5 Φ (γ₁ w) + dt (dy h) w * jpderiv 6 Φ (γ₁ w)) z₀ =
      b_ttx * dy (jpderiv 4 Φ ∘ γ₀) z₀ + b_tty * dx (jpderiv 4 Φ ∘ γ₀) z₀ +
      b_txx * dy (jpderiv 5 Φ ∘ γ₀) z₀ + b_tyy * dx (jpderiv 6 Φ ∘ γ₀) z₀ := by
  intro z₀ u0 h γ₀ γ₁
  have hh : ContDiff ℝ 5 h := contDiff_cubicPerturb ξ b_ttx b_tty b_txx b_tyy
  obtain ⟨hh0, hh1, hh2⟩ := cubicPerturb_vanish_ord2 ξ b_ttx b_tty b_txx b_tyy
  have hu0_cd : ContDiff ℝ 5 u0 := contDiff_polyBase' ξ c a_yy a_ty
  have hu1_cd : ContDiff ℝ 5 (fun w ↦ u0 w + h w) := hu0_cd.add hh
  have hγ₀_cd : ContDiff ℝ 4 γ₀ := contDiff_jet1Lift4 hu0_cd
  have hγ₁_cd : ContDiff ℝ 4 γ₁ := contDiff_jet1Lift4 hu1_cd
  obtain ⟨h0_γ, h1_γ⟩ := jet1Lift_perturb_zero_first hu0_cd hh hh0 hh1 hh2
  rcases pderiv_cubicPerturb ξ b_ttx b_tty b_txx b_tyy with ⟨hdt_h, hdx_h, hdy_h⟩
  have h_dth_cd : ContDiff ℝ 4 (dt h) := contDiff_pderiv hh (by norm_num)
  have h_dxh_cd : ContDiff ℝ 4 (dx h) := contDiff_pderiv hh (by norm_num)
  have h_dyh_cd : ContDiff ℝ 4 (dy h) := contDiff_pderiv hh (by norm_num)
  have hjp_cd : ∀ k : Fin 7, ContDiffAt ℝ 2 (fun w ↦ jpderiv k Φ (γ₁ w)) z₀ := fun k ↦
    ((contDiff_jpderiv hΦ (m := 3) (by norm_num)).of_le (by norm_num)).contDiffAt.comp z₀
      (hγ₁_cd.contDiffAt.of_le (by norm_num))
  have ht3 : dxy (fun w ↦ dt h w * jpderiv 3 Φ (γ₁ w)) z₀ = 0 := by
    rw [dxy_mul (h_dth_cd.contDiffAt.of_le (by norm_num)) (hjp_cd 3)]
    have h1 : dt h z₀ = 0 := hh1 0
    have h2 : dx (dt h) z₀ = 0 := hh2 1 0
    have h3 : dy (dt h) z₀ = 0 := hh2 2 0
    have h4 : dxy (dt h) z₀ = 0 := by
      rw [← dt_dxy_eq_dxy_dt (hh.contDiffAt.of_le (by norm_num)),
        show dxy h = fun _ ↦ 0 from funext (dxy_cubicPerturb ξ b_ttx b_tty b_txx b_tyy),
        dt_eq_pderiv, pderiv_const (0 : ℝ)]
    rw [h1, h2, h3, h4]; ring
  have hd_c0 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 0 - ξ 0) z₀ :=
    (diffAt_coord' 0 z₀).fun_sub (differentiableAt_const (ξ 0))
  have hd_c1 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1 - ξ 1) z₀ :=
    (diffAt_coord' 1 z₀).fun_sub (differentiableAt_const (ξ 1))
  have hd_c2 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2 - ξ 2) z₀ :=
    (diffAt_coord' 2 z₀).fun_sub (differentiableAt_const (ξ 2))
  have ht4 : dxy (fun w ↦ dt (dt h) w * jpderiv 4 Φ (γ₁ w)) z₀ =
      b_ttx * dy (jpderiv 4 Φ ∘ γ₀) z₀ + b_tty * dx (jpderiv 4 Φ ∘ γ₀) z₀ := by
    have hdtt_eq : dt (dt h) = fun w ↦ b_ttx * (w 1 - ξ 1) + b_tty * (w 2 - ξ 2) := by
      ext w; change pderiv 0 (dt h) w = _; rw [hdt_h]
      have ha := ((differentiableAt_const (x := w) b_ttx).fun_mul
        ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
        ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
      have hb := ((differentiableAt_const (x := w) b_tty).fun_mul
        ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
        ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
      have hc := (differentiableAt_const (x := w) (b_txx / 2)).fun_mul
        (((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))).fun_mul
          ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))))
      have hd := (differentiableAt_const (x := w) (b_tyy / 2)).fun_mul
        (((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))).fun_mul
          ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))))
      rw [show (fun v : Spacetime ↦ b_ttx * (v 0 - ξ 0) * (v 1 - ξ 1) +
          b_tty * (v 0 - ξ 0) * (v 2 - ξ 2) + (b_txx / 2) * (v 1 - ξ 1) ^ 2 +
          (b_tyy / 2) * (v 2 - ξ 2) ^ 2) = fun v ↦
          (((b_ttx * (v 0 - ξ 0)) * (v 1 - ξ 1) + (b_tty * (v 0 - ξ 0)) * (v 2 - ξ 2)) +
            (b_txx / 2) * ((v 1 - ξ 1) * (v 1 - ξ 1))) +
            (b_tyy / 2) * ((v 2 - ξ 2) * (v 2 - ξ 2)) by ext v; ring,
        pderiv_add ((ha.fun_add hb).fun_add hc) hd, pderiv_add (ha.fun_add hb) hc,
        pderiv_add ha hb,
        pderiv_mul ((differentiableAt_const b_ttx).fun_mul
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
          ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
        pderiv_const_mul b_ttx ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
        pderiv_mul ((differentiableAt_const b_tty).fun_mul
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
          ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
        pderiv_const_mul b_tty ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
        pderiv_const_mul (b_txx / 2)
          (((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))).fun_mul
            ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))),
        pderiv_mul ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
          ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
        pderiv_const_mul (b_tyy / 2)
          (((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))).fun_mul
            ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))),
        pderiv_mul ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
          ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
        pderiv_sub_coord 0 0, pderiv_sub_coord 0 1, pderiv_sub_coord 0 2]
      norm_num
    change dxy (fun w ↦ pderiv 0 (dt h) w * jpderiv 4 Φ (γ₁ w)) z₀ = _
    rw [dxy_mul_of_vanish_zero ((contDiffAt_pderiv h_dth_cd.contDiffAt (m := 2) (by norm_num)))
      (hjp_cd 4) (by change dt (dt h) z₀ = 0; rw [hdtt_eq]; simp [z₀])
      (by have h0 : dy (dt (dt h)) = fun _ ↦ b_tty := by
            ext w
            have hw1 := (diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))
            have hw2 := (diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))
            rw [hdtt_eq, dy_eq_pderiv,
              pderiv_add ((differentiableAt_const _).fun_mul hw1)
                ((differentiableAt_const _).fun_mul hw2),
              pderiv_const_mul _ hw1, pderiv_const_mul _ hw2,
              pderiv_sub_coord 2 1, pderiv_sub_coord 2 2]; norm_num
          rw [dxy_def, h0, dx_eq_pderiv, pderiv_const])]
    have hdx4 : dx (pderiv 0 (dt h)) z₀ = b_ttx := by
      change dx (dt (dt h)) z₀ = b_ttx
      rw [hdtt_eq, dx_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul hd_c1)
        ((differentiableAt_const _).fun_mul hd_c2),
        pderiv_const_mul _ hd_c1, pderiv_const_mul _ hd_c2,
        pderiv_sub_coord 1 1, pderiv_sub_coord 1 2]; norm_num
    have hdy4 : dy (pderiv 0 (dt h)) z₀ = b_tty := by
      change dy (dt (dt h)) z₀ = b_tty
      rw [hdtt_eq, dy_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul hd_c1)
        ((differentiableAt_const _).fun_mul hd_c2),
        pderiv_const_mul _ hd_c1, pderiv_const_mul _ hd_c2,
        pderiv_sub_coord 2 1, pderiv_sub_coord 2 2]; norm_num
    have hG_diff : DifferentiableAt ℝ (jpderiv 4 Φ) (γ₀ z₀) :=
      ((contDiff_jpderiv hΦ (m := 3) (by norm_num)).contDiffAt.differentiableAt (by norm_num))
    have hp_y : dy (fun w ↦ jpderiv 4 Φ (γ₁ w)) z₀ = dy (jpderiv 4 Φ ∘ γ₀) z₀ :=
      pderiv_comp_jet1_sub' hG_diff (diffAt_of_contDiff4 hγ₁_cd z₀)
        (diffAt_of_contDiff4 hγ₀_cd z₀) h0_γ (h1_γ 2)
    have hp_x : dx (fun w ↦ jpderiv 4 Φ (γ₁ w)) z₀ = dx (jpderiv 4 Φ ∘ γ₀) z₀ :=
      pderiv_comp_jet1_sub' hG_diff (diffAt_of_contDiff4 hγ₁_cd z₀)
        (diffAt_of_contDiff4 hγ₀_cd z₀) h0_γ (h1_γ 1)
    rw [hdx4, hdy4, hp_y, hp_x]
  have ht5 : dxy (fun w ↦ dt (dx h) w * jpderiv 5 Φ (γ₁ w)) z₀ =
      b_txx * dy (jpderiv 5 Φ ∘ γ₀) z₀ := by
    have hdtx_eq : dt (dx h) = fun w ↦ b_ttx * (w 0 - ξ 0) + b_txx * (w 1 - ξ 1) := by
      ext w; change pderiv 0 (dx h) w = _; rw [hdx_h]
      have ha := (differentiableAt_const (x := w) (b_ttx / 2)).fun_mul
        (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
      have hb := ((differentiableAt_const (x := w) b_txx).fun_mul
        ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
        ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
      rw [show (fun v : Spacetime ↦ (b_ttx / 2) * (v 0 - ξ 0) ^ 2 +
          b_txx * (v 0 - ξ 0) * (v 1 - ξ 1)) = fun v ↦
          (b_ttx / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0)) + (b_txx * (v 0 - ξ 0)) * (v 1 - ξ 1) by
        ext v; ring,
        pderiv_add ha hb,
        pderiv_const_mul (b_ttx / 2)
          (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))),
        pderiv_mul ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
        pderiv_mul ((differentiableAt_const b_txx).fun_mul
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
          ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
        pderiv_const_mul b_txx ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
        pderiv_sub_coord 0 0, pderiv_sub_coord 0 1]
      norm_num; ring
    change dxy (fun w ↦ pderiv 0 (dx h) w * jpderiv 5 Φ (γ₁ w)) z₀ = _
    rw [dxy_mul_of_vanish_zero ((contDiffAt_pderiv h_dxh_cd.contDiffAt (m := 2) (by norm_num)))
      (hjp_cd 5) (by change dt (dx h) z₀ = 0; rw [hdtx_eq]; simp [z₀])
      (by have h0 : dy (dt (dx h)) = fun _ ↦ 0 := by
            ext w
            have hw0 := (diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))
            have hw1 := (diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))
            rw [hdtx_eq, dy_eq_pderiv,
              pderiv_add ((differentiableAt_const _).fun_mul hw0)
                ((differentiableAt_const _).fun_mul hw1),
              pderiv_const_mul _ hw0, pderiv_const_mul _ hw1,
              pderiv_sub_coord 2 0, pderiv_sub_coord 2 1]; norm_num
          rw [dxy_def, h0, dx_eq_pderiv, pderiv_const])]
    have hdx5 : dx (pderiv 0 (dx h)) z₀ = b_txx := by
      change dx (dt (dx h)) z₀ = b_txx
      rw [hdtx_eq, dx_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul hd_c0)
        ((differentiableAt_const _).fun_mul hd_c1),
        pderiv_const_mul _ hd_c0, pderiv_const_mul _ hd_c1,
        pderiv_sub_coord 1 0, pderiv_sub_coord 1 1]; norm_num
    have hdy5 : dy (pderiv 0 (dx h)) z₀ = 0 := by
      change dy (dt (dx h)) z₀ = 0
      rw [hdtx_eq, dy_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul hd_c0)
        ((differentiableAt_const _).fun_mul hd_c1),
        pderiv_const_mul _ hd_c0, pderiv_const_mul _ hd_c1,
        pderiv_sub_coord 2 0, pderiv_sub_coord 2 1]; norm_num
    have hG_diff : DifferentiableAt ℝ (jpderiv 5 Φ) (γ₀ z₀) :=
      ((contDiff_jpderiv hΦ (m := 3) (by norm_num)).contDiffAt.differentiableAt (by norm_num))
    have hp_y : dy (fun w ↦ jpderiv 5 Φ (γ₁ w)) z₀ = dy (jpderiv 5 Φ ∘ γ₀) z₀ :=
      pderiv_comp_jet1_sub' hG_diff (diffAt_of_contDiff4 hγ₁_cd z₀)
        (diffAt_of_contDiff4 hγ₀_cd z₀) h0_γ (h1_γ 2)
    rw [hdx5, hdy5, hp_y]; ring
  have ht6 : dxy (fun w ↦ dt (dy h) w * jpderiv 6 Φ (γ₁ w)) z₀ =
      b_tyy * dx (jpderiv 6 Φ ∘ γ₀) z₀ := by
    have hdty_eq : dt (dy h) = fun w ↦ b_tty * (w 0 - ξ 0) + b_tyy * (w 2 - ξ 2) := by
      ext w; change pderiv 0 (dy h) w = _; rw [hdy_h]
      have ha := (differentiableAt_const (x := w) (b_tty / 2)).fun_mul
        (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
      have hb := ((differentiableAt_const (x := w) b_tyy).fun_mul
        ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
        ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
      rw [show (fun v : Spacetime ↦ (b_tty / 2) * (v 0 - ξ 0) ^ 2 +
          b_tyy * (v 0 - ξ 0) * (v 2 - ξ 2)) = fun v ↦
          (b_tty / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0)) + (b_tyy * (v 0 - ξ 0)) * (v 2 - ξ 2) by
        ext v; ring,
        pderiv_add ha hb,
        pderiv_const_mul (b_tty / 2)
          (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))),
        pderiv_mul ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
        pderiv_mul ((differentiableAt_const b_tyy).fun_mul
          ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
          ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
        pderiv_const_mul b_tyy ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
        pderiv_sub_coord 0 0, pderiv_sub_coord 0 2]
      norm_num; ring
    change dxy (fun w ↦ pderiv 0 (dy h) w * jpderiv 6 Φ (γ₁ w)) z₀ = _
    rw [dxy_mul_of_vanish_zero ((contDiffAt_pderiv h_dyh_cd.contDiffAt (m := 2) (by norm_num)))
      (hjp_cd 6) (by change dt (dy h) z₀ = 0; rw [hdty_eq]; simp [z₀])
      (by have h0 : dy (dt (dy h)) = fun _ ↦ b_tyy := by
            ext w
            have hw0 := (diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))
            have hw2 := (diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))
            rw [hdty_eq, dy_eq_pderiv,
              pderiv_add ((differentiableAt_const _).fun_mul hw0)
                ((differentiableAt_const _).fun_mul hw2),
              pderiv_const_mul _ hw0, pderiv_const_mul _ hw2,
              pderiv_sub_coord 2 0, pderiv_sub_coord 2 2]; norm_num
          rw [dxy_def, h0, dx_eq_pderiv, pderiv_const])]
    have hdx6 : dx (pderiv 0 (dy h)) z₀ = 0 := by
      change dx (dt (dy h)) z₀ = 0
      rw [hdty_eq, dx_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul hd_c0)
        ((differentiableAt_const _).fun_mul hd_c2),
        pderiv_const_mul _ hd_c0, pderiv_const_mul _ hd_c2,
        pderiv_sub_coord 1 0, pderiv_sub_coord 1 2]; norm_num
    have hdy6 : dy (pderiv 0 (dy h)) z₀ = b_tyy := by
      change dy (dt (dy h)) z₀ = b_tyy
      rw [hdty_eq, dy_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul hd_c0)
        ((differentiableAt_const _).fun_mul hd_c2),
        pderiv_const_mul _ hd_c0, pderiv_const_mul _ hd_c2,
        pderiv_sub_coord 2 0, pderiv_sub_coord 2 2]; norm_num
    have hG_diff : DifferentiableAt ℝ (jpderiv 6 Φ) (γ₀ z₀) :=
      ((contDiff_jpderiv hΦ (m := 3) (by norm_num)).contDiffAt.differentiableAt (by norm_num))
    have hp_x : dx (fun w ↦ jpderiv 6 Φ (γ₁ w)) z₀ = dx (jpderiv 6 Φ ∘ γ₀) z₀ :=
      pderiv_comp_jet1_sub' hG_diff (diffAt_of_contDiff4 hγ₁_cd z₀)
        (diffAt_of_contDiff4 hγ₀_cd z₀) h0_γ (h1_γ 1)
    rw [hdx6, hdy6, hp_x]; ring
  let f3 : Spacetime → ℝ := fun w ↦ dt h w * jpderiv 3 Φ (γ₁ w)
  let f4 : Spacetime → ℝ := fun w ↦ dt (dt h) w * jpderiv 4 Φ (γ₁ w)
  let f5 : Spacetime → ℝ := fun w ↦ dt (dx h) w * jpderiv 5 Φ (γ₁ w)
  let f6 : Spacetime → ℝ := fun w ↦ dt (dy h) w * jpderiv 6 Φ (γ₁ w)
  have hf3_cd : ContDiffAt ℝ 2 f3 z₀ :=
    (h_dth_cd.contDiffAt.of_le (by norm_num)).mul (hjp_cd 3)
  have hf4_cd : ContDiffAt ℝ 2 f4 z₀ :=
    (contDiffAt_pderiv h_dth_cd.contDiffAt (m := 2) (by norm_num)).mul (hjp_cd 4)
  have hf5_cd : ContDiffAt ℝ 2 f5 z₀ :=
    (contDiffAt_pderiv h_dxh_cd.contDiffAt (m := 2) (by norm_num)).mul (hjp_cd 5)
  have hf6_cd : ContDiffAt ℝ 2 f6 z₀ :=
    (contDiffAt_pderiv h_dyh_cd.contDiffAt (m := 2) (by norm_num)).mul (hjp_cd 6)
  change dxy (fun w ↦ ((f3 w + f4 w) + f5 w) + f6 w) z₀ = _
  rw [dxy_add ((hf3_cd.add hf4_cd).add hf5_cd) hf6_cd,
    dxy_add (hf3_cd.add hf4_cd) hf5_cd, dxy_add hf3_cd hf4_cd]
  dsimp only [f3, f4, f5, f6]
  rw [ht3, ht4, ht5, ht6]
  ring

private lemma cubicPerturbX_jet_derivs {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) (ξ : Jet1) (c a_yy a_ty : ℝ) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let γ₀ := jet1Lift (polyBase ξ c a_yy a_ty)
    dy (jpderiv 4 Φ ∘ γ₀) z₀ = 0 ∧ dy (jpderiv 5 Φ ∘ γ₀) z₀ = 0 := by
  intro z₀ γ₀
  have hrel : ∀ b_ttx b_txx : ℝ,
      b_ttx * dy (jpderiv 4 Φ ∘ γ₀) z₀ +
      b_txx * (dy (jpderiv 5 Φ ∘ γ₀) z₀ + ξ 6 * dy (jpderiv 4 Φ ∘ γ₀) z₀) = 0 := by
    intro b_ttx b_txx
    let h := cubicPerturb ξ b_ttx 0 b_txx 0
    have hh : ContDiff ℝ 5 h := contDiff_cubicPerturb ξ b_ttx 0 b_txx 0
    obtain ⟨hh0, hh1, hh2⟩ := cubicPerturb_vanish_ord2 ξ b_ttx 0 b_txx 0
    have hm := linMainOp_polyBase_perturb_formula hΦ hSym ξ c a_yy a_ty hh
      (dxy_cubicPerturb ξ b_ttx 0 b_txx 0) hh0 hh1 hh2
    dsimp only at hm
    have hrem := dxy_cubicPerturb_rem hΦ ξ c a_yy a_ty b_ttx 0 b_txx 0
    dsimp only at hrem
    let u0 := polyBase ξ c a_yy a_ty
    let u1 : Spacetime → ℝ := fun w ↦ u0 w + h w
    let γ₁ := jet1Lift u1
    have hu0_cd : ContDiff ℝ 5 u0 := contDiff_polyBase' ξ c a_yy a_ty
    have hu1_cd : ContDiff ℝ 5 u1 := hu0_cd.add hh
    have hγ₀_cd : ContDiff ℝ 4 γ₀ := contDiff_jet1Lift4 hu0_cd
    have hγ₁_cd : ContDiff ℝ 4 γ₁ := contDiff_jet1Lift4 hu1_cd
    obtain ⟨h0_γ, h1_γ⟩ := jet1Lift_perturb_zero_first hu0_cd hh hh0 hh1 hh2
    rcases pderiv_cubicPerturb ξ b_ttx 0 b_txx 0 with ⟨hdt_h, hdx_h, hdy_h⟩
    have hdy_h0 : ∀ w, dy h w = 0 := fun w ↦ by rw [hdy_h]; simp
    have hdy_p : ∀ (i : Fin 3) (w : Spacetime), dy (pderiv i h) w = 0 := fun i w ↦ by
      change pderiv 2 (pderiv i h) w = 0
      rw [pderiv_comm (hh.contDiffAt.of_le (by norm_num)) 2 i]
      change pderiv i (dy h) w = 0
      rw [show dy h = fun _ ↦ 0 from funext hdy_h0, pderiv_const]
    have h_b2 : ∀ k w, pderiv 2 (fun v ↦ γ₁ v k) w = pderiv 2 (fun v ↦ γ₀ v k) w := by
      intro k w
      have heq : (fun v ↦ γ₁ v k) = fun v ↦ γ₀ v k + ![0, 0, 0, h v, dt h v, dx h v, dy h v] k := by
        ext v; fin_cases k
        · change v 0 = v 0 + 0; ring
        · change v 1 = v 1 + 0; ring
        · change v 2 = v 2 + 0; ring
        · rfl
        · change pderiv 0 u1 v = pderiv 0 u0 v + dt h v
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd v) (diffAt_of_contDiff5 hh v)]
        · change pderiv 1 u1 v = pderiv 1 u0 v + dx h v
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd v) (diffAt_of_contDiff5 hh v)]
        · change pderiv 2 u1 v = pderiv 2 u0 v + dy h v
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd v) (diffAt_of_contDiff5 hh v)]
      have hdk : DifferentiableAt ℝ (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] k) w := by
        fin_cases k
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact diffAt_of_contDiff5 hh w
        · exact diffAt_pderiv5 hh 0 w
        · exact diffAt_pderiv5 hh 1 w
        · exact diffAt_pderiv5 hh 2 w
      have hpk : pderiv 2 (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] k) w = 0 := by
        fin_cases k
        · exact pderiv_const 0
        · exact pderiv_const 0
        · exact pderiv_const 0
        · exact hdy_h0 w
        · exact hdy_p 0 w
        · exact hdy_p 1 w
        · exact hdy_p 2 w
      have hk0 : DifferentiableAt ℝ (fun v ↦ γ₀ v k) w :=
        ((contDiffAt_jcoord' (n := 1) k (γ₀ w)).differentiableAt one_ne_zero).comp w
          (diffAt_of_contDiff4 hγ₀_cd w)
      rw [heq]
      exact (pderiv_add hk0 hdk).trans (by rw [hpk, add_zero])
    have h_ab12 : ∀ k w,
        pderiv 1 (pderiv 2 (fun v ↦ γ₁ v k)) w = pderiv 1 (pderiv 2 (fun v ↦ γ₀ v k)) w :=
      fun k w ↦ pderiv_congr_of_eventuallyEq (Filter.Eventually.of_forall (h_b2 k))
    have hdy_dxy : dy (dxy (Φ ∘ γ₁)) z₀ - dy (dxy (Φ ∘ γ₀)) z₀ = 0 := by
      change pderiv 2 (pderiv 1 (pderiv 2 (Φ ∘ γ₁))) z₀ -
        pderiv 2 (pderiv 1 (pderiv 2 (Φ ∘ γ₀))) z₀ = 0
      rw [pderiv_pderiv_pderiv_comp_jet1_sub hΦ.contDiffAt
        (hγ₁_cd.of_le (by norm_num)) (hγ₀_cd.of_le (by norm_num)) h0_γ h1_γ h_b2 h_ab12]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hγ1l : ContDiffAt ℝ 2 (fun w ↦ γ₁ w l) z₀ :=
        ((contDiffAt_jcoord' (n := 2) l (γ₁ z₀))).comp z₀
          (hγ₁_cd.contDiffAt.of_le (by norm_num))
      have hγ0l : ContDiffAt ℝ 2 (fun w ↦ γ₀ w l) z₀ :=
        ((contDiffAt_jcoord' (n := 2) l (γ₀ z₀))).comp z₀
          (hγ₀_cd.contDiffAt.of_le (by norm_num))
      rw [pderiv_comm hγ1l 2 1, pderiv_comm hγ0l 2 1, h_ab12 l z₀, sub_self, zero_mul, zero_mul]
    have hdiff_l : ∀ l : Fin 7,
        pderiv 1 (pderiv 1 (fun w ↦ γ₁ w l)) z₀ - pderiv 1 (pderiv 1 (fun w ↦ γ₀ w l)) z₀ =
          if l = 4 then b_txx else 0 := by
      intro l
      have heq : (fun w ↦ γ₁ w l) = fun w ↦ γ₀ w l + ![0, 0, 0, h w, dt h w, dx h w, dy h w] l := by
        ext w; fin_cases l
        · change w 0 = w 0 + 0; ring
        · change w 1 = w 1 + 0; ring
        · change w 2 = w 2 + 0; ring
        · rfl
        · change pderiv 0 u1 w = pderiv 0 u0 w + dt h w
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd w) (diffAt_of_contDiff5 hh w)]
        · change pderiv 1 u1 w = pderiv 1 u0 w + dx h w
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd w) (diffAt_of_contDiff5 hh w)]
        · change pderiv 2 u1 w = pderiv 2 u0 w + dy h w
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd w) (diffAt_of_contDiff5 hh w)]
      have hdk : ∀ w, DifferentiableAt ℝ (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] l) w := by
        intro w; fin_cases l
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact diffAt_of_contDiff5 hh w
        · exact diffAt_pderiv5 hh 0 w
        · exact diffAt_pderiv5 hh 1 w
        · exact diffAt_pderiv5 hh 2 w
      have hk0 : ∀ w, DifferentiableAt ℝ (fun v ↦ γ₀ v l) w := fun w ↦
        ((contDiffAt_jcoord' (n := 1) l (γ₀ w)).differentiableAt one_ne_zero).comp w
          (diffAt_of_contDiff4 hγ₀_cd w)
      have hp1 : pderiv 1 (fun w ↦ γ₁ w l) = fun w ↦
          pderiv 1 (fun v ↦ γ₀ v l) w +
            pderiv 1 (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] l) w := by
        ext w; rw [heq, pderiv_add (hk0 w) (hdk w)]
      have hdk1 : DifferentiableAt ℝ
          (fun w ↦ pderiv 1 (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] l) w) z₀ := by
        fin_cases l
        · simp [pderiv_const]
        · simp [pderiv_const]
        · simp [pderiv_const]
        · exact diffAt_pderiv5 hh 1 z₀
        · exact diffAt_pderiv_pderiv5 hh 1 0 z₀
        · exact diffAt_pderiv_pderiv5 hh 1 1 z₀
        · exact diffAt_pderiv_pderiv5 hh 1 2 z₀
      have hk01 : DifferentiableAt ℝ (fun w ↦ pderiv 1 (fun v ↦ γ₀ v l) w) z₀ :=
        (contDiffAt_pderiv ((contDiffAt_jcoord' (n := 2) l (γ₀ z₀)).comp z₀
          (hγ₀_cd.contDiffAt.of_le (by norm_num))) (m := 1) (by norm_num)).differentiableAt
            one_ne_zero
      rw [hp1, pderiv_add hk01 hdk1, add_sub_cancel_left]
      fin_cases l <;> dsimp
      · simp [pderiv_const]
      · simp [pderiv_const]
      · simp [pderiv_const]
      · exact hh2 1 1
      · change dx (dx (dt h)) z₀ = b_txx
        have hdxt : dx (dt h) = fun w ↦ b_ttx * (w 0 - ξ 0) + b_txx * (w 1 - ξ 1) := by
          ext w; change pderiv 1 (dt h) w = _; rw [hdt_h]
          have ha := ((differentiableAt_const (x := w) b_ttx).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
            ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
          have hb := ((differentiableAt_const (x := w) (0 : ℝ)).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
            ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
          have hc := (differentiableAt_const (x := w) (b_txx / 2)).fun_mul
            (((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))).fun_mul
              ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))))
          have hd := (differentiableAt_const (x := w) (0 / 2 : ℝ)).fun_mul
            (((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))).fun_mul
              ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))))
          rw [show (fun v : Spacetime ↦ b_ttx * (v 0 - ξ 0) * (v 1 - ξ 1) +
              0 * (v 0 - ξ 0) * (v 2 - ξ 2) + (b_txx / 2) * (v 1 - ξ 1) ^ 2 +
              (0 / 2) * (v 2 - ξ 2) ^ 2) = fun v ↦
              (((b_ttx * (v 0 - ξ 0)) * (v 1 - ξ 1) + (0 * (v 0 - ξ 0)) * (v 2 - ξ 2)) +
                (b_txx / 2) * ((v 1 - ξ 1) * (v 1 - ξ 1))) +
                (0 / 2) * ((v 2 - ξ 2) * (v 2 - ξ 2)) by ext v; ring,
            pderiv_add ((ha.fun_add hb).fun_add hc) hd, pderiv_add (ha.fun_add hb) hc,
            pderiv_add ha hb,
            pderiv_mul ((differentiableAt_const b_ttx).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
              ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
            pderiv_const_mul b_ttx ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_mul ((differentiableAt_const (0 : ℝ)).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
              ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
            pderiv_const_mul (0 : ℝ) ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_const_mul (b_txx / 2)
              (((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))).fun_mul
                ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))),
            pderiv_mul ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
              ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
            pderiv_const_mul (0 / 2 : ℝ)
              (((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))).fun_mul
                ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))),
            pderiv_mul ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
              ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
            pderiv_sub_coord 1 0, pderiv_sub_coord 1 1, pderiv_sub_coord 1 2]
          norm_num; ring
        rw [hdxt, dx_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul
            ((diffAt_coord' 0 z₀).fun_sub (differentiableAt_const _)))
          ((differentiableAt_const _).fun_mul
            ((diffAt_coord' 1 z₀).fun_sub (differentiableAt_const _))),
          pderiv_const_mul _ ((diffAt_coord' 0 z₀).fun_sub (differentiableAt_const _)),
          pderiv_const_mul _ ((diffAt_coord' 1 z₀).fun_sub (differentiableAt_const _)),
          pderiv_sub_coord 1 0, pderiv_sub_coord 1 1]
        norm_num
      · change dx (dx (dx h)) z₀ = 0
        have hdxx : dx (dx h) = fun w ↦ b_txx * (w 0 - ξ 0) := by
          ext w; change pderiv 1 (dx h) w = _; rw [hdx_h]
          have ha := (differentiableAt_const (x := w) (b_ttx / 2)).fun_mul
            (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
          have hb := ((differentiableAt_const (x := w) b_txx).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
            ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
          rw [show (fun v : Spacetime ↦ (b_ttx / 2) * (v 0 - ξ 0) ^ 2 +
              b_txx * (v 0 - ξ 0) * (v 1 - ξ 1)) = fun v ↦
              (b_ttx / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0)) + (b_txx * (v 0 - ξ 0)) * (v 1 - ξ 1) by
            ext v; ring,
            pderiv_add ha hb,
            pderiv_const_mul (b_ttx / 2)
              (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
                ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))),
            pderiv_mul ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_mul ((differentiableAt_const b_txx).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
              ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
            pderiv_const_mul b_txx ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_sub_coord 1 0, pderiv_sub_coord 1 1]
          norm_num
        rw [hdxx, dx_eq_pderiv,
          pderiv_const_mul _ ((diffAt_coord' 0 z₀).fun_sub (differentiableAt_const (ξ 0))),
          pderiv_sub_coord 1 0]
        norm_num
      · change pderiv 1 (pderiv 1 (dy h)) z₀ = 0
        rw [show dy h = fun _ ↦ 0 from funext hdy_h0,
          show pderiv 1 (fun _ : Spacetime ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦
            pderiv_const 0,
          pderiv_const]
    have hdx_dxy : dx (dxy (Φ ∘ γ₁)) z₀ - dx (dxy (Φ ∘ γ₀)) z₀ =
        b_txx * dy (jpderiv 4 Φ ∘ γ₀) z₀ := by
      change pderiv 1 (pderiv 1 (pderiv 2 (Φ ∘ γ₁))) z₀ -
        pderiv 1 (pderiv 1 (pderiv 2 (Φ ∘ γ₀))) z₀ = _
      rw [pderiv_pderiv_pderiv_comp_jet1_sub hΦ.contDiffAt
        (hγ₁_cd.of_le (by norm_num)) (hγ₀_cd.of_le (by norm_num)) h0_γ h1_γ h_b2 h_ab12]
      dsimp only [z₀] at hdiff_l ⊢
      simp only [hdiff_l, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_assoc, ← Finset.mul_sum]
      congr 1
      have hG4 : DifferentiableAt ℝ (jpderiv 4 Φ) (γ₀ ![ξ 0, ξ 1, ξ 2]) :=
        (contDiff_jpderiv hΦ (m := 3) (by norm_num)).contDiffAt.differentiableAt (by norm_num)
      rw [dy_eq_pderiv, pderiv_comp_jet1 hG4 (diffAt_of_contDiff4 hγ₀_cd ![ξ 0, ξ 1, ξ 2]) 2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [jpderiv_comm (hΦ.contDiffAt.of_le (by norm_num)) 4 k]
    rw [hrem, hdy_dxy, hdx_dxy] at hm
    linarith
  have h1 := hrel 1 0
  have h2 := hrel 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
  rw [h1, mul_zero, add_zero] at h2
  exact ⟨h1, h2⟩

private lemma cubicPerturbY_jet_derivs {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) (ξ : Jet1) (c a_yy a_ty : ℝ) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let γ₀ := jet1Lift (polyBase ξ c a_yy a_ty)
    dx (jpderiv 4 Φ ∘ γ₀) z₀ = 0 ∧ dx (jpderiv 6 Φ ∘ γ₀) z₀ = 0 := by
  intro z₀ γ₀
  have hrel : ∀ b_tty b_tyy : ℝ,
      b_tty * dx (jpderiv 4 Φ ∘ γ₀) z₀ +
      b_tyy * (dx (jpderiv 6 Φ ∘ γ₀) z₀ - ξ 5 * dx (jpderiv 4 Φ ∘ γ₀) z₀) = 0 := by
    intro b_tty b_tyy
    let h := cubicPerturb ξ 0 b_tty 0 b_tyy
    have hh : ContDiff ℝ 5 h := contDiff_cubicPerturb ξ 0 b_tty 0 b_tyy
    obtain ⟨hh0, hh1, hh2⟩ := cubicPerturb_vanish_ord2 ξ 0 b_tty 0 b_tyy
    have hm := linMainOp_polyBase_perturb_formula hΦ hSym ξ c a_yy a_ty hh
      (dxy_cubicPerturb ξ 0 b_tty 0 b_tyy) hh0 hh1 hh2
    dsimp only at hm
    have hrem := dxy_cubicPerturb_rem hΦ ξ c a_yy a_ty 0 b_tty 0 b_tyy
    dsimp only at hrem
    let u0 := polyBase ξ c a_yy a_ty
    let u1 : Spacetime → ℝ := fun w ↦ u0 w + h w
    let γ₁ := jet1Lift u1
    have hu0_cd : ContDiff ℝ 5 u0 := contDiff_polyBase' ξ c a_yy a_ty
    have hu1_cd : ContDiff ℝ 5 u1 := hu0_cd.add hh
    have hγ₀_cd : ContDiff ℝ 4 γ₀ := contDiff_jet1Lift4 hu0_cd
    have hγ₁_cd : ContDiff ℝ 4 γ₁ := contDiff_jet1Lift4 hu1_cd
    obtain ⟨h0_γ, h1_γ⟩ := jet1Lift_perturb_zero_first hu0_cd hh hh0 hh1 hh2
    rcases pderiv_cubicPerturb ξ 0 b_tty 0 b_tyy with ⟨hdt_h, hdx_h, hdy_h⟩
    have hdx_h0 : ∀ w, dx h w = 0 := fun w ↦ by rw [hdx_h]; simp
    have hdx_p : ∀ (i : Fin 3) (w : Spacetime), dx (pderiv i h) w = 0 := fun i w ↦ by
      change pderiv 1 (pderiv i h) w = 0
      rw [pderiv_comm (hh.contDiffAt.of_le (by norm_num)) 1 i]
      change pderiv i (dx h) w = 0
      rw [show dx h = fun _ ↦ 0 from funext hdx_h0, pderiv_const]
    have h_b1 : ∀ k w, pderiv 1 (fun v ↦ γ₁ v k) w = pderiv 1 (fun v ↦ γ₀ v k) w := by
      intro k w
      have heq : (fun v ↦ γ₁ v k) = fun v ↦ γ₀ v k + ![0, 0, 0, h v, dt h v, dx h v, dy h v] k := by
        ext v; fin_cases k
        · change v 0 = v 0 + 0; ring
        · change v 1 = v 1 + 0; ring
        · change v 2 = v 2 + 0; ring
        · rfl
        · change pderiv 0 u1 v = pderiv 0 u0 v + dt h v
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd v) (diffAt_of_contDiff5 hh v)]
        · change pderiv 1 u1 v = pderiv 1 u0 v + dx h v
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd v) (diffAt_of_contDiff5 hh v)]
        · change pderiv 2 u1 v = pderiv 2 u0 v + dy h v
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd v) (diffAt_of_contDiff5 hh v)]
      have hdk : DifferentiableAt ℝ (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] k) w := by
        fin_cases k
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact diffAt_of_contDiff5 hh w
        · exact diffAt_pderiv5 hh 0 w
        · exact diffAt_pderiv5 hh 1 w
        · exact diffAt_pderiv5 hh 2 w
      have hpk : pderiv 1 (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] k) w = 0 := by
        fin_cases k
        · exact pderiv_const 0
        · exact pderiv_const 0
        · exact pderiv_const 0
        · exact hdx_h0 w
        · exact hdx_p 0 w
        · exact hdx_p 1 w
        · exact hdx_p 2 w
      have hk0 : DifferentiableAt ℝ (fun v ↦ γ₀ v k) w :=
        ((contDiffAt_jcoord' (n := 1) k (γ₀ w)).differentiableAt one_ne_zero).comp w
          (diffAt_of_contDiff4 hγ₀_cd w)
      rw [heq]
      exact (pderiv_add hk0 hdk).trans (by rw [hpk, add_zero])
    have h_ab21 : ∀ k w,
        pderiv 2 (pderiv 1 (fun v ↦ γ₁ v k)) w = pderiv 2 (pderiv 1 (fun v ↦ γ₀ v k)) w :=
      fun k w ↦ pderiv_congr_of_eventuallyEq (Filter.Eventually.of_forall (h_b1 k))
    have hdxy_rew1 : dxy (Φ ∘ γ₁) = pderiv 2 (pderiv 1 (Φ ∘ γ₁)) := funext fun w ↦
      dxy_eq_dy_dx ((hΦ.contDiffAt.comp w hγ₁_cd.contDiffAt).of_le (by norm_num))
    have hdxy_rew0 : dxy (Φ ∘ γ₀) = pderiv 2 (pderiv 1 (Φ ∘ γ₀)) := funext fun w ↦
      dxy_eq_dy_dx ((hΦ.contDiffAt.comp w hγ₀_cd.contDiffAt).of_le (by norm_num))
    have hdx_dxy : dx (dxy (Φ ∘ γ₁)) z₀ - dx (dxy (Φ ∘ γ₀)) z₀ = 0 := by
      rw [hdxy_rew1, hdxy_rew0]
      change pderiv 1 (pderiv 2 (pderiv 1 (Φ ∘ γ₁))) z₀ -
        pderiv 1 (pderiv 2 (pderiv 1 (Φ ∘ γ₀))) z₀ = 0
      rw [pderiv_pderiv_pderiv_comp_jet1_sub hΦ.contDiffAt
        (hγ₁_cd.of_le (by norm_num)) (hγ₀_cd.of_le (by norm_num)) h0_γ h1_γ h_b1 h_ab21]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hγ1l : ContDiffAt ℝ 2 (fun w ↦ γ₁ w l) z₀ :=
        ((contDiffAt_jcoord' (n := 2) l (γ₁ z₀))).comp z₀
          (hγ₁_cd.contDiffAt.of_le (by norm_num))
      have hγ0l : ContDiffAt ℝ 2 (fun w ↦ γ₀ w l) z₀ :=
        ((contDiffAt_jcoord' (n := 2) l (γ₀ z₀))).comp z₀
          (hγ₀_cd.contDiffAt.of_le (by norm_num))
      rw [pderiv_comm hγ1l 1 2, pderiv_comm hγ0l 1 2, h_ab21 l z₀, sub_self, zero_mul, zero_mul]
    have hdiff_l : ∀ l : Fin 7,
        pderiv 2 (pderiv 2 (fun w ↦ γ₁ w l)) z₀ - pderiv 2 (pderiv 2 (fun w ↦ γ₀ w l)) z₀ =
          if l = 4 then b_tyy else 0 := by
      intro l
      have heq : (fun w ↦ γ₁ w l) = fun w ↦ γ₀ w l + ![0, 0, 0, h w, dt h w, dx h w, dy h w] l := by
        ext w; fin_cases l
        · change w 0 = w 0 + 0; ring
        · change w 1 = w 1 + 0; ring
        · change w 2 = w 2 + 0; ring
        · rfl
        · change pderiv 0 u1 w = pderiv 0 u0 w + dt h w
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd w) (diffAt_of_contDiff5 hh w)]
        · change pderiv 1 u1 w = pderiv 1 u0 w + dx h w
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd w) (diffAt_of_contDiff5 hh w)]
        · change pderiv 2 u1 w = pderiv 2 u0 w + dy h w
          rw [pderiv_add (diffAt_of_contDiff5 hu0_cd w) (diffAt_of_contDiff5 hh w)]
      have hdk : ∀ w, DifferentiableAt ℝ (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] l) w := by
        intro w; fin_cases l
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
        · exact diffAt_of_contDiff5 hh w
        · exact diffAt_pderiv5 hh 0 w
        · exact diffAt_pderiv5 hh 1 w
        · exact diffAt_pderiv5 hh 2 w
      have hk0 : ∀ w, DifferentiableAt ℝ (fun v ↦ γ₀ v l) w := fun w ↦
        ((contDiffAt_jcoord' (n := 1) l (γ₀ w)).differentiableAt one_ne_zero).comp w
          (diffAt_of_contDiff4 hγ₀_cd w)
      have hp2 : pderiv 2 (fun w ↦ γ₁ w l) = fun w ↦
          pderiv 2 (fun v ↦ γ₀ v l) w +
            pderiv 2 (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] l) w := by
        ext w; rw [heq, pderiv_add (hk0 w) (hdk w)]
      have hdk2 : DifferentiableAt ℝ
          (fun w ↦ pderiv 2 (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] l) w) z₀ := by
        fin_cases l
        · simp [pderiv_const]
        · simp [pderiv_const]
        · simp [pderiv_const]
        · exact diffAt_pderiv5 hh 2 z₀
        · exact diffAt_pderiv_pderiv5 hh 2 0 z₀
        · exact diffAt_pderiv_pderiv5 hh 2 1 z₀
        · exact diffAt_pderiv_pderiv5 hh 2 2 z₀
      have hk02 : DifferentiableAt ℝ (fun w ↦ pderiv 2 (fun v ↦ γ₀ v l) w) z₀ :=
        (contDiffAt_pderiv ((contDiffAt_jcoord' (n := 2) l (γ₀ z₀)).comp z₀
          (hγ₀_cd.contDiffAt.of_le (by norm_num))) (m := 1) (by norm_num)).differentiableAt
            one_ne_zero
      rw [hp2, pderiv_add hk02 hdk2, add_sub_cancel_left]
      fin_cases l <;> dsimp
      · simp [pderiv_const]
      · simp [pderiv_const]
      · simp [pderiv_const]
      · exact hh2 2 2
      · change dy (dy (dt h)) z₀ = b_tyy
        have hdyt : dy (dt h) = fun w ↦ b_tty * (w 0 - ξ 0) + b_tyy * (w 2 - ξ 2) := by
          ext w; change pderiv 2 (dt h) w = _; rw [hdt_h]
          have ha := ((differentiableAt_const (x := w) (0 : ℝ)).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
            ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
          have hb := ((differentiableAt_const (x := w) b_tty).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
            ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
          have hc := (differentiableAt_const (x := w) (0 / 2 : ℝ)).fun_mul
            (((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))).fun_mul
              ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))))
          have hd := (differentiableAt_const (x := w) (b_tyy / 2)).fun_mul
            (((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))).fun_mul
              ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))))
          rw [show (fun v : Spacetime ↦ 0 * (v 0 - ξ 0) * (v 1 - ξ 1) +
              b_tty * (v 0 - ξ 0) * (v 2 - ξ 2) + (0 / 2) * (v 1 - ξ 1) ^ 2 +
              (b_tyy / 2) * (v 2 - ξ 2) ^ 2) = fun v ↦
              (((0 * (v 0 - ξ 0)) * (v 1 - ξ 1) + (b_tty * (v 0 - ξ 0)) * (v 2 - ξ 2)) +
                (0 / 2) * ((v 1 - ξ 1) * (v 1 - ξ 1))) +
                (b_tyy / 2) * ((v 2 - ξ 2) * (v 2 - ξ 2)) by ext v; ring,
            pderiv_add ((ha.fun_add hb).fun_add hc) hd, pderiv_add (ha.fun_add hb) hc,
            pderiv_add ha hb,
            pderiv_mul ((differentiableAt_const (0 : ℝ)).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
              ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
            pderiv_const_mul (0 : ℝ) ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_mul ((differentiableAt_const b_tty).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
              ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
            pderiv_const_mul b_tty ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_const_mul (0 / 2 : ℝ)
              (((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))).fun_mul
                ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))),
            pderiv_mul ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1)))
              ((diffAt_coord' 1 w).fun_sub (differentiableAt_const (ξ 1))),
            pderiv_const_mul (b_tyy / 2)
              (((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))).fun_mul
                ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))),
            pderiv_mul ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
              ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
            pderiv_sub_coord 2 0, pderiv_sub_coord 2 1, pderiv_sub_coord 2 2]
          norm_num; ring
        rw [hdyt, dy_eq_pderiv, pderiv_add ((differentiableAt_const _).fun_mul
            ((diffAt_coord' 0 z₀).fun_sub (differentiableAt_const _)))
          ((differentiableAt_const _).fun_mul
            ((diffAt_coord' 2 z₀).fun_sub (differentiableAt_const _))),
          pderiv_const_mul _ ((diffAt_coord' 0 z₀).fun_sub (differentiableAt_const _)),
          pderiv_const_mul _ ((diffAt_coord' 2 z₀).fun_sub (differentiableAt_const _)),
          pderiv_sub_coord 2 0, pderiv_sub_coord 2 2]
        norm_num
      · change pderiv 2 (pderiv 2 (dx h)) z₀ = 0
        rw [show dx h = fun _ ↦ 0 from funext hdx_h0,
          show pderiv 2 (fun _ : Spacetime ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦
            pderiv_const 0,
          pderiv_const]
      · change dy (dy (dy h)) z₀ = 0
        have hdyy : dy (dy h) = fun w ↦ b_tyy * (w 0 - ξ 0) := by
          ext w; change pderiv 2 (dy h) w = _; rw [hdy_h]
          have ha := (differentiableAt_const (x := w) (b_tty / 2)).fun_mul
            (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
          have hb := ((differentiableAt_const (x := w) b_tyy).fun_mul
            ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))).fun_mul
            ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2)))
          rw [show (fun v : Spacetime ↦ (b_tty / 2) * (v 0 - ξ 0) ^ 2 +
              b_tyy * (v 0 - ξ 0) * (v 2 - ξ 2)) = fun v ↦
              (b_tty / 2) * ((v 0 - ξ 0) * (v 0 - ξ 0)) + (b_tyy * (v 0 - ξ 0)) * (v 2 - ξ 2) by
            ext v; ring,
            pderiv_add ha hb,
            pderiv_const_mul (b_tty / 2)
              (((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))).fun_mul
                ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))),
            pderiv_mul ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0)))
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_mul ((differentiableAt_const b_tyy).fun_mul
              ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))))
              ((diffAt_coord' 2 w).fun_sub (differentiableAt_const (ξ 2))),
            pderiv_const_mul b_tyy ((diffAt_coord' 0 w).fun_sub (differentiableAt_const (ξ 0))),
            pderiv_sub_coord 2 0, pderiv_sub_coord 2 2]
          norm_num
        rw [hdyy, dy_eq_pderiv,
          pderiv_const_mul _ ((diffAt_coord' 0 z₀).fun_sub (differentiableAt_const (ξ 0))),
          pderiv_sub_coord 2 0]
        norm_num
    have hdy_dxy : dy (dxy (Φ ∘ γ₁)) z₀ - dy (dxy (Φ ∘ γ₀)) z₀ =
        b_tyy * dx (jpderiv 4 Φ ∘ γ₀) z₀ := by
      rw [hdxy_rew1, hdxy_rew0]
      change pderiv 2 (pderiv 2 (pderiv 1 (Φ ∘ γ₁))) z₀ -
        pderiv 2 (pderiv 2 (pderiv 1 (Φ ∘ γ₀))) z₀ = _
      rw [pderiv_pderiv_pderiv_comp_jet1_sub hΦ.contDiffAt
        (hγ₁_cd.of_le (by norm_num)) (hγ₀_cd.of_le (by norm_num)) h0_γ h1_γ h_b1 h_ab21]
      dsimp only [z₀] at hdiff_l ⊢
      simp only [hdiff_l, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_assoc, ← Finset.mul_sum]
      congr 1
      have hG4 : DifferentiableAt ℝ (jpderiv 4 Φ) (γ₀ ![ξ 0, ξ 1, ξ 2]) :=
        (contDiff_jpderiv hΦ (m := 3) (by norm_num)).contDiffAt.differentiableAt (by norm_num)
      rw [dx_eq_pderiv, pderiv_comp_jet1 hG4 (diffAt_of_contDiff4 hγ₀_cd ![ξ 0, ξ 1, ξ 2]) 1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [jpderiv_comm (hΦ.contDiffAt.of_le (by norm_num)) 4 k]
    rw [hrem, hdy_dxy, hdx_dxy] at hm
    linarith
  have h1 := hrel 1 0
  have h2 := hrel 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
  rw [h1, mul_zero, sub_zero] at h2
  exact ⟨h1, h2⟩

/-! ### 2. Fiber-Affine Decomposition on `Jet1` -/

/-- Coefficient of `u_t` (`\xi_4`) in a contact symmetry generating function `\Phi`. -/
def symB (Φ : Jet1 → ℝ) (t : ℝ) : ℝ :=
  jpderiv 4 Φ ![t, 0, 0, 0, 0, 0, 0]

theorem symB_def (Φ : Jet1 → ℝ) (t : ℝ) :
    symB Φ t = jpderiv 4 Φ ![t, 0, 0, 0, 0, 0, 0] := rfl

/-- Coefficient of `u_x` (`\xi_5`) in a contact symmetry generating function `\Phi`. -/
def symAlpha (Φ : Jet1 → ℝ) (t x : ℝ) : ℝ :=
  jpderiv 5 Φ ![t, x, 0, 0, 0, 0, 0]

theorem symAlpha_def (Φ : Jet1 → ℝ) (t x : ℝ) :
    symAlpha Φ t x = jpderiv 5 Φ ![t, x, 0, 0, 0, 0, 0] := rfl

/-- Coefficient of `u_y` (`\xi_6`) in a contact symmetry generating function `\Phi`. -/
def symBeta (Φ : Jet1 → ℝ) (t y : ℝ) : ℝ :=
  jpderiv 6 Φ ![t, 0, y, 0, 0, 0, 0]

theorem symBeta_def (Φ : Jet1 → ℝ) (t y : ℝ) :
    symBeta Φ t y = jpderiv 6 Φ ![t, 0, y, 0, 0, 0, 0] := rfl

/-- Fiber-constant base part `\Phi(t, x, y, u, 0, 0, 0)` of `\Phi`. -/
def symBase (Φ : Jet1 → ℝ) (t x y u : ℝ) : ℝ :=
  Φ ![t, x, y, u, 0, 0, 0]

theorem symBase_def (Φ : Jet1 → ℝ) (t x y u : ℝ) :
    symBase Φ t x y u = Φ ![t, x, y, u, 0, 0, 0] := rfl

private lemma jpderiv_three_and_coord_eq_zero {G : Jet1 → ℝ} (hG : ContDiff ℝ 2 G)
    {j k : Fin 7} (hk : ∀ η, jpderiv k G η = 0)
    (hrel : ∀ η, jpderiv j G η + η k * jpderiv 3 G η = 0) (ξ : Jet1) :
    jpderiv 3 G ξ = 0 ∧ jpderiv j G ξ = 0 := by
  have h1j : ContDiff ℝ 1 (jpderiv j G) := contDiff_jpderiv hG (m := 1) (by norm_num)
  have h13 : ContDiff ℝ 1 (jpderiv 3 G) := contDiff_jpderiv hG (m := 1) (by norm_num)
  have hk_comm : ∀ η, jpderiv k (jpderiv j G) η = 0 := fun η ↦ by
    rw [jpderiv_comm (hG.contDiffAt : ContDiffAt ℝ 2 G η) k j]
    have h0 : jpderiv k G = fun _ ↦ 0 := funext hk
    rw [h0]; simp [jpderiv_def]
  have hk3_comm : ∀ η, jpderiv k (jpderiv 3 G) η = 0 := fun η ↦ by
    rw [jpderiv_comm (hG.contDiffAt : ContDiffAt ℝ 2 G η) k 3]
    have h0 : jpderiv k G = fun _ ↦ 0 := funext hk
    rw [h0]; simp [jpderiv_def]
  have h3_zero_at : ∀ η, η k = 0 → jpderiv 3 G η = 0 := by
    intro η hηk
    let ψ : ℝ → ℝ := fun r ↦ jpderiv j G (η + r • jet1Basis k) +
      r * jpderiv 3 G (η + r • jet1Basis k)
    have hψ0 : ψ = fun _ ↦ 0 := funext fun r ↦ by
      have hr := hrel (η + r • jet1Basis k)
      have hcoord : (η + r • jet1Basis k) k = r := by simp [hηk]
      rw [hcoord] at hr
      exact hr
    have hline : HasDerivAt (fun r : ℝ ↦ η + r • jet1Basis k) (jet1Basis k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (jet1Basis k)).const_add η
    have hA : HasDerivAt (fun r : ℝ ↦ jpderiv j G (η + r • jet1Basis k))
        (jpderiv k (jpderiv j G) η) 0 := by
      have hc := ((h1j.differentiable one_ne_zero)
        (η + (0 : ℝ) • jet1Basis k)).hasFDerivAt.comp_hasDerivAt 0 hline
      simpa [Function.comp_def, jpderiv_def] using hc
    have hB : HasDerivAt (fun r : ℝ ↦ jpderiv 3 G (η + r • jet1Basis k))
        (jpderiv k (jpderiv 3 G) η) 0 := by
      have hc := ((h13.differentiable one_ne_zero)
        (η + (0 : ℝ) • jet1Basis k)).hasFDerivAt.comp_hasDerivAt 0 hline
      simpa [Function.comp_def, jpderiv_def] using hc
    have hprod : HasDerivAt (fun r : ℝ ↦ r * jpderiv 3 G (η + r • jet1Basis k))
        (1 * jpderiv 3 G η + 0 * jpderiv k (jpderiv 3 G) η) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_mul hB
    have hdψ := hA.add hprod
    change HasDerivAt ψ _ 0 at hdψ
    rw [hψ0] at hdψ
    have huniq := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hdψ
    rw [hk_comm η] at huniq
    linarith
  have h3 : jpderiv 3 G ξ = 0 := by
    rw [jet1_eq_of_jpderiv_eq_zero (h13.differentiable one_ne_zero) hk3_comm
      (ξ₂ := Function.update ξ k 0) (fun i hi ↦ by simp [hi])]
    exact h3_zero_at (Function.update ξ k 0) (by simp)
  have hj : jpderiv j G ξ = 0 := by
    have h0 := hrel ξ
    rw [h3, mul_zero, add_zero] at h0
    exact h0
  exact ⟨h3, hj⟩

private lemma polyBase_dx_expand {G : Jet1 → ℝ} (hG : Differentiable ℝ G)
    (hdx0 : ∀ (ξ : Jet1) (c a_yy a_ty : ℝ),
      dx (G ∘ jet1Lift (polyBase ξ c a_yy a_ty)) ![ξ 0, ξ 1, ξ 2] = 0)
    (ξ : Jet1) (c : ℝ) :
    jpderiv 1 G ξ + ξ 5 * jpderiv 3 G ξ + c * jpderiv 6 G ξ = 0 := by
  have h0 := hdx0 ξ c 0 0
  let u0 := polyBase ξ c 0 0
  have hu0 : ContDiff ℝ 5 u0 := contDiff_polyBase' ξ c 0 0
  have hγ : DifferentiableAt ℝ (jet1Lift u0) ![ξ 0, ξ 1, ξ 2] :=
    diffAt_of_contDiff4 (contDiff_jet1Lift4 hu0) ![ξ 0, ξ 1, ξ 2]
  rw [dx_eq_pderiv, pderiv_comp_jet1 (hG _) hγ 1] at h0
  dsimp only [u0] at h0
  rw [jet1Lift_polyBase_at] at h0
  simp only [Fin.sum_univ_seven, (polyBase_pderiv_gamma0 ξ c 0 0).1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
  linarith

private lemma polyBase_dy_expand {G : Jet1 → ℝ} (hG : Differentiable ℝ G)
    (hdy0 : ∀ (ξ : Jet1) (c a_yy a_ty : ℝ),
      dy (G ∘ jet1Lift (polyBase ξ c a_yy a_ty)) ![ξ 0, ξ 1, ξ 2] = 0)
    (ξ : Jet1) (c a_yy a_ty : ℝ) :
    jpderiv 2 G ξ + ξ 6 * jpderiv 3 G ξ + a_ty * jpderiv 4 G ξ +
      c * jpderiv 5 G ξ + a_yy * jpderiv 6 G ξ = 0 := by
  have h0 := hdy0 ξ c a_yy a_ty
  let u0 := polyBase ξ c a_yy a_ty
  have hu0 : ContDiff ℝ 5 u0 := contDiff_polyBase' ξ c _ _
  have hγ : DifferentiableAt ℝ (jet1Lift u0) ![ξ 0, ξ 1, ξ 2] :=
    diffAt_of_contDiff4 (contDiff_jet1Lift4 hu0) ![ξ 0, ξ 1, ξ 2]
  rw [dy_eq_pderiv, pderiv_comp_jet1 (hG _) hγ 2] at h0
  dsimp only [u0] at h0
  rw [jet1Lift_polyBase_at] at h0
  simp only [Fin.sum_univ_seven, (polyBase_pderiv_gamma0 ξ c a_yy a_ty).2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
  linarith

private lemma jpderiv4_indep {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ) (hSym : IsContactSymmetry Φ) :
    (∀ k : Fin 7, k ≠ 0 → ∀ ξ : Jet1, jpderiv k (jpderiv 4 Φ) ξ = 0) ∧
    (∀ ξ : Jet1, jpderiv 4 Φ ξ = symB Φ (ξ 0)) := by
  have hG4 : ContDiff ℝ 3 (jpderiv 4 Φ) := contDiff_jpderiv hΦ (m := 3) (by norm_num)
  have hG4d : Differentiable ℝ (jpderiv 4 Φ) := hG4.differentiable (by norm_num)
  have hdx0 : ∀ (ξ : Jet1) (c a_yy a_ty : ℝ),
      dx (jpderiv 4 Φ ∘ jet1Lift (polyBase ξ c a_yy a_ty)) ![ξ 0, ξ 1, ξ 2] = 0 :=
    fun ξ c a_yy a_ty ↦ (cubicPerturbY_jet_derivs hΦ hSym ξ c a_yy a_ty).1
  have hdy0 : ∀ (ξ : Jet1) (c a_yy a_ty : ℝ),
      dy (jpderiv 4 Φ ∘ jet1Lift (polyBase ξ c a_yy a_ty)) ![ξ 0, ξ 1, ξ 2] = 0 :=
    fun ξ c a_yy a_ty ↦ (cubicPerturbX_jet_derivs hΦ hSym ξ c a_yy a_ty).1
  have h6 : ∀ ξ, jpderiv 6 (jpderiv 4 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dx_expand hG4d hdx0 ξ 0
    have h1 := polyBase_dx_expand hG4d hdx0 ξ 1
    linarith
  have h5 : ∀ ξ, jpderiv 5 (jpderiv 4 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dy_expand hG4d hdy0 ξ 0 0 0
    have h1 := polyBase_dy_expand hG4d hdy0 ξ 1 0 0
    linarith
  have h4 : ∀ ξ, jpderiv 4 (jpderiv 4 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dy_expand hG4d hdy0 ξ 0 0 0
    have h1 := polyBase_dy_expand hG4d hdy0 ξ 0 0 1
    linarith
  have h31 : ∀ ξ, jpderiv 3 (jpderiv 4 Φ) ξ = 0 ∧ jpderiv 1 (jpderiv 4 Φ) ξ = 0 := fun ξ ↦
    jpderiv_three_and_coord_eq_zero (hG4.of_le (by norm_num)) (k := 5) h5
      (fun η ↦ by
        have h0 := polyBase_dx_expand hG4d hdx0 η 0
        rw [h6 η, zero_mul, add_zero] at h0
        exact h0) ξ
  have h2 : ∀ ξ, jpderiv 2 (jpderiv 4 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dy_expand hG4d hdy0 ξ 0 0 0
    rw [(h31 ξ).1, h4 ξ, h5 ξ, h6 ξ] at h0
    linarith
  have hall : ∀ k : Fin 7, k ≠ 0 → ∀ ξ : Jet1, jpderiv k (jpderiv 4 Φ) ξ = 0 := by
    intro k hk ξ
    fin_cases k
    · exact absurd rfl hk
    · exact (h31 ξ).2
    · exact h2 ξ
    · exact (h31 ξ).1
    · exact h4 ξ
    · exact h5 ξ
    · exact h6 ξ
  have heq : ∀ ξ : Jet1, jpderiv 4 Φ ξ = symB Φ (ξ 0) := fun ξ ↦ by
    rw [symB]
    have s6 := jet1_eq_of_jpderiv_eq_zero hG4d (k := 6) (hall 6 (by decide))
      (ξ₁ := ξ) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, ξ 5, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s5 := jet1_eq_of_jpderiv_eq_zero hG4d (k := 5) (hall 5 (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, ξ 5, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s4 := jet1_eq_of_jpderiv_eq_zero hG4d (k := 4) (hall 4 (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s3 := jet1_eq_of_jpderiv_eq_zero hG4d (k := 3) (hall 3 (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, 0, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, 0, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s2 := jet1_eq_of_jpderiv_eq_zero hG4d (k := 2) (hall 2 (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, 0, 0, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, 0, 0, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s1 := jet1_eq_of_jpderiv_eq_zero hG4d (k := 1) (hall 1 (by decide))
      (ξ₁ := ![ξ 0, ξ 1, 0, 0, 0, 0, 0]) (ξ₂ := ![ξ 0, 0, 0, 0, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    rw [s6, s5, s4, s3, s2, s1]
  exact ⟨hall, heq⟩

private lemma jpderiv5_indep {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ) (hSym : IsContactSymmetry Φ) :
    (∀ k : Fin 7, k ≠ 0 → k ≠ 1 → ∀ ξ : Jet1, jpderiv k (jpderiv 5 Φ) ξ = 0) ∧
    (∀ ξ : Jet1, jpderiv 5 Φ ξ = symAlpha Φ (ξ 0) (ξ 1)) := by
  have hG5 : ContDiff ℝ 3 (jpderiv 5 Φ) := contDiff_jpderiv hΦ (m := 3) (by norm_num)
  have hG5d : Differentiable ℝ (jpderiv 5 Φ) := hG5.differentiable (by norm_num)
  have hdy0 : ∀ (ξ : Jet1) (c a_yy a_ty : ℝ),
      dy (jpderiv 5 Φ ∘ jet1Lift (polyBase ξ c a_yy a_ty)) ![ξ 0, ξ 1, ξ 2] = 0 :=
    fun ξ c a_yy a_ty ↦ (cubicPerturbX_jet_derivs hΦ hSym ξ c a_yy a_ty).2
  have h6 : ∀ ξ, jpderiv 6 (jpderiv 5 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dy_expand hG5d hdy0 ξ 0 0 0
    have h1 := polyBase_dy_expand hG5d hdy0 ξ 0 1 0
    linarith
  have h5 : ∀ ξ, jpderiv 5 (jpderiv 5 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dy_expand hG5d hdy0 ξ 0 0 0
    have h1 := polyBase_dy_expand hG5d hdy0 ξ 1 0 0
    linarith
  have h4 : ∀ ξ, jpderiv 4 (jpderiv 5 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dy_expand hG5d hdy0 ξ 0 0 0
    have h1 := polyBase_dy_expand hG5d hdy0 ξ 0 0 1
    linarith
  have h32 : ∀ ξ, jpderiv 3 (jpderiv 5 Φ) ξ = 0 ∧ jpderiv 2 (jpderiv 5 Φ) ξ = 0 := fun ξ ↦
    jpderiv_three_and_coord_eq_zero (hG5.of_le (by norm_num)) (k := 6) h6
      (fun η ↦ by
        have h0 := polyBase_dy_expand hG5d hdy0 η 0 0 0
        rw [h4 η, h5 η, h6 η] at h0
        linarith) ξ
  have hall : ∀ k : Fin 7, k ≠ 0 → k ≠ 1 → ∀ ξ : Jet1, jpderiv k (jpderiv 5 Φ) ξ = 0 := by
    intro k hk0 hk1 ξ
    fin_cases k
    · exact absurd rfl hk0
    · exact absurd rfl hk1
    · exact (h32 ξ).2
    · exact (h32 ξ).1
    · exact h4 ξ
    · exact h5 ξ
    · exact h6 ξ
  have heq : ∀ ξ : Jet1, jpderiv 5 Φ ξ = symAlpha Φ (ξ 0) (ξ 1) := fun ξ ↦ by
    rw [symAlpha]
    have s6 := jet1_eq_of_jpderiv_eq_zero hG5d (k := 6) (hall 6 (by decide) (by decide))
      (ξ₁ := ξ) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, ξ 5, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s5 := jet1_eq_of_jpderiv_eq_zero hG5d (k := 5) (hall 5 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, ξ 5, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s4 := jet1_eq_of_jpderiv_eq_zero hG5d (k := 4) (hall 4 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s3 := jet1_eq_of_jpderiv_eq_zero hG5d (k := 3) (hall 3 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, 0, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, 0, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s2 := jet1_eq_of_jpderiv_eq_zero hG5d (k := 2) (hall 2 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, 0, 0, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, 0, 0, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    rw [s6, s5, s4, s3, s2]
  exact ⟨hall, heq⟩

private lemma jpderiv6_indep {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ) (hSym : IsContactSymmetry Φ) :
    (∀ k : Fin 7, k ≠ 0 → k ≠ 2 → ∀ ξ : Jet1, jpderiv k (jpderiv 6 Φ) ξ = 0) ∧
    (∀ ξ : Jet1, jpderiv 6 Φ ξ = symBeta Φ (ξ 0) (ξ 2)) := by
  have hG6 : ContDiff ℝ 3 (jpderiv 6 Φ) := contDiff_jpderiv hΦ (m := 3) (by norm_num)
  have hG6d : Differentiable ℝ (jpderiv 6 Φ) := hG6.differentiable (by norm_num)
  have hdx0 : ∀ (ξ : Jet1) (c a_yy a_ty : ℝ),
      dx (jpderiv 6 Φ ∘ jet1Lift (polyBase ξ c a_yy a_ty)) ![ξ 0, ξ 1, ξ 2] = 0 :=
    fun ξ c a_yy a_ty ↦ (cubicPerturbY_jet_derivs hΦ hSym ξ c a_yy a_ty).2
  have h6 : ∀ ξ, jpderiv 6 (jpderiv 6 Φ) ξ = 0 := fun ξ ↦ by
    have h0 := polyBase_dx_expand hG6d hdx0 ξ 0
    have h1 := polyBase_dx_expand hG6d hdx0 ξ 1
    linarith
  have h4 : ∀ ξ, jpderiv 4 (jpderiv 6 Φ) ξ = 0 := fun ξ ↦ by
    rw [jpderiv_comm (hΦ.contDiffAt.of_le (by norm_num)) 4 6]
    exact (jpderiv4_indep hΦ hSym).1 6 (by decide) ξ
  have h5 : ∀ ξ, jpderiv 5 (jpderiv 6 Φ) ξ = 0 := fun ξ ↦ by
    rw [jpderiv_comm (hΦ.contDiffAt.of_le (by norm_num)) 5 6]
    exact (jpderiv5_indep hΦ hSym).1 6 (by decide) (by decide) ξ
  have h31 : ∀ ξ, jpderiv 3 (jpderiv 6 Φ) ξ = 0 ∧ jpderiv 1 (jpderiv 6 Φ) ξ = 0 := fun ξ ↦
    jpderiv_three_and_coord_eq_zero (hG6.of_le (by norm_num)) (k := 5) h5
      (fun η ↦ by
        have h0 := polyBase_dx_expand hG6d hdx0 η 0
        rw [h6 η, zero_mul, add_zero] at h0
        exact h0) ξ
  have hall : ∀ k : Fin 7, k ≠ 0 → k ≠ 2 → ∀ ξ : Jet1, jpderiv k (jpderiv 6 Φ) ξ = 0 := by
    intro k hk0 hk2 ξ
    fin_cases k
    · exact absurd rfl hk0
    · exact (h31 ξ).2
    · exact absurd rfl hk2
    · exact (h31 ξ).1
    · exact h4 ξ
    · exact h5 ξ
    · exact h6 ξ
  have heq : ∀ ξ : Jet1, jpderiv 6 Φ ξ = symBeta Φ (ξ 0) (ξ 2) := fun ξ ↦ by
    rw [symBeta]
    have s6 := jet1_eq_of_jpderiv_eq_zero hG6d (k := 6) (hall 6 (by decide) (by decide))
      (ξ₁ := ξ) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, ξ 5, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s5 := jet1_eq_of_jpderiv_eq_zero hG6d (k := 5) (hall 5 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, ξ 5, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s4 := jet1_eq_of_jpderiv_eq_zero hG6d (k := 4) (hall 4 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, ξ 3, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s3 := jet1_eq_of_jpderiv_eq_zero hG6d (k := 3) (hall 3 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, ξ 3, 0, 0, 0]) (ξ₂ := ![ξ 0, ξ 1, ξ 2, 0, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    have s1 := jet1_eq_of_jpderiv_eq_zero hG6d (k := 1) (hall 1 (by decide) (by decide))
      (ξ₁ := ![ξ 0, ξ 1, ξ 2, 0, 0, 0, 0]) (ξ₂ := ![ξ 0, 0, ξ 2, 0, 0, 0, 0])
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    rw [s6, s5, s4, s3, s1]
  exact ⟨hall, heq⟩

/-- **Fiber-affine decomposition** of any `C^4` infinitesimal contact symmetry `\Phi` of
`\mathcal{D}(u_t) = J(u, \mathcal{D}u)`: `\Phi` is affine in `(u_t, u_x, u_y)` with coefficients
`symB Φ t`, `symAlpha Φ t x`, `symBeta Φ t y`, and fiber-constant part `symBase Φ t x y u`. -/
theorem contactSymmetry_fiber_affine {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) (ξ : Jet1) :
    Φ ξ = symB Φ (ξ 0) * ξ 4 + symAlpha Φ (ξ 0) (ξ 1) * ξ 5 +
      symBeta Φ (ξ 0) (ξ 2) * ξ 6 + symBase Φ (ξ 0) (ξ 1) (ξ 2) (ξ 3) := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have h4 := (jpderiv4_indep hΦ hSym).2
  have h5 := (jpderiv5_indep hΦ hSym).2
  have h6 := (jpderiv6_indep hΦ hSym).2
  let ξ₆ : Jet1 := Function.update ξ 6 0
  let ξ₅ : Jet1 := Function.update ξ₆ 5 0
  let ξ₄ : Jet1 := Function.update ξ₅ 4 0
  have s6 := jet1_affine_along_coord hΦd 6 (fun η ↦ symBeta Φ (η 0) (η 2)) h6
    (fun η r ↦ by simp) ξ
  have s5 := jet1_affine_along_coord hΦd 5 (fun η ↦ symAlpha Φ (η 0) (η 1)) h5
    (fun η r ↦ by simp) ξ₆
  have s4 := jet1_affine_along_coord hΦd 4 (fun η ↦ symB Φ (η 0)) h4
    (fun η r ↦ by simp) ξ₅
  have hξ₄_vec : ξ₄ = ![ξ 0, ξ 1, ξ 2, ξ 3, 0, 0, 0] := by
    ext j; fin_cases j <;> simp [ξ₄, ξ₅, ξ₆]
  have hbase : Φ ξ₄ = symBase Φ (ξ 0) (ξ 1) (ξ 2) (ξ 3) := by
    rw [hξ₄_vec, symBase]
  rw [s6, s5, s4, hbase]
  simp only [ξ₆, ξ₅, Function.update_of_ne (by decide : (0 : Fin 7) ≠ 6),
    Function.update_of_ne (by decide : (1 : Fin 7) ≠ 6),
    Function.update_of_ne (by decide : (2 : Fin 7) ≠ 6),
    Function.update_of_ne (by decide : (0 : Fin 7) ≠ 5),
    Function.update_of_ne (by decide : (1 : Fin 7) ≠ 5),
    Function.update_of_ne (by decide : (5 : Fin 7) ≠ 6),
    Function.update_of_ne (by decide : (0 : Fin 7) ≠ 4),
    Function.update_of_ne (by decide : (4 : Fin 7) ≠ 5),
    Function.update_of_ne (by decide : (4 : Fin 7) ≠ 6)]
  ring

end EulerVorticity

end Papers.arxiv_2507_22578

end
